import Hedgehog
import Statement.Verifier.Multilinear
import Statement.Verifier.Transcript

/-!
# The Rust primitives against the Lean definitions, on generated inputs

The Lean definitions of the fields, of Keccak and of the Fiat-Shamir sponge (`Statement/`) are what
the theorems are about. The Rust has each of them several times: the field in the verifier and in
both prover trees, with batched and vector kernels in the experimental one; Keccak-f[1600] one state
at a time and many; Keccak-256 at once, batched and streamed; the sponge in the verifier and, written
differently, in the prover. This driver runs the Rust ones (`scripts/rust-property`,
`leanvm-rust-property`, one command per line) on inputs it generates and requires the Lean
definition's answer of each, and it shrinks a disagreement to a small input (lean-hedgehog).

The stateless ones are properties. The two with state are state machine tests in `IO`, the system
under test the Rust process: the streamed hasher against the bytes absorbed so far, and the prover's
sponge against the statement's (`Sponge`, `absorb`, `squeeze`, `absorbNonce`), which is run beside it
on Keccak-f[1600]. Their operations are fixed, so they are one type of transitions each.

    cargo build --release --manifest-path scripts/rust-property/Cargo.toml
    lake build rust-property
    lake exe rust-property            # 100 cases of each
    lake exe rust-property scripts/rust-property/target/release/leanvm-rust-property 100000
-/

open Hedgehog LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

namespace RustProperty

/-! ## The process -/

/-- The Rust process: one command line in, one result line out. -/
structure Driver where
  stdin : IO.FS.Handle
  stdout : IO.FS.Handle

/-- Start the process. -/
def Driver.start (path : String) : IO Driver := do
  let child ← IO.Process.spawn
    { cmd := path, stdin := .piped, stdout := .piped, stderr := .inherit }
  pure ⟨child.stdin, child.stdout⟩

/-- Send a command, its words separated by tabs, and read its result line. -/
def Driver.ask (driver : Driver) (words : List String) : TestT IO String := evalIO do
  driver.stdin.putStrLn ("\t".intercalate words)
  driver.stdin.flush
  let line ← driver.stdout.getLine
  if line.isEmpty then throw (IO.userError "the process gave no answer")
  pure (String.ofList (line.toList.filter (· ≠ '\n')))

/-! ## Words and bytes on the line -/

/-- A lane, in decimal. -/
def lane (w : UInt64) : String := toString w.toNat

/-- Lanes, as a result line has them. -/
def lanes (ws : List UInt64) : String := " ".intercalate (ws.map lane)

/-- A `K` word's lane. -/
def kWord (a : K) : String := lane a.lane

/-- An `E` scalar's three limbs. -/
def eWords (x : E) : List String :=
  [kWord (x.limb 0), kWord (x.limb 1), kWord (x.limb 2)]

/-- Bytes in hexadecimal, `-` for none. -/
def hex (bytes : List UInt8) : String :=
  if bytes.isEmpty then "-"
  else String.join (bytes.map fun b ↦
    let digits := Nat.toDigits 16 b.toNat
    String.ofList (if digits.length = 1 then '0' :: digits else digits))

/-! ## Generators -/

/-- A 64-bit word: small ones often, any one otherwise; it shrinks to `0`. -/
def genLane : Gen UInt64 :=
  Gen.choice [Gen.integral (.constant 0 3),
    Gen.integral (.exponential 0 (UInt64.ofNat (2 ^ 64 - 1))),
    Gen.integral (.constant 0 (UInt64.ofNat (2 ^ 64 - 1)))]

def genK : Gen K := K.ofLane <$> genLane

def genE : Gen E := do
  let a ← genK
  let b ← genK
  let c ← genK
  pure (E.ofLimbs a b c)

def genByte : Gen UInt8 := Gen.integral (.constant 0 255)

/-- A Keccak state. -/
def genState : Gen KeccakState :=
  (fun ws ↦ Vector.ofFn fun i : Fin 25 ↦ ws.getD i.val 0) <$> Gen.list (.singleton 25) genLane

/-- A length around a multiple of the rate, where a sponge changes blocks, or any short one. -/
def genLength (most : Nat) : Gen Nat :=
  Gen.choice [Gen.nat (.linear 0 most), (fun blocks delta ↦ 136 * blocks + 133 + delta)
    <$> Gen.nat (.constant 0 4) <*> Gen.nat (.constant 0 6)]

/-- Bytes of such a length. -/
def genBytes (most : Nat := 300) : Gen (List UInt8) := do
  let n ← genLength most
  Gen.list (.singleton n) genByte

/-! ## The fields -/

/-- `x ^ n` by squaring, on the Lean product. -/
def power {α : Type} [Mul α] (one x : α) (n : Nat) : α :=
  (List.range (n.log2 + 1)).foldr (fun i acc ↦ if n.testBit i then acc * acc * x else acc * acc) one

/-- The implementations of the field: the verifier's, the stable prover's, the experimental one's. -/
def implementations : List String := ["v", "s", "x"]

/-- `K`: product, square and inverse in each implementation, and powers in the provers'. -/
def fieldK (rust : Driver) : Property IO := propertyM do
  let a ← forAllWith kWord genK
  let b ← forAllWith kWord genK
  let n ← forAll genLane
  pure do
    classify "a is zero" (a.lane == 0)
    classify "b is zero" (b.lane == 0)
    classify "n is zero" (n == 0)
    classify "a or b is small" (a.lane ≤ 3 || b.lane ≤ 3)
    for imp in implementations do
      annotate s!"implementation {imp}"
      (← rust.ask ["kmul", imp, kWord a, kWord b]) === kWord (a * b)
      (← rust.ask ["ksq", imp, kWord a]) === kWord (a * a)
      (← rust.ask ["kinv", imp, kWord a]) === kWord a⁻¹
    for imp in ["s", "x"] do
      annotate s!"implementation {imp}"
      (← rust.ask ["kpow", imp, kWord a, lane n]) === kWord (power 1 a n.toNat)

/-- `E`: product, square, inverse and product by a `K` word in each implementation, and the
verifier's powers. -/
def fieldE (rust : Driver) : Property IO := propertyM do
  let x ← forAllWith (reprStr ∘ eWords) genE
  let y ← forAllWith (reprStr ∘ eWords) genE
  let k ← forAllWith kWord genK
  let n ← forAll genLane
  pure do
    let line (z : E) := " ".intercalate (eWords z)
    classify "x fits in K (top limb zero)" (x.c2.lane == 0)
    classify "y fits in K (top limb zero)" (y.c2.lane == 0)
    classify "k is zero" (k.lane == 0)
    classify "x or y has a nonzero top limb" (x.c2.lane != 0 || y.c2.lane != 0)
    classify "n is zero" (n == 0)
    for imp in implementations do
      annotate s!"implementation {imp}"
      (← rust.ask (["emul", imp] ++ eWords x ++ eWords y)) === line (x * y)
      (← rust.ask (["esq", imp] ++ eWords x)) === line (x * x)
      (← rust.ask (["einv", imp] ++ eWords x)) === line x⁻¹
      (← rust.ask (["emulk", imp] ++ eWords x ++ [kWord k])) === line (x * ofK k)
    (← rust.ask (["epow"] ++ eWords x ++ [lane n])) === line (power 1 x n.toNat)

/-- The experimental tree's two and four products at once are the products. -/
def fieldBatches (rust : Driver) : Property IO := propertyM do
  let xs ← forAllWith (reprStr ∘ List.map eWords) (Gen.list (.singleton 4) genE)
  let ys ← forAllWith (reprStr ∘ List.map eWords) (Gen.list (.singleton 4) genE)
  pure do
    let line (zs : List E) := " ".intercalate (zs.flatMap eWords)
    let products := List.zipWith (· * ·) xs ys
    classify "a zero lane in an input" (xs.any (fun x ↦ x.c0.lane == 0 && x.c1.lane == 0 && x.c2.lane == 0) ||
      ys.any (fun y ↦ y.c0.lane == 0 && y.c1.lane == 0 && y.c2.lane == 0))
    classify "a small input lane" (xs.any (fun x ↦ x.c2.lane == 0) || ys.any (fun y ↦ y.c2.lane == 0))
    (← rust.ask (["emul4"] ++ xs.flatMap eWords ++ ys.flatMap eWords)) === line products
    (← rust.ask (["emul2"] ++ (xs.take 2).flatMap eWords ++ (ys.take 2).flatMap eWords))
      === line (products.take 2)

/-! ## The multilinear helpers of the two prover trees -/

/-- The prover trees: the stable one and the experimental one. -/
def trees : List String := ["s", "x"]

/-- Scalars on a line. -/
def scalars (zs : List E) : String := " ".intercalate (zs.flatMap eWords)

/-- Word `i` of the table of seed `seed`, as `table_word` of the Rust harness. -/
def tableWord (seed i : UInt64) : UInt64 :=
  let w := (seed + i) * 0x9E3779B97F4A7C15
  ((w <<< 23) ||| (w >>> 41)) ^^^ i

/-- `eq_eval`, `eq_table` and `poly_eval` are the verifier's `eqEval`, `eqKernel` and `polyEval`. -/
def equalityAndPolynomials (rust : Driver) : Property IO := propertyM do
  let r ← forAllWith scalars (Gen.list (.linear 0 7) genE)
  let x ← forAllWith scalars (Gen.list (.singleton r.length) genE)
  let coefficients ← forAllWith scalars (Gen.list (.linear 0 12) genE)
  let point ← forAllWith (scalars ∘ List.singleton) genE
  pure do
    classify "empty eq point" r.isEmpty
    classify "nonempty eq point" !r.isEmpty
    classify "empty polynomial" coefficients.isEmpty
    classify "polynomial with at least two terms" (2 ≤ coefficients.length)
    classify "point fits in K (top limb zero)" (point.c2.lane == 0)
    for tree in trees do
      annotate s!"tree {tree}"
      (← rust.ask (["eqeval", tree, toString r.length] ++ (r ++ x).flatMap eWords))
        === scalars [eqEval r x]
      (← rust.ask (["eqtable", tree] ++ r.flatMap eWords)) === scalars (eqKernel r)
      (← rust.ask (["polyeval", tree] ++ eWords point ++ coefficients.flatMap eWords))
        === scalars [polyEval coefficients point]

/-- A large `eq_table`, built in parallel as a tensor product, is the serial one. -/
def equalityTableInParallel (rust : Driver) : Property IO := propertyM do
  let r ← forAllWith scalars (Gen.list (.constant 15 17) genE)
  pure do
    classify "15 variables (serial side)" (r.length == 15)
    classify "16 variables (parallel threshold)" (r.length == 16)
    classify "17 variables (parallel)" (r.length == 17)
    for tree in trees do
      annotate s!"tree {tree}"
      (← rust.ask (["eqbig", tree] ++ r.flatMap eWords)) === "same"

/-- The table of seed `seed` cut at `length`, zero after, as the verifier's `multilinearEval` takes
it. -/
def tableOf (seed : UInt64) (length count : Nat) : List E :=
  (List.range (2 ^ count)).map fun i ↦
    if i < length then ofK (K.ofLane (tableWord seed (UInt64.ofNat i))) else 0

/-- Whether `n` is a positive power of two. -/
def isPowerOfTwo (n : Nat) : Bool :=
  n != 0 && 2 ^ n.log2 == n

/-- `mle_eval`, and `mle_eval_par` on a table cut to whole rows, are the verifier's
`multilinearEval` of the table, zero after its end. A cut table has at least three variables here;
`multilinearExtensionOfAShortTable` is the rest. The generator covers a full table, an empty one,
and cut tables of a non-power-of-two row count where the point is long enough. -/
def multilinearExtension (rust : Driver) : Property IO := propertyM do
  let point ← forAllWith scalars (Gen.frequency [
    (3, Gen.list (.linear 0 13) genE),
    (1, do let n ← Gen.nat (.constant 12 13); Gen.list (.singleton n) genE)])
  let maxKept := if point.length ≤ 10 then 1 else 2 ^ (point.length - 10)
  let kept ← forAll (if point.length < 10 then
      Gen.frequency [(1, pure 0), (1, pure 1)]
    else
      Gen.frequency [(2, pure maxKept), (1, pure 0),
        (2, do let k ← Gen.nat (.constant 1 maxKept); pure k)])
  let seed ← forAll genLane
  let length := kept * 2 ^ min point.length 10
  let full := length == 2 ^ point.length
  pure do
    classify "empty table" (length == 0)
    classify "full table" full
    classify "cut table of whole rows" (length != 0 && length < 2 ^ point.length)
    cover 1 "table is not a power of two" (length != 0 && !isPowerOfTwo length)
    cover 10 "point has fewer than three variables (table not a multiple of 8)"
      (point.length < 3)
    for tree in trees do
      annotate s!"tree {tree}"
      (← rust.ask (["mle", tree, lane seed, toString length] ++ point.flatMap eWords))
        === scalars [multilinearEval (tableOf seed length point.length) point]

/-- `mle_eval_par` on an empty table of fewer than three variables: zero, as the table "is zero past
its end".

It failed on the experimental tree, which asserted `low_vars >= 3` there and panicked, where the
stable tree returned zero. The Rust's authors made the two trees agree in `b37b369ce`, so it passes
on both. -/
def multilinearExtensionOfAShortTable (rust : Driver) : Property IO := propertyM do
  let point ← forAllWith scalars (Gen.list (.constant 0 2) genE)
  pure do
    for tree in trees do
      annotate s!"tree {tree}"
      (← rust.ask (["mle", tree, "0", "0"] ++ point.flatMap eWords)) === scalars [0]

/-- `mle_eval_par` directly on empty and short full tables, of one, two, four, eight or sixteen
entries (the short tables below three variables are not a multiple of eight). -/
def shortMultilinearTables (rust : Driver) : Property IO := propertyM do
  let n ← forAll (Gen.nat (.constant 0 4))
  let point ← forAllWith scalars (Gen.list (.singleton n) genE)
  let full ← forAll Gen.bool
  let seed ← forAll genLane
  let length := if full then 2 ^ n else 0
  pure do
    classify "empty table" !full
    classify "full short table" full
    cover 10 "table not a multiple of 8" (full && n < 3)
    for tree in trees do
      annotate s!"tree {tree}"
      (← rust.ask (["mlepar", tree, lane seed, toString length] ++ point.flatMap eWords))
        === scalars [if full then multilinearEval (tableOf seed length n) point else 0]

/-- `powers`, `g_powers`, `g_pow`, `mul_by_g` and `div_by_g`. -/
def powersOfBothTrees (rust : Driver) : Property IO := propertyM do
  let x ← forAllWith (scalars ∘ List.singleton) genE
  let count ← forAll (Gen.nat (.linear 0 40))
  let exponent ← forAll (Gen.nat (.exponential 0 (2 ^ 40)))
  let a ← forAllWith kWord genK
  pure do
    classify "count is zero" (count == 0)
    classify "exponent is zero" (exponent == 0)
    classify "exponent at least 2^30" (2 ^ 30 ≤ exponent)
    classify "x fits in K (top limb zero)" (x.c2.lane == 0)
    for tree in trees do
      annotate s!"tree {tree}"
      (← rust.ask (["powers", tree, toString count] ++ eWords x)) === scalars (powers x count)
      (← rust.ask ["gpowers", tree, toString count])
        === " ".intercalate ((List.range count).map fun i ↦ kWord (power 1 g i))
      (← rust.ask ["gpow", tree, toString exponent]) === kWord (power 1 g exponent)
      (← rust.ask ["mulg", tree, kWord a]) === kWord (g * a)
      (← rust.ask ["divg", tree, kWord a]) === kWord (a * g⁻¹)

/-- The stable tree's `fold` binds the lowest variable of rows, and its `dot` is the verifier's. -/
def foldAndDot (rust : Driver) : Property IO := propertyM do
  let width ← forAll (Gen.nat (.constant 1 5))
  let pairs ← forAll (Gen.nat (.linear 0 4))
  let table ← forAllWith scalars (Gen.list (.singleton (2 * width * pairs)) genE)
  let t ← forAllWith (scalars ∘ List.singleton) genE
  let left ← forAllWith scalars (Gen.list (.linear 0 20) genE)
  let right ← forAllWith scalars (Gen.list (.singleton left.length) genE)
  pure do
    cover 10 "empty table" (pairs == 0)
    classify "one row pair folded" (pairs == 1)
    classify "several row pairs" (2 ≤ pairs)
    classify "width one" (width == 1)
    classify "width two or three" (2 ≤ width && width ≤ 3)
    classify "width four or five" (4 ≤ width)
    classify "empty dot product" left.isEmpty
    let folded := (List.range pairs).flatMap fun p ↦ (List.range width).map fun j ↦
      let lo := table.getD (2 * width * p + j) 0
      let hi := table.getD (2 * width * p + width + j) 0
      lo + t * (lo + hi)
    (← rust.ask (["fold", toString width] ++ eWords t ++ table.flatMap eWords)) === scalars folded
    (← rust.ask ("dot" :: (left ++ right).flatMap eWords)) === scalars [dot left right]

/-! ## Keccak -/

/-- Keccak-f[1600], one state. -/
def permutation (rust : Driver) : Property IO := propertyM do
  let state ← forAllWith (lanes ∘ Vector.toList) genState
  pure do
    (← rust.ask ("keccakf" :: state.toList.map lane)) === lanes (keccakF1600 state).toList

/-- Keccak-f[1600], many states at once: whole vectors of them and the rest. -/
def permutationMany (rust : Driver) : Property IO := propertyM do
  let count ← forAll <| Gen.frequency [
    (1, pure 0), (1, pure 1), (1, pure 7), (1, pure 8), (1, pure 9),
    (1, pure 15), (1, pure 16), (1, pure 17), (2, Gen.nat (.linear 0 30))]
  let states ← forAllWith (reprStr ∘ List.map (lanes ∘ Vector.toList))
    (Gen.list (.singleton count) genState)
  pure do
    classify "empty batch" states.isEmpty
    classify "single state" (states.length == 1)
    cover 20 "batch not a multiple of 8" (states.length % 8 != 0)
    classify "batch beyond one 8-lane group" (8 < states.length)
    (← rust.ask ("keccakfmany" :: states.flatMap fun s ↦ s.toList.map lane))
      === lanes (states.flatMap fun s ↦ (keccakF1600 s).toList)

/-- Keccak-256 of a byte string. -/
def hash (rust : Driver) : Property IO := propertyM do
  let data ← forAll (genBytes 300)
  pure do
    classify "empty message" data.isEmpty
    classify "message is an exact multiple of the rate" (!data.isEmpty && data.length % 136 == 0)
    cover 10 "message near a rate boundary" (133 ≤ data.length % 136)
    classify "message spans at least two blocks" (136 < data.length)
    (← rust.ask ["hash", hex data]) === hex (digestBytes (keccak256 data))

/-- Keccak-256 of many inputs of one length at once. -/
def hashMany (rust : Driver) : Property IO := propertyM do
  let length ← forAll (genLength 200)
  let count ← forAll <| Gen.frequency [
    (1, pure 0), (1, pure 1), (1, pure 7), (1, pure 8), (1, pure 9),
    (1, pure 15), (1, pure 16), (1, pure 17), (2, Gen.nat (.linear 0 30))]
  let inputs ← forAll (Gen.list (.singleton count) (Gen.list (.singleton length) genByte))
  pure do
    classify "empty input length" (length == 0)
    classify "empty batch" (count == 0)
    cover 20 "batch not a multiple of 8" (count % 8 != 0)
    classify "batch beyond one 8-lane group" (8 < count && length != 0)
    if length ≠ 0 then
      (← rust.ask ["hashmany", toString length, hex inputs.flatten])
        === hex (inputs.flatMap fun input ↦ digestBytes (keccak256 input))

/-! ## The streamed hasher, a state machine -/

/-- What a hasher is asked. -/
inductive Hashing where
  /-- Absorb more bytes. -/
  | update (bytes : List UInt8)
  /-- Read the digest of what was absorbed; more may follow. -/
  | finish
  deriving Repr

/-- The hasher against the bytes absorbed so far: its digest is their Keccak-256, whatever pieces
they came in. -/
def hasher (rust : Driver) : StateMachine (List UInt8) Hashing Unit IO where
  initState := pure []
  transitions _ := Gen.frequency [(3, .update <$> genBytes 200), (1, pure .finish)]
  apply absorbed
    | .update bytes => absorbed ++ bytes
    | .finish => absorbed
  initSut _ := do
    rust.stdin.putStrLn "hnew"
    rust.stdin.flush
    let _ ← rust.stdout.getLine
  applySut _ _ absorbed
    | .update bytes => do
      classify "update" true
      classify "empty update" bytes.isEmpty
      (← rust.ask ["hupdate", hex bytes]) === "ok"
    | .finish => do
      classify "finish" true
      classify "finish with nothing absorbed" absorbed.isEmpty
      classify "finish after a block multiple" (absorbed.length % 136 == 0)
      (← rust.ask ["hfinal"]) === hex (digestBytes (keccak256 absorbed))

/-! ## The prover's sponge, a state machine -/

/-- What a sponge is asked. -/
inductive Asking where
  /-- Absorb a scalar. -/
  | observe (c0 c1 c2 : UInt64)
  /-- Squeeze a challenge. -/
  | sample
  /-- Grind `bits` bits of proof of work. -/
  | grind (bits : Nat)
  deriving Repr

/-- The model the sequences are generated from: the seeds, and whether a grind's challenge waits (the
Rust asserts that nothing is absorbed then). -/
structure Seeded where
  iv : List UInt64
  publicInput : List UInt64
  ground : Bool := false
  deriving Repr

/-- Keccak-f[1600] in `Id`. -/
def keccak (state : KeccakState) : Id KeccakState := pure (keccakF1600 state)

/-- A nonce as the scalar the Rust absorbs: the nonce in limb `0`. -/
def nonceScalar (nonce : Nat) : E := E.ofLimbs (K.ofLane (UInt64.ofNat nonce)) 0 0

/-- Whether the low `bits` bits of a lane are zero. -/
def lowBitsZero (bits : Nat) (w : UInt64) : Bool := w.toNat % 2 ^ bits == 0

/-- The prover's sponge against the statement's, run beside it: the same challenges, and a grind's
nonce is the least whose proof of work has its low bits zero. -/
def sponge (rust : Driver) : StateMachine Seeded Asking Sponge IO where
  initState := (fun iv publicInput ↦ { iv, publicInput })
    <$> Gen.list (.singleton 4) genLane <*> Gen.list (.singleton 4) genLane
  transitions s :=
    if s.ground then pure .sample
    else Gen.frequency [(4, .observe <$> genLane <*> genLane <*> genLane), (3, pure .sample),
      (1, .grind <$> Gen.nat (.constant 0 6))]
  preconditions s
    | .sample => true
    | _ => !s.ground
  apply s
    | .observe _ _ _ => s
    | .sample => { s with ground := false }
    | .grind bits => { s with ground := bits != 0 }
  initSut s := do
    rust.stdin.putStrLn ("\t".intercalate ("snew" :: (s.iv ++ s.publicInput).map lane))
    rust.stdin.flush
    let _ ← rust.stdout.getLine
    let digest (ws : List UInt64) : Digest256 := Vector.ofFn fun i : Fin 4 ↦ ws.getD i.val 0
    pure ⟨keccakF1600 (seedInput (digest s.iv) (digest s.publicInput)), [], none⟩
  applySut model _ _
    | .observe c0 c1 c2 => do
      classify "observe" true
      classify "observe scalar fits in K (top limb zero)" (c2 == 0)
      (← rust.ask ["sobserve", lane c0, lane c1, lane c2]) === "ok"
      pure (absorb keccak model (E.ofLimbs (K.ofLane c0) (K.ofLane c1) (K.ofLane c2)) dsObserve)
    | .sample => do
      classify "sample" true
      let (challenge, model) := squeeze keccak model
      (← rust.ask ["ssample"]) === " ".intercalate (eWords challenge)
      pure model
    | .grind bits => do
      classify "grind" true
      classify "grind zero bits" (bits == 0)
      classify "grind more than three bits" (3 < bits)
      let answer ← rust.ask ["sgrind", toString bits]
      if bits = 0 then
        answer === "none"
        pure model
      else
        match answer.toNat? with
        | none => failWith s!"no nonce: {answer}"
        | some nonce =>
          let work (n : Nat) : UInt64 := (absorbNonce keccak model (nonceScalar n)).1
          ensure (lowBitsZero bits (work nonce)) "the nonce's proof of work is not zero"
          ensure ((List.range nonce).all fun n ↦ !lowBitsZero bits (work n))
            "a smaller nonce passes"
          pure (absorbNonce keccak model (nonceScalar nonce)).2

end RustProperty

/-- The driver: the Rust binary's path may be given, and after it the number of cases of each. -/
def main (args : List String) : IO UInt32 := do
  let path := args.head?.getD "scripts/rust-property/target/release/leanvm-rust-property"
  let rust ← RustProperty.Driver.start path
  let cases (p : Property IO) : Property IO := (args[1]?.bind String.toNat?).elim p p.withTests
  let select ← Selection.fromEnv
  let ok ← checkGroup "the Rust primitives against the Lean definitions" [
    ("K in the verifier and both provers", cases (RustProperty.fieldK rust)),
    ("E in the verifier and both provers", cases (RustProperty.fieldE rust)),
    ("E products two and four at once", cases (RustProperty.fieldBatches rust)),
    ("eq_eval, eq_table and poly_eval of both trees", cases (RustProperty.equalityAndPolynomials rust)),
    ("eq_table in parallel", cases (RustProperty.equalityTableInParallel rust)),
    ("mle_eval and mle_eval_par of both trees",
      (cases (RustProperty.multilinearExtension rust)).withCoverFrom 100),
    ("mle_eval_par of an empty table of fewer than three variables",
      cases (RustProperty.multilinearExtensionOfAShortTable rust)),
    ("mle_eval_par of empty and short full tables",
      (cases (RustProperty.shortMultilinearTables rust)).withCoverFrom 100),
    ("powers of both trees", cases (RustProperty.powersOfBothTrees rust)),
    ("the stable tree's fold and dot",
      (cases (RustProperty.foldAndDot rust)).withCoverFrom 100),
    ("Keccak-f[1600]", cases (RustProperty.permutation rust)),
    ("Keccak-f[1600], many states",
      (cases (RustProperty.permutationMany rust)).withCoverFrom 100),
    ("Keccak-256", (cases (RustProperty.hash rust)).withCoverFrom 100),
    ("Keccak-256, many inputs",
      (cases (RustProperty.hashMany rust)).withCoverFrom 100),
    ("the streamed hasher", cases ((RustProperty.hasher rust).property (.linear 1 30))),
    ("the prover's sponge", cases ((RustProperty.sponge rust).property (.linear 1 40)))]
    (select := select)
  return if ok then 0 else 1
