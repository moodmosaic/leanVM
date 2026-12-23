import Hedgehog
import Fast.FieldCopy
import LeanVM.Guest.Expand
import LeanVM.Guest.Interp

/-!
# The zkDSL compiler and the prover on generated programs

A generated zkDSL program computes two words from literals by field arithmetic, through helper
functions, inlined functions, unrolled loops, runtime loops over a heap buffer, branches and
assertions, and publishes them. While it writes the program this driver computes the same two words
with the Lean field (`Spec/Field.lean`), which the theorems are about. Then the Rust
(`scripts/zkdsl-property`, `leanvm-zkdsl-property`: `zkdsl_compiler::parse` and `compile`, and the
prover's `cpu::execute`, `prove` and `verify`) must

* execute the program on those two words as its public input;
* refuse to execute it on any other public input, since a published word is an assertion;
* prove it and verify the proof.

A fifth as many programs are also proved and given to the two verifiers, the statement's compiled
(`lake exe leanvm-verify`) and the Rust (`scripts/rust-verifier-cli`): both must accept the proof,
and on the proof, the public input or the bytecode altered they must give the same verdict.

Twenty times as many programs go to the front end in Lean too (`LeanVM/Guest/Expand.lean`), each as
generated or with one change or two: a number put at a bound, a name or an operator replaced by
another, a line removed, said again or moved, a function made `@inline`, or the lines of a rule by
which the compiler refuses a program. The Rust gives its verdict and its syntax tree (`front`), and
the front end must expand the tree when the compiler compiles the program and refuse it when the
compiler does. Compiled, the Rust runner on the bytecode and the Lean interpreter on the expansion
(`LeanVM/Guest/Interp.lean`) must both hold or both fail, on the program's public input and on
another, where the changes moved no address and no line. Two refusals of the compiler's the front
end does not make, and they are counted and not failed: of a `HeapBuf` allocated after a call
(`lower/hoist.rs`), and of a `keccak` destination of one cell.

A program the compiler mistranslates, or constant arithmetic the compiler folds wrongly, or an
instruction the prover executes wrongly, publishes other words than the Lean ones and fails the first;
a published word that is not enforced fails the second; a rule of the compiler's the front end does
not follow, or an expansion that means otherwise than the bytecode, fails the last. A failure is
shrunk to a small program (lean-hedgehog), printed with the words expected.

    cargo build --release --manifest-path scripts/zkdsl-property/Cargo.toml
    lake build zkdsl-property
    lake build leanvm-verify && cargo build --release --manifest-path scripts/rust-verifier-cli/Cargo.toml
    lake exe zkdsl-property           # 100 programs; a fifth as many through the two verifiers,
                                      # twenty times as many through the front end in Lean
    lake exe zkdsl-property scripts/zkdsl-property/target/release/leanvm-zkdsl-property 20000
-/

open Hedgehog LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash

namespace ZkdslProperty

/-! ## The process -/

/-- The Rust process: one command line in, one result line out. -/
structure Driver where
  stdin : IO.FS.Handle
  stdout : IO.FS.Handle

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

/-! ## Words -/

/-- The word an integer literal below `2^192` denotes: its low 64 bits in limb `0`. -/
def word (n : Nat) : E :=
  E.ofLimbs (K.ofBits (n % 2 ^ 64)) (K.ofBits (n / 2 ^ 64 % 2 ^ 64)) (K.ofBits (n / 2 ^ 128))

/-- The literal of a word. -/
def literal (x : E) : Nat :=
  (x.limb 0).lane.toNat + 2 ^ 64 * (x.limb 1).lane.toNat + 2 ^ 128 * (x.limb 2).lane.toNat

/-- A word's three limbs, as the Rust harness takes a public-input word. -/
def limbs (x : E) : List String :=
  [toString (x.limb 0).lane.toNat, toString (x.limb 1).lane.toNat,
    toString (x.limb 2).lane.toNat]

/-- `x ^ n` by squaring. -/
def power (x : E) (n : Nat) : E :=
  (List.range (n.log2 + 1)).foldr (fun i acc ↦ if n.testBit i then acc * acc * x else acc * acc) 1

/-- The two cells of the Keccak-256 digest of some cells' first `length` bytes: a cell is two
lanes, sixteen bytes. -/
def digestCells (cells : List E) (length : Nat) : E × E :=
  let bytes := cells.flatMap fun x ↦ K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1)
  digestHalves (keccak256 (bytes.take length))

/-- The address of index `i`, `g^i`, as a word. -/
def address (i : Nat) : E := power (ofK g) i

/-! ## Helper functions: an expression of two parameters -/

/-- The body of a generated helper. -/
inductive Body where
  | a
  | b
  | lit (n : Nat)
  | add (x y : Body)
  | mul (x y : Body)

def Body.eval (a b : E) : Body → E
  | .a => a
  | .b => b
  | .lit n => word n
  | .add x y => x.eval a b + y.eval a b
  | .mul x y => x.eval a b * y.eval a b

def Body.text : Body → String
  | .a => "a"
  | .b => "b"
  | .lit n => toString n
  | .add x y => s!"({x.text} + {y.text})"
  | .mul x y => s!"({x.text} * {y.text})"

/-- A literal: a digit, a `K` word, or any word. -/
def genLiteral : Gen Nat :=
  Gen.choice [Gen.nat (.constant 0 9), Gen.nat (.exponential 0 (2 ^ 64 - 1)),
    Gen.nat (.exponential 0 (2 ^ 128 - 1)), Gen.nat (.exponential 0 (2 ^ 192 - 1))]

def genBody : Nat → Gen Body
  | 0 => Gen.choice [pure .a, pure .b, .lit <$> genLiteral]
  | depth + 1 => Gen.choice [pure .a, pure .b, .lit <$> genLiteral,
      .add <$> genBody depth <*> genBody depth, .mul <$> genBody depth <*> genBody depth]

/-! ## The program, written and evaluated together -/

/-- What is known while `main` is written: its lines, the names bound with their words and whether
each is a runtime cell (the result of a call or of a heap read) and not a folded constant, the heap
cells used, and the names used. -/
structure Scope where
  lines : Array String := #[]
  names : Array (String × E × Bool) := #[]
  cells : Nat := 0
  fresh : Nat := 0
  /-- The prover's witness streams a `hint_witness` program pops, a name's entries in pop order. -/
  witness : List (String × List (List E)) := []

def Scope.bind (s : Scope) (line : String) (value : E) (runtime : Bool) : Scope :=
  { s with lines := s.lines.push line, fresh := s.fresh + 1,
           names := s.names.push (s!"v{s.fresh}", value, runtime) }

/-- A name bound so far. -/
def genName (s : Scope) : Gen (String × E × Bool) := do
  let i ← Gen.nat (.constant 0 (s.names.size - 1))
  pure (s.names.getD i ("v0", 0, false))

/-- An operand: a name, or a literal. -/
def genOperand (s : Scope) : Gen (String × E) :=
  Gen.frequency [(3, (fun x ↦ (x.1, x.2.1)) <$> genName s),
    (1, (fun n ↦ (toString n, word n)) <$> genLiteral)]

/-- An operand whose word lies in `K`: a Keccak cell's top limb must be zero. -/
def genKOperand (s : Scope) : Gen (String × E) := do
  let names := s.names.filter fun (_, v, _) ↦ (v.limb 2).lane == 0
  let byName : Gen (String × E) := do
    if names.isEmpty then pure ("0", 0)
    else
      let i ← Gen.nat (.constant 0 (names.size - 1))
      let (n, v, _) := names.getD i ("0", 0, false)
      pure (n, v)
  let lit : Gen (String × E) := (fun n ↦ (toString n, word n)) <$>
    Gen.choice [Gen.nat (.constant 0 9), Gen.nat (.exponential 0 (2 ^ 64 - 1)),
      Gen.nat (.exponential 0 (2 ^ 128 - 1))]
  Gen.frequency [(3, byName), (1, lit)]

/-- The helpers of a program: the plain ones, each called in a frame of its own, and the inlined
ones. -/
structure Helpers where
  plain : List Body
  inlined : List Body

/-- The prover's witness stream as the harness takes it: a name, an entry's length, and the
entry's limbs, the groups in the order the entries are popped, a name's groups its successive
entries. -/
def witnessWords (w : List (String × List (List E))) : List String :=
  w.flatMap fun (name, entries) => entries.flatMap fun values =>
    [name, toString values.length] ++ values.flatMap limbs

/-- The thirteen input cells of a `keccak(.., state=)` duplex step: the four message cells,
four zeros, and the five capacity cells, the first in cell eight, whose high limb holds no lane. -/
def duplexCells (message capacity : List E) : List E := message ++ [0, 0, 0, 0] ++ capacity

/-- The step's output cells, in the even layout: the first of them the challenge the guest reads. -/
def duplexOut (cells : List E) : List E :=
  let state : LeanVM.Semantics.KeccakState :=
    LeanVM.Semantics.stateOfCells (fun c => cells.getD c.val 0) false
  (List.finRange 13).map fun c =>
    LeanVM.Semantics.cellsOfState (LeanVM.Semantics.keccakF1600 state) false c

/-- One more statement of `main`. -/
def genStatement (helpers : Helpers) (s : Scope) : Gen Scope := do
  let v := s!"v{s.fresh}"
  let (a, x) ← genOperand s
  let (b, y) ← genOperand s
  let kind ← Gen.nat (.constant 0 34)
  match kind with
  | 0 => do
    let n ← genLiteral
    pure (s.bind s!"    {v} = {n}" (word n) false)
  | 1 => pure (s.bind s!"    {v} = {a} + {b}" (x + y) false)
  | 2 => pure (s.bind s!"    {v} = {a} * {b}" (x * y) false)
  | 3 =>
    if y = 0 then pure (s.bind s!"    {v} = {a} + {b}" (x + y) false)
    else pure (s.bind s!"    {v} = {a} / {b}" (x * y⁻¹) true)
  | 4 => pure (s.bind s!"    {v} = same({a})" x true)
  | 5 => do
    let i ← Gen.nat (.constant 0 (helpers.plain.length - 1))
    match helpers.plain[i]? with
    | some body => pure (s.bind s!"    {v} = f{i}({a}, {b})" (body.eval x y) true)
    | none => pure (s.bind s!"    {v} = same({a})" x true)
  | 6 => do
    let i ← Gen.nat (.constant 0 (helpers.inlined.length - 1))
    match helpers.inlined[i]? with
    | some body => pure (s.bind s!"    {v} = g{i}({a}, {b})" (body.eval x y) true)
    | none => pure (s.bind s!"    {v} = same({a})" x true)
  | 7 => do
    -- An unrolled loop: the name is bound again by every copy of the body.
    let count ← Gen.nat (.constant 0 4)
    let value := (List.range count).foldl (fun acc _ ↦ acc * x + y) x
    let s := s.bind s!"    {v} = same({a})" value true
    let lines := (s.lines.push s!"    for i{s.fresh} in unroll(0, {count}):").push
      s!"        {v} = {v} * {a} + {b}"
    pure { s with lines }
  | 8 => do
    -- A runtime loop over a heap buffer: cell `i + 1` from cell `i`.
    let count ← Gen.nat (.constant 1 5)
    let value := (List.range count).foldl (fun acc _ ↦ acc * x + y) x
    let h := s!"h{s.fresh}"
    let lines := s.lines ++ #[s!"    {h} = HeapBuf({count + 1})", s!"    {h}[1] = {a}",
      s!"    for i{s.fresh} in mul_range(1, GEN ** {count}):",
      s!"        {h}[i{s.fresh} * GEN] = {h}[i{s.fresh}] * {a} + {b}"]
    pure ({ s with lines }.bind s!"    {v} = {h}[GEN ** {count}]" value true)
  | 9 => do
    -- A branch on two words whose sum is in `K`; each side writes the cell the join reads.
    if (x + y).limb 1 ≠ 0 ∨ (x + y).limb 2 ≠ 0 then
      pure (s.bind s!"    {v} = {a} + {b}" (x + y) false)
    else
      let (c, z) ← genOperand s
      let (d, w) ← genOperand s
      let equal ← Gen.bool
      let taken := if (x == y) == equal then z else w
      let test := if equal then "==" else "!="
      let lines := s.lines ++ #[s!"    if same({a}) {test} same({b}):",
        s!"        r[GEN ** {s.cells}] = {c}", "    else:", s!"        r[GEN ** {s.cells}] = {d}"]
      pure ({ s with lines, cells := s.cells + 1 }.bind s!"    {v} = r[GEN ** {s.cells}]"
        taken true)
  | 10 => do
    -- An assertion that holds, of the kind the two words allow.
    let test := if x == y then "==" else "!="
    pure { s with lines := s.lines.push s!"    assert same({a}) {test} same({b})" }
  | 11 => do
    let exponent ← Gen.nat (.constant 0 6)
    pure (s.bind s!"    {v} = same({a}) ** {exponent}" (power x exponent) true)
  | 12 => do
    -- One `KECCAK`: the hash of four cells' first 64, 48, 32 or 16 bytes; a cell past them is `0`.
    let (a, x) ← genKOperand s
    let (b, y) ← genKOperand s
    let (c, z) ← genKOperand s
    let (d, w) ← genKOperand s
    let kept ← Gen.nat (.constant 1 4)
    let words := (List.zip [a, b, c, d] [x, y, z, w]).zipIdx.map fun ((name, value), i) ↦
      if i < kept then (name, value) else ("0", 0)
    let name (i : Nat) := (words.getD i ("0", 0)).1
    let (d0, d1) := digestCells (words.map (·.2)) (16 * kept)
    let k := s!"k{s.fresh}"
    let length := if kept = 4 then "" else s!", len={16 * kept}"
    let lines := s.lines ++ #[s!"    {k} = StackBuf(2)",
      s!"    keccak([{name 0}, {name 1}], [{name 2}, {name 3}], {k}{length})"]
    let s := { s with lines }.bind s!"    {v} = {k}[0]" d0 true
    pure (s.bind s!"    v{s.fresh} = {k}[1]" d1 true)
  | 13 => do
    -- `keccak_cells`: the hash of a run of cells, of several blocks, ending anywhere in its last
    -- cell, whose bytes after the end are zero.
    let count ← Gen.nat (.linear 1 20)
    let last ← Gen.nat (.constant 1 16)
    let cells ← Gen.list (.singleton count) (genKOperand s)
    let tail ← Gen.nat (.exponential 0 (2 ^ (8 * last) - 1))
    let cells := if last = 16 then cells else cells.take (count - 1) ++ [(toString tail, word tail)]
    let length := 16 * (count - 1) + last
    let (d0, d1) := digestCells (cells.map (·.2)) length
    let (run, k) := (s!"s{s.fresh}", s!"k{s.fresh}")
    let lines := s.lines ++ #[s!"    {run} = StackBuf({count})"]
      ++ (cells.zipIdx.map fun ((name, _), i) ↦ s!"    {run}[{i}] = {name}").toArray
      ++ #[s!"    {k} = StackBuf(2)",
        s!"    keccak_cells({run}, {k}{if last = 16 then "" else s!", len={length}"})"]
    let s := { s with lines }.bind s!"    {v} = {k}[0]" d0 true
    pure (s.bind s!"    v{s.fresh} = {k}[1]" d1 true)
  | 14 => do
    -- A range check in the exponent, of a power below its bound.
    let bound ← Gen.nat (.linear 1 40)
    let exponent ← Gen.nat (.constant 0 (bound - 1))
    let s := s.bind s!"    {v} = same(GEN ** {exponent})" (address exponent) true
    pure { s with lines := s.lines.push s!"    assert log({v}) < {bound}" }
  | 15 => do
    -- A dispatch on the log of a power: arm `j` is `pick(a, j)`.
    let arms ← Gen.nat (.constant 1 6)
    let taken ← Gen.nat (.constant 0 (arms - 1))
    let m := s!"m{s.fresh}"
    let lines := s.lines.push s!"    {m} = same(GEN ** {taken})"
    pure ({ s with lines }.bind
      s!"    {v} = match(log({m}), range(0, {arms}), lambda j: pick({a}, j))"
      (x * word taken + word taken) true)
  | 16 => do
    let run := s!"s{s.fresh}"
    let lines := s.lines ++ #[s!"    {run} = StackBuf(3)", s!"    {run}[0] = {a}",
      s!"    {run}[1] = {b}", s!"    {run}[2] = {run}[0] * {run}[1] + {run}[0]"]
    pure ({ s with lines }.bind s!"    {v} = {run}[2]" (x * y + x) true)
  | 17 =>
    -- Two `K` words packed into one, their membership asserted.
    if x.limb 1 ≠ 0 ∨ x.limb 2 ≠ 0 ∨ y.limb 1 ≠ 0 ∨ y.limb 2 ≠ 0 then
      pure (s.bind s!"    {v} = {a} * {b}" (x * y) false)
    else pure (s.bind s!"    {v} = pack64x2(same({a}), same({b}))"
      (E.ofLimbs (x.limb 0) (y.limb 0) 0) true)
  | 18 => do
    -- A function of two results.
    let s := s.bind s!"    {v}, v{s.fresh + 1} = two({a}, {b})" (x + y) true
    pure { s with fresh := s.fresh + 1, names := s.names.push (s!"v{s.fresh}", x * y, true) }
  | 19 => do
    -- A chain of three branches.
    let (c, z) ← genOperand s
    let (d, w) ← genOperand s
    if (x + y).limb 1 ≠ 0 ∨ (x + y).limb 2 ≠ 0 ∨ (z + w).limb 1 ≠ 0 ∨ (z + w).limb 2 ≠ 0 then
      pure (s.bind s!"    {v} = {a} * {b}" (x * y) false)
    else
      let taken := if x == y then x else if z != w then z else w
      let cell := s!"r[GEN ** {s.cells}]"
      let lines := s.lines ++ #[s!"    if same({a}) == same({b}):", s!"        {cell} = {a}",
        s!"    elif same({c}) != same({d}):", s!"        {cell} = {c}", "    else:",
        s!"        {cell} = {d}"]
      pure ({ s with lines, cells := s.cells + 1 }.bind s!"    {v} = {cell}" taken true)
  | 20 => do
    -- A runtime loop whose bound is a runtime power, its log bounded first.
    let count ← Gen.nat (.constant 0 5)
    let value := (List.range count).foldl (fun acc _ ↦ acc * x + y) x
    let (h, n, i) := (s!"h{s.fresh}", s!"n{s.fresh}", s!"i{s.fresh}")
    let lines := s.lines ++ #[s!"    {n} = same(GEN ** {count})", s!"    assert log({n}) < 16",
      s!"    {h} = HeapBuf({count + 1})", s!"    {h}[1] = {a}",
      s!"    for {i} in mul_range(1, {n}):", s!"        {h}[{i} * GEN] = {h}[{i}] * {a} + {b}"]
    pure ({ s with lines }.bind s!"    {v} = {h}[GEN ** {count}]" value true)
  | 21 => do
    -- A runtime loop left early: the cell after the last one written is still free.
    let count ← Gen.nat (.constant 1 5)
    let stop ← Gen.nat (.constant 0 count)
    let (c, z) ← genOperand s
    let value (k : Nat) := (List.range k).foldl (fun acc _ ↦ acc * x + y) x
    let (h, i) := (s!"h{s.fresh}", s!"i{s.fresh}")
    let free := if stop < count ∧ value (stop + 1) ≠ z then
      #[s!"    {h}[GEN ** {stop + 1}] = {c}"] else #[]
    let lines := s.lines ++ #[s!"    {h} = HeapBuf({count + 2})", s!"    {h}[1] = {a}",
      s!"    for {i} in mul_range(1, GEN ** {count}):", s!"        if {i} == GEN ** {stop}:",
      "            return", s!"        {h}[{i} * GEN] = {h}[{i}] * {a} + {b}"] ++ free
    pure ({ s with lines }.bind s!"    {v} = {h}[GEN ** {stop}]" (value stop) true)
  | 22 => do
    -- Compound assignment, in an unrolled loop.
    let count ← Gen.nat (.constant 0 3)
    let value := (List.range count).foldl (fun acc _ ↦ (acc + y) * x) x
    let s := s.bind s!"    {v} = same({a})" value true
    pure { s with lines := s.lines ++ #[s!"    for i{s.fresh} in unroll(0, {count}):",
      s!"        {v} += {b}", s!"        {v} *= {a}"] }
  | 23 => do
    -- A global constant and an element of a constant array, as values.
    let index ← Gen.nat (.constant 0 2)
    pure (s.bind s!"    {v} = same({a}) * TABLE[{index}] + SIZE"
      (x * word ([5, 7, 2 ^ 64 + 11].getD index 0) + word 3) true)
  | 24 => do
    -- Integer arithmetic asked for in a value position.
    let m ← Gen.nat (.constant 0 9)
    let n ← Gen.nat (.constant 0 9)
    pure (s.bind s!"    {v} = same({a}) + const({m} * {n} + {m})" (x + word (m * n + m)) true)
  | 25 => do
    -- A hash of heap slices.
    let (a, x) ← genKOperand s
    let (b, y) ← genKOperand s
    let (c, z) ← genKOperand s
    let (d, w) ← genKOperand s
    let (d0, d1) := digestCells [x, y, z, w] 64
    let (h, k) := (s!"h{s.fresh}", s!"k{s.fresh}")
    let lines := s.lines ++ #[s!"    {h} = HeapBuf(4)", s!"    {h}[1] = {a}", s!"    {h}[GEN] = {b}",
      s!"    {h}[GEN ** 2] = {c}", s!"    {h}[GEN ** 3] = {d}", s!"    {k} = StackBuf(2)",
      s!"    keccak({h}[0:2], {h}[2:4], {k})"]
    let s := { s with lines }.bind s!"    {v} = {k}[0]" d0 true
    pure (s.bind s!"    v{s.fresh} = {k}[1]" d1 true)
  | 26 => do
    -- A hash of two slices of a stack run into a third.
    let (a, x) ← genKOperand s
    let (b, y) ← genKOperand s
    let (c, z) ← genKOperand s
    let (d, w) ← genKOperand s
    let (d0, d1) := digestCells [x, y, z, w] 64
    let t := s!"t{s.fresh}"
    let lines := s.lines ++ #[s!"    {t} = StackBuf(6)", s!"    {t}[0] = {a}", s!"    {t}[1] = {b}",
      s!"    {t}[2] = {c}", s!"    {t}[3] = {d}", s!"    keccak({t}[0:2], {t}[2:4], {t}[4:6])"]
    let s := { s with lines }.bind s!"    {v} = {t}[4]" d0 true
    pure (s.bind s!"    v{s.fresh} = {t}[5]" d1 true)
  | 27 => do
    -- A hash of 128 bytes: four words and a tail of four cells.
    let (a, x) ← genKOperand s
    let (b, y) ← genKOperand s
    let words ← Gen.list (.singleton 6) (genKOperand s)
    let cells := [(a, x), (b, y)] ++ words
    let (d0, d1) := digestCells (cells.map (·.2)) 128
    let name (i : Nat) := (cells.getD i ("0", 0)).1
    let (t, k) := (s!"t{s.fresh}", s!"k{s.fresh}")
    let lines := s.lines ++ #[s!"    {t} = StackBuf(4)", s!"    {t}[0] = {name 4}",
      s!"    {t}[1] = {name 5}", s!"    {t}[2] = {name 6}", s!"    {t}[3] = {name 7}",
      s!"    {k} = StackBuf(2)",
      s!"    keccak([{name 0}, {name 1}], [{name 2}, {name 3}], {k}, tail={t}[0:4])"]
    let s := { s with lines }.bind s!"    {v} = {k}[0]" d0 true
    pure (s.bind s!"    v{s.fresh} = {k}[1]" d1 true)
  | 29 => do
    -- A hash of two block pairs, zero-padded to whole blocks, continued from its state: 17 cells
    -- absorbed with `final=0`, two more into the digest of 304 bytes.
    let cells ← Gen.list (.singleton 19) (genKOperand s)
    let (n17, _) := cells.getD 17 ("0", 0)
    let (n18, _) := cells.getD 18 ("0", 0)
    let (d0, d1) := digestCells (cells.map (·.2)) 304
    let (pair, st, k) := (s!"s{s.fresh}", s!"t{s.fresh}", s!"k{s.fresh}")
    let lines := s.lines ++ #[s!"    {pair} = StackBuf(17)"]
      ++ (cells.take 17 |>.zipIdx.map fun ((name, _), i) => s!"    {pair}[{i}] = {name}").toArray
      ++ #[s!"    {st} = StackBuf(13)", s!"    keccak_cells({pair}, {st}, final=0)",
        s!"    {k} = StackBuf(2)", s!"    keccak_cells([{n17}, {n18}], {k}, state={st})"]
    let s := { s with lines }.bind s!"    {v} = {k}[0]" d0 true
    pure (s.bind s!"    v{s.fresh} = {k}[1]" d1 true)
  | 30 => do
    -- A hash of five cells: the message's last cell in the tail, the cells past `len` literal zero.
    let (a, x) ← genKOperand s
    let (b, y) ← genKOperand s
    let (c, z) ← genKOperand s
    let (k0, x0) ← genKOperand s
    let (k1, x1) ← genKOperand s
    let (d0, d1) := digestCells [x, y, z, x0, x1] 80
    let (kids, k) := (s!"k{s.fresh}", s!"h{s.fresh}")
    let lines := s.lines ++ #[s!"    {kids} = StackBuf(2)", s!"    {kids}[0] = {k0}",
      s!"    {kids}[1] = {k1}", s!"    {k} = StackBuf(2)",
      s!"    keccak([{a}, {b}], [{c}, {kids}[0]], {k}, tail=[{kids}[1], 0, 0, 0], len=80)"]
    let s := { s with lines }.bind s!"    {v} = {k}[0]" d0 true
    pure (s.bind s!"    v{s.fresh} = {k}[1]" d1 true)
  | 31 => do
    -- Two duplex steps: the transcript's capacity carried between them, the challenge each step's
    -- first cell.
    let (s0, w0) ← genKOperand s
    let (s1, w1) ← genKOperand s
    let (s2, w2) ← genKOperand s
    let (s3, w3) ← genKOperand s
    let (s4, w4) ← genKOperand s
    let (p0, v0) ← genKOperand s
    let (p1, v1) ← genKOperand s
    let out1 := duplexOut (duplexCells [v0, v1, 0, 0] [w0, w1, w2, w3, w4])
    let out2 := duplexOut (duplexCells [0, 0, 0, 0] (out1.drop 8))
    let (d0, d1) := (out1.getD 0 0, out2.getD 0 0)
    let (seed, rate, sp, nxt) := (s!"s{s.fresh}", s!"t{s.fresh}", s!"u{s.fresh}", s!"w{s.fresh}")
    let lines := s.lines ++ #[s!"    {seed} = StackBuf(13)",
      s!"    {seed}[8] = {s0}", s!"    {seed}[9] = {s1}", s!"    {seed}[10] = {s2}",
      s!"    {seed}[11] = {s3}", s!"    {seed}[12] = {s4}",
      s!"    {rate} = StackBuf(2)", s!"    {rate}[0] = {p0}", s!"    {rate}[1] = {p1}",
      s!"    {sp} = StackBuf(13)", s!"    keccak({rate}[0:2], [0, 0], {sp}, state={seed})",
      s!"    {nxt} = StackBuf(13)", s!"    keccak([0, 0], [0, 0], {nxt}, state={sp})"]
    let s := { s with lines }.bind s!"    {v} = {sp}[0]" d0 true
    pure (s.bind s!"    v{s.fresh} = {nxt}[0]" d1 true)
  | 32 => do
    -- A run of cells through a call: in through a `StackBuf` parameter, out through a `StackBuf`
    -- return, and the product of its cells through a scalar return.
    let (b0, x0) ← genOperand s
    let (b1, x1) ← genOperand s
    let (b, r) := (s!"b{s.fresh}", s!"r{s.fresh}")
    let lines := s.lines ++ #[s!"    {b} = StackBuf(2)", s!"    {b}[0] = {b0}",
      s!"    {b}[1] = {b1}", s!"    {r} = swap({b})"]
    let s := { s with lines }.bind s!"    {v} = {r}[0]" x1 true
    let s := s.bind s!"    v{s.fresh} = {r}[1]" x0 true
    pure (s.bind s!"    v{s.fresh} = dot({b})" (x0 * x1) true)
  | 33 => do
    -- Prover-supplied values: two entries of a stream the program pins by asserts, a heap slice
    -- of another, and the first stream's second entry in a fourth cell.
    let w0 ← genLiteral
    let w1 ← genLiteral
    let w2 ← genLiteral
    let w3 ← genLiteral
    let w4 ← genLiteral
    let w5 ← genLiteral
    let (sb, hb, q) := (s!"h{s.fresh}", s!"q{s.fresh}", String.singleton '"')
    let lines := s.lines ++ #[s!"    {sb} = StackBuf(2)", s!"    hint_witness({sb}, {q}r{q})",
      s!"    assert {sb}[0] == {literal (word w0)}",
      s!"    assert {sb}[1] == {literal (word w1)}",
      s!"    {hb} = HeapBuf(4)", s!"    hint_witness({hb}[0:3], {q}h{q})",
      s!"    assert {hb}[1] == {literal (word w2)}",
      s!"    assert {hb}[GEN] == {literal (word w3)}",
      s!"    assert {hb}[GEN ** 2] == {literal (word w4)}",
      s!"    hint_witness({hb}[3:4], {q}r{q})",
      s!"    assert {hb}[GEN ** 3] == {literal (word w5)}"]
    let s := { s with lines }.bind s!"    {v} = {sb}[0]" (word w0) true
    let s := s.bind s!"    v{s.fresh} = {hb}[GEN ** 2]" (word w4) true
    pure { s with witness := s.witness ++
      [("r", [[word w0, word w1], [word w5]]), ("h", [[word w2, word w3, word w4]])] }
  | 34 => do
    -- A function that calls itself at runtime, a g-power counting down by division: one frame
    -- per call.
    let count ← Gen.nat (.constant 1 6)
    let (x0, i0) ← genOperand s
    let (a0, m0) ← genOperand s
    let (c0, b0) ← genOperand s
    let value := (List.range count).foldl (fun acc _ => acc * m0 + b0) i0
    pure (s.bind s!"    {v} = rec(GEN ** {count}, {x0}, {a0}, {c0})" value true)
  | _ => do
    -- `keccak_cells` of words named in a list, read where they lie.
    let words ← Gen.list (.linear 1 12) (genKOperand s)
    let (d0, d1) := digestCells (words.map (·.2)) (16 * words.length)
    let k := s!"k{s.fresh}"
    let lines := s.lines ++ #[s!"    {k} = StackBuf(2)",
      s!"    keccak_cells([{", ".intercalate (words.map (·.1))}], {k})"]
    let s := { s with lines }.bind s!"    {v} = {k}[0]" d0 true
    pure (s.bind s!"    v{s.fresh} = {k}[1]" d1 true)

/-- A statement that cannot hold, which an execution must refuse. -/
def genFalse (s : Scope) : Gen (Array String) := do
  let (a, x) ← genKOperand s
  let (b, y) ← genKOperand s
  let kind ← Gen.nat (.constant 0 3)
  let test := if x == y then "!=" else "=="
  match kind with
  | 0 => pure #[s!"    assert same({a}) {test} same({b})"]
  | 1 => do
    let bound ← Gen.nat (.linear 1 30)
    let over ← Gen.nat (.constant 0 5)
    pure #[s!"    assert log(same(GEN ** {bound + over})) < {bound}"]
  | 2 =>
    -- Two stores of different words into one cell.
    if x == y then pure #[s!"    assert same({a}) {test} same({b})"]
    else pure #[s!"    r[GEN ** {16}] = {a}", s!"    r[GEN ** {16}] = {b}"]
  | _ => do
    -- A hash into a cell that already holds another word.
    let (d0, _) := digestCells [x, y, x, y] 64
    pure #["    wrong = StackBuf(2)", s!"    wrong[0] = {literal (d0 + 1)}",
      s!"    keccak([{a}, {b}], [{a}, {b}], wrong)"]

/-- A program: its source, the two words it publishes, and the witness streams its
`hint_witness` calls pop, a name's entries in pop order. -/
structure Program where
  source : String
  published : E × E
  witness : List (String × List (List E)) := []

/-- The most heap cells the branches of a program use. -/
def branchCells : Nat := 16

/-- A program; with `refused`, one whose last statement before it publishes cannot hold. -/
def genProgramThat (refused : Bool) : Gen Program := do
  let plain ← Gen.list (.linear 1 2) (genBody 2)
  let inlined ← Gen.list (.linear 1 2) (genBody 2)
  -- A public input half is 128 bits; keep one such value in scope to publish.
  let first ← Gen.nat (.exponential 0 (2 ^ 128 - 1))
  let start : Scope := ({} : Scope).bind s!"    v0 = {first}" (word first) false
  let count ← Gen.nat (.linear 1 14)
  let scope ← (List.range count).foldlM (fun s _ ↦
    if s.cells < branchCells then genStatement ⟨plain, inlined⟩ s else pure s) start
  let false_ ← if refused then genFalse scope else pure #[]
  -- Publish two names whose words fit a public input half.
  let publicNames := scope.names.filter fun (_, v, _) ↦ (v.limb 2).lane == 0
  let pickPublic : Gen (String × E × Bool) := do
    if publicNames.isEmpty then genName scope
    else
      let i ← Gen.nat (.constant 0 (publicNames.size - 1))
      pure (publicNames.getD i ("v0", 0, false))
  let (a, x, _) ← pickPublic
  let (b, y, _) ← pickPublic
  let functions (prefix_ : String) (decorator : List String) (bodies : List Body) :=
    bodies.zipIdx.flatMap fun (body, i) ↦
      decorator ++ [s!"def {prefix_}{i}(a, b):", s!"    return {body.text}", ""]
  let lines := ["from snark_lib import *", "", "SIZE = 3", "TABLE = [5, 7, 18446744073709551627]",
      "", "def same(a):", "    return a", "", "def two(a, b):", "    return a + b, a * b", "",
      "def pick(a, k: Const):", "    return a * k + k", "",
      "@inline", "def pack64x2(a, b):", "    assert_in_k(a, b)",
      "    return a + 18446744073709551616 * b", "",
      "def swap(s: StackBuf(2)):", "    t = StackBuf(2)", "    t[0] = s[1]", "    t[1] = s[0]",
      "    return t", "", "def dot(s: StackBuf(2)):", "    return s[0] * s[1]", "",
      "def rec(i, acc, a, b):", "    if i == GEN ** 0:", "        return acc",
      "    return rec(i / (GEN ** 1), acc * a + b, a, b)", ""]
    ++ functions "f" [] plain ++ functions "g" ["@inline"] inlined
    ++ ["def main():", s!"    r = HeapBuf({branchCells + 1})"] ++ scope.lines.toList
    ++ false_.toList
    ++ ["    p = GEN ** 0", s!"    p[1] = {a}", s!"    p[GEN] = {b}", "    return", ""]
  pure ⟨"\n".intercalate lines, (x, y), scope.witness⟩

def genProgram : Gen Program := genProgramThat false

/-! ## The property -/

/-- The program runs on the words the Lean field gives it, on no others, and the prover proves
it. -/
def compiles (rust : Driver) (dir : System.FilePath) : Property IO := propertyM do
  let program ← forAllWith (fun p ↦
    s!"{p.source}\n# publishes {literal p.published.1}, {literal p.published.2}") genProgram
  let wrong ← forAll (Gen.nat (.exponential 1 (2 ^ 192 - 1)))
  let second ← forAll Gen.bool
  pure do
    let path := (dir / "program.py").toString
    evalIO (IO.FS.writeFile path program.source)
    let (x, y) := program.published
    let has (text : String) : Bool := 1 < (program.source.splitOn text).length
    cover 1 "hint witness" (!program.witness.isEmpty)
    cover 20 "keccak" (has "keccak(")
    cover 20 "keccak_cells" (has "keccak_cells(")
    cover 5 "runtime loop" (has "for ")
    classify "match dispatch" (has "match(")
    cover 2 "runtime recursion" (has "rec(GEN")
    classify "branch" (has "if ")
    classify "published words are both zero"
      (x.c0.lane == 0 && x.c1.lane == 0 && x.c2.lane == 0 &&
        y.c0.lane == 0 && y.c1.lane == 0 && y.c2.lane == 0)
    classify "published words differ" (x != y)
    classify "second public word tampered" second
    classify "first public word tampered" !second
    let input := limbs x ++ limbs y
    let other := if second then limbs x ++ limbs (y + word wrong) else limbs (x + word wrong) ++ limbs y
    (← rust.ask (["exec", path] ++ input ++ witnessWords program.witness)) === "ok"
    let refused ← rust.ask (["exec", path] ++ other ++ witnessWords program.witness)
    ensure (refused.startsWith "execute-error") s!"another public input: {refused}"
    -- A hinted value the prover gives wrongly is refused: the entry is the program's own.
    match program.witness with
    | (name, entries) :: _ =>
      match entries with
      | entry :: _ =>
        match entry with
        | value :: rest =>
          let values := (value + word wrong) :: rest
          let tampered := program.witness.map fun (n, es) =>
            if n == name then (n, values :: es.tail) else (n, es)
          let refused ← rust.ask (["exec", path] ++ input ++ witnessWords tampered)
          ensure (refused.startsWith "execute-error") s!"a wrong witness: {refused}"
        | [] => pure ()
      | [] => pure ()
    | [] => pure ()
    let proved ← rust.ask (["prove", path] ++ input ++ witnessWords program.witness)
    ensure (proved.startsWith "ok ") s!"the prover: {proved}"

/-- A program with a statement that cannot hold is refused, on the words it would publish. -/
def refuses (rust : Driver) (dir : System.FilePath) : Property IO := propertyM do
  let program ← forAllWith (fun p ↦ s!"{p.source}\n# witness {
    p.witness.map fun (name, entries) ↦ (name, entries.map (List.map literal))}")
    (genProgramThat true)
  pure do
    let path := (dir / "refused.py").toString
    evalIO (IO.FS.writeFile path program.source)
    let has (text : String) : Bool := 1 < (program.source.splitOn text).length
    classify "hint witness" (!program.witness.isEmpty)
    classify "hash in the refusing program" (has "keccak")
    let (x, y) := program.published
    let outcome ← rust.ask (["exec", path] ++ limbs x ++ limbs y ++ witnessWords program.witness)
    annotate outcome
    ensure (outcome.startsWith "execute-error" || outcome.startsWith "panic")
      "a statement that cannot hold was executed"

/-! ## The two verifiers on the proofs of generated programs -/

/-- Where a proof's files are altered, and to what. -/
inductive File where
  | proof
  | publicInput
  | bytecode
  deriving Repr, BEq

structure Alteration where
  file : File
  /-- A position, reduced modulo the file's length. -/
  position : Nat
  byte : UInt8
  deriving Repr

/-- An alteration: mostly of the proof, near its start, where the scalars are, or anywhere. -/
def genAlteration : Gen Alteration := do
  let file ← Gen.frequency [(4, pure .proof), (2, pure .publicInput), (2, pure .bytecode)]
  let position ← Gen.choice [Gen.nat (.linear 0 4000), Gen.nat (.exponential 0 (2 ^ 24))]
  pure ⟨file, position, ← Gen.integral (.constant 0 255)⟩

/-- The file's bytes altered. -/
def alter (alterations : List Alteration) (file : File) (bytes : ByteArray) : ByteArray :=
  alterations.foldl (fun bytes a ↦
    if a.file == file && bytes.size ≠ 0 then bytes.set! (a.position % bytes.size) a.byte else bytes)
    bytes

/-- The Lean verifier's verdict on a proof's files (`lake exe leanvm-verify`). -/
def leanAccepts (bytecode publicInput proof : String) : IO Bool := do
  let out ← IO.Process.output
    { cmd := ".lake/build/bin/leanvm-verify", args := #[bytecode, publicInput, proof] }
  pure (out.exitCode == 0)

/-- The proof of a generated program is accepted by the statement's verifier, compiled, and by the
Rust one; and on the proof, the public input or the bytecode altered, the two give the same
verdict. The Lean verifier is the one proved sound: a proof it refuses and the Rust accepts is what
no theorem covers. -/
def verifiers (rust verifier : Driver) (dir : System.FilePath) : Property IO := propertyM do
  let program ← forAllWith (fun p ↦
    s!"{p.source}\n# publishes {literal p.published.1}, {literal p.published.2}") genProgram
  let alterations ← forAll (Gen.list (.linear 1 3) genAlteration)
  pure do
    let alteredFile (f : File) : Bool := alterations.any (fun a ↦ a.file == f)
    cover 20 "proof altered" (alteredFile .proof)
    classify "public input altered" (alteredFile .publicInput)
    cover 10 "bytecode altered" (alteredFile .bytecode)
    classify "only the proof altered" (alteredFile .proof && !alteredFile .publicInput &&
      !alteredFile .bytecode)
    let file (name : String) : String := (dir / name).toString
    evalIO (IO.FS.writeFile (file "verified.py") program.source)
    let (x, y) := program.published
    let exported ← rust.ask
      (["export", file "verified.py"] ++ limbs x ++ limbs y ++ [dir.toString]
        ++ witnessWords program.witness)
    ensure (exported.startsWith "ok ") s!"the prover: {exported}"
    let honest := [file "bytecode.bin", file "public_input.bin", file "proof.bin"]
    (← verifier.ask honest) === "accept"
    ensure (← evalIO (leanAccepts (file "bytecode.bin") (file "public_input.bin") (file "proof.bin")))
      "the Lean verifier refuses the Rust prover's proof"
    for (name, target) in [("bytecode.bin", File.bytecode), ("public_input.bin", .publicInput),
        ("proof.bin", .proof)] do
      let bytes ← evalIO (IO.FS.readBinFile (file name))
      evalIO (IO.FS.writeBinFile (file ("altered-" ++ name)) (alter alterations target bytes))
    let altered := ["altered-bytecode.bin", "altered-public_input.bin", "altered-proof.bin"].map file
    let rustVerdict ← verifier.ask altered
    annotate s!"the Rust verifier, altered: {rustVerdict}"
    let leanVerdict ← evalIO (leanAccepts (altered.getD 0 "") (altered.getD 1 "") (altered.getD 2 ""))
    classify "the Rust verifier accepts altered" (rustVerdict == "accept")
    classify "both verifiers accept altered" (rustVerdict == "accept" && leanVerdict)
    classify "both verifiers refuse altered" (rustVerdict != "accept" && !leanVerdict)
    (rustVerdict == "accept") === leanVerdict

/-! ## The front end in Lean against the compiler -/

namespace Front

open LeanVM.Guest

/-- A value as Rust's derived `Debug` prints it on one line. -/
inductive Printed where
  | number (n : Nat)
  | text (s : String)
  /-- `Name`, `Name(a, b)`, and `(a, b)` under the empty name. -/
  | tuple (name : String) (items : List Printed)
  /-- `Name { field: a }`. -/
  | fields (name : String) (items : List (String × Printed))
  | list (items : List Printed)
  deriving Repr, Inhabited

/-- A reader of a text: its characters, and the place in them. -/
abbrev Reader := ReaderT (Array Char) (StateT Nat (Except String))

def peek : Reader (Option Char) := do return (← read)[← get]?

def advance : Reader Unit := modify (· + 1)

partial def blanks : Reader Unit := do
  if (← peek) == some ' ' then
    advance
    blanks

/-- The characters `keep` holds for, from here. -/
partial def span (keep : Char → Bool) (found : String := "") : Reader String := do
  match ← peek with
  | some c => if keep c then advance *> span keep (found.push c) else pure found
  | none => pure found

def expect (c : Char) : Reader Unit := do
  blanks
  if (← peek) == some c then advance else throw s!"no `{c}` at character {← get}"

/-- A string literal's characters after its opening quote, the escapes `Debug` writes read back. -/
partial def quoted (found : String := "") : Reader String := do
  let c ← peek
  advance
  match c with
  | none => throw "a string without its end"
  | some '"' => pure found
  | some '\\' =>
    let escaped ← peek
    advance
    match escaped with
    | some 'n' => quoted (found.push '\n')
    | some 't' => quoted (found.push '\t')
    | some 'r' => quoted (found.push '\r')
    | some '0' => quoted (found.push (Char.ofNat 0))
    | some 'u' =>
      expect '{'
      let digits ← span (· != '}')
      expect '}'
      let code := digits.foldl (fun n d ↦ 16 * n + (if d.isDigit then d.toNat - '0'.toNat
        else d.toLower.toNat - 'a'.toNat + 10)) 0
      quoted (found.push (Char.ofNat code))
    | some other => quoted (found.push other)
    | none => throw "a string without its end"
  | some other => quoted (found.push other)

mutual
/-- One value. -/
partial def value : Reader Printed := do
  blanks
  match ← peek with
  | some '"' => advance *> .text <$> quoted
  | some '[' => advance *> .list <$> items ']'
  | some '(' => advance *> .tuple "" <$> items ')'
  | some c =>
    if c.isDigit then
      return .number (← span Char.isDigit).toNat!
    if !(c.isAlpha || c == '_') then throw s!"no value at character {← get}"
    let name ← span fun c ↦ c.isAlphanum || c == '_'
    blanks
    match ← peek with
    | some '(' => advance *> .tuple name <$> items ')'
    | some '{' => advance *> .fields name <$> named
    | _ => pure (.tuple name [])
  | none => throw "no value at the end"

/-- Values between commas, up to the closing character. -/
partial def items (close : Char) : Reader (List Printed) := do
  blanks
  if (← peek) == some close then
    advance
    return []
  let first ← value
  blanks
  if (← peek) == some ',' then advance
  (first :: ·) <$> items close

/-- Named fields between commas, up to the closing brace. -/
partial def named : Reader (List (String × Printed)) := do
  blanks
  if (← peek) == some '}' then
    advance
    return []
  let name ← span fun c ↦ c.isAlphanum || c == '_'
  expect ':'
  let first ← value
  blanks
  if (← peek) == some ',' then advance
  ((name, first) :: ·) <$> named
end

/-- A `Debug` print, read. -/
def printed (text : String) : Except String Printed := do
  let characters := text.toList.toArray
  let (found, place) ← (value.run characters).run 0
  if place < characters.size then throw s!"more after the value, at character {place}"
  pure found

/-! ### The compiler's syntax tree (`ast.rs`) as the front end's (`Source.lean`)

The correspondence `scripts/guest-export` writes the guest's source by (`export/source.rs`). -/

partial def expr : Printed → Except String Source.Expr
  | .tuple "Lit" [.number n] => pure (.lit n)
  | .tuple "WideLit" [.fields "E" [("c0", .number c0), ("c1", .number c1), ("c2", .number c2)]] =>
    pure (.wide c0 c1 c2)
  | .tuple "Gen" [] => pure .gen
  | .tuple "GPow" [.number k] => pure (.gpow k)
  | .tuple "GenPow" [e] => .genPow <$> expr e
  | .tuple "Pow" [b, e] => .pow <$> expr b <*> expr e
  | .tuple "Var" [.text x] => pure (.var x)
  | .tuple "Add" [a, b] => .add <$> expr a <*> expr b
  | .tuple "Mul" [a, b] => .mul <$> expr a <*> expr b
  | .tuple "Sub" [a, b] => .sub <$> expr a <*> expr b
  | .tuple "Div" [a, b] => .div <$> expr a <*> expr b
  | .tuple "Mod" [a, b] => .mod <$> expr a <*> expr b
  | .tuple "FieldDiv" [a, b] => .fdiv <$> expr a <*> expr b
  | .tuple "Call" [.text f, .list args] => .call f <$> args.mapM expr
  | .tuple "HeapBuf" [.number n] => pure (.heapBuf n)
  | .tuple "HeapBufDyn" [e] => .heapBufDyn <$> expr e
  | .tuple "StackBuf" [.number n] => pure (.stackBuf n)
  | .tuple "Index" [a, i] => .index <$> expr a <*> expr i
  | .tuple "Slice" [a, lo, hi] => .slice <$> expr a <*> expr lo <*> expr hi
  | .tuple "ListLit" [.list es] => .list <$> es.mapM expr
  | .tuple "ListComp" [body, .text var, lo, hi] =>
    (.listComp · var · ·) <$> expr body <*> expr lo <*> expr hi
  | other => throw s!"no expression: {repr other}"

def flag : Printed → Except String Bool
  | .tuple "true" [] => pure true
  | .tuple "false" [] => pure false
  | other => throw s!"no boolean: {repr other}"

def name : Printed → Except String String
  | .text s => pure s
  | other => throw s!"no name: {repr other}"

partial def stmt : Printed → Except String Source.Stmt
  | .fields "Stmt" [("line", .number line), ("kind", kind)] => .mk line <$> (match kind with
    | .tuple "Let" [.text x, e] => .let_ x <$> expr e
    | .tuple "LetTuple" [.list xs, .text f, .list args] =>
      (.letTuple · f ·) <$> xs.mapM name <*> args.mapM expr
    | .tuple "AssertEq" [a, b] => .assertEq <$> expr a <*> expr b
    | .tuple "AssertNe" [a, b] => .assertNe <$> expr a <*> expr b
    | .tuple "AssertLt" [e, .tuple "Const" [.number k]] => (.assertLt · (.const k)) <$> expr e
    | .tuple "AssertLt" [e, .tuple "Runtime" [bound]] =>
      (fun e bound ↦ .assertLt e (.runtime bound)) <$> expr e <*> expr bound
    | .tuple "Call" [.text f, .list args] => .call f <$> args.mapM expr
    | .fields "HintWitness" [("dest", dest), ("name", .text stream)] =>
      (.hintWitness · stream) <$> expr dest
    | .fields "LetHintWitness" [("name", .text x), ("stream", .text stream)] =>
      pure (.letHintWitness x stream)
    | .fields "Print" [("label", .text label), ("value", e)] => .print label <$> expr e
    | .fields "If" [("eq", eq), ("lhs", lhs), ("rhs", rhs), ("then", .list thn),
        ("els", .list els), ("force_const", forced)] =>
      (fun eq lhs rhs thn els forced ↦ .ite eq lhs rhs thn els forced) <$> flag eq <*> expr lhs
        <*> expr rhs <*> thn.mapM stmt <*> els.mapM stmt <*> flag forced
    | .fields "Match" [("targets", .list targets), ("x", x), ("arms", .list arms)] =>
      (fun targets x arms ↦ .match_ targets x arms) <$> targets.mapM expr <*> expr x
        <*> arms.mapM expr
    | .tuple "Store" [a, i, v] => .store <$> expr a <*> expr i <*> expr v
    | .fields "For" [("var", .text var), ("lo", .number lo),
        ("hi", .tuple "Const" [.number k]), ("body", .list body)] =>
      .for_ var lo (.const k) <$> body.mapM stmt
    | .fields "For" [("var", .text var), ("lo", .number lo),
        ("hi", .tuple "Runtime" [bound]), ("body", .list body)] =>
      (fun bound body ↦ .for_ var lo (.runtime bound) body) <$> expr bound <*> body.mapM stmt
    | .fields "Unroll" [("var", .text var), ("lo", lo), ("hi", hi), ("body", .list body)] =>
      .unroll var <$> expr lo <*> expr hi <*> body.mapM stmt
    | .tuple "Return" [.list es] => .ret <$> es.mapM expr
    | .tuple "CallIfNe" [a, b, .text f, .list args] =>
      (.callIfNe · · f ·) <$> expr a <*> expr b <*> args.mapM expr
    | other => throw s!"no statement: {repr other}")
  | other => throw s!"no statement: {repr other}"

def shape : Printed → Except String Source.Shape
  | .tuple "Scalar" [] => pure .scalar
  | .tuple "StackBuf" [.number n] => pure (.stackBuf n)
  | other => throw s!"no shape: {repr other}"

def param : Printed → Except String Source.Param
  | .fields "Param" [("name", .text x), ("kind", .tuple "Const" [])] => pure ⟨x, .const⟩
  | .fields "Param" [("name", .text x), ("kind", .tuple "Runtime" [s])] =>
    (⟨x, .runtime ·⟩) <$> shape s
  | other => throw s!"no parameter: {repr other}"

def func : Printed → Except String Source.Func
  | .fields "Func" [("name", .text f), ("params", .list params), ("return_shapes", .list shapes),
      ("body", .list body), ("inline", inline)] =>
    (fun params shapes body inline ↦ ⟨f, params, shapes, body, inline⟩) <$> params.mapM param
      <*> shapes.mapM shape <*> body.mapM stmt <*> flag inline
  | other => throw s!"no function: {repr other}"

def constArray : Printed → Except String (String × List (Nat × Nat × Nat))
  | .tuple "" [.text x, .list words] =>
    (x, ·) <$> words.mapM fun
      | .fields "E" [("c0", .number c0), ("c1", .number c1), ("c2", .number c2)] =>
        pure (c0, c1, c2)
      | other => throw s!"no word: {repr other}"
  | other => throw s!"no constant array: {repr other}"

/-- The program of a syntax tree's print. -/
def program (text : String) : Except String Source.Program := do
  match ← printed text with
  | .fields "Ast" [("funcs", .list funcs), ("const_arrays", .list arrays)] =>
    return ⟨← funcs.mapM func, ← arrays.mapM constArray⟩
  | other => throw s!"no program: {repr other}"

/-! ### One change to a program's source -/

/-- Whether a character is of a name or of a number. -/
def wordCharacter (c : Char) : Bool := c.isAlphanum || c == '_'

/-- A line cut into its names, its numbers, and every other character alone. -/
def tokens (line : String) : List String :=
  (line.toList.splitBy fun a b ↦ wordCharacter a && wordCharacter b).map String.ofList

def isNumber (token : String) : Bool := token.front.isDigit

/-- A name of the program's own, not a word of the language. -/
def isName (token : String) : Bool :=
  (token.front.isAlpha || token.front == '_') && !(["def", "return", "if", "elif", "else", "for",
    "in", "assert", "lambda", "from", "import", "snark_lib", "inline"].contains token)

def has (line part : String) : Bool := 1 < (line.splitOn part).length

/-- A line no change touches: a loop's bound and the recursion's count, so that a changed program
still ends. -/
def guarded (line : String) : Bool :=
  ["mul_range", "rec(", "if i == GEN ** 0:", "return acc"].any (has line)

/-- The tokens `keep` holds for: each one's line and its place in the line. -/
def places (lines : List String) (keep : String → Bool) : Array (Nat × Nat) :=
  (lines.zipIdx.flatMap fun (line, i) ↦
    if guarded line then []
    else (tokens line).zipIdx.filterMap fun (token, j) ↦ if keep token then some (i, j) else none
  ).toArray

/-- The numbers a rule's bound may lie at, and the two beside `n`; none between a small count and
`2^32`, where a buffer or an unrolling of that size compiles, and takes long. -/
def boundNumbers (n : Nat) : List Nat :=
  [0, 1, 2, n - 1, n + 1, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 128 - 1, 2 ^ 128,
    2 ^ 192 - 1, 2 ^ 192]

/-- An operator, and the one written in its place. -/
def operators : Array (String × String) :=
  #[(" + ", " * "), (" * ", " + "), (" + ", " - "), (" * ", " / "), (" / ", " * "),
    (" == ", " != "), (" != ", " == "), (" ** ", " * "), (" * ", " ** "), (" += ", " *= "),
    (" < ", " == "), ("[0]", "[0:1]"), ("[0:2]", "[0:3]"), ("len=", "tail="), (", final=0", "")]

/-- A line that names no cell: a change in it changes words, and no address. -/
def namesNoCell (line : String) : Bool :=
  !(["[", "Buf(", "GEN", "for ", "keccak", "hint_", "log(", "addr("].any (has line))

/-- Functions to add before `main`, and statements to add in it: each at a rule by which the
compiler refuses a program, or just inside it. -/
def atRules : Array (List String × List String) :=
  let run (n : Nat) := [s!"    w9 = StackBuf({n})"] ++
    (List.range n).map fun i ↦ s!"    w9[{i}] = v0"
  let idot := ["@inline", "def idot(s: StackBuf(2)):", "    return s[0] * s[1]", ""]
  let must := ["def must(a, b):", "    assert a == b", "    return a", ""]
  let arm (count : Nat) (call : String) :=
    s!"match(log(same(GEN ** 1)), range(0, {count}), lambda j: {call})"
  let widest := 2 ^ 128 - 1
  #[-- The entry point: its `return`, and a call of it.
    ([], ["    return"]),
    ([], ["    return v0"]),
    ([], ["    main()"]),
    (["def again():", "    main()", "    return", ""], ["    again()"]),
    -- A power's base is evaluated whatever the exponent.
    (must, ["    e9 = must(v0, v0 + 1) ** 0"]),
    (must, ["    e9 = must(v0, v0) ** 0"]),
    ([], ["    e9 = v0 ** same(v0)"]),
    ([], [s!"    e9 = same(v0) ** {widest}"]),
    ([], ["    e9 = 2 ** 200"]),
    ([], ["    e9 = GEN ** (3 - 5)"]),
    -- A `StackBuf` and the shape a parameter asks for.
    (idot, run 3 ++ ["    e9 = idot(w9)"]),
    (idot, run 2 ++ ["    e9 = idot(w9)"]),
    ([], run 3 ++ ["    e9 = dot(w9)"]),
    ([], run 2 ++ ["    e9 = dot(w9[0:2])"]),
    ([], ["    e9 = dot([v0, v0])"]),
    ([], ["    x9 = [v0, same(v0)]", "    e9 = dot(x9)"]),
    ([], ["    e9 = swap(v0)"]),
    ([], run 2 ++ ["    e9 = same(w9)"]),
    ([], run 2 ++ ["    x9 = swap(w9)", "    e9, f9 = two(x9[0], x9[1])"]),
    ([], run 2 ++ ["    x9 = swap(swap(w9))", "    e9 = x9[0]"]),
    ([], run 2 ++ ["    e9 = w9 + 1"]),
    ([], run 2 ++ ["    w9[2] = v0"]),
    ([], run 2 ++ ["    w9[0] = v0 + 1"]),
    ([], run 2 ++ ["    e9 = w9[1:3]"]),
    ([], run 2 ++ ["    x9 = w9[1:2]", "    e9 = x9[0]"]),
    ([], run 2 ++ ["    w9 = StackBuf(3)", "    e9 = w9[2]"]),
    ([], run 2 ++ ["    x9 = addr(w9)", "    x9[GEN ** 1] = v0"]),
    ([], run 2 ++ ["    x9 = addr(w9)", "    x9[GEN ** 40] = v0"]),
    ([], ["    w9 = StackBuf(0)", "    e9 = dot(w9)"]),
    -- A frame and a call's cells below `2^32`, a heap index in its buffer.
    ([], ["    w9 = StackBuf(4294967295)"]),
    (["def wide(s: StackBuf(4294967295), i):", "    return i", ""], []),
    ([], ["    w9 = HeapBuf(8)", s!"    x9 = w9 * GEN ** {widest}", "    x9[GEN ** 2] = 5"]),
    ([], ["    w9 = HeapBuf(8)", "    x9 = w9 * GEN ** 1", "    x9[GEN ** 2] = 5"]),
    ([], ["    w9 = HeapBuf(2)", "    w9[GEN ** 2] = v0"]),
    ([], ["    w9 = HeapBuf(0)"]),
    ([], ["    w9 = HeapBuf(same(GEN ** 2))", "    w9[GEN] = v0"]),
    ([], ["    e9 = same(v0)", "    w9 = HeapBuf(e9 * 0 + GEN ** 2)", "    w9[GEN] = v0"]),
    -- A range check's bound.
    ([], ["    assert log(same(GEN ** 3)) < 1073741825"]),
    ([], ["    assert log(same(GEN ** 32768)) < 65537"]),
    ([], ["    assert log(same(GEN ** 3)) < 0"]),
    -- A dispatch: its arms a builtin, a `Const` specialization, an inlined function, a run.
    ([], [s!"    e9 = {arm 3 "const(j * 2 + 1)"}"]),
    ([], [s!"    e9 = {arm 3 "pick(v0, j + 1)"}"]),
    ([], [s!"    e9 = {arm 2 "same(v0)"}"]),
    ([], [s!"    e9 = {arm 2 "g0(v0, j)"}"]),
    ([], [s!"    e9 = {arm 1 "pick(v0, j)"}"]),
    ([], [s!"    e9, f9 = {arm 2 "two(v0, j)"}"]),
    ([], run 2 ++ [s!"    e9 = {arm 2 "swap(w9)"}"]),
    ([], run 2 ++ [s!"    e9 = {arm 2 "dot(w9)"}"]),
    -- A `Const` parameter's argument, and a call's arity.
    ([], ["    e9 = pick(v0, same(v0))"]),
    ([], ["    e9 = pick(v0, SIZE)"]),
    ([], ["    e9 = pick(v0, GEN)"]),
    ([], [s!"    e9 = pick(v0, {widest})"]),
    ([], ["    e9 = pick(v0, 2 ** 64)"]),
    ([], ["    e9 = two(v0, v0)"]),
    ([], ["    e9, f9, g9 = two(v0, v0)"]),
    ([], ["    e9 = nope(v0)"]),
    ([], ["    e9 = nope + v0"]),
    ([], ["    e9 = same"]),
    -- Compile-time readings: an assertion's sides, a constant array, `const(...)`.
    ([], ["    assert v0 != v0"]),
    ([], ["    assert same(v0) != v0"]),
    ([], ["    e9 = TABLE[3]"]),
    ([], ["    e9 = TABLE[SIZE - 1]"]),
    ([], ["    e9 = TABLE[same(v0)]"]),
    ([], ["    e9 = TABLE"]),
    ([], ["    TABLE = 5"]),
    ([], ["    e9 = SIZE[0]"]),
    ([], ["    e9 = const(v0)"]),
    ([], ["    e9 = const(same(v0))"]),
    ([], ["    e9 = const(7 % 3) + const(7 // 2)"]),
    ([], ["    e9 = const(7 % 0)"]),
    ([], ["    e9 = const(7 // 0)"]),
    ([], ["    e9 = const(3 - 5)"]),
    ([], [s!"    e9 = const({widest} + 1)"]),
    ([], ["    e9 = same(v0) / same(0)"]),
    ([], ["    assert_in_k(v0)"]),
    ([], [s!"    assert_in_k(same(v0), {widest})"]),
    ([], ["    v0 = same(v0)", "    v0 += 1", "    v0 *= v0"]),
    -- A branch: folded, its bindings kept, or at runtime, its bindings dropped.
    ([], ["    if const(SIZE == 3):", "        e9 = v0", "    else:", "        e9 = v0 + 1",
      "    f9 = e9 * 2"]),
    ([], ["    if SIZE == 3:", "        e9 = v0", "    f9 = e9"]),
    ([], ["    if same(v0) == v0:", "        e9 = v0", "    f9 = e9"]),
    ([], ["    if same(v0) != v0:", "        e9 = same(v0)", "    elif same(v0) == 7:",
      "        e9 = 3"]),
    -- A loop: unrolled, or a function of what it captures.
    ([], ["    for j9 in unroll(3, 1):", "        e9 = j9"]),
    ([], ["    for j9 in unroll(0, 1048577):", "        e9 = j9"]),
    ([], ["    for j9 in unroll(0, 3):", "        e9 = j9 + v0", "    f9 = e9"]),
    ([], ["    w9 = HeapBuf(4)", "    for j9 in mul_range(1, GEN ** 3):",
      "        w9[j9] = v0 * j9", "    e9 = w9[GEN ** 2]"]),
    ([], run 2 ++ ["    for j9 in mul_range(1, GEN ** 2):", "        c9 = w9[0] * j9"]),
    ([], ["    e9 = v0", "    for j9 in mul_range(1, GEN ** 2):", "        e9 = j9",
      "        f9 = e9 * e9"]),
    ([], ["    e9 = same(v0)", "    for j9 in mul_range(1, GEN ** 2):", "        f9 = e9 * j9",
      "        e9 = j9"]),
    ([], ["    w9 = HeapBuf(9)", "    for j9 in mul_range(1, GEN ** 2):",
      "        for k9 in mul_range(1, GEN ** 2):",
      "            w9[j9 * k9 * k9 * k9] = j9 * k9"]),
    ([], ["    for j9 in mul_range(1, GEN ** 2):", "        for k9 in unroll(0, 2):",
      "            e9 = j9 * k9"]),
    ([], ["    for j9 in mul_range(1, GEN ** 2):", "        if j9 == GEN:",
      "            e9 = j9", "        else:", "            e9 = v0"]),
    ([], ["    for j9 in mul_range(1, 1):", "        e9 = j9"]),
    ([], ["    for j9 in mul_range(GEN, GEN ** 3):", "        e9 = j9"]),
    ([], ["    for j9 in mul_range(1, same(GEN ** 2)):", "        e9 = j9"]),
    -- The Keccak builtins' operands and keywords, and the hints' sizes.
    ([], ["    w9 = StackBuf(2)", "    keccak([1, 2], [3, 4], w9, len=65)"]),
    ([], ["    w9 = StackBuf(2)", "    keccak([1, 2], [3, 4], w9, len=40)"]),
    ([], ["    w9 = StackBuf(2)", "    keccak([1, 2], [3, 0], w9, len=40)"]),
    ([], ["    w9 = StackBuf(2)", "    keccak([1, 2], [3, 4], w9, len=64, len=64)"]),
    ([], ["    w9 = StackBuf(13)", "    keccak([1, 2], [3, 4], w9, state=w9)"]),
    ([], ["    w9 = StackBuf(2)", "    keccak([1, 2, 3], [4, 5], w9)"]),
    ([], ["    w9 = StackBuf(3)", "    keccak([1, 2], [3, 4], w9)"]),
    ([], ["    w9 = StackBuf(1)", "    hint_decompose_bits_exponent(w9, GEN, 41)"]),
    ([], ["    w9 = StackBuf(4)", "    hint_decompose_bits_exponent(w9, same(GEN ** 5), 4)"]),
    ([], ["    w9 = StackBuf(4)", "    for j9 in unroll(0, 4):", "        w9[j9] = 1",
      "    e9 = hint_log2_ceil(w9, 4, 0)"]),
    ([], ["    w9 = StackBuf(4)", "    e9 = hint_log2_ceil(w9, 129, 0)"])]

/-- A program's source after its changes, the changes, and whether its two runs are compared. They
are when the changes leave every address and the order of the program's lines as they were. The
expansion does not say where a frame or a buffer lies, so a program that reaches a cell by
another's address means nothing there; and the interpreter gives a cell read before it is written
the word written later, where the Rust runner has read it as zero. -/
structure Changed where
  source : String
  kind : String
  change : String
  compared : Bool := true

/-- A source with one change: a number put at a bound, a name or an operator replaced by another,
a line removed, said again or moved, a function made `@inline`, or the lines of a rule added. -/
def genChange (source : String) : Gen Changed := do
  let lines := source.splitOn "\n"
  let line (i : Nat) := lines.getD i ""
  let pick {α : Type} [Inhabited α] (xs : Array α) : Gen α := do
    return xs.getD (← Gen.nat (.constant 0 (xs.size - 1))) default
  let changed (kind : String) (i : Nat) (new : List String) (compared : Bool := true) : Changed :=
    ⟨"\n".intercalate new, kind, s!"{kind}, at line {i + 1}: {(line i).trimAscii}", compared⟩
  let replace (site : Nat × Nat) (new : String) : List String :=
    lines.modify site.1 fun line ↦ String.join ((tokens line).set site.2 new)
  let free := (lines.zipIdx.filterMap fun (line, i) ↦
    if guarded line || line.trimAscii.isEmpty then none else some i).toArray
  let names := (lines.flatMap fun line ↦ (tokens line).filter isName).eraseDups.toArray
    ++ #["main", "nope"]
  -- The names of buffers and pointers: as a word, one is its address.
  let pointers := ["p", "r", "s", "t"] ++ lines.filterMap fun line ↦
    if has line "Buf(" then (tokens line.trimAscii.toString).head? else none
  let start := lines.idxOf "def main():"
  -- A place in `main`: a line put anywhere else could make a function call itself.
  let inMain (count : Nat) : Gen Nat := Gen.nat (.constant (start + 1) (count - 1))
  let number : Gen Changed := do
    let (i, j) ← pick (places lines isNumber)
    let new ← Gen.element (boundNumbers ((tokens (line i)).getD j "0").toNat!)
    pure (changed "a number at a bound" i (replace (i, j) (toString new)) (namesNoCell (line i)))
  let name : Gen Changed := do
    let site ← pick (places lines isName)
    let new ← pick names
    pure (changed "another name" site.1 (replace site new)
      (namesNoCell (line site.1) && !pointers.contains new))
  let operator : Gen Changed := do
    let sites := (lines.zipIdx.flatMap fun (line, i) ↦
      if guarded line then []
      else operators.toList.filterMap fun (old, new) ↦
        match line.splitOn old with
        | first :: rest@(_ :: _) => some (i, first ++ new ++ old.intercalate rest)
        | _ => none).toArray
    let (i, new) ← pick sites
    pure (changed "another operator" i (lines.set i new) (namesNoCell (line i)))
  let removed : Gen Changed := do
    let i ← pick free
    pure (changed "a line removed" i (lines.eraseIdx i) false)
  let again : Gen Changed := do
    let i ← pick free
    let target ← inMain lines.length
    pure (changed "a line said again" i (lines.take target ++ [line i] ++ lines.drop target)
      false)
  let moved : Gen Changed := do
    let i ← pick free
    let rest := lines.eraseIdx i
    let target ← inMain rest.length
    pure (changed "a line moved" i (rest.take target ++ [line i] ++ rest.drop target) false)
  let inlined : Gen Changed := do
    let i ← pick (free.filter fun i ↦ (line i).startsWith "def ")
    pure (changed "a function made inline" i (lines.take i ++ ["@inline"] ++ lines.drop i))
  let rule : Gen Changed := do
    let (functions, statements) ← pick atRules
    -- After the first binding, `v0`, as far as after the `return` that ends `main`, and in the
    -- block of the line it comes before.
    let target ← Gen.nat (.constant (start + 3) (lines.length - 1))
    let deeper := String.ofList (((line target).toList.takeWhile (· == ' ')).drop 4)
    pure ⟨"\n".intercalate (lines.take start ++ functions ++ (lines.take target).drop start
        ++ statements.map (deeper ++ ·) ++ lines.drop target), "the lines of a rule",
      s!"the lines of a rule, at line {target + 1}: {"; ".intercalate (functions ++ statements)}",
      true⟩
  Gen.frequency [(4, number), (4, name), (2, operator), (1, removed), (1, again), (1, moved),
    (1, inlined), (8, rule)]

/-- A program's source: unchanged, or with one change or two. Most parse; the compiler refuses
many, and the rest compile to a program that runs as written or otherwise. -/
def genChanged (program : Program) : Gen Changed := do
  let one := genChange program.source
  let two : Gen Changed := do
    let first ← one
    let second ← genChange first.source
    -- Two rules' buffers have one name: the second may be smaller than the first's loop.
    let rules := first.kind == "the lines of a rule" && second.kind == first.kind
    pure ⟨second.source, "two changes", s!"{first.change}\n# then {second.change}",
      first.compared && second.compared && !rules⟩
  Gen.frequency [(1, pure ⟨program.source, "unchanged", "unchanged", true⟩), (7, one), (2, two)]

/-! ### The expansion, run -/

/-- `g^i ↦ i` below `2^14`. -/
def smallLogs : Std.HashMap Nat Nat := Id.run do
  let mut logs : Std.HashMap Nat Nat := {}
  let mut x : K := 1
  for i in List.range (2 ^ 14) do
    logs := logs.insert (Interp.keyOf x) i
    x := x * g
  return logs

def logTables : Interp.DlogTables := Interp.DlogTables.build

/-- The interpreter's discrete logarithm: the small powers, then Pohlig-Hellman. -/
def logOf (a : K) : Option Nat := smallLogs[Interp.keyOf a]? <|> Interp.dlogWith logTables a

/-- What a run came to. -/
inductive Outcome where
  | holds
  | fails (why : String)
  /-- It stopped at a bound of its runner, which the other runner need not have, or read a cell
  nothing wrote: not compared. -/
  | stopped (why : String)
  deriving Repr

/-- Run the expansion's `main` on a public input and the witness streams, a name's entries put
together in their order. -/
def expansionRuns (functions : Core.Program) (x y : E) (streams : List (String × List (List E))) :
    Outcome :=
  let configuration : Interp.Cfg := {
    program := functions,
    initMem := fun a ↦ if a == gpowK 0 then some x else if a == gpowK 1 then some y else none,
    dlog := logOf,
    streams := (streams.map (·.1)).eraseDups.map fun name ↦
      (name, (streams.filter (·.1 == name)).flatMap (·.2)) }
  match Interp.run configuration 1 [] (fuel := 50000) with
  | .ok (_, state) =>
    -- The interpreter checks an address only in a range check; the machine's memory has the
    -- g-powers below `2^28` and no other cell.
    let wild := state.cls.keys.find? fun
      | .mem a => (logOf (K.ofBits a)).all (2 ^ 28 ≤ ·)
      | .val .. => false
    if wild.isSome then .fails s!"a cell outside the memory: {repr wild}" else .holds
  | .error "interpreter fuel exhausted" => .stopped "the interpreter's fuel"
  | .error e => .fails e

/-- The Rust runner's answer as an outcome. A run past the steps or the cells a proof can hold
stopped at the runner's bound; and one that read a cell nothing wrote holds for the runner, which
the prover then refuses, where the interpreter needs the cell's word or does not. -/
def bytecodeRuns (answer : String) : Outcome :=
  if answer == "ok" then .holds
  else if has answer "fault: StepLimit" || has answer "fault: OutOfMemory"
      || answer.startsWith "unconstrained-reads" then .stopped answer
  else .fails answer

end Front

/-- The compiler and the front end in Lean (`LeanVM/Guest/Expand.lean`) on one program, as generated
or with one change or two: both compile it or both refuse it; and compiled, the bytecode the Rust
executes and the expansion the interpreter runs (`LeanVM/Guest/Interp.lean`) hold on the same
public inputs, where the runs are compared (`Front.Changed`). A source the Rust parser refuses has
no syntax tree to give the front end. -/
def frontEnd (rust : Driver) (dir : System.FilePath) : Property IO := propertyM do
  let program ← forAllWith (fun _ ↦ "a program, shown changed below") genProgram
  let changed ← forAllWith (fun c ↦ s!"{c.source}\n# {c.change}\n# publishes {
    literal program.published.1}, {literal program.published.2}") (Front.genChanged program)
  let wrong ← forAll (Gen.nat (.exponential 1 (2 ^ 192 - 1)))
  pure do
    let path := (dir / "front.py").toString
    evalIO (IO.FS.writeFile path changed.source)
    let (x, y) := program.published
    let unchanged := changed.kind == "unchanged"
    label changed.kind
    let answer ← rust.ask ["front", path]
    match answer.splitOn "\t" with
    | [verdict, tree] =>
      let source ← match Front.program tree with
        | .ok source => pure source
        | .error e => failWith s!"the syntax tree was not read: {e}"
      let expansion := LeanVM.Guest.Expand.expandProgram source
      let compiled := verdict == "ok"
      cover 20 "compiled by both" (compiled && expansion.toOption.isSome)
      cover 20 "refused by both" (!compiled && expansion.toOption.isNone)
      annotate s!"the compiler: {verdict}"
      match expansion with
      | .error e =>
        annotate s!"the front end: {e}"
        ensure (!compiled) "the front end refuses a program the compiler compiles"
      | .ok functions =>
        -- The two refusals of the compiler's the front end is known not to make: of a `HeapBuf`
        -- allocated after a call whose hint it cannot move before the call, and of a `keccak`
        -- destination of one cell.
        let hoisting := Front.has verdict "follows the function's first call"
        let oneCell := Front.has verdict "a keccak destination is a 2-cell run (the digest)"
        classify "refused by the compiler's `HeapBuf` hoisting alone" hoisting
        classify "refused by the compiler alone: a `keccak` destination of one cell" oneCell
        ensure (compiled || hoisting || oneCell)
          "the front end expands a program the compiler refuses"
        classify "compiled by both, the runs not compared" (compiled && !changed.compared)
        let inputs := [(x, "the program's words"), (x + word wrong, "another first word")]
        if compiled && changed.compared then for (first, name) in inputs do
          let words := limbs first ++ limbs y ++ witnessWords program.witness
          let rustRun := Front.bytecodeRuns (← rust.ask (["exec", path] ++ words))
          let leanRun := Front.expansionRuns functions first y program.witness
          annotate s!"on {name}, the bytecode: {repr rustRun}"
          annotate s!"on {name}, the expansion: {repr leanRun}"
          match rustRun, leanRun with
          | .stopped _, _ | _, .stopped _ => label "a run stopped at its runner's bound"
          | .holds, .holds =>
            ensure (!unchanged || first == x) "the program holds on another public input"
          | .fails _, .fails _ =>
            ensure (!unchanged || first != x) "the program fails on its own words"
          | .holds, _ => failWith s!"on {name} the bytecode holds and the expansion does not"
          | _, .holds => failWith s!"on {name} the expansion holds and the bytecode does not"
    | _ =>
      ensure (answer.startsWith "parse-error") s!"the parser: {answer}"
      ensure (!unchanged) s!"the program does not parse: {answer}"
      label "refused by the parser"

end ZkdslProperty

/-- The driver: the Rust binary's path may be given, and after it the number of programs. -/
def main (args : List String) : IO UInt32 := do
  let path := args.head?.getD "scripts/zkdsl-property/target/release/leanvm-zkdsl-property"
  let rust ← ZkdslProperty.Driver.start path
  let verifier ← do
    let child ← IO.Process.spawn
      { cmd := "scripts/target/release/leanvm-rust-verify", args := #["--batch"],
        stdin := .piped, stdout := .piped, stderr := .inherit }
    pure (⟨child.stdin, child.stdout⟩ : ZkdslProperty.Driver)
  let count := (args[1]?.bind String.toNat?).getD 100
  let dir ← IO.FS.createTempDir
  let cases (p : Property IO) : Property IO := (args[1]?.bind String.toNat?).elim p p.withTests
  let select ← Selection.fromEnv
  let ok ← checkGroup "the zkDSL compiler and the prover on generated programs"
    [("a program publishes what the Lean field computes",
      (cases (ZkdslProperty.compiles rust dir)).withCoverFrom 50),
     ("a statement that cannot hold is refused", cases (ZkdslProperty.refuses rust dir)),
     ("the Lean and the Rust verifier agree on its proof, altered or not",
      ((ZkdslProperty.verifiers rust verifier dir).withTests (count / 5 + 1)).withCoverFrom 20),
     ("the front end in Lean and the compiler agree on a program",
      ((ZkdslProperty.frontEnd rust dir).withTests (20 * count)).withCoverFrom 100)]
    (select := select)
  IO.FS.removeDirAll dir
  return if ok then 0 else 1
