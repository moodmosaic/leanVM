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

Last, the shapes a generator seldom meets are listed, one small program each: every builtin and
precompile call and every statement form that takes a length, a buffer, a range or a destination,
at its legal shapes and beside them (a run a cell short or long, each way the language names a
run, a word or a constant where a run goes, a count at its bound and one past it, a destination
over its source). On each the compiler, the front end and what `zkDSL.md` says must agree, and
where both sides take a shape the bytecode must hold on the words the expansion publishes and on
no other. The partings that are known are recorded with what tells them (`Shapes.recorded`), and
a recorded one that no longer shows fails too.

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
    lake exe zkdsl-property shapes    # the table of the shapes, in Markdown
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
def Driver.answer (driver : Driver) (words : List String) : IO String := do
  driver.stdin.putStrLn ("\t".intercalate words)
  driver.stdin.flush
  let line ← driver.stdout.getLine
  if line.isEmpty then throw (IO.userError "the process gave no answer")
  pure (String.ofList (line.toList.filter (· ≠ '\n')))

def Driver.ask (driver : Driver) (words : List String) : TestT IO String :=
  evalIO (driver.answer words)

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

/-- Run the expansion's `main` on the witness streams, a name's entries put together in their
order, and on a public input, or with the public input's two cells left to the program's stores:
what the run came to, and the state it held in. -/
def expansionOn (functions : Core.Program) (input : Option (E × E))
    (streams : List (String × List (List E))) : Outcome × Option Interp.IState :=
  let configuration : Interp.Cfg := {
    program := functions,
    initMem := fun a ↦ input.bind fun (x, y) ↦
      if a == gpowK 0 then some x else if a == gpowK 1 then some y else none,
    -- The runner's memory holds at most `2^28` cells, and its hints find a logarithm below
    -- `2^40` at most.
    logMem := 28,
    dlog := fun a ↦ (logOf a).filter (· < 2 ^ 40),
    streams := (streams.map (·.1)).eraseDups.map fun name ↦
      (name, (streams.filter (·.1 == name)).flatMap (·.2)) }
  match Interp.run configuration 1 [] (fuel := 50000) with
  | .ok (_, state) =>
    -- The interpreter checks an address only in a range check; the machine's memory has the
    -- g-powers below `2^28` and no other cell.
    let wild := state.cls.keys.find? fun
      | .mem a => (logOf (K.ofBits a)).all (2 ^ 28 ≤ ·)
      | .val .. => false
    if wild.isSome then (.fails s!"a cell outside the memory: {repr wild}", none)
    else (.holds, some state)
  | .error "interpreter fuel exhausted" => (.stopped "the interpreter's fuel", none)
  | .error e => (.fails e, none)

/-- Run the expansion's `main` on a public input and the witness streams. -/
def expansionRuns (functions : Core.Program) (x y : E) (streams : List (String × List (List E))) :
    Outcome :=
  (expansionOn functions (some (x, y)) streams).1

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

/-! ## Shapes by enumeration

A program the generator above writes is legal, and a change to one lands where it lands. A builtin's
edge is a shape: an operand a cell short, a scalar where a run goes, a count one past its bound.
So the shapes are listed, not drawn: for every builtin and precompile call, and every statement
form that takes a length, a buffer, a range or a destination, one small program per shape at the
legal shapes and beside them. -/

namespace Shapes

open LeanVM.Guest

/-- What `zkDSL.md` says of a shape: that it is taken, that it is rejected, or nothing. -/
inductive Reference where
  | accepts
  | rejects
  | silent
  deriving BEq, Repr

/-- One program of the enumeration. -/
structure Shape where
  /-- The builtin or the statement form, and the shape it is in. -/
  builtin : String
  shape : String
  /-- The lines of `main`. -/
  lines : List String
  /-- The lines above the functions, and the functions. -/
  globals : List String := []
  functions : List String := []
  /-- At most two words of `main` that the program publishes. -/
  published : List String := []
  streams : List (String × List (List E)) := []
  reference : Reference := .silent

/-- The source. `same` gives a word the compiler does not know, and the published words are stored
into the public input's two cells. -/
def Shape.source (s : Shape) (publishing : Bool := true) : String :=
  let published := if publishing && !s.published.isEmpty then
    "shown = GEN ** 0" :: (s.published.zip ["1", "GEN"]).map fun (e, i) ↦ s!"shown[{i}] = {e}"
  else []
  "\n".intercalate (s.globals ++ ["def same(x):", "    return x"] ++ s.functions ++ ["def main():"]
    ++ (s.lines ++ published).map ("    " ++ ·) ++ ["    return", ""])

/-- A statement form in one shape. -/
def form (builtin shape : String) (lines : List String) (reference : Reference := .silent)
    (published : List String := []) (functions : List String := [])
    (globals : List String := []) (streams : List (String × List (List E)) := []) : Shape :=
  { builtin, shape, lines, reference, published, functions, globals, streams }

/-! ### An operand, each way the language writes one -/

/-- An operand of a call: the lines that make it, its text in the call, and its cells as `main`
reads them afterwards. -/
structure Operand where
  what : String
  before : List String := []
  text : String
  cells : List String := []
  /-- Its word is an address, which the two runners place differently: nothing computed from it
  is published. -/
  placed : Bool := false
  reference : Reference := .silent
  deriving BEq

/-- The ways a program names a run of cells. -/
inductive Kind where
  | stack
  | stackSlice
  | heapSlice
  | runtimeSlice
  | list
  | heap
  deriving BEq

def kinds : List Kind := [.stack, .stackSlice, .heapSlice, .runtimeSlice, .list, .heap]

/-- A run of `n` cells under the name `v`, its cells written first where the call reads them. -/
def run (kind : Kind) (v : String) (n : Nat) (read : Bool) (word : Nat → Nat := (· + 1)) :
    Operand :=
  let stores (cells : List String) : List String :=
    if read then cells.zipIdx.map fun (cell, i) ↦ s!"{cell} = {word i}" else []
  let made (what : String) (first text : String) (cells : List String) : Operand :=
    { what, before := first :: stores cells, text, cells }
  let from1 := (List.range n).map fun i ↦ s!"{v}[GEN ** {i + 1}]"
  match kind with
  | .stack => made s!"`StackBuf({n})`" s!"{v} = StackBuf({n})" v
      ((List.range n).map fun i ↦ s!"{v}[{i}]")
  | .stackSlice => made s!"a stack slice of {n}" s!"{v} = StackBuf({n + 2})" s!"{v}[1:{n + 1}]"
      ((List.range n).map fun i ↦ s!"{v}[{i + 1}]")
  | .heapSlice => made s!"a heap slice of {n}" s!"{v} = HeapBuf({n + 2})" s!"{v}[1:{n + 1}]" from1
  | .runtimeSlice =>
    { what := s!"a heap slice of {n} from a runtime start",
      before := s!"{v} = HeapBuf({n + 2})" :: stores from1 ++ [s!"{v}_at = same(GEN)"],
      text := s!"{v}[{v}_at:{v}_at + {n}]", cells := from1 }
  | .list =>
    { what := s!"a list of {n}",
      text := "[" ++ ", ".intercalate ((List.range n).map fun i ↦ toString (word i)) ++ "]" }
  | .heap => made s!"`HeapBuf({n})` by its name" s!"{v} = HeapBuf({n})" v
      ((List.range n).map fun i ↦ s!"{v}[GEN ** {i}]")

/-- A word the compiler does not know, and one it does. -/
def scalar (v : String) (word : String := "7") : Operand :=
  { what := "a word", before := [s!"{v} = same({word})"], text := v, cells := [v] }

def constant (word : String := "7") : Operand := { what := s!"the constant `{word}`", text := word }

/-- The operands tried where a run goes: each kind at each size, a word and a constant. -/
def runs (v : String) (sizes : List Nat) (read : Bool) (reference : Kind → Nat → Reference)
    (word : Nat → Nat := (· + 1)) : List Operand :=
  (kinds.flatMap fun kind ↦ sizes.map fun n ↦
    { (run kind v n read word) with reference := reference kind n }) ++ [scalar v, constant]

/-- The operands tried where a word goes. -/
def words (v : String) (word : String) : List Operand :=
  let run (kind : Kind) (n : Nat) := run kind v n true fun _ ↦ 5
  [{ (scalar v word) with reference := .accepts },
   { (constant word) with reference := .accepts },
   { what := "a name bound to a constant", before := [s!"{v} = {word}"], text := v,
     reference := .accepts },
   { what := "a stack cell", before := [s!"{v} = StackBuf(1)", s!"{v}[0] = {word}"],
     text := s!"{v}[0]", reference := .accepts },
   { what := "a heap cell", before := [s!"{v} = HeapBuf(1)", s!"{v}[1] = {word}"],
     text := s!"{v}[1]", reference := .accepts },
   { what := "a sum", before := [s!"{v} = same({word})"], text := s!"{v} + 0",
     reference := .accepts },
   { (run .stack 1) with reference := .rejects }, { (run .stack 2) with reference := .rejects },
   { (run .heap 1) with placed := true }, run .list 1, run .stackSlice 1, run .heapSlice 1]

/-- A compile-time integer. -/
def integer (reference : Nat → Reference) (n : Nat) : Operand :=
  { what := s!"`{n}`", text := toString n, reference := reference n }

/-- The integers tried where a count goes, and a word that is no compile-time integer. -/
def integers (v : String) (values : List Nat) (reference : Nat → Reference) : List Operand :=
  values.map (integer reference) ++ [{ (scalar v "2") with reference := .rejects }]

/-- Only a run of `legal` cells is taken, and the reference names these kinds. -/
def exact (legal : Nat) (named : List Kind) (kind : Kind) (n : Nat) : Reference :=
  if n != legal then .rejects else if named.contains kind then .accepts else .silent

/-- The first and the last of a run's cells. -/
def ends (cells : List String) : List String :=
  match cells with
  | [] => []
  | [a] => [a]
  | a :: rest => a :: rest.getLast?.toList

/-- The first and the last of the first operand's cells, of its first `count`. -/
def first (count : Nat) (operands : List Operand) : List String :=
  ends (((operands.head?.map (·.cells)).getD []).take count)

/-! ### A call, one position off at a time -/

/-- A position of a call: the operand when another position varies, and the others tried here. -/
structure Position where
  name : String
  standard : Operand
  others : List Operand

/-- A call in one of its modes, legal with every position's standard operand. -/
structure Call where
  builtin : String
  mode : String := ""
  functions : List String := []
  positions : List Position
  /-- The call's lines from its operands' texts, in the positions' order. -/
  lines : List String → List String
  published : List Operand → List String := fun _ ↦ []
  streams : List Operand → List (String × List (List E)) := fun _ ↦ []

/-- The legal shape, then each position with each of its other operands. A buffer's allocation goes
before the first call, where the compiler would move it. -/
def Call.shapes (c : Call) : List Shape :=
  let mode := if c.mode.isEmpty then "" else c.mode ++ ", "
  let make (shape : String) (operands : List Operand) (reference : Reference) : Shape :=
    let before := operands.flatMap (·.before)
    let allocates (line : String) : Bool := Front.has line "= HeapBuf("
    { builtin := c.builtin, shape := mode ++ shape, functions := c.functions, reference,
      lines := before.filter allocates ++ before.filter (!allocates ·)
        ++ c.lines (operands.map (·.text)),
      published := if operands.any (·.placed) then [] else c.published operands,
      streams := c.streams operands }
  let standard := c.positions.map (·.standard)
  make "legal" standard .accepts :: c.positions.zipIdx.flatMap fun (p, i) ↦
    (p.others.filter (· != p.standard)).map fun other ↦
      make s!"`{p.name}` {other.what}" (standard.set i other) other.reference

/-! ### `keccak`, `keccak_cells`, `keccak_row` -/

/-- The kinds that name a run in place, as the reference lists them for a hash's operand. -/
def slices : List Kind := [.stack, .stackSlice, .heapSlice, .runtimeSlice]

/-- A position the hash reads `legal` cells at. -/
def message (v : String) (legal : Nat) (sizes : List Nat) : Position :=
  { name := v, standard := run .stack v legal true,
    others := runs v sizes true (exact legal (.list :: slices)) }

/-- The destination: the digest's two cells, or a state's thirteen. -/
def digest (legal : Nat) (sizes : List Nat) : Position :=
  { name := "out", standard := run .stack "out" legal false,
    others := runs "out" sizes false (exact legal slices) }

/-- A state: a run of thirteen cells, or a pointer to one. -/
def state : Position :=
  { name := "st", standard := run .stack "st" 13 true,
    others := runs "st" [0, 1, 12, 13, 14] true fun kind n ↦
      if kind == .heap then (if n == 13 then .accepts else .silent) else exact 13 slices kind n }

/-- A digest's destination, and its two cells published. -/
def out2 : List String := ["out = StackBuf(2)"]

def shown2 : List String := ["out[0]", "out[1]"]

/-- `len=` over the words of a list: no more than their bytes, and a cell wholly past it a
literal zero. -/
def lengthOf (cells : List Nat) (len : Nat) : Reference :=
  if 16 * cells.length < len then .rejects
  else if cells.zipIdx.all fun (cell, k) ↦ 16 * k < len || cell == 0 then .accepts else .rejects

/-- A list literal of constants. -/
def listOf (cells : List Nat) : String := "[" ++ ", ".intercalate (cells.map toString) ++ "]"

/-- Zero, each way a program spells it, and whether its integer reading is zero. -/
def zeros : List (String × List String × String × Bool) :=
  [("the literal `0`", [], "0", true), ("`const(1 - 1)`", [], "const(1 - 1)", true),
   ("`0 * 5`", [], "0 * 5", true), ("a name bound to `0`", ["z = 0"], "z", true),
   ("`1 + 1`, zero in the field alone", [], "1 + 1", false),
   ("a word that is zero", ["z = same(0)"], "z", false),
   ("a stack cell a zero was stored into", ["z = StackBuf(1)", "z[0] = 0"], "z[0]", false)]

/-- `keccak(a, b, out, tail=, len=, state=)`. -/
def keccak : List Shape :=
  let call (mode : String) (positions : List Position) (lines : List String → List String)
      (published : List Operand → List String) : Call :=
    { builtin := "keccak", mode, positions, lines, published }
  let shown (at_ : Nat) (operands : List Operand) : List String :=
    ends ((operands[at_]?.map (·.cells)).getD [])
  (call "" [message "a" 2 [0, 1, 2, 3], message "b" 2 [0, 1, 2, 3], digest 2 [0, 1, 2, 3, 13]]
    (fun | [a, b, out] => [s!"keccak({a}, {b}, {out})"] | _ => []) (shown 2)).shapes
  ++ (call "`tail=`" [message "tail" 4 [0, 1, 3, 4, 5]]
    (fun | [tail] => out2 ++ [s!"keccak([1, 2], [3, 4], out, tail={tail})"] | _ => [])
    (fun _ ↦ shown2)).shapes
  ++ (call "`state=`" [state, digest 13 [0, 1, 2, 12, 13, 14]]
    (fun | [st, out] => [s!"keccak([1, 2], [3, 4], {out}, state={st})"] | _ => []) (shown 1)).shapes
  ++ (call "`state=` and `tail=`" [state, message "tail" 4 [3, 5]]
    (fun | [st, tail] => ["out = StackBuf(13)",
      s!"keccak([1, 2], [3, 4], out, tail={tail}, state={st})"] | _ => [])
    (fun _ ↦ ["out[0]", "out[12]"])).shapes
  ++ ([([1, 2, 3, 4], [0, 1, 31, 32, 33, 47, 48, 49, 63, 64, 65, 2 ^ 32]),
       ([1, 2, 3, 0], [32, 33, 47, 48, 49]), ([1, 0, 0, 0], [0, 1, 15, 16, 17]),
       ([0, 0, 0, 0], [0, 1])].flatMap fun (cells, lens) ↦ lens.map fun len ↦
    form "keccak" s!"`len={len}` of {listOf cells}"
      (out2 ++ [s!"keccak({listOf (cells.take 2)}, {listOf (cells.drop 2)}, out, len={len})"])
      (lengthOf cells len) shown2)
  ++ ([63, 64, 65, 112, 113, 127, 128, 129].map fun len ↦
    form "keccak" s!"`tail=`, `len={len}` of [1, 2, 3, 4, 5, 6, 7, 8]"
      (out2 ++ [s!"keccak([1, 2], [3, 4], out, tail=[5, 6, 7, 8], len={len})"])
      (lengthOf [1, 2, 3, 4, 5, 6, 7, 8] len) shown2)
  ++ (zeros.map fun (what, before, zero, literal) ↦
    form "keccak" s!"`len=48`, the cell past it {what}"
      (out2 ++ before ++ [s!"keccak([1, 2], [3, {zero}], out, len=48)"])
      (if literal then .accepts else .rejects) shown2)
  ++ ([0, 1, 32, 33, 48, 49, 63, 64, 65].map fun len ↦
    form "keccak" s!"`len={len}` of two `StackBuf(2)`"
      (["a = StackBuf(2)", "a[0] = 1", "a[1] = 2", "b = StackBuf(2)", "b[0] = 3", "b[1] = 4"]
        ++ out2 ++ [s!"keccak(a, b, out, len={len})"])
      (if 48 < len && len ≤ 64 then .accepts else .rejects) shown2)
  ++ ([("`const(48)`", [], "const(48)"), ("`16 * 3`", [], "16 * 3"),
       ("a name bound to `48`", ["n = 48"], "n"), ("`2 ** 5 + 16`", [], "2 ** 5 + 16"),
       ("`96 // 2`", [], "96 // 2")].map fun (what, before, len) ↦
    form "keccak" s!"`len=` {what}"
      (out2 ++ before ++ [s!"keccak([1, 2], [3, 0], out, len={len})"]) .accepts shown2)
  ++ [form "keccak" "`len=` a word"
        (out2 ++ ["n = same(64)", "keccak([1, 2], [3, 4], out, len=n)"]) .rejects,
      form "keccak" "`state=` and `len=`" (["st = StackBuf(13)"]
        ++ (List.range 13).map (fun i ↦ s!"st[{i}] = {i + 1}")
        ++ ["out = StackBuf(13)", "keccak([1, 2], [3, 4], out, state=st, len=64)"]),
      form "keccak" "two arguments" (out2 ++ ["keccak([1, 2], out)"]) .rejects,
      form "keccak" "four arguments" (out2 ++ ["keccak([1, 2], [3, 4], [5, 6], out)"]) .rejects,
      form "keccak" "a keyword it does not have"
        (out2 ++ ["keccak([1, 2], [3, 4], out, final=0)"]) .rejects,
      form "keccak" "`tail=` twice"
        (out2 ++ ["keccak([1, 2], [3, 4], out, tail=[5, 6, 7, 8], tail=[5, 6, 7, 8])"]),
      form "keccak" "one run as `a` and `b`"
        (["a = StackBuf(2)", "a[0] = 1", "a[1] = 2"] ++ out2 ++ ["keccak(a, a, out)"]) .accepts
        shown2,
      form "keccak" "`out` is `a`, written"
        ["a = StackBuf(2)", "a[0] = 1", "a[1] = 2", "keccak(a, [3, 4], a)"],
      form "keccak" "`out` is `a`, not written" ["a = StackBuf(2)", "keccak(a, [3, 4], a)"],
      form "keccak" "`out` is over `a` and `b`, written"
        ["t = StackBuf(4)", "t[0] = 1", "t[1] = 2", "t[2] = 3", "t[3] = 4",
         "keccak(t[0:2], t[2:4], t[1:3])"],
      form "keccak" "`a` is over `b`"
        (["t = StackBuf(3)", "t[0] = 1", "t[1] = 2", "t[2] = 3"] ++ out2
          ++ ["keccak(t[0:2], t[1:3], out)"]) .accepts shown2,
      form "keccak" "`out` follows `b` in one run"
        ["t = StackBuf(6)", "t[0] = 1", "t[1] = 2", "t[2] = 3", "t[3] = 4",
         "keccak(t[0:2], t[2:4], t[4:6])"] .accepts ["t[4]", "t[5]"],
      form "keccak" "`out` written with the digest's first cell of another call"
        (out2 ++ ["again = StackBuf(2)", "keccak([1, 2], [3, 4], out)", "again[0] = out[0]",
          "keccak([1, 2], [3, 4], again)"]) .accepts ["again[0]", "again[1]"],
      form "keccak" "`out` written with another word"
        (out2 ++ ["out[0] = 5", "keccak([1, 2], [3, 4], out)"]),
      form "keccak" "`out` is `state`" (["st = StackBuf(13)"]
        ++ (List.range 13).map (fun i ↦ s!"st[{i}] = {i + 1}")
        ++ ["keccak([1, 2], [3, 4], st, state=st)"]),
      form "keccak" "`out` is over `tail`"
        ["t = StackBuf(5)", "t[0] = 1", "t[1] = 2", "t[2] = 3", "t[3] = 4",
         "keccak([1, 2], [3, 4], t[3:5], tail=t[0:4])"],
      form "keccak" "`out` follows `tail` in one run"
        ["t = StackBuf(6)", "t[0] = 1", "t[1] = 2", "t[2] = 3", "t[3] = 4",
         "keccak([1, 2], [3, 4], t[4:6], tail=t[0:4])"] .accepts ["t[4]", "t[5]"],
      form "keccak" "a cell with a third limb"
        (out2 ++ ["keccak([340282366920938463463374607431768211456, 2], [3, 4], out)"])]

/-- `keccak_cells(cells, out, state=, len=, final=)`. -/
def keccakCells : List Shape :=
  let call (mode : String) (positions : List Position) (lines : List String → List String)
      (published : List Operand → List String) : Call :=
    { builtin := "keccak_cells", mode, positions, lines, published }
  let shown (at_ : Nat) (operands : List Operand) : List String :=
    ends ((operands[at_]?.map (·.cells)).getD [])
  let cells : Position :=
    { name := "cells", standard := run .stack "cells" 9 true,
      others := runs "cells" [0, 1, 2, 8, 9, 10, 17, 18] true fun kind n ↦
        if n == 0 then .silent
        else if [Kind.stack, .stackSlice, .heapSlice, .list].contains kind then .accepts
        else if kind == .runtimeSlice then .rejects else .silent }
  let nine := ["w = StackBuf(9)"] ++ (List.range 9).map fun i ↦ s!"w[{i}] = {i + 1}"
  (call "" [cells, digest 2 [0, 1, 2, 3, 13]]
    (fun | [cells, out] => [s!"keccak_cells({cells}, {out})"] | _ => []) (shown 1)).shapes
  ++ (call "`final=0`" [digest 13 [0, 1, 2, 12, 13, 14]]
    (fun | [out] => [s!"keccak_cells([1, 2, 3], {out}, final=0)"] | _ => []) (shown 0)).shapes
  ++ (call "`state=`" [state]
    (fun | [st] => out2 ++ [s!"keccak_cells([18, 19], out, state={st})"] | _ => [])
    (fun _ ↦ shown2)).shapes
  ++ ([0, 1, 127, 128, 129, 135, 136, 137, 143, 144, 145, 2 ^ 32].map fun len ↦
    form "keccak_cells" s!"`len={len}` of `StackBuf(9)`"
      (nine ++ out2 ++ [s!"keccak_cells(w, out, len={len})"])
      (if 128 < len && len ≤ 144 then .accepts else .rejects) shown2)
  ++ ([([1, 2, 3, 4, 5, 6, 7, 8, 0], [112, 113, 127, 128, 129]),
       ([1, 0, 0], [0, 1, 16, 17, 48, 49]), ([0], [0, 1])].flatMap fun (cells, lens) ↦
    lens.map fun len ↦ form "keccak_cells" s!"`len={len}` of {listOf cells}"
      (out2 ++ [s!"keccak_cells({listOf cells}, out, len={len})"]) (lengthOf cells len) shown2)
  ++ ([(0, 0), (0, 1), (0, 9), (8, 9), (9, 9), (9, 8), (0, 10), (9, 10)].map fun (lo, hi) ↦
    form "keccak_cells" s!"`[w[k] for k in unroll({lo}, {hi})]` of `StackBuf(9)`"
      (nine ++ out2 ++ [s!"keccak_cells([w[k] for k in unroll({lo}, {hi})], out)"])
      (if 9 < hi then .rejects else if lo < hi then .accepts else .silent) shown2)
  ++ ([135, 136, 137, 143, 144, 145].map fun len ↦
    let cells := (List.range 9).map (· + 1) ++ List.replicate 9 0
    form "keccak_cells" s!"`len={len}` of nine words and nine zeros"
      (out2 ++ [s!"keccak_cells({listOf cells}, out, len={len})"]) (lengthOf cells len) shown2)
  ++ ([255, 256, 257, 271, 272, 273, 287, 288, 289].map fun len ↦
    form "keccak_cells" s!"`len={len}` of `StackBuf(18)`"
      (["w = StackBuf(18)"] ++ (List.range 18).map (fun i ↦ s!"w[{i}] = {i + 1}") ++ out2
        ++ [s!"keccak_cells(w, out, len={len})"])
      (if 272 < len && len ≤ 288 then .accepts else .rejects) shown2)
  ++ (zeros.map fun (what, before, zero, literal) ↦
    form "keccak_cells" s!"`len=32`, the cell past it {what}"
      (out2 ++ before ++ [s!"keccak_cells([1, 2, {zero}], out, len=32)"])
      (if literal then .accepts else .rejects) shown2)
  ++ [form "keccak_cells" "`state=` and `final=0`"
        (["st = StackBuf(13)"] ++ (List.range 13).map (fun i ↦ s!"st[{i}] = {i + 1}")
          ++ ["out = StackBuf(13)", "keccak_cells([18, 19], out, state=st, final=0)"])
        .accepts ["out[0]", "out[12]"],
      form "keccak_cells" "`state=` and `len=`"
        (["st = StackBuf(13)"] ++ (List.range 13).map (fun i ↦ s!"st[{i}] = {i + 1}")
          ++ out2 ++ ["keccak_cells([18, 19], out, state=st, len=20)"]) .accepts shown2,
      form "keccak_cells" "`[w[k] + 1 for k in unroll(0, 3)]` of `StackBuf(9)`"
        (nine ++ out2 ++ ["keccak_cells([w[k] + 1 for k in unroll(0, 3)], out)"]) .accepts shown2,
      form "keccak_cells" "a comprehension whose counter is a name of `main`"
        (nine ++ out2 ++ ["k = 7", "keccak_cells([w[k] for k in unroll(0, 3)], out)", "x = w[k]"])
        .silent shown2,
      form "keccak_cells" "`[k for k in unroll(0, 3)]`"
        (out2 ++ ["keccak_cells([k for k in unroll(0, 3)], out)"]) .accepts shown2,
      form "keccak_cells" "`[w[2 * k] for k in unroll(0, 5)]` of `StackBuf(9)`"
        (nine ++ out2 ++ ["keccak_cells([w[2 * k] for k in unroll(0, 5)], out)"]) .accepts shown2,
      form "keccak_cells" "a comprehension to a word's bound"
        (out2 ++ ["n = same(3)", "keccak_cells([k for k in unroll(0, n)], out)"]) .rejects,
      form "keccak_cells" "a comprehension of `2^20 + 1` words"
        (out2 ++ ["keccak_cells([0 for k in unroll(0, 1048577)], out)"]) .rejects,
      form "keccak_cells" "`final=1`" (out2 ++ ["keccak_cells([1, 2, 3], out, final=1)"])
        .silent shown2,
      form "keccak_cells" "`final=2`" (out2 ++ ["keccak_cells([1, 2, 3], out, final=2)"]),
      form "keccak_cells" "`final=0` and `len=`"
        ["out = StackBuf(13)", "keccak_cells([1, 2, 3], out, final=0, len=48)"],
      form "keccak_cells" "`final=0` then `state=`"
        (["st = StackBuf(13)", "pair = StackBuf(17)"]
          ++ (List.range 17).map (fun i ↦ s!"pair[{i}] = {i + 1}")
          ++ out2 ++ ["keccak_cells(pair, st, final=0)", "keccak_cells([18, 19], out, state=st)"])
        .accepts shown2,
      form "keccak_cells" "one argument" ["keccak_cells([1, 2, 3])"] .rejects,
      form "keccak_cells" "three arguments"
        (out2 ++ ["keccak_cells([1, 2, 3], [4], out)"]) .rejects,
      form "keccak_cells" "`out` is `cells`, written"
        ["w = StackBuf(2)", "w[0] = 1", "w[1] = 2", "keccak_cells(w, w)"],
      form "keccak_cells" "`out` in `cells`, not written"
        ["w = StackBuf(3)", "w[0] = 1", "keccak_cells(w, w[1:3])"]]

/-- The cells a `keccak_row` writes under its flags, as `KeccakFlags::written` has them. -/
def written (state two : Bool) (place : Option Nat) : Nat :=
  if state then 13 else if two then 2 else if place == some 14 then 3 else 2

/-- `keccak_row(cells, out, cap=, x0=, x1=, <flags>)`, every combination of its flags included. -/
def keccakRow : List Shape :=
  let call (mode : String) (positions : List Position) (lines : List String → List String)
      (published : List Operand → List String) : Call :=
    { builtin := "keccak_row", mode, positions, lines, published }
  let shown (at_ : Nat) (operands : List Operand) : List String :=
    ends ((operands[at_]?.map (·.cells)).getD [])
  let nine := "[1, 2, 3, 4, 5, 6, 7, 8, 9]"
  let cells : Position :=
    { name := "cells", standard := run .list "cells" 9 true,
      others := runs "cells" [0, 1, 8, 9, 10] true fun kind n ↦
        if n != 9 then .rejects else if kind == .list then .accepts else .silent }
  let out (legal : Nat) (sizes : List Nat) : Position :=
    { name := "out", standard := run .stack "out" legal false,
      others := runs "out" sizes false fun kind n ↦
        if kind == .heapSlice || kind == .runtimeSlice || kind == .heap then .rejects
        else exact legal [.stack, .stackSlice] kind n }
  let slot (v : String) : Position :=
    { name := v, standard := run .stack v 2 true,
      others := runs v [0, 1, 2, 3] true (exact 2 (.list :: slices)) }
  let flag (b : Bool) (name : String) : List String := if b then [s!"{name}=1"] else []
  (call "`two=1`" [cells, out 2 [0, 1, 2, 3, 13]]
    (fun | [cells, out] => [s!"keccak_row({cells}, {out}, two=1)"] | _ => []) (shown 1)).shapes
  ++ (call "`state=1`" [out 13 [0, 1, 2, 12, 13, 14]]
    (fun | [out] => [s!"keccak_row({nine}, {out}, state=1)"] | _ => []) (shown 0)).shapes
  ++ (call "`place=0`" [out 2 [0, 1, 2, 3]]
    (fun | [out] => [s!"keccak_row({nine}, {out}, place=0)"] | _ => []) (shown 0)).shapes
  ++ (call "`place=14`" [out 3 [0, 1, 2, 3, 4]]
    (fun | [out] => [s!"keccak_row({nine}, {out}, place=14)"] | _ => []) (shown 0)).shapes
  ++ (call "`cap=`" [{ name := "cap", standard := run .stack "cap" 4 true,
                       others := runs "cap" [0, 1, 3, 4, 5] true (exact 4 slices) }]
    (fun | [cap] => out2 ++ [s!"keccak_row({nine}, out, cap={cap}, two=1)"] | _ => [])
    (fun _ ↦ shown2)).shapes
  ++ (call "`val=1`" [slot "x0", slot "x1"]
    (fun
      | [x0, x1] => out2 ++
        [s!"keccak_row([1, 2, 3, 0, 0, 393216, 7, 8, 9], out, x0={x0}, x1={x1}, val=1, place=0)"]
      | _ => []) (fun _ ↦ shown2)).shapes
  ++ ([1, 2, 3, 12, 13, 15, 16, 17, 255, 256].map fun place ↦
    form "keccak_row" s!"`place={place}`, `out` `StackBuf(2)`"
      (out2 ++ [s!"keccak_row({nine}, out, place={place})"])
      (if place % 2 == 0 && place < 14 then .accepts else .rejects) shown2)
  ++ (([false, true].flatMap fun odd ↦ [false, true].flatMap fun outOdd ↦
      [false, true].flatMap fun val ↦ [false, true].flatMap fun state ↦
      [false, true].flatMap fun two ↦ [none, some 0, some 14].map fun place ↦
        (odd, outOdd, val, state, two, place)).map fun (odd, outOdd, val, state, two, place) ↦
    let flags := flag odd "odd" ++ flag outOdd "out_odd" ++ flag val "val" ++ flag state "state"
      ++ flag two "two" ++ (place.map (s!"place={·}")).toList
    let message := if val then "[1, 2, 3, 0, 0, 393216, 7, 8, 9]" else nine
    let cells := written state two place
    form "keccak_row" s!"flags `{", ".intercalate flags}`, `out` `StackBuf({cells})`"
      [s!"out = StackBuf({cells})", s!"keccak_row({", ".intercalate ([message, "out"] ++ flags)})"]
      (if (if state then 1 else 0) + (if two then 1 else 0) + (if place.isSome then 1 else 0) != 1
        then .rejects else .silent) ["out[0]", s!"out[{cells - 1}]"])
  ++ (zeros.map fun (what, before, zero, _) ↦
    form "keccak_row" s!"`val=1`, message cell 3 {what}"
      (out2 ++ before
        ++ [s!"keccak_row([1, 2, 3, {zero}, 0, 393216, 7, 8, 9], out, val=1, place=0)"])
      (if zero == "0" || zero == "z[0]" then .accepts else .silent) shown2)
  ++ (zeros.map fun (what, before, zero, _) ↦
    form "keccak_row" s!"`val=1`, `x0=` a list of {what} and `0`"
      (out2 ++ before
        ++ [s!"keccak_row([1, 2, 3, 0, 0, 393216, 7, 8, 9], out, x0=[{zero}, 0], val=1, place=0)"])
      .silent shown2)
  ++ [form "keccak_row" "`two=2`" (out2 ++ [s!"keccak_row({nine}, out, two=2)"]) .rejects,
      form "keccak_row" "`two=0`, `place=0`" (out2 ++ [s!"keccak_row({nine}, out, two=0, place=0)"])
        .accepts shown2,
      form "keccak_row" "`two=` a word"
        (out2 ++ ["n = same(1)", s!"keccak_row({nine}, out, two=n)"]) .rejects,
      form "keccak_row" "`x0=` without `val`"
        (out2 ++ [s!"keccak_row({nine}, out, x0=[1, 0], two=1)"]) .rejects,
      form "keccak_row" "`val=1`, message cell 3 a constant that is not zero"
        (out2 ++ ["keccak_row([1, 2, 3, 4, 0, 393216, 7, 8, 9], out, val=1, place=0)"]) .rejects,
      form "keccak_row" "`val=1`, message cell 4 a frame cell a zero was stored into"
        (out2 ++ ["z = StackBuf(1)", "z[0] = 0",
          "keccak_row([1, 2, 3, 0, z[0], 393216, 7, 8, 9], out, val=1, place=0)"]) .accepts shown2,
      form "keccak_row" "`val=1`, message cell 4 a frame cell another word was stored into"
        (out2 ++ ["z = StackBuf(1)", "z[0] = 5",
          "keccak_row([1, 2, 3, 0, z[0], 393216, 7, 8, 9], out, val=1, place=0)"]) .rejects,
      form "keccak_row" "`val=1`, message cell 4 a word"
        (out2 ++ ["z = same(0)",
          "keccak_row([1, 2, 3, 0, z, 393216, 7, 8, 9], out, val=1, place=0)"]) .rejects,
      form "keccak_row" "`val=1`, a slot's value of more than 20 bytes"
        (out2 ++ ["keccak_row([1, 2, 3, 0, 0, 393216, 7, 8, 9], out, x0=[1, 4294967296], val=1, "
          ++ "place=0)"]),
      form "keccak_row" "`cap=` in `out`'s run, `state=1`"
        ["t = StackBuf(13)", "t[9] = 1", "t[10] = 2", "t[11] = 3", "t[12] = 4",
         s!"keccak_row({nine}, t, cap=t[9:13], state=1)"],
      form "keccak_row" "one argument" [s!"keccak_row({nine})"] .rejects]

/-! ### The assertions -/

/-- `assert_in_k`, `assert_gpow`, the range check and the two assertions on words. -/
def assertions : List Shape :=
  let inK (name word : String) : Position :=
    { name, standard := scalar name word, others := words name word }
  let call (builtin : String) (positions : List Position) (lines : List String → List String) :
      Call := { builtin, positions, lines }
  let outside := "18446744073709551616"
  (call "assert_in_k" [inK "a" "5", inK "b" "6"]
    (fun | [a, b] => [s!"assert_in_k({a}, {b})"] | _ => [])).shapes
  ++ [form "assert_in_k" "a word outside `K` first" [s!"a = same({outside})", "assert_in_k(a, 6)"],
      form "assert_in_k" "a word outside `K` second" [s!"b = same({outside})", "assert_in_k(5, b)"],
      form "assert_in_k" "a constant outside `K`" [s!"assert_in_k({outside}, 6)"],
      form "assert_in_k" "no argument" ["assert_in_k()"] .rejects,
      form "assert_in_k" "one argument" ["assert_in_k(5)"] .rejects,
      form "assert_in_k" "three arguments" ["assert_in_k(5, 6, 7)"] .rejects,
      form "assert_in_k" "as a value" ["x = assert_in_k(5, 6)"]]
  ++ (call "assert_gpow" [inK "x" "GEN ** 3"]
    (fun | [x] => [s!"assert_gpow({x})"] | _ => [])).shapes
  ++ [form "assert_gpow" "the word `0`" ["x = same(0)", "assert_gpow(x)"],
      form "assert_gpow" "the constant `0`" ["assert_gpow(0)"],
      form "assert_gpow" "the word `1`" ["x = same(1)", "assert_gpow(x)"] .accepts,
      form "assert_gpow" "the word `3`, no small power" ["x = same(3)", "assert_gpow(x)"],
      form "assert_gpow" "a word outside `K`" [s!"x = same({outside})", "assert_gpow(x)"],
      form "assert_gpow" "no argument" ["assert_gpow()"] .rejects,
      form "assert_gpow" "two arguments" ["assert_gpow(1, 1)"] .rejects]
  ++ ([(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (8, 7), (8, 8), (65536, 0), (65537, 0),
       (1073741823, 0), (1073741824, 0), (1073741825, 0), (4294967296, 0)].map fun (k, e) ↦
    form "assert log(x) < k" s!"`k = {k}`, `x = GEN ** {e}`"
      [s!"x = same(GEN ** {e})", s!"assert log(x) < {k}"]
      (if 1 ≤ k && k ≤ 2 ^ 30 then .accepts else .rejects))
  ++ [form "assert log(x) < k" "`log(GEN ** 8)`, `x = GEN ** 7`"
        ["x = same(GEN ** 7)", "assert log(x) < log(GEN ** 8)"] .accepts,
      form "assert log(x) < k" "`log(GEN ** 0)`"
        ["x = same(1)", "assert log(x) < log(GEN ** 0)"] .rejects,
      form "assert log(x) < k" "`log(n)`, `n` the word `GEN ** 8`, `x = GEN ** 7`"
        ["x = same(GEN ** 7)", "n = same(GEN ** 8)", "assert log(x) < log(n)"] .accepts,
      form "assert log(x) < k" "`log(n)`, `n` the word `GEN ** 8`, `x = GEN ** 8`"
        ["x = same(GEN ** 8)", "n = same(GEN ** 8)", "assert log(x) < log(n)"] .accepts,
      form "assert log(x) < k" "`log(n)`, `n` the word `1`"
        ["x = same(1)", "n = same(1)", "assert log(x) < log(n)"] .accepts,
      form "assert log(x) < k" "`log(n * GEN ** 1)`, `n` the word `GEN ** 7`"
        ["x = same(GEN ** 7)", "n = same(GEN ** 7)", "assert log(x) < log(n * GEN ** 1)"]
        .accepts,
      form "assert log(x) < k" "`log(n * GEN ** 0)`, `n` the word `GEN ** 8`"
        ["x = same(GEN ** 7)", "n = same(GEN ** 8)", "assert log(x) < log(n * GEN ** 0)"]
        .accepts,
      form "assert log(x) < k" "`log(n * GEN ** 2)`, `n` the word `GEN ** 6`, `x = GEN ** 7`"
        ["x = same(GEN ** 7)", "n = same(GEN ** 6)", "assert log(x) < log(n * GEN ** 2)"]
        .accepts,
      form "assert log(x) < k" "`log(n * GEN ** 2)`, `n` the word `GEN ** 6`, `x = GEN ** 8`"
        ["x = same(GEN ** 8)", "n = same(GEN ** 6)", "assert log(x) < log(n * GEN ** 2)"]
        .accepts,
      form "assert log(x) < k" "`log(n)`, `n` the word `3`, no small power"
        ["x = same(1)", "n = same(3)", "assert log(x) < log(n)"] .accepts,
      form "assert log(x) < k" "`log(n)`, `n` the word `0`"
        ["x = same(1)", "n = same(0)", "assert log(x) < log(n)"] .accepts,
      form "assert log(x) < k" "`log(3)`, no power of `GEN` the compiler knows"
        ["x = same(1)", "assert log(x) < log(3)"],
      form "assert log(x) < k" "`log x` without its parentheses"
        ["x = same(GEN ** 7)", "assert log x < 8"] .accepts,
      form "assert log(x) < k" "`log(x) * 2`" ["x = same(1)", "assert log(x) * 2 < 8"] .rejects,
      form "assert log(x) < k" "no `log`" ["x = same(1)", "assert x < 8"] .rejects,
      form "assert log(x) < k" "a constant on the left" ["assert log(GEN ** 7) < 8"],
      form "assert log(x) < k" "a constant on the left, at the bound" ["assert log(GEN ** 8) < 8"],
      form "assert log(x) < k" "a word that is no power in the memory"
        ["x = same(3)", "assert log(x) < 8"] .accepts,
      form "assert log(x) < k" "`x` a `StackBuf(1)` by its name"
        ["x = StackBuf(1)", "x[0] = 1", "assert log(x) < 8"] .rejects,
      form "assert a == b" "two words that are equal" ["a = same(5)", "b = same(5)",
        "assert a == b"] .accepts,
      form "assert a == b" "two words that differ" ["a = same(5)", "b = same(6)",
        "assert a == b"] .accepts,
      form "assert a == b" "two constants that differ" ["assert 5 == 6"],
      form "assert a == b" "two `StackBuf(1)` by their names"
        ["a = StackBuf(1)", "a[0] = 5", "b = StackBuf(1)", "b[0] = 5", "assert a == b"] .rejects,
      form "assert a != b" "two words that differ" ["a = same(5)", "b = same(6)",
        "assert a != b"] .accepts,
      form "assert a != b" "two words that are equal" ["a = same(5)", "b = same(5)",
        "assert a != b"] .accepts,
      form "assert a != b" "one constant twice" ["assert 5 != 5"] .rejects,
      form "assert a != b" "two constants that differ" ["assert 5 != 6"]]

/-! ### The hints -/

/-- The stream `w` with one entry of `cells` words. -/
def stream (cells : Nat) : List (String × List (List E)) :=
  [("w", [(List.range cells).map fun i ↦ word (11 + i)])]

/-- `hint_witness(dest, "name")` and `x = hint_witness("name")`. -/
def hintWitness : List Shape :=
  let dest : Position :=
    { name := "dest", standard := run .stack "dest" 2 false,
      others := runs "dest" [0, 1, 2, 3] false fun kind n ↦
        if n != 0 && slices.contains kind then .accepts else .silent }
  let d2 := ["d = StackBuf(2)"]
  ({ builtin := "hint_witness", positions := [dest],
     lines := fun | [dest] => [s!"hint_witness({dest}, \"w\")"] | _ => [],
     published := first 3,
     streams := fun operands ↦ stream ((operands.head?.map (·.cells.length)).getD 0) }
    : Call).shapes
  ++ [form "hint_witness" "an entry a value short" (d2 ++ ["hint_witness(d, \"w\")"]) .accepts
        ["d[0]"] (streams := stream 1),
      form "hint_witness" "an entry a value long" (d2 ++ ["hint_witness(d, \"w\")"]) .accepts
        ["d[0]", "d[1]"] (streams := stream 3),
      form "hint_witness" "no stream of the name" (d2 ++ ["hint_witness(d, \"w\")"]) .accepts
        ["d[0]", "d[1]"],
      form "hint_witness" "two entries, two calls"
        (d2 ++ ["e = StackBuf(2)", "hint_witness(d, \"w\")", "hint_witness(e, \"w\")"]) .accepts
        ["d[1]", "e[1]"] (streams := [("w", [[word 11, word 12], [word 13, word 14]])]),
      form "hint_witness" "one destination, two calls"
        (d2 ++ ["hint_witness(d, \"w\")", "hint_witness(d, \"w\")"]) .silent ["d[0]", "d[1]"]
        (streams := [("w", [[word 11, word 12], [word 11, word 12]])]),
      form "hint_witness" "one destination, two calls, entries that differ"
        (d2 ++ ["hint_witness(d, \"w\")", "hint_witness(d, \"w\")"]) .silent ["d[0]", "d[1]"]
        (streams := [("w", [[word 11, word 12], [word 13, word 14]])]),
      form "hint_witness" "a destination written before"
        (d2 ++ ["d[0] = 11", "hint_witness(d, \"w\")"]) .silent ["d[0]", "d[1]"]
        (streams := stream 2),
      form "hint_witness" "a destination written before with another word"
        (d2 ++ ["d[0] = 5", "hint_witness(d, \"w\")"]) .silent ["d[0]", "d[1]"]
        (streams := stream 2),
      form "hint_witness" "the empty name" (d2 ++ ["hint_witness(d, \"\")"]) .rejects,
      form "hint_witness" "a name with a blank" (d2 ++ ["hint_witness(d, \"a b\")"]) .rejects,
      form "hint_witness" "no name" (d2 ++ ["hint_witness(d)"]) .rejects,
      form "hint_witness" "a name that is no string" (d2 ++ ["hint_witness(d, w)"]) .rejects,
      form "hint_witness" "three arguments" (d2 ++ ["hint_witness(d, \"w\", 1)"]) .rejects,
      form "x = hint_witness" "an entry of one value" ["x = hint_witness(\"w\")"] .accepts ["x"]
        (streams := stream 1),
      form "x = hint_witness" "an entry of two values" ["x = hint_witness(\"w\")"] .accepts ["x"]
        (streams := stream 2),
      form "x = hint_witness" "an entry of no value" ["x = hint_witness(\"w\")"] .accepts ["x"]
        (streams := stream 0),
      form "x = hint_witness" "the empty name" ["x = hint_witness(\"\")"] .rejects,
      form "x = hint_witness" "no name" ["x = hint_witness()"] .rejects,
      form "x = hint_witness" "into a stack cell"
        ["s = StackBuf(1)", "s[0] = hint_witness(\"w\")"] .silent ["s[0]"] (streams := stream 1),
      form "x = hint_witness" "in a sum" ["x = hint_witness(\"w\") + 1"] .silent ["x"]
        (streams := stream 1)]

/-- A word of three limbs that differ. -/
def wide : String := "340282366920938463463374607431768211456 + 18446744073709551616 * 6 + 5"

/-- `hint_limbs(dest, value)`. -/
def hintLimbs : List Shape :=
  let dest : Position :=
    { name := "dest", standard := run .stack "dest" 3 false,
      others := runs "dest" [0, 1, 2, 3, 4] false fun kind n ↦
        if kind == .stack then (if 1 ≤ n && n ≤ 3 then .accepts else .rejects)
        else if kind == .stackSlice then .silent else .rejects }
  ({ builtin := "hint_limbs",
     positions := [dest,
       { name := "value", standard := scalar "v" wide, others := words "v" wide }],
     lines := fun | [dest, value] => [s!"hint_limbs({dest}, {value})"] | _ => [],
     published := first 4 } : Call).shapes
  ++ [form "hint_limbs" "one argument" ["d = StackBuf(3)", "hint_limbs(d)"] .rejects,
      form "hint_limbs" "three arguments" ["d = StackBuf(3)", "hint_limbs(d, 5, 3)"] .rejects,
      form "hint_limbs" "a destination written before with the limb"
        ["d = StackBuf(1)", "d[0] = 5", s!"v = same({wide})", "hint_limbs(d, v)"] .silent ["d[0]"],
      form "hint_limbs" "the value a cell of the destination"
        ["d = StackBuf(3)", "d[0] = 5", "hint_limbs(d, d[0])"] .silent ["d[0]", "d[2]"],
      form "hint_limbs" "a destination written before with another word"
        ["d = StackBuf(1)", "d[0] = 6", s!"v = same({wide})", "hint_limbs(d, v)"] .silent ["d[0]"]]

/-- A hint that writes eight bits of a value: its buffer in each kind and at each size, its value
each way a word is written, and then `nbits` at each of `counts`, `bound` the most it takes. -/
def decompose (builtin value : String) (bound : Nat) (counts : List Nat) : List Shape :=
  let bits : Position :=
    { name := "bits", standard := run .stack "bits" 8 false,
      others := runs "bits" [0, 1, 7, 8, 9] false fun kind n ↦
        if kind == .stack || kind == .heap then (if 8 ≤ n then .accepts else .rejects)
        else .silent }
  ({ builtin,
     positions := [bits,
       { name := "value", standard := scalar "v" value, others := words "v" value }],
     lines := fun | [bits, value] => [s!"{builtin}({bits}, {value}, 8)"] | _ => [],
     published := first 8 } : Call).shapes
  ++ (counts.map fun n ↦
    form builtin s!"`nbits = {n}`, `bits` `StackBuf({max n 1})`"
      [s!"bits = StackBuf({max n 1})", s!"v = same({value})", s!"{builtin}(bits, v, {n})"]
      (if n ≤ bound then .accepts else .rejects)
      (if n == 0 then [] else ["bits[0]", s!"bits[{n - 1}]"]))
  ++ [form builtin "`nbits` a word"
        ["bits = StackBuf(8)", s!"v = same({value})", "n = same(8)", s!"{builtin}(bits, v, n)"]
        .rejects,
      form builtin "two arguments" ["bits = StackBuf(8)", s!"{builtin}(bits, 5)"] .rejects,
      form builtin "four arguments" ["bits = StackBuf(8)", s!"{builtin}(bits, 5, 8, 0)"] .rejects,
      form builtin "bits written before with the bits"
        ["bits = StackBuf(1)", "bits[0] = 1", s!"v = same({value})", s!"{builtin}(bits, v, 1)"]
        .silent ["bits[0]"],
      form builtin "bits written before with other words"
        ["bits = StackBuf(1)", "bits[0] = 7", s!"v = same({value})", s!"{builtin}(bits, v, 1)"]
        .silent ["bits[0]"],
      form builtin "the value a cell of the bits"
        ["bits = StackBuf(8)", "bits[0] = 1", s!"{builtin}(bits, bits[0], 8)"] .silent
        ["bits[0]", "bits[7]"]]

/-- `hint_decompose_bits(bits, value, nbits)` and `hint_decompose_bits_exponent(bits, x, nbits)`. -/
def hintBits : List Shape :=
  decompose "hint_decompose_bits" "181" 192 [0, 1, 191, 192, 193]
  ++ decompose "hint_decompose_bits_exponent" "GEN ** 181" 40 [0, 1, 39, 40, 41]
  ++ ([("GEN ** 255", "the last power below `2^nbits`"), ("GEN ** 256", "the power `2^nbits`"),
       ("GEN ** 65535", "a power past `2^nbits`"), ("0", "zero"), ("3", "no small power"),
       ("18446744073709551616", "a word outside `K`")].map fun (value, what) ↦
    form "hint_decompose_bits_exponent" s!"`nbits = 8`, the value {what}"
      ["bits = StackBuf(8)", s!"v = same({value})", "hint_decompose_bits_exponent(bits, v, 8)"]
      .silent ["bits[0]", "bits[7]"])
  ++ [form "hint_decompose_bits" "`nbits = 192`, a value of three limbs"
        ["bits = StackBuf(192)", s!"v = same({wide})", "hint_decompose_bits(bits, v, 192)"]
        .accepts ["bits[64] + bits[65] * 2 + bits[66] * 4", "bits[128] + bits[191] * 2"]]

/-- `hint_decompose_digits_exponent(dest, x, nbits, ndigits, digit_bits, start)`. -/
def hintDigits : List Shape :=
  let builtin := "hint_decompose_digits_exponent"
  let one (shape : String) (dest : Nat) (value nbits ndigits digitBits start : String)
      (reference : Reference) (extra : List String := []) : Shape :=
    form builtin shape
      ([s!"d = StackBuf({max dest 1})", s!"v = same({value})"] ++ extra
        ++ [s!"{builtin}(d, v, {nbits}, {ndigits}, {digitBits}, {start})"])
      reference (if dest == 0 then [] else ["d[0]", s!"d[{dest - 1}]"])
  let dest : Position :=
    { name := "dest", standard := run .stack "dest" 2 false,
      others := runs "dest" [0, 1, 2, 3] false fun kind n ↦
        if kind == .stack || kind == .heap then (if 2 ≤ n then .accepts else .rejects)
        else .silent }
  ({ builtin, positions := [dest],
     lines := fun | [dest] => ["v = same(GEN ** 181)", s!"{builtin}({dest}, v, 8, 2, 4, 0)"]
                  | _ => [],
     published := first 2 } : Call).shapes
  ++ ([0, 1, 7, 8, 9, 39, 40, 41].map fun nbits ↦
    one s!"`nbits = {nbits}`, the value `GEN ** 181`" 2 "GEN ** 181" (toString nbits) "2" "4" "0"
      (if 40 < nbits then .rejects else if 181 < 2 ^ nbits then .accepts else .silent))
  ++ ([0, 1, 2, 3, 10, 11].map fun ndigits ↦
    one s!"`ndigits = {ndigits}`, `dest` `StackBuf({max ndigits 1})`" ndigits "GEN ** 181" "8"
      (toString ndigits) "4" "0" .accepts)
  ++ ([0, 1, 4, 15, 16, 17].map fun digitBits ↦
    one s!"`digit_bits = {digitBits}`" 2 "GEN ** 181" "8" "2" (toString digitBits) "0"
      (if 1 ≤ digitBits && digitBits ≤ 16 then .accepts else .silent))
  ++ ([0, 1, 4, 7, 8, 9, 127, 128, 129, 4294967295, 4294967296].map fun start ↦
    one s!"`start = {start}`" 2 "GEN ** 181" "8" "2" "4" (toString start)
      (if start < 2 ^ 32 then .accepts else .silent))
  ++ [one "`start` the word `GEN ** 4`" 2 "GEN ** 181" "8" "2" "4" "s" .accepts
        ["s = same(GEN ** 4)"],
      one "`start` the word `GEN ** 127`" 2 "GEN ** 181" "8" "2" "4" "s" .accepts
        ["s = same(GEN ** 127)"],
      one "`start` the word `GEN ** 128`" 2 "GEN ** 181" "8" "2" "4" "s" .silent
        ["s = same(GEN ** 128)"],
      one "`start` the word `GEN ** 131071`" 2 "GEN ** 181" "8" "2" "4" "s" .silent
        ["s = same(GEN ** 131071)"],
      one "`start` the word `GEN ** 131072`" 2 "GEN ** 181" "8" "2" "4" "s" .silent
        ["s = same(GEN ** 131072)"],
      one "`start` the word `3`, no small power" 2 "GEN ** 181" "8" "2" "4" "s" .silent
        ["s = same(3)"],
      one "`start` the constant `GEN ** 4`" 2 "GEN ** 181" "8" "2" "4" "GEN ** 4" .silent,
      one "the value `GEN ** 255`, `nbits = 8`" 2 "GEN ** 255" "8" "2" "4" "0" .accepts,
      one "the value `GEN ** 256`, `nbits = 8`" 2 "GEN ** 256" "8" "2" "4" "0" .silent,
      one "the value `GEN ** 131071`, `nbits = 8`" 2 "GEN ** 131071" "8" "2" "4" "0" .silent,
      one "the value `GEN ** 131072`, `nbits = 8`" 2 "GEN ** 131072" "8" "2" "4" "0" .silent,
      one "the value `3`, no small power" 2 "3" "8" "2" "4" "0" .silent,
      one "the value `0`" 2 "0" "8" "2" "4" "0" .silent,
      one "`nbits` a word" 2 "GEN ** 181" "n" "2" "4" "0" .rejects ["n = same(8)"],
      one "`ndigits` a word" 2 "GEN ** 181" "8" "n" "4" "0" .rejects ["n = same(2)"],
      one "`digit_bits` a word" 2 "GEN ** 181" "8" "2" "n" "0" .rejects ["n = same(4)"],
      form builtin "five arguments" ["d = StackBuf(2)", s!"{builtin}(d, 5, 8, 2, 4)"] .rejects,
      form builtin "seven arguments" ["d = StackBuf(2)", s!"{builtin}(d, 5, 8, 2, 4, 0, 0)"]
        .rejects]

/-- `hint_windows_exponent(dest, value, start, width, count[, at])`. -/
def hintWindows : List Shape :=
  let builtin := "hint_windows_exponent"
  let one (shape : String) (dest : Nat) (start width count : String) (reference : Reference)
      (at_ : String := "") (extra : List String := []) (value : String := wide)
      (published : List String := if dest == 0 then [] else ["d[0]", s!"d[{dest - 1}]"]) :
      Shape :=
    form builtin shape
      ([s!"d = StackBuf({max dest 1})", s!"v = same({value})"] ++ extra
        ++ [s!"{builtin}(d, v, {start}, {width}, {count}{at_})"])
      reference published
  let dest : Position :=
    { name := "dest", standard := run .stack "dest" 2 false,
      others := runs "dest" [0, 1, 2, 3] false fun kind n ↦
        if kind == .stack || kind == .heap then (if 2 ≤ n then .accepts else .rejects)
        else .silent }
  ({ builtin, positions := [dest],
     lines := fun | [dest] => ["v = same(181)", s!"{builtin}({dest}, v, 0, 4, 2)"] | _ => [],
     published := first 2 } : Call).shapes
  ++ ([0, 1, 63, 64, 127, 128, 183, 184, 185, 191, 192, 4294967295, 4294967296].map fun start ↦
    one s!"`start = {start}`, two windows of 4" 2 (toString start) "4" "2"
      (if start + 8 ≤ 192 then .accepts else .rejects))
  ++ ([0, 1, 4, 15, 16, 17, 4294967296].map fun width ↦
    one s!"`width = {width}`, two windows from 0" 2 "0" (toString width) "2"
      (if 1 ≤ width && width ≤ 16 then .accepts else .rejects))
  ++ ([0, 1, 2, 3, 12, 13].map fun count ↦
    one s!"`count = {count}`, windows of 16 from 0, `dest` `StackBuf({max count 1})`" count "0"
      "16" (toString count) (if 16 * count ≤ 192 then .accepts else .rejects))
  ++ ([0, 1, 2, 4294967295, 4294967296].map fun at_ ↦
    one s!"`at = {at_}`, two windows, `dest` `StackBuf(3)`" 3 "0" "4" "2"
      (if at_ + 2 ≤ 3 then .accepts else .rejects) s!", {at_}"
      (published := [s!"d[{min at_ 1}]", s!"d[{min at_ 1 + 1}]"]))
  ++ [one "`start` a word" 2 "n" "4" "2" .rejects "" ["n = same(0)"],
      one "`width` a word" 2 "0" "n" "2" .rejects "" ["n = same(4)"],
      one "`count` a word" 2 "0" "4" "n" .rejects "" ["n = same(2)"],
      one "`at` a word" 3 "0" "4" "2" .rejects ", n" ["n = same(1)"],
      form builtin "four arguments" ["d = StackBuf(2)", s!"{builtin}(d, 5, 0, 4)"] .rejects,
      form builtin "seven arguments" ["d = StackBuf(2)", s!"{builtin}(d, 5, 0, 4, 2, 0, 0)"]
        .rejects]

/-- `g = hint_log2_ceil(bits, nbits, floor)`. -/
def hintLog2 : List Shape :=
  let builtin := "hint_log2_ceil"
  let filled (cells : Nat) (value : Nat) : List String :=
    s!"bits = StackBuf({max cells 1})" :: (List.range cells).map fun i ↦
      s!"bits[{i}] = {value / 2 ^ i % 2}"
  let bits : Position :=
    { name := "bits", standard := run .stack "bits" 8 true (fun i ↦ 181 / 2 ^ i % 2),
      others := runs "bits" [0, 1, 7, 8, 9] true (fun kind n ↦
        if kind == .stack || kind == .heap then (if 8 ≤ n then .accepts else .rejects)
        else .silent) fun i ↦ 181 / 2 ^ i % 2 }
  ({ builtin, positions := [bits],
     lines := fun | [bits] => [s!"g = {builtin}({bits}, 8, 0)"] | _ => [],
     published := fun _ ↦ ["g"] } : Call).shapes
  ++ ([0, 1, 2, 3, 4, 5, 127, 128, 129, 255].map fun value ↦
    form builtin s!"`nbits = 8`, the bits of {value}"
      (filled 8 value ++ [s!"g = {builtin}(bits, 8, 0)"]) .accepts ["g"])
  ++ ([0, 1, 7, 9, 127, 128, 129].map fun nbits ↦
    form builtin s!"`nbits = {nbits}`, `bits` `StackBuf({max nbits 1})` of ones"
      (filled nbits (2 ^ nbits - 1) ++ [s!"g = {builtin}(bits, {nbits}, 0)"])
      (if nbits ≤ 128 then .accepts else .rejects) ["g"])
  ++ ([1, 7, 8, 9, 4294967295, 4294967296].map fun floor ↦
    form builtin s!"`floor = {floor}`, the bits of 181"
      (filled 8 181 ++ [s!"g = {builtin}(bits, 8, {floor})"]) .silent ["g"])
  ++ [form builtin "bits that are not written" ["bits = StackBuf(8)", s!"g = {builtin}(bits, 8, 0)"]
        .silent ["g"],
      form builtin "words that are no bits"
        (["bits = StackBuf(8)"] ++ (List.range 8).map (fun i ↦ s!"bits[{i}] = {i + 2}")
          ++ [s!"g = {builtin}(bits, 8, 0)"]) .silent ["g"],
      form builtin "into a stack cell"
        (filled 8 181 ++ ["out = StackBuf(1)", s!"out[0] = {builtin}(bits, 8, 0)"]) .silent
        ["out[0]"],
      form builtin "as a statement" (filled 8 181 ++ [s!"{builtin}(bits, 8, 0)"]),
      form builtin "into a cell of the bits, past the ones it reads"
        (["bits = StackBuf(8)"] ++ (List.range 7).map (fun i ↦ s!"bits[{i}] = {5 / 2 ^ i % 2}")
          ++ [s!"bits[7] = {builtin}(bits, 7, 0)"]) .silent ["bits[7]"],
      form builtin "`nbits` a word"
        (filled 8 181 ++ ["n = same(8)", s!"g = {builtin}(bits, n, 0)"]) .rejects,
      form builtin "`floor` a word"
        (filled 8 181 ++ ["n = same(0)", s!"g = {builtin}(bits, 8, n)"]) .rejects,
      form builtin "two arguments" (filled 8 181 ++ [s!"g = {builtin}(bits, 8)"]) .rejects,
      form builtin "four arguments" (filled 8 181 ++ [s!"g = {builtin}(bits, 8, 0, 0)"]) .rejects]

/-! ### Buffers, slices and lists -/

/-- `HeapBuf`, `StackBuf`, their indices and slices, `addr`, list literals and `print`. -/
def buffers : List Shape :=
  let heap (n : Nat) : List Shape :=
    ([0, n - 1, n, n + 1].eraseDups.map fun k ↦
      form "HeapBuf" s!"`HeapBuf({n})`, a store and a load at `GEN ** {k}`"
        [s!"h = HeapBuf({n})", s!"h[GEN ** {k}] = 5", s!"x = h[GEN ** {k}]"]
        (if k < n then .accepts else .rejects) ["x"])
    ++ ([(0, 0), (0, n), (0, n + 1), (n, n), (n, n + 1), (1, 0)].eraseDups.map fun (lo, hi) ↦
      form "HeapBuf" s!"`HeapBuf({n})`, the slice `[{lo}:{hi}]` a hint fills"
        [s!"h = HeapBuf({n})", s!"hint_witness(h[{lo}:{hi}], \"w\")"]
        (if hi ≤ n && lo < hi then .accepts else if n < hi then .rejects else .silent)
        (if lo < hi && hi ≤ n then [s!"h[GEN ** {lo}]"] else []) (streams := stream (hi - lo)))
  let stack (n : Nat) : List Shape :=
    ([0, n - 1, n, n + 1].eraseDups.map fun k ↦
      form "StackBuf" s!"`StackBuf({n})`, a store and a load at `{k}`"
        [s!"s = StackBuf({n})", s!"s[{k}] = 5", s!"x = s[{k}]"]
        (if k < n then .accepts else .rejects) ["x"])
    ++ ([(0, 0), (0, n), (0, n + 1), (n, n), (n, n + 1), (1, 0)].eraseDups.map fun (lo, hi) ↦
      form "StackBuf" s!"`StackBuf({n})`, the slice `[{lo}:{hi}]` a hint fills"
        [s!"s = StackBuf({n})", s!"hint_witness(s[{lo}:{hi}], \"w\")"]
        (if hi ≤ n && lo < hi then .accepts else if n < hi then .rejects else .silent)
        (if lo < hi && hi ≤ n then [s!"s[{lo}]"] else []) (streams := stream (hi - lo)))
  [0, 1, 2].flatMap heap ++ [0, 1, 2].flatMap stack
  ++ ([0, 1, 2, 4].map fun k ↦
    form "HeapBuf" s!"`HeapBuf(8)`, the integer index `{k}`"
      ["h = HeapBuf(8)", s!"h[{k}] = 5", s!"x = h[{k}]"]
      (if k == 1 then .accepts else .rejects) ["x"])
  ++ [form "HeapBuf" "`HeapBuf(8)`, the index `const(4)`"
        ["h = HeapBuf(8)", "h[const(4)] = 5"] .rejects,
      form "HeapBuf" "`HeapBuf(8)`, the index `2 * 2`" ["h = HeapBuf(8)", "h[2 * 2] = 5"] .rejects,
      form "HeapBuf" "`HeapBuf(8)`, the index `GEN * 2`"
        ["h = HeapBuf(8)", "h[GEN * 2] = 5", "x = h[GEN ** 2]"] .accepts ["x"],
      form "HeapBuf" "`HeapBuf(2)`, the index a word, in it"
        ["h = HeapBuf(2)", "i = same(GEN)", "h[i] = 5", "x = h[i]"] .accepts ["x"],
      form "HeapBuf" "`HeapBuf(2)`, the index a word, past it"
        ["h = HeapBuf(2)", "i = same(GEN ** 2)", "h[i] = 5", "x = h[i]"] .accepts ["x"],
      form "HeapBuf" "`HeapBuf(2)`, a shifted name, in it"
        ["h = HeapBuf(2)", "row = h * GEN ** 1", "row[1] = 5", "x = h[GEN]"] .accepts ["x"],
      form "HeapBuf" "`HeapBuf(2)`, a shifted name, past it"
        ["h = HeapBuf(2)", "row = h * GEN ** 1", "row[GEN] = 5"] .rejects,
      form "HeapBuf" "a load before its store"
        ["h = HeapBuf(1)", "x = h[1]", "h[1] = 5"] .accepts ["x"],
      form "HeapBuf" "one cell stored twice with one word"
        ["h = HeapBuf(1)", "h[1] = 5", "h[1] = 5"] .accepts ["h[1]"],
      form "HeapBuf" "one cell stored twice with two words"
        ["h = HeapBuf(1)", "h[1] = 5", "h[1] = 6"] .accepts,
      form "HeapBuf" "a size that is the constant `GEN ** 2`"
        ["h = HeapBuf(GEN ** 2)", "h[GEN] = 5", "x = h[GEN]"] .accepts ["x"],
      form "HeapBuf" "a size that is the word `GEN ** 2`"
        ["n = hint_witness(\"w\")", "h = HeapBuf(n)", "h[GEN] = 5", "x = h[GEN]"] .accepts ["x"]
        (streams := [("w", [[word 4]])]),
      form "HeapBuf" "a size that is the word `3`, no small power"
        ["n = hint_witness(\"w\")", "h = HeapBuf(n)"] .silent [] (streams := [("w", [[word 3]])]),
      form "HeapBuf" "a size that is the word `0`"
        ["n = hint_witness(\"w\")", "h = HeapBuf(n)"] .silent [] (streams := [("w", [[word 0]])]),
      form "HeapBuf" "a size that is the word `1`, no cell"
        ["n = hint_witness(\"w\")", "h = HeapBuf(n)"] .silent [] (streams := [("w", [[word 1]])]),
      form "HeapBuf" "a size that is a word, after a call"
        ["n = same(GEN ** 2)", "h = HeapBuf(n)", "h[GEN] = 5", "x = h[GEN]"] .silent ["x"],
      form "HeapBuf" "a size of `2^28` cells" ["h = HeapBuf(268435456)"],
      form "HeapBuf" "a size of `2^32` cells" ["h = HeapBuf(4294967296)"],
      form "HeapBuf" "a size of `2^64` cells" ["h = HeapBuf(18446744073709551616)"],
      form "HeapBuf" "no size" ["h = HeapBuf()"] .rejects,
      form "HeapBuf" "two sizes" ["h = HeapBuf(1, 2)"] .rejects,
      form "HeapBuf" "a slice from a word, of 2 cells in `HeapBuf(4)`"
        ["h = HeapBuf(4)", "i = same(GEN)", "hint_witness(h[i:i + 2], \"w\")"] .accepts
        ["h[GEN]", "h[GEN ** 2]"] (streams := stream 2),
      form "HeapBuf" "a slice from a word, of no cell"
        ["h = HeapBuf(4)", "i = same(GEN)", "hint_witness(h[i:i + 0], \"w\")"] .silent []
        (streams := stream 0),
      form "HeapBuf" "a slice from a word, its end another word"
        ["h = HeapBuf(4)", "i = same(GEN)", "j = same(GEN ** 3)",
         "hint_witness(h[i:j], \"w\")"] .rejects [] (streams := stream 2),
      form "HeapBuf" "a slice from a word, its end `2 + i`"
        ["h = HeapBuf(4)", "i = same(GEN)", "hint_witness(h[i:2 + i], \"w\")"] .silent []
        (streams := stream 2),
      form "HeapBuf" "a slice from a product, its end the product and a length"
        ["h = HeapBuf(4)", "i = same(1)",
         "hint_witness(h[i * GEN ** 2:i * GEN ** 2 + 2], \"w\")"] .accepts
        ["h[GEN ** 2]", "h[GEN ** 3]"] (streams := stream 2),
      form "StackBuf" "a slice from a word"
        ["s = StackBuf(4)", "i = same(GEN)", "hint_witness(s[i:i + 2], \"w\")"] .rejects []
        (streams := stream 2),
      form "StackBuf" "the index a word" ["s = StackBuf(2)", "i = same(1)", "s[i] = 5"] .rejects,
      form "StackBuf" "the index a name bound to a constant, and a sum of it"
        ["s = StackBuf(3)", "k = 1", "s[k + 1] = 5", "x = s[2]"] .accepts ["x"],
      form "StackBuf" "the index `3 // 2`, and `3 % 2`"
        ["s = StackBuf(2)", "s[3 // 2] = 5", "x = s[3 % 2]"] .accepts ["x"],
      form "StackBuf" "the name as a word" ["s = StackBuf(1)", "s[0] = 5", "x = s + 1"] .rejects,
      form "StackBuf" "the name stored into a cell"
        ["s = StackBuf(1)", "s[0] = 5", "t = StackBuf(1)", "t[0] = s"] .rejects,
      form "StackBuf" "a load before its store" ["s = StackBuf(1)", "x = s[0]", "s[0] = 5"]
        .silent ["x"],
      form "StackBuf" "one cell stored twice with one word"
        ["s = StackBuf(1)", "s[0] = 5", "s[0] = 5"] .accepts ["s[0]"],
      form "StackBuf" "one cell stored twice with two words"
        ["s = StackBuf(1)", "s[0] = 5", "s[0] = 6"] .accepts,
      form "StackBuf" "a size that is a word" ["n = same(2)", "s = StackBuf(n)"] .rejects,
      form "StackBuf" "a size of `2^20` cells" ["s = StackBuf(1048576)"],
      form "StackBuf" "a size of `2^32` cells" ["s = StackBuf(4294967296)"],
      form "StackBuf" "no size" ["s = StackBuf()"] .rejects,
      form "StackBuf" "a slice of a slice"
        ["s = StackBuf(4)", "hint_witness(s[1:4][1:3], \"w\")"] .silent ["s[2]"]
        (streams := stream 2),
      form "addr" "of `StackBuf(2)`, read through at `1` and `GEN`"
        ["s = StackBuf(2)", "s[0] = 5", "s[1] = 6", "p = addr(s)", "x = p[1]", "y = p[GEN]"]
        .accepts ["x", "y"],
      form "addr" "of `StackBuf(2)`, read through past it"
        ["s = StackBuf(2)", "s[0] = 5", "s[1] = 6", "p = addr(s)", "x = p[GEN ** 2]"]
        .silent ["x"],
      form "addr" "of `StackBuf(2)`, read through at a word"
        ["s = StackBuf(2)", "s[0] = 5", "s[1] = 6", "p = addr(s)", "i = same(GEN)", "x = p[i]"]
        .accepts ["x"],
      form "addr" "of `StackBuf(2)`, stored through"
        ["s = StackBuf(2)", "p = addr(s)", "p[GEN] = 6", "x = s[1]"] .accepts ["x"],
      form "addr" "of `StackBuf(1)`" ["s = StackBuf(1)", "s[0] = 5", "p = addr(s)", "x = p[1]"]
        .accepts ["x"],
      form "addr" "of `StackBuf(0)`" ["s = StackBuf(0)", "p = addr(s)"],
      form "addr" "of a `HeapBuf`" ["h = HeapBuf(2)", "p = addr(h)"],
      form "addr" "of a word" ["x = same(5)", "p = addr(x)"],
      form "addr" "of a stack slice" ["s = StackBuf(2)", "p = addr(s[0:1])"],
      form "addr" "of a stack cell" ["s = StackBuf(2)", "p = addr(s[0])"],
      form "addr" "of a list" ["p = addr([1, 2])"],
      form "addr" "of a constant" ["p = addr(5)"],
      form "addr" "in a product" ["s = StackBuf(2)", "p = addr(s) * GEN"] .rejects,
      form "addr" "in an assertion" ["s = StackBuf(2)", "p = addr(s)", "assert addr(s) == p"]
        .rejects,
      form "addr" "as an argument" ["s = StackBuf(2)", "p = same(addr(s))"] .rejects,
      form "addr" "into a stack cell" ["s = StackBuf(2)", "t = StackBuf(1)", "t[0] = addr(s)"]
        .rejects,
      form "addr" "no argument" ["p = addr()"] .rejects,
      form "addr" "two arguments" ["s = StackBuf(2)", "p = addr(s, s)"] .rejects,
      form "addr" "twice of one run"
        ["s = StackBuf(2)", "s[0] = 5", "p = addr(s)", "q = addr(s)", "assert p == q"] .silent
        ["p[1]", "q[1]"],
      form "list" "no element" ["x = []"],
      form "list" "one element" ["x = [5]", "y = x[0]"] .accepts ["y"],
      form "list" "two elements, read at `1`" ["x = [5, 6]", "y = x[1]"] .accepts ["y"],
      form "list" "two elements, read at `2`" ["x = [5, 6]", "y = x[2]"] .rejects,
      form "list" "an element that is a word" ["v = same(5)", "x = [v, v * 2]", "y = x[1]"]
        .accepts ["y"],
      form "list" "an element that is a list" ["x = [[5], [6]]"],
      form "list" "an element that is a `StackBuf` by its name"
        ["s = StackBuf(1)", "s[0] = 5", "x = [s]"] .rejects,
      form "list" "the elements of the name it rebinds"
        ["s = [5, 6]", "s = [s[1], s[0]]"] .accepts ["s[0]", "s[1]"],
      form "list" "an element stored again with another word" ["x = [5, 6]", "x[0] = 7"] .accepts,
      form "list" "indexed where it is written" ["y = [5, 6][1]"],
      form "list" "as a word" ["x = [5] + 1"],
      form "list" "in a comprehension outside a hash" ["x = [k for k in unroll(0, 2)]"] .silent,
      form "print" "a word" ["x = same(5)", "print(x)"] .accepts,
      form "print" "a label and a word" ["x = same(5)", "print(\"the word\", x)"] .accepts,
      form "print" "a product" ["x = same(5)", "print(x * x)"] .accepts,
      form "print" "a constant" ["print(5)"] .accepts,
      form "print" "a stack cell" ["s = StackBuf(2)", "s[1] = 5", "print(s[1])"] .accepts,
      form "print" "a `StackBuf` by its name" ["s = StackBuf(2)", "s[1] = 5", "print(s)"] .rejects,
      form "print" "a stack slice" ["s = StackBuf(2)", "s[1] = 5", "print(s[0:1])"],
      form "print" "a list" ["print([1, 2])"],
      form "print" "a word nothing wrote" ["s = StackBuf(1)", "print(s[0])"],
      form "print" "no argument" ["print()"] .rejects,
      form "print" "a label alone" ["print(\"the word\")"],
      form "print" "a label and two words" ["x = same(5)", "print(\"the word\", x, x)"] .rejects,
      form "print" "two words" ["x = same(5)", "print(x, x)"] .rejects,
      form "print" "a word and a label" ["x = same(5)", "print(x, \"the word\")"] .rejects,
      form "print" "as a value" ["x = print(5)"] .rejects]

/-! ### Constants -/

/-- Constant arrays, `len`, `const` and a folded `if`. -/
def constants : List Shape :=
  let table := ["A = [5, 6, 7]"]
  ([0, 2, 3].map fun i ↦
    form "constant array" s!"three elements, read at `{i}`" [s!"x = A[{i}]"]
      (if i < 3 then .accepts else .rejects) ["x"] (globals := table))
  ++ [form "constant array" "read at a word" ["i = same(0)", "x = A[i]"] .rejects
        (globals := table),
      form "constant array" "read at an `unroll` counter"
        ["s = StackBuf(3)", "for k in unroll(0, len(A)):", "    s[k] = A[k]"] .accepts
        ["s[0]", "s[2]"] (globals := table),
      form "constant array" "no element" ["for k in unroll(0, len(A)):", "    x = k"] .silent
        (globals := ["A = []"]),
      form "constant array" "no element, read at `0`" ["x = A[0]"] .rejects (globals := ["A = []"]),
      form "constant array" "a trailing comma" ["x = A[1]"] .accepts ["x"]
        (globals := ["A = [5, 6,]"]),
      form "constant array" "an empty element" ["x = A[1]"] .rejects (globals := ["A = [5, , 6]"]),
      form "constant array" "an element that is a list" ["x = A[0]"] .rejects
        (globals := ["A = [[5], [6]]"]),
      form "constant array" "as a size" ["s = StackBuf(A[0])", "s[4] = 1"] .silent ["s[4]"]
        (globals := table),
      form "constant array" "as a heap index, an integer"
        ["h = HeapBuf(8)", "h[A[0]] = 1"] .silent (globals := table),
      form "constant array" "as a heap index, a power"
        ["h = HeapBuf(8)", "h[G[1]] = 1", "x = h[GEN ** 2]"] .accepts ["x"]
        (globals := ["G = [GEN ** 1, GEN ** 2]"]),
      form "constant array" "by its name as a word" ["x = A + 1"] (globals := table),
      form "constant array" "by its name as a hash's cells"
        ["out = StackBuf(2)", "keccak_cells(A, out)"] .silent shown2 (globals := table),
      form "len" "of a constant array" ["x = len(A)"] .accepts ["x"] (globals := table),
      form "len" "of a `StackBuf`" ["s = StackBuf(2)", "x = len(s)"],
      form "len" "of a list" ["x = len([1, 2])"],
      form "len" "of a word" ["v = same(5)", "x = len(v)"],
      form "len" "of a name nothing binds" ["x = len(B)"] .silent (globals := table),
      form "len" "no argument" ["x = len()"],
      form "len" "two arguments" ["x = len(A, A)"] .silent (globals := table),
      form "len" "as a size" ["s = StackBuf(len(A))", "s[2] = 1"] .silent ["s[2]"]
        (globals := table),
      form "len" "as a heap index" ["h = HeapBuf(8)", "h[len(A)] = 1"] .rejects
        (globals := table),
      form "const" "a sum in a value" ["x = const(3 + 1)"] .accepts ["x"],
      form "const" "a difference in a value" ["x = const(3 - 1)"] .accepts ["x"],
      form "const" "a difference below zero" ["x = const(1 - 3)"],
      form "const" "a quotient by zero" ["x = const(3 // 0)"],
      form "const" "a remainder by zero" ["x = const(3 % 0)"],
      form "const" "a power past `2^128`" ["x = const(2 ** 128)"],
      form "const" "a product past `2^128`" ["x = const(2 ** 127 * 2)"],
      form "const" "a power `2^127`" ["x = const(2 ** 127)"] .accepts ["x"],
      form "const" "of a word" ["v = same(3)", "x = const(v + 1)"] .rejects,
      form "const" "of a name bound to a sum" ["n = 2 + 3", "x = const(n + 1)"] .rejects,
      form "const" "of a name bound to a constant" ["n = 5", "x = const(n + 1)"] .accepts ["x"],
      form "const" "of `GEN`" ["x = const(GEN + 1)"],
      form "const" "no argument" ["x = const()"],
      form "const" "in a size" ["s = StackBuf(const(1 + 1))", "s[1] = 5"] .accepts ["s[1]"],
      form "const" "in a condition that holds"
        ["s = StackBuf(1)", "if const(3 + 1 == 4):", "    s[0] = 5", "else:", "    s[0] = 6"]
        .accepts ["s[0]"],
      form "const" "in a condition that does not"
        ["s = StackBuf(1)", "if const(3 + 1 != 4):", "    s[0] = 5", "else:", "    s[0] = 6"]
        .accepts ["s[0]"],
      form "const" "in a condition on a word" ["v = same(3)", "if const(v == 3):", "    x = 1"]
        .rejects,
      form "if" "a condition whose two readings part" ["if 3 + 1 == 4:", "    x = 1"] .rejects,
      form "if" "a condition both readings give" ["s = StackBuf(1)", "if 4 == 4:", "    s[0] = 5",
        "else:", "    s[0] = 6"] .accepts ["s[0]"],
      form "if" "a condition on words outside `K`"
        ["a = same(18446744073709551616)", "b = same(0)", "if a == b:", "    x = 1"] .accepts]

/-- `base ** e`: a power of `GEN` at any compile-time exponent, of another base below `2^32`. -/
def powers : List Shape :=
  let checked := ["def checked(a):", "    assert a == 2", "    return a"]
  ([0, 1, 2, 3, 7, 8, 255, 256, 4294967295, 4294967296].map fun k ↦
    form "**" s!"a word to the power `{k}`" ["v = same(3)", s!"x = v ** {k}"]
      (if k < 2 ^ 32 then .accepts else .rejects) ["x"])
  ++ ([0, 1, 2, 3, 64, 4294967296].map fun k ↦
    form "**" s!"the constant `3` to the power `{k}`, a value" [s!"x = 3 ** {k}"]
      (if k < 2 ^ 32 then .accepts else .rejects) ["x"])
  ++ ([0, 1, 64, 18446744073709551614, 18446744073709551615, 18446744073709551616,
       340282366920938463463374607431768211455].map fun k ↦
    form "**" s!"`GEN ** {k}`" [s!"x = GEN ** {k}"] .accepts ["x"])
  ++ [form "**" "`GEN` to a power of `2^128`"
        ["x = GEN ** 340282366920938463463374607431768211456"] .rejects,
      form "**" "a call to the power `0`, the call's assertion holding"
        ["x = checked(2) ** 0"] .accepts ["x"] (functions := checked),
      form "**" "a call to the power `0`, the call's assertion failing"
        ["x = checked(1) ** 0"] .accepts ["x"] (functions := checked),
      form "**" "a call to the power `2`" ["x = checked(2) ** 2"] .accepts ["x"]
        (functions := checked),
      form "**" "an exponent that is a word" ["v = same(3)", "n = same(2)", "x = v ** n"] .rejects,
      form "**" "an exponent that is a name bound to a constant"
        ["v = same(3)", "n = 5", "x = v ** n"] .accepts ["x"],
      form "**" "an exponent that is `const(2 + 3)`" ["v = same(3)", "x = v ** const(2 + 3)"]
        .accepts ["x"],
      form "**" "an exponent that is a sum" ["v = same(3)", "x = v ** (2 + 3)"] .silent ["x"],
      form "**" "`GEN` to a word" ["n = same(2)", "x = GEN ** n"] .rejects,
      form "**" "a stack cell to a power" ["s = StackBuf(1)", "s[0] = 3", "x = s[0] ** 5"]
        .accepts ["x"],
      form "**" "a `StackBuf` by its name to a power" ["s = StackBuf(1)", "s[0] = 3", "x = s ** 5"]
        .rejects,
      form "**" "a power of a power" ["v = same(3)", "x = (v ** 3) ** 5"] .accepts ["x"],
      form "**" "`2 ** 64`, a value" ["x = 2 ** 64"] .accepts ["x"],
      form "**" "`const(2 ** 64)`, a value" ["x = const(2 ** 64)"] .accepts ["x"],
      form "**" "`2 ** 3` in a size" ["s = StackBuf(2 ** 3)", "s[7] = 5"] .accepts ["s[7]"]]

/-! ### Loops and dispatch -/

/-- `unroll`, `mul_range` and `match`. A loop that never reaches its stop is in a function `main`
does not call: it is compiled and expanded, and not run. -/
def loops : List Shape :=
  let unrolled (lo hi : String) (cells : Nat) (reference : Reference) (extra : List String := [])
      (published : List String := []) : Shape :=
    form "unroll" s!"`unroll({lo}, {hi})`"
      ([s!"s = StackBuf({cells})"] ++ extra
        ++ [s!"for k in unroll({lo}, {hi}):", "    s[k] = k + 5"])
      reference published
  let walked (shape start stop : String) (reference : Reference) (extra : List String := []) :
      Shape :=
    form "mul_range" shape
      (["h = HeapBuf(8)"] ++ extra ++ [s!"for i in mul_range({start}, {stop}):", "    h[i] = i",
        "h[GEN ** 7] = 1"])
      reference ["h[GEN ** 2]", "h[GEN ** 7]"]
  let never (shape start stop : String) (reference : Reference) : Shape :=
    form "mul_range" shape ["x = same(1)"] reference []
      (functions := ["def walk(h):", s!"    for i in mul_range({start}, {stop}):",
        "        h[i] = i", "    return"])
  let arms := ["def arm(i: Const):", "    return i + 10"]
  let matched (shape ranges x : String) (reference : Reference) : Shape :=
    form "match" shape [s!"x = same({x})", s!"r = match(log(x), {ranges})"] reference ["r"]
      (functions := arms)
  [unrolled "0" "0" 1 .accepts, unrolled "0" "1" 1 .accepts [] ["s[0]"],
   unrolled "1" "1" 1 .accepts, unrolled "2" "1" 1 .silent,
   unrolled "0" "3" 3 .accepts [] ["s[0]", "s[2]"],
   unrolled "1" "3" 3 .accepts [] ["s[1]", "s[2]"], unrolled "0" "4" 3 .rejects,
   unrolled "0" "n" 3 .rejects ["n = same(3)"], unrolled "n" "3" 3 .rejects ["n = same(0)"],
   unrolled "0" "n" 3 .accepts ["n = 3"] ["s[0]", "s[2]"],
   unrolled "0" "const(1 + 2)" 3 .accepts [] ["s[0]", "s[2]"],
   unrolled "0" "1 + 2" 3 .accepts [] ["s[0]", "s[2]"],
   unrolled "0" "GEN" 3 .silent, unrolled "0" "4294967296" 3 .rejects,
   form "unroll" "`2^20 + 1` copies" ["for k in unroll(0, 1048577):", "    x = k"] .rejects,
   form "unroll" "`2^20 + 1` copies from `2^20`"
     ["for k in unroll(1048576, 2097153):", "    x = k"] .rejects,
   form "unroll" "one argument" ["for k in unroll(3):", "    x = k"] .rejects,
   form "unroll" "three arguments" ["for k in unroll(0, 3, 1):", "    x = k"] .rejects,
   form "unroll" "its counter rebound in the body"
     ["s = StackBuf(2)", "for k in unroll(0, 2):", "    s[k] = k", "    k = 0"] .accepts
     ["s[0]", "s[1]"],
   form "unroll" "its counter rebound in a nested `if`"
     ["for k in unroll(0, 2):", "    if const(k == 0):", "        k = 7", "    x = k"],
   walked "from `1` to `GEN ** 3`" "1" "GEN ** 3" .accepts,
   walked "from `GEN` to `GEN ** 3`" "GEN" "GEN ** 3" .accepts,
   walked "from `GEN ** 2` to `GEN ** 3`" "GEN ** 2" "GEN ** 3" .accepts,
   walked "from `GEN ** 3` to `GEN ** 3`, an empty range" "GEN ** 3" "GEN ** 3" .accepts,
   walked "from `1` to the word `GEN ** 3`" "1" "n" .accepts ["n = same(GEN ** 3)"],
   walked "from `1` to the word `1`, an empty range" "1" "n" .accepts ["n = same(1)"],
   walked "from `2`, the integer" "2" "GEN ** 3" .silent,
   walked "from `4`, the integer" "4" "GEN ** 3" .silent,
   walked "from the word `1`" "n" "GEN ** 3" .rejects ["n = same(1)"],
   walked "from a name bound to `GEN`" "n" "GEN ** 3" .silent ["n = GEN"],
   never "from `GEN ** 4` to `GEN ** 3`, never reached, not run" "GEN ** 4" "GEN ** 3" .silent,
   never "from `1` to `0`, never reached, not run" "1" "0" .silent,
   never "from `0`, not run" "0" "GEN ** 3" .silent,
   never "from `3`, no power the compiler knows, not run" "3" "GEN ** 3" .silent,
   never "from `1` to `3`, not run" "1" "3" .silent,
   form "mul_range" "one argument" ["for i in mul_range(GEN ** 3):", "    x = i"] .rejects,
   form "mul_range" "three arguments" ["for i in mul_range(1, GEN ** 3, GEN):", "    x = i"]
     .rejects,
   form "mul_range" "a `StackBuf` read in the body, all of it written"
     ["s = StackBuf(2)", "s[0] = 5", "s[1] = 6", "h = HeapBuf(4)",
      "for i in mul_range(1, GEN ** 3):", "    h[i] = s[0] + s[1]"] .accepts
     ["h[1]", "h[GEN ** 2]"],
   form "mul_range" "a `StackBuf` stored into in the body"
     ["s = StackBuf(2)", "for i in mul_range(1, GEN ** 2):", "    s[0] = 5"],
   form "mul_range" "a name of the enclosing function read after the body binds it"
     ["x = same(5)", "h = HeapBuf(4)", "for i in mul_range(1, GEN ** 2):", "    h[i] = x",
      "    x = 6"] .rejects,
   form "mul_range" "a `return` in the body"
     ["h = HeapBuf(4)", "for i in mul_range(1, GEN ** 3):", "    h[i] = 5", "    return",
      "h[GEN ** 3] = 6"] .accepts ["h[1]", "h[GEN ** 3]"],
   matched "one arm, the first power" "range(0, 1), lambda j: arm(j)" "GEN ** 0" .accepts,
   matched "one arm, the power past it" "range(0, 1), lambda j: arm(j)" "GEN ** 1" .accepts,
   matched "three arms, the last" "range(0, 3), lambda j: arm(j)" "GEN ** 2" .accepts,
   matched "three arms, the power past them" "range(0, 3), lambda j: arm(j)" "GEN ** 3" .accepts,
   matched "three arms, the word `0`" "range(0, 3), lambda j: arm(j)" "0" .accepts,
   matched "three arms, the word `3`, no small power" "range(0, 3), lambda j: arm(j)" "3" .accepts,
   matched "no arm" "range(0, 0), lambda j: arm(j)" "GEN ** 0" .silent,
   matched "arms from `1`" "range(1, 3), lambda j: arm(j)" "GEN ** 1" .rejects,
   matched "arms to below their start" "range(2, 1), lambda j: arm(j)" "GEN ** 0" .silent,
   matched "two ranges that meet" "range(0, 2), lambda j: arm(1), range(2, 4), lambda j: arm(j)"
     "GEN ** 3" .accepts,
   matched "two ranges with a gap" "range(0, 2), lambda j: arm(1), range(3, 4), lambda j: arm(j)"
     "GEN ** 3" .rejects,
   matched "two ranges that overlap" "range(0, 2), lambda j: arm(1), range(1, 4), lambda j: arm(j)"
     "GEN ** 3" .rejects,
   matched "`2^16` arms, the last" "range(0, 65536), lambda j: same(j)" "GEN ** 65535" .accepts,
   matched "`2^16 + 1` arms" "range(0, 65537), lambda j: same(j)" "GEN ** 0" .rejects,
   matched "9997 arms, each a specialization" "range(0, 9997), lambda j: arm(j)" "GEN ** 9996"
     .accepts,
   matched "9998 arms, each a specialization" "range(0, 9998), lambda j: arm(j)" "GEN ** 9997"
     .silent,
   matched "9999 arms, each a specialization" "range(0, 9999), lambda j: arm(j)" "GEN ** 9998"
     .silent,
   matched "a range to a word" "range(0, n), lambda j: arm(j)" "GEN ** 0" .rejects,
   form "match" "into a stack cell, in the buffer"
     ["s = StackBuf(2)", "x = same(GEN)", "s[1] = match(log(x), range(0, 2), lambda j: arm(j))"]
     .accepts ["s[1]"] (functions := arms),
   form "match" "into a stack cell, past the buffer"
     ["s = StackBuf(2)", "x = same(GEN)", "s[2] = match(log(x), range(0, 2), lambda j: arm(j))"]
     .rejects (functions := arms),
   form "match" "into a heap cell"
     ["h = HeapBuf(2)", "x = same(GEN)", "h[GEN] = match(log(x), range(0, 2), lambda j: arm(j))"]
     .rejects (functions := arms),
   form "match" "two targets, a name and a stack cell"
     ["s = StackBuf(2)", "x = same(GEN)", "a, s[1] = match(log(x), range(0, 2), lambda j: two(j))"]
     .accepts ["a", "s[1]"] (functions := ["def two(i: Const):", "    return i, i + 10"]),
   form "match" "two targets, one stack cell twice"
     ["s = StackBuf(2)", "x = same(GEN)",
      "s[0], s[0] = match(log(x), range(0, 2), lambda j: two(j))"]
     .silent ["s[0]"] (functions := ["def two(i: Const):", "    return i, i + 10"]),
   form "match" "two targets, an arm of one result"
     ["x = same(GEN)", "a, b = match(log(x), range(0, 2), lambda j: arm(j))"] .rejects
     (functions := arms),
   form "match" "without `log`"
     ["x = same(GEN)", "r = match(x, range(0, 2), lambda j: arm(j))"] .silent (functions := arms),
   form "match" "an arm that takes a `StackBuf`, not inlined"
     ["s = StackBuf(2)", "s[0] = 5", "s[1] = 6", "x = same(GEN)",
      "r = match(log(x), range(0, 2), lambda j: pick(s, j))"] .rejects ["r"]
     (functions := ["def pick(s: StackBuf(2), i: Const):", "    return s[i]"]),
   form "match" "an arm that takes a `StackBuf`, inlined"
     ["s = StackBuf(2)", "s[0] = 5", "s[1] = 6", "x = same(GEN)",
      "r = match(log(x), range(0, 2), lambda j: pick(s, j))"] .accepts ["r"]
     (functions := ["@inline", "def pick(s: StackBuf(2), i: Const):", "    return s[i]"])]

/-! ### A run through a call -/

/-- `StackBuf` parameters and returns, a call's targets, and a call's counts. -/
def parameters : List Shape :=
  let sum := ["def sum(s: StackBuf(2)):", "    return s[0] + s[1] * 3"]
  let pair := ["def pair(a, b):", "    out = StackBuf(2)", "    out[0] = a", "    out[1] = b",
    "    return out"]
  let argument : Position :=
    { name := "s", standard := run .stack "s" 2 true,
      others := runs "s" [0, 1, 2, 3] true fun kind n ↦
        if kind == .stack then (if n == 2 then .accepts else .rejects)
        else if kind == .stackSlice || kind == .heapSlice || kind == .runtimeSlice then .rejects
        else .silent }
  ({ builtin := "a `StackBuf` parameter", functions := sum, positions := [argument],
     lines := fun | [s] => [s!"x = sum({s})"] | _ => [], published := fun _ ↦ ["x"] }
    : Call).shapes
  ++ [form "a `StackBuf` parameter" "of no cell" ["s = StackBuf(0)", "x = none(s)"] .silent ["x"]
        (functions := ["def none(s: StackBuf(0)):", "    return 5"]),
      form "a `StackBuf` parameter" "a cell stored into with the word it holds"
        ["s = StackBuf(2)", "s[0] = 5", "s[1] = 6", "x = pin(s)"] .accepts ["x"]
        (functions := ["def pin(s: StackBuf(2)):", "    s[0] = 5", "    return s[1]"]),
      form "a `StackBuf` parameter" "a cell stored into with another word"
        ["s = StackBuf(2)", "s[0] = 5", "s[1] = 6", "x = pin(s)"] .accepts ["x"]
        (functions := ["def pin(s: StackBuf(2)):", "    s[0] = 7", "    return s[1]"]),
      form "a `StackBuf` parameter" "a cell read past the run"
        ["s = StackBuf(2)", "s[0] = 5", "s[1] = 6", "x = past(s)"] .rejects ["x"]
        (functions := ["def past(s: StackBuf(2)):", "    return s[2]"]),
      form "a `StackBuf` parameter" "in an inlined function, a longer run given"
        ["s = StackBuf(3)", "s[0] = 5", "s[1] = 6", "s[2] = 7", "x = sum(s)"] .rejects ["x"]
        (functions := "@inline" :: sum),
      form "a `StackBuf` parameter" "to `main`" ["x = same(1)"] .silent []
        (functions := ["def other(s: StackBuf(2)):", "    return s[0]"]),
      form "a `StackBuf` return" "two cells, read at `0` and `1`"
        ["d = pair(5, 6)"] .accepts ["d[0]", "d[1]"] (functions := pair),
      form "a `StackBuf` return" "two cells, read at `2`" ["d = pair(5, 6)", "x = d[2]"] .rejects
        (functions := pair),
      form "a `StackBuf` return" "into two names" ["a, b = pair(5, 6)"] .rejects
        (functions := pair),
      form "a `StackBuf` return" "as a statement" ["pair(5, 6)"] .accepts (functions := pair),
      form "a `StackBuf` return" "as a word" ["x = pair(5, 6) + 1"] .rejects (functions := pair),
      form "a `StackBuf` return" "into a hash" ["out = StackBuf(2)", "d = pair(5, 6)",
        "keccak(d, d, out)"] .accepts shown2 (functions := pair),
      form "a `StackBuf` return" "of a slice" ["d = part(5, 6)"] .silent ["d[0]"]
        (functions := ["def part(a, b):", "    out = StackBuf(3)", "    out[0] = a",
          "    out[1] = b", "    out[2] = b", "    return out[0:2]"]),
      form "a `StackBuf` return" "of a list" ["d = listed(5, 6)"] .silent ["d[0]", "d[1]"]
        (functions := ["def listed(a, b):", "    return [a, b]"]),
      form "a `StackBuf` return" "of a run and a word" ["d, x = both(5, 6)"] .silent ["d[1]", "x"]
        (functions := ["def both(a, b):", "    out = StackBuf(2)", "    out[0] = a",
          "    out[1] = b", "    return out, a"]),
      form "a `StackBuf` return" "of a parameter" ["s = StackBuf(2)", "s[0] = 5", "s[1] = 6",
        "d = back(s)"] .silent ["d[0]", "d[1]"]
        (functions := ["def back(s: StackBuf(2)):", "    return s"]),
      form "a call's targets" "a stack cell, in the buffer" ["s = StackBuf(2)", "s[1] = same(5)"]
        .accepts ["s[1]"],
      form "a call's targets" "a stack cell, past the buffer" ["s = StackBuf(2)", "s[2] = same(5)"]
        .rejects,
      form "a call's targets" "a heap cell" ["h = HeapBuf(2)", "h[GEN] = same(5)"] .accepts
        ["h[GEN]"],
      form "a call's targets" "a stack slice" ["s = StackBuf(2)", "s[0:1] = same(5)"],
      form "a call's targets" "a name and a stack cell"
        ["s = StackBuf(2)", "a, s[1] = two(5)"] .silent ["a", "s[1]"]
        (functions := ["def two(a):", "    return a, a * 3"]),
      form "a call's targets" "two cells of one buffer"
        ["s = StackBuf(2)", "s[0], s[1] = two(5)"] .silent ["s[0]", "s[1]"]
        (functions := ["def two(a):", "    return a, a * 3"]),
      form "a call's targets" "one stack cell twice"
        ["s = StackBuf(2)", "s[0], s[0] = two(5)"] .silent ["s[0]"]
        (functions := ["def two(a):", "    return a, a * 3"]),
      form "a call's targets" "a stack cell past the buffer, of two"
        ["s = StackBuf(2)", "a, s[2] = two(5)"] .rejects
        (functions := ["def two(a):", "    return a, a * 3"]),
      form "a call's targets" "a heap cell, of two"
        ["h = HeapBuf(2)", "a, h[GEN] = two(5)"] .rejects
        (functions := ["def two(a):", "    return a, a * 3"]),
      form "a call's targets" "a stack cell written before with the result"
        ["s = StackBuf(1)", "s[0] = 5", "s[0] = same(5)"] .accepts ["s[0]"],
      form "a call's targets" "a stack cell written before with another word"
        ["s = StackBuf(1)", "s[0] = 6", "s[0] = same(5)"] .accepts,
      form "a call" "more names than results" ["a, b = same(5)"] .rejects,
      form "a call" "fewer names than results" ["x = two(5)"] .rejects
        (functions := ["def two(a):", "    return a, a"]),
      form "a call" "an argument short" ["x = same()"] .rejects,
      form "a call" "an argument long" ["x = same(5, 6)"] .rejects,
      form "a call" "a function nothing defines" ["x = other(5)"] .rejects,
      form "a call" "a `Const` parameter given a word" ["v = same(1)", "x = fixed(v)"] .rejects
        (functions := ["def fixed(i: Const):", "    return i + 1"])]

/-- Every shape. -/
def all : List Shape :=
  keccak ++ keccakCells ++ keccakRow ++ assertions ++ hintWitness ++ hintLimbs ++ hintBits
    ++ hintDigits ++ hintWindows ++ hintLog2 ++ buffers ++ constants ++ powers ++ loops
    ++ parameters

/-! ### The three verdicts on a shape -/

/-- A shape's verdicts. -/
structure Row where
  shape : Shape
  /-- `compiles`, or the refusal, the parser's included. -/
  compiler : String
  /-- `expands`, or the refusal; nothing of a source that has no syntax tree. -/
  frontEnd : String := ""
  /-- The two runs, where both sides take the shape. -/
  runs : String := ""
  /-- What parts, where two of the three do. -/
  parted : List String := []

/-- A source before the compiler and the front end: the compiler's verdict, and the expansion or
its refusal. Nothing where the source has no syntax tree, but the parser's answer. -/
def taken (rust : Driver) (path source : String) :
    IO (Except String (String × Except String Core.Program)) := do
  IO.FS.writeFile path source
  let answer ← rust.answer ["front", path]
  match answer.splitOn "\t" with
  | [verdict, tree] =>
    match Front.program tree with
    | .ok read => return .ok (verdict, Expand.expandProgram read)
    | .error e => return .ok (verdict, .error s!"the syntax tree was not read: {e}")
  | _ => return .error answer

/-- The word the expansion's run left in cell `i` of the public input, if it wrote one. -/
def left (state : Interp.IState) (i : Nat) : Option E :=
  (state.cls[Interp.Node.mem (Interp.keyOf (gpowK i))]?).bind (state.known[·]?)

/-- The two runs of a shape both sides take: what they came to, and what parts. The expansion
runs with the public input's cells open, and the bytecode must hold on the words it stored there
and, where it stored one, fail on another. Where the expansion fails, the two run again without
the published words, on zeros. -/
def compared (rust : Driver) (path : String) (shape : Shape) (functions : Core.Program) :
    IO (String × List String) := do
  let bytecode (x y : E) : IO Front.Outcome := Front.bytecodeRuns <$>
    rust.answer (["exec", path] ++ limbs x ++ limbs y ++ witnessWords shape.streams)
  match Front.expansionOn functions none shape.streams with
  | (.holds, some state) =>
    let (x, y) := ((left state 0).getD 0, (left state 1).getD 0)
    match ← bytecode x y with
    | .stopped why => return (s!"not compared: {why}", [])
    | .fails why =>
      return (s!"the expansion holds; the bytecode: {why}", ["the expansion alone holds"])
    | .holds =>
      if shape.published.isEmpty then return ("both hold", [])
      if (left state 0).isNone then return ("both hold; nothing wrote the first word published", [])
      match ← bytecode (x + 1) y with
      | .fails _ => return ("both hold, on the same words", [])
      | _ => return ("both hold; the bytecode on another first word too",
          ["the bytecode holds on a word the expansion does not publish"])
  | (.stopped why, _) => return (s!"not compared: {why}", [])
  | (first, _) =>
    let why := match first with
      | .fails why => why
      | _ => ""
    match ← taken rust path (shape.source false) with
    | .ok ("ok", .ok unpublished) =>
      let expansion := (Front.expansionOn unpublished (some (0, 0)) shape.streams).1
      match expansion, ← bytecode 0 0 with
      | .stopped why, _ | _, .stopped why => return (s!"not compared: {why}", [])
      | .fails _, .fails _ => return ("both fail", [])
      | .holds, .holds => return (s!"both hold; the expansion fails on a published word: {why}",
          ["the expansion fails on a word it publishes"])
      | .holds, .fails why => return (s!"the expansion holds; the bytecode: {why}",
          ["the expansion alone holds"])
      | .fails why, .holds => return (s!"the bytecode holds; the expansion: {why}",
          ["the bytecode alone holds"])
    | _ => return ("not compared: the source without its published words is not taken", [])

/-- The three verdicts on a shape, and the runs where both sides take it. -/
def row (rust : Driver) (dir : System.FilePath) (shape : Shape) : IO Row := do
  let path := (dir / "shape.py").toString
  let against (compiled expanded : Bool) : List String :=
    match shape.reference with
    | .accepts => if compiled && expanded then [] else ["the reference takes it"]
    | .rejects => if compiled || expanded then ["the reference rejects it"] else []
    | .silent => []
  match ← taken rust path shape.source with
  | .error parser => return { shape, compiler := parser, parted := against false false }
  | .ok (verdict, expansion) =>
    let compiled := verdict == "ok"
    let compiler := if compiled then "compiles" else verdict
    match expansion with
    | .error e =>
      return { shape, compiler, frontEnd := e,
               parted := (if compiled then ["the compiler alone takes it"] else [])
                 ++ against compiled false }
    | .ok functions =>
      if !compiled then
        return { shape, compiler, frontEnd := "expands",
                 parted := "the front end alone takes it" :: against false true }
      let (runs, parted) ← compared rust path shape functions
      return { shape, compiler, frontEnd := "expands", runs, parted := parted ++ against true true }

/-- The partings that are known, each with what tells its rows: the compiler's refusals the front
end is known not to make, what the interpreter does otherwise than the runner by its design, and
where the reference is narrower than both. -/
def recorded : List (String × (Row → Bool)) :=
  let run (row : Row) (part : String) : Bool := Front.has row.runs part
  [("a `keccak` destination of one cell, which the front end alone takes (FINDINGS.md, 5)",
    fun row ↦ Front.has row.compiler "a keccak destination is a 2-cell run (the digest)"
      && row.frontEnd == "expands"),
   ("a `HeapBuf` after a call, which the compiler alone moves or refuses (`lower/hoist.rs`)",
    fun row ↦ Front.has row.compiler "follows the function's first call"
      && row.frontEnd == "expands"),
   ("a hint's exponent or start past its bound: the runner finds any logarithm below `2^17`, "
      ++ "the interpreter none past the bound (FINDINGS.md, 6)",
    fun row ↦ run row "the bytecode holds"
      && (run row "not below g^(2^" || run row "not below g^128")),
   ("a word used before anything wrote it: the runner reads zero or links the cells, and the "
      ++ "interpreter stops",
    fun row ↦ run row "the bytecode holds" && (run row "hint_log2_ceil of unwritten bits"
      || run row "is read before it is written")),
   ("`addr` of one run twice: one address to the runner, two to the interpreter, which places "
      ++ "no frame",
    fun row ↦ row.shape.builtin == "addr" && run row "the bytecode holds"
      && run row "write-once conflict linking"),
   ("a store through a word past its `HeapBuf`: on another cell in each runner's memory",
    fun row ↦ row.shape.builtin == "HeapBuf" && run row "the expansion holds"
      && Front.has row.shape.shape "the index a word, past it"),
   ("`keccak_cells` of a slice from a runtime start: both take it, the reference names only "
      ++ "compile-time bounds (FINDINGS.md, 7)",
    fun row ↦ row.shape.builtin == "keccak_cells" && row.parted == ["the reference rejects it"]
      && Front.has row.shape.shape "from a runtime start"),
   ("`addr` outside a whole right-hand side: both take it, the reference does not "
      ++ "(FINDINGS.md, 8)",
    fun row ↦ row.shape.builtin == "addr" && row.parted.contains "the reference rejects it"
      && row.frontEnd == "expands" && row.compiler == "compiles")]

/-- The record a parted row is under, if it is under one. -/
def Row.record (row : Row) : Option String :=
  if row.parted.isEmpty then none else (recorded.find? (·.2 row)).map (·.1)

/-- A verdict in a table's cell: without the harness's word for the kind of refusal and the
source line, on one line, no longer than a line of the table bears. -/
def cell (text : String) : String :=
  let text := ["compile-panic ", "parse-error ", "parse-panic "].foldl (fun text start ↦
    if text.startsWith start then String.ofList (text.toList.drop start.length) else text) text
  let text := if text.startsWith "line " then
    ": ".intercalate ((text.splitOn ": ").drop 1) else text
  let text := String.ofList (text.toList.map fun c ↦ if c == '|' || c == '\n' then ' ' else c)
  if text.length ≤ 110 then text else
    -- A cut may fall inside a code span, which is then closed.
    let kept := text.toList.take 107
    String.ofList kept ++ (if (kept.filter (· == '`')).length % 2 == 1 then "`" else "") ++ "..."

/-- The table, builtin by shape, in Markdown. -/
def table (rows : List Row) : List String :=
  ["| | builtin or form | shape | the compiler | the front end | `zkDSL.md` | the runs | parts |",
   "|---|---|---|---|---|---|---|---|"]
  ++ rows.zipIdx.map fun (row, i) ↦
    let reference := match row.shape.reference with
      | .accepts => "takes it"
      | .rejects => "rejects it"
      | .silent => ""
    "| " ++ " | ".intercalate [toString (i + 1), s!"`{row.shape.builtin}`", row.shape.shape,
      cell row.compiler, cell row.frontEnd, reference, cell row.runs,
      "; ".intercalate row.parted ++ (row.record.map (s!" (recorded: {·})")).getD ""] ++ " |"

end Shapes

/-- The three verdicts agree on every shape of the enumeration, and where the compiler and the
front end both take one, so do the runs. -/
def shapes (rust : Driver) (dir : System.FilePath) : Property IO := propertyM do
  pure do
    let rows ← evalIO (Shapes.all.mapM (Shapes.row rust dir))
    let parted := rows.filter fun row ↦ !row.parted.isEmpty && row.record.isNone
    for row in parted do
      annotate s!"{row.shape.builtin}, {row.shape.shape}: {"; ".intercalate row.parted}\n{
        row.shape.source}the compiler: {row.compiler}\nthe front end: {row.frontEnd}\n{row.runs}"
    ensure parted.isEmpty s!"{parted.length} shapes of {rows.length} on which two of the compiler, {
      ""}the front end and the reference part, under no record"
    for (name, tells) in Shapes.recorded do
      ensure (rows.any fun row ↦ !row.parted.isEmpty && tells row)
        s!"no shape parts as recorded: {name}"

end ZkdslProperty

/-- The driver: the Rust binary's path may be given, and after it the number of programs. After
`shapes` it prints the table of the shapes and checks nothing. -/
def main (args : List String) : IO UInt32 := do
  let table := args.head? == some "shapes"
  let args := if table then args.drop 1 else args
  let path := args.head?.getD "scripts/zkdsl-property/target/release/leanvm-zkdsl-property"
  let rust ← ZkdslProperty.Driver.start path
  if table then
    let dir ← IO.FS.createTempDir
    let rows ← ZkdslProperty.Shapes.all.mapM (ZkdslProperty.Shapes.row rust dir)
    for line in ZkdslProperty.Shapes.table rows do IO.println line
    IO.FS.removeDirAll dir
    return 0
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
      ((ZkdslProperty.frontEnd rust dir).withTests (20 * count)).withCoverFrom 100),
     ("the compiler and the front end agree with the reference on every shape",
      (ZkdslProperty.shapes rust dir).withTests 1)]
    (select := select)
  IO.FS.removeDirAll dir
  return if ok then 0 else 1
