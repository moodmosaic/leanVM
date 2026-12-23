import Hedgehog
import Common.Fast.Arith
import Fast.Copy
import Spec.Schemes.LeanDa

-- The statement's LeanDA, compiled with the fast forms.
fast_copy_modules Spec

/-!
# LeanDA, the Rust against the statement's, on generated blobs

The Rust (`scripts/da-property`, `leanvm-da-property`: `lean_da::BlobMatrix` and `verify_cell`)
encodes and commits to blobs this driver generates (lean-hedgehog), and then

* **a codeword is a codeword**: it starts with the payload (the statement's code is systematic),
  and it is orthogonal to the dual codeword `L(x) = ∏_j (1 + z^(2^j) Ŵ_j(x))` of a generated
  challenge `z` (`dualCodewordAt`, `innerProduct`), which only the values of a polynomial of degree
  below `2^13` are for more than a few `z`. The normalized subspace polynomials `Ŵ_j` are computed
  here from their recurrence, `W_0 = x`, `W_(j+1) = W_j (W_j + W_j(e_j))`, `Ŵ_j = W_j / W_j(e_j)`;
* **the commitment is the statement's** (`commitCells` over Keccak-f[1600]) of the Rust's rows;
* **a cell's opening verifies**, by `verify_cell` and by the path's climb to the commitment; and
  with the commitment, the cell, the path, the indices or the number of blobs altered, the two
  verdicts are the same. The statement defines the commitment and no opening, so the climb is
  written here (`climb`) over the statement's hash of a cell, of a pair of nodes and of the row
  count (`keccakOver`, `cellBytes`, `digestBytes`, `countDigest`), as `commitCells` hashes them;
* **a zero cell is refused at a padding row's index**: an all-zero blob's row is a padding row's,
  so its cell and path climb to the commitment from any row, and `verify_cell` must refuse the
  rows from the number of blobs on by its bound alone.

    cargo build --release --manifest-path scripts/da-property/Cargo.toml
    lake build da-property
    lake exe da-property             # 20 cases of each; a commitment hashes megabytes in Lean
-/

open Hedgehog LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanDa

namespace DaProperty

/-! ## The process -/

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

/-! ## Symbols and bytes -/

/-- Word `k` of blob `blob` of seed `seed`, as `word` of the Rust harness. -/
def mix (seed blob k : UInt64) : UInt64 :=
  let w := (seed + blob * 0x1000001B3 + k) * 0x9E3779B97F4A7C15
  ((w <<< 23) ||| (w >>> 41)) ^^^ k

/-- Symbol `s` of blob `blob`: two words below `limit`, zero from it on. -/
def symbol (seed : UInt64) (limit blob s : Nat) : Symbol :=
  if s < limit then
    ⟨K.ofLane (mix seed (UInt64.ofNat blob) (UInt64.ofNat (2 * s))),
      K.ofLane (mix seed (UInt64.ofNat blob) (UInt64.ofNat (2 * s + 1)))⟩
  else 0

/-- The little-endian lane at an offset. -/
def laneAt (bytes : ByteArray) (offset : Nat) : UInt64 :=
  (List.range 8).foldr (fun k acc ↦ acc * 256 + (bytes.get! (offset + k)).toUInt64) 0

/-- The symbols of bytes, sixteen a symbol: limb `0`, then limb `1`. -/
def symbolsOf (bytes : ByteArray) : Array Symbol :=
  Array.ofFn (n := bytes.size / 16) fun i ↦
    ⟨K.ofLane (laneAt bytes (16 * i.val)), K.ofLane (laneAt bytes (16 * i.val + 8))⟩

def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

/-- The bytes of a hexadecimal string. -/
def unhex (s : String) : ByteArray :=
  let rec go : List Char → List UInt8
    | a :: b :: rest => UInt8.ofNat (16 * hexDigit a + hexDigit b) :: go rest
    | _ => []
  ⟨(go s.toList).toArray⟩

def hex (bytes : ByteArray) : String :=
  String.join (bytes.toList.map fun b ↦
    let digits := Nat.toDigits 16 b.toNat
    String.ofList (if digits.length = 1 then '0' :: digits else digits))

/-- 32 bytes as the statement's digest: four little-endian words. -/
def digestOf (bytes : ByteArray) (offset : Nat := 0) : Digest256 :=
  Vector.ofFn fun i : Fin 4 ↦ laneAt bytes (offset + 8 * i.val)

/-! ## The membership test -/

/-- `Ŵ_j(point b)` for `j < 13` and `b < 2^14`. -/
def subspaceTables : Array (Array K) := Id.run do
  let mut w : Array K := Array.ofFn (n := 2 ^ 14) fun b ↦ K.ofBits b.val
  let mut tables := #[]
  for j in [0:13] do
    let atBasis := w[2 ^ j]!
    tables := tables.push (w.map (· * atBasis⁻¹))
    w := w.map fun v ↦ v * (v + atBasis)
  pure tables

/-- Whether a row is orthogonal to the dual codeword of `z`. -/
def member (tables : Array (Array K)) (z : E) (row : Array Symbol) : Bool :=
  let powers := (List.range 13).foldl (fun zs _ ↦ zs.push (zs.back! * zs.back!)) #[z]
  let sum := (List.range (2 ^ 14)).foldl (fun acc b ↦
    let weight := (List.range 13).foldl
      (fun weight j ↦ weight * ((1 : E) + powers[j]! * ofK ((tables[j]!)[b]!))) (1 : E)
    acc + weight * (row[b]!).toE) (0 : E)
  sum == 0

/-! ## Generators -/

def genLane : Gen UInt64 :=
  Gen.choice [Gen.integral (.exponential 0 (UInt64.ofNat (2 ^ 64 - 1))),
    Gen.integral (.constant 0 (UInt64.ofNat (2 ^ 64 - 1)))]

def genE : Gen E := do
  let a ← genLane
  let b ← genLane
  let c ← genLane
  pure (E.ofLimbs (K.ofLane a) (K.ofLane b) (K.ofLane c))

/-- How much of a blob is not zero: none of it, a few symbols, or all. -/
def genLimit : Gen Nat :=
  Gen.choice [Gen.nat (.constant 0 3), Gen.nat (.linear 0 8192), pure 8192]

/-- The rows of the kept matrix, read from the files the Rust writes. -/
def rows (rust : Driver) (dir : System.FilePath) (count : Nat) : TestT IO (Array (Array Symbol)) := do
  let mut out := #[]
  for i in [0:count] do
    let file := (dir / s!"row{i}.bin").toString
    (← rust.ask ["row", toString i, file]) === "ok"
    out := out.push (symbolsOf (← evalIO (IO.FS.readBinFile file)))
  pure out

/-! ## The properties -/

/-- A codeword starts with its payload and passes the membership test. -/
def codewords (rust : Driver) (tables : Array (Array K)) (dir : System.FilePath) :
    Property IO := propertyM do
  let seed ← forAll genLane
  let limit ← forAll genLimit
  let count ← forAll (Gen.nat (.constant 1 3))
  let z ← forAllWith (fun z ↦ s!"{z.c0.lane} {z.c1.lane} {z.c2.lane}") genE
  pure do
    classify "no payload" (limit == 0)
    cover 10 "partial payload" (0 < limit && limit < 8192)
    classify "full payload" (limit == 8192)
    classify "one blob" (count == 1)
    cover 10 "several blobs" (2 ≤ count)
    let root ← rust.ask ["build", toString seed.toNat, toString limit, toString count]
    ensure (root.length == 64) s!"no commitment: {root}"
    for (row, i) in (← rows rust dir count).zipIdx do
      annotate s!"row {i}"
      row.size === 2 ^ 14
      ensure ((List.range (2 ^ 13)).all fun s ↦ row[s]! == symbol seed limit i s)
        "the codeword does not start with its payload"
      ensure (member tables z row) "the codeword fails the membership test"

/-- The commitment is the statement's, of the Rust's rows. -/
def commitments (rust : Driver) (dir : System.FilePath) : Property IO := propertyM do
  let seed ← forAll genLane
  let limit ← forAll genLimit
  let count ← forAll (Gen.nat (.constant 1 2))
  pure do
    classify "no payload" (limit == 0)
    classify "partial or full payload" (limit != 0)
    classify "one blob" (count == 1)
    classify "two blobs" (count == 2)
    let root ← rust.ask ["build", toString seed.toNat, toString limit, toString count]
    let rows ← rows rust dir count
    let cells : Fin (rows.size * 128) → Cell :=
      fun p s ↦ (rows[p.val / 128]!)[128 * (p.val % 128) + s.val]!
    let digest := commitCells keccakF1600 cells
    hex ⟨(digestBytes digest).toArray⟩ === root

/-- What of an opening is altered. -/
inductive Alteration where
  | root (position : Nat) (byte : UInt8)
  | cell (position : Nat) (byte : UInt8)
  | path (position : Nat) (byte : UInt8)
  | blobs (count : Nat)
  | blob (index : Nat)
  | column (index : Nat)
  deriving Repr

def genAlteration : Gen Alteration := do
  let byte ← Gen.integral (.constant 0 255)
  Gen.choice [.root <$> Gen.nat (.constant 0 31) <*> pure byte,
    .cell <$> Gen.nat (.constant 0 2047) <*> pure byte,
    .path <$> Gen.nat (.constant 0 383) <*> pure byte,
    .blobs <$> Gen.nat (.constant 0 40), .blob <$> Gen.nat (.constant 0 40),
    .column <$> Gen.choice [Gen.nat (.constant 0 127), Gen.nat (.constant 128 300)]]

/-- The node a path climbs to from the leaf `node` at `position`, from the leaves up: a node at an
even position is hashed before its sibling, one at an odd position after it, as `merkleRoot` pairs
neighbours. -/
def climb (node : Digest256) (position : Nat) (path : List Digest256) : Digest256 :=
  (path.foldl (fun (node, position) sibling ↦
    (keccakOver keccakF1600 (if position % 2 == 0 then digestBytes node ++ digestBytes sibling
      else digestBytes sibling ++ digestBytes node), position / 2)) (node, position)).1

/-- Whether the cell's digest climbs the path from `position`, in its blob's tree and then in the
tree over the blob roots, to the node the commitment hashes with the row count (`commitCells`). A
root, a cell or a path of another length does not. -/
def climbs (root : ByteArray) (count position : Nat) (cell path : ByteArray) : Bool :=
  if root.size = 32 ∧ cell.size = 2048 ∧ path.size = 384 then
    let symbols := symbolsOf cell
    let leaf := keccakOver keccakF1600 (cellBytes fun s ↦ symbols[s.val]!)
    let top := climb leaf position ((List.range 12).map fun k ↦ digestOf path (32 * k))
    keccakOver keccakF1600 (digestBytes top ++ digestBytes (countDigest count)) == digestOf root
  else false

/-- The verdict on an opening: the cell climbs from its position. With the crate's refusals of
what the types leave out: more blobs than `maxRows`, a blob or a column out of range. -/
def verdict (root : ByteArray) (count blob column : Nat) (cell path : ByteArray) : Bool :=
  if h : count ≤ maxRows ∧ blob < count ∧ column < 128 then
    climbs root count (cellPosition (r := count) ⟨blob, h.2.1⟩ ⟨column, h.2.2⟩).val cell path
  else false

/-- A cell's opening verifies by both, and altered the two verdicts are the same. -/
def openings (rust : Driver) : Property IO := propertyM do
  let seed ← forAll genLane
  let limit ← forAll genLimit
  let count ← forAll (Gen.nat (.constant 1 4))
  let blob ← forAll (Gen.nat (.constant 0 (count - 1)))
  let column ← forAll (Gen.nat (.constant 0 127))
  let alterations ← forAll (Gen.list (.linear 1 2) genAlteration)
  pure do
    let changed (f : Alteration → Bool) := alterations.any f
    classify "root altered" (changed (fun | .root .. => true | _ => false))
    classify "cell altered" (changed (fun | .cell .. => true | _ => false))
    classify "path altered" (changed (fun | .path .. => true | _ => false))
    classify "blob count altered" (changed (fun | .blobs .. => true | _ => false))
    classify "blob index altered" (changed (fun | .blob .. => true | _ => false))
    classify "column altered" (changed (fun | .column .. => true | _ => false))
    classify "no payload" (limit == 0)
    classify "several blobs" (2 ≤ count)
    let root := unhex (← rust.ask ["build", toString seed.toNat, toString limit, toString count])
    let opening ← rust.ask ["cell", toString blob, toString column]
    let (cell, path) := match opening.splitOn " " with
      | [cell, path] => (unhex cell, unhex path)
      | _ => (ByteArray.empty, ByteArray.empty)
    let ask (root : ByteArray) (count blob column : Nat) (cell path : ByteArray) :=
      rust.ask ["verify", hex root, toString count, toString blob, toString column, hex cell,
        hex path]
    (← ask root count blob column cell path) === "true"
    ensure (verdict root count blob column cell path) "the Rust's opening does not climb to the root"
    let (root, count, blob, column, cell, path) := alterations.foldl
      (fun (root, count, blob, column, cell, path) alteration ↦
        match alteration with
        | .root position byte => (root.set! position byte, count, blob, column, cell, path)
        | .cell position byte => (root, count, blob, column, cell.set! position byte, path)
        | .path position byte => (root, count, blob, column, cell, path.set! position byte)
        | .blobs n => (root, n, blob, column, cell, path)
        | .blob i => (root, count, i, column, cell, path)
        | .column j => (root, count, blob, j, cell, path))
      (root, count, blob, column, cell, path)
    let alteredVerdict := verdict root count blob column cell path
    classify "altered opening verifies" alteredVerdict
    classify "altered opening refused" !alteredVerdict
    (← ask root count blob column cell path) === toString alteredVerdict

/-- A cell of an all-zero blob, opened at every row's index. A padding row is the zero codeword
too, so the cell and its path climb to the commitment at a padding row's index as at a blob's, and
there the bound on the blob's index alone refuses the opening. -/
def paddingRows (rust : Driver) : Property IO := propertyM do
  let seed ← forAll genLane
  let count ← forAll (Gen.nat (.constant 1 31))
  let blob ← forAll (Gen.nat (.constant 0 (count - 1)))
  let column ← forAll (Gen.nat (.constant 0 127))
  let index ← forAll (Gen.frequency
    [(1, Gen.nat (.constant 0 31)), (1, Gen.element [count, 31])])
  pure do
    cover 30 "a padding row's index" (count ≤ index)
    classify "the first padding row's index" (index == count)
    classify "the last row's index" (index == 31)
    classify "a blob's index" (index < count)
    let root := unhex (← rust.ask ["build", toString seed.toNat, "0", toString count])
    let opening ← rust.ask ["cell", toString blob, toString column]
    let (cell, path) := match opening.splitOn " " with
      | [cell, path] => (unhex cell, unhex path)
      | _ => (ByteArray.empty, ByteArray.empty)
    ensure (climbs root count (128 * index + column) cell path)
      "the zero cell does not climb from that row"
    (← rust.ask ["verify", hex root, toString count, toString index, toString column, hex cell,
      hex path]) === toString (decide (index < count))

end DaProperty

/-- The driver: the Rust binary's path may be given, and after it the number of cases of each (a
quarter of it for the commitments, which hash megabytes). -/
def main (args : List String) : IO UInt32 := do
  let path := args.head?.getD "scripts/da-property/target/release/leanvm-da-property"
  let rust ← DaProperty.Driver.start path
  let count := (args[1]?.bind String.toNat?).getD 20
  let dir ← IO.FS.createTempDir
  let tables := DaProperty.subspaceTables
  let select ← Selection.fromEnv
  let ok ← checkGroup "LeanDA, the Rust against the statement's" [
    ("a codeword starts with its payload and is a codeword",
      ((DaProperty.codewords rust tables dir).withTests count).withCoverFrom 20),
    ("the commitment is the statement's",
      (DaProperty.commitments rust dir).withTests (count / 4 + 1)),
    ("an opening's verdict is its path's climb, altered or not",
      (DaProperty.openings rust).withTests count),
    ("a zero cell is refused at a padding row's index",
      ((DaProperty.paddingRows rust).withTests count).withCoverFrom 20)] (select := select)
  IO.FS.removeDirAll dir
  return if ok then 0 else 1
