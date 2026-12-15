import Hedgehog
import Statement.LeanSphincs
import Statement.LeanXmss
import Statement.Fast.Keccak
import Common.KnownAnswers
import LeanVM.Cli.Common

/-!
# The signature schemes, the Rust and the statement's, on generated inputs

`scheme-vectors` runs the statement's leanSPHINCS and leanXMSS on EthLib's test vectors. This driver
generates the inputs (lean-hedgehog): keys, messages, and signatures altered a few bytes at a time,
in the regions a signature is made of. The Rust (`scripts/scheme-property`,
`leanvm-scheme-property`: `lean_sphincs` and `lean_xmss`) signs, and then

* a signature the Rust made verifies, by the Rust and by the statement's `verifyWithKeccak`;
* on an altered key, message or signature the two verdicts are the same: a signature the Rust
  accepts and the statement refuses would be a forgery the theorems do not cover.

The leanXMSS key of the specification hashes all `2^32` one-time keys, so the key here is pruned
(`LeanXmssExpandedSecretKey::pruned`) to twelve leaf indices, under two of the nodes the signer
stores, drawn anew at each run. The verifier is the same for a pruned key.

    cargo build --release --manifest-path scripts/scheme-property/Cargo.toml
    lake build scheme-property
    lake exe scheme-property          # 20 cases of each
    lake exe scheme-property scripts/scheme-property/target/release/leanvm-scheme-property 200
-/

open Hedgehog HashSig LeanVM.Cli

namespace SchemeProperty

/-! ## The process -/

structure Driver where
  stdin : IO.FS.Handle
  stdout : IO.FS.Handle

def Driver.start (path : String) : IO Driver := do
  let child ← IO.Process.spawn
    { cmd := path, stdin := .piped, stdout := .piped, stderr := .inherit }
  pure ⟨child.stdin, child.stdout⟩

/-- Send a command, its words separated by tabs, and read its result line. -/
def Driver.send (driver : Driver) (words : List String) : IO String := do
  driver.stdin.putStrLn ("\t".intercalate words)
  driver.stdin.flush
  let line ← driver.stdout.getLine
  if line.isEmpty then throw (IO.userError "the process gave no answer")
  pure (String.ofList (line.toList.filter (· ≠ '\n')))

def Driver.ask (driver : Driver) (words : List String) : TestT IO String :=
  evalIO (driver.send words)

/-! ## Bytes -/

/-- Bytes in hexadecimal. -/
def hex (bytes : List ℕ) : String :=
  String.join (bytes.map fun b ↦
    let digits := Nat.toDigits 16 b
    String.ofList (if digits.length = 1 then '0' :: digits else digits))

/-- The bytes of a hexadecimal string. -/
def unhex (s : String) : List ℕ :=
  let rec go : List Char → List ℕ
    | a :: b :: rest => (16 * (hexDigit? a).getD 0 + (hexDigit? b).getD 0) :: go rest
    | _ => []
  go s.toList

/-- Bytes as the statement's decoders read them. -/
def byteList (bytes : List ℕ) : List UInt8 := bytes.map UInt8.ofNat

/-- The statement's leanSPHINCS verdict on bytes: a key, a message or a signature of another
length than its own is refused. -/
def sphincsVerdict (key message signature : List ℕ) : Bool :=
  match Sphincs.PublicKey.ofBytes? (byteList key), Message.ofBytes? (byteList message),
      Sphincs.Signature.ofBytes? (byteList signature) with
  | some key, some message, some signature => Sphincs.verifyWithKeccak key message signature
  | _, _, _ => false

/-- The statement's leanXMSS verdict on bytes. -/
def xmssVerdict (key message signature : List ℕ) : Bool :=
  match LeanXmss.PublicKey.ofBytes? (byteList key), Message.ofBytes? (byteList message),
      LeanXmss.Signature.ofBytes? (byteList signature) with
  | some key, some message, some signature => LeanXmss.verifyWithKeccak key message signature
  | _, _, _ => false

/-! ## Generators -/

def genByte : Gen ℕ := Gen.nat (.constant 0 255)

/-- A seed: 32 bytes. -/
def gen32 : Gen (List ℕ) := Gen.list (.singleton 32) genByte

/-- A message: 40 bytes. -/
def genMessage : Gen (List ℕ) := Gen.list (.singleton 40) genByte

/-- Where a signature, a key or a message is altered, and to what. -/
inductive Target where
  | key
  | message
  | signature
  deriving Repr, BEq

structure Alteration where
  target : Target
  position : ℕ
  byte : ℕ
  deriving Repr

/-- An alteration: of the key, of the message, or of the signature in one of its `regions`, each a
start and a length, so that short regions (an index, a counter) are altered as often as long ones. -/
def genAlteration (regions : List (ℕ × ℕ)) : Gen Alteration := do
  let target ← Gen.frequency [(1, pure .key), (1, pure .message), (6, pure .signature)]
  let position ← match target with
    | .signature => do
      let (start, length) ← Gen.element regions
      (start + ·) <$> Gen.nat (.constant 0 (length - 1))
    | _ => Gen.nat (.constant 0 39)
  pure ⟨target, position, ← genByte⟩

/-- The bytes altered. -/
def alter (alterations : List Alteration) (target : Target) (bytes : List ℕ) : List ℕ :=
  alterations.foldl (fun bytes a ↦ if a.target == target then bytes.set a.position a.byte else bytes)
    bytes

/-- A leanSPHINCS signature's regions: the randomizer, the FORS openings, and each layer's counter,
chain values and path, the layers' trees of heights 5, 5 and 20 from the bottom. -/
def sphincsRegions : List (ℕ × ℕ) :=
  [(0, 20), (20, 3740), (3760, 4), (3764, 800), (4564, 100),
    (4664, 4), (4668, 800), (5468, 100),
    (5568, 4), (5572, 800), (6372, 400)]

/-- A leanXMSS signature's regions: the leaf index, the randomizer, the chain values and the
path. -/
def xmssRegions : List (ℕ × ℕ) := [(0, 4), (4, 20), (24, 1600), (1624, 640)]

/-! ## leanSPHINCS -/

/-- A signature the Rust makes verifies, by the Rust and by the statement. -/
def sphincsSigns (rust : Driver) : Property IO := propertyM do
  let seed ← forAllWith hex gen32
  let message ← forAllWith hex genMessage
  pure do
    classify "message has a zero byte" (message.contains 0)
    classify "seed has a zero byte" (seed.contains 0)
    let key ← rust.ask ["skeygen", hex seed]
    let signature ← rust.ask ["ssign", hex seed, hex message]
    (← rust.ask ["sverify", key, hex message, signature]) === "true"
    ensure (sphincsVerdict (unhex key) message (unhex signature))
      "the statement refuses the Rust's signature"

/-- On an altered key, message or signature the Rust's verdict is the statement's. -/
def sphincsVerdicts (rust : Driver) : Property IO := propertyM do
  let seed ← forAllWith hex gen32
  let message ← forAllWith hex genMessage
  let alterations ← forAll (Gen.list (.linear 1 3) (genAlteration sphincsRegions))
  pure do
    let touched (t : Target) := alterations.any (fun a ↦ a.target == t)
    classify "key altered" (touched .key)
    classify "message altered" (touched .message)
    cover 20 "signature altered" (touched .signature)
    let key := alter alterations .key (unhex (← rust.ask ["skeygen", hex seed]))
    let signature :=
      alter alterations .signature (unhex (← rust.ask ["ssign", hex seed, hex message]))
    let message := alter alterations .message message
    let verdict := sphincsVerdict key message signature
    classify "verdict true" verdict
    classify "verdict false" !verdict
    (← rust.ask ["sverify", hex key, hex message, hex signature]) === toString verdict

/-! ## leanXMSS -/

/-- The leaf indices of the key: twelve, six on each side of a multiple of `2^10`, so under two of
the nodes the signer stores. -/
structure Leaves where
  first : ℕ
  deriving Repr

def Leaves.last (leaves : Leaves) : ℕ := leaves.first + 11

/-- Leaf indices anywhere in the tree of `2^32`. -/
def genLeaves : Gen Leaves :=
  (fun node ↦ ⟨2 ^ 10 * node - 6⟩) <$> Gen.nat (.constant 1 (2 ^ 22 - 1))

/-- A leaf index of the key. -/
def genLeaf (leaves : Leaves) : Gen ℕ := Gen.nat (.constant leaves.first leaves.last)

/-- A signature the Rust makes verifies, by the Rust and by the statement, and is the same when it
is asked again. -/
def xmssSigns (rust : Driver) (key : String) (leaves : Leaves) : Property IO := propertyM do
  let message ← forAllWith hex genMessage
  let leaf ← forAll (genLeaf leaves)
  pure do
    classify "leaf below the node boundary" (leaf < leaves.first + 6)
    classify "leaf at or above the node boundary" (leaves.first + 6 ≤ leaf)
    classify "first leaf of the pruned range" (leaf == leaves.first)
    classify "last leaf of the pruned range" (leaf == Leaves.last leaves)
    let signature ← rust.ask ["xsign", hex message, toString leaf]
    (← rust.ask ["xverify", key, hex message, signature]) === "true"
    ensure (xmssVerdict (unhex key) message (unhex signature))
      "the statement refuses the Rust's signature"
    (← rust.ask ["xsign", hex message, toString leaf]) === signature

/-- On an altered key, message or signature the Rust's verdict is the statement's. -/
def xmssVerdicts (rust : Driver) (key : String) (leaves : Leaves) : Property IO := propertyM do
  let message ← forAllWith hex genMessage
  let leaf ← forAll (genLeaf leaves)
  let alterations ← forAll (Gen.list (.linear 1 3) (genAlteration xmssRegions))
  pure do
    let touched (t : Target) := alterations.any (fun a ↦ a.target == t)
    classify "key altered" (touched .key)
    classify "message altered" (touched .message)
    cover 20 "signature altered" (touched .signature)
    classify "leaf below the node boundary" (leaf < leaves.first + 6)
    classify "leaf at or above the node boundary" (leaves.first + 6 ≤ leaf)
    let signature :=
      alter alterations .signature (unhex (← rust.ask ["xsign", hex message, toString leaf]))
    let key := alter alterations .key (unhex key)
    let message := alter alterations .message message
    let verdict := xmssVerdict key message signature
    classify "verdict true" verdict
    classify "verdict false" !verdict
    (← rust.ask ["xverify", hex key, hex message, hex signature]) === toString verdict

end SchemeProperty

/-- The driver: the Rust binary's path may be given, and after it the number of cases of each. -/
def main (args : List String) : IO UInt32 := do
  let path := args.head?.getD "scripts/scheme-property/target/release/leanvm-scheme-property"
  let rust ← SchemeProperty.Driver.start path
  let count := (args[1]?.bind String.toNat?).getD 20
  let seed ← Gen.sample SchemeProperty.gen32
  let leaves ← Gen.sample SchemeProperty.genLeaves
  let key ← rust.send
    ["xkeygen", SchemeProperty.hex seed, toString leaves.first, toString leaves.last]
  IO.println s!"leanXMSS key seed {SchemeProperty.hex seed}, leaves {leaves.first} to {leaves.last}"
  let select ← Selection.fromEnv
  let ok ← checkGroup "the signature schemes, the Rust and the statement's" [
    ("leanSPHINCS signs what verifies", (SchemeProperty.sphincsSigns rust).withTests count),
    ("leanSPHINCS verdicts on altered inputs",
      ((SchemeProperty.sphincsVerdicts rust).withTests count).withCoverFrom 20),
    ("leanXMSS signs what verifies",
      (SchemeProperty.xmssSigns rust key leaves).withTests count),
    ("leanXMSS verdicts on altered inputs",
      ((SchemeProperty.xmssVerdicts rust key leaves).withTests count).withCoverFrom 20)]
    (select := select)
  return if ok then 0 else 1
