import Hedgehog

/-!
# The recursion guest on witnesses changed one hint at a time

The guest (`guests/lean_ethereum.py`) reads its witness through `hint_witness`, in some fifty
streams, and what it reads is the prover's to choose: a hint is sound only if the guest then
constrains it. This driver takes the witness of an honest aggregation, changes one word of one hint
(a bit flipped, the word replaced, set to a power of `g`, or multiplied by one: the guest counts
and addresses in exponents, so `g^k` and the honest word times `g` or `g^(-1)` are the words a
range check or a missing equation would let through), runs the guest again on the same public
input, and requires that it **refuses** (`scripts/guest-property`, `leanvm-guest-property`, which
reads the witness through the hook `aggregation`'s tests forge one with and runs `cpu::execute`).
A changed hint the guest accepts is a value the prover is free to choose; whether that matters is
then a question about that hint.

Some words are never read, and the guest accepts any value there. They are named here, each with
the rule the driver checks in place of refusal, so that a new accepted word is a failure:

* `stream`, a child's proof: the buffer holds `STREAM_CAP` words and a proof is shorter, so its
  tail is unread. An accepted word's successors are accepted too, and word 0 never is.
* `merkle_caps`, node `k` at words `2k`, `2k + 1`: there is no node 0, and the children of a node
  that `merkle_cap_active` leaves inactive are not hashed (`verify_merkle_cap`). An accepted word
  past the first two has its node's sibling accepted too.
* `merkle_cap_active`: no node 0, and the root is always hashed, so flags 0 and 1 are unread. Any
  other flag is read as zero or not zero (`if flags[GEN ** node] != 0`), so an active node's flag
  may be any nonzero `K` word: the same witness written otherwise. The flag of a cap leaf that no
  path reaches, under a hashed parent, is unread too, and zero in an honest witness. An accepted
  flag past the first two is one that zero is refused for, or one that is zero already.
* `block_group_order`: "pull's slots go unread", the groups of the second side, words 9 to 17 at
  this configuration.
* `wots_chain`: a chain at its top digit is its own end (`wots_chain` takes the branch with no
  steps); its start is read only for the first two chains, whose ends are hash value slots. For a
  later chain `i`, both words of its slot are unread. An accepted word is of a chain `i ≥ 2`, with
  its sibling word accepted too.

One word is read and still the prover's: `da_pick`, the slot of the DA digest a node publishes, a
child's or its own. A node with a blob publishes its own; without one it picks, and two slots
with one digest, of one blob or of none (the zero digest), are the same statement. An accepted
`da_pick` names a slot of the node's, and the slots it is accepted for are those of the honest
one's digest and no other (`daSlots`, which every generated node is also put to).

Two words of two hints, and three words of three hints, are also changed at once; a group accepted
only when each changed word is not refused alone is the rule they check. It is not a proof of
anything: a run the interpreter refuses is not thereby one no trace exists for.

The witnesses are those of five nodes written out, and of generated ones (`shapes`): a node of one
to four children, each a leaf of one of four signers covering a signature of either scheme, a
blob, or several of them, or a node over two leaves, the node covering claims of its own or none.
Two of them of one signer cover a claim twice, or hold one blob.

    cargo build --release --manifest-path scripts/guest-property/Cargo.toml
    lake build guest-property
    lake exe guest-property            # 300 changes of each kind of node, and 10 generated nodes
    lake exe guest-property scripts/guest-property/target/release/leanvm-guest-property 5000
-/

open Hedgehog

namespace GuestProperty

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

/-- A hint stream of the captured witness: its name, its entries, and its longest entry's words. -/
structure Stream where
  name : String
  entries : Nat
  words : Nat
  deriving Repr

/-- The streams `capture` printed. -/
def streamsOf (line : String) : List Stream :=
  (line.splitOn " ").filterMap fun s ↦
    match s.splitOn ":" with
    | [name, entries, words] => some ⟨name, entries.toNat?.getD 0, words.toNat?.getD 0⟩
    | _ => none

/-- A change of one word: a bit flipped, the word replaced, set to `g^k`, or multiplied by `g^k`. -/
inductive Change where
  | flip (bit : Nat)
  | set (c0 c1 c2 : Nat)
  | power (k : Nat)
  | scale (k : Int)
  deriving Repr

/-- The harness's command for a change at a position. -/
def Change.command (change : Change) (position : List String) : List String :=
  match change with
  | .flip bit => ["flip"] ++ position ++ [toString bit]
  | .set c0 c1 c2 => ["change"] ++ position ++ [toString c0, toString c1, toString c2]
  | .power k => ["power"] ++ position ++ [toString k]
  | .scale k => ["scale"] ++ position ++ [toString k]

/-- A power of `g`: a small exponent, or one at a size the guest counts in. -/
def genPower : Gen Nat :=
  Gen.choice [Gen.nat (.linear 0 40), Gen.element [63, 64, 65, 127, 128, 129, 191, 192, 255, 256],
    Gen.nat (.exponential 0 (2 ^ 20))]

def genChange : Gen Change :=
  Gen.choice [.flip <$> Gen.nat (.constant 0 191),
    .set <$> Gen.element [0, 1, 2] <*> Gen.element [0, 1] <*> Gen.element [0, 1],
    .set <$> Gen.nat (.exponential 0 (2 ^ 64 - 1)) <*> Gen.nat (.exponential 0 (2 ^ 64 - 1))
      <*> Gen.nat (.exponential 0 (2 ^ 64 - 1)),
    .power <$> genPower,
    .scale <$> Gen.element [1, -1, 2, -2]]

/-- A replacement of a word, the only kind `change2` carries. -/
def genSet : Gen Change :=
  .set <$> Gen.element [0, 1, 2] <*> Gen.element [0, 1] <*> Gen.element [0, 1]

/-- The verdict on one word changed: `same` counts as not a change. -/
def verdict (rust : Driver) (stream entry word : Nat) (change : Change) : TestT IO String := do
  evalIO <| rust.send <| change.command [toString stream, toString entry, toString word]

/-- Whether the guest accepts the witness with one word changed (`same` counts as refused: nothing
was changed, and so does a word past the entry's end). -/
def accepts (rust : Driver) (stream entry word : Nat) (change : Change) : TestT IO Bool := do
  let answer ← verdict rust stream entry word change
  -- Entries of one stream differ in length: a word past an entry's end is no change.
  if answer == "error no such word" then pure false
  else if answer.startsWith "error" || answer.startsWith "panic" then failWith answer
  else pure (answer == "accepted")

/-- Whether a word beside an accepted one is free too under the same change: accepted, or left as
it was by a change that changes nothing there (a zero multiplied, a word set to itself). -/
def free (rust : Driver) (stream entry word : Nat) (change : Change) : TestT IO Bool := do
  let answer ← verdict rust stream entry word change
  if answer.startsWith "panic" then failWith answer
  else pure (answer == "accepted" || answer == "same")

/-- A node's shape: what it covers itself, a signer's digit and the kinds of that signer's it
covers (`s` a leanSPHINCS signature, `x` a leanXMSS signature, `b` a blob), or `-` for nothing;
and each child's, `p` a child that is a node over two leaves of signers of its own. Two words of
one signer and one kind cover one claim twice. -/
structure Shape where
  own : String
  children : List String
  deriving Repr

/-- The signer whose blob a word covers, if it covers one. -/
def blobOf (word : String) : Option Char := if word.contains 'b' then word.toList.head? else none

/-- The claims a word covers: its signer with each scheme it signs in. -/
def claimsOf (word : String) : List (Char × Char) :=
  match word.toList with
  | signer :: kinds => (kinds.filter (· != 'b')).map ((signer, ·))
  | [] => []

/-- The slots `da_pick` picks from, the children's then the node's own: the guest accepts the
honest one and those whose digest is the same, and no other. A node with a blob publishes its own
digest; another publishes any that is the same, the zero digest of a slot with no blob among them.
Returns the honest slot and the count of slots. -/
def daSlots (rust : Driver) (shape : Shape) (index : Nat) : TestT IO (Nat × Nat) := do
  let slots := shape.children.map blobOf ++ [blobOf shape.own]
  let answers ← (List.range slots.length).mapM fun slot ↦ verdict rust index 0 0 (.power slot)
  let some honest := answers.idxOf? "same"
    | failWith "the slot of the published DA digest is none of the node's"
  for ((blob, answer), slot) in (slots.zip answers).zipIdx do
    let alike := slot == honest || (!shape.own.contains 'b' && blob == slots.getD honest none)
    ensure (if alike then answer == "accepted" || answer == "same" else answer.startsWith "refused")
      "the slot of the published DA digest is free among those of one digest, and only there"
  pure (honest, slots.length)

/-- The rule of one changed word: the guest refuses it, or the word is one it never reads.
Returns whether the guest accepted it. -/
def changed (rust : Driver) (shape : Shape) (streams : List Stream) (index entry word : Nat)
    (change : Change) : TestT IO Bool := do
    let stream := streams.getD index ⟨"", 1, 1⟩
    annotate s!"stream {stream.name}"
    let accepted ← accepts rust index entry word change
    classify "accepted (an unread word)" accepted
    match change with
    | .flip _ => classify "a bit flipped" true
    | .set .. => classify "a word replaced" true
    | .power _ => classify "a word set to a power of g" true
    | .scale _ => classify "a word multiplied by a power of g" true
    if accepted then
      let also (w : Nat) := free rust index entry w change
      match stream.name with
      | "stream" =>
        ensure (word != 0 && (← also (word + 1 - (word + 1) / stream.words))
          && (← also (stream.words - 1))) "a word of a child's proof is free, and not in its tail"
      | "merkle_caps" =>
        if word ≥ 2 then
          let sibling := if (word / 2) % 2 == 0 then word + 2 else word - 2
          ensure (← also sibling) "a cap node is free and its sibling is not"
      | "merkle_cap_active" =>
        if word ≥ 2 then
          ensure (!(← accepts rust index entry word (.set 0 0 0))) "a flag of a cap node is free"
      | "block_group_order" => ensure (9 ≤ word && word ≤ 17) "a group's rank is free"
      | "wots_chain" =>
        let chain := word / 2
        let sibling := if word % 2 == 0 then word + 1 else word - 1
        ensure (chain ≥ 2 && (← also sibling))
          "a chain start is free, and not of a chain at its top digit"
      | "da_pick" =>
        let (honest, slots) ← daSlots rust shape index
        -- The slot the changed word names, `g^k` being the word `2^k` below 64.
        let picked : Option Nat := match change with
          | .power k => some k
          | .scale k => if 0 ≤ (honest : Int) + k then some ((honest : Int) + k).toNat else none
          | .set c0 0 0 => if c0 == 2 ^ c0.log2 then some c0.log2 else none
          | _ => none
        ensure (picked.any (· < slots)) "the slot of the published DA digest is one of the node's"
      | _ => failWith "the guest accepts a changed hint"
    pure accepted

/-- One word of one hint changed: the guest refuses, or the word is one it never reads. -/
def hints (rust : Driver) (shape : Shape) (streams : List Stream) : Property IO := propertyM do
  let index ← forAll (Gen.nat (.constant 0 (streams.length - 1)))
  let stream := streams.getD index ⟨"", 1, 1⟩
  let entry ← forAll (Gen.nat (.constant 0 (stream.entries - 1)))
  let word ← forAll (Gen.nat (.constant 0 (stream.words - 1)))
  let change ← forAll genChange
  pure do
    cover 20 "refused" !(← changed rust shape streams index entry word change)

/-- One of four signers and what of its is covered. -/
def genCovered : Gen String :=
  (fun (signer : Nat) kinds ↦ s!"{signer}{kinds}") <$> Gen.nat (.constant 1 4)
    <*> Gen.element ["s", "x", "b", "sx", "sb", "xb", "sxb"]

def genShape : Gen Shape :=
  Shape.mk <$> Gen.frequency [(2, pure "-"), (1, genCovered)]
    <*> Gen.list (.constant 1 4) (Gen.frequency [(7, genCovered), (1, pure "p")])

/-- A place in a witness whose streams are not known yet, and a change there: each number is
reduced by the count it falls in. -/
def genPlace : Gen (Nat × Nat × Nat × Change) :=
  (fun a b c change ↦ (a, b, c, change)) <$> Gen.nat (.constant 0 (2 ^ 16))
    <*> Gen.nat (.constant 0 (2 ^ 16)) <*> Gen.nat (.constant 0 (2 ^ 16)) <*> genChange

/-- The witness of a generated node, one word changed at each of some places: the rule of `hints`
at each. -/
def shapes (rust : Driver) : Property IO := propertyM do
  let shape ← forAll genShape
  let places ← forAll (Gen.list (.constant 1 40) genPlace)
  pure do
    let answer ← evalIO (rust.send (["node", shape.own] ++ shape.children))
    if answer.startsWith "error" || answer.startsWith "panic" then failWith answer
    let streams := streamsOf answer
    ensure (!streams.isEmpty) "a node has hint streams"
    classify "one child" (shape.children.length == 1)
    classify "two or three children" (shape.children.length == 2 || shape.children.length == 3)
    classify "four children" (shape.children.length == 4)
    classify "a child with a blob" (shape.children.any (·.contains 'b'))
    let claims := (shape.own :: shape.children).flatMap claimsOf
    classify "a claim covered twice" (claims.eraseDups.length < claims.length)
    let blobs := (shape.own :: shape.children).filterMap blobOf
    classify "a blob under two of them" (blobs.eraseDups.length < blobs.length)
    classify "a child that is a node" (shape.children.contains "p")
    classify "claims of its own" (shape.own != "-")
    for (a, b, c, change) in places do
      let index := a % streams.length
      let stream := streams.getD index ⟨"", 1, 1⟩
      discard (changed rust shape streams index (b % stream.entries) (c % stream.words) change)
    -- The one word whose rule reads the shape, on every node.
    annotate "each slot of da_pick"
    match streams.findIdx? (·.name == "da_pick") with
    | some index => discard (daSlots rust shape index)
    | none => failWith "a node has no `da_pick`"

/-- Two words of two hints changed at once: the guest accepts the pair only if each word alone is
free. A pair accepted while one word alone is refused would be a tampering check a second change
bypasses; a pair refused while both words alone are free is a pair constrained only together, which
is sound and worth recording, not a failure. -/
def twoWords (rust : Driver) (streams : List Stream) : Property IO := propertyM do
  let i1 ← forAll (Gen.nat (.constant 0 (streams.length - 1)))
  let i2 ← forAll (Gen.nat (.constant 0 (streams.length - 1)))
  let s1 := streams.getD i1 ⟨"", 1, 1⟩
  let s2 := streams.getD i2 ⟨"", 1, 1⟩
  let e1 ← forAll (Gen.nat (.constant 0 (s1.entries - 1)))
  let e2 ← forAll (Gen.nat (.constant 0 (s2.entries - 1)))
  let w1 ← forAll (Gen.nat (.constant 0 (s1.words - 1)))
  let w2 ← forAll (Gen.nat (.constant 0 (s2.words - 1)))
  let c1 ← forAll genSet
  let c2 ← forAll genSet
  pure do
    annotate s!"stream {s1.name} and {s2.name}"
    let pair := match c1 with
      | .set a0 a1 a2 => match c2 with
        | .set b0 b1 b2 =>
          ["change2"] ++ [toString i1, toString e1, toString w1, toString i2, toString e2, toString w2]
            ++ [toString a0, toString a1, toString a2, toString b0, toString b1, toString b2]
        | _ => [""]
      | _ => [""]
    let answer ← evalIO (rust.send pair)
    classify "pair accepted" (answer == "accepted")
    classify "pair refused" (answer.startsWith "refused")
    classify "pair changed nothing" (answer == "same")
    -- Entries of a stream differ in length: a word past an entry's end is no change.
    if answer == "error no such word" || answer == "error no such entry" || answer == "error no such stream" then pure ()
    else if answer.startsWith "error" || answer.startsWith "panic" then failWith answer
    else if answer == "same" then pure ()
    else if answer == "accepted" then
      -- A pair accepted is sound only if each word alone is free; a word refused alone that a
      -- second change frees would be a tampering check a second change bypasses.
      let v1 ← verdict rust i1 e1 w1 c1
      let v2 ← verdict rust i2 e2 w2 c2
      if v1 == "same" || v2 == "same" then
        -- One word was not changed: the pair is a one-word change, covered elsewhere.
        pure ()
      else
        ensure (!v1.startsWith "refused") "a word refused alone is freed by a second change"
        ensure (!v2.startsWith "refused") "a word refused alone is freed by a second change"
    else
      -- Refused. A pair refused while both words alone are free is two hints constrained
      -- together: sound, and worth recording, not a failure.
      pure ()

/-- Three words of three hints changed at once: accepted only if each changed word is not refused
alone. A word refused alone that two more changes free would be a tampering check several changes
bypass. A triple refused while each word alone is free is constrained together, which is sound. -/
def threeWords (rust : Driver) (streams : List Stream) : Property IO := propertyM do
  let i1 ← forAll (Gen.nat (.constant 0 (streams.length - 1)))
  let i2 ← forAll (Gen.nat (.constant 0 (streams.length - 1)))
  let i3 ← forAll (Gen.nat (.constant 0 (streams.length - 1)))
  let s1 := streams.getD i1 ⟨"", 1, 1⟩
  let s2 := streams.getD i2 ⟨"", 1, 1⟩
  let s3 := streams.getD i3 ⟨"", 1, 1⟩
  let e1 ← forAll (Gen.nat (.constant 0 (s1.entries - 1)))
  let e2 ← forAll (Gen.nat (.constant 0 (s2.entries - 1)))
  let e3 ← forAll (Gen.nat (.constant 0 (s3.entries - 1)))
  let w1 ← forAll (Gen.nat (.constant 0 (s1.words - 1)))
  let w2 ← forAll (Gen.nat (.constant 0 (s2.words - 1)))
  let w3 ← forAll (Gen.nat (.constant 0 (s3.words - 1)))
  let c1 ← forAll genSet
  let c2 ← forAll genSet
  let c3 ← forAll genSet
  pure do
    annotate s!"stream {s1.name}, {s2.name} and {s3.name}"
    let limbs (c : Change) : List String := match c with
      | .set a0 a1 a2 => [toString a0, toString a1, toString a2]
      | _ => ["0", "0", "0"]
    let pair := ["change3"] ++
      [toString i1, toString e1, toString w1, toString i2, toString e2, toString w2,
        toString i3, toString e3, toString w3] ++ limbs c1 ++ limbs c2 ++ limbs c3
    let answer ← evalIO (rust.send pair)
    classify "triple accepted" (answer == "accepted")
    classify "triple refused" (answer.startsWith "refused")
    classify "triple changed nothing" (answer == "same")
    if answer == "error no such word" || answer == "error no such entry" ||
        answer == "error no such stream" then pure ()
    else if answer.startsWith "error" || answer.startsWith "panic" then failWith answer
    else if answer == "same" then pure ()
    else if answer == "accepted" then
      for (i, e, w, c) in [(i1, e1, w1, c1), (i2, e2, w2, c2), (i3, e3, w3, c3)] do
        let v ← verdict rust i e w c
        if v != "same" then
          ensure (!v.startsWith "refused") "a word refused alone is freed by two more changes"
    else pure ()

end GuestProperty

/-- The driver: the Rust binary's path may be given, and after it the number of changes for each
kind of node; a thirtieth of it is the number of generated nodes. -/
def main (args : List String) : IO UInt32 := do
  let path := args.head?.getD "scripts/guest-property/target/release/leanvm-guest-property"
  let count := (args[1]?.bind String.toNat?).getD 300
  let select ← Selection.fromEnv
  let mut ok := true
  -- A process a kind: a capture replaces the one before it.
  for (kind, shape) in [("sphincs", GuestProperty.Shape.mk "1s" []), ("xmss", ⟨"1x", []⟩),
      ("blob", ⟨"1b", []⟩), ("both", ⟨"1sxb", []⟩), ("parent", ⟨"-", ["1sb", "2s"]⟩)] do
    let rust ← GuestProperty.Driver.start path
    let streams := GuestProperty.streamsOf (← rust.send ["capture", kind])
    if streams.isEmpty then
      IO.println s!"no witness for {kind}"
      ok := false
    else
      ok := (← checkGroup s!"the guest on a changed witness: {kind}"
        [(s!"a changed hint is refused, of {streams.length} streams",
          ((GuestProperty.hints rust shape streams).withTests count).withCoverFrom 100),
         (s!"two words changed together, of {streams.length} streams",
          (GuestProperty.twoWords rust streams).withTests count),
         (s!"three words changed together, of {streams.length} streams",
          (GuestProperty.threeWords rust streams).withTests count)] (select := select)) && ok
  let rust ← GuestProperty.Driver.start path
  ok := (← checkGroup "the guest on a changed witness: generated nodes"
    [("a changed hint is refused on a node of one to four children",
      (GuestProperty.shapes rust).withTests (max 1 (count / 30)))] (select := select)) && ok
  return if ok then 0 else 1
