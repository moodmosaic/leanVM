import Hedgehog
import Common.Fast.Schemes
import Common.KnownAnswers
import LeanVM.Cli.Common

/-!
# The signature schemes, the Rust and the statement's, on generated inputs

`scheme-vectors` runs the statement's leanSPHINCS and leanXMSS on EthLib's test vectors. This driver
generates the inputs (lean-hedgehog): keys, messages, and signatures altered a few bytes at a time,
in the regions a signature is made of. The Rust (`scripts/scheme-property`,
`leanvm-scheme-property`: `lean_sphincs` and `lean_xmss`) signs, and then

* a signature the Rust made verifies, by the Rust and by the statement's `verify`;
* on an altered key, message or signature the two verdicts are the same: a signature the Rust
  accepts and the statement refuses would be a forgery the theorems do not cover;
* leanXMSS keys are built at heights up to 13, their caches saved and loaded again, the cache, the
  seed or the public key changed or not (a state machine, the model a key's seed and height): a
  load is refused unless the three are a key's own, a loaded key signs the bytes the built one
  signs, which the statement verifies, and a leaf past a key's last is refused.

The leanXMSS key of the specification hashes all `2^32` one-time keys, so the key here is pruned
(`LeanXmssExpandedSecretKey::pruned`) at a height `b` of at most 12, drawn anew at each run: its
leaf indices are `0` to `2^b - 1`, under one node the signer stores or under several. The verifier
is the same for a pruned key.

    cargo build --release --manifest-path scripts/scheme-property/Cargo.toml
    lake build scheme-property
    lake exe scheme-property          # 20 cases of each, and the keys' state machine in order
    lake exe scheme-property scripts/scheme-property/target/release/leanvm-scheme-property 200
    MADHOUSE=1 lake exe scheme-property   # the state machine in 100 random sequences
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
  | some key, some message, some signature => Sphincs.verify key message signature
  | _, _, _ => false

/-- The statement's leanXMSS verdict on bytes. -/
def xmssVerdict (key message signature : List ℕ) : Bool :=
  match LeanXmss.PublicKey.ofBytes? (byteList key), Message.ofBytes? (byteList message),
      LeanXmss.Signature.ofBytes? (byteList signature) with
  | some key, some message, some signature => LeanXmss.verify key message signature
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

/-- The leaf indices of the key pruned at `height`: `0` to `2^height - 1`. The signer stores the
nodes at level `10`, so a key pruned above it has leaves under several of them. -/
structure Leaves where
  height : ℕ
  deriving Repr

def Leaves.last (leaves : Leaves) : ℕ := 2 ^ leaves.height - 1

/-- A height up to the level the signer stores, or above it, as often. -/
def genLeaves : Gen Leaves :=
  Leaves.mk <$> Gen.frequency [(1, Gen.nat (.constant 0 10)), (1, Gen.nat (.constant 11 12))]

/-- A leaf index of the key: any of them, or as often one at an edge, the range's two ends and the
two leaves either side of the first stored node's last. -/
def genLeaf (leaves : Leaves) : Gen ℕ :=
  Gen.frequency
    [(1, Gen.nat (.constant 0 leaves.last)),
     (1, Gen.element ([0, leaves.last, 2 ^ 10 - 1, 2 ^ 10].filter (· ≤ leaves.last)))]

/-- A signature the Rust makes verifies, by the Rust and by the statement, and is the same when it
is asked again. -/
def xmssSigns (rust : Driver) (key : String) (leaves : Leaves) : Property IO := propertyM do
  let message ← forAllWith hex genMessage
  let leaf ← forAll (genLeaf leaves)
  pure do
    classify "leaf under the first stored node" (leaf < 2 ^ 10)
    classify "leaf under a later stored node" (2 ^ 10 ≤ leaf)
    classify "first leaf of the pruned range" (leaf == 0)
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
    classify "leaf under the first stored node" (leaf < 2 ^ 10)
    classify "leaf under a later stored node" (2 ^ 10 ≤ leaf)
    let signature :=
      alter alterations .signature (unhex (← rust.ask ["xsign", hex message, toString leaf]))
    let key := alter alterations .key (unhex key)
    let message := alter alterations .message message
    let verdict := xmssVerdict key message signature
    classify "verdict true" verdict
    classify "verdict false" !verdict
    (← rust.ask ["xverify", hex key, hex message, hex signature]) === toString verdict

/-! ## leanXMSS keys, built and loaded from a cache: a state machine -/

/-- A key the harness holds. -/
structure Key where
  /-- Its number in the harness. -/
  slot : String
  seed : List ℕ
  height : ℕ
  /-- Its public key, in hexadecimal. -/
  publicKey : String

/-- A cache a key gave, and what the key is of. -/
structure Cache where
  bytes : List ℕ
  seed : List ℕ
  height : ℕ
  publicKey : String

/-- The model: the keys built and loaded, and the caches saved. A key is its seed and its height:
two of the same sign the same bytes, and give the same cache. `first` is the key a sequence
starts with. -/
structure Signer where
  first : List ℕ × ℕ := ([], 0)
  keys : Array Key := #[]
  caches : Array Cache := #[]

/-- A key by any number: the keys in turn. -/
def Signer.key (s : Signer) (i : ℕ) : Option Key := s.keys[i % s.keys.size]?

def Signer.cache (s : Signer) (i : ℕ) : Option Cache := s.caches[i % s.caches.size]?

/-- A number's four bytes, the low one first. -/
def le32 (n : ℕ) : List ℕ := (List.range 4).map fun k ↦ n / 256 ^ k % 256

/-- A seed: one of two, so that keys share one, or any. -/
def genSeed : Gen (List ℕ) :=
  Gen.frequency [(3, (List.replicate 32 ·) <$> Gen.element [1, 2]), (1, gen32)]

/-- A height: under the level the signer stores (10), at it, or above it. -/
def genHeight : Gen ℕ :=
  Gen.frequency [(3, Gen.nat (.constant 0 4)), (2, Gen.nat (.constant 5 10)),
    (2, Gen.nat (.constant 11 13))]

/-- Build the key of a seed pruned at a height (`pruned`): refused above 32. Its leaf indices are
`0` to `2^height - 1`, and its public key is that of any key of the same seed and height. -/
structure Build where
  seed : List ℕ
  height : ℕ

instance : Command Build Signer Driver IO where
  apply rust c s := do
    let answer ← rust.ask ["xbuild", hex c.seed, toString c.height]
    classify "build: a height above 32, refused" (32 < c.height)
    classify "build: a height above the stored level" (10 < c.height && c.height ≤ 32)
    classify "build: a seed and height built before"
      (s.keys.any fun k ↦ k.seed == c.seed && k.height == c.height)
    if 32 < c.height then
      answer === "none"
      pure s
    else
      match answer.splitOn " " with
      | [slot, publicKey] =>
        (← rust.ask ["xleaves", slot]) === s!"0 {2 ^ c.height - 1}"
        for k in s.keys.toList do
          if k.seed == c.seed && k.height == c.height then publicKey === k.publicKey
        pure { s with keys := s.keys.push ⟨slot, c.seed, c.height, publicKey⟩ }
      | _ => failWith s!"no key: {answer}"
  label c := s!"BUILD(seed {hex c.seed}, height {c.height})"
  build _ := Build.mk <$> genSeed
    <*> Gen.frequency [(12, genHeight), (1, Gen.element [33, 64, 2 ^ 32 - 1])]

/-- Save a key's cache (`cache_to_bytes`): its two leaf indices, the low byte first, and the nodes
of the stored level, 20 bytes each; the same bytes as any key's of the same seed and height. -/
structure Save where
  key : ℕ

instance : Command Save Signer Driver IO where
  check _ _ s := s.keys.size != 0
  apply rust c s := do
    match s.key c.key with
    | none => pure s
    | some k =>
      let bytes := unhex (← rust.ask ["xcache", k.slot])
      bytes.take 8 === le32 0 ++ le32 (2 ^ k.height - 1)
      bytes.length === 8 + 20 * 2 ^ (k.height - 10)
      for other in s.caches.toList do
        if other.seed == k.seed && other.height == k.height then
          ensure (other.bytes == bytes) "two keys of one seed and height gave two caches"
      pure { s with caches := s.caches.push ⟨bytes, k.seed, k.height, k.publicKey⟩ }
  label c := s!"SAVE(key {c.key})"
  build _ := Save.mk <$> Gen.nat (.constant 0 7)

/-- What a load is given in place of a cache, its key's seed and its key's public key. -/
inductive Change where
  /-- The three as they are. -/
  | nothing
  /-- A byte of the cache. -/
  | cacheByte (position byte : ℕ)
  /-- A byte of the seed. -/
  | seedByte (position byte : ℕ)
  /-- A byte of the public key. -/
  | publicByte (position byte : ℕ)
  /-- The cache without its last bytes. -/
  | cut (count : ℕ)
  /-- The cache with bytes after it. -/
  | extended (bytes : List ℕ)
  /-- Another key's seed and public key. -/
  | otherKey (key : ℕ)
  /-- Another cache's leaf indices before this one's nodes. -/
  | otherLeaves (cache : ℕ)
  deriving Repr

/-- A byte's place: among the first eight, where a cache has its leaf indices, or anywhere. -/
def genPosition : Gen ℕ := Gen.choice [Gen.nat (.constant 0 7), Gen.nat (.constant 0 400)]

/-- A byte: one a last leaf index is made of, or any. -/
def genLeafByte : Gen ℕ := Gen.choice [Gen.element [0, 1, 3, 7, 15, 31, 63, 127, 255], genByte]

def genChange : Gen Change :=
  Gen.choice [pure .nothing, .cacheByte <$> genPosition <*> genLeafByte,
    .seedByte <$> genPosition <*> genByte, .publicByte <$> genPosition <*> genByte,
    .cut <$> Gen.element [1, 8, 19, 20, 21, 28], .extended <$> Gen.list (.constant 1 20) genByte,
    .otherKey <$> Gen.nat (.constant 0 7), .otherLeaves <$> Gen.nat (.constant 0 7)]

/-- Load a key from a seed, a public key and a cache (`from_cache_bytes`). It loads when the three
are a key's own, and then it is that key: its leaf indices and its public key. Anything else is
refused: the cache's leaf indices and node count must be the height's, and the root over its
nodes the public key's. -/
structure Load where
  cache : ℕ
  change : Change

instance : Command Load Signer Driver IO where
  check _ _ s := s.caches.size != 0
  apply rust c s := do
    match s.cache c.cache with
    | none => pure s
    | some cache =>
      let (seed, publicKey, bytes) : List ℕ × String × List ℕ := match c.change with
        | .nothing => (cache.seed, cache.publicKey, cache.bytes)
        | .cacheByte position byte =>
          (cache.seed, cache.publicKey, cache.bytes.set (position % cache.bytes.length) byte)
        | .seedByte position byte =>
          (cache.seed.set (position % 32) byte, cache.publicKey, cache.bytes)
        | .publicByte position byte =>
          (cache.seed, hex ((unhex cache.publicKey).set (position % 40) byte), cache.bytes)
        | .cut count => (cache.seed, cache.publicKey, cache.bytes.take (cache.bytes.length - count))
        | .extended more => (cache.seed, cache.publicKey, cache.bytes ++ more)
        | .otherKey key =>
          match s.key key with
          | some other => (other.seed, other.publicKey, cache.bytes)
          | none => (cache.seed, cache.publicKey, cache.bytes)
        | .otherLeaves other =>
          match s.cache other with
          | some other => (cache.seed, cache.publicKey, other.bytes.take 8 ++ cache.bytes.drop 8)
          | none => (cache.seed, cache.publicKey, cache.bytes)
      let own := seed == cache.seed && publicKey == cache.publicKey && bytes == cache.bytes
      classify "load: a key's own seed, public key and cache" own
      classify "load: a cache changed" (bytes != cache.bytes)
      classify "load: a cache's leaf indices changed" (bytes.take 8 != cache.bytes.take 8)
      classify "load: another seed" (seed != cache.seed)
      classify "load: another public key" (publicKey != cache.publicKey)
      classify "load: a cache of a height above the stored level" (10 < cache.height)
      let answer ← rust.ask ["xload", hex seed, publicKey, hex bytes]
      if own then
        ensure (answer != "none") "a key's own cache was refused"
        (← rust.ask ["xleaves", answer]) === s!"0 {2 ^ cache.height - 1}"
        (← rust.ask ["xpublic", answer]) === cache.publicKey
        pure { s with keys := s.keys.push ⟨answer, cache.seed, cache.height, cache.publicKey⟩ }
      else
        answer === "none"
        pure s
  label c := s!"LOAD(cache {c.cache}, {repr c.change})"
  build _ := Load.mk <$> Gen.nat (.constant 0 7) <*> genChange

/-- Which leaf a signature is asked at. -/
inductive Leaf where
  | first
  | last
  /-- The first stored node's last leaf, or the one after it; a shorter key's last leaf. -/
  | edge (after : Bool)
  | any (n : ℕ)
  deriving Repr

def Leaf.index (leaf : Leaf) (last : ℕ) : ℕ :=
  match leaf with
  | .first => 0
  | .last => last
  | .edge after => min last (if after then 2 ^ 10 else 2 ^ 10 - 1)
  | .any n => n % (last + 1)

def genLeafOf : Gen Leaf :=
  Gen.frequency [(1, pure .first), (1, pure .last), (1, .edge <$> Gen.bool),
    (3, .any <$> Gen.nat (.constant 0 (2 ^ 13 - 1)))]

/-- Sign at a leaf of a key. The signature is at that leaf, it verifies by the Rust and by the
statement, every key of the same seed and height signs the same bytes, built or loaded, and under
another key's public key the two verdicts are the same: true when the public key is the same. -/
structure Sign where
  key : ℕ
  message : List ℕ
  leaf : Leaf
  under : ℕ

instance : Command Sign Signer Driver IO where
  check _ _ s := s.keys.size != 0
  apply rust c s := do
    match s.key c.key with
    | none => pure s
    | some k =>
      let leaf := c.leaf.index (2 ^ k.height - 1)
      let twins := s.keys.toList.filter fun other ↦
        other.slot != k.slot && other.seed == k.seed && other.height == k.height
      classify "sign: at a leaf under a later stored node" (2 ^ 10 ≤ leaf)
      classify "sign: by a key with a twin, built or loaded" !twins.isEmpty
      let signature ← rust.ask ["xsignat", k.slot, hex c.message, toString leaf]
      (unhex signature).take 4 === (le32 leaf).reverse
      (← rust.ask ["xverify", k.publicKey, hex c.message, signature]) === "true"
      ensure (xmssVerdict (unhex k.publicKey) c.message (unhex signature))
        "the statement refuses the Rust's signature"
      for twin in twins do
        (← rust.ask ["xsignat", twin.slot, hex c.message, toString leaf]) === signature
      match s.key c.under with
      | none => pure ()
      | some other =>
        let verdict := xmssVerdict (unhex other.publicKey) c.message (unhex signature)
        classify "sign: verified under another public key" (other.publicKey != k.publicKey)
        (← rust.ask ["xverify", other.publicKey, hex c.message, signature]) === toString verdict
        verdict === (other.publicKey == k.publicKey)
      pure s
  label c := s!"SIGN(key {c.key}, {repr c.leaf}, message {hex c.message}, under {c.under})"
  build _ := Sign.mk <$> Gen.nat (.constant 0 7) <*> genMessage <*> genLeafOf
    <*> Gen.nat (.constant 0 7)

/-- Sign at a leaf index past a key's last: `sign` panics, and says so. -/
structure SignOutside where
  key : ℕ
  message : List ℕ
  /-- How far past the last leaf: the next index, or further. -/
  past : ℕ

instance : Command SignOutside Signer Driver IO where
  check _ _ s := s.keys.size != 0
  apply rust c s := do
    match s.key c.key with
    | none => pure s
    | some k =>
      let leaf := min (2 ^ 32 - 1) (2 ^ k.height + c.past)
      classify "sign outside: the index after the last" (c.past == 0)
      (← rust.ask ["xsignat", k.slot, hex c.message, toString leaf])
        === s!"panic leaf index {leaf} is outside the pruned key's range"
      pure s
  label c := s!"SIGN-OUTSIDE(key {c.key}, past {c.past}, message {hex c.message})"
  build _ := SignOutside.mk <$> Gen.nat (.constant 0 7) <*> genMessage
    <*> Gen.frequency [(2, pure 0), (1, Gen.nat (.exponential 1 (2 ^ 32)))]

/-- A load of a cache with one kind of change. -/
def load (change : Gen Change) (rust : Driver) (_ : Signer) : Gen (CommandWrapper Signer IO) :=
  Command.wrap rust <$> (Load.mk <$> Gen.nat (.constant 0 7) <*> change)

/-- The scenario. A sequence starts with a key built and its cache saved; then, in the order
given, each kind of load (a changed byte of the cache among its leaf indices and in its first
node), signatures by built and loaded keys, and more keys; in madhouse mode, random sequences of
these. -/
def signer (mode : Mode) (rust : Driver) : Property IO :=
  scenarioFrom ((fun seed height ↦ { first := (seed, height) }) <$> genSeed <*> genHeight) mode
    rust
    [load (pure .nothing), Command.gen Sign, Command.gen SignOutside,
      load (.cacheByte <$> Gen.nat (.constant 0 7) <*> genLeafByte),
      load (.cacheByte <$> Gen.nat (.constant 8 27) <*> genByte),
      load (.seedByte <$> genPosition <*> genByte),
      load (.publicByte <$> genPosition <*> genByte),
      load (.cut <$> Gen.element [1, 8, 19, 20, 21, 28]),
      load (.extended <$> Gen.list (.constant 1 20) genByte),
      Command.gen Build, Command.gen Save, Command.gen Build, Command.gen Save,
      load (.otherKey <$> Gen.nat (.constant 0 7)), load (.otherLeaves <$> Gen.nat (.constant 0 7)),
      Command.gen Load, Command.gen Sign, Command.gen Sign, Command.gen SignOutside]
    (range := .linear 1 20)
    (setup := fun s ↦ do
      (← rust.ask ["xreset"]) === "ok"
      annotate s!"first key: seed {hex s.first.1}, height {s.first.2}"
      let s ← Command.apply rust (Build.mk s.first.1 s.first.2) s
      Command.apply rust (Save.mk 0) s)

end SchemeProperty

/-- The driver: the Rust binary's path may be given, and after it the number of cases of each.
`MADHOUSE=1` selects random sequences of the leanXMSS keys' state machine, 100 unless a number is
given, in place of its one sequence in order. -/
def main (args : List String) : IO UInt32 := do
  let path := args.head?.getD "scripts/scheme-property/target/release/leanvm-scheme-property"
  let rust ← SchemeProperty.Driver.start path
  let count := (args[1]?.bind String.toNat?).getD 20
  let mode ← Mode.fromEnv
  let sequences := if mode == .madhouse then (args[1]?.bind String.toNat?).getD 100 else 1
  let seed ← Gen.sample SchemeProperty.gen32
  let leaves ← Gen.sample SchemeProperty.genLeaves
  let key ← rust.send ["xkeygen", SchemeProperty.hex seed, toString leaves.height]
  IO.println s!"leanXMSS key seed {SchemeProperty.hex seed}, leaves 0 to {leaves.last}"
  let select ← Selection.fromEnv
  let ok ← checkGroup "the signature schemes, the Rust and the statement's" [
    ("leanSPHINCS signs what verifies", (SchemeProperty.sphincsSigns rust).withTests count),
    ("leanSPHINCS verdicts on altered inputs",
      ((SchemeProperty.sphincsVerdicts rust).withTests count).withCoverFrom 20),
    ("leanXMSS signs what verifies",
      (SchemeProperty.xmssSigns rust key leaves).withTests count),
    ("leanXMSS verdicts on altered inputs",
      ((SchemeProperty.xmssVerdicts rust key leaves).withTests count).withCoverFrom 20),
    ("leanXMSS keys built and loaded from a cache sign alike",
      (SchemeProperty.signer mode rust).withTests sequences)]
    (select := select)
  return if ok then 0 else 1
