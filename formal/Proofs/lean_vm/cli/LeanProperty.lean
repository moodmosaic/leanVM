import Hedgehog
import LeanVMTests.Property.Files
import LeanVMTests.Property.Readers
import LeanVMTests.Property.Sponge

/-!
# The properties that have no Rust side (`tests/LeanVMTests/Property/`)

The drivers' readers of test cases, the verifier's file decoders and the sponge's queue, each on
generated inputs against what its file states. The properties are compiled and run here:
`tools/escape-scan.py` lets no test run code while its file is elaborated.

    lake build lean-property
    lake exe lean-property            # 100 cases of each property
    lake exe lean-property 1000       # another number of cases
-/

open Hedgehog LeanVMTests.Property

def main (args : List String) : IO UInt32 := do
  let cases (p : Property Id) : Property Id := (args.head?.bind String.toNat?).elim p p.withTests
  let select ← Selection.fromEnv
  let readers ← checkGroup "the drivers' readers of test cases" [
    ("hexadecimal digits", cases Readers.hexDigits),
    ("bits of bytes", cases Readers.bitsOfBytes)] (select := select)
  let files ← checkGroup "the verifier's files" [
    ("a bytecode is decoded back", cases Files.wordsRoundTrip),
    ("a public input is decoded back", cases Files.digestRoundTrip),
    ("a bytecode is whole words", cases Files.wordsAreWholeWords),
    ("a public input is 32 bytes", (cases Files.digestIsThirtyTwoBytes).withCoverFrom 50),
    ("the two readers agree", cases Files.readersAgree)] (select := select)
  let sponge ← checkGroup "the duplex sponge against a model of its queue" [
    ("the sponge agrees with its queue",
      (cases (Sponge.machine.property (.linear 1 60))).withCoverFrom 100)]
    (select := select)
  return if readers && files && sponge then 0 else 1
