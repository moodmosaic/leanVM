import LeanVMTests.Property.Gen

/-!
# The verifier's files (`LeanVM.Protocol.Verifier`)

`leanvm-verify` decodes `bytecode.bin` and `public_input.bin` with `decodeWords` and
`decodeDigest`. `LeanVM.Protocol.Verifier.Load` proves the round trips of one word; that a whole
file decodes to what it encodes is checked here, with what the decoders refuse. The last property
compares the two readers of `bytecode.bin`, the verifier's on lists and the one `leanvm-prove` and
`leanvm-execute` read it with, on byte arrays, which are written independently.
-/

namespace LeanVMTests.Property.Files

open Hedgehog LeanVM.Parameters LeanVM.Cli LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

/-- A bytecode decodes to the words it encodes. -/
def wordsRoundTrip : Property Id := property do
  let words ← forAll (Gen.list (.linear 0 24) genK)
  classify "empty bytecode" words.isEmpty
  classify "nonempty bytecode" !words.isEmpty
  decodeWords (words.flatMap K.toBytes) === some words

/-- A public input decodes to the digest it encodes. -/
def digestRoundTrip : Property Id := property do
  let digest ← forAll genDigest
  decodeDigest (digestBytes digest) === some digest

/-- Bytes are a bytecode exactly when they are whole words, and then they are its encoding. -/
def wordsAreWholeWords : Property Id := property do
  let bytes ← forAll (genBytes 64)
  classify "empty" bytes.isEmpty
  classify "whole words" (bytes.length % 8 == 0)
  classify "partial word" (bytes.length % 8 != 0)
  match decodeWords bytes with
  | some words =>
    bytes.length % 8 === 0
    words.flatMap K.toBytes === bytes
  | none => ensure (bytes.length % 8 != 0)

/-- Only 32 bytes are a public input. -/
def digestIsThirtyTwoBytes : Property Id := property do
  let bytes ← forAll <| Gen.frequency [
    (3, Gen.list (.singleton 32) genByte),
    (1, Gen.list (.constant 31 33) genByte),
    (2, genBytes 64)]
  cover 20 "32 bytes" (bytes.length == 32)
  classify "shorter than 32 bytes" (bytes.length < 32)
  classify "longer than 32 bytes" (32 < bytes.length)
  (decodeDigest bytes).isSome === (bytes.length == 32)

/-- The two readers of a bytecode agree, on any bytes. -/
def readersAgree : Property Id := property do
  let bytes ← forAll (genBytes 64)
  classify "empty" bytes.isEmpty
  classify "whole words" (bytes.length % 8 == 0)
  classify "partial word" (bytes.length % 8 != 0)
  (wordsOfBytes (toByteArray bytes)).map (·.toList) === decodeWords bytes

end LeanVMTests.Property.Files
