import LeanVMTests.Property.Gen

/-!
# The drivers' test cases (`LeanVM.Cli.Common`)

The hexadecimal digits and the little-endian bit vectors that the drivers read their test cases
with (`guest-diff`, `scheme-vectors`). No proof imports that module.
-/

namespace LeanVMTests.Property.Readers

open Hedgehog LeanVM.Cli

/-- A hexadecimal digit has its value, in either case; no other character has one. -/
def hexDigits : Property Id := property do
  let n ← forAll (Gen.nat (.constant 0 15))
  let digit := (Nat.toDigits 16 n).headD '?'
  hexDigit? digit === some n
  hexDigit? digit.toUpper === some n
  let c ← forAll Gen.unicode
  ensure ((hexDigit? c).isSome == "0123456789abcdefABCDEF".contains c)

/-- Bit `i` of `bitsLE` is bit `i % 8` of byte `i / 8`, and bits past the bytes are zero. -/
def bitsOfBytes : Property Id := property do
  let bytes ← forAll (Gen.list (.linear 0 12) (Gen.nat (.constant 0 255)))
  let width ← forAll (Gen.nat (.linear 0 128))
  let bits := bitsLE width bytes
  ensure ((List.range width).all fun i ↦ bits.getLsbD i == (bytes.getD (i / 8) 0).testBit (i % 8))
#eval check hexDigits "hexadecimal digits" (seed := some (.ofNat 0))
#eval check bitsOfBytes "bits of bytes" (seed := some (.ofNat 0))

end LeanVMTests.Property.Readers
