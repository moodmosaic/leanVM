import LeanVMTests.Property.Gen

/-!
# The drivers' test cases (`LeanVM.Cli.Common`)

The hexadecimal digits that the drivers read their test cases with (`guest-diff`,
`scheme-vectors`). No proof imports that module.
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
  classify "digit 0 to 9" (n < 10)
  classify "letter a to f" (10 ≤ n)
  classify "non-hex character" ((hexDigit? c).isNone)
  ensure ((hexDigit? c).isSome == "0123456789abcdefABCDEF".contains c)

end LeanVMTests.Property.Readers
