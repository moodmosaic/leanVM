import Hedgehog
import LeanVM.Cli.Common
import LeanVM.Protocol.Verifier.Load

/-!
# Generators for the property tests

The property tests (`LeanVMTests.Property.*`) check, on generated inputs, what no theorem states:
the readers and decoders of the command-line drivers and of the verifier's files. Each generator
carries its shrinks (lean-hedgehog), so a failure is reported on a small input: a word shrinks to
`0`, a list to fewer and smaller elements.

`lake exe lean-property` runs the properties (`cli/LeanProperty.lean`), each on a fresh seed: a
property that fails prints its counterexample and the size and seed that give that case again.
-/

namespace LeanVMTests.Property

open Hedgehog LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

/-- A `K` word prints as its lane: the statement gives it no `Repr`, and a counterexample is
printed. -/
instance : Repr K := ⟨fun a precedence ↦ reprPrec a.lane precedence⟩

/-- An `E` scalar prints as its three limbs' lanes. -/
instance : Repr E := ⟨fun x precedence ↦ reprPrec (x.c0.lane, x.c1.lane, x.c2.lane) precedence⟩

/-- A 64-bit word: small ones often, any one otherwise; it shrinks to `0`. -/
def genLane : Gen UInt64 :=
  Gen.choice [Gen.integral (.exponential 0 (UInt64.ofNat (2 ^ 64 - 1))),
    Gen.integral (.constant 0 (UInt64.ofNat (2 ^ 64 - 1)))]

/-- A `K` word. -/
def genK : Gen K := K.ofLane <$> genLane

/-- An `E` scalar, of three limbs. -/
def genE : Gen E := do
  let a ← genK
  let b ← genK
  let c ← genK
  pure (E.ofLimbs a b c)

/-- A digest, of four lanes. -/
def genDigest : Gen Digest256 :=
  Gen.zipWith (fun (a, b) (c, d) ↦ #v[a, b, c, d]) (Gen.zip genLane genLane)
    (Gen.zip genLane genLane)

/-- A byte. -/
def genByte : Gen UInt8 := Gen.integral (.constant 0 255)

/-- Some bytes, at most `most`. -/
def genBytes (most : Nat := 96) : Gen (List UInt8) := Gen.list (.linear 0 most) genByte

/-- The bytes of a list, as the readers take them. -/
def toByteArray (bytes : List UInt8) : ByteArray := ⟨bytes.toArray⟩

end LeanVMTests.Property
