# Findings of the property tests

What the generated-input tests ([lean-hedgehog](https://github.com/hedgehogqa/lean-hedgehog)) found in the Rust, with how to see each again. In short: no bug. The Rust agreed with the Lean definitions on every input but one, a panic no proof reaches (1 below, since fixed on `main`), and the recursion guest refused every changed hint but the words it never reads (2 below). The scan of 2026-12-15 added coverage labels, shape sweeps and a three-word guest check, and found no new disagreement and no production bug. Neither did the runs on `9c35d83920` of 2026-12-23, after the suite was ported to it. The checks added there found one disagreement, between the front end in Lean and the compiler, on a program the compiler refuses and no proof reaches (5 below). The list of every builtin's shapes then found one in test machinery: the interpreter of the core IR refuses a hint the runner answers (6 below). It also found the language's reference narrower than the compiler and the front end on `keccak_cells` and on `addr` (7 and 8 below).

The tests are the Lean files of this directory (Lean alone, run by `lake exe lean-property`) and seven drivers that run the Rust beside the Lean definitions, each with a Rust harness on a line protocol. [README.md](README.md) says how they are laid out and run.

| driver | harness | what it compares |
| --- | --- | --- |
| `lake exe rust-property` | `scripts/rust-property` | fields, multilinear helpers, Keccak, the streamed hasher, the prover's sponge |
| `lake exe zkdsl-property` | `scripts/zkdsl-property`, `scripts/rust-verifier-cli` | the zkDSL compiler and the prover on generated programs; the Lean and the Rust verifier on their proofs; the compiler and the front end in Lean on programs changed in a place or two, and on every builtin's shapes, listed |
| `lake exe scheme-property` | `scripts/scheme-property` | leanSPHINCS and leanXMSS, the Rust against the statement's, the leanXMSS key pruned at a height of at most 12; leanXMSS keys built, saved and loaded from their cache (a state machine) |
| `lake exe da-property` | `scripts/da-property` | LeanDA's codewords and commitments against the statement's, a cell's opening against its path's climb to the statement's commitment, and a zero cell at a padding row's index |
| `lake exe agg-property` | `scripts/agg-property` | the aggregation through the public API: which claims a proof verifies for, bad children, altered signatures |
| `lake exe guest-property` | `scripts/guest-property` | the recursion guest on honest witnesses with one, two or three hint words changed, of five nodes written out; with one word changed, of generated nodes of one to four children |
| `lake exe kernel-property` | `scripts/kernel-property` | the vector kernels: `x8` and `f192x8`, the bit folds, the carry-less word product, the bit transpose |

To build and run one, from `formal/Proofs/lean_vm`:

```sh
cargo build --release --manifest-path scripts/rust-property/Cargo.toml
lake build rust-property
lake exe rust-property                                   # 100 cases of each check
lake exe rust-property scripts/rust-property/target/release/leanvm-rust-property 3000
```

Each driver's docstring gives its own commands. A failing check prints the smallest input found, what each side answered, and a line `recheck SIZE ⟨A, B⟩`: the size and seed of that one case. Every run draws a fresh seed, so a finding below gives the check to run and the input to expect, not a seed.

## What `main` removed or changed, and the tests that followed

The suite was rebased onto `9c35d83920` (2026-12-23) and ported to it. All eight drivers build and pass there; the counts are in "What agreed, and at how many cases". What that tree changed, and the tests that followed:

- **The stable prover tree**, in `1dc254984e`: the crates under `crates/prover/` are the tree that was the experimental one. `rust-property` and `zkdsl-property` name no tree (the letter is gone from their harness commands), and `zkdsl-property`'s check that both trees write the same proof went with the second tree. `fold` and `dot`, which only the stable tree's `primitives` exported, went with their checks. `kernel-property` lost the stable tree's lanes and byte operations and keeps the carry-less word product and the bit transpose, which the one tree has (`gf2_64::mul_wide`, `bits::bit_transpose_64bytes`). Findings 1, 3 and 4 below name the two trees and their paths as they were. Their commands by hand lose the tree letter: `mle\t0\t0` prints `0 0 0`, and `mle\t1\t100` with 13 coordinates, three limbs each between tabs, still panics.
- **`isa::Prover`**, in the same commit: `guest-property`'s harness read a guest's witness through an implementation of that trait. It reads it through the hook `aggregation`'s own tests forge a witness with (`FORGE`, `crates/aggregation/src/hints.rs`), which `scripts/guest-export/build.rs` compiles into a copy of the crate, and the harness builds with that script. The parent's witness has 22 streams since `825354ef41` dropped `merkle_distinct`, and the commands by hand of 2 below name the streams by their numbers there.
- **The layout of `formal/`**, in `2387e214aa`: the suite is under `formal/Proofs/lean_vm` and the statement under `formal/Spec`, compiled as it is written. A driver that runs the statement's definitions imports their fast forms (`Fast.FieldCopy`, `Common.Fast.Arith`, `Common.Fast.Schemes`, `LeanVM.Prover.Fast.Verifier`), as `tools/fast-check.sh` requires of every executable. `bitsLE` went from `LeanVM/Cli/Common.lean`, and `Readers.lean`'s property of it with it.
- **LeanDA's opening**, in the same commit: the statement (`Spec/Schemes/LeanDa.lean`) defines the codeword and the commitment, and no opening. `da-property`'s third check compares the Rust's `verify_cell` with a climb the driver writes over the statement's hashes (`keccakOver`, `cellBytes`, `digestBytes`, `countDigest`) to the statement's commitment.
- **leanXMSS's pruned key**, in `17e7af99ca` and `ce9d18fe26`: `pruned(key_seed, b)` keeps the leaves `0` to `2^b - 1`. `scheme-property` draws a height of 0 to 12 for a run's key, above the level the signer stores (10) half the time, and half its leaves at an edge: the range's two ends, and the two leaves either side of the first stored node's last.
- **`grind`**, in `55333f2b79`: it answers `Ok(Some(nonce))`, `Ok(None)` or an error, and `rust-property`'s sponge reads the three.

Seeded faults in five harnesses failed the checks the port changed, each on a shrunk case: `verify_cell` asked with every count of blobs (an altered count verified); the wide product without its top bit; a leanXMSS `verify` that always answers true; the grind's nonce plus one; and a guest whose conflicts with a written cell are not refusals (all fifteen guest checks failed).

The suite was rebased onto `41b5671cc7` (2026-12-15): `E` is now a 192-bit field of three limbs, so the property drivers, the generators, the Rust harness protocols and the guest-word changes carry three limbs; the experimental plane kernel is `f192x8`; and leanSPHINCS and leanXMSS moved to 40-byte messages with their new signature layouts and leanXMSS's 80 chains of length 4. All eight drivers build and pass at small counts on that tree; the long counts in "What agreed, and at how many cases" before 2026-12-15 are from `b55aa8f1cd`. The default and longer runs on `2c98533032` on 2026-12-15 are below.

The suite was first rebased onto `b55aa8f1cd` (2026-12-11). A test whose subject is gone is gone too, and one whose subject changed follows it:

- **The wire encoding** (`crates/verifier/src/wire.rs`, `LeanVM/Wire/`, `cli/WireDiff.lean`, `scripts/wire-diff`), in `efe5a080c1`, "proofs as bytes, with pruned Merkle openings". A proof is now its bytes, and only the verifier reads them, the Rust one through a private module. So `wire-property` is removed: there is no decoder to set beside another, and nothing re-encodes. A proof's bytes altered still go to both verifiers in `zkdsl-property`'s third check.
- **The drivers' sequential readers** (`readLE`, `readK`, `readDigest`, `readCounted`, `readPhases`, `phasesBytes`) and the stream's `decodeScalars`, in the same commit. With them went `Property/Stream.lean`, six properties of `Readers.lean` and two of `Files.lean`. The comparison of two independent readers moved to the bytecode's: `wordsOfBytes` beside `decodeWords`.
- **Code run while a file is elaborated**, in `9173e7c6b3`: `tools/escape-scan.py` allows none in a test, and the files of `Property/` ran their checks so. `lake exe lean-property` runs them compiled (`cli/LeanProperty.lean`).
- **`index_mle` of the prover trees**, in `fbb6ef4d87` (stable) and `a57fa4f7c8` (experimental): `rust-property`'s check of it. The verifier's is in a private module.
- **leanXMSS's bottom-tree cache and `prepare`**, in `2af6d8f490`, "leanXMSS is one tree of height 32": `scheme-property`'s state machine of the signer. `key_gen` now hashes all `2^32` one-time keys, so the drivers sign with keys pruned to a short range of leaf indices (`LeanXmssExpandedSecretKey::pruned`), which verify as any other.
- **The unread half of a `merkle_children` level**, in `efe5a080c1`: `guest-property`'s rule for it (2 below).
- **`OutputClaims::Only` on lists that are not strictly sorted**: sorted by the aggregation before `cb7f754373`, refused since (`InvalidInput`). `agg-property`'s model follows: every mode asks in the API's order, which the harness has from the keys, but the one that keeps the model's order and repeats claims, and that one must be refused unless its lists are strictly sorted already. The old model failed at the 43rd random sequence, shrunk to one step: two leanXMSS signatures of one signer, declared as `0:1,0:0`.

## 1. `mle_eval_par` of the experimental tree panics below three variables (not reachable; fixed)

Fixed on `main` in `b37b369ce`, "fix: experimental mle_eval_par returns zero on an empty table below three variables": the experimental tree now returns zero as the stable one does, and both trees' folding tests pin the empty table. The check passes on this branch since its rebase on that commit. What follows is the finding as it was made.

- **Where**: `crates/experimental_prover/primitives/src/multilinear.rs`, `mle_eval_par`: `assert!(low_vars >= 3 && table.len().is_multiple_of(1 << low_vars))`.
- **What**: on a table shorter than `2^n` at a point of `n < 3` coordinates it panics. The stable tree's `mle_eval_par` returns the value (zero for the empty table), and both doc comments say only that a shorter table "is zero past its end, which must be a whole number of rows".
- **See it**: before the fix, `lake exe rust-property`; the check "mle_eval_par of an empty table of fewer than three variables" failed on its first case, shrunk to the empty point:

  ```
  ✗ mle_eval_par of an empty table of fewer than three variables failed after 1 test and 1 shrink.
      forAll
      tree s
      tree x
      === failed
        lhs: "panic assertion failed: low_vars >= 3 && table.len().is_multiple_of(1 << low_vars)"
        rhs: "0 0"
  ```

  or by hand: `printf 'mle\tx\t0\t0\n' | scripts/rust-property/target/release/leanvm-rust-property` (the stable tree, `mle\ts\t0\t0`, prints `0 0`).
- **Is it a bug in a proof?** No, as far as reading shows. The three callers in the experimental tree never pass such a table: `lean_vm_core/src/leaf.rs` (two calls) passes columns of exactly `2^kappa` words, which take the early return to `mle_eval`, and `pcs/src/ood.rs` passes a point of at least 16 coordinates. The smallest programs (one instruction, two memory cells, every table empty) prove and verify on the experimental prover.
- **Worth doing**: say the precondition in the doc comment, or make the two trees agree. Low priority.

## 2. Hint words the guest never reads, and a flag read only as zero or not (no bug found)

- **Where**: `guests/lean_ethereum.py`, the hints of a node with children.
- **What**: with one word of one hint changed, the guest refuses, except in words it never reads, where it accepts any value:
  - the tail of `stream` past a child's proof;
  - the `merkle_caps` nodes under a node `merkle_cap_active` leaves inactive, and node 0's two words;
  - flags 0 and 1 of `merkle_cap_active`, and the flag of a cap leaf no path reaches under a hashed parent (zero in an honest witness);
  - the pull side's slots of `block_group_order` ("pull's slots go unread");
  - both words of a `wots_chain` start slot for a chain `i >= 2` at its top digit (`d == steps`), since `wots_chain` copies starts into the hash value slots only for `i // 2 == 0` and leaves the later top-digit starts unread; `crates/aggregation/src/hints.rs` and `crates/aggregation/src/tests.rs` name the same rule, "a chain at the top digit's start is its end" and "unwalked chain's start unread".

  And an active cap node's flag may be any nonzero `K` word, since it is only compared with zero. One word is read and is the prover's all the same: `da_pick`, the slot of the DA digest a node publishes, a child's or its own. A node with a blob publishes its own, and another picks: two slots of one digest, of one blob under two children or of no blob (the zero digest), are the same statement, and the guest accepts either. `merkle_children` is no longer among them: since `efe5a080c1` it hints the sibling alone, two words a level, and a bit flipped in each of the parent's 9,504 words is refused every time.
- **See it**: `lake exe guest-property`; `cli/GuestProperty.lean` states each of these as the rule it checks in place of refusal, so the run passes, and any other accepted word fails it. By hand, after `capture parent`, `flip 18 0 2 1` (a flag from 1 to 3) answers `accepted` and `flip 18 0 2 0` (to 0) `refused`; the stream numbers are the order `capture` prints.
- **Is it a bug?** Not that reading shows. An unread word constrains nothing because nothing depends on it, and a nonzero flag is the same witness written otherwise: a proof exists for the same claims either way. In the blob node no changed word is accepted; in the signature nodes only the unread `wots_chain` starts are.
- **Already known**: the `fuzzing` branch's `guest-forge` target found the same cells. Its `crates/fuzz/suppressions.txt` lists `block_group_order`, `merkle_cap_active` and `merkle_caps` for the same reasons, and `merkle_children` as it was before the pruned openings, and it leaves a child stream's padding alone as documented unread. It also lists `child_mono` and `da_pick`. This driver's parent has both and refuses both changed, for reasons of this witness: another `child_mono` takes the other walk of a claim list, whose hints (`child_claim_index`) the witness lacks, and another `da_pick` is out of its bound or publishes another DA digest than the public input's, the two children's digests differing here. The two tools were written apart and agree. On the generated nodes (below) `da_pick` is accepted for the slots of the honest one's digest and no other, and `child_mono` changed is refused.
- **Worth doing**: nothing required. Pinning the flag to 1 would make the witness canonical.

### Two words changed at once (no bug found)

- **What**: one word at a time does not find two hints that are free only together. So a second check changes two words of two hints at once (a `change2` line in `scripts/guest-property`) and requires that the guest accept the pair only when each word alone is free. A pair accepted while one of its words alone is refused would be a check a second change bypasses. That never happened: a read word stays read whatever the other change, and two free words stay free.
- **See it**: `lake exe guest-property`; the check "two words changed together" runs beside the one-word one. By hand, after `capture parent`, `change2 0 0 0 17 1 0 1 0 0 0 1 0` (a no-op `meta` word and a free `merkle_caps` word) answers `accepted`, and `change2 16 0 0 17 1 0 1 0 0 0 1 0` (a read `merkle_children` word and that free one) `refused`.
- **Is it a bug?** No.

### Three words changed at once (no bug found)

- **What**: a third check changes three words of three hints at once (a `change3` line in `scripts/guest-property`) and requires that an accepted triple have each changed word not refused alone. A word refused alone that two more changes free would be a bypass; none was found.
- **See it**: `lake exe guest-property`; the check "three words changed together" runs beside the one- and two-word checks.
- **Is it a bug?** No.

Neither check is a proof: a run `cpu::execute` refuses is not thereby one no trace exists for, and the guest is reached only with witnesses derived from honest ones.

## 3. Vector kernels and `mle_eval_par` on non-multiple-of-8 lengths (no reachable bug)

- **Where**: `mle_eval_par` in both prover trees (`crates/stable_prover/.../multilinear.rs` and `crates/experimental_prover/.../multilinear.rs`), and the x4, x8 and f192x8 kernels behind it.
- **What**: the mle property only generated table lengths `kept * 2 ^ min point 10`, always a multiple of 8, so a non-multiple-of-8 table was untested. By hand both trees panic on such a length: the experimental `assert!(low_vars >= 3 && table.len().is_multiple_of(1 << low_vars))` and the stable `assert!(table.len().is_multiple_of(low.len()))`. A multiple-of-8 but non-power-of-two row count (3072 = 3 * 1024, say) evaluates the same in both trees. The kernels themselves are called only on whole 4- or 8-lane groups, never a partial one: `lean_vm_core/src/prover.rs` asserts a width a multiple of 8, and `gkr.rs` pads a short run with `F128::ONE` (the fold's identity). The 2026-12-15 scan added `shortMultilinearTables`, which calls `mle_eval_par` directly on empty and full short tables of 1, 2, 4, 8 and 16 entries (the lengths below 8 are not multiples of 8), and widened `multilinearExtension` to cover empty and cut tables whose row count is not a power of two (3, 5, 6 or 7 rows of 1,024 at 12 or 13 variables). All agree in both trees. The inadmissible lengths (6, 12, 24, 3 at 3 to 5 variables) still panic in both trees; that precondition is unchanged.
- **See it**: `printf 'mle\tx\t1\t100\t1 0 ...' | leanvm-rust-property` (13 coordinates) prints `panic` for both `x` and `s`; `mle\tx\t1\t2048\t...` and `3072` print the same value.
- **Is it a bug?** No reachable one. A non-multiple-of-8 table is refused by both trees, and the callers (leaf columns of `2^kappa`, ood points of at least 16 coordinates) never pass one.
- **Worth doing**: nothing required; say the precondition in the stable tree's doc comment as the experimental's does.

## 4. `pcs` and `keccak_gkr` (no bug found beyond whole proofs)

- **What**: these are only exercised through whole proofs at the guest's sizes, but the Lean verifier recomputes Keccak-f and the multilinear evaluations, so a wrong `keccak_gkr` or `pcs` would make a proof the verifier rejects. The whole-proof drivers (`zkdsl-property`, `agg-property`, `guest-property`) all pass, so the sizes in use are correct. `keccak_gkr` also carries its own unit tests (`crates/experimental_prover/keccak_gkr/src/tests.rs`) over many shapes and batch sizes.
- **Is it a bug?** No evidence. A size a whole proof never uses could still hide one, but the guest's sizes are the production ones and they verify.
- **2026-12-15**: `cargo test --release` passed for `keccak256` (12 tests), `stable_keccak_gkr` (9), `experimental_keccak_gkr` (18), `stable_pcs` (14) and `experimental_pcs` (28); the `keccak_gkr` tests cover depths 1, 2, 4, 6, 8, 12 and 24 and batches up to 8,192. These are the crates' own unit tests, against the Rust verifier, not a Lean differential.
- **Worth doing**: a direct differential of `keccak_gkr` against the Lean Keccak at unusual depths and batches would close the gap, but it needs an exposed harness.

## 5. The front end expands a `keccak` into one cell, which the compiler refuses (not reachable)

- **Where**: `LeanVM/Guest/Expand.lean`, `keccakOut`: a digest's destination holds one cell or two (`len == 1 || len == 2`), and for one cell `emitKeccakMessage` writes the digest's two cells into a fresh run and copies the first into the destination. `crates/zkdsl_compiler/src/lower/builtins.rs`, `keccak_out`: a digest's destination holds two cells (`len == if state { STATE_CELLS } else { 2 }`), and any other is refused, "a keccak destination is a 2-cell run (the digest)". The language's reference says the same (`crates/zkdsl_compiler/zkDSL.md`: "they write into `out` the digest, a 2-cell run"). The two parted in `f8e8dad18e`, which took the one-cell destination out of the compiler and kept it in the front end, by that copy.
- **What**: the front end expands a program the compiler refuses: a `keccak` or a `keccak_cells` whose destination is one cell, a `StackBuf(1)` or a one-cell slice of a `StackBuf` or of a `HeapBuf`. The front end's header says that every decision the compiler makes on the source is made there the same way, and names where it is not; this one is not named.
- **See it**: `zkdsl-property`'s check "the front end in Lean and the compiler agree on a program" counts such a program under "refused by the compiler alone: a `keccak` destination of one cell". Before it had that label it failed after 11,366 programs, on a slice's bound moved by one, `keccak(t2[0:2], t2[2:4], t2[4:5])`. The smallest program:

  ```
  def main():
      d = StackBuf(1)
      keccak([1, 2], [3, 4], d)
      return
  ```

  The compiler alone on `9c35d83920`, a program of two calls, `zkdsl_compiler::parse` and `compile`:

  ```
  panicked at crates/zkdsl_compiler/src/lower.rs:310:19:
  line 3: a keccak destination is a 2-cell run (the digest)
  ```

  and with `StackBuf(2)` it compiles. The front end alone, `Expand.expandProgram` on the tree `guest-export` writes for that source (a `main` of `.let_ "d" (.stackBuf 1)`, `.call "keccak" [.list [.lit 1, .lit 2], .list [.lit 3, .lit 4], .var "d"]` and `.ret []`), expands it; `Interp.showFn` prints the end of the expansion as

  ```
    [%s1#6, %s1#6[1]] = keccak_f([%s1#0, %s1#1, %s1#2, %s1#3, %s1#4, ...])
    %s0#0 = %s1#6
    return
  ```

  With `StackBuf(2)` the `KECCAK` writes `[%s0#0, %s0#0[1]]` and there is no copy, and with `StackBuf(3)` the front end refuses too, "a keccak destination is a 2-cell run (the digest) or a 1-cell run (its first cell)". Through the driver, `keccak_cells([1, 2, 3], d)` and a `HeapBuf(1)`'s `h[0:1]` give the same two verdicts.
- **Is it a bug in a proof?** No. A program with such a destination has no bytecode, so nothing is proved or verified about it, and the guest has none, since the compiler compiles the guest. The front end is the side that differs: the compiler and the language's reference agree. What it costs is the front end's claim to decide as the compiler does, as with the nine rules of `99ee34df69`.
- **Worth doing**: refuse a one-cell destination in `keccakOut` with the compiler's message, and pin it in `ExpandDrift.lean`. Low priority.

## 6. The interpreter refuses a `hint_decompose_digits_exponent` the runner answers (test machinery; not reachable)

- **Where**: `LeanVM/Guest/Interp.lean`, `execHint`'s arm of `digitsExp`: it stops when the value's exponent `n` is `2^nbits` or more ("of g^{n}, not below g^(2^{nbits})"), and when a runtime start's exponent is 128 or more ("start g^{s}, not below g^128"). `crates/prover/lean_vm_core/src/cpu/execute.rs`, the arm of `RHint::DigitDecomposeExp`: it asks `bounded_dlog(x, nbits)` for the value and `bounded_dlog(y, 7)` for the start (`cpu/hints.rs`), which for fewer than 17 bits finds any exponent below `2^17`, and writes the digits of the exponent it found, a digit from bit 128 on as zero. The statement's executor does as the Rust does (`Spec/Prover/Execute.lean`, `expOf` over `boundedDlog`). The language's reference leaves the bound to the program (`crates/zkdsl_compiler/zkDSL.md`: "where `x = GEN ** n` and `n < 2^nbits`"). Each side reads so since it entered this repository (the interpreter in `b6167fe429`, the runner's search in `1a37914825` and `524a27ce15`), so no commit parted them.
- **What**: the interpreter stops on a program the runner runs: a `hint_decompose_digits_exponent` of `GEN ** n` with `2^nbits ≤ n < 2^17`, or from a runtime start `GEN ** s` with `128 ≤ s < 2^17`. The interpreter's header calls it the witness generation of `lean_vm_core::cpu::execute` on the core IR, and names no difference here.
- **See it**: `zkdsl-property`'s check "the compiler and the front end agree with the reference on every shape" holds seven such rows under the record "a hint's exponent or start past its bound". The smallest programs, the exponent `2` asked in one bit and the start `GEN ** 128`:

  ```
  def main():
      d = StackBuf(1)
      hint_decompose_digits_exponent(d, GEN ** 2, 1, 1, 1, 0)
      return
  ```

  ```
  def same(x):
      return x

  def main():
      d = StackBuf(1)
      s = same(GEN ** 128)
      hint_decompose_digits_exponent(d, GEN, 1, 1, 1, s)
      return
  ```

  The harness's `exec` answers `ok` on both. `Interp.run` on the expansion of the first stops with "hint_decompose_digits_exponent of g^2, not below g^(2^1)", and on the second's with "hint_decompose_digits_exponent start g^128, not below g^128". With `GEN ** 1`, with the start `GEN ** 127` and with the integer start `128`, both sides hold. With `GEN ** 131072` both stop, the runner at `NotAGPower`.
- **Is it a bug in a proof?** No. The interpreter is test machinery, of which its header says that nothing is proved, and a hint's words are advice that the program constrains itself. What reads the interpreter is `guest-diff`, `guest-core`, `guest-cert` and the compiler's test programs in `tests/LeanVMTests/Guest/Vc.lean`: a program with such a hint would stop there and run in the Rust.
- **Worth doing**: let the interpreter answer as the runner and the statement's executor do, or name the two refusals in its header. Low priority.

## 7. `keccak_cells` takes a heap slice from a runtime start, which the reference leaves out (documentation)

- **Where**: `crates/zkdsl_compiler/zkDSL.md`, of `keccak_cells`: "`cells` is a run (a `StackBuf`, or a slice with compile-time bounds), a list of words, or a list comprehension". The compiler (`lower/builtins.rs`, `lower_keccak_cells`) and the front end (`Expand.lean`, `lowerKeccakCells`) also take a heap slice from a runtime start, `buf[i:i + k]`, which the same reference gives every heap buffer ("runtime start, heap only") and prices for `keccak` ("+1 `MUL` per runtime slice start"). The sentence is as `d1c9175ff0` wrote it.
- **What**: a `keccak_cells` whose message is a heap slice from a runtime start compiles and expands, and the two runs give one digest. No call of the guest and no test of the compiler has one.
- **See it**: `zkdsl-property`'s shapes check holds seven such rows, slices of 1 to 18 cells, under the record "`keccak_cells` of a slice from a runtime start". The smallest program:

  ```
  def same(x):
      return x

  def main():
      h = HeapBuf(1)
      h[GEN ** 0] = 5
      i = same(GEN ** 0)
      d = StackBuf(2)
      keccak_cells(h[i:i + 1], d)
      return
  ```

  The harness's `front` answers `ok`, and the expansion reads the cell through the product, `%s4#0 = %s0#0 * %s2#0` then `%s4#1 = mem[%s4#0 g^0]`, where `h[0:1]` reads `mem[%s0#0 g^0]`.
- **Is it a bug?** No. The sentence is narrower than the language, and both sides take what it leaves out the same way.
- **Worth doing**: write "a `StackBuf`, or a slice" there, or name the heap slice from a runtime start; and a test of the compiler with one. Low priority.

## 8. `addr` is taken in any position, where the reference allows a whole right-hand side (documentation)

- **Where**: `crates/zkdsl_compiler/zkDSL.md`, of `p = addr(sb)`: "Only valid as a whole right-hand side." The compiler takes it in any expression: `FnLower::stmt` (`lower.rs`) binds `p = addr(sb)` as an address, with the comment "in any other position `expr` has to materialize it into a cell instead", and `FnLower::expr` does so. Its own test has one (`tests/suite/stack_bits.rs`, `assert addr(bits) == ptr`). The front end follows the compiler (`Expand.lean`, `expr`'s arm of `addr`, which calls `materialize`). The sentence is as `d1c9175ff0` wrote it.
- **What**: both sides take `addr` as a factor of a product, as an operand of an assertion, as a call's argument and as the word stored into a cell.
- **See it**: `zkdsl-property`'s shapes check holds three such rows under the record "`addr` outside a whole right-hand side", and the assertion's under "`addr` of one run twice". After `s = StackBuf(1)` and `s[0] = 7`, each of these as `main`'s next line compiles and expands, with `def same(x): return x` for the second and `t = StackBuf(1)` for the third:

  ```
  p = addr(s) * GEN
  q = same(addr(s))
  t[0] = addr(s)
  ```

  and both runs hold. `p = addr(s)` then `assert addr(s) == p` compiles and expands too, and the bytecode holds where the interpreter stops at a write-once conflict: it places no frame, so each materialized address is a word of its own, which the front end's header says.
- **Is it a bug?** No. The sentence is narrower than the language, and the compiler's comment and test say the other positions are meant.
- **Worth doing**: say there that `addr` in any other position costs a cell. Low priority.

## What the 2026-12-15 scan found and changed

No new disagreement between the Rust and the Lean definitions and no production bug. The baseline default runs on `2c98533032` failed two drivers, both stale property code from the 192-bit rebase, and the scan repaired them with the other generator changes below:

- `zkdsl-property` emitted `pad_tail=1` in one generated statement and `cap=` in another, both removed from the zkDSL compiler. The first now uses a literal-zero `tail` past `len=80`, the second a 13-cell `state=` run, which the Lean `duplexOut` oracle already modelled.
- `zkdsl-property` could publish a word above `2^128`, which the protocol's 128-bit public-input halves cannot carry; it now starts from and publishes only names whose top limb is zero. Its Keccak statements could feed a word with a nonzero top limb into a `KECCAK` cell; `genKOperand` now keeps every Keccak input in `K`.
- `guest-property` now names `wots_chain` as another unread stream (2 above), changes three hint words at once beside the one- and two-word checks, and keeps a `change3` line in `scripts/guest-property`.
- Every driver now marks the kinds of its generated cases with `classify`, `cover`, `label` or `collect`; shares are printed on a pass, and minimums are asked only from the configured `coverFrom` count. Every driver's `main` now passes `Selection.fromEnv` to `checkGroup`, so `HEDGEHOG_ONLY`, `HEDGEHOG_RECHECK` and `HEDGEHOG_SHRINK_TRIES` reach the properties.
- Generators that did not reach their named shape were repaired: `Files.digestIsThirtyTwoBytes` generated no 32-byte input in 100 cases and now weights 32 bytes; `rust-property` gains `mlepar`, direct `mle_eval_par` checks on empty and short full tables, empty and cut tables whose row count is not a power of two, Keccak lengths near several rate boundaries, lane counts around the eight-lane backend width, and fold widths 1 to 5; `kernel-property` adds bit-fold row counts around 1, 8, 63 and 64 and small-value edge cases for field and word kernels; `zkdsl-property` alters the bytecode and public input more often; `scheme-property` covers both pruned leanXMSS nodes; `agg-property` classifies its modes and mutation outcomes.
- Seeded mutations confirmed every changed property fails: corrupting every Rust harness output line failed all properties of the six whole-response drivers; `guest-property` fails its hint check when a changed hint is accepted and its pair and triple checks when a pair or triple is accepted while a word alone is refused; Lean-only properties failed on mutations of `Cli/Common`, `Protocol/Verifier`, and the sponge's permutation.
- On this host the default kernel build runs `x8`, `p8-avx512` and `gfni`; the `x4` arm is compiled only without `avx512f`. A temporary build with `-C target-feature=-avx512f` reported `p8-avx2 bitfold-lookup`, and its 1,100 `f192x8` commands matched the default AVX-512 binary, whose answers the Lean driver checks. The `x86` Keccak path exercised against Lean is AVX-512 (`keccak_f` and the batched `hash_many`); `cargo test --release -p keccak256` also runs both the AVX2 and AVX-512 backends against the scalar one.
- No sidecar state machine exists in this tree; the state machines are the streamed hasher and the transcript sponge.

## What was added on `9c35d83920`, and the fault each check fails on

Each check below was run against a fault seeded in the Rust and then removed. The output is the driver's on that fault.

### A zero cell at a padding row's index (`da-property`)

- **What**: an all-zero blob's row is the zero codeword, as a padding row is. So a cell of it, with its path, climbs to the commitment from every row of the matrix, and for the rows from the number of blobs on only `verify_cell`'s bound `blob_idx < n_blobs` refuses it. The check builds a matrix of 1 to 31 zero blobs, takes one opening, and asks for it at a row's index: the driver's climb must reach the commitment from that row, and the Rust must answer whether the row is a blob's.
- **The fault**: `verify_cell` bounding the index by `DA_MAX_ROWS` instead (`crates/lean_da/src/commit.rs`). The check of altered openings met it only where it altered the index of a zero blob, after 74 and after 150 cases. This one fails on its first, shrunk to one zero blob whose cell 0 is asked for at row 1:

  ```
  ✗ a zero cell is refused at a padding row's index failed after 1 test and 5 shrinks.
      forAll 0
      forAll 1
      forAll 0
      forAll 0
      forAll 1
      === failed
        lhs: "true"
        rhs: "false"
  ```
- **Is it a bug?** No: the Rust has the bound.

### A grind searched on the pool (`rust-property`)

- **What**: `FiatShamirState::grind` searches fewer than ten bits in order, and ten or more on the thread pool: in windows of batches of 64 nonces, taking the first window that holds a nonce and its first such batch. The sponge's state machine ground at most 6 bits, so only the search in order ran. Its sequences now also grind 10 to 12 bits, less often, and the nonce must be the least whose proof of work the statement's sponge accepts (`absorbNonce`).
- **The fault**: the search taking a window's last batch with a nonce in place of its first (`crates/prover/fiat_shamir_prover/src/lib.rs`, `(0..window).rev().find` for `parallel::find_first`). Two default runs failed, after 31 and after 12 sequences, the second shrunk to:

  ```
  ✗ the prover's sponge failed after 12 tests and 45 shrinks.
      forAll ({ iv := [492888224421751429, 92, 80, 3],
                publicInput := [57, 0, 16016396738496105952, 7404941441354388930],
                ground := false },
              [RustProperty.Asking.observe 3 0 2,
               RustProperty.Asking.observe 11814660670004400779 0 3,
               RustProperty.Asking.grind 12])
      a smaller nonce passes
  ```
- **Is it a bug?** No: the Rust's nonce is the least in every run.

### leanXMSS keys built and loaded from a cache (`scheme-property`, a state machine)

- **What**: `17e7af99ca` and `ce9d18fe26` gave the signer a cache again: a key's leaf indices and the nodes of one level of its tree (`cache_to_bytes`), from which `from_cache_bytes` loads the key given its seed and its public key. The earlier state machine of the signer went with the earlier cache. This one's model is a key's seed and height. Its commands build a key at a height of 0 to 13 (above 32 is refused), save a key's cache, load one (as it is, or with a byte of the cache, of the seed or of the public key changed, the cache cut or extended, another key's seed and public key, another cache's leaf indices), sign at a leaf, and sign past the last leaf. A load must give a key exactly when the seed, the public key and the cache are one key's own; a loaded key must have that key's leaf indices and public key and sign the bytes every key of that seed and height signs; the statement must verify them; under another key's public key the Rust's verdict must be the statement's; and a leaf past the last must panic as `sign` documents. One sequence in order by default, random sequences under `MADHOUSE=1`.
- **The fault**: `from_cache_bytes` without its last comparison, of the loaded key's public key with the one given (`crates/lean_xmss/src/scheme.rs`), so that a cache with a changed node loads. The sequence in order failed three times of three, and the random sequences after 12, each shrunk to one load of the first key's cache with the first byte of its node set to zero:

  ```
  ✗ leanXMSS keys built and loaded from a cache sign alike failed after 1 test and 10 shrinks.
      forAll [LOAD(cache 0, SchemeProperty.Change.cacheByte 8 0)]
      first key: seed 0101010101010101010101010101010101010101010101010101010101010101, height 0
      executed LOAD(cache 0, SchemeProperty.Change.cacheByte 8 0)
      === failed
        lhs: "1"
        rhs: "none"
  ```
- **Is it a bug?** No: every changed load was refused, and every loaded key signed as its built one.

### The front end in Lean against the compiler (`zkdsl-property`)

- **What**: `99ee34df69` made the front end (`LeanVM/Guest/Expand.lean`) follow nine rules of the compiler it had not followed, found by reading, and `ExpandDrift.lean` pins six of them on fixed programs. This check sets the two side by side on generated ones: a program of the driver's as generated, or with one change or two. A change puts a number at a bound, replaces a name or an operator by another, removes a line, says it again or moves it, makes a function `@inline`, or adds the lines of a rule by which the compiler refuses a program, or of one just inside it (105 of them), in `main` or in a block of it. The harness's `front` gives the compiler's verdict and the syntax tree as `Debug` prints it, which the driver reads into `Source.Program`; `Expand.expandProgram` must expand the tree exactly when the compiler compiles the program. A source the parser refuses has no tree, and is counted. Compiled, `cpu::execute` on the bytecode and `Interp.run` on the expansion must both hold or both fail, on the program's public input and on another first word. At the default count, 2,000 programs, about 43% compile on both sides, 45% are refused by both and 12% do not parse.
- **Which runs are compared**: those of a program whose changes moved no address and no line. The expansion fixes no layout, so a program that reaches a cell by another's address means nothing in it; and the interpreter gives a cell read before its write the word written later, where the Rust runner has read it as zero (`Fault::Conflict`). A run past the Rust runner's steps or cells, or one that read a cell nothing wrote (the prover refuses those, and the interpreter needs the word or does not), is counted and not compared. The interpreter checks an address only in a range check, so the driver fails its run when it touched a cell that is no g-power below `2^28`, as the Rust runner does (`Fault::WildPointer`).
- **The faults**: three, each in the front end, each failing the check three times of three at the default count. With the base of `b ** 0` left out (`powExpr`), after 109, 321 and 107 programs, each shrunk to a name changed in the line that makes the public input's pointer:

  ```
  ✗ the front end in Lean and the compiler agree on a program failed after 109 tests and 20 shrinks.
             p = TABLE ** 0
      # another name, at line 52: p = GEN ** 0
      the compiler: compile-panic line 52: unbound variable `TABLE`
      the front end expands a program the compiler refuses
  ```

  With no cap on a range check's bound (`lowerAssertLt`), after 267, 199 and 150 programs, each shrunk to the rule's own line:

  ```
  ✗ the front end in Lean and the compiler agree on a program failed after 267 tests and 16 shrinks.
             assert log(same(GEN ** 3)) < 1073741825
      # the lines of a rule, at line 44:     assert log(same(GEN ** 3)) < 1073741825
      the compiler: compile-panic line 44: range-check bound GEN ** 1073741825 exceeds 2^30 (the largest memory size)
      the front end expands a program the compiler refuses
  ```

  With a power multiplying at the exponent's zero bits and not at its ones (`powExpr`), after 209, 633 and 47 programs, each an unchanged program whose runs differ:

  ```
  ✗ the front end in Lean and the compiler agree on a program failed after 209 tests and 11 shrinks.
             v1 = same(2) ** 2
             p[GEN] = v1
      # unchanged
      # publishes 0, 4
      the compiler: ok
      on the program's words, the bytecode: ZkdslProperty.Front.Outcome.holds
      on the program's words, the expansion: ZkdslProperty.Front.Outcome.fails
        "write-once conflict linking LeanVM.Guest.Interp.Node.mem 2 and LeanVM.Guest.Interp.Node.val 0 { path := [LeanVM.Guest.Core.Seg.s 2], tag := 3, idx := 0 }"
      on the program's words the bytecode holds and the expansion does not
  ```

  The blocks keep the lines of each program that matter; the driver prints the whole source.
- **Is it a bug?** Two refusals of the compiler's the front end does not make. The check counts each by name and does not fail on it, so that any other disagreement does. The first the front end's header says: a `HeapBuf` allocated after a call, whose hint the compiler moves before the call or refuses (`lower/hoist.rs`), 0.6% of the programs. The second it does not say: a `keccak` destination of one cell (5 above), which is rare here: the first one met was the 11,366th program of a run.

### Every builtin's shapes, listed (`zkdsl-property`)

- **What**: finding 5 is a shape, a destination one cell short, and the generator of the check above met it once in 11,366 programs. So the shapes are listed and not drawn: 1,775 small programs, one for each shape of 33 builtins and statement forms: `keccak`, `keccak_cells` and `keccak_row`, the assertions, the range check, the six hints, `HeapBuf`, `StackBuf` and their slices, `addr`, list literals, constant arrays, `len`, `const`, `**`, `unroll`, `mul_range`, `match`, `StackBuf` parameters and returns, and a call's targets. A call is legal with every position's standard operand, and each position is then taken through the others, one at a time: a run of no cell, of one, of one less than the legal count, of the legal count and of one more, each as a `StackBuf`, a stack slice, a heap slice, a heap slice from a runtime start, a list and a `HeapBuf` by its name, then a word and a constant. A count goes to 0, 1, its bound and one past it; a destination is laid over its source or written before; zero is spelled each way a program spells it where a literal zero is asked for. On each program the check has three verdicts: the compiler's (the harness's `front`), `Expand.expandProgram`'s on the compiler's tree, and what `crates/zkdsl_compiler/zkDSL.md` says of the shape where it says anything, which the shape carries (`Shapes.Reference`). Where both sides take a shape, the program stores one or two of its words into the public input's cells, the interpreter runs the expansion with those two cells open, and the bytecode must hold on the words the expansion left there and fail on another first word. `lake exe zkdsl-property shapes` prints the table, a row a shape: the three verdicts, what the runs came to, and what parts.
- **What it gives**: the compiler and the front end both take 641 of the shapes and both refuse 1,040; 85 have no syntax tree, so the front end is not asked. The front end alone takes 9, and the compiler alone none. Of the 641 pairs of runs, 554 hold on both sides (486 of them on a published word, which the bytecode then refuses to hold on changed), 74 fail on both, one stops at the runner's memory, and 12 part. The reference takes 498 of the shapes, rejects 808 and says nothing of 469.
- **What parts**: 31 rows, each under one of eight records (`Shapes.recorded`: a name and what tells its rows). A parting under no record fails the check, and so does a record that no row is under any more.
  - A `keccak` or `keccak_cells` destination of one cell, 8 rows, which the front end alone takes: 5 above.
  - A `HeapBuf` of a runtime size after a call, 1 row, which the compiler's hoisting refuses (`lower/hoist.rs`) and the front end's header says it does not decide.
  - `addr` of one run taken twice and the two compared, 2 rows: one address to the runner, and two to the interpreter, which places no frame and gives every `Atom.frameAddr` a fresh one. The front end's header names it: a materialization of an `addr` pointer is a value of its own.
  - A word used before anything wrote it, 2 rows: `hint_log2_ceil` over bits nothing wrote, where the runner's hint reads zeros, and a `mul_range` body that stores into a `StackBuf` its function never wrote, where the runner links the caller's cell to the helper's and the interpreter needs a call's argument as a word. The reference says to write the cells first.
  - A store through a runtime index past its `HeapBuf`, 1 row: the cell it lands on is another's in the runner's memory and nobody's in the interpreter's, which fixes no layout.
  - A `hint_decompose_digits_exponent` whose exponent is at or past `2^nbits`, or whose runtime start is at or past `g^128`, 7 rows: the runner's hint answers and the interpreter's refuses (6 above).
  - `keccak_cells` of a heap slice from a runtime start, 7 rows: both sides take it and the reference does not (7 above).
  - `addr` outside a whole right-hand side, 3 rows: both sides take it and the reference does not (8 above).
- **The faults**: five in the front end, each failing the check, which draws nothing and so fails the same way every time. A `hint_limbs` destination of four cells taken (`cells.length ≤ 4`):

  ```
  ✗ the compiler and the front end agree with the reference on every shape failed after 1 test and 0 shrinks.
      hint_limbs, `dest` `StackBuf(4)`: the front end alone takes it; the reference rejects it
          dest = StackBuf(4)
          v = same(340282366920938463463374607431768211456 + 18446744073709551616 * 6 + 5)
          hint_limbs(dest, v)
      the compiler: compile-panic line 6: hint_limbs destination must have 1..=3 cells
      the front end: expands
      1 shapes of 1775 on which two of the compiler, the front end and the reference part, under no record
  ```

  The windows of `hint_windows_exponent` written from the destination's first cell, its `at` dropped:

  ```
      hint_windows_exponent, `at = 1`, two windows, `dest` `StackBuf(3)`: the expansion alone holds
          hint_windows_exponent(d, v, 0, 4, 2, 1)
          shown[1] = d[1]
          shown[GEN] = d[2]
      the expansion holds; the bytecode: execute-error ExecError { pc: 8, site: "main (line 8)", fault: Conflict { cell: 3, had: F192 { c0: 32, c1: 0, c2: 0 }, new: F192 { c0: 1, c1: 0, c2: 0 }, hint: None } }
  ```

  And the three faults of the check above: with no cap on a range check's bound, the rows `k = 1073741825` and `k = 4294967296` of the range check are taken by the front end alone; with the base of `b ** 0` left out, the row "a call to the power `0`, the call's assertion failing" holds in the expansion alone; with a power multiplying at the exponent's zero bits, seven rows of a word to a power do.
- **Is it a bug?** No new disagreement between the compiler and the front end: on 1,775 shapes the only programs one side takes and the other refuses are finding 5's and the hoisting's. Of the runs that part, one cause was written nowhere, the interpreter's bounds on the digits hint (6 above). The reference is narrower than both sides on `keccak_cells` and on `addr` (7 and 8 above).

### A hint word at a power of `g`, and generated nodes (`guest-property`)

- **What**: the guest counts and addresses in the exponent: a count `n` is the word `g^n`, and a slot is its power. What holds a hinted one is a range check and an equation, and a bit flipped or a random word tries neither, being almost never a small power of `g`. So the one-word check also sets the word to `g^k` (`k` up to 40, at the sizes the guest counts in, or up to `2^20`) and multiplies the honest word by `g`, by `g^2` or by their inverses (the harness's `power` and `scale`). And its witnesses were those of five nodes written out, so a sixth check draws the node (the harness's `node`): one to four children, each a leaf of one of four signers covering a leanSPHINCS signature, a leanXMSS signature, a blob or several of them, or a node over two leaves, under a node that covers claims of its own or none. Two words of one signer cover a claim twice, or put one blob under two children. The check changes up to 40 words of the node's witness, each held to the one-word check's rule, and holds every slot of the node's `da_pick` to the rule of 2 above.
- **What it gives**: no word that the guest reads and leaves free, but `da_pick` among slots of one digest (2 above), which the five nodes written out do not show. A node that covers a claim twice has a stream the five never had, `dup_claims`. Of 300 generated nodes, about a quarter each had one child and four, a quarter covered a claim twice, a sixth held one blob under two of them, and a fifth had a child that is a node.
- **The faults**: two in the guest, each restored. The bound of `da_pick` dropped (`assert log(da_pick) < log(n_children_g * GEN)` made `assert_gpow(da_pick)`): a slot past the node's digests then reads the next buffer's cells, zeros among them, which is the digest of a leaf with no blob. The one-word check fails on the two leaves of a signature, by the new change alone:

  ```
  ✗ a changed hint is refused, of 24 streams failed after 281 tests and 2 shrinks.

      forAll 23
      forAll 0
      forAll 0
      forAll GuestProperty.Change.power 2
      stream da_pick
      the slot of the published DA digest is one of the node's
  ```

  And the line that makes a node with a blob publish its own digest dropped (`assert (da_pick + n_children_g) * (n_direct_da_g + 1) == 0`): the five nodes written out pass at 3,000 changes each, none having a blob and a child, and the generated nodes fail at the second node:

  ```
  ✗ a changed hint is refused on a node of one to four children failed after 2 tests and 15 shrinks.

      forAll { own := "1sb", children := ["1sb"] }
      forAll [(0, 0, 0, GuestProperty.Change.flip 0)]
      stream meta
      each slot of da_pick
      the slot of the published DA digest is free among those of one digest, and only there
  ```

  A third change of the guest was tried and is no fault for this check: with the product that makes the hinted `zc_tau_max` one of the tables' sizes dropped (`assert zc_is_a_tau == 0`), the word times `g` is still refused, at a later equation of `verify_tables`.
- **Is it a bug?** No. `da_pick` free among equal digests publishes one statement, and the `fuzzing` branch lists the word (2 above).

## What agreed, and at how many cases

No disagreement, at these counts on `b55aa8f1cd` (2026-12-11, x86-64 with AVX-512). Before the rebase the checks ran at counts of this order, up to 10,000 zkDSL programs (2026-11-17 and 2026-11-18).

| check | cases |
| --- | --- |
| fields `K`, `E` in the verifier and both prover trees; batched products | 3,000 each |
| `eq_eval`, `eq_table`, `poly_eval`, `mle_eval`, `mle_eval_par`, powers, `fold`, `dot` | 3,000 each |
| Keccak-f[1600] one and many states, Keccak-256 at once and batched | 3,000 each |
| streamed `Hasher`, prover's `FiatShamirState` with grind (state machines) | 3,000 sequences each |
| the vector kernels: `x8`, `f192x8`, the bit folds, the stable lanes, the word products, the byte operations | 1,000 each |
| leanSPHINCS: signs what verifies; verdicts on altered inputs | 300 each |
| leanXMSS, a key of twelve leaves: signs what verifies, the same each time; verdicts on altered inputs | 300 each |
| LeanDA: codewords, commitments, openings altered or not | 20; 6; 20 |
| zkDSL programs: published words, refusal of another input, same proof in both trees | 2,000 programs |
| zkDSL programs with a statement that cannot hold | 2,000 programs |
| the Lean and the Rust verifier on generated programs' proofs, altered or not | 401 proofs |
| aggregation: own claims and no others, part of them (`OutputClaims::Only`), bytes, tampering, bad children, forged signatures | 300 sequences |
| a signature, message or key with one byte changed, given to `aggregate` | 300 |
| the guest on a witness with one hint word changed, five kinds of node | 4,000 each |
| the guest on two words changed at once, five kinds of node | 4,000 each |
| Lean alone: the drivers' readers of test cases, the verifier's files, the sponge against its queue | 1,000 each |

On `2c98533032` after the changes above (2026-12-15, the same machine), all eight drivers passed at their default counts, and a longer run passed at: `lean-property` 500; `rust-property` 500 per check; `kernel-property` 500; `da-property` 40 (11 commitments); `scheme-property` 100 each; `guest-property` 500 per kind and check; `zkdsl-property` 200 programs and 41 verifier cases; and `MADHOUSE=1 agg-property` 100 sequences, 56 seconds.

On `9c35d83920` with the suite ported (2026-12-23, the same machine), all eight drivers passed at their default counts three times, and a longer run passed at: `lean-property` 1,000; `rust-property` 1,000 per check; `kernel-property` 1,000; `scheme-property` 100 each, five times, on keys of 8 to 4,096 leaves; `da-property` 40 (11 commitments); `zkdsl-property` 500 programs and 101 verifier cases; `MADHOUSE=1 agg-property` 200 sequences; and `guest-property` 2,000 per kind and check.

The checks added on `9c35d83920` (above) passed at their default counts, the same day and machine, and at: the leanXMSS state machine, 300 random sequences; the front end against the compiler, 200,000 programs. The shapes are 1,775 at any count. With a word also changed to and by a power of `g`, `guest-property` passed at 9,000 changes of each check on the five nodes written out, and on 300 generated nodes of up to 40 changed words each.

## What is not covered

- A direct differential of `pcs` and `keccak_gkr` at unusual depths and batches (4 above).
- The `x4` arm: it needs AVX2 without AVX-512, and this machine compiles the AVX-512 arms. The alternate build of 2026-12-15 exercised its `p8-avx2` path, and `kernel-property`'s first check pins the default arms so a run on another CPU says so. The kernel harness itself needs AVX-512: it names `x8`, so it is built from inside the repository, where `.cargo/config.toml` asks for the native CPU.
- A second prover. `zkdsl-property` compared two trees' proofs byte for byte; with one tree, a proof is checked by the two verifiers and by the words it publishes. The statement's own prover (`Spec/Prover`, `leanvm-prove`) is not set beside the Rust's on generated programs.
- Two or three words changed at once on a generated node: those two checks run on the five nodes written out. Nor a node of more than four children, or deeper than a node over a node over two leaves.
- A shape off in two positions at once: the list varies one position of a legal call at a time, with a few overlaps written by hand. Nor a `mul_range` that never reaches its stop: those five shapes are compiled in a function `main` does not call.
- The front end against the compiler on a program whose changes move an address or a line: its verdict is compared, its runs are not (above). Nor is the bytecode set beside the expansion instruction by instruction, which is the certificate checker's work; the two are run, and their verdicts compared.
- The certificate checker, which ties a function's bytecode to its core IR (`LeanVM/Guest/Check.lean`, `checkWin`). Its soundness is a theorem for any data (`CheckSound.lean`), and no property runs it on a generated program or on a pair changed in one place. It is written for the kernel, `noncomputable` on recursors, so no driver can call it: a check is a module that `lake exe guest-cert` writes and the kernel decides. And `guest-cert` alone makes a certificate, from the guest's generated data and by the guest's function names, under a `main` of its own, so a driver can neither import it nor hand it another program.
- A grind of the deployed size: the sponge's state machine grinds up to 12 bits, on the thread pool from 10, and the deployed queries grind 17.
- LeanDA's opening against a statement, which has none (above): the climb is the driver's.
- A malicious prover. The drivers alter proofs, signatures and hints that an honest run produced; they do not forge transcript messages, edit the committed witness, or build a prover that skips `cpu::execute`. The `fuzzing` branch does.
- A bytecode table built from scratch or with a changed length: the drivers reach the verifiers with programs the compiler made, altered by one or more bytes (`zkdsl-property`), not with an independently generated table.
- A proof's bytes apart from a whole proof. The Rust reader of a pruned opening is private to the verifier, so the writer (`fiat_shamir_prover::merkle::open`) and the statement's reader (`openWith`) are set beside each other only by the two verifiers, on whole proofs.
- The leanXMSS key of the specification, over all `2^32` leaves: every key here is pruned.

## What the drivers got wrong first

A failing run is usually the test. Each of these was a bug in a driver's first draft, caught by its own failing run and fixed before anything was reported:

- `kernel-property`'s oracles, in five places: the interleave's second half, the bit fold's byte index, a shift that wraps at 64 in Lean and not in the hardware, the bit transpose's byte order, and a line that sent short rows to a full-block fold.
- `agg-property`'s model of `OutputClaims::Only`, in three places.

One lasted until 2026-12-11. `agg-property` expected a proof to be refused for its two claim lists exchanged, unless both were empty. But a list's numbers name its own scheme's keys, so two lists of the same numbers, exchanged, are the proof's own claims, and it verifies. The 285th random sequence found it, shrunk to a proof of `0:1,1:2` under both schemes. The model now expects refusal only when the exchanged lists differ from the proof's: by hand, `node - 0:1 0:2 -` then `verify 0 0:2 0:1 - sorted` (tabs between the fields) prints `false`, and `verify 0 0:1 0:2 - sorted` `true`.

The shapes' first table had 14 rows that parted by the list's own fault, in six ways, all fixed before anything was recorded: the reference misread in five places (a list as `keccak_row`'s `cap=`, an integer start past `2^32`, a constant array's element as a size, a slice's end written `k + lo`, a `StackBuf` element as a plain call's target); a published cell that the hint or the empty loop never wrote; a published pointer, which each runner places where it likes; the interpreter's memory left at its default `2^16` words where the runner's grows to `2^28`; the interpreter given a discrete logarithm with no bound where the runner's hints search below `2^40` at most; and a `keccak_row` under `val` whose message held a byte where the value goes, so that the legal row failed on both sides.

The 2026-12-15 default runs found five more harness bugs, all fixed before reporting: four in `zkdsl-property` (the removed `pad_tail=` and `cap=` keywords, a published word above 128 bits, and a Keccak input with a nonzero top limb), and `Files.digestIsThirtyTwoBytes` generating no 32-byte case. The unread `wots_chain` starts were not a driver bug: they were added to finding 2.
