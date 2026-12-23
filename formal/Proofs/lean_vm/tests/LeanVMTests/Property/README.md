# Property tests

Property tests of leanVM, written with [lean-hedgehog](https://github.com/hedgehogqa/lean-hedgehog): the Lean properties that need no Rust harness, and the seven drivers that compare the Rust with the Lean definitions on generated inputs. What each driver checks, what the runs found, and what they do not cover are in [FINDINGS.md](FINDINGS.md).

## Layout

| Path | Holds |
| --- | --- |
| `formal/Proofs/lean_vm/tests/LeanVMTests/Property/` | the properties of the readers, the verifier's files and the duplex sponge, and the shared generators; [Gen.lean](Gen.lean) |
| `formal/Proofs/lean_vm/cli/*Property.lean` | the driver of each property set, each an executable |
| `formal/Proofs/lean_vm/scripts/*-property/` | the Rust harness of each driver, on a tab-separated line protocol |
| `formal/Proofs/lean_vm/scripts/rust-verifier-cli/` | the Rust verifier used by `zkdsl-property` |
| `formal/Proofs/lean_vm/tests/LeanVMTests/Property/FINDINGS.md` | what the drivers found and what is not covered |

The field `E` is 192 bits, three 64-bit limbs, and a machine word is an `E`; the line protocols carry its three limbs in order. The byte operations, hash calls and signatures use the types of `Spec/` and the crates they test.

## Run

From `formal/Proofs/lean_vm`:

```sh
lake build lean-property
lake exe lean-property 100

cargo build --release --manifest-path scripts/rust-property/Cargo.toml
lake build rust-property
lake exe rust-property scripts/rust-property/target/release/leanvm-rust-property 100
```

The other drivers use the same pattern with their own harness directory and executable: `zkdsl-property`, `scheme-property`, `da-property`, `agg-property`, `guest-property`, `kernel-property`. `zkdsl-property` also needs `lake build leanvm-verify` and `cargo build --release --manifest-path scripts/rust-verifier-cli/Cargo.toml`. `guest-property`'s harness is built by the build script of `scripts/guest-export`, which compiles the `aggregation` crate's sources with the hook its tests read a witness through. `agg-property` runs one deterministic sequence by default, or random sequences with `MADHOUSE=1` and a count.

The drivers take the number of cases as their second argument, after the harness path. The Lean properties print each kind of case and its share; a failure prints the shrunk input and the seed to reproduce it. The drivers pass `Selection.fromEnv` to `checkGroup`: `HEDGEHOG_ONLY` runs the properties whose names hold one of its parts, `HEDGEHOG_RECHECK` runs the case a failure names, and `HEDGEHOG_SHRINK_TRIES` caps shrink attempts.

## Coverage

Every property marks the kinds of its generated cases with `classify`, `cover`, `label` or `collect`, and a passing report prints each kind's share. A `cover` minimum is asked only from the property's `withCoverFrom` count, so short runs and rechecks report shares without enforcing minimums. The generators cover the shapes the labels name, including short and cut multilinear tables, rates and lane counts, bit-fold row counts, leanXMSS keys pruned up to and above the level the signer stores, and bytecode, public-input and proof alterations; `FINDINGS.md` records the counts and the seeded mutations that made each changed property fail.
