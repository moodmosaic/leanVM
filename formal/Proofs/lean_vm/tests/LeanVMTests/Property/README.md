# Property tests

Property tests of leanVM, written with [lean-hedgehog](https://github.com/hedgehogqa/lean-hedgehog): the Lean properties that need no Rust harness, and the seven drivers that compare the Rust with the Lean definitions on generated inputs. What each driver checks, what the runs found, and what they do not cover are in [property-findings](../../../../notes/property-findings.md).

## Layout

| Path | Holds |
| --- | --- |
| `formal/lean_vm/tests/LeanVMTests/Property/` | the properties of the readers, the verifier's files and the duplex sponge, and the shared generators; [Gen.lean](Gen.lean) |
| `formal/lean_vm/cli/*Property.lean` | the driver of each property set, each an executable |
| `formal/lean_vm/scripts/*-property/` | the Rust harness of each driver, on a tab-separated line protocol |
| `formal/lean_vm/scripts/rust-verifier-cli/` | the Rust verifier used by `zkdsl-property` |
| `formal/notes/property-findings.md` | what the drivers found and what is not covered |

The field `E` is 192 bits, three 64-bit limbs, and a machine word is an `E`; the line protocols carry its three limbs in order. The byte operations, hash calls and signatures use the types of `Statement/` and the crates they test.

## Run

From `formal/lean_vm`:

```sh
lake build lean-property
lake exe lean-property 100

cargo build --release --manifest-path scripts/rust-property/Cargo.toml
lake build rust-property
lake exe rust-property scripts/rust-property/target/release/leanvm-rust-property 100
```

The other drivers use the same pattern with their own harness directory and executable: `zkdsl-property`, `scheme-property`, `da-property`, `agg-property`, `guest-property`, `kernel-property`. `zkdsl-property` also needs `lake build leanvm-verify` and `cargo build --release --manifest-path scripts/rust-verifier-cli/Cargo.toml`. `agg-property` runs one deterministic sequence by default, or random sequences with `MADHOUSE=1` and a count.

The drivers take the number of cases as their second argument, after the harness path. The Lean properties print each kind of case and its share; a failure prints the shrunk input and the seed to reproduce it. `HEDGEHOG_ONLY` runs the properties whose names hold one of its parts, and `HEDGEHOG_RECHECK` runs the case a failure names.
