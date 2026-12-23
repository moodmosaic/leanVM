//! `leanvm-guest-property`: the recursion guest on witnesses changed one hint at a time, one command
//! per line of standard input, its words separated by tabs, and one result line for each, so that
//! `lake exe guest-property` (cli/GuestProperty.lean) can ask which hints the guest constrains.
//!
//!     capture KIND             aggregate a node of a kind and keep the witness and the public input
//!                              the guest ran on: `sphincs`, `xmss`, `blob`, `both` (a signature of
//!                              each scheme and a blob), or `parent` (a node over two such children);
//!                              prints the hint streams, `name:entries:words` each
//!     node OWN CHILD...        likewise a node over its children, each a leaf of the kinds its word names
//!                              (`s` a leanSPHINCS signature, `x` a leanXMSS signature, `b` a blob) or `p`, a
//!                              node over two leaves; `OWN` names what the node itself covers, `-` nothing.
//!                              A digit before the kinds is the signer, whose key, message and blob they
//!                              are: two words of one signer cover one claim twice. Without it the signer
//!                              is the child's place, from 1, and the node's own is 9
//!     change STREAM ENTRY WORD c0 c1 c2   run the guest on the kept witness with one word of one
//!                              entry of one stream set to the word of limbs `c0`, `c1`, `c2`:
//!                              `refused <why>`, `accepted`, or `same` if the word was that already
//!     flip STREAM ENTRY WORD BIT   run it with one bit of that word flipped (0..63 limb 0, 64..127
//!                              limb 1, 128..191 limb 2): likewise
//!     power STREAM ENTRY WORD K    run it with that word set to `g^K`: likewise
//!     scale STREAM ENTRY WORD K    run it with that word multiplied by `g^K`, `K` an integer: likewise
//!     change2 ...              two words changed together (a test helper)
//!     change3 ...              three words changed together (a test helper)
//!     swap STREAM ENTRY OTHER  run it with two entries of one stream exchanged: likewise
//!     prove STREAM ENTRY WORD c0 c1 c2    as `change`, then prove and verify what was accepted:
//!                              `proved`, or what refused
//!
//! Streams, entries and words are numbers, as `capture` printed them. A panic is printed as
//! `panic <message>`.

#![allow(dead_code, unused_imports, unexpected_cfgs, clippy::all)]

use std::io::{BufRead, Write};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Mutex;

use aggregation::lean_export::{Node, Witness, captured};
use aggregation::unified_guest;
use lean_vm_core::cpu;
use primitives::field::F192;

// leanVM's `aggregation`, compiled from its own sources (`../guest-export/build.rs`), with `src/export/` as its child
// module `aggregation::lean_export`.
include!(concat!(env!("OUT_DIR"), "/aggregation/overlay.rs"));

/// The witness and the public input of the last node aggregated.
static CAPTURED: Mutex<Option<(Witness, [F192; 2])>> = Mutex::new(None);

/// Keep what a node's guest ran on.
fn keep((node, witness, public_input): (Node, Witness, [F192; 2])) -> Node {
    *CAPTURED.lock().unwrap() = Some((witness, public_input));
    node
}

/// What a node covers itself: leanXMSS signatures, leanSPHINCS signatures, a blob's matrix.
type Raw = (
    Vec<(lean_xmss::LeanXmssPublicKey, lean_xmss::Message, lean_xmss::LeanXmssSignature)>,
    Vec<(lean_sphincs::LeanSphincsPublicKey, lean_sphincs::Message, lean_sphincs::LeanSphincsSignature)>,
    Option<lean_da::BlobMatrix>,
);

/// Signer `k`'s leanSPHINCS signature, its leanXMSS signature, its blob, as asked.
fn raw(k: u8, sphincs: bool, xmss: bool, blob: bool) -> Result<Raw, String> {
    let message = [k; 40];
    let raw_sphincs = if sphincs {
        vec![(lean_sphincs::key_gen(&[k; 32]), message, lean_sphincs::sign(&[k; 32], &message))]
    } else {
        Vec::new()
    };
    let raw_xmss = if xmss {
        // The full key hashes all `2^32` one-time keys: this one, pruned at `b = 3`, holds the leaf it signs at.
        let secret = lean_xmss::LeanXmssExpandedSecretKey::pruned(&[k; 32], 3).ok_or("no key")?;
        vec![(secret.public_key(), message, lean_xmss::sign(&secret, &message, 7))]
    } else {
        Vec::new()
    };
    let matrix = if blob {
        let blob: lean_da::Blob = std::array::from_fn(|i| i as u128 ^ k as u128);
        Some(lean_da::BlobMatrix::build(&[blob]).map_err(|e| e.to_string())?)
    } else {
        None
    };
    Ok((raw_xmss, raw_sphincs, matrix))
}

/// A node of signer `k` alone.
fn leaf(k: u8, sphincs: bool, xmss: bool, blob: bool) -> Result<Node, String> {
    let (raw_xmss, raw_sphincs, matrix) = raw(k, sphincs, xmss, blob)?;
    captured(&[], raw_xmss, raw_sphincs, matrix.as_ref()).map(keep)
}

/// The signer and the kinds a word names: `s`, `x`, `b`, or `-` for none, after the signer's digit if it has one.
fn kinds(word: &str, signer: u8) -> Result<(u8, bool, bool, bool), String> {
    let (signer, word) = match word.chars().next().and_then(|c| c.to_digit(10)) {
        Some(digit) => (digit as u8, &word[1..]),
        None => (signer, word),
    };
    if word != "-" && !word.chars().all(|c| "sxb".contains(c)) {
        return Err(format!("not a kind: {word}"));
    }
    Ok((signer, word.contains('s'), word.contains('x'), word.contains('b')))
}

/// Child `k` of a node, of the kinds its word names, or under `p` a node over two leaves. A child is proved once
/// and kept: a node's capture then costs its own proof.
fn child(k: u8, word: &str) -> Result<Node, String> {
    static CHILDREN: Mutex<Vec<((u8, String), Node)>> = Mutex::new(Vec::new());
    let node = if word == "p" {
        let key = (k, word.to_string());
        if let Some((_, node)) = CHILDREN.lock().unwrap().iter().find(|(have, _)| *have == key) {
            return Ok(node.clone());
        }
        let below = [leaf(16 + 2 * k, true, false, false)?, leaf(17 + 2 * k, false, true, false)?];
        (key, captured(&below, Vec::new(), Vec::new(), None).map(keep)?)
    } else {
        let (signer, sphincs, xmss, blob) = kinds(word, k)?;
        if !(sphincs || xmss || blob) {
            return Err("a child covers a claim".into());
        }
        let key = (signer, format!("{sphincs}{xmss}{blob}"));
        if let Some((_, node)) = CHILDREN.lock().unwrap().iter().find(|(have, _)| *have == key) {
            return Ok(node.clone());
        }
        (key, leaf(signer, sphincs, xmss, blob)?)
    };
    let (key, node) = node;
    CHILDREN.lock().unwrap().push((key, node.clone()));
    Ok(node)
}

/// The kept witness's streams, `name:entries:words` each, once the guest accepts it as it is.
fn streams() -> Result<String, String> {
    let captured = CAPTURED.lock().unwrap();
    let (witness, public_input) = captured.as_ref().ok_or("nothing captured")?;
    if guest(witness, *public_input, false) != "accepted" {
        return Err("the guest refuses the honest witness".into());
    }
    Ok(witness
        .iter()
        .map(|(name, entries)| format!("{name}:{}:{}", entries.len(), entries.iter().map(Vec::len).max().unwrap_or(0)))
        .collect::<Vec<_>>()
        .join(" "))
}

/// Run the guest on the kept witness with one word made another: `same` if `change` leaves it as it is.
fn reworded(stream: &str, entry: &str, word: &str, change: impl FnOnce(F192) -> F192) -> Result<String, String> {
    let captured = CAPTURED.lock().unwrap();
    let (witness, public_input) = captured.as_ref().ok_or("nothing captured")?;
    let mut witness = witness.clone();
    let entries = &mut witness.get_mut(number(stream)?).ok_or("no such stream")?.1;
    let entry = entries.get_mut(number(entry)?).ok_or("no such entry")?;
    let slot = entry.get_mut(number(word)?).ok_or("no such word")?;
    let value = change(*slot);
    if *slot == value {
        return Ok("same".into());
    }
    *slot = value;
    Ok(guest(&witness, *public_input, false))
}

/// Run the guest on a witness: `accepted`, or why it was refused; with `prove`, prove and verify too.
fn guest(witness: &Witness, public: [F192; 2], prove: bool) -> String {
    if let Err(error) = cpu::execute(unified_guest(), witness, public) {
        return format!("refused {:?} at {}", error.fault, error.site).replace('\n', " ").chars().take(300).collect();
    }
    if !prove {
        return "accepted".into();
    }
    match cpu::prove(unified_guest(), witness, public, 2) {
        Err(error) => format!("refused in proving: {error:?}").replace('\n', " "),
        Ok((proof, _)) => match cpu::verify(unified_guest(), &public, &proof) {
            Ok(_) => "proved".into(),
            Err(error) => format!("refused by the verifier: {error:?}"),
        },
    }
}

fn number(s: &str) -> Result<usize, String> {
    s.parse().map_err(|_| format!("not a number: {s}"))
}

fn run(line: &[&str]) -> Result<String, String> {
    Ok(match line {
        ["capture", kind] => {
            match *kind {
                "sphincs" => leaf(1, true, false, false)?,
                "xmss" => leaf(1, false, true, false)?,
                "blob" => leaf(1, false, false, true)?,
                "both" => leaf(1, true, true, true)?,
                "parent" => {
                    let children = [leaf(1, true, false, true)?, leaf(2, true, false, false)?];
                    captured(&children, Vec::new(), Vec::new(), None).map(keep)?
                }
                _ => return Err("no such kind".into()),
            };
            streams()?
        }
        ["node", own, children @ ..] => {
            let below =
                children.iter().enumerate().map(|(i, word)| child(i as u8 + 1, word)).collect::<Result<Vec<_>, _>>()?;
            let (signer, sphincs, xmss, blob) = kinds(own, 9)?;
            let (raw_xmss, raw_sphincs, matrix) = raw(signer, sphincs, xmss, blob)?;
            captured(&below, raw_xmss, raw_sphincs, matrix.as_ref()).map(keep)?;
            streams()?
        }
        ["power", stream, entry, word, k] => {
            let power = F192::from(primitives::field::g_pow(number(k)?));
            reworded(stream, entry, word, |_| power)?
        }
        ["scale", stream, entry, word, k] => {
            let k: i64 = k.parse().map_err(|_| format!("not an integer: {k}"))?;
            let power = F192::from(primitives::field::g_pow(k.unsigned_abs() as usize));
            let factor = if k < 0 { power.inv() } else { power };
            reworded(stream, entry, word, |honest| honest * factor)?
        }
        [op @ ("change" | "prove"), stream, entry, word, c0, c1, c2] => {
            let captured = CAPTURED.lock().unwrap();
            let (witness, public_input) = captured.as_ref().ok_or("nothing captured")?;
            let mut witness = witness.clone();
            let entries = &mut witness.get_mut(number(stream)?).ok_or("no such stream")?.1;
            let entry = entries.get_mut(number(entry)?).ok_or("no such entry")?;
            let slot = entry.get_mut(number(word)?).ok_or("no such word")?;
            let value = F192::new(
                c0.parse().map_err(|_| "not a limb")?,
                c1.parse().map_err(|_| "not a limb")?,
                c2.parse().map_err(|_| "not a limb")?,
            );
            if *slot == value {
                return Ok("same".into());
            }
            *slot = value;
            guest(&witness, *public_input, *op == "prove")
        }
        ["change2", s1, e1, w1, s2, e2, w2, c0, c1, c2, c3, c4, c5] => {
            // Two words of two hints changed at once: the guest's verdict on the pair.
            let captured = CAPTURED.lock().unwrap();
            let (witness, public_input) = captured.as_ref().ok_or("nothing captured")?;
            let mut witness = witness.clone();
            let mut set = |s: &str, e: &str, w: &str, c0: &str, c1: &str, c2: &str| -> Result<bool, String> {
                let entries = &mut witness.get_mut(number(s)?).ok_or("no such stream")?.1;
                let entry = entries.get_mut(number(e)?).ok_or("no such entry")?;
                let slot = entry.get_mut(number(w)?).ok_or("no such word")?;
                let value = F192::new(
                    c0.parse().map_err(|_| "not a limb")?,
                    c1.parse().map_err(|_| "not a limb")?,
                    c2.parse().map_err(|_| "not a limb")?,
                );
                let same = *slot == value;
                *slot = value;
                Ok(same)
            };
            let same1 = set(s1, e1, w1, c0, c1, c2)?;
            let same2 = set(s2, e2, w2, c3, c4, c5)?;
            if same1 && same2 {
                return Ok("same".into());
            }
            guest(&witness, *public_input, false)
        }
        ["change3", s1, e1, w1, s2, e2, w2, s3, e3, w3, c0, c1, c2, c3, c4, c5, c6, c7, c8] => {
            // Three words of three hints changed at once.
            if (s1, e1, w1) == (s2, e2, w2)
                || (s1, e1, w1) == (s3, e3, w3)
                || (s2, e2, w2) == (s3, e3, w3)
            {
                return Ok("same".into());
            }
            let captured = CAPTURED.lock().unwrap();
            let (witness, public_input) = captured.as_ref().ok_or("nothing captured")?;
            let mut witness = witness.clone();
            let mut set = |s: &str, e: &str, w: &str, c0: &str, c1: &str, c2: &str| -> Result<bool, String> {
                let entries = &mut witness.get_mut(number(s)?).ok_or("no such stream")?.1;
                let entry = entries.get_mut(number(e)?).ok_or("no such entry")?;
                let slot = entry.get_mut(number(w)?).ok_or("no such word")?;
                let value = F192::new(
                    c0.parse().map_err(|_| "not a limb")?,
                    c1.parse().map_err(|_| "not a limb")?,
                    c2.parse().map_err(|_| "not a limb")?,
                );
                let same = *slot == value;
                *slot = value;
                Ok(same)
            };
            let same1 = set(s1, e1, w1, c0, c1, c2)?;
            let same2 = set(s2, e2, w2, c3, c4, c5)?;
            let same3 = set(s3, e3, w3, c6, c7, c8)?;
            if same1 && same2 && same3 {
                return Ok("same".into());
            }
            guest(&witness, *public_input, false)
        }
        ["flip", stream, entry, word, bit] => {
            let captured = CAPTURED.lock().unwrap();
            let (witness, public_input) = captured.as_ref().ok_or("nothing captured")?;
            let mut witness = witness.clone();
            let entries = &mut witness.get_mut(number(stream)?).ok_or("no such stream")?.1;
            let entry = entries.get_mut(number(entry)?).ok_or("no such entry")?;
            let slot = entry.get_mut(number(word)?).ok_or("no such word")?;
            let bit = number(bit)? % 192;
            *slot = if bit < 64 {
                F192::new(slot.c0 ^ (1 << bit), slot.c1, slot.c2)
            } else if bit < 128 {
                F192::new(slot.c0, slot.c1 ^ (1 << (bit - 64)), slot.c2)
            } else {
                F192::new(slot.c0, slot.c1, slot.c2 ^ (1 << (bit - 128)))
            };
            guest(&witness, *public_input, false)
        }
        ["swap", stream, entry, other] => {
            let captured = CAPTURED.lock().unwrap();
            let (witness, public_input) = captured.as_ref().ok_or("nothing captured")?;
            let mut witness = witness.clone();
            let entries = &mut witness.get_mut(number(stream)?).ok_or("no such stream")?.1;
            let (a, b) = (number(entry)?, number(other)?);
            if a >= entries.len() || b >= entries.len() {
                return Err("no such entry".into());
            }
            if entries[a] == entries[b] {
                return Ok("same".into());
            }
            entries.swap(a, b);
            guest(&witness, *public_input, false)
        }
        _ => return Err(format!("unknown command: {}", line.join(" "))),
    })
}

fn main() {
    // Panics are reported on the result line, not on standard error.
    std::panic::set_hook(Box::new(|_| {}));
    dispatch::TieredProver::init();
    let stdout = std::io::stdout();
    let mut out = stdout.lock();
    for line in std::io::stdin().lock().lines() {
        let line = line.expect("read standard input");
        if line.is_empty() {
            continue;
        }
        let words: Vec<&str> = line.split('\t').collect();
        let result = match catch_unwind(AssertUnwindSafe(|| run(&words))) {
            Ok(Ok(result)) => result,
            Ok(Err(error)) => format!("error {error}"),
            Err(payload) => format!(
                "panic {}",
                payload
                    .downcast_ref::<String>()
                    .cloned()
                    .or_else(|| payload.downcast_ref::<&str>().map(|s| s.to_string()))
                    .unwrap_or_else(|| "a panic without a message".into())
                    .replace('\n', " ")
            ),
        };
        writeln!(out, "{result}").expect("write standard output");
        out.flush().expect("flush standard output");
    }
}
