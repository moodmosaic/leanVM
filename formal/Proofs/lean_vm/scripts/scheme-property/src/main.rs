//! `leanvm-scheme-property`: the two signature schemes, one command per line of standard input,
//! its words separated by tabs, and one result line for each, so that `lake exe scheme-property`
//! (cli/SchemeProperty.lean) can compare them with the statement's schemes.
//!
//! Bytes are lowercase hexadecimal. A key seed is 32 bytes and a message 40 bytes.
//!
//!     skeygen SEED             leanSPHINCS: the public key
//!     ssign SEED MESSAGE       the signature
//!     sverify KEY MESSAGE SIG  `true` or `false`
//!     xkeygen SEED B           leanXMSS: the public key of the key pruned at B, its leaf indices
//!                              0 to 2^B - 1; the expanded secret key is kept
//!     xsign MESSAGE LEAF       the signature at a leaf, with the kept key
//!     xverify KEY MESSAGE SIG  `true` or `false`
//!
//! Keys held by number, for sequences of builds, loads and signatures:
//!
//!     xreset                   forget them: `ok`
//!     xbuild SEED B            the key pruned at B: its number and its public key, or `none`
//!     xcache N                 key N's cache (`cache_to_bytes`)
//!     xload SEED KEY CACHE     the key of a seed, a public key and a cache (`from_cache_bytes`):
//!                              its number, or `none`
//!     xleaves N                key N's first and last leaf index
//!     xpublic N                its public key
//!     xsignat N MESSAGE LEAF   its signature at a leaf
//!
//! A key or a signature of another length than its own is `length`. A panic is printed as
//! `panic <message>`.

use std::io::{BufRead, Write};
use std::panic::{AssertUnwindSafe, catch_unwind};

fn bytes(s: &str) -> Result<Vec<u8>, String> {
    if s.len() % 2 != 0 {
        return Err("odd hexadecimal".into());
    }
    (0..s.len() / 2)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).map_err(|_| "not hexadecimal".to_string()))
        .collect()
}

fn fixed<const N: usize>(s: &str) -> Result<[u8; N], String> {
    bytes(s)?.try_into().map_err(|_| "length".to_string())
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

type Key = lean_xmss::LeanXmssExpandedSecretKey;

/// The key of a number.
fn held<'a>(keys: &'a [Key], n: &str) -> Result<&'a Key, String> {
    let n: usize = n.parse().map_err(|_| "not a key's number")?;
    keys.get(n).ok_or_else(|| "no such key".into())
}

fn run(key: &mut Option<Key>, keys: &mut Vec<Key>, line: &[&str]) -> Result<String, String> {
    Ok(match line {
        ["skeygen", seed] => hex(&lean_sphincs::key_gen(&fixed(seed)?).to_bytes()),
        ["ssign", seed, message] => hex(&lean_sphincs::sign(&fixed(seed)?, &fixed(message)?).to_bytes()),
        ["sverify", public, message, signature] => {
            let public = lean_sphincs::LeanSphincsPublicKey::from_bytes(&fixed(public)?);
            let signature = lean_sphincs::LeanSphincsSignature::from_bytes(&fixed(signature)?);
            lean_sphincs::verify(&public, &fixed(message)?, &signature).to_string()
        }
        ["xkeygen", seed, b] => {
            let b = b.parse().map_err(|_| "not a height")?;
            let secret = lean_xmss::LeanXmssExpandedSecretKey::pruned(&fixed(seed)?, b).ok_or("a height above 32")?;
            let public = secret.public_key();
            *key = Some(secret);
            hex(&public.to_bytes())
        }
        ["xsign", message, leaf] => {
            let leaf = leaf.parse().map_err(|_| "not a leaf")?;
            hex(&lean_xmss::sign(key.as_ref().ok_or("no key")?, &fixed(message)?, leaf).to_bytes())
        }
        ["xverify", public, message, signature] => {
            let public = lean_xmss::LeanXmssPublicKey::from_bytes(&fixed(public)?);
            let signature = lean_xmss::LeanXmssSignature::from_bytes(&fixed(signature)?);
            lean_xmss::verify(&public, &fixed(message)?, &signature).to_string()
        }
        ["xreset"] => {
            keys.clear();
            "ok".into()
        }
        ["xbuild", seed, b] => {
            let b = b.parse().map_err(|_| "not a height")?;
            match Key::pruned(&fixed(seed)?, b) {
                None => "none".into(),
                Some(secret) => {
                    let public = hex(&secret.public_key().to_bytes());
                    keys.push(secret);
                    format!("{} {public}", keys.len() - 1)
                }
            }
        }
        ["xcache", n] => hex(&held(keys, n)?.cache_to_bytes()),
        ["xload", seed, public, cache] => {
            let public = lean_xmss::LeanXmssPublicKey::from_bytes(&fixed(public)?);
            match Key::from_cache_bytes(&fixed(seed)?, &public, &bytes(cache)?) {
                None => "none".into(),
                Some(secret) => {
                    keys.push(secret);
                    (keys.len() - 1).to_string()
                }
            }
        }
        ["xleaves", n] => {
            let leaves = held(keys, n)?.leaf_indices();
            format!("{} {}", leaves.start(), leaves.end())
        }
        ["xpublic", n] => hex(&held(keys, n)?.public_key().to_bytes()),
        ["xsignat", n, message, leaf] => {
            let leaf = leaf.parse().map_err(|_| "not a leaf")?;
            hex(&lean_xmss::sign(held(keys, n)?, &fixed(message)?, leaf).to_bytes())
        }
        _ => return Err(format!("unknown command: {}", line.join(" "))),
    })
}

fn main() {
    // Panics are reported on the result line, not on standard error.
    std::panic::set_hook(Box::new(|_| {}));
    let (mut key, mut keys) = (None, Vec::new());
    let stdout = std::io::stdout();
    let mut out = stdout.lock();
    for line in std::io::stdin().lock().lines() {
        let line = line.expect("read standard input");
        if line.is_empty() {
            continue;
        }
        let words: Vec<&str> = line.split('\t').collect();
        let result = match catch_unwind(AssertUnwindSafe(|| run(&mut key, &mut keys, &words))) {
            Ok(Ok(result)) => result,
            Ok(Err(error)) => error,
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
