//! `leanvm-kernel-property`: leanVM's vector kernels, one command per line of standard
//! input, its words separated by tabs, and one result line for each, so that
//! `lake exe kernel-property` (cli/KernelProperty.lean) can compare them with the Lean
//! definitions on generated inputs.
//!
//! Words are decimal `u64`s. An `E` word is three limbs, low first; a `K` word one limb.
//! The kernels run as compiled for this CPU: leanVM's `.cargo/config.toml` sets
//! `target-cpu=native`, so the wide arms are the ones this machine has.
//!
//!     caps                        the kernel arms compiled into this binary
//!     x8mul a.. b..  x8sum a.. b..  x8mix c.. k..  x8ie a.. b..  x8de a.. b..
//!                              the prover's x8, coefficient layout
//!     p8mul a.. b..  p8sum a.. b..  p8lanes a.. b..  p8eo a.. b..
//!     p8base c.. k.. p8bspl c k..  p8xor t.. v..  p8fp a.. b.. t
//!     p8fl v.. t     p8mt a.. b.. c.. d..  p8ml a.. b..
//!                              the prover's f192x8, plane layout
//!     bfold w.. r..   sixty-four `E` weights, `r..` rows of eight bytes, up to 64
//!     bcols w.. c..   sixty-four `E` weights, sixty-four rows as eight byte columns
//!                              the prover's bit folds
//!     mwide p q       the carry-less product of two words
//!     tbits x..       the bit transpose of eight words
//!
//! `a..`, `b..`, `c..`, `d..` and `v..` are eight `E` words, twenty-four limbs; `t..` three
//! limbs; `k..` `K` words, one limb each; `w..` (bfold, bcols) and `x..` as the line says.
//! Results are space-separated limbs, in the line's element order. A panic is printed as
//! `panic <message>`.

use std::io::{BufRead, Write};
use std::mem::MaybeUninit;
use std::panic::{AssertUnwindSafe, catch_unwind};

use primitives::bit_fold::BitFold;
use primitives::field::f192x8 as pf;
use primitives::field::x8 as xf;
use primitives::field::{F64 as XK, F192 as XE};

/// One command's answer, or its panic.
fn run(line: &str) -> String {
    let words: Vec<String> = line.split('\t').map(ToString::to_string).collect();
    match catch_unwind(AssertUnwindSafe(|| dispatch(&words))) {
        Ok(s) => s,
        Err(e) => format!(
            "panic {}",
            e.downcast_ref::<String>()
                .cloned()
                .or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_default()
        ),
    }
}

fn dispatch(words: &[String]) -> String {
    let (cmd, rest) = words.split_first().expect("a command has a word");
    match cmd.as_str() {
        "caps" => caps(),
        // The x8, coefficient layout.
        "x8mul" => e8s(x8mul(rest)),
        "x8sum" => e2(x8sum(rest)),
        "x8mix" => e8s(x8mix(rest)),
        "x8ie" => e16s(x8ie(rest)),
        "x8de" => e16s(x8de(rest)),
        // The f192x8, plane layout.
        "p8mul" => e8s(p8mul(rest)),
        "p8sum" => e2(p8sum(rest)),
        "p8lanes" => e8s(p8lanes(rest)),
        "p8eo" => e16s(p8eo(rest)),
        "p8base" => e8s(p8base(rest)),
        "p8bspl" => e8s(p8bspl(rest)),
        "p8xor" => e8s(p8xor(rest)),
        "p8fp" => e8s(p8fp(rest)),
        "p8fl" => e8s(p8fl(rest)),
        "p8mt" => e4(p8mt(rest)),
        "p8ml" => e2(p8ml(rest)),
        // The bit folds.
        "bfold" => bfold(rest),
        "bcols" => bcols(rest),
        // The carry-less product of two words.
        "mwide" => w4(mwide(rest)),
        // The bit transpose.
        "tbits" => w8(tbits(rest)),
        _ => return "error unknown command".into(),
    }
}

/// The arms compiled into this binary, one word each.
fn caps() -> String {
    let mut arms = Vec::new();
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx512f",
        target_feature = "vpclmulqdq"
    ))]
    arms.push("x8");
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx512bw",
        target_feature = "avx512f",
        target_feature = "vpclmulqdq"
    ))]
    arms.push("p8-avx512");
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx2",
        target_feature = "vpclmulqdq",
        not(target_feature = "avx512f")
    ))]
    arms.push("p8-avx2");
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "gfni",
        target_feature = "avx512bw",
        target_feature = "avx512vbmi"
    ))]
    arms.push("gfni");
    #[cfg(not(all(
        target_arch = "x86_64",
        target_feature = "gfni",
        target_feature = "avx512bw",
        target_feature = "avx512vbmi"
    )))]
    arms.push("bitfold-lookup");
    if arms.is_empty() {
        arms.push("portable");
    }
    arms.join(" ")
}

// ---------------------------------------------------------------------------
// Parsing and printing
// ---------------------------------------------------------------------------

/// The next `n` words as `u64`s.
fn limbs(rest: &[String], i: &mut usize, n: usize) -> Result<[u64; 128], String> {
    let mut out = [0u64; 128];
    for k in 0..n {
        *i += 1;
        out[k] = rest
            .get(*i - 1)
            .and_then(|w| w.parse().ok())
            .ok_or_else(|| "a missing or bad word".to_string())?;
    }
    Ok(out)
}

/// Eight `T`s from twenty-four limbs, low first.
fn e8<T, F: Fn(u64, u64, u64) -> T>(rest: &[String], i: &mut usize, mk: F) -> Result<[T; 8], String> {
    let w = limbs(rest, i, 24)?;
    Ok(core::array::from_fn(|k| mk(w[3 * k], w[3 * k + 1], w[3 * k + 2])))
}

/// Eight `u64`s from eight words.
fn w8u(rest: &[String], i: &mut usize) -> Result<[u64; 8], String> {
    let w = limbs(rest, i, 8)?;
    Ok(w[..8].try_into().unwrap())
}

fn expect_end(rest: &[String], i: &mut usize) -> Result<(), String> {
    if *i == rest.len() {
        Ok(())
    } else {
        Err("too many words".to_string())
    }
}

fn e2(x: XE) -> String {
    e_words([x])
}
fn e4(x: [XE; 2]) -> String {
    e_words(x)
}
fn e8s(x: [XE; 8]) -> String {
    e_words(x)
}
fn e16s(x: [XE; 16]) -> String {
    e_words(x)
}
fn e_words(x: impl IntoIterator<Item = XE>) -> String {
    x.into_iter()
        .map(|x| format!("{} {} {}", x.c0, x.c1, x.c2))
        .collect::<Vec<_>>()
        .join(" ")
}
fn w4(x: [u64; 2]) -> String {
    format!("{} {}", x[0], x[1])
}
fn w8(x: [u64; 8]) -> String {
    x.iter().map(ToString::to_string).collect::<Vec<_>>().join(" ")
}

// ---------------------------------------------------------------------------
// The x8, coefficient layout
// ---------------------------------------------------------------------------

fn x8mul(rest: &[String]) -> [XE; 8] {
    let mut i = 0;
    let a = e8(rest, &mut i, XE::new).unwrap();
    let b = e8(rest, &mut i, XE::new).unwrap();
    expect_end(rest, &mut i).unwrap();
    let va = xf::F192x8::load(&a);
    let vb = xf::F192x8::load(&b);
    (va * vb).to_array()
}

fn x8sum(rest: &[String]) -> XE {
    let mut i = 0;
    let a = e8(rest, &mut i, XE::new).unwrap();
    let b = e8(rest, &mut i, XE::new).unwrap();
    expect_end(rest, &mut i).unwrap();
    xf::F192x8::load(&a)
        .mul_sum(xf::F192x8::load(&b))
        .reduce()
}

fn x8mix(rest: &[String]) -> [XE; 8] {
    let mut i = 0;
    let c = e8(rest, &mut i, XE::new).unwrap();
    let k = w8u(rest, &mut i).unwrap();
    expect_end(rest, &mut i).unwrap();
    let mut m = xf::Mixed8::ZERO;
    m.add(xf::F192x8::load(&c), xf::F64x8::load(&k.map(XK)));
    m.reduce().to_array()
}

fn x8ie(rest: &[String]) -> [XE; 16] {
    let mut i = 0;
    let a = e8(rest, &mut i, XE::new).unwrap();
    let b = e8(rest, &mut i, XE::new).unwrap();
    expect_end(rest, &mut i).unwrap();
    let mut out = [MaybeUninit::new(XE::ZERO); 16];
    xf::F192x8::store_interleaved(xf::F192x8::load(&a), xf::F192x8::load(&b), &mut out);
    // SAFETY: every slot starts as zero, so a slot the kernel left unwritten reads as zero.
    out.map(|word| unsafe { word.assume_init() })
}

fn x8de(rest: &[String]) -> [XE; 16] {
    let mut i = 0;
    let a = e8(rest, &mut i, XE::new).unwrap();
    let b = e8(rest, &mut i, XE::new).unwrap();
    expect_end(rest, &mut i).unwrap();
    let (x, y) = xf::F192x8::even_odd(xf::F192x8::load(&a), xf::F192x8::load(&b));
    let mut out = [XE::ZERO; 16];
    out[..8].copy_from_slice(&x.to_array());
    out[8..].copy_from_slice(&y.to_array());
    out
}

// ---------------------------------------------------------------------------
// The f192x8, plane layout
// ---------------------------------------------------------------------------

fn p8mul(rest: &[String]) -> [XE; 8] {
    let mut i = 0;
    let a = e8(rest, &mut i, XE::new).unwrap();
    let b = e8(rest, &mut i, XE::new).unwrap();
    expect_end(rest, &mut i).unwrap();
    (pf::F192x8::from_array(&a) * pf::F192x8::from_array(&b)).to_array()
}

fn p8sum(rest: &[String]) -> XE {
    let mut i = 0;
    let a = e8(rest, &mut i, XE::new).unwrap();
    let b = e8(rest, &mut i, XE::new).unwrap();
    expect_end(rest, &mut i).unwrap();
    pf::F192x8::from_array(&a)
        .mul_unreduced(pf::F192x8::from_array(&b))
        .reduce()
}

fn p8lanes(rest: &[String]) -> [XE; 8] {
    let mut i = 0;
    let a = e8(rest, &mut i, XE::new).unwrap();
    let b = e8(rest, &mut i, XE::new).unwrap();
    expect_end(rest, &mut i).unwrap();
    pf::F192x8::from_array(&a)
        .mul_unreduced(pf::F192x8::from_array(&b))
        .reduce_lanes()
        .to_array()
}

fn p8eo(rest: &[String]) -> [XE; 16] {
    let mut i = 0;
    let a = e8(rest, &mut i, XE::new).unwrap();
    let b = e8(rest, &mut i, XE::new).unwrap();
    expect_end(rest, &mut i).unwrap();
    let (x, y) = pf::F192x8::even_odd(pf::F192x8::from_array(&a), pf::F192x8::from_array(&b));
    let mut out = [XE::ZERO; 16];
    out[..8].copy_from_slice(&x.to_array());
    out[8..].copy_from_slice(&y.to_array());
    out
}

fn p8base(rest: &[String]) -> [XE; 8] {
    let mut i = 0;
    let c = e8(rest, &mut i, XE::new).unwrap();
    let k = w8u(rest, &mut i).unwrap();
    expect_end(rest, &mut i).unwrap();
    pf::F192x8::from_array(&c)
        .mul_base_unreduced(pf::F64x8::from_array(&k.map(XK)))
        .reduce_lanes()
        .to_array()
}

fn p8bspl(rest: &[String]) -> [XE; 8] {
    let mut i = 0;
    let c = e2p(rest, &mut i);
    let k = w8u(rest, &mut i).unwrap();
    expect_end(rest, &mut i).unwrap();
    pf::mul_base_splat8(c, &k.map(XK)).reduce_lanes().to_array()
}

fn p8xor(rest: &[String]) -> [XE; 8] {
    let mut i = 0;
    let mut t = e8(rest, &mut i, XE::new).unwrap();
    let v = e8(rest, &mut i, XE::new).unwrap();
    expect_end(rest, &mut i).unwrap();
    pf::xor_into8(&mut t, &v);
    t
}

fn p8fp(rest: &[String]) -> [XE; 8] {
    let mut i = 0;
    let a = e8(rest, &mut i, XE::new).unwrap();
    let b = e8(rest, &mut i, XE::new).unwrap();
    let t = e2p(rest, &mut i);
    expect_end(rest, &mut i).unwrap();
    pf::fold_pairs8_ext(&a, &b, t)
}

fn p8fl(rest: &[String]) -> [XE; 8] {
    let mut i = 0;
    let v = e8(rest, &mut i, XE::new).unwrap();
    let t = e2p(rest, &mut i);
    expect_end(rest, &mut i).unwrap();
    let zero = [XE::ZERO; 8];
    pf::fold_pairs8_ext(&v, &zero, t)
}

fn p8mt(rest: &[String]) -> [XE; 2] {
    let mut i = 0;
    let a = e8(rest, &mut i, XE::new).unwrap();
    let b = e8(rest, &mut i, XE::new).unwrap();
    let c = e8(rest, &mut i, XE::new).unwrap();
    let d = e8(rest, &mut i, XE::new).unwrap();
    expect_end(rest, &mut i).unwrap();
    let (m0, m1) = pf::msg_terms8_ext(&a, &b, &c, &d);
    [m0.reduce(), m1.reduce()]
}

fn p8ml(rest: &[String]) -> XE {
    let mut i = 0;
    let a = e8(rest, &mut i, XE::new).unwrap();
    let b = e8(rest, &mut i, XE::new).unwrap();
    expect_end(rest, &mut i).unwrap();
    pf::msg_lone8_ext(&a, &b).reduce()
}

/// Three limbs as one `E`.
fn e2p(rest: &[String], i: &mut usize) -> XE {
    let w = limbs(rest, i, 3).unwrap();
    XE::new(w[0], w[1], w[2])
}

// ---------------------------------------------------------------------------
// The bit folds
// ---------------------------------------------------------------------------

/// Sixty-four weights from the line, the fold's smallest row.
fn weights64(rest: &[String], i: &mut usize) -> [XE; 64] {
    core::array::from_fn(|_| {
        let w = limbs(rest, i, 3).unwrap();
        XE::new(w[0], w[1], w[2])
    })
}

/// `bfold w.. r..`: sixty-four weights, `n` rows of eight bytes, `1 <= n <= 64`; the 64
/// folded words and one word, whether the rows past the input all folded to zero.
fn bfold(rest: &[String]) -> String {
    let mut i = 0;
    let weights = weights64(rest, &mut i);
    let n = (rest.len() - i) / 8;
    if n < 1 || n > 64 || (rest.len() - i) % 8 != 0 {
        return "error a bad row count".into();
    }
    let mut rows: [[u8; 8]; 64] = core::array::from_fn(|_| [0; 8]);
    for p in 0..n {
        for b in 0..8 {
            let w = limbs(rest, &mut i, 1).unwrap()[0];
            if w > 255 {
                return "error a byte past 255".into();
            }
            rows[p][b] = w as u8;
        }
    }
    let fold = BitFold::new(&weights);
    let cols: [[u8; 64]; 8] = core::array::from_fn(|b| core::array::from_fn(|p| rows[p][b]));
    let mut out = [XE::ZERO; 64];
    fold.fold_columns(&cols, &mut out);
    // The rows past the input fold to zero; say so with the last word.
    let tail = out[n..].iter().all(|x| x.c0 == 0 && x.c1 == 0 && x.c2 == 0) as u64;
    let mut ws: Vec<String> = out
        .iter()
        .flat_map(|x| [x.c0, x.c1, x.c2].map(|w| w.to_string()))
        .collect();
    ws.push(tail.to_string());
    ws.join(" ")
}

/// `bcols w.. c..`: sixty-four weights, 64 rows as eight byte columns, `c[j][p]` byte `j` of
/// row `p`; the 64 folded words.
fn bcols(rest: &[String]) -> String {
    let mut i = 0;
    let weights = weights64(rest, &mut i);
    let mut cols: [[u8; 64]; 8] = core::array::from_fn(|_| [0; 64]);
    for b in 0..8 {
        for p in 0..64 {
            let w = limbs(rest, &mut i, 1).unwrap()[0];
            if w > 255 {
                return "error a byte past 255".into();
            }
            cols[b][p] = w as u8;
        }
    }
    let fold = BitFold::new(&weights);
    let mut out = [XE::ZERO; 64];
    fold.fold_columns(&cols, &mut out);
    out.iter()
        .flat_map(|x| [x.c0, x.c1, x.c2].map(|w| w.to_string()))
        .collect::<Vec<_>>()
        .join(" ")
}

// ---------------------------------------------------------------------------
// The carry-less product of two words
// ---------------------------------------------------------------------------

/// One 128-bit product, as low then high.
fn mwide(rest: &[String]) -> [u64; 2] {
    let mut i = 0;
    let p = limbs(rest, &mut i, 1).unwrap()[0];
    let q = limbs(rest, &mut i, 1).unwrap()[0];
    expect_end(rest, &mut i).unwrap();
    let x = primitives::field::gf2_64::mul_wide(p, q);
    [x as u64, (x >> 64) as u64]
}

// ---------------------------------------------------------------------------
// The bit transpose
// ---------------------------------------------------------------------------

/// The bit transpose of eight words, as their sixty-four little-endian bytes.
fn tbits(rest: &[String]) -> [u64; 8] {
    let mut i = 0;
    let x = w8u(rest, &mut i).unwrap();
    expect_end(rest, &mut i).unwrap();
    let input: [u8; 64] = core::array::from_fn(|n| x[n / 8].to_le_bytes()[n % 8]);
    let mut output = [0u8; 64];
    primitives::bits::bit_transpose_64bytes(&input, &mut output);
    core::array::from_fn(|w| u64::from_le_bytes(output[8 * w..8 * w + 8].try_into().unwrap()))
}

fn main() {
    let stdin = std::io::stdin();
    let stdout = std::io::stdout();
    let mut out = std::io::BufWriter::new(stdout.lock());
    for line in stdin.lock().lines() {
        let line = match line {
            Ok(l) => l,
            Err(_) => break,
        };
        if line.is_empty() {
            continue;
        }
        writeln!(out, "{}", run(&line)).expect("the driver reads every line");
        out.flush().expect("the driver reads every line");
    }
}
