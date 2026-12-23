//! `leanvm-zkdsl-property`: a zkDSL program through the compiler and the prover, one command per line
//! of standard input, its words separated by tabs, and one result line for each, so that
//! `lake exe zkdsl-property` (cli/ZkdslProperty.lean) can check programs it generates.
//!
//!     exec SOURCE p0c0 p0c1 p0c2 p1c0 p1c1 p1c2 [W...]     parse, compile and execute
//!     prove SOURCE p0c0 p0c1 p0c2 p1c0 p1c1 p1c2 [W...]    then prove and verify
//!     export SOURCE p0c0 p0c1 p0c2 p1c0 p1c1 p1c2 DIR [W...]   then also write `bytecode.bin`,
//!                                           `public_input.bin` and `proof.bin` in DIR, as the
//!                                           verifiers' drivers (`leanvm-verify`,
//!                                           `leanvm-rust-verify`) read them
//!     front SOURCE                          parse and compile: the verdict, and after a tab the
//!                                           syntax tree as `Debug` prints it, on one line
//!
//! `SOURCE` is a file; the six words after it the two public-input words' limbs, decimal. Each
//! `W` group is the prover's witness stream, for a `hint_witness` call: `NAME COUNT C0 C1 C2 ...`,
//! three limbs a value, the groups in the order the entries are popped, a name's groups its
//! successive entries. The result is `ok` (after `prove`, followed by the hexadecimal Keccak-256
//! of the proof's bytes), or the stage that refused and why: `parse-error`, `compile-panic`,
//! `execute-error`, `unconstrained-reads` (the run read a cell nothing wrote, which the prover
//! refuses), `prove-error`, `verify-error`, `panic`. `front` answers `parse-error`, or `ok` or
//! `compile-panic` and why, then the tree.

use std::io::{BufRead, Write};
use std::panic::{AssertUnwindSafe, catch_unwind};

fn word(s: &str) -> Result<u64, String> {
    s.parse().map_err(|_| format!("not a word: {s}"))
}

fn message(payload: Box<dyn std::any::Any + Send>) -> String {
    payload
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| payload.downcast_ref::<&str>().map(|s| s.to_string()))
        .unwrap_or_else(|| "a panic without a message".into())
        .replace('\n', " ")
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// `exec`, or `prove` and `verify`, of a compiled program.
fn prover(
    prove: bool,
    program: &isa::Program,
    input: [u64; 6],
    limbs: &[(String, Vec<Vec<[u64; 3]>>)],
    export: Option<&str>,
) -> String {
    use lean_vm_core::cpu;
    use primitives::field::F192;
    let public = [F192::new(input[0], input[1], input[2]), F192::new(input[3], input[4], input[5])];
    let witness: Vec<(String, Vec<Vec<F192>>)> = limbs
        .iter()
        .map(|(name, entries)| {
            let entries = entries.iter().map(|e| e.iter().map(|&[c0, c1, c2]| F192::new(c0, c1, c2)).collect());
            (name.clone(), entries.collect())
        })
        .collect();
    if !prove {
        return match cpu::execute(program, &witness, public) {
            Ok(run) if run.unconstrained_reads.is_empty() => "ok".into(),
            Ok(run) => format!("unconstrained-reads {:?}", run.unconstrained_reads),
            Err(error) => format!("execute-error {error:?}").replace('\n', " "),
        };
    }
    let proof = match cpu::prove(program, &witness, public, lean_vm_core::pcs::TEST_LOG_INV_RATE) {
        Ok((proof, _)) => proof,
        Err(error) => return format!("prove-error {error:?}").replace('\n', " "),
    };
    if let Some(dir) = export {
        let dir = std::path::Path::new(dir);
        let table: Vec<u8> = program.stacked_bytecode().iter().flat_map(|w| w.to_le_bytes()).collect();
        let written = std::fs::write(dir.join("bytecode.bin"), table)
            .and_then(|()| std::fs::write(dir.join("public_input.bin"), cpu::public_input_bytes(&public)))
            .and_then(|()| std::fs::write(dir.join("proof.bin"), &proof));
        if let Err(error) = written {
            return format!("error {error}");
        }
    }
    match cpu::verify(program, &public, &proof) {
        Ok(_) => format!("ok {}", hex(&keccak256::hash(&proof))),
        Err(error) => format!("verify-error {error:?}").replace('\n', " "),
    }
}

/// The compiler's verdict on a source that parses, and its syntax tree.
fn front(source: &str) -> Result<String, String> {
    let text = std::fs::read_to_string(source).map_err(|e| format!("{source}: {e}"))?;
    let ast = match catch_unwind(AssertUnwindSafe(|| zkdsl_compiler::parse(&text))) {
        Ok(Ok(ast)) => ast,
        Ok(Err(error)) => return Ok(format!("parse-error {error}").replace(['\n', '\t'], " ")),
        Err(payload) => return Ok(format!("parse-panic {}", message(payload)).replace('\t', " ")),
    };
    let verdict = match catch_unwind(AssertUnwindSafe(|| zkdsl_compiler::compile(&ast))) {
        Ok(_) => "ok".into(),
        Err(payload) => format!("compile-panic {}", message(payload)).replace('\t', " "),
    };
    Ok(format!("{verdict}\t{ast:?}"))
}

fn run(line: &[&str]) -> Result<String, String> {
    if let ["front", source] = line {
        return front(source);
    }
    let (op, source, p0, p1, p2, p3, p4, p5, export, rest) = match line {
        [op, source, p0, p1, p2, p3, p4, p5, dir, rest @ ..] if *op == "export" =>
            (op, source, p0, p1, p2, p3, p4, p5, Some(*dir), rest),
        [op, source, p0, p1, p2, p3, p4, p5, rest @ ..] =>
            (op, source, p0, p1, p2, p3, p4, p5, None, rest),
        _ => return Err(format!("unknown command: {}", line.join(" "))),
    };
    let prove = match (*op, export) {
        ("exec", None) => false,
        ("prove", None) | ("export", Some(_)) => true,
        _ => return Err(format!("unknown command: {op}")),
    };
    let input = [word(p0)?, word(p1)?, word(p2)?, word(p3)?, word(p4)?, word(p5)?];
    // The witness stream's entries: `NAME COUNT C0 C1 C2 ...`, a name's groups its successive
    // entries, in the order the program's `hint_witness` calls pop them.
    let mut witness: Vec<(String, Vec<Vec<[u64; 3]>>)> = Vec::new();
    let mut i = 0;
    while i < rest.len() {
        let name = rest[i].to_string();
        let count: usize = rest
            .get(i + 1)
            .and_then(|s| s.parse().ok())
            .ok_or("a witness entry without a count")?;
        if rest.len() < i + 2 + 3 * count {
            return Err("a witness entry without its values".into());
        }
        let mut entry = Vec::new();
        for k in 0..count {
            entry.push([
                word(rest[i + 2 + 3 * k])?,
                word(rest[i + 3 + 3 * k])?,
                word(rest[i + 4 + 3 * k])?,
            ]);
        }
        match witness.iter_mut().find(|(n, _)| *n == name) {
            Some((_, entries)) => entries.push(entry),
            None => witness.push((name, vec![entry])),
        }
        i += 2 + 3 * count;
    }
    let text = std::fs::read_to_string(source).map_err(|e| format!("{source}: {e}"))?;
    let ast = match catch_unwind(AssertUnwindSafe(|| zkdsl_compiler::parse(&text))) {
        Ok(Ok(ast)) => ast,
        Ok(Err(error)) => return Ok(format!("parse-error {error}").replace('\n', " ")),
        Err(payload) => return Ok(format!("parse-panic {}", message(payload))),
    };
    let program = match catch_unwind(AssertUnwindSafe(|| isa::Program::from(zkdsl_compiler::compile(&ast)))) {
        Ok(program) => program,
        Err(payload) => return Ok(format!("compile-panic {}", message(payload))),
    };
    match catch_unwind(AssertUnwindSafe(|| prover(prove, &program, input, &witness, export))) {
        Ok(result) => Ok(result),
        Err(payload) => Ok(format!("panic {}", message(payload))),
    }
}

fn main() {
    // Panics are reported on the result line, not on standard error.
    std::panic::set_hook(Box::new(|_| {}));
    let stdout = std::io::stdout();
    let mut out = stdout.lock();
    for line in std::io::stdin().lock().lines() {
        let line = line.expect("read standard input");
        if line.is_empty() {
            continue;
        }
        let words: Vec<&str> = line.split('\t').collect();
        let result = run(&words).unwrap_or_else(|error| format!("error {error}"));
        writeln!(out, "{result}").expect("write standard output");
        out.flush().expect("flush standard output");
    }
}
