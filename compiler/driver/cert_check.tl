//! Builds the certificate for a crate's kernel-spec obligations and checks it with Lean.
//!
//! The result is `lean_ok` only when every obligation has a translated contract, Lean accepts the
//! emitted file, and every certificate theorem depends on no axiom beyond `propext`/`Quot.sound`.

use compiler::front::hir::HirArena;
use compiler::elab::kernel_contract::KernelObligations;
use crate::kernel_cert::{CertContract, build_cert_contract};
use crate::pcc_emit::{PccFunArtifact, emit_pcc_lean_module, is_asmfn_certified_artifact};
use crate::plugin_exec::run_exec_args;
use crate::prove_synth::KernelFnBinding;
use lang::array::splat;
use lang::int::{i32, u8, usize};
use lang::option::Option;
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::os::env;
use std::os::fs::{
    DEFAULT_FILE_MODE, OpenFlags, open_with, read_to_string, remove_file as fs_remove_file,
    write as fs_write,
};
use std::os::io::{close, fill_random, write_all};

pub const CERT_NONE: u8 = 0u8;
pub const CERT_LEAN_OK: u8 = 1u8;
pub const CERT_LEAN_REJECTED: u8 = 2u8;
pub const CERT_LEAN_UNAVAILABLE: u8 = 3u8;
pub const CERT_REFUSED: u8 = 4u8;

pub struct CertOutcome {
    pub status: u8,
    pub detail: String,
    pub bytes: usize,
}

impl Drop for CertOutcome {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CertOutcome { status: _, detail, bytes: _ } = self;
        let _ = detail;
    }
}

pub fn cert_status_name(status: u8) -> &str {
    if status == CERT_LEAN_OK {
        "lean_ok"
    } else if status == CERT_LEAN_REJECTED {
        "lean_rejected"
    } else if status == CERT_LEAN_UNAVAILABLE {
        "lean_unavailable"
    } else if status == CERT_REFUSED {
        "refused"
    } else {
        "none"
    }
}

fn refused(detail: String) -> CertOutcome {
    CertOutcome { status: CERT_REFUSED, detail, bytes: 0usize }
}

/// Translates every obligation, emits the certificate (to `out_path` too, if given) and runs Lean on
/// a private copy of it. Anything missing, untranslatable or rejected is reported, never assumed.
pub fn certify_obligations(
    hir: &HirArena,
    obls: &KernelObligations,
    arts: &[PccFunArtifact],
    kbinds: &[KernelFnBinding],
    out_path: &str,
) -> CertOutcome with Alloc + World + div {
    if obls.uncovered.len() > 0usize {
        return refused(obls.uncovered[0usize].clone());
    }
    let mut contracts: Vec<CertContract> = Vec::with_capacity(obls.targets.len());
    for ti in 0usize..obls.targets.len() {
        let target = &obls.targets[ti];
        let mut found: Option<usize> = Option::None;
        for ai in 0usize..arts.len() {
            if arts[ai].fid == target.fid && is_asmfn_certified_artifact(&arts[ai]) {
                found = Option::Some(ai);
            }
        }
        let Option::Some(ai) = found else {
            let mut m = String::from_str("no certificate template covers ");
            m.push_str(target.label.as_str());
            return refused(m);
        };
        let a = &arts[ai];
        let Option::Some(meta) = &a.tactile_proof_meta else {
            let mut m = String::from_str("no certificate proof shape for ");
            m.push_str(target.label.as_str());
            return refused(m);
        };
        match build_cert_contract(
            hir,
            &obls.taint,
            target,
            a.fn_name.as_str(),
            a.param_names.as_slice(),
            a.ret_name.as_str(),
            meta,
        ) {
            Result::Ok(c) => { contracts.push(c); }
            Result::Err(why) => {
                let mut m = target.label.clone();
                m.push_str(": ");
                m.push_str(why.as_str());
                return refused(m);
            }
        }
    }
    let mut src = emit_pcc_lean_module(arts, kbinds, contracts.as_slice());
    src.push_str("\n-- Axiom audit of every theorem that carries a contract clause\n");
    for ci in 0usize..contracts.len() {
        for ti in 0usize..contracts[ci].theorems.len() {
            src.push_str("#print axioms ");
            src.push_str(contracts[ci].theorems[ti].as_str());
            src.push('\n');
        }
    }

    if !out_path.is_empty() {
        if let Result::Err(_) = fs_write(out_path, src.as_bytes()) {
            return refused(String::from_str("failed to write the Lean certificate"));
        }
    }
    let Option::Some((file, log)) = create_private_cert(src.as_str()) else {
        return refused(String::from_str("failed to create a private certificate file in TMPDIR"));
    };
    let bytes = src.as_bytes().len();
    let mut outcome = check_with_lean(file.as_str(), log.as_str(), src.as_str(), &contracts);
    outcome.bytes = bytes;
    let _ = fs_remove_file(log.as_str());
    let _ = fs_remove_file(file.as_str());
    outcome
}

/// Exclusively creates `path` (`O_CREAT | O_EXCL`) holding `data`.
fn create_exclusive(path: &str, data: &[u8]) -> bool with Alloc + World + div {
    let Result::Ok(fd) = open_with(path.as_bytes(), OpenFlags::create_new(), DEFAULT_FILE_MODE) else {
        return false;
    };
    let wrote = write_all(fd, data).is_ok();
    let closed = close(fd).is_ok();
    wrote && closed
}

/// Creates randomly named `<TMPDIR>/tlc_cert_<hex>.lean` (holding `src`) and `.log` files. Both are
/// new (`O_EXCL`), so no other run can replace the certificate Lean checks or the output that run is
/// judged by.
fn create_private_cert(src: &str) -> Option<(String, String)> with Alloc + World + div {
    let mut stem = match env::var("TMPDIR") {
        Result::Ok(d) => if d.is_empty() { String::from_str("/tmp") } else { d },
        Result::Err(_) => String::from_str("/tmp"),
    };
    let mut nonce: [u8; 8] = splat::<u8, 8>(0u8);
    let _ = nonce.update_slice(|buf| fill_random(buf));
    stem.push_str("/tlc_cert_");
    let hex = "0123456789abcdef".as_bytes();
    for i in 0usize..8usize {
        let b = nonce[i];
        stem.push(hex[(b >> 4u8) as usize] as char);
        stem.push(hex[(b & 0x0fu8) as usize] as char);
    }
    let mut file = stem.clone();
    file.push_str(".lean");
    let mut log = stem;
    log.push_str(".log");
    if !create_exclusive(file.as_str(), src.as_bytes()) {
        return Option::None;
    }
    if !create_exclusive(log.as_str(), "".as_bytes()) {
        let _ = fs_remove_file(file.as_str());
        return Option::None;
    }
    Option::Some((file, log))
}

fn lean_search_path() -> String with Alloc + World {
    if let Result::Ok(p) = env::var("TL_LEAN_PATH") {
        if !p.is_empty() { return p; }
    }
    if let Result::Ok(p) = env::var("LEAN_PATH") {
        if !p.is_empty() { return p; }
    }
    String::from_str("build/lean_out")
}

fn check_with_lean(file: &str, log: &str, src: &str, contracts: &Vec<CertContract>) -> CertOutcome with Alloc + World + div {
    let lean_bin = match env::var("TL_LEAN") {
        Result::Ok(p) => if !p.is_empty() { p } else { String::from_str("lean") },
        Result::Err(_) => String::from_str("lean"),
    };
    let mut lean_path = String::from_str("LEAN_PATH=");
    lean_path.push_str(lean_search_path().as_str());
    let mut args: Vec<String> = Vec::with_capacity(7usize);
    args.push(String::from_str("/bin/sh"));
    args.push(String::from_str("-c"));
    args.push(String::from_str("exec /usr/bin/env \"$@\" >\"$0\" 2>&1"));
    args.push(String::from_str(log));
    args.push(lean_path);
    args.push(lean_bin);
    args.push(String::from_str(file));
    let rc = match run_exec_args(args.as_slice()) {
        Result::Ok(rc) => rc,
        Result::Err(e) => {
            return CertOutcome { status: CERT_LEAN_UNAVAILABLE, detail: e, bytes: 0usize };
        }
    };
    let output = match read_to_string(log) {
        Result::Ok(s) => s,
        Result::Err(_) => String::new(),
    };
    if rc == 126i32 || rc == 127i32 {
        return CertOutcome {
            status: CERT_LEAN_UNAVAILABLE,
            detail: String::from_str("lean could not be run (set TL_LEAN or put lean on PATH)"),
            bytes: 0usize,
        };
    }
    let bs = output.as_bytes();
    let missing_lib = find_from(bs, "unknown module prefix".as_bytes(), 0usize).is_some()
        || (find_from(bs, "object file '".as_bytes(), 0usize).is_some()
            && find_from(bs, "does not exist".as_bytes(), 0usize).is_some());
    if rc != 0i32 && missing_lib {
        let mut m = String::from_str("lean could not load the certificate libraries (set TL_LEAN_PATH): ");
        m.push_str(first_error_line(output.as_str()).as_str());
        return CertOutcome { status: CERT_LEAN_UNAVAILABLE, detail: m, bytes: 0usize };
    }
    if rc != 0i32 {
        let mut m = String::from_str("lean rejected the certificate");
        let decl = failing_decl(src, output.as_str());
        if !decl.is_empty() {
            m.push_str(" at ");
            m.push_str(decl.as_str());
        }
        m.push_str(": ");
        m.push_str(first_error_line(output.as_str()).as_str());
        return CertOutcome { status: CERT_LEAN_REJECTED, detail: m, bytes: 0usize };
    }
    for ci in 0usize..contracts.len() {
        for ti in 0usize..contracts[ci].theorems.len() {
            if !axioms_permitted(output.as_str(), contracts[ci].theorems[ti].as_str()) {
                let mut m = String::from_str("certificate theorem missing or using a forbidden axiom: ");
                m.push_str(contracts[ci].theorems[ti].as_str());
                return CertOutcome { status: CERT_LEAN_REJECTED, detail: m, bytes: 0usize };
            }
        }
    }
    CertOutcome { status: CERT_LEAN_OK, detail: String::new(), bytes: 0usize }
}

fn find_from(hay: &[u8], needle: &[u8], from: usize) -> Option<usize> {
    if needle.len() == 0usize || hay.len() < needle.len() { return Option::None; }
    let last = hay.len() - needle.len();
    for i in from..(last + 1usize) {
        let mut ok = true;
        for j in 0usize..needle.len() {
            if hay[i + j] != needle[j] {
                ok = false;
                break;
            }
        }
        if ok { return Option::Some(i); }
    }
    Option::None
}

fn first_error_line(out: &str) -> String with Alloc {
    let bs = out.as_bytes();
    let start = match find_from(bs, "error".as_bytes(), 0usize) {
        Option::Some(i) => i,
        Option::None => 0usize,
    };
    let mut line = String::new();
    for i in start..bs.len() {
        if bs[i] == b'\n' || i - start >= 160usize { break; }
        if bs[i] >= 32u8 && bs[i] < 127u8 { line.push(bs[i] as char); }
    }
    line
}

/// Name of the certificate declaration containing the first `file.lean:<line>:` error position.
fn failing_decl(src: &str, out: &str) -> String with Alloc {
    let ob = out.as_bytes();
    let Option::Some(at) = find_from(ob, ".lean:".as_bytes(), 0usize) else { return String::new(); };
    let mut line: usize = 0usize;
    let mut i = at + 6usize;
    while i < ob.len() && ob[i] >= b'0' && ob[i] <= b'9' && line < 10_000_000usize
        decreases ob.len() - i
    {
        line = line * 10usize + ((ob[i] - b'0') as usize);
        i += 1usize;
    }
    let sb = src.as_bytes();
    let mut name = String::new();
    let mut cur: usize = 1usize;
    let mut j: usize = 0usize;
    while j < sb.len() && cur <= line
        decreases sb.len() - j
    {
        let mut k = 0usize;
        for pi in 0usize..2usize {
            let kw = if pi == 0usize { "theorem ".as_bytes() } else { "def ".as_bytes() };
            if k == 0usize && find_prefix(sb, j, kw) { k = j + kw.len(); }
        }
        if k != 0usize {
            name = String::new();
            while k < sb.len() && sb[k] != b' ' && sb[k] != b'\n' && sb[k] != b':'
                decreases sb.len() - k
            {
                name.push(sb[k] as char);
                k += 1usize;
            }
        }
        while j < sb.len() && sb[j] != b'\n' decreases sb.len() - j { j += 1usize; }
        j += 1usize;
        cur += 1usize;
    }
    name
}

fn find_prefix(hay: &[u8], at: usize, needle: &[u8]) -> bool {
    if needle.len() > hay.len() || at > hay.len() - needle.len() { return false; }
    for j in 0usize..needle.len() {
        if hay[at + j] != needle[j] { return false; }
    }
    true
}

/// Requires `#print axioms <name>` output listing only `propext` and `Quot.sound` (or none).
fn axioms_permitted(out: &str, name: &str) -> bool with Alloc {
    let bs = out.as_bytes();
    let mut tag = String::from_str("'");
    tag.push_str(name);
    tag.push_str("' ");
    let Option::Some(at) = find_from(bs, tag.as_str().as_bytes(), 0usize) else { return false; };
    let mut i = at + tag.as_str().as_bytes().len();
    let none = "does not depend on any axioms".as_bytes();
    if find_from(bs, none, i) == Option::Some(i) { return true; }
    let dep = "depends on axioms: [".as_bytes();
    if find_from(bs, dep, i) != Option::Some(i) { return false; }
    i += dep.len();
    let mut word = String::new();
    while i < bs.len()
        decreases bs.len() - i
    {
        let c = bs[i];
        i += 1usize;
        if c == b',' || c == b']' {
            if !(word.as_str() == "propext" || word.as_str() == "Quot.sound") { return false; }
            word = String::new();
            if c == b']' { return true; }
        } else if c != b' ' && c != b'\n' && c != b'\r' && c != b'\t' {
            word.push(c as char);
        }
    }
    false
}
