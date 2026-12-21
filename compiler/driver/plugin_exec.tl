//! Generic dynamic external pass runner for `[pipeline] mir` and `[pipeline] post_ra`
//! (`compiler/driver/plugin_exec.tl`).
//!
//! Zero hardcoded pass names, zero explicit lifetimes, and all worker artifacts under
//! `build/pass_cache`: compiles userland pass crates via `a64_lower::compile_entry_to_a64_macho`,
//! links a native worker against `tl_rt_posix.c`, executes it over `plugin_wire` binary I/O,
//! verifies MIR `SimWitness`es, and enforces `on_uncertified` + `[ratchets] dropped_passes`.

use crate::a64_lower::compile_entry_to_a64_macho;
use crate::checker_names::checker_names;
use crate::workspace::{LoadedWorkspace, path_dirname, path_join, path_normalize};
use compiler::obj::macho::ExtraSection;
use compiler::passes::plugin_wire::{
    FunFrameLayout, StdMirD, decode_extra_sections, decode_mir_results, encode_frame_layouts,
    encode_mir_batch, verify_mir_sim_witness,
};
use ir::dialect::{BitSet, Pt, Radix, Tree};
use ir::fun::{Block, Edge, FunArena, Inst, Opnd, Term};
use lang::bool::bool;
use lang::char::char;
use lang::drop::Drop;
use lang::int::{i32, u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use lang::world::World;
use machine::mir::dialect::{MirFunSpecX, MirRegTyX, MirValX};
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::os::fs;

const PASS_CACHE_DIR: &str = "build/pass_cache";

// ---- POSIX Child Process Execution (`__tl_rt_exec` -> `tl_a64_rt_exec`) -----------------------------

ghost fn ffi_rt_exec_answer(_argv_nul: *const u8, _argc: usize) -> (rc: i32) { 0i32 }

#[ffi("__tl_rt_exec", satisfied_by = ffi_rt_exec_answer)]
fn ffi_rt_exec(argv_nul: *const u8, argc: usize) -> (rc: i32) with World;

/// Executes child process `args[0]` with `args[1..]` via `tl_a64_rt_exec`.
pub fn run_exec_args(args: &[String]) -> Result<i32, String> with World + Alloc {
    if args.len() == 0usize {
        return Result::Err(String::from_str("run_exec_args: empty argv"));
    }
    let mut total: usize = 0usize;
    for i in 0usize..args.len() { total += args[i].len() + 1usize; }
    let mut buf: Vec<u8> = Vec::with_capacity(total);
    for i in 0usize..args.len() {
        let bs = args[i].as_bytes();
        for j in 0usize..bs.len() {
            if bs[j] == 0u8 { return Result::Err(String::from_str("run_exec_args: NUL byte in arg")); }
            buf.push(bs[j]);
        }
        buf.push(0u8);
    }
    let rc = ffi_rt_exec(buf.as_ptr(), args.len());
    if rc >= 0i32 { Result::Ok(rc) } else { Result::Err(String::from_str("run_exec_args: spawn/wait failed")) }
}

// ---- Generic Pass Path, Hashing, & Runtime Discovery Helpers ----------------------------------------

fn str_starts_with(s: &str, pfx: &str) -> bool {
    let sb = s.as_bytes();
    let pb = pfx.as_bytes();
    if sb.len() < pb.len() { return false; }
    for i in 0usize..pb.len() { if sb[i] != pb[i] { return false; } }
    true
}

fn slice_utf8(bs: &[u8], lo: usize, hi: usize) -> String with Alloc {
    if lo >= hi || hi > bs.len() { return String::new(); }
    let mut v: Vec<u8> = Vec::with_capacity(hi - lo);
    v.extend_from_slice(bs.sub_slice(lo, hi));
    match String::from_utf8(v) { Result::Ok(s) => s, Result::Err(_) => String::new() }
}

fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() { return false; }
    for i in 0usize..a.len() { if a[i] != b[i] { return false; } }
    true
}

/// Returns `true` iff `pass_path` names an external userland pass (not `compiler::` / `machine::`).
pub fn is_external_pass_path(pass_path: &str) -> bool {
    !pass_path.is_empty() && !str_starts_with(pass_path, "compiler::") && !str_starts_with(pass_path, "machine::")
}

fn find_rt_posix_c(manifest_path: &str) -> Option<String> with World + Alloc + div {
    let mdir = path_dirname(path_normalize(manifest_path).as_str());
    let mut cands: Vec<String> = Vec::with_capacity(6usize);
    cands.push(String::from_str("std/os/rt/tl_rt_posix.c"));
    cands.push(String::from_str("std/os/rt/tl_rt_posix.c"));
    cands.push(path_normalize(path_join(mdir.as_str(), "../std/os/rt/tl_rt_posix.c").as_str()));
    cands.push(path_normalize(path_join(mdir.as_str(), "../../std/os/rt/tl_rt_posix.c").as_str()));
    cands.push(path_normalize(path_join(mdir.as_str(), "../../../std/os/rt/tl_rt_posix.c").as_str()));
    cands.push(path_normalize(path_join(mdir.as_str(), "../../../../std/os/rt/tl_rt_posix.c").as_str()));
    for i in 0usize..cands.len() {
        if let Result::Ok(_) = fs::read(cands[i].as_str()) { return Option::Some(cands[i].clone()); }
    }
    Option::None
}

fn find_compiler_dir(manifest_path: &str) -> Option<String> with World + Alloc + div {
    let mdir = path_dirname(path_normalize(manifest_path).as_str());
    let mut cands: Vec<String> = Vec::with_capacity(6usize);
    cands.push(String::from_str("compiler"));
    cands.push(String::from_str("compiler"));
    cands.push(path_normalize(path_join(mdir.as_str(), "../compiler").as_str()));
    cands.push(path_normalize(path_join(mdir.as_str(), "../../compiler").as_str()));
    cands.push(path_normalize(path_join(mdir.as_str(), "../../../compiler").as_str()));
    cands.push(path_normalize(path_join(mdir.as_str(), "../../../../compiler").as_str()));
    for i in 0usize..cands.len() {
        let toml = path_join(cands[i].as_str(), "tl.toml");
        if let Result::Ok(_) = fs::read(toml.as_str()) { return Option::Some(cands[i].clone()); }
    }
    Option::None
}

fn fnv1a_hex16(s: &str) -> String with Alloc {
    let bs = s.as_bytes();
    let mut h: u64 = 0xcbf2_9ce4_8422_2325u64;
    for i in 0usize..bs.len() {
        h = (h ^ (bs[i] as u64)).wrapping_mul(0x0000_0100_0000_01b3u64);
    }
    let hex = b"0123456789abcdef";
    let mut out = String::with_capacity(16usize);
    for nib in 0usize..16usize {
        let shift: u32 = u32::truncate((15usize - nib) * 4usize);
        out.push(hex[((h >> shift) & 0xfu64) as usize] as char);
    }
    out
}

/// Normalizes `pass_path` for `use <path>;` inside the external worker module (`__tl_pass_w`).
fn pass_path_for_use(pass_path: &str, root_pkg: &str) -> String with Alloc {
    if str_starts_with(pass_path, "crate::") && !root_pkg.is_empty() {
        let bs = pass_path.as_bytes();
        let tail = slice_utf8(bs, 7usize, bs.len());
        let mut out = String::with_capacity(root_pkg.len() + 2usize + tail.len());
        out.push_str(root_pkg);
        out.push_str("::");
        out.push_str(tail.as_str());
        return out;
    }
    String::from_str(pass_path)
}

fn pass_short_ident(pass_path: &str) -> String with Alloc {
    let bs = pass_path.as_bytes();
    let mut last_after: usize = 0usize;
    let mut i: usize = 0usize;
    while i + 1usize < bs.len() decreases bs.len() - i {
        if bs[i] == b':' && bs[i + 1usize] == b':' { last_after = i + 2usize; i += 2usize; } else { i += 1usize; }
    }
    slice_utf8(bs, last_after, bs.len())
}

fn cache_file(prefix: &str, tag: &str, ext: &str) -> String with Alloc {
    let mut out = String::with_capacity(PASS_CACHE_DIR.len() + prefix.len() + tag.len() + ext.len() + 2usize);
    out.push_str(PASS_CACHE_DIR);
    out.push('/');
    out.push_str(prefix);
    out.push_str(tag);
    out.push_str(ext);
    out
}

fn rel_from_depth4(p: &str) -> String with Alloc {
    let bs = p.as_bytes();
    if bs.len() > 0usize && bs[0usize] == b'/' { return String::from_str(p); }
    if p == "." || p.is_empty() { return String::from_str("../../../.."); }
    let mut out = String::with_capacity(12usize + p.len());
    out.push_str("../../../../");
    out.push_str(p);
    out
}

fn build_wrapper_manifest(manifest_path: &str, root_pkg: &str, tag: &str) -> Result<String, String> with World + Alloc + div {
    let Option::Some(comp_dir) = find_compiler_dir(manifest_path) else {
        return Result::Err(String::from_str("plugin_exec: unable to locate compiler/tl.toml"));
    };
    let wdir = cache_file("w_", tag, "");
    if let Result::Err(_) = fs::create_dir_all(wdir.as_str()) {
        return Result::Err(String::from_str("plugin_exec: failed to create worker manifest dir"));
    }
    let stub_path = path_join(wdir.as_str(), "stub.tl");
    if let Result::Err(_) = fs::write(stub_path.as_str(), b"//! Pass worker wrapper stub.\n") {
        return Result::Err(String::from_str("plugin_exec: failed to write worker stub.tl"));
    }
    let root_dir = path_dirname(path_normalize(manifest_path).as_str());
    let comp_rel = rel_from_depth4(comp_dir.as_str());
    let root_rel = rel_from_depth4(root_dir.as_str());
    let pkg_key = if root_pkg.is_empty() { "target_crate" } else { root_pkg };

    let mut toml = String::from_str("[package]\nname = \"__tl_pass_wrap\"\nversion = \"0.1.0\"\nkind = \"lib\"\nentry = \"stub.tl\"\n\n[dependencies]\ncompiler = { path = \"");
    toml.push_str(comp_rel.as_str());
    toml.push_str("\" }\n");
    if pkg_key != "compiler" {
        toml.push_str(pkg_key);
        toml.push_str(" = { path = \"");
        toml.push_str(root_rel.as_str());
        toml.push_str("\" }\n");
    }
    let toml_path = path_join(wdir.as_str(), "tl.toml");
    if let Result::Err(_) = fs::write(toml_path.as_str(), toml.as_bytes()) {
        return Result::Err(String::from_str("plugin_exec: failed to write wrapper tl.toml"));
    }
    Result::Ok(toml_path)
}

fn compile_and_link_worker(
    manifest_path: &str,
    root_pkg: &str,
    has_compiler_dep: bool,
    tag: &str,
    worker_tl: &str,
    worker_o: &str,
    worker_bin: &str,
    rt_posix_c: &str,
) -> Result<(), String> with World + Alloc + div {
    let compile_res = if has_compiler_dep {
        compile_entry_to_a64_macho(manifest_path, "__tl_pass_w", worker_tl, "__tl_pass_w::tl_main", "tl_main", Option::Some(checker_names(manifest_path)?))
    } else {
        let wrap = build_wrapper_manifest(manifest_path, root_pkg, tag)?;
        compile_entry_to_a64_macho(wrap.as_str(), "__tl_pass_w", worker_tl, "__tl_pass_w::tl_main", "tl_main", Option::Some(checker_names(wrap.as_str())?))
    };
    let obj_out = match compile_res {
        Result::Ok(o) => o,
        Result::Err(err) => {
            if !has_compiler_dep { return Result::Err(err); }
            let wrap = build_wrapper_manifest(manifest_path, root_pkg, tag)?;
            match compile_entry_to_a64_macho(wrap.as_str(), "__tl_pass_w", worker_tl, "__tl_pass_w::tl_main", "tl_main", Option::Some(checker_names(wrap.as_str())?)) {
                Result::Ok(o2) => o2,
                Result::Err(_) => return Result::Err(err),
            }
        }
    };
    if let Result::Err(_) = fs::write(worker_o, obj_out.obj_bytes.as_slice()) {
        return Result::Err(String::from_str("plugin_exec: failed to write worker .o"));
    }
    let mut link_args: Vec<String> = Vec::with_capacity(7usize);
    link_args.push(String::from_str("clang"));
    link_args.push(String::from_str("-std=c99"));
    link_args.push(String::from_str("-O1"));
    link_args.push(String::from_str(worker_o));
    link_args.push(String::from_str(rt_posix_c));
    link_args.push(String::from_str("-o"));
    link_args.push(String::from_str(worker_bin));
    let rc = run_exec_args(link_args.as_slice())?;
    if rc != 0i32 { return Result::Err(String::from_str("plugin_exec: clang failed to link worker")); }
    Result::Ok(())
}

// ---- Concrete `FunArena<StdMirD>` Cloner ------------------------------------------------------------

fn clone_mir_val(v: &MirValX) -> MirValX with Alloc {
    match v {
        MirValX::Unit => MirValX::Unit,
        MirValX::Bool(b) => MirValX::Bool(*b),
        MirValX::Word64(w, n) => MirValX::Word64(*w, *n),
        MirValX::Ptr(p) => MirValX::Ptr(*p),
        MirValX::Fn(fid) => MirValX::Fn(*fid),
        MirValX::Agg(d, _) => MirValX::Agg(*d, Vec::new()),
        MirValX::Arr(_) => MirValX::Arr(Vec::new()),
        MirValX::Slice(p, l, _) => MirValX::Slice(*p, *l, Vec::new()),
        MirValX::TokRef(_) => MirValX::Unit,
    }
}

fn clone_opnd(o: &Opnd<StdMirD>) -> Opnd<StdMirD> with Alloc {
    match o { Opnd::Param(k) => Opnd::Param(*k), Opnd::Res(k) => Opnd::Res(*k), Opnd::Lit(v) => Opnd::Lit(clone_mir_val(v)) }
}

fn clone_opnds(args: &[Opnd<StdMirD>]) -> Vec<Opnd<StdMirD>> with Alloc {
    let mut out: Vec<Opnd<StdMirD>> = Vec::with_capacity(args.len());
    for i in 0usize..args.len() { out.push(clone_opnd(&args[i])); }
    out
}

fn clone_edge(e: &Edge<StdMirD>) -> Edge<StdMirD> with Alloc { Edge { to: e.to, args: clone_opnds(e.args.as_slice()) } }

fn clone_inst(inst: &Inst<StdMirD>) -> Inst<StdMirD> with Alloc {
    match inst {
        Inst::Op(op, args) => Inst::Op(*op, clone_opnds(args.as_slice())),
        Inst::Call(c, args) => Inst::Call(*c, clone_opnds(args.as_slice())),
        Inst::CallInd(t, args) => Inst::CallInd(clone_opnd(t), clone_opnds(args.as_slice())),
    }
}

fn clone_term(term: &Term<StdMirD>) -> Term<StdMirD> with Alloc {
    match term {
        Term::Jump(e) => Term::Jump(clone_edge(e)),
        Term::Branch(c, t, f) => Term::Branch(clone_opnd(c), clone_edge(t), clone_edge(f)),
        Term::Switch(s, cases, def) => {
            let cs = cases.as_slice();
            let mut ncs: Tree<u64, Edge<StdMirD>> = Tree::new();
            for i in 0usize..cs.len() { let _ = ncs.insert(cs[i].0, clone_edge(&cs[i].1)); }
            Term::Switch(clone_opnd(s), ncs, clone_edge(def))
        }
        Term::TailCall(c, args) => Term::TailCall(*c, clone_opnds(args.as_slice())),
        Term::Return(args) => Term::Return(clone_opnds(args.as_slice())),
        Term::Trap(tc) => Term::Trap(*tc),
    }
}

fn clone_mir_fun(f: &FunArena<StdMirD>) -> FunArena<StdMirD> with Alloc {
    let blks = f.blocks.as_slice();
    let mut blocks: Tree<u32, Block<StdMirD>> = Tree::new();
    for bi in 0usize..blks.len() {
        let blk = &blks[bi].1;
        let mut params: Vec<MirRegTyX> = Vec::with_capacity(blk.params.len());
        for pi in 0usize..blk.params.len() { params.push(blk.params[pi]); }
        let mut body: Vec<(Inst<StdMirD>, Vec<MirRegTyX>)> = Vec::with_capacity(blk.body.len());
        for ai in 0usize..blk.body.len() {
            let ot = blk.body[ai].1.as_slice();
            let mut out_tys: Vec<MirRegTyX> = Vec::with_capacity(ot.len());
            for ti in 0usize..ot.len() { out_tys.push(ot[ti]); }
            body.push((clone_inst(&blk.body[ai].0), out_tys));
        }
        let _ = blocks.insert(blks[bi].0, Block { params, body, term: clone_term(&blk.term) });
    }
    let sts = f.sites.as_slice();
    let mut sites: Tree<u32, Pt> = Tree::new();
    for si in 0usize..sts.len() { let _ = sites.insert(sts[si].0, sts[si].1); }
    let rtys = f.spec.reg_tys.as_slice();
    let mut rty_v: Vec<MirRegTyX> = Vec::with_capacity(rtys.len());
    for ri in 0usize..rtys.len() { rty_v.push(rtys[ri]); }
    FunArena {
        arity: f.arity, blocks, entry: f.entry, sites,
        spec: MirFunSpecX {
            arity: f.spec.arity, ret_arity: f.spec.ret_arity, reg_tys: Radix::from_vec(rty_v),
            pre_clauses: Vec::new(), footprint: BitSet::empty(), stack_bytes: f.spec.stack_bytes,
        },
    }
}

// ---- Worker Source Synthesis ------------------------------------------------------------------------

fn push_worker_common(src: &mut String) with Alloc {
    src.push_str("use lang::int::{isize, u8, usize};\nuse lang::iter::Iterator;\nuse lang::option::Option;\nuse lang::result::Result;\nuse lang::world::World;\nuse std::alloc::alloc::Alloc;\nuse std::alloc::string::String;\nuse std::alloc::vec::Vec;\nuse std::os::env;\nuse std::os::fs;\n\n");
    src.push_str("fn collect_args() -> Result<Vec<String>, u8> with World + Alloc {\n");
    src.push_str("    let mut it = env::args(); let n = it.len(); let lim: usize = isize::MAX.cast_unsigned();\n");
    src.push_str("    let mut out: Vec<String> = Vec::with_capacity(n);\n");
    src.push_str("    for _i in 0usize..n {\n");
    src.push_str("        match it.next() {\n");
    src.push_str("            Option::None => break,\n");
    src.push_str("            Option::Some(raw) => {\n");
    src.push_str("                if raw.len() > lim { return Result::Err(2u8); }\n");
    src.push_str("                let mut bs: Vec<u8> = Vec::with_capacity(raw.len()); bs.extend_from_slice(raw);\n");
    src.push_str("                match String::from_utf8(bs) { Result::Ok(s) => out.push(s), Result::Err(_) => return Result::Err(2u8) }\n");
    src.push_str("            }\n        }\n    }\n    Result::Ok(out)\n}\n\n");
}

fn synth_mir_worker_src(use_path: &str, short_ident: &str) -> String with Alloc {
    let mut src = String::from_str("use ");
    src.push_str(use_path);
    src.push_str(";\nuse compiler::passes::plugin_wire::{StdMirD, decode_mir_batch, encode_mir_results};\n");
    src.push_str("use ir::fun::FunArena;\nuse ir::pass::{Diag, Pass, PassErr};\nuse ir::prog::MachIfaces;\nuse ir::witness::SimWitness;\nuse std::effect::Steps;\n");
    push_worker_common(&mut src);
    src.push_str("pub fn tl_main() -> u8 with World + Alloc + div + trap {\n");
    src.push_str("    let args = match collect_args() { Result::Ok(a) => a, Result::Err(c) => return c };\n");
    src.push_str("    if args.len() < 3usize { return 2u8; }\n");
    src.push_str("    let in_bytes = match fs::read(args[1usize].as_str()) { Result::Ok(b) => b, Result::Err(_) => return 3u8 };\n");
    src.push_str("    let funs = match decode_mir_batch(in_bytes.as_slice()) { Result::Ok(fs) => fs, Result::Err(_) => return 4u8 };\n");
    src.push_str("    let pass = ");
    src.push_str(short_ident);
    src.push_str(";\n    let ifaces = MachIfaces::new();\n");
    src.push_str("    let mut results: Vec<Result<(FunArena<StdMirD>, SimWitness), PassErr>> = Vec::with_capacity(funs.len());\n");
    src.push_str("    for i in 0usize..funs.len() {\n");
    src.push_str("        let r = handle { handle { pass.run(&funs[i], &ifaces) } with { Steps::tick(_n) => { resume } } } with { Diag::report(_d) => { resume } };\n");
    src.push_str("        results.push(r);\n    }\n");
    src.push_str("    let out_bytes = encode_mir_results(results.as_slice());\n");
    src.push_str("    match fs::write(args[2usize].as_str(), out_bytes.as_slice()) { Result::Ok(()) => 0u8, Result::Err(_) => 5u8 }\n}\n");
    src
}

fn synth_post_ra_worker_src(use_path: &str, short_ident: &str) -> String with Alloc {
    let mut src = String::from_str("use ");
    src.push_str(use_path);
    src.push_str(";\nuse compiler::passes::plugin_wire::{PostRaPass, decode_frame_layouts, encode_extra_sections};\n");
    push_worker_common(&mut src);
    src.push_str("pub fn tl_main() -> u8 with World + Alloc + div {\n");
    src.push_str("    let args = match collect_args() { Result::Ok(a) => a, Result::Err(c) => return c };\n");
    src.push_str("    if args.len() < 3usize { return 2u8; }\n");
    src.push_str("    let in_bytes = match fs::read(args[1usize].as_str()) { Result::Ok(b) => b, Result::Err(_) => return 3u8 };\n");
    src.push_str("    let layouts = match decode_frame_layouts(in_bytes.as_slice()) { Result::Ok(ls) => ls, Result::Err(_) => return 4u8 };\n");
    src.push_str("    let pass = ");
    src.push_str(short_ident);
    src.push_str(";\n    let secs = match pass.run_post_ra(layouts.as_slice()) { Result::Ok(xs) => xs, Result::Err(_) => return 6u8 };\n");
    src.push_str("    let out_bytes = encode_extra_sections(secs.as_slice());\n");
    src.push_str("    match fs::write(args[2usize].as_str(), out_bytes.as_slice()) { Result::Ok(()) => 0u8, Result::Err(_) => 5u8 }\n}\n");
    src
}

// ---- Dynamic External `[pipeline] mir` Pass Runner --------------------------------------------------

/// Output of executing all external userland `[pipeline] mir` passes on a crate's MIR arenas.
pub struct ExternalMirRunResult {
    pub outputs: Vec<(String, FunArena<StdMirD>)>,
    pub passes_executed: usize,
    pub rewrites_applied: usize,
    pub dropped_passes: u64,
}

impl Drop for ExternalMirRunResult {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ExternalMirRunResult { outputs, passes_executed: _, rewrites_applied: _, dropped_passes: _ } = self;
        let _ = outputs;
    }
}

fn ws_has_compiler_crate(ws: &LoadedWorkspace) -> bool {
    for i in 0usize..ws.crates.len() {
        let c = &ws.crates[i];
        if c.name.as_str() == "compiler" { return true; }
        for a in 0usize..c.aliases.len() { if c.aliases[a].as_str() == "compiler" { return true; } }
    }
    false
}

/// Executes external `[pipeline] mir` passes, verifies `SimWitness`es, and enforces `on_uncertified`
/// + `[ratchets] dropped_passes`.
pub fn run_external_mir_passes(
    manifest_path: &str,
    ws: &LoadedWorkspace,
    mir_inputs: &[(String, FunArena<StdMirD>)],
) -> Result<ExternalMirRunResult, String> with World + Alloc + div + trap {
    let mut ext_passes: Vec<String> = Vec::new();
    for i in 0usize..ws.root_manifest.pipeline.mir.len() {
        let p = ws.root_manifest.pipeline.mir[i].as_str();
        if is_external_pass_path(p) { ext_passes.push(String::from_str(p)); }
    }
    if ext_passes.is_empty() || mir_inputs.is_empty() {
        let mut outs: Vec<(String, FunArena<StdMirD>)> = Vec::with_capacity(mir_inputs.len());
        for i in 0usize..mir_inputs.len() { outs.push((mir_inputs[i].0.clone(), clone_mir_fun(&mir_inputs[i].1))); }
        return Result::Ok(ExternalMirRunResult { outputs: outs, passes_executed: 0usize, rewrites_applied: 0usize, dropped_passes: 0u64 });
    }

    if let Result::Err(_) = fs::create_dir_all(PASS_CACHE_DIR) {
        return Result::Err(String::from_str("plugin_exec: failed to create build/pass_cache"));
    }
    let Option::Some(rt_posix_c) = find_rt_posix_c(manifest_path) else {
        return Result::Err(String::from_str("plugin_exec: unable to locate tl_rt_posix.c"));
    };

    let root_pkg = ws.root_manifest.package.name.as_str();
    let has_comp = ws_has_compiler_crate(ws);
    let drop_policy = match &ws.root_manifest.pipeline.on_uncertified {
        Option::Some(pol) => pol.as_str() == "drop-pass",
        Option::None => false,
    };

    let mut cur_funs: Vec<FunArena<StdMirD>> = Vec::with_capacity(mir_inputs.len());
    for i in 0usize..mir_inputs.len() { cur_funs.push(clone_mir_fun(&mir_inputs[i].1)); }
    let mut passes_executed: usize = 0usize;
    let mut rewrites_applied: usize = 0usize;
    let mut dropped_passes: u64 = 0u64;

    for pi in 0usize..ext_passes.len() {
        let pass_path = ext_passes[pi].as_str();
        let mut key = String::with_capacity(manifest_path.len() + 1usize + pass_path.len());
        key.push_str(manifest_path); key.push('|'); key.push_str(pass_path);
        let tag = fnv1a_hex16(key.as_str());

        let in_bin = cache_file("mir_in_", tag.as_str(), ".bin");
        let out_bin = cache_file("mir_out_", tag.as_str(), ".bin");
        let worker_tl = cache_file("mir_w_", tag.as_str(), ".tl");
        let worker_o = cache_file("mir_w_", tag.as_str(), ".o");
        let worker_bin = cache_file("mir_w_", tag.as_str(), ".bin");

        let in_bytes = encode_mir_batch(cur_funs.as_slice());
        if let Result::Err(_) = fs::write(in_bin.as_str(), in_bytes.as_slice()) {
            return Result::Err(String::from_str("plugin_exec: failed to write MIR input batch"));
        }
        let use_path = pass_path_for_use(pass_path, root_pkg);
        let short_id = pass_short_ident(pass_path);
        let wsrc = synth_mir_worker_src(use_path.as_str(), short_id.as_str());
        if let Result::Err(_) = fs::write(worker_tl.as_str(), wsrc.as_bytes()) {
            return Result::Err(String::from_str("plugin_exec: failed to write MIR worker source"));
        }
        compile_and_link_worker(
            manifest_path, root_pkg, has_comp, tag.as_str(),
            worker_tl.as_str(), worker_o.as_str(), worker_bin.as_str(), rt_posix_c.as_str(),
        )?;

        let mut run_args: Vec<String> = Vec::with_capacity(3usize);
        run_args.push(worker_bin); run_args.push(in_bin); run_args.push(out_bin.clone());

        let mut pass_failed = false;
        let mut fail_reason = String::new();
        let mut next_funs: Vec<FunArena<StdMirD>> = Vec::with_capacity(cur_funs.len());

        match run_exec_args(run_args.as_slice()) {
            Result::Ok(0i32) => match fs::read(out_bin.as_str()) {
                Result::Ok(out_bytes) => match decode_mir_results(out_bytes.as_slice()) {
                    Result::Ok(results) => {
                        if results.len() != cur_funs.len() {
                            pass_failed = true;
                            fail_reason = String::from_str("MIR pass result count mismatch");
                        } else {
                            for fi in 0usize..results.len() {
                                match &results[fi] {
                                    Result::Ok(pair) => match verify_mir_sim_witness(&cur_funs[fi], &pair.0, &pair.1) {
                                        Result::Ok(()) => next_funs.push(clone_mir_fun(&pair.0)),
                                        Result::Err(verr) => {
                                            pass_failed = true;
                                            if fail_reason.is_empty() { fail_reason = verr; }
                                        }
                                    },
                                    Result::Err(perr) => {
                                        pass_failed = true;
                                        if fail_reason.is_empty() { fail_reason = perr.diag.message.clone(); }
                                    }
                                }
                            }
                        }
                    }
                    Result::Err(derr) => { pass_failed = true; fail_reason = derr; }
                },
                Result::Err(_) => { pass_failed = true; fail_reason = String::from_str("failed to read MIR output"); }
            },
            Result::Ok(_) => { pass_failed = true; fail_reason = String::from_str("MIR pass worker exited non-zero"); }
            Result::Err(eerr) => { pass_failed = true; fail_reason = eerr; }
        }

        if pass_failed {
            if drop_policy {
                dropped_passes += 1u64;
            } else {
                let mut msg = String::from_str("external MIR pass refused or failed SimWitness verification: ");
                msg.push_str(pass_path);
                if !fail_reason.is_empty() { msg.push_str(" ("); msg.push_str(fail_reason.as_str()); msg.push(')'); }
                return Result::Err(msg);
            }
        } else {
            for fi in 0usize..cur_funs.len() {
                let a_bs = encode_mir_batch(cur_funs.as_slice().sub_slice(fi, fi + 1usize));
                let b_bs = encode_mir_batch(next_funs.as_slice().sub_slice(fi, fi + 1usize));
                if !bytes_eq(a_bs.as_slice(), b_bs.as_slice()) { rewrites_applied += 1usize; }
            }
            cur_funs = next_funs;
            passes_executed += 1usize;
        }
    }

    if let Option::Some(max_drops) = ws.root_manifest.ratchets.dropped_passes {
        if dropped_passes > max_drops {
            return Result::Err(String::from_str("dropped-pass-ratchet: dropped_passes exceeded [ratchets] dropped_passes limit"));
        }
    }

    let mut rev: Vec<FunArena<StdMirD>> = Vec::with_capacity(cur_funs.len());
    while let Option::Some(f) = cur_funs.pop() { rev.push(f); }
    let mut outputs: Vec<(String, FunArena<StdMirD>)> = Vec::with_capacity(mir_inputs.len());
    for i in 0usize..mir_inputs.len() {
        if let Option::Some(f) = rev.pop() { outputs.push((mir_inputs[i].0.clone(), f)); }
    }
    Result::Ok(ExternalMirRunResult { outputs, passes_executed, rewrites_applied, dropped_passes })
}

// ---- Dynamic External `[pipeline] post_ra` Pass Runner ----------------------------------------------

/// Executes external `[pipeline] post_ra` passes over `layouts` and returns all emitted `ExtraSection`s.
pub fn run_external_post_ra_passes(
    manifest_path: &str,
    root_pkg: &str,
    post_ra_passes: &[String],
    layouts: &[FunFrameLayout],
) -> Result<Vec<ExtraSection>, String> with World + Alloc + div {
    let mut ext_passes: Vec<String> = Vec::new();
    for i in 0usize..post_ra_passes.len() {
        let p = post_ra_passes[i].as_str();
        if is_external_pass_path(p) { ext_passes.push(String::from_str(p)); }
    }
    if ext_passes.is_empty() { return Result::Ok(Vec::new()); }

    if let Result::Err(_) = fs::create_dir_all(PASS_CACHE_DIR) {
        return Result::Err(String::from_str("plugin_exec: failed to create build/pass_cache"));
    }
    let Option::Some(rt_posix_c) = find_rt_posix_c(manifest_path) else {
        return Result::Err(String::from_str("plugin_exec: unable to locate tl_rt_posix.c"));
    };

    let in_bytes = encode_frame_layouts(layouts);
    let mut all_secs: Vec<ExtraSection> = Vec::new();

    for pi in 0usize..ext_passes.len() {
        let pass_path = ext_passes[pi].as_str();
        let mut key = String::with_capacity(manifest_path.len() + 9usize + pass_path.len());
        key.push_str(manifest_path); key.push_str("|post_ra|"); key.push_str(pass_path);
        let tag = fnv1a_hex16(key.as_str());

        let in_bin = cache_file("postra_in_", tag.as_str(), ".bin");
        let out_bin = cache_file("postra_out_", tag.as_str(), ".bin");
        let worker_tl = cache_file("postra_w_", tag.as_str(), ".tl");
        let worker_o = cache_file("postra_w_", tag.as_str(), ".o");
        let worker_bin = cache_file("postra_w_", tag.as_str(), ".bin");

        if let Result::Err(_) = fs::write(in_bin.as_str(), in_bytes.as_slice()) {
            return Result::Err(String::from_str("plugin_exec: failed to write post_ra input layouts"));
        }
        let use_path = pass_path_for_use(pass_path, root_pkg);
        let short_id = pass_short_ident(pass_path);
        let wsrc = synth_post_ra_worker_src(use_path.as_str(), short_id.as_str());
        if let Result::Err(_) = fs::write(worker_tl.as_str(), wsrc.as_bytes()) {
            return Result::Err(String::from_str("plugin_exec: failed to write post_ra worker source"));
        }
        compile_and_link_worker(
            manifest_path, root_pkg, true, tag.as_str(),
            worker_tl.as_str(), worker_o.as_str(), worker_bin.as_str(), rt_posix_c.as_str(),
        )?;

        let mut run_args: Vec<String> = Vec::with_capacity(3usize);
        run_args.push(worker_bin); run_args.push(in_bin); run_args.push(out_bin.clone());

        let rc = run_exec_args(run_args.as_slice())?;
        if rc != 0i32 {
            let mut msg = String::from_str("external post_ra pass worker exited non-zero: ");
            msg.push_str(pass_path);
            return Result::Err(msg);
        }
        let out_bytes = match fs::read(out_bin.as_str()) {
            Result::Ok(b) => b,
            Result::Err(_) => return Result::Err(String::from_str("plugin_exec: failed to read post_ra output")),
        };
        let mut secs = decode_extra_sections(out_bytes.as_slice())?;
        let mut rev: Vec<ExtraSection> = Vec::with_capacity(secs.len());
        while let Option::Some(s) = secs.pop() { rev.push(s); }
        while let Option::Some(s) = rev.pop() { all_secs.push(s); }
    }
    Result::Ok(all_secs)
}
