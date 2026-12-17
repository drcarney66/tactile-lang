//! Tactile driver for (`/tmp/stage0/bin/t8_pcc`):
//! `--check`, `--leaves`, `--prove`, `--emit-ndjson`, `--emit-merged`,
//! `--emit-obj <out.o>`, `--emit-pcc <cert.lean>`, and `--no-elide-notrap`
//! (`compiler/driver/pcc_cli.tl`).
//!
//! Orchestrates 100% compiled crates end-to-end with ZERO shims:
//! `front::{lex,parse,resolve,types,loans,borrow,lower_hir,check8}`
//! -> `elab::core_build`
//! -> `model::{shape,obligations,emit}` (dominator + cone-of-influence slicing)
//! -> `driver::prove_synth` (real `tactics::crush` under live `Prover` handler + refutation)
//! -> `export::{prelude,ndjson}` (3-checker `lean4export 3.1.0` NDJSON)
//! -> `driver::a64_backend` (real `compiler/lower/{notrap,lower}` + `machine/a64/{emit,trap}`
//!    + `compiler/obj/macho` emitting raw Apple Silicon ARM64 Mach-O `.o` bytes)
//! -> `driver::pcc_emit` (emitting self-contained 4-stage Lean 4 Binary PCC certificates
//!    matching the EXACT 32-bit machine words inside `__TEXT,__text`).

use crate::a64_backend::{
    BackendCompileResult, compile_core_to_a64_macho, compile_core_to_a64_macho_with_rewrites,
    extract_crate_mir_arenas,
};
use crate::a64_lower::{
    compile_entry_to_a64_macho, compile_entry_with_layouts, pack_macho_output_with_extras,
};
use crate::accel_pins::verify_accel_ref_pins;
use crate::accel_receipts::{
    audit_owed_accel_receipts, format_owed_audit_report, record_accel_receipt_ex,
    run_external_nanoda as tlc_run_external_nanoda_replay,
};
use crate::c_lower::{compile_entry_to_c99, compile_entry_to_c_dir};
use crate::pcb_accel::{bench_accel_1000, check_pcc_artifact_fast, run_parity_14_native};
use crate::pcc_emit::emit_pcc_lean_module;
use crate::plugin_exec::{
    is_external_pass_path, run_exec_args, run_external_mir_passes, run_external_post_ra_passes,
};
use crate::precheck_driver::{precheck_file, run_precheck_ndjson_bytes};
use kernel::checker::{
    kernel_check_closed_stream, kernel_check_unit_on_env, kernel_check_unit_with_base,
    kernel_load_base,
};
use crate::prove_cli::{MODE_CHECK, MODE_LEAVES, load_base_ndjson};
use crate::prove_synth::{
    KernelFnBinding, ProveStats, collect_kernel_fn_bindings, name_to_string, push_u64_dec,
};
use crate::store_driver::{
    CachedItemProof, NdjsonDedupSplicer, StoreLookup, compute_unit_merkle_keys, digest_to_hex,
    ensure_store_dirs, splice_ndjson_dedup, store_lookup_item, store_put_item, strip_meta_line,
    write_ndjson_meta_header,
};
use crate::workspace::{
    ExportKind, ExportVis, LoadedCrate, LoadedWorkspace, is_manifest_path, load_workspace,
    parse_manifest, path_dirname, path_join, path_normalize, validate_workspace_cross_refs,
};
use crate::ws_check::{
    ws_build_crate_item_index as pcc_build_crate_item_index,
    ws_build_prelude as pcc_build_prelude,
    ws_clone_ast_file as pcc_clone_ast_file,
    ws_collect_workspace_lang_items,
    ws_count_explicit_root_files as pcc_count_explicit_root_files,
    ws_count_lines as pcc_count_lines,
    ws_flatten_use_tree as pcc_flatten_use_tree,
    ws_now_ns as pcc_now_ns,
    ws_path_seg_str as pcc_path_seg_str,
    ws_populate_resolver_from_ws as pcc_populate_resolver_from_ws,
    ws_seed_lang_items as pcc_seed_lang_items,
    ws_slice_string as pcc_slice_string,
    ws_span_ident as pcc_span_ident,
};

pub const MODE_PROVE: u8 = 2u8;
pub const MODE_FAST_CERT: u8 = 3u8;
pub const MODE_VERIFY_LEAN: u8 = 4u8;
pub const MODE_BENCH_ACCEL_1000: u8 = 5u8;
pub const MODE_PARITY_14: u8 = 6u8;
pub const MODE_PRECHECK: u8 = 7u8;

pub const KERNEL_INTERNAL: u8 = 1u8;
pub const KERNEL_LEAN: u8 = 2u8;
pub const KERNEL_NANODA: u8 = 4u8;
pub const KERNEL_NONE: u8 = 8u8;
use compiler::elab::core_build::{CoreElabOutput, elaborate_crate_to_core0, register_extern_post_from_hir};
use compiler::front::borrow::BorrowChecker;
use compiler::front::check8::{Check8Config, run_check8};
use compiler::front::hir::{HirArena, HirItemId};
use compiler::front::lex::{FileId, LexErr, LexOutput, Span, lex};
use compiler::front::loans::{ExternOwnershipMap, LoanMode, LoanSolver};
use compiler::front::lower_hir::{ExternEnsuresOut, lower_crate_to_hir, lower_imported_extern_ensures_into};
use compiler::front::parse::{
    AstArena, AstFile, AttrAst, DeclIdent, GenericParamAst, ImplMemberKind, ItemKind, ParseErr,
    Parser, PathSegKind, StructBodyAst, TypeKind, UseTree, UseTreeKind, parse_file,
};
use compiler::front::resolve::{
    BindingOrigin, CfgEnv, CrateId, DefId, DefKind, ModId, Namespace, PreludeTable, Resolution,
    ResolveMap, Resolver, ScopeEntry, TacticScope, VisScope,
};
use compiler::front::types::{TypeChecker, TypeTable, WorkspaceTypeEnv};
use compiler::model::core_safety::{prove_core_prog_safety, refute_core_prog};
use compiler::model::spec_ast::{elaborate_ast_crate, elaborate_ast_crate_spec_only};
use compiler::model::spec_elab::{SpecElabCtx, SpecElabErr};
use door::types::{DeclHash, DiagSeverity, Digest};
use export::ndjson::{ExportBudget, NdjsonExporter};
use export::prelude::{ExportMeta, ProcessPrelude};
use ir::dialect::ExternId;
use ir::pass::Diag;
use lang::bool::bool;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{isize, u8, u32, u64, usize};
use lang::iter::Iterator;
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::{Fail, Steps};
use std::os::env;
use std::os::fs::{
    create_dir_all as fs_create_dir_all, r#exists as fs_exists, read as fs_read,
    read_to_string as fs_read_to_string, remove_file as fs_remove_file, write as fs_write,
};
use std::os::io::{Fd, STDERR, STDOUT, write_all};
use std::os::time::monotonic_ns;
use std::tools::blake3::hash as blake3_hash;
use tcb::checker::precheck::PinnedBaseSpec;
use term::arena::TermArena;
use term::env::Env;
use term::names::Name;

// ---- Execution Report -------------------------------------------------------------------------------

pub struct PccReport {
    /// Exit status: `0` = pass, `1` = parse_err, `2` = check_err, `3` = refuted, `4` = codegen/export err.
    pub status: u8,
    pub verdict: String,
    pub detail: String,
    pub check_us: u64,
    pub model_us: u64,
    pub codegen_us: u64,
    pub leaves_count: usize,
    pub obligations_total: usize,
    pub laws_total: usize,
    pub thms_emitted: usize,
    pub hyps_total: usize,
    pub hyps_pruned: usize,
    pub ob_median_us: u64,
    pub ob_max_us: u64,
    pub crush_steps: u64,
    pub unit_lines: usize,
    pub merged_lines: usize,
    pub fun_count: usize,
    pub obj_bytes: usize,
    pub insns: usize,
    pub brks: usize,
    pub mir_funs_ok: usize,
    pub notrap_facts: usize,
    pub pcc_certs: usize,
    pub cert_insns: usize,
    pub pcc_bytes: usize,
    pub fn_exec: usize,
    pub fn_pure: usize,
    pub fn_notrap: usize,
    pub fn_trap: usize,
    pub fn_div: usize,
    pub fn_eff: usize,
    pub ext_ensures: usize,
    pub store_hits: usize,
    pub store_misses: usize,
    pub store_tampered: usize,
    pub fast_cert_ok: bool,
    pub fast_cert_funs: usize,
    pub fast_cert_insns: usize,
    pub fast_cert_ns: u64,
    pub fast_inst_ns: u64,
    pub fast_cm_ns: u64,
    pub fast_ma_ns: u64,
    pub fast_lay_ns: u64,
    pub formatted_line: String,
}

impl Drop for PccReport {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let PccReport {
            status: _,
            verdict,
            detail,
            check_us: _,
            model_us: _,
            codegen_us: _,
            leaves_count: _,
            obligations_total: _,
            laws_total: _,
            thms_emitted: _,
            hyps_total: _,
            hyps_pruned: _,
            ob_median_us: _,
            ob_max_us: _,
            crush_steps: _,
            unit_lines: _,
            merged_lines: _,
            fun_count: _,
            obj_bytes: _,
            insns: _,
            brks: _,
            mir_funs_ok: _,
            notrap_facts: _,
            pcc_certs: _,
            cert_insns: _,
            pcc_bytes: _,
            fn_exec: _,
            fn_pure: _,
            fn_notrap: _,
            fn_trap: _,
            fn_div: _,
            fn_eff: _,
            ext_ensures: _,
            store_hits: _,
            store_misses: _,
            store_tampered: _,
            fast_cert_ok: _,
            fast_cert_funs: _,
            fast_cert_insns: _,
            fast_cert_ns: _,
            fast_inst_ns: _,
            fast_cm_ns: _,
            fast_ma_ns: _,
            fast_lay_ns: _,
            formatted_line,
        } = self;
        let _ = (verdict, detail, formatted_line);
    }
}

// ---- Standard Prelude & Helpers ---------------------------------------------------------------------

fn pcc_median_and_max_us(times_ns: &mut Vec<u64>) -> (u64, u64) {
    let n = times_ns.len();
    if n == 0usize {
        return (0u64, 0u64);
    }
    for i in 1usize..n {
        let key = times_ns[i];
        let mut j = i;
        while j > 0usize && times_ns[j - 1usize] > key
            decreases j
        {
            let prev = times_ns[j - 1usize];
            times_ns.update(j, |v| { *v = prev; });
            j -= 1usize;
        }
        times_ns.update(j, |v| { *v = key; });
    }
    (times_ns[n / 2usize] / 1000u64, times_ns[n - 1usize] / 1000u64)
}

fn pcc_sanitize_unit_ns(path: &str) -> String with Alloc {
    let bs = path.as_bytes();
    let mut start: usize = 0usize;
    for i in 0usize..bs.len() {
        if bs[i] == 47u8 {
            start = i + 1usize;
        }
    }
    let mut end: usize = bs.len();
    if end >= 3usize && bs[end - 3usize] == 46u8 && bs[end - 2usize] == 116u8 && bs[end - 1usize] == 108u8 {
        end -= 3usize;
    }
    let mut buf: Vec<u8> = Vec::with_capacity(16usize + (end - start));
    buf.extend_from_slice(b"TactileUnit_");
    for i in start..end {
        let b = bs[i];
        let ok = (48u8 <= b && b <= 57u8) || (65u8 <= b && b <= 90u8) || (97u8 <= b && b <= 122u8) || b == 95u8;
        if ok { buf.push(b); } else { buf.push(95u8); }
    }
    match String::from_utf8(buf) {
        Result::Ok(s) => s,
        Result::Err(_) => String::from_str("TactileUnit"),
    }
}

fn format_pcc_report_line(file_path: &str, r: &PccReport) -> String with Alloc {
    let mut s = String::from_str("PCC file=");
    s.push_str(file_path);
    s.push_str(" verdict=");
    s.push_str(r.verdict.as_str());
    s.push_str(" check_us=");
    push_u64_dec(&mut s, r.check_us);
    s.push_str(" model_us=");
    push_u64_dec(&mut s, r.model_us);
    s.push_str(" codegen_us=");
    push_u64_dec(&mut s, r.codegen_us);
    s.push_str(" leaves=");
    push_u64_dec(&mut s, r.leaves_count as u64);
    s.push_str(" obs=");
    push_u64_dec(&mut s, r.obligations_total as u64);
    s.push_str(" laws=");
    push_u64_dec(&mut s, r.laws_total as u64);
    s.push_str(" thms=");
    push_u64_dec(&mut s, r.thms_emitted as u64);
    s.push_str(" ob_med_us=");
    push_u64_dec(&mut s, r.ob_median_us);
    s.push_str(" ob_max_us=");
    push_u64_dec(&mut s, r.ob_max_us);
    s.push_str(" unit_lines=");
    push_u64_dec(&mut s, r.unit_lines as u64);
    s.push_str(" merged_lines=");
    push_u64_dec(&mut s, r.merged_lines as u64);
    s.push_str(" funs=");
    push_u64_dec(&mut s, r.fun_count as u64);
    s.push_str(" obj_bytes=");
    push_u64_dec(&mut s, r.obj_bytes as u64);
    s.push_str(" insns=");
    push_u64_dec(&mut s, r.insns as u64);
    s.push_str(" brks=");
    push_u64_dec(&mut s, r.brks as u64);
    s.push_str(" mir_ok=");
    push_u64_dec(&mut s, r.mir_funs_ok as u64);
    s.push_str(" notrap_facts=");
    push_u64_dec(&mut s, r.notrap_facts as u64);
    s.push_str(" pcc_certs=");
    push_u64_dec(&mut s, r.pcc_certs as u64);
    s.push_str(" cert_funs=");
    push_u64_dec(&mut s, r.pcc_certs as u64);
    s.push('/');
    push_u64_dec(&mut s, r.fun_count as u64);
    s.push_str(" cert_insns=");
    push_u64_dec(&mut s, r.cert_insns as u64);
    s.push('/');
    push_u64_dec(&mut s, r.insns as u64);
    s.push_str(" pcc_bytes=");
    push_u64_dec(&mut s, r.pcc_bytes as u64);
    s.push_str(" fn_exec=");
    push_u64_dec(&mut s, r.fn_exec as u64);
    s.push_str(" fn_pure=");
    push_u64_dec(&mut s, r.fn_pure as u64);
    s.push_str(" fn_notrap=");
    push_u64_dec(&mut s, r.fn_notrap as u64);
    s.push_str(" fn_trap=");
    push_u64_dec(&mut s, r.fn_trap as u64);
    s.push_str(" fn_div=");
    push_u64_dec(&mut s, r.fn_div as u64);
    s.push_str(" fn_eff=");
    push_u64_dec(&mut s, r.fn_eff as u64);
    if r.ext_ensures > 0usize {
        s.push_str(" ext_ensures=");
        push_u64_dec(&mut s, r.ext_ensures as u64);
    }
    if r.store_hits > 0usize || r.store_misses > 0usize || r.store_tampered > 0usize {
        s.push_str(" store_hits=");
        push_u64_dec(&mut s, r.store_hits as u64);
        s.push_str(" store_misses=");
        push_u64_dec(&mut s, r.store_misses as u64);
        s.push_str(" store_tampered=");
        push_u64_dec(&mut s, r.store_tampered as u64);
    }
    if r.fast_cert_funs > 0usize {
        s.push_str(" fast_cert=");
        s.push_str(if r.fast_cert_ok { "OK" } else { "FAIL" });
        s.push_str(" fast_funs=");
        push_u64_dec(&mut s, r.fast_cert_funs as u64);
        s.push_str(" fast_insns=");
        push_u64_dec(&mut s, r.fast_cert_insns as u64);
        s.push_str(" fast_ns=");
        push_u64_dec(&mut s, r.fast_cert_ns);
        s.push_str(" fast_inst_ns=");
        push_u64_dec(&mut s, r.fast_inst_ns);
        s.push_str(" fast_cm_ns=");
        push_u64_dec(&mut s, r.fast_cm_ns);
        s.push_str(" fast_ma_ns=");
        push_u64_dec(&mut s, r.fast_ma_ns);
        s.push_str(" fast_lay_ns=");
        push_u64_dec(&mut s, r.fast_lay_ns);
    }
    if !r.detail.is_empty() {
        s.push_str(" detail=");
        s.push_str(r.detail.as_str());
    }
    s
}

fn empty_pcc_report(status: u8, verdict: &str, detail: String, check_us: u64, file_path: &str) -> PccReport with Alloc {
    let mut rep = PccReport {
        status,
        verdict: String::from_str(verdict),
        detail,
        check_us,
        model_us: 0u64,
        codegen_us: 0u64,
        leaves_count: 0usize,
        obligations_total: 0usize,
        laws_total: 0usize,
        thms_emitted: 0usize,
        hyps_total: 0usize,
        hyps_pruned: 0usize,
        ob_median_us: 0u64,
        ob_max_us: 0u64,
        crush_steps: 0u64,
        unit_lines: 0usize,
        merged_lines: 0usize,
        fun_count: 0usize,
        obj_bytes: 0usize,
        insns: 0usize,
        brks: 0usize,
        mir_funs_ok: 0usize,
        notrap_facts: 0usize,
        pcc_certs: 0usize,
        cert_insns: 0usize,
        pcc_bytes: 0usize,
        fn_exec: 0usize,
        fn_pure: 0usize,
        fn_notrap: 0usize,
        fn_trap: 0usize,
        fn_div: 0usize,
        fn_eff: 0usize,
        ext_ensures: 0usize,
        store_hits: 0usize,
        store_misses: 0usize,
        store_tampered: 0usize,
        fast_cert_ok: true,
        fast_cert_funs: 0usize,
        fast_cert_insns: 0usize,
        fast_cert_ns: 0u64,
        fast_inst_ns: 0u64,
        fast_cm_ns: 0u64,
        fast_ma_ns: 0u64,
        fast_lay_ns: 0u64,
        formatted_line: String::new(),
    };
    rep.formatted_line = format_pcc_report_line(file_path, &rep);
    rep
}

// ---- Legacy Entry Wrappers & Content-Addressed Spec/Unit Proof Store Helpers ------------------------

struct CachedSpecBlob {
    inducts: u32,
    defs: u32,
    laws: u32,
    helpers: u32,
    obs: u32,
    thms: u32,
    unit_bytes: Vec<u8>,
    merged_suffix: Vec<u8>,
    site_hashes: Vec<(door::types::FunId, u32, DeclHash)>,
}

fn pcc_push_u32_le(out: &mut Vec<u8>, v: u32) with Alloc {
    out.push(u8::truncate(v & 0xffu32));
    out.push(u8::truncate((v >> 8u32) & 0xffu32));
    out.push(u8::truncate((v >> 16u32) & 0xffu32));
    out.push(u8::truncate((v >> 24u32) & 0xffu32));
}

fn pcc_push_u64_le(out: &mut Vec<u8>, v: u64) with Alloc {
    pcc_push_u32_le(out, u32::truncate(v & 0xffff_ffffu64));
    pcc_push_u32_le(out, u32::truncate((v >> 32u32) & 0xffff_ffffu64));
}

fn pcc_read_u32_le(bs: &[u8], off: usize) -> u32 {
    (bs[off] as u32)
        | ((bs[off + 1usize] as u32) << 8u32)
        | ((bs[off + 2usize] as u32) << 16u32)
        | ((bs[off + 3usize] as u32) << 24u32)
}

fn pcc_read_u64_le(bs: &[u8], off: usize) -> u64 {
    (pcc_read_u32_le(bs, off) as u64) | ((pcc_read_u32_le(bs, off + 4usize) as u64) << 32u32)
}

fn pcc_compute_spec_store_key(
    kind_tag: &str,
    unit_ns: &str,
    base_digest: &Digest,
    srcs: &[String],
) -> String with Alloc {
    let mut h = std::tools::blake3::Hasher::new();
    h.update(b"tactile.spec_store.v1\0");
    h.update(kind_tag.as_bytes());
    h.update(b"\0");
    h.update(unit_ns.as_bytes());
    h.update(b"\0");
    h.update(base_digest.as_bytes());
    h.update_u64_le(srcs.len() as u64);
    for i in 0usize..srcs.len() {
        h.update_u64_le(srcs[i].len() as u64);
        h.update(srcs[i].as_bytes());
    }
    let d = h.finalize();
    digest_to_hex(&d)
}

fn pcc_spec_store_path(store_dir: &str, subdir: &str, key_hex: &str) -> String with Alloc {
    let mut p = String::from_str(store_dir);
    p.push('/');
    p.push_str(subdir);
    p.push('/');
    p.push_str(key_hex);
    p.push_str(".tls1");
    p
}

fn pcc_spec_store_save(
    store_dir: &str,
    subdir: &str,
    key_hex: &str,
    inducts: u32,
    defs: u32,
    laws: u32,
    helpers: u32,
    obs: u32,
    thms: u32,
    unit_bytes: &[u8],
    merged_suffix: &[u8],
    site_hashes: &[(door::types::FunId, u32, DeclHash)],
) with Alloc + World {
    let mut dir = String::from_str(store_dir);
    dir.push('/');
    dir.push_str(subdir);
    let _ = fs_create_dir_all(dir.as_str());
    let payload_len = 36usize + unit_bytes.len() + merged_suffix.len() + site_hashes.len() * 44usize;
    let mut payload: Vec<u8> = Vec::with_capacity(payload_len);
    pcc_push_u32_le(&mut payload, inducts);
    pcc_push_u32_le(&mut payload, defs);
    pcc_push_u32_le(&mut payload, laws);
    pcc_push_u32_le(&mut payload, helpers);
    pcc_push_u32_le(&mut payload, obs);
    pcc_push_u32_le(&mut payload, thms);
    pcc_push_u32_le(&mut payload, u32::truncate(unit_bytes.len()));
    pcc_push_u32_le(&mut payload, u32::truncate(merged_suffix.len()));
    pcc_push_u32_le(&mut payload, u32::truncate(site_hashes.len()));
    payload.extend_from_slice(unit_bytes);
    payload.extend_from_slice(merged_suffix);
    for si in 0usize..site_hashes.len() {
        pcc_push_u64_le(&mut payload, site_hashes[si].0.raw());
        pcc_push_u32_le(&mut payload, site_hashes[si].1);
        payload.extend_from_slice(site_hashes[si].2.0.as_bytes());
    }
    let mac = blake3_hash(payload.as_slice());
    let mut full: Vec<u8> = Vec::with_capacity(36usize + payload.len());
    full.extend_from_slice(b"TLS2");
    full.extend_from_slice(mac.as_bytes());
    full.extend_from_slice(payload.as_slice());
    let p = pcc_spec_store_path(store_dir, subdir, key_hex);
    let _ = fs_write(p.as_str(), full.as_slice());
}

fn pcc_spec_store_load(
    store_dir: &str,
    subdir: &str,
    key_hex: &str,
) -> Result<Option<CachedSpecBlob>, bool> with Alloc + World {
    let p = pcc_spec_store_path(store_dir, subdir, key_hex);
    let raw = match fs_read(p.as_str()) {
        Result::Ok(b) => b,
        Result::Err(_) => return Result::Ok(Option::None),
    };
    if raw.len() < 72usize || raw[0usize] != b'T' || raw[1usize] != b'L' || raw[2usize] != b'S' || raw[3usize] != b'2' {
        let _ = fs_remove_file(p.as_str());
        return Result::Err(true);
    }
    let payload = raw.as_slice().sub_slice(36usize, raw.len());
    let got_mac = blake3_hash(payload);
    let mac_bs = got_mac.as_bytes();
    for i in 0usize..32usize {
        if raw[4usize + i] != mac_bs[i] {
            let _ = fs_remove_file(p.as_str());
            return Result::Err(true);
        }
    }
    let inducts = pcc_read_u32_le(payload, 0usize);
    let defs = pcc_read_u32_le(payload, 4usize);
    let laws = pcc_read_u32_le(payload, 8usize);
    let helpers = pcc_read_u32_le(payload, 12usize);
    let obs = pcc_read_u32_le(payload, 16usize);
    let thms = pcc_read_u32_le(payload, 20usize);
    let u_len = pcc_read_u32_le(payload, 24usize) as usize;
    let m_len = pcc_read_u32_le(payload, 28usize) as usize;
    let n_sites = pcc_read_u32_le(payload, 32usize) as usize;
    if 36usize + u_len + m_len + n_sites * 44usize != payload.len() {
        let _ = fs_remove_file(p.as_str());
        return Result::Err(true);
    }
    let mut unit_bytes: Vec<u8> = Vec::with_capacity(u_len);
    unit_bytes.extend_from_slice(payload.sub_slice(36usize, 36usize + u_len));
    let mut merged_suffix: Vec<u8> = Vec::with_capacity(m_len);
    merged_suffix.extend_from_slice(payload.sub_slice(36usize + u_len, 36usize + u_len + m_len));
    let mut site_hashes: Vec<(door::types::FunId, u32, DeclHash)> = Vec::with_capacity(n_sites);
    let mut soff = 36usize + u_len + m_len;
    for _ in 0usize..n_sites {
        let fid = door::types::FunId::from_raw(pcc_read_u64_le(payload, soff));
        let sid = pcc_read_u32_le(payload, soff + 8usize);
        let mut hbytes: [u8; 32] = [0u8; 32];
        for bi in 0usize..32usize {
            hbytes[bi] = payload[soff + 12usize + bi];
        }
        site_hashes.push((fid, sid, DeclHash(Digest::from_bytes(hbytes))));
        soff += 44usize;
    }
    Result::Ok(Option::Some(CachedSpecBlob {
        inducts,
        defs,
        laws,
        helpers,
        obs,
        thms,
        unit_bytes,
        merged_suffix,
        site_hashes,
    }))
}

fn pcc_is_ident_byte(b: u8) -> bool {
    (b >= b'a' && b <= b'z')
        || (b >= b'A' && b <= b'Z')
        || (b >= b'0' && b <= b'9')
        || b == b'_'
}

fn pcc_find_enclosing_crate_dir(file_path: &str) -> Option<String> with Alloc + World {
    let mut cur = path_dirname(file_path);
    for _step in 0usize..6usize {
        if cur.is_empty() {
            break;
        }
        let cand = path_join(cur.as_str(), "tl.toml");
        if fs_exists(cand.as_str()) {
            return Option::Some(cur);
        }
        let parent = path_dirname(cur.as_str());
        if parent.is_empty() || parent == cur {
            break;
        }
        cur = parent;
    }
    Option::None
}

fn pcc_collect_spec_elab_inputs(
    file_path: &str,
    root_count: usize,
    cg_srcs: &Vec<String>,
) -> (Vec<String>, Vec<AstFile>, AstArena) with Alloc + World {
    let mut elab_ast = AstArena::new();
    let mut elab_srcs: Vec<String> = Vec::with_capacity(root_count + 4usize);
    let mut elab_files: Vec<AstFile> = Vec::with_capacity(root_count + 4usize);
    let mut loaded_paths: Vec<String> = Vec::new();
    if !is_manifest_path(file_path) {
        loaded_paths.push(path_normalize(file_path));
    }

    for i in 0usize..root_count {
        if i < cg_srcs.len() {
            let fid = FileId::from_raw(u32::truncate(elab_srcs.len()));
            if let Option::Some(af) = pcc_parse_src_into_arena(fid, cg_srcs[i].as_bytes(), &mut elab_ast) {
                elab_srcs.push(cg_srcs[i].clone());
                elab_files.push(af);
            }
        }
    }

    if let Option::Some(crate_dir) = pcc_find_enclosing_crate_dir(file_path) {
        let mut scan_idx: usize = 0usize;
        while scan_idx < elab_srcs.len() && elab_srcs.len() < 16usize
            decreases 16usize.saturating_sub(scan_idx)
        {
            let src_copy = elab_srcs[scan_idx].clone();
            let bs = src_copy.as_bytes();
            let n = bs.len();
            let mut pos: usize = 0usize;
            while pos + 7usize < n
                decreases n - pos
            {
                let prev_ok = pos == 0usize || !pcc_is_ident_byte(bs[pos - 1usize]);
                if prev_ok
                    && bs[pos] == b'c'
                    && bs[pos + 1usize] == b'r'
                    && bs[pos + 2usize] == b'a'
                    && bs[pos + 3usize] == b't'
                    && bs[pos + 4usize] == b'e'
                    && bs[pos + 5usize] == b':'
                    && bs[pos + 6usize] == b':'
                {
                    let mut p = pos + 7usize;
                    let mut segs: Vec<String> = Vec::new();
                    while p < n
                        decreases n - p
                    {
                        let s0 = p;
                        while p < n && pcc_is_ident_byte(bs[p])
                            decreases n - p
                        {
                            p += 1usize;
                        }
                        if p > s0 {
                            segs.push(pcc_slice_string(bs, s0, p));
                        } else {
                            break;
                        }
                        if p + 1usize < n && bs[p] == b':' && bs[p + 1usize] == b':' {
                            p += 2usize;
                        } else {
                            break;
                        }
                    }
                    let mut k = segs.len();
                    while k > 0usize
                        decreases k
                    {
                        let mut rel = String::new();
                        for si in 0usize..k {
                            if si > 0usize {
                                rel.push('/');
                            }
                            rel.push_str(segs[si].as_str());
                        }
                        rel.push_str(".tl");
                        let cand = path_normalize(path_join(crate_dir.as_str(), rel.as_str()).as_str());
                        if fs_exists(cand.as_str()) {
                            let mut seen = false;
                            for li in 0usize..loaded_paths.len() {
                                if loaded_paths[li] == cand {
                                    seen = true;
                                    break;
                                }
                            }
                            if !seen {
                                loaded_paths.push(cand.clone());
                                if let Result::Ok(dep_src) = fs_read_to_string(cand.as_str()) {
                                    let fid = FileId::from_raw(u32::truncate(elab_srcs.len()));
                                    if let Option::Some(af) = pcc_parse_src_into_arena(fid, dep_src.as_bytes(), &mut elab_ast) {
                                        elab_srcs.push(dep_src);
                                        elab_files.push(af);
                                    }
                                }
                            }
                            break;
                        }
                        k -= 1usize;
                    }
                    pos = p;
                } else {
                    pos += 1usize;
                }
            }
            scan_idx += 1usize;
        }
    }

    (elab_srcs, elab_files, elab_ast)
}

// ---- Workspace Multi-Crate Driver, `--precheck`, & Multi-File Codegen (`v11`) ----------

fn pcc_bytes_contains(hay: &[u8], needle: &[u8]) -> bool {
    if needle.len() == 0usize || needle.len() > hay.len() {
        return false;
    }
    let lim = hay.len() - needle.len() + 1usize;
    for i in 0usize..lim {
        let mut ok = true;
        for j in 0usize..needle.len() {
            if hay[i + j] != needle[j] {
                ok = false;
                break;
            }
        }
        if ok {
            return true;
        }
    }
    false
}

/// Returns `true` iff `ast_file` should be skipped by multi-file codegen dep loading:
/// either it carries `#[prim(..)]` / a built-in `ValTy` `#[lang(..)]` key (`option`, `result`,
/// `range`, `range_inclusive`, `ordering`), or it has zero non-ghost executable items (pure ghost,
/// law, trait, or effect-declaration specification module). Zero hardcoded crate or file names.
fn pcc_file_has_prim_or_lang_attr(src: &str, ast_file: &AstFile, ast: &AstArena) -> bool with Alloc {
    let mut has_exec = false;
    let src_bs = src.as_bytes();
    for ii in 0u32..ast_file.items.len() {
        let iid = ast_file.items.at(ii);
        if let Option::Some(it) = ast.items.get(iid) {
            let alo = it.meta.attrs.start();
            let alen = it.meta.attrs.len();
            for ai in 0u32..alen {
                let aid = std::alloc::arena::Id::<AttrAst>::from_raw(alo + ai);
                if let Option::Some(attr) = ast.attrs.get(aid) {
                    if attr.path.segs.len() > 0usize {
                        let last = attr.path.segs[attr.path.segs.len() - 1usize];
                        let nm = pcc_path_seg_str(src, last);
                        if nm.as_str() == "prim" {
                            return true;
                        }
                        if nm.as_str() == "lang" {
                            let lo = attr.span.lo as usize;
                            let hi = attr.span.hi as usize;
                            if lo < hi && hi <= src_bs.len() {
                                let sl = &src_bs[lo..hi];
                                if pcc_bytes_contains(sl, b"\"option\"")
                                    || pcc_bytes_contains(sl, b"\"result\"")
                                    || pcc_bytes_contains(sl, b"\"range\"")
                                    || pcc_bytes_contains(sl, b"\"range_inclusive\"")
                                    || pcc_bytes_contains(sl, b"\"ordering\"")
                                {
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
            if it.mods.ghost_span.is_none() {
                match &it.kind {
                    ItemKind::Struct(_) | ItemKind::Enum(_) | ItemKind::Const(_) | ItemKind::AsmFn(_) => {
                        has_exec = true;
                    }
                    ItemKind::Fn(f) => {
                        if f.body.is_some() {
                            has_exec = true;
                        }
                    }
                    ItemKind::Impl(imp) => {
                        for mi in 0usize..imp.members.len() {
                            if imp.members[mi].mods.ghost_span.is_some() {
                                continue;
                            }
                            match &imp.members[mi].kind {
                                ImplMemberKind::Fn(f) => {
                                    if f.body.is_some() {
                                        has_exec = true;
                                    }
                                }
                                ImplMemberKind::AssocConstDef { .. } | ImplMemberKind::AssocTyDef { .. } => {
                                    has_exec = true;
                                }
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    !has_exec
}

/// Lexes and parses UTF-8 `src_bytes` into an existing shared `AstArena` with `fid`.
fn pcc_parse_src_into_arena(
    fid: FileId,
    src_bytes: &[u8],
    ast: &mut AstArena,
) -> Option<AstFile> with Alloc + div {
    let src_digest = blake3_hash(src_bytes);
    let mut lex_errs: usize = 0usize;
    let lex_res: Result<LexOutput, LexErr> = handle {
        let out = handle {
            lex(fid, src_digest.copy(), src_bytes)
        } with {
            Diag::report(d) => {
                if d.severity == DiagSeverity::Error { lex_errs += 1usize; }
                resume
            }
        };
        Result::Ok(out)
    } with {
        Fail::fail(e) => Result::Err(e),
    };
    if lex_errs > 0usize {
        return Option::None;
    }
    match &lex_res {
        Result::Ok(lex_out) => {
            let mut parse_errs: usize = 0usize;
            let pr: Result<AstFile, ParseErr> = handle {
                let out = handle {
                    let mut parser = Parser::new(lex_out);
                    parser.parse_source_file(ast)
                } with {
                    Diag::report(d) => {
                        if d.severity == DiagSeverity::Error { parse_errs += 1usize; }
                        resume
                    }
                };
                Result::Ok(out)
            } with {
                Fail::fail(e) => Result::Err(e),
            };
            if parse_errs > 0usize {
                return Option::None;
            }
            match pr {
                Result::Ok(af) => Option::Some(af),
                Result::Err(_) => Option::None,
            }
        }
        Result::Err(_) => Option::None,
    }
}

/// Builds a `<base>/<segs[lo..hi]>.tl` path string.
fn pcc_build_mod_tl_path(base_dir: &str, segs: &Vec<String>, lo: usize, hi: usize) -> String with Alloc {
    if lo >= hi || hi > segs.len() {
        return String::new();
    }
    let mut rel = String::new();
    for i in lo..hi {
        if i > lo {
            rel.push('/');
        }
        rel.push_str(segs[i].as_str());
    }
    rel.push_str(".tl");
    path_normalize(path_join(base_dir, rel.as_str()).as_str())
}

/// Tries to locate an existing `.tl` file for `segs[1..]` under `crate_dir`.
fn pcc_probe_crate_dir_for_use(crate_dir: &str, segs: &Vec<String>) -> Option<String> with Alloc + World {
    let n = segs.len();
    if n < 2usize {
        return Option::None;
    }
    // 1. Item import: `use crate::m1::m2::Item;` -> `<crate_dir>/m1/m2.tl`
    if n >= 3usize {
        let p1 = pcc_build_mod_tl_path(crate_dir, segs, 1usize, n - 1usize);
        if !p1.is_empty() && fs_exists(p1.as_str()) {
            return Option::Some(p1);
        }
    }
    // 2. Module import: `use crate::m1::m2;` -> `<crate_dir>/m1/m2.tl`
    let p2 = pcc_build_mod_tl_path(crate_dir, segs, 1usize, n);
    if !p2.is_empty() && fs_exists(p2.as_str()) {
        return Option::Some(p2);
    }
    // 3. Variant/associated import: `use crate::m1::Type::Variant;` -> `<crate_dir>/m1.tl`
    if n >= 4usize {
        let p3 = pcc_build_mod_tl_path(crate_dir, segs, 1usize, n - 2usize);
        if !p3.is_empty() && fs_exists(p3.as_str()) {
            return Option::Some(p3);
        }
    }
    Option::None
}

/// Generically resolves referenced dependency `.tl` modules imported via `use` statements in
/// `cg_files[0..root_count]` (and transitively via BFS, capped at 16 helper files) into the same
/// `AstArena` with sequential `FileId`s so multi-file codegen has real `const`s, types, and
/// helpers with ZERO hardcoded crate, file, or constant names.
fn pcc_collect_ancestors(norm_file: &str, include_root: bool) -> Vec<String> with Alloc {
    let mut ancestors: Vec<String> = Vec::with_capacity(if include_root { 6usize } else { 5usize });
    let mut cur_dir = path_dirname(norm_file);
    for _ in 0usize..5usize {
        ancestors.push(cur_dir.clone());
        cur_dir = if cur_dir.as_str() == "." {
            String::from_str("..")
        } else if cur_dir.as_str() == "/" {
            String::from_str("/")
        } else {
            let d = path_dirname(cur_dir.as_str());
            if d.as_str() == cur_dir.as_str() {
                path_normalize(path_join(cur_dir.as_str(), "..").as_str())
            } else {
                d
            }
        };
    }
    if include_root { ancestors.push(String::from_str(".")); }
    ancestors
}

fn pcc_slice_span_str(bs: &[u8], sp: Span) -> String with Alloc {
    let (lo, hi) = (sp.lo as usize, sp.hi as usize);
    if hi <= bs.len() && lo < hi {
        let mut buf: Vec<u8> = Vec::with_capacity(hi - lo);
        buf.extend_from_slice(bs.sub_slice(lo, hi));
        match String::from_utf8(buf) { Result::Ok(s) => s, Result::Err(_) => String::new() }
    } else {
        String::new()
    }
}

fn pcc_copy_fn_counts(rep: &mut PccReport, leaves: usize, fe: usize, fp: usize, fnt: usize, ft: usize, fd: usize, feff: usize) {
    rep.leaves_count = leaves;
    rep.fn_exec = fe;
    rep.fn_pure = fp;
    rep.fn_notrap = fnt;
    rep.fn_trap = ft;
    rep.fn_div = fd;
    rep.fn_eff = feff;
}

fn pcc_append_dep_files_for_codegen(
    file_path: &str,
    ws_opt: Option<&LoadedWorkspace>,
    root_count: usize,
    cg_srcs: &mut Vec<String>,
    cg_files: &mut Vec<AstFile>,
    ast: &mut AstArena,
) with Alloc + div + World {
    let max_dep_files: usize = 48usize;
    let mut loaded_paths: HashMap<String, bool> = HashMap::new();
    let norm_root_file = path_normalize(file_path);
    let _ = loaded_paths.insert(norm_root_file.clone(), true);

    let ancestors = pcc_collect_ancestors(norm_root_file.as_str(), false);

    // Track each loaded file's owning crate directory so `use crate::...` inside a dependency
    // module resolves within its own crate directory.
    let mut file_crate_dirs: Vec<String> = Vec::with_capacity(root_count + max_dep_files);
    let root_crate_dir = match ws_opt {
        Option::Some(ws) => ws.crates[ws.root_crate_idx].root_dir.clone(),
        Option::None => path_dirname(norm_root_file.as_str()),
    };
    for _ in 0usize..root_count {
        file_crate_dirs.push(root_crate_dir.clone());
    }
    if let Option::Some(ws) = ws_opt {
        let rc = &ws.crates[ws.root_crate_idx];
        for fi in 0usize..root_count {
            if fi < rc.files.len() {
                let _ = loaded_paths.insert(path_normalize(rc.files[fi].path.as_str()), true);
            }
        }
    }

    let mut dep_loaded: usize = 0usize;
    let mut q_idx: usize = 0usize;
    let empty_prefix: Vec<String> = Vec::new();
    while q_idx < cg_files.len() && dep_loaded < max_dep_files {
        let item_range = cg_files[q_idx].items;
        let q_src = cg_srcs[q_idx].clone();
        let q_crate_dir = file_crate_dirs[q_idx].clone();
        let mut use_paths: Vec<Vec<String>> = Vec::new();
        for ii in 0u32..item_range.len() {
            let iid = item_range.at(ii);
            if let Option::Some(it) = ast.items.get(iid) {
                if let ItemKind::Use(ut) = &it.kind {
                    pcc_flatten_use_tree(q_src.as_str(), ut, &empty_prefix, &mut use_paths);
                }
            }
        }

        for ui in 0usize..use_paths.len() {
            if dep_loaded >= max_dep_files {
                break;
            }
            let segs = &use_paths[ui];
            if segs.len() < 2usize {
                continue;
            }
            let head = segs[0usize].as_str();
            if head == "self" || head == "super" {
                continue;
            }

            let mut found_opt: Option<(String, String)> = Option::None;
            if head == "crate" {
                if q_idx >= root_count {
                    if let Option::Some(p) = pcc_probe_crate_dir_for_use(q_crate_dir.as_str(), segs) {
                        found_opt = Option::Some((p, q_crate_dir.clone()));
                    }
                }
            } else {
                // 1. Check loaded workspace dependency crate root directory if in workspace mode.
                if let Option::Some(ws) = ws_opt {
                    let hkey = String::from_str(head);
                    if let Option::Some(dcidx_ref) = ws.exports.crate_by_name.get(&hkey) {
                        let cdir = ws.crates[*dcidx_ref].root_dir.as_str();
                        if let Option::Some(p) = pcc_probe_crate_dir_for_use(cdir, segs) {
                            found_opt = Option::Some((p, String::from_str(cdir)));
                        }
                    }
                }
                // 2. Fallback: walk up ancestor directories for sibling `<anc>/<crate>/<mod>.tl`.
                if found_opt.is_none() {
                    for ai in 0usize..ancestors.len() {
                        let cand_crate_dir = path_normalize(path_join(ancestors[ai].as_str(), head).as_str());
                        if let Option::Some(p) = pcc_probe_crate_dir_for_use(cand_crate_dir.as_str(), segs) {
                            found_opt = Option::Some((p, cand_crate_dir));
                            break;
                        }
                    }
                }
            }

            if let Option::Some((dep_path, dep_crate_dir)) = found_opt {
                if loaded_paths.contains_key(&dep_path) {
                    continue;
                }
                let _ = loaded_paths.insert(dep_path.clone(), true);
                if let Result::Ok(dep_bytes) = fs_read(dep_path.as_str()) {
                    let next_fid = FileId::from_raw(u32::truncate(cg_files.len()));
                    if let Option::Some(dep_af) = pcc_parse_src_into_arena(next_fid, dep_bytes.as_slice(), ast) {
                        let dep_str = match String::from_utf8(dep_bytes) {
                            Result::Ok(s) => s,
                            Result::Err(_) => String::new(),
                        };
                        if !pcc_file_has_prim_or_lang_attr(dep_str.as_str(), &dep_af, ast) {
                            cg_srcs.push(dep_str);
                            cg_files.push(dep_af);
                            file_crate_dirs.push(dep_crate_dir);
                            dep_loaded += 1usize;
                        }
                    }
                }
            }
        }
        q_idx += 1usize;
    }
}

/// Seeds `ExternSig.contract.post` in `co.prog.externs` ONLY for standard-library (`std` / `lang`)
/// external callees referenced by `co.names` (NEVER unverified user/dependency crates!), returning
/// the count of seeded stdlib postconditions so trust assumptions are explicitly reported (`ext_ensures=`).
fn pcc_seed_extern_contracts_from_imports(
    file_path: &str,
    ws_opt: Option<&LoadedWorkspace>,
    srcs: &[String],
    files: &[AstFile],
    ast: &AstArena,
    co: &mut CoreElabOutput,
) -> usize with Alloc + div + World {
    let mut seeded_count: usize = 0usize;
    // 1. Collect referenced `(ExternId, path_str)` not yet present in `co.prog.externs`.
    let mut wanted_eids: Vec<ExternId> = Vec::new();
    let mut wanted_paths: Vec<String> = Vec::new();
    for ni in 0usize..co.names.entries.len() {
        let eps = &co.names.entries[ni].1.extern_paths.entries;
        for ei in 0usize..eps.len() {
            let eid: ExternId = eps[ei].0;
            let mut has_ext = false;
            for xi in 0usize..co.prog.externs.entries.len() {
                if co.prog.externs.entries[xi].0.raw() == eid.raw() {
                    has_ext = true;
                    break;
                }
            }
            if has_ext { continue; }
            let mut dup = false;
            for wi in 0usize..wanted_eids.len() {
                if wanted_eids[wi].raw() == eid.raw() { dup = true; break; }
            }
            if !dup {
                wanted_eids.push(eid);
                wanted_paths.push(eps[ei].1.clone());
            }
        }
    }
    if wanted_eids.len() == 0usize {
        return 0usize;
    }

    // 2. Collect the unit's actual `use` import paths (`segs`).
    let mut use_paths: Vec<Vec<String>> = Vec::new();
    let empty_prefix: Vec<String> = Vec::new();
    let nfiles = if files.len() < srcs.len() { files.len() } else { srcs.len() };
    for fi in 0usize..nfiles {
        let ir = files[fi].items;
        for ii in 0u32..ir.len() {
            if let Option::Some(it) = ast.items.get(ir.at(ii)) {
                if let ItemKind::Use(ut) = &it.kind {
                    pcc_flatten_use_tree(srcs[fi].as_str(), ut, &empty_prefix, &mut use_paths);
                }
            }
        }
    }
    if use_paths.len() == 0usize {
        return 0usize;
    }

    // 3. Build ancestor directories for sibling crate lookup.
    let norm_root_file = path_normalize(file_path);
    let ancestors = pcc_collect_ancestors(norm_root_file.as_str(), false);

    // 4. For each referenced extern `"Type::method"` (or `"func"`), find the imported `.tl` file
    //    that declared `Type` (or `func`), parse it once, and lower its real `ensures` clauses!
    let mut parsed_paths: Vec<String> = Vec::new();
    let mut parsed_srcs: Vec<Vec<u8>> = Vec::new();
    let mut parsed_files: Vec<AstFile> = Vec::new();
    let mut parsed_ast = AstArena::new();

    for wi in 0usize..wanted_eids.len() {
        let eid = wanted_eids[wi];
        let full = wanted_paths[wi].as_str();
        let fb = full.as_bytes();
        let mut sep_pos: Option<usize> = Option::None;
        let mut ci: usize = 0usize;
        while ci + 1usize < fb.len() {
            if fb[ci] == b':' && fb[ci + 1usize] == b':' {
                sep_pos = Option::Some(ci);
                break;
            }
            ci += 1usize;
        }
        let mut lookup_sym = String::new();
        let mut type_name_s = String::new();
        let mut method_name_s = String::new();
        let has_ty: bool = match sep_pos {
            Option::Some(sp) => {
                for k in 0usize..sp { type_name_s.push(fb[k] as char); }
                for k in (sp + 2usize)..fb.len() { method_name_s.push(fb[k] as char); }
                lookup_sym = type_name_s.clone();
                true
            }
            Option::None => {
                method_name_s = String::from_str(full);
                lookup_sym = method_name_s.clone();
                false
            }
        };
        if lookup_sym.is_empty() || method_name_s.is_empty() {
            continue;
        }

        // Find the `use` path whose final segment equals `lookup_sym`.
        let mut dep_path_opt: Option<String> = Option::None;
        for ui in 0usize..use_paths.len() {
            let segs = &use_paths[ui];
            if segs.len() < 2usize { continue; }
            if segs[segs.len() - 1usize].as_str() != lookup_sym.as_str() { continue; }
            let head = segs[0usize].as_str();
            // Strictly trust ONLY `std` and `lang` standard-library contracts (never unverified user deps!).
            if head != "std" && head != "lang" { continue; }
            if let Option::Some(ws) = ws_opt {
                let hkey = String::from_str(head);
                if let Option::Some(dcidx_ref) = ws.exports.crate_by_name.get(&hkey) {
                    let cdir = ws.crates[*dcidx_ref].root_dir.as_str();
                    if let Option::Some(p) = pcc_probe_crate_dir_for_use(cdir, segs) {
                        dep_path_opt = Option::Some(p);
                        break;
                    }
                }
            }
            for ai in 0usize..ancestors.len() {
                let cand_dir = path_normalize(path_join(ancestors[ai].as_str(), head).as_str());
                if let Option::Some(p) = pcc_probe_crate_dir_for_use(cand_dir.as_str(), segs) {
                    dep_path_opt = Option::Some(p);
                    break;
                }
            }
            if dep_path_opt.is_some() { break; }
        }
        let Option::Some(dep_path) = dep_path_opt else { continue; };

        let mut p_idx: Option<usize> = Option::None;
        for pi in 0usize..parsed_paths.len() {
            if parsed_paths[pi].as_str() == dep_path.as_str() {
                p_idx = Option::Some(pi);
                break;
            }
        }
        if p_idx.is_none() {
            if let Result::Ok(dep_bytes) = fs_read(dep_path.as_str()) {
                let nfid = FileId::from_raw(u32::truncate(parsed_files.len()));
                if let Option::Some(dep_af) = pcc_parse_src_into_arena(nfid, dep_bytes.as_slice(), &mut parsed_ast) {
                    let idx = parsed_files.len();
                    parsed_paths.push(dep_path);
                    parsed_srcs.push(dep_bytes);
                    parsed_files.push(dep_af);
                    p_idx = Option::Some(idx);
                }
            }
        }
        let Option::Some(idx) = p_idx else { continue; };
        let mut ext_out = ExternEnsuresOut::new();
        let empty_ty_name = String::new();
        let ty_ref: &String = if has_ty { &type_name_s } else { &empty_ty_name };
        let st = lower_imported_extern_ensures_into(
            &parsed_srcs[idx],
            &parsed_files[idx],
            &parsed_ast,
            ty_ref,
            &method_name_s,
            &mut ext_out,
        );
        if st == 4u8 {
            seeded_count += ext_out.ens_exprs.len();
            handle {
                register_extern_post_from_hir(co, eid, ext_out.arity, &ext_out.hir, ext_out.ens_exprs.as_slice(), ext_out.param_lids.as_slice());
            } with {
                Diag::report(_d) => { resume }
            };
        }
    }
    seeded_count
}

/// Runs L0 TCB NDJSON precheck (`--precheck <ndjson>`).
pub fn run_precheck_cli(file_path: &str) -> (String, u8) with Alloc + World {
    let t0 = pcc_now_ns();
    let (ok, detail) = precheck_file(file_path);
    let us = pcc_now_ns().saturating_sub(t0) / 1000u64;
    let mut s = String::from_str("PRECHECK file=");
    s.push_str(file_path);
    s.push_str(" verdict=");
    s.push_str(if ok { "accept" } else { "reject" });
    s.push_str(" us=");
    push_u64_dec(&mut s, us);
    s.push_str(" detail=");
    s.push_str(detail.as_str());
    (s, if ok { 0u8 } else { 1u8 })
}

/// Shared v11 HIR/Check8 +-sliced proving + NDJSON export + L0 TCB precheck + multi-file A64
/// codegen & Binary PCC pipeline used by both standalone `.tl` files and workspace root crates.
fn pcc_fail_model_report(
    verdict: &str,
    detail: String,
    check_us: u64,
    t_model0: u64,
    file_path: &str,
    leaves_count: usize,
    fn_exec: usize,
    fn_pure: usize,
    fn_notrap: usize,
    fn_trap: usize,
    fn_div: usize,
    fn_eff: usize,
) -> PccReport with Alloc + World {
    let mut rep = empty_pcc_report(3u8, verdict, detail, check_us, file_path);
    rep.model_us = pcc_now_ns().saturating_sub(t_model0) / 1000u64;
    pcc_copy_fn_counts(&mut rep, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
    rep.formatted_line = format_pcc_report_line(file_path, &rep);
    rep
}

fn pcc_export_and_check_spec(
    spec_ctx: &SpecElabCtx,
    budget: &ExportBudget,
    emit_ndjson: bool,
    unit_out_path: &str,
    merged_out_path: &str,
    need_merged: bool,
    run_internal: bool,
    base_bytes_opt: Option<&[u8]>,
    base_spec_opt: Option<&PinnedBaseSpec>,
) -> Result<(Vec<u8>, Vec<u8>, usize, usize, u64), String> with Alloc + div + World {
    let mut ex_unit = NdjsonExporter::new(ProcessPrelude::new(ExportMeta::default_meta()), budget.copy());
    if let Result::Err(err) = spec_ctx.emit_to_exporter(&mut ex_unit) {
        return Result::Err(err.message());
    }
    let (u_bytes_out, _, _) = ex_unit.finish();
    let unit_lines = pcc_count_lines(u_bytes_out.as_slice());
    if emit_ndjson && !unit_out_path.is_empty() {
        let _ = fs_write(unit_out_path, u_bytes_out.as_slice());
    }
    let mut m_suffix_out: Vec<u8> = Vec::new();
    let mut merged_lines: usize = 0usize;
    let mut kernel_us: u64 = 0u64;
    if !emit_ndjson && !need_merged && run_internal {
        if let Option::Some(base_bs) = base_bytes_opt {
            let tk0 = pcc_now_ns();
            match kernel_load_base(base_bs, true) {
                Result::Ok((mut kenv, _)) => {
                    if let Result::Err(kerr) = kernel_check_unit_on_env(&mut kenv, u_bytes_out.as_slice()) {
                        let mut em = String::from_str("in-process CIC kernel rejected: ");
                        em.push_str(kerr.as_str());
                        return Result::Err(em);
                    }
                }
                Result::Err(kerr) => {
                    let mut em = String::from_str("in-process CIC kernel base error: ");
                    em.push_str(kerr.as_str());
                    return Result::Err(em);
                }
            }
            kernel_us = pcc_now_ns().saturating_sub(tk0) / 1000u64;
        }
    } else if need_merged || run_internal {
        if let (Option::Some(base_bs), Option::Some(base_sp)) = (base_bytes_opt, base_spec_opt) {
            let mut seeded = ProcessPrelude::new(ExportMeta::default_meta());
            if let Result::Err(_) = seeded.seed_pinned_base(base_bs, base_sp) {
                return Result::Err(String::from_str("seed_pinned_base failed"));
            }
            let mut ex_m = NdjsonExporter::new(seeded, budget.copy());
            if let Result::Err(err) = spec_ctx.emit_to_exporter(&mut ex_m) {
                return Result::Err(err.message());
            }
            let (suffix, _, _) = ex_m.finish();
            let mut full = Vec::<u8>::with_capacity(base_bs.len() + suffix.len());
            full.extend_from_slice(base_bs);
            full.extend_from_slice(suffix.as_slice());
            merged_lines = pcc_count_lines(full.as_slice());
            if emit_ndjson && !merged_out_path.is_empty() {
                let _ = fs_write(merged_out_path, full.as_slice());
            }
            if run_internal {
                let tk0 = pcc_now_ns();
                let (pc_ok, pc_detail, _, _, _) = run_precheck_ndjson_bytes(full.as_slice());
                if !pc_ok {
                    return Result::Err(pc_detail);
                }
                if let Result::Err(kerr) = kernel_check_closed_stream(full.as_slice()) {
                    let mut em = String::from_str("in-process CIC kernel rejected: ");
                    em.push_str(kerr.as_str());
                    return Result::Err(em);
                }
                kernel_us = pcc_now_ns().saturating_sub(tk0) / 1000u64;
            }
            m_suffix_out = suffix;
        }
    }
    Result::Ok((u_bytes_out, m_suffix_out, unit_lines, merged_lines, kernel_us))
}

fn pcc_write_spec_err(target: &str, verdict: &str, detail: &str, rc: u8) -> u8 with Alloc + World + div {
    let mut line = String::from_str("PROVE_SPEC target=");
    line.push_str(target);
    line.push_str(" verdict=");
    line.push_str(verdict);
    line.push_str(" detail=");
    line.push_str(detail);
    write_line_fd(STDERR, line.as_str());
    rc
}

fn run_prove_and_codegen_core(
    mode: u8,
    file_path: &str,
    crate_label: &str,
    ws_opt: Option<&LoadedWorkspace>,
    root_count: usize,
    mut cg_srcs: Vec<String>,
    mut cg_files: Vec<AstFile>,
    mut ast: AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
    base_bytes_opt: Option<&[u8]>,
    base_spec_opt: Option<&PinnedBaseSpec>,
    unit_out_path: &str,
    merged_out_path: &str,
    obj_out_path: &str,
    pcc_out_path: &str,
    store_dir: &str,
    no_elide_notrap: bool,
    kernel_mask: u8,
    emit_ndjson: bool,
    t_check0: u64,
) -> PccReport with Alloc + div + trap + World {
    let c8_cfg = Check8Config::standard();
    let mut c8_diags: usize = 0usize;
    let mut first_c8_err = String::new();
    let mut leaves_count: usize = 0usize;
    let mut fn_exec: usize = 0usize;
    let mut fn_pure: usize = 0usize;
    let mut fn_notrap: usize = 0usize;
    let mut fn_trap: usize = 0usize;
    let mut fn_div: usize = 0usize;
    let mut fn_eff: usize = 0usize;

    let mut root_hirs: Vec<HirArena> = Vec::with_capacity(1usize);
    if root_count > 0usize {
        let fbytes0 = cg_srcs[0usize].as_bytes();
        let fdigest0 = blake3_hash(fbytes0);
        let mut hir = if root_count == 1usize {
            let one_slice = cg_files.as_slice().sub_slice(0usize, 1usize);
            lower_crate_to_hir(String::from_str(crate_label), fdigest0, fbytes0, one_slice, &ast, res_map, types)
        } else {
            let mut empty_mods: Vec<String> = Vec::with_capacity(root_count);
            for _ in 0usize..root_count { empty_mods.push(String::new()); }
            let ext_open = compiler::front::lower_hir::ExternOpenMap::new();
            compiler::front::lower_hir::lower_crate_files_to_hir(
                String::from_str(crate_label),
                fdigest0,
                cg_srcs.as_slice().sub_slice(0usize, root_count),
                empty_mods.as_slice(),
                cg_files.as_slice().sub_slice(0usize, root_count),
                &ast,
                res_map,
                types,
                &ext_open,
            )
        };
        let c8_rep = handle {
            handle {
                run_check8(&mut hir, &c8_cfg)
            } with {
                Steps::tick(_n) => { resume }
            }
        } with {
            Diag::report(d) => {
                if d.severity == DiagSeverity::Error {
                    c8_diags += 1usize;
                    if first_c8_err.is_empty() {
                        first_c8_err = d.code.clone();
                    }
                }
                resume
            }
        };
        leaves_count += c8_rep.leaves.entries.len();

        for ii in 0usize..hir.items.len() {
            match &hir.items[ii].kind {
                compiler::front::hir::HirItemKind::Fn { mode: compiler::front::hir::HirMode::Exec, row, body, is_asm, .. } => {
                    if body.is_some() || *is_asm {
                        fn_exec += 1usize;
                        let mut has_t = false;
                        let mut has_d = false;
                        let mut has_e = false;
                        if (row.index() as usize) < hir.rows.len() {
                            let hr = hir.row(*row);
                            for ai in 0usize..hr.atoms.len() {
                                match &hr.atoms[ai] {
                                    compiler::front::hir::EffectAtom::Trap => { has_t = true; }
                                    compiler::front::hir::EffectAtom::Div => { has_d = true; }
                                    _ => { has_e = true; }
                                }
                            }
                        }
                        if has_t { fn_trap += 1usize; } else { fn_notrap += 1usize; }
                        if has_d { fn_div += 1usize; }
                        if has_e { fn_eff += 1usize; }
                        if !has_t && !has_d && !has_e { fn_pure += 1usize; }
                    }
                }
                _ => {}
            }
        }

        root_hirs.push(hir);
    }

    let check_us = pcc_now_ns().saturating_sub(t_check0) / 1000u64;

    if c8_diags > 0usize {
        let mut rep = empty_pcc_report(2u8, "check_err", first_c8_err, check_us, file_path);
        pcc_copy_fn_counts(&mut rep, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
        rep.formatted_line = format_pcc_report_line(file_path, &rep);
        return rep;
    }

    if mode == MODE_CHECK || mode == MODE_LEAVES {
        let mut rep = empty_pcc_report(0u8, "pass", String::new(), check_us, file_path);
        pcc_copy_fn_counts(&mut rep, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
        rep.formatted_line = format_pcc_report_line(file_path, &rep);
        return rep;
    }

    // Single-machine Core0 elaboration ONCE (shared by refuter, safety prover, and A64 backend!).
    let t_model0 = pcc_now_ns();
    let unit_ns = pcc_sanitize_unit_ns(file_path);
    let mut stats = ProveStats::new();
    let mut ext_ensures_seeded: usize = 0usize;
    let mut core_out_opt: Option<CoreElabOutput> = Option::None;
    if root_hirs.len() > 0usize {
        let mut co = handle {
            handle {
                elaborate_crate_to_core0(&root_hirs[0usize])
            } with {
                Steps::tick(_n) => { resume }
            }
        } with {
            Diag::report(_d) => { resume }
        };
        ext_ensures_seeded = pcc_seed_extern_contracts_from_imports(
            file_path,
            ws_opt,
            cg_srcs.as_slice(),
            cg_files.as_slice(),
            &ast,
            &mut co,
        );
        let core_refs = refute_core_prog(&co);
        if core_refs.len() > 0usize {
            return pcc_fail_model_report("refuted", core_refs[0usize].anchor.clone(), check_us, t_model0, file_path, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
        }
        core_out_opt = Option::Some(co);
    }

    let budget = ExportBudget {
        machine_insns: 1u64,
        max_records_per_insn: 40u64,
        max_nat_bits: 4096usize,
        enforce_insn_cap: false,
    };
    let mut unit_lines: usize = 0usize;
    let mut merged_lines: usize = 0usize;
    let mut store_hits: usize = 0usize;
    let mut store_misses: usize = 0usize;
    let mut store_tampered: usize = 0usize;
    let mut precheck_err = String::new();

    let base_digest = match base_spec_opt {
        Option::Some(sp) => {
            let mut bh = std::tools::blake3::Hasher::new();
            bh.update_u64_le(sp.ndjson_sha256.w0);
            bh.update_u64_le(sp.ndjson_sha256.w1);
            bh.update_u64_le(sp.ndjson_sha256.w2);
            bh.update_u64_le(sp.ndjson_sha256.w3);
            bh.update_u64_le(sp.ndjson_records_count);
            bh.finalize()
        }
        Option::None => match base_bytes_opt {
            Option::Some(bs) => blake3_hash(bs),
            Option::None => Digest::ZERO,
        },
    };

    let (elab_srcs, elab_files, elab_ast) = pcc_collect_spec_elab_inputs(file_path, root_count, &cg_srcs);
    let store_key_hex = if !store_dir.is_empty() {
        pcc_compute_spec_store_key("unit", unit_ns.as_str(), &base_digest, elab_srcs.as_slice())
    } else {
        String::new()
    };

    let run_internal_kernel = (kernel_mask & KERNEL_INTERNAL) != 0u8;
    let need_merged_stream = (emit_ndjson && !merged_out_path.is_empty())
        || (kernel_mask & KERNEL_NANODA) != 0u8
        || !store_dir.is_empty();

    let mut used_cache_hit = false;
    let mut site_notrap_hashes: Vec<(door::types::FunId, u32, DeclHash)> = Vec::new();
    if !store_dir.is_empty() {
        match pcc_spec_store_load(store_dir, "unit", store_key_hex.as_str()) {
            Result::Ok(Option::Some(blob)) => {
                let mut cache_valid = true;
                if let Option::Some(base_bs) = base_bytes_opt {
                    if need_merged_stream {
                        let mut full = Vec::<u8>::with_capacity(base_bs.len() + blob.merged_suffix.len());
                        full.extend_from_slice(base_bs);
                        full.extend_from_slice(blob.merged_suffix.as_slice());
                        merged_lines = pcc_count_lines(full.as_slice());
                        if run_internal_kernel {
                            let (pc_ok, _pc_detail, _, _, _) = run_precheck_ndjson_bytes(full.as_slice());
                            if !pc_ok {
                                cache_valid = false;
                            } else if let Result::Err(_kerr) = kernel_check_closed_stream(full.as_slice()) {
                                cache_valid = false;
                            }
                        }
                        if cache_valid && emit_ndjson && !merged_out_path.is_empty() {
                            let _ = fs_write(merged_out_path, full.as_slice());
                        }
                    } else if run_internal_kernel {
                        match kernel_load_base(base_bs, true) {
                            Result::Ok((mut kenv, _)) => {
                                if let Result::Err(_) = kernel_check_unit_on_env(&mut kenv, blob.unit_bytes.as_slice()) {
                                    cache_valid = false;
                                }
                            }
                            Result::Err(_) => {
                                cache_valid = false;
                            }
                        }
                    }
                }
                if cache_valid {
                    used_cache_hit = true;
                    site_notrap_hashes = blob.site_hashes;
                    store_hits = if blob.thms > 0u32 { blob.thms as usize } else { 1usize };
                    store_misses = 0usize;
                    stats.obligations_total = blob.obs as usize;
                    stats.laws_total = blob.laws as usize;
                    stats.thms_emitted = blob.thms as usize;
                    unit_lines = pcc_count_lines(blob.unit_bytes.as_slice());
                    if emit_ndjson && !unit_out_path.is_empty() {
                        let _ = fs_write(unit_out_path, blob.unit_bytes.as_slice());
                    }
                } else {
                    store_tampered += 1usize;
                    let bad_p = pcc_spec_store_path(store_dir, "unit", store_key_hex.as_str());
                    let _ = fs_remove_file(bad_p.as_str());
                }
            }
            Result::Ok(Option::None) => {}
            Result::Err(_) => {
                store_tampered += 1usize;
            }
        }
    }

    if !used_cache_hit {
        let mut spec_ctx = SpecElabCtx::new(unit_ns.as_str());
        let Option::Some(co_ref) = &core_out_opt else {
            let model_us = pcc_now_ns().saturating_sub(t_model0) / 1000u64;
            let mut rep = empty_pcc_report(3u8, "unproved", String::from_str("missing Core0 elaboration output"), check_us, file_path);
            rep.model_us = model_us;
            rep.formatted_line = format_pcc_report_line(file_path, &rep);
            return rep;
        };
        let elab_report = match elaborate_ast_crate(
            &mut spec_ctx,
            elab_srcs.as_slice(),
            elab_files.as_slice(),
            &elab_ast,
            &root_hirs[0usize],
            co_ref,
        ) {
            Result::Ok(r) => r,
            Result::Err(err) => {
                return pcc_fail_model_report("unproved", err.message(), check_us, t_model0, file_path, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
            }
        };
        // Prove ALL non-`trap` executable machine-safety obligations directly over `core_out.prog.funs`!
        let mut core_safety_sites_proved: usize = 0usize;
        if let Option::Some(co) = &core_out_opt {
            match prove_core_prog_safety(&mut spec_ctx, &root_hirs[0usize], co) {
                Result::Ok(srep) => {
                    core_safety_sites_proved = srep.sites_proved;
                    site_notrap_hashes = srep.site_notrap_hashes;
                }
                Result::Err(err) => {
                    return pcc_fail_model_report("unproved", err.message(), check_us, t_model0, file_path, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
                }
            }
        }
        stats.obligations_total += spec_ctx.safety_obs_proved;
        stats.laws_total += elab_report.laws_proved + core_safety_sites_proved;
        stats.thms_emitted += elab_report.laws_proved + core_safety_sites_proved + elab_report.helper_thms_emitted;

        let mut u_bytes_out: Vec<u8> = Vec::new();
        let mut m_suffix_out: Vec<u8> = Vec::new();
        match pcc_export_and_check_spec(
            &spec_ctx,
            &budget,
            emit_ndjson,
            unit_out_path,
            merged_out_path,
            need_merged_stream,
            run_internal_kernel,
            base_bytes_opt,
            base_spec_opt,
        ) {
            Result::Ok((u_bs, m_suf, ul, ml, _kus)) => {
                u_bytes_out = u_bs;
                m_suffix_out = m_suf;
                unit_lines = ul;
                merged_lines = ml;
            }
            Result::Err(err) => {
                precheck_err = err;
            }
        }

        if !precheck_err.is_empty() {
            site_notrap_hashes = Vec::new();
        }
        if !store_dir.is_empty() && precheck_err.is_empty() {
            store_misses += 1usize;
            pcc_spec_store_save(
                store_dir,
                "unit",
                store_key_hex.as_str(),
                u32::truncate(elab_report.inductives_emitted),
                u32::truncate(elab_report.defs_emitted),
                u32::truncate(stats.laws_total),
                u32::truncate(elab_report.helper_thms_emitted),
                u32::truncate(stats.obligations_total),
                u32::truncate(stats.thms_emitted),
                u_bytes_out.as_slice(),
                m_suffix_out.as_slice(),
                site_notrap_hashes.as_slice(),
            );
        }
    }

    let model_us = pcc_now_ns().saturating_sub(t_model0) / 1000u64;
    let (ob_med_us, ob_max_us) = pcc_median_and_max_us(&mut stats.ob_times_ns);

    if !precheck_err.is_empty() {
        let mut rep = empty_pcc_report(4u8, "precheck_err", precheck_err, check_us, file_path);
        rep.model_us = model_us;
        rep.leaves_count = leaves_count;
        rep.obligations_total = stats.obligations_total;
        rep.laws_total = stats.laws_total;
        rep.thms_emitted = stats.thms_emitted;
        rep.hyps_total = stats.hyps_total;
        rep.hyps_pruned = stats.hyps_pruned;
        rep.ob_median_us = ob_med_us;
        rep.ob_max_us = ob_max_us;
        rep.crush_steps = stats.tactic_steps_total;
        rep.unit_lines = unit_lines;
        rep.merged_lines = merged_lines;
        rep.fn_exec = fn_exec;
        rep.fn_pure = fn_pure;
        rep.fn_notrap = fn_notrap;
        rep.fn_trap = fn_trap;
        rep.fn_div = fn_div;
        rep.fn_eff = fn_eff;
        rep.store_hits = store_hits;
        rep.store_misses = store_misses;
        rep.store_tampered = store_tampered;
        rep.formatted_line = format_pcc_report_line(file_path, &rep);
        return rep;
    }

    // Multi-File A64 Backend + Mach-O `.o` + 4-Stage Binary PCC / `--fast-cert`!
    let mut codegen_us: u64 = 0u64;
    let mut fun_count: usize = 0usize;
    let mut obj_bytes: usize = 0usize;
    let mut insns: usize = 0usize;
    let mut brks: usize = 0usize;
    let mut mir_funs_ok: usize = 0usize;
    let mut notrap_facts: usize = 0usize;
    let mut pcc_certs: usize = 0usize;
    let mut cert_insns: usize = 0usize;
    let mut pcc_bytes: usize = 0usize;
    let mut fast_cert_ok = true;
    let mut fast_cert_funs: usize = 0usize;
    let mut fast_cert_insns: usize = 0usize;
    let mut fast_cert_ns: u64 = 0u64;
    let mut fast_inst_ns: u64 = 0u64;
    let mut fast_cm_ns: u64 = 0u64;
    let mut fast_ma_ns: u64 = 0u64;
    let mut fast_lay_ns: u64 = 0u64;
    let mut codegen_err = String::new();

    if !obj_out_path.is_empty() || !pcc_out_path.is_empty() || mode == MODE_FAST_CERT || mode == MODE_VERIFY_LEAN {
        let t_cg0 = pcc_now_ns();
        let empty_sites: Vec<(door::types::FunId, u32, DeclHash)> = Vec::new();
        let active_sites: &[(door::types::FunId, u32, DeclHash)] = if no_elide_notrap || !precheck_err.is_empty() {
            empty_sites.as_slice()
        } else {
            site_notrap_hashes.as_slice()
        };
        if core_out_opt.is_none() {
            let co = handle {
                handle {
                    elaborate_crate_to_core0(&root_hirs[0usize])
                } with {
                    Steps::tick(_n) => { resume }
                }
            } with {
                Diag::report(_d) => { resume }
            };
            core_out_opt = Option::Some(co);
        }
        // Generically load referenced dependency `.tl` modules (real `const`s, types, helpers)
        // into `ast` / `cg_srcs` / `cg_files` for multi-file A64 codegen.
        pcc_append_dep_files_for_codegen(
            file_path,
            ws_opt,
            root_count,
            &mut cg_srcs,
            &mut cg_files,
            &mut ast,
        );
        if let Option::Some(core_out) = &core_out_opt {
            let mut has_ext_mir = false;
            if let Option::Some(ws) = ws_opt {
                for pi in 0usize..ws.root_manifest.pipeline.mir.len() {
                    if is_external_pass_path(ws.root_manifest.pipeline.mir[pi].as_str()) {
                        has_ext_mir = true;
                        break;
                    }
                }
            }
            let kbinds_vec: Vec<KernelFnBinding> = if cg_srcs.len() > 0usize {
                collect_kernel_fn_bindings(cg_srcs[0usize].as_str(), &ast)
            } else {
                Vec::new()
            };
            let prune_bin = match ws_opt {
                Option::Some(ws) => root_count > 1usize && ws.root_manifest.package.kind.as_str() == "bin",
                Option::None => false,
            };
            let comp_opt: Option<BackendCompileResult> = if has_ext_mir {
                if let Option::Some(ws) = ws_opt {
                    let mir_inputs = extract_crate_mir_arenas(
                        core_out,
                        active_sites,
                    );
                    match run_external_mir_passes(file_path, ws, mir_inputs.as_slice()) {
                        Result::Ok(ext_res) => Option::Some(compile_core_to_a64_macho_with_rewrites(
                            core_out,
                            kbinds_vec,
                            active_sites,
                            ext_res.outputs.as_slice(),
                            prune_bin,
                        )),
                        Result::Err(msg) => {
                            codegen_err = msg;
                            Option::None
                        }
                    }
                } else {
                    Option::Some(compile_core_to_a64_macho(
                        core_out,
                        kbinds_vec,
                        active_sites,
                    ))
                }
            } else if prune_bin {
                let empty_rw: Vec<(String, ir::fun::FunArena<machine::mir::dialect::MirD<pcb::corelang::trace::DefaultOracle, pcb::corelang::ext::EmptyExts>>)> = Vec::new();
                Option::Some(compile_core_to_a64_macho_with_rewrites(
                    core_out,
                    kbinds_vec,
                    active_sites,
                    empty_rw.as_slice(),
                    true,
                ))
            } else {
                Option::Some(compile_core_to_a64_macho(
                    core_out,
                    kbinds_vec,
                    active_sites,
                ))
            };
            if let Option::Some(comp) = comp_opt {
                fun_count = comp.fun_count;
                obj_bytes = comp.obj_bytes.len();
                insns = comp.total_insns;
                brks = comp.total_brks;
                mir_funs_ok = comp.mir_funs_ok;
                notrap_facts = comp.notrap_facts_cited;
                pcc_certs = comp.pcc_artifacts.len();
                for ai in 0usize..comp.pcc_artifacts.len() { cert_insns += comp.pcc_artifacts[ai].raw_words.len(); }
                if !comp.err.is_empty() {
                    codegen_err = comp.err.clone();
                } else {
                    if !obj_out_path.is_empty() {
                        if let Result::Err(_) = fs_write(obj_out_path, comp.obj_bytes.as_slice()) {
                            codegen_err = String::from_str("failed to write Mach-O .o");
                        }
                    }
                    if (mode == MODE_FAST_CERT || mode == MODE_VERIFY_LEAN) && comp.pcc_artifacts.len() > 0usize {
                        for ai in 0usize..comp.pcc_artifacts.len() {
                            let fr = check_pcc_artifact_fast(&comp.pcc_artifacts[ai]);
                            if !fr.ok {
                                fast_cert_ok = false;
                                codegen_err = String::from_str("native --fast-cert 4-stage PCB check refused");
                            }
                            fast_cert_funs += 1usize;
                            fast_cert_insns += fr.insns;
                            fast_cert_ns += fr.total_ns;
                            fast_inst_ns += fr.inst_ns;
                            fast_cm_ns += fr.sim_cm_ns;
                            fast_ma_ns += fr.sim_ma_ns;
                            fast_lay_ns += fr.layout_ns;
                        }
                    }
                    if !pcc_out_path.is_empty() && comp.pcc_artifacts.len() > 0usize {
                        let lean_src = emit_pcc_lean_module(
                            comp.pcc_artifacts.as_slice(),
                            comp.kernel_bindings.as_slice(),
                        );
                        pcc_bytes = lean_src.as_bytes().len();
                        if let Result::Err(_) = fs_write(pcc_out_path, lean_src.as_bytes()) {
                            codegen_err = String::from_str("failed to write Lean PCC certificate");
                        }
                    }
                }
            }
        }
        codegen_us = pcc_now_ns().saturating_sub(t_cg0) / 1000u64;
    }

    let status: u8 = if codegen_err.is_empty() && fast_cert_ok { 0u8 } else { 4u8 };
    let verdict = if status == 0u8 { String::from_str("pass") } else { String::from_str("codegen_err") };
    let mut rep = PccReport {
        status,
        verdict,
        detail: codegen_err,
        check_us,
        model_us,
        codegen_us,
        leaves_count,
        obligations_total: stats.obligations_total,
        laws_total: stats.laws_total,
        thms_emitted: stats.thms_emitted,
        hyps_total: stats.hyps_total,
        hyps_pruned: stats.hyps_pruned,
        ob_median_us: ob_med_us,
        ob_max_us,
        crush_steps: stats.tactic_steps_total,
        unit_lines,
        merged_lines,
        fun_count,
        obj_bytes,
        insns,
        brks,
        mir_funs_ok,
        notrap_facts,
        pcc_certs,
        cert_insns,
        pcc_bytes,
        fn_exec,
        fn_pure,
        fn_notrap,
        fn_trap,
        fn_div,
        fn_eff,
        ext_ensures: ext_ensures_seeded,
        store_hits,
        store_misses,
        store_tampered,
        fast_cert_ok,
        fast_cert_funs,
        fast_cert_insns,
        fast_cert_ns,
        fast_inst_ns,
        fast_cm_ns,
        fast_ma_ns,
        fast_lay_ns,
        formatted_line: String::new(),
    };
    rep.formatted_line = format_pcc_report_line(file_path, &rep);
    rep
}

fn pcc_default_cfg() -> CfgEnv with Alloc {
    CfgEnv {
        target_arch: String::from_str("aarch64"),
        target_os: String::from_str("macos"),
        is_test: false,
    }
}

fn pcc_run_loan_and_borrow(
    cg_files: &[AstFile],
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
    front_err_count: &mut usize,
    first_front_err: &mut String,
) with Alloc + div {
    let mut ls = LoanSolver::new(LoanMode::InferredLoanSet);
    let loans = handle {
        ls.solve_crate(cg_files, ast, res_map, types)
    } with {
        Diag::report(d) => {
            if d.severity == DiagSeverity::Error {
                *front_err_count += 1usize;
                if first_front_err.is_empty() {
                    *first_front_err = d.code.clone();
                }
            }
            resume
        }
    };
    let mut bc = BorrowChecker::new();
    let _brep = handle {
        bc.check_crate(cg_files, ast, res_map, types, &loans)
    } with {
        Diag::report(_d) => { resume }
    };
}

fn pcc_err_reply(msg: String) -> (String, u8) with Alloc {
    let mut err = String::from_str("error: ");
    err.push_str(msg.as_str());
    (err, 1u8)
}

fn pcc_push_u64_kv(line: &mut String, key: &str, val: u64) with Alloc + div {
    line.push_str(key);
    push_u64_dec(line, val);
}

/// Runs `--leaves`, `--prove`, `--fast-cert`, or `--verify-lean` on a workspace manifest (`tl.toml`),
/// validating all dependency crates, `[proof] tactics`, and `[pipeline]` passes and focusing proving,
/// NDJSON export, L0 precheck, Mach-O `.o` emission, and Binary PCC on the root workspace crate.
pub fn run_workspace_root_pipeline(
    mode: u8,
    manifest_path: &str,
    base_bytes_opt: Option<&[u8]>,
    base_spec_opt: Option<&PinnedBaseSpec>,
    unit_out_path: &str,
    merged_out_path: &str,
    obj_out_path: &str,
    pcc_out_path: &str,
    store_dir: &str,
    no_elide_notrap: bool,
    kernel_mask: u8,
    emit_ndjson: bool,
) -> PccReport with Alloc + div + trap + World {
    let t_check0 = pcc_now_ns();
    if mode != MODE_LEAVES {
        let (_chk_out, chk_rc) = crate::ws_check::ws_check_entry(manifest_path, "", "", "", 1usize);
        if chk_rc != 0u8 {
            let check_us = pcc_now_ns().saturating_sub(t_check0) / 1000u64;
            let (rc_out, verd) = if chk_rc == 1u8 { (1u8, "parse_err") } else { (2u8, "check_err") };
            return empty_pcc_report(rc_out, verd, String::from_str("workspace typecheck/borrowcheck failed"), check_us, manifest_path);
        }
    }
    let ws = match load_workspace(manifest_path) {
        Result::Ok(w) => w,
        Result::Err(err) => {
            let check_us = pcc_now_ns().saturating_sub(t_check0) / 1000u64;
            return empty_pcc_report(1u8, "load_err", err, check_us, manifest_path);
        }
    };
    if ws.total_lex_errors > 0usize || ws.total_parse_errors > 0usize {
        let check_us = pcc_now_ns().saturating_sub(t_check0) / 1000u64;
        return empty_pcc_report(1u8, "parse_err", String::from_str("workspace syntax/lex error"), check_us, manifest_path);
    }
    let ws_xref = validate_workspace_cross_refs(&ws);
    if !ws_xref.ok {
        let check_us = pcc_now_ns().saturating_sub(t_check0) / 1000u64;
        let detail = if ws_xref.diagnostics.len() > 0usize {
            ws_xref.diagnostics[0usize].clone()
        } else {
            String::from_str("workspace cross-reference validation failed")
        };
        return empty_pcc_report(2u8, "check_err", detail, check_us, manifest_path);
    }

    let root_idx = ws.root_crate_idx;
    let root_crate = &ws.crates[root_idx];
    let root_count = pcc_count_explicit_root_files(root_crate);
    if root_count == 0usize {
        let check_us = pcc_now_ns().saturating_sub(t_check0) / 1000u64;
        return empty_pcc_report(1u8, "parse_err", String::from_str("workspace root crate has no .tl files"), check_us, manifest_path);
    }

    // Re-parse root crate modules (`files[0]` = `entry`, `files[1..]` = `mod foo;` submodules) into
    // a fresh shared `AstArena` with sequential `FileId(0), FileId(1), ...` and parallel `file_srcs`.
    let mut ast = AstArena::new();
    let mut cg_srcs: Vec<String> = Vec::with_capacity(root_count);
    let mut cg_files: Vec<AstFile> = Vec::with_capacity(root_count);
    for fi in 0usize..root_count {
        let fid = FileId::from_raw(u32::truncate(fi));
        let src_str = root_crate.files[fi].source.clone();
        match pcc_parse_src_into_arena(fid, src_str.as_bytes(), &mut ast) {
            Option::Some(af) => {
                cg_srcs.push(src_str);
                cg_files.push(af);
            }
            Option::None => {
                let check_us = pcc_now_ns().saturating_sub(t_check0) / 1000u64;
                return empty_pcc_report(1u8, "parse_err", String::from_str("root crate module parse error"), check_us, manifest_path);
            }
        }
    }

    // Populate `Resolver` with prelude + tactic scope + all workspace dependency exports + `[proof] tactics`.
    let crate_items = pcc_build_crate_item_index(&ws);
    let mut ext_type_env = WorkspaceTypeEnv::new();
    let mut ext_own_map = ExternOwnershipMap::new();
    let _ = ws_collect_workspace_lang_items(&ws, &mut ext_type_env, &mut ext_own_map);
    let (prelude_tab, tactic_scope) = pcc_build_prelude();
    let mut resolver = Resolver::new(root_crate.crate_id, prelude_tab, tactic_scope, pcc_default_cfg());
    pcc_populate_resolver_from_ws(&mut resolver, &ws, &crate_items, root_idx);
    for fi in 0usize..root_count {
        resolver.register_source(FileId::from_raw(u32::truncate(fi)), cg_srcs[fi].clone());
    }
    let mut res_map = handle {
        resolver.resolve_crate(cg_files.as_slice(), &ast)
    } with {
        Diag::report(_d) => { resume }
    };
    pcc_seed_lang_items(&mut res_map);

    let mut tc = TypeChecker::new();
    for fi in 0usize..root_count {
        tc.register_source(FileId::from_raw(u32::truncate(fi)), cg_srcs[fi].clone());
    }
    let types = handle {
        tc.check_crate_with_env(cg_files.as_slice(), &ast, &res_map, &ext_type_env)
    } with {
        Diag::report(_d) => { resume }
    };

    let mut ws_ignore_errs: usize = 0usize;
    let mut ws_ignore_code = String::new();
    pcc_run_loan_and_borrow(
        cg_files.as_slice(),
        &ast,
        &res_map,
        &types,
        &mut ws_ignore_errs,
        &mut ws_ignore_code,
    );

    run_prove_and_codegen_core(
        mode,
        manifest_path,
        root_crate.name.as_str(),
        Option::Some(&ws),
        root_count,
        cg_srcs,
        cg_files,
        ast,
        &res_map,
        &types,
        base_bytes_opt,
        base_spec_opt,
        unit_out_path,
        merged_out_path,
        obj_out_path,
        pcc_out_path,
        store_dir,
        no_elide_notrap,
        kernel_mask,
        emit_ndjson,
        t_check0,
    )
}

/// Runs the v11 pipeline on a standalone `.tl` source file, enforcing front-end type & loan
/// checking unconditionally before proving, NDJSON export, and kernel checking.
/// Zero-magic helper for standalone `.tl` files: scans `use <crate>::<mod>::...` imports,
/// locates matching `<crate>/<mod>.tl` files under the ancestor directories of the file, the working
/// directory, and the ancestors of the executable, parses them,
/// and registers every declared `enum` and its variants into `resolver` and `tc` directly from
/// their AST declarations (zero hardcoded library names).
pub fn pcc_seed_standalone_extern_enums(
    file_path: &str,
    src_str: &str,
    ast_file: &AstFile,
    ast: &AstArena,
    resolver: &mut Resolver,
    tc: &mut TypeChecker,
) with Alloc + div + World {
    let mut seen_paths: HashMap<String, bool> = HashMap::new();
    let mut next_def_idx: u32 = 200u32;
    pcc_seed_standalone_extern_enums_shared(file_path, src_str, ast_file, ast, resolver, tc, &mut seen_paths, &mut next_def_idx);
}

fn pcc_register_parsed_enum_into(
    head: &str,
    mod_path: &str,
    en: &compiler::front::parse::EnumItem,
    dep_bs: &[u8],
    tmp_ast: &AstArena,
    sp: Span,
    resolver: &mut Resolver,
    tc: &mut TypeChecker,
    next_def_idx: &mut u32,
) with Alloc {
    let en_sp_opt = match en.name {
        DeclIdent::Ident(s) => Option::Some(s),
        DeclIdent::Splice(_) => Option::None,
    };
    let Option::Some(en_sp) = en_sp_opt else { return; };
    let ename = pcc_slice_span_str(dep_bs, en_sp);
    if ename.is_empty() { return; }
    let edid = DefId::new(CrateId::LANG, *next_def_idx);
    *next_def_idx += 1u32;
    let entry = ScopeEntry {
        res: Resolution::Def(DefKind::Enum, edid),
        vis: VisScope::Pub,
        origin: BindingOrigin::LocalDecl,
        span: sp,
    };
    resolver.register_extern_binding(head, mod_path, ename.as_str(), entry);
    let mut gparam_names: Vec<String> = Vec::with_capacity(en.generics.len());
    for gi in 0usize..en.generics.len() {
        if let GenericParamAst::Type { name: gsp, .. } = &en.generics[gi] {
            gparam_names.push(pcc_slice_span_str(dep_bs, *gsp));
        }
    }
    let mut var_defs: Vec<DefId> = Vec::with_capacity(en.variants.len());
    let mut var_fparams: Vec<Vec<u32>> = Vec::with_capacity(en.variants.len());
    for vi in 0usize..en.variants.len() {
        let vsp_opt = match en.variants[vi].name {
            DeclIdent::Ident(s) => Option::Some(s),
            DeclIdent::Splice(_) => Option::None,
        };
        if let Option::Some(vsp) = vsp_opt {
            let vname = pcc_slice_span_str(dep_bs, vsp);
            if !vname.is_empty() {
                let vdid = DefId::new(CrateId::LANG, *next_def_idx);
                *next_def_idx += 1u32;
                resolver.register_extern_assoc(edid, vname.as_str(), DefKind::Variant, vdid);
                tc.seed_extern_variant_name(vdid, vname.as_str());
                var_defs.push(vdid);
                let mut fps: Vec<u32> = Vec::new();
                if let StructBodyAst::Tuple(ts) = &en.variants[vi].body {
                    for ti in 0usize..ts.len() {
                        let mut pidx: u32 = 0xffff_ffffu32;
                        if let Option::Some(ft) = tmp_ast.types.get(ts[ti].ty) {
                            if let TypeKind::Path { path: tp, .. } = &ft.kind {
                                if tp.segs.len() == 1usize {
                                    if let PathSegKind::Ident(isp) = tp.segs[0usize].kind {
                                        let iname = pcc_slice_span_str(dep_bs, isp);
                                        for gi in 0usize..gparam_names.len() {
                                            if gparam_names[gi].as_str() == iname.as_str() {
                                                pidx = u32::truncate(gi);
                                                break;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        fps.push(pidx);
                    }
                }
                var_fparams.push(fps);
            }
        }
    }
    tc.seed_extern_enum_variants(edid, gparam_names.len(), var_defs, var_fparams);
}

/// True when the ASCII word `w` starts at `bs[i]` with no identifier byte on either side.
fn pcc_word_at(bs: &[u8], i: usize, w: &[u8]) -> bool {
    if i + w.len() > bs.len() { return false; }
    if i > 0usize && pcc_is_ident_byte(bs[i - 1usize]) { return false; }
    for k in 0usize..w.len() {
        if bs[i + k] != w[k] { return false; }
    }
    i + w.len() == bs.len() || !pcc_is_ident_byte(bs[i + w.len()])
}

fn pcc_skip_ascii_ws(bs: &[u8], from: usize) -> usize {
    let mut j = from;
    while j < bs.len() && (bs[j] == b' ' || bs[j] == b'\t' || bs[j] == b'\n' || bs[j] == b'\r')
        decreases bs.len() - j
    {
        j += 1usize;
    }
    j
}

/// Over-approximates "parsing this module can yield an `enum` item or, when `reexports`, a
/// `pub use` item": the word `enum` anywhere, or `pub` then `use` across whitespace and one
/// parenthesised scope (a comment after `pub` counts as a hit). A module that fails the test
/// declares nothing the standalone seeding reads, so it is not parsed.
fn pcc_module_may_seed_enums(bs: &[u8], reexports: bool) -> bool {
    let n = bs.len();
    for i in 0usize..n {
        let b = bs[i];
        if b == b'e' && pcc_word_at(bs, i, "enum".as_bytes()) { return true; }
        if reexports && b == b'p' && pcc_word_at(bs, i, "pub".as_bytes()) {
            let mut j = pcc_skip_ascii_ws(bs, i + 3usize);
            if j < n && bs[j] == b'(' {
                while j < n && bs[j] != b')'
                    decreases n - j
                {
                    j += 1usize;
                }
                j = pcc_skip_ascii_ws(bs, j + 1usize);
            }
            if j < n && (bs[j] == b'/' || pcc_word_at(bs, j, "use".as_bytes())) { return true; }
        }
    }
    false
}

/// `filter_names` empty: every enum of the module; otherwise only the named ones.
fn pcc_seed_enums_from_module_file(
    found_path: &str,
    head: &str,
    mod_path: &str,
    filter_names: &[String],
    ancestors: &[String],
    sp: Span,
    resolver: &mut Resolver,
    tc: &mut TypeChecker,
    seen_paths: &mut HashMap<String, bool>,
    next_def_idx: &mut u32,
    depth: u32,
) with Alloc + div + World {
    let mut cache_key = String::from_str(found_path);
    cache_key.push_str("|");
    cache_key.push_str(head);
    cache_key.push_str("|");
    cache_key.push_str(mod_path);
    for fi in 0usize..filter_names.len() {
        cache_key.push_str("|");
        cache_key.push_str(filter_names[fi].as_str());
    }
    if seen_paths.contains_key(&cache_key) {
        return;
    }
    let _ = seen_paths.insert(cache_key, true);

    let Result::Ok(dep_bytes) = fs_read(found_path) else { return; };
    if !pcc_module_may_seed_enums(dep_bytes.as_slice(), depth > 0u32) {
        resolver.register_extern_crate(head, CrateId::LANG);
        resolver.register_extern_mod(head, mod_path);
        return;
    }
    let mut tmp_ast = AstArena::new();
    let dep_fid = FileId::from_raw(900u32);
    let Option::Some(dep_af) = pcc_parse_src_into_arena(dep_fid, dep_bytes.as_slice(), &mut tmp_ast) else {
        return;
    };
    let dep_str = match String::from_utf8(dep_bytes) {
        Result::Ok(s) => s,
        Result::Err(_) => String::new(),
    };
    let dep_bs = dep_str.as_bytes();

    resolver.register_extern_crate(head, CrateId::LANG);
    resolver.register_extern_mod(head, mod_path);

    let mut reexports: Vec<Vec<String>> = Vec::new();
    let empty_prefix: Vec<String> = Vec::new();
    for dii in 0u32..dep_af.items.len() {
        let did_item = dep_af.items.at(dii);
        if let Option::Some(dit) = tmp_ast.items.get(did_item) {
            match &dit.kind {
                ItemKind::Enum(en) => {
                    let mut matches_filter = filter_names.is_empty();
                    if !matches_filter {
                        if let DeclIdent::Ident(esp) = en.name {
                            let enm = pcc_slice_span_str(dep_bs, esp);
                            for fi in 0usize..filter_names.len() {
                                if enm.as_str() == filter_names[fi].as_str() { matches_filter = true; break; }
                            }
                        }
                    }
                    if matches_filter {
                        pcc_register_parsed_enum_into(head, mod_path, en, dep_bs, &tmp_ast, sp, resolver, tc, next_def_idx);
                    }
                }
                ItemKind::Use(re_ut) => {
                    if depth > 0u32 {
                        if let compiler::front::parse::VisAst::Pub(_) = dit.mods.vis {
                            pcc_flatten_use_tree(dep_str.as_str(), re_ut, &empty_prefix, &mut reexports);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    if depth > 0u32 {
        // One visit per re-exported module file, carrying every name that file must supply.
        let mut tgt_paths: Vec<String> = Vec::new();
        let mut tgt_names: Vec<Vec<String>> = Vec::new();
        for ri in 0usize..reexports.len() {
            let rsegs = &reexports[ri];
            if rsegs.len() < 2usize { continue; }
            let leaf = rsegs[rsegs.len() - 1usize].as_str();
            let glob = leaf == "*";
            let mut wanted = filter_names.is_empty() || glob;
            for fi in 0usize..filter_names.len() {
                if leaf == filter_names[fi].as_str() { wanted = true; break; }
            }
            if !wanted { continue; }
            let rhead_raw = rsegs[0usize].as_str();
            let rhead = if rhead_raw == "crate" { head } else { rhead_raw };
            if rhead == "self" || rhead == "super" { continue; }
            let mut probe_segs: Vec<String> = Vec::with_capacity(rsegs.len());
            probe_segs.push(String::from_str(rhead));
            for si in 1usize..rsegs.len() { probe_segs.push(rsegs[si].clone()); }
            let mut rpath = String::new();
            for ai in 0usize..ancestors.len() {
                let cand = path_normalize(path_join(ancestors[ai].as_str(), rhead).as_str());
                if let Option::Some(p) = pcc_probe_crate_dir_for_use(cand.as_str(), &probe_segs) {
                    rpath = p;
                    break;
                }
            }
            if rpath.is_empty() { continue; }
            let mut ti = tgt_paths.len();
            for k in 0usize..tgt_paths.len() {
                if tgt_paths[k].as_str() == rpath.as_str() { ti = k; break; }
            }
            if ti == tgt_paths.len() {
                tgt_paths.push(rpath);
                tgt_names.push(Vec::new());
            }
            // `*` passes the current filter on; with no filter it asks for every enum, which
            // the empty-string marker records.
            if !glob {
                tgt_names[ti].push(String::from_str(leaf));
            } else if filter_names.is_empty() {
                tgt_names[ti].push(String::new());
            } else {
                for fi in 0usize..filter_names.len() { tgt_names[ti].push(filter_names[fi].clone()); }
            }
        }
        let every: Vec<String> = Vec::new();
        for ti in 0usize..tgt_paths.len() {
            let mut all = false;
            for k in 0usize..tgt_names[ti].len() {
                if tgt_names[ti][k].is_empty() { all = true; break; }
            }
            pcc_seed_enums_from_module_file(
                tgt_paths[ti].as_str(),
                head,
                mod_path,
                if all { every.as_slice() } else { tgt_names[ti].as_slice() },
                ancestors,
                sp,
                resolver,
                tc,
                seen_paths,
                next_def_idx,
                depth - 1u32,
            );
        }
    }
}

fn pcc_seed_standalone_extern_enums_shared(
    file_path: &str,
    src_str: &str,
    ast_file: &AstFile,
    ast: &AstArena,
    resolver: &mut Resolver,
    tc: &mut TypeChecker,
    seen_paths: &mut HashMap<String, bool>,
    next_def_idx: &mut u32,
) with Alloc + div + World {
    let norm_file = path_normalize(file_path);
    let mut ancestors = pcc_collect_ancestors(norm_file.as_str(), true);
    let mut argv_it = env::args();
    if let Option::Some(a0) = argv_it.next() {
        let mut eb: Vec<u8> = Vec::with_capacity(a0.len());
        eb.extend_from_slice(a0);
        if let Result::Ok(exe_s) = String::from_utf8(eb) {
            if !exe_s.is_empty() {
                let exe_ancs = pcc_collect_ancestors(path_normalize(exe_s.as_str()).as_str(), false);
                for ei in 0usize..exe_ancs.len() {
                    ancestors.push(exe_ancs[ei].clone());
                }
            }
        }
    }

    let empty_prefix: Vec<String> = Vec::new();
    let mut use_paths: Vec<Vec<String>> = Vec::new();
    let item_range = ast_file.items;
    for ii in 0u32..item_range.len() {
        let iid = item_range.at(ii);
        if let Option::Some(it) = ast.items.get(iid) {
            if let ItemKind::Use(ut) = &it.kind {
                pcc_flatten_use_tree(src_str, ut, &empty_prefix, &mut use_paths);
            }
        }
    }

    let sp = Span { file: FileId::from_raw(0u32), lo: 0u32, hi: 0u32 };
    let every: Vec<String> = Vec::new();

    for ui in 0usize..use_paths.len() {
        let segs = &use_paths[ui];
        if segs.len() < 2usize { continue; }
        let head = segs[0usize].as_str();
        if head == "self" || head == "super" || head == "crate" { continue; }

        let mut found_path = String::new();
        for ai in 0usize..ancestors.len() {
            let cand_crate_dir = path_normalize(path_join(ancestors[ai].as_str(), head).as_str());
            if let Option::Some(p) = pcc_probe_crate_dir_for_use(cand_crate_dir.as_str(), segs) {
                found_path = p;
                break;
            }
        }
        if found_path.is_empty() {
            continue;
        }
        let mut mod_path = String::new();
        if segs.len() >= 3usize {
            for si in 1usize..(segs.len() - 1usize) {
                if si > 1usize { mod_path.push_str("::"); }
                mod_path.push_str(segs[si].as_str());
            }
        } else {
            mod_path.push_str(segs[1usize].as_str());
        }
        pcc_seed_enums_from_module_file(
            found_path.as_str(),
            head,
            mod_path.as_str(),
            every.as_slice(),
            ancestors.as_slice(),
            sp,
            resolver,
            tc,
            seen_paths,
            next_def_idx,
            2u32,
        );
    }
}

pub fn run_standalone_pipeline(
    mode: u8,
    file_path: &str,
    src: &[u8],
    base_bytes_opt: Option<&[u8]>,
    base_spec_opt: Option<&PinnedBaseSpec>,
    unit_out_path: &str,
    merged_out_path: &str,
    obj_out_path: &str,
    pcc_out_path: &str,
    store_dir: &str,
    no_elide_notrap: bool,
    kernel_mask: u8,
    emit_ndjson: bool,
) -> PccReport with Alloc + div + trap + World {
    let t_check0 = pcc_now_ns();
    let fid = FileId::from_raw(0u32);
    let mut ast = AstArena::new();
    let ast_file = match pcc_parse_src_into_arena(fid, src, &mut ast) {
        Option::Some(af) => af,
        Option::None => {
            let check_us = pcc_now_ns().saturating_sub(t_check0) / 1000u64;
            return empty_pcc_report(1u8, "parse_err", String::from_str("syntax/lex error"), check_us, file_path);
        }
    };

    let mut src_vec: Vec<u8> = Vec::with_capacity(src.len());
    src_vec.extend_from_slice(src);
    let src_str = match String::from_utf8(src_vec) {
        Result::Ok(s) => s,
        Result::Err(_) => String::new(),
    };

    let mut cg_srcs: Vec<String> = Vec::with_capacity(1usize);
    cg_srcs.push(src_str.clone());
    let mut cg_files: Vec<AstFile> = Vec::with_capacity(1usize);
    cg_files.push(ast_file);

    let (prelude_tab, tactic_scope) = pcc_build_prelude();
    let mut resolver = Resolver::new(CrateId::LOCAL, prelude_tab, tactic_scope, pcc_default_cfg());
    resolver.register_source(fid, src_str);
    let mut tc = TypeChecker::new();
    tc.register_source(fid, cg_srcs[0usize].clone());
    pcc_seed_standalone_extern_enums(file_path, cg_srcs[0usize].as_str(), &cg_files[0usize], &ast, &mut resolver, &mut tc);
    let mut res_map = handle {
        resolver.resolve_crate(cg_files.as_slice(), &ast)
    } with {
        Diag::report(_d) => { resume }
    };
    pcc_seed_lang_items(&mut res_map);

    let mut front_err_count: usize = 0usize;
    let mut first_front_err = String::new();
    let types = handle {
        tc.check_crate(cg_files.as_slice(), &ast, &res_map)
    } with {
        Diag::report(d) => {
            if d.severity == DiagSeverity::Error {
                front_err_count += 1usize;
                if first_front_err.is_empty() {
                    first_front_err = d.code.clone();
                }
            }
            resume
        }
    };

    pcc_run_loan_and_borrow(
        cg_files.as_slice(),
        &ast,
        &res_map,
        &types,
        &mut front_err_count,
        &mut first_front_err,
    );

    if front_err_count > 0usize {
        let check_us = pcc_now_ns().saturating_sub(t_check0) / 1000u64;
        return empty_pcc_report(2u8, "check_err", first_front_err, check_us, file_path);
    }

    run_prove_and_codegen_core(
        mode,
        file_path,
        "unit",
        Option::None,
        1usize,
        cg_srcs,
        cg_files,
        ast,
        &res_map,
        &types,
        base_bytes_opt,
        base_spec_opt,
        unit_out_path,
        merged_out_path,
        obj_out_path,
        pcc_out_path,
        store_dir,
        no_elide_notrap,
        kernel_mask,
        emit_ndjson,
        t_check0,
    )
}

/// Parses a comma-separated `--kernel` specification (`internal`, `lean`, `nanoda`/`nando`, `none`).
fn tlc_parse_kernel_list(spec: &str) -> Result<u8, String> with Alloc {
    let bs = spec.as_bytes();
    if bs.is_empty() {
        return Result::Err(String::from_str("error: `--kernel` requires a non-empty kernel list (`internal`, `lean`, `nanoda`/`nando`, `none`)"));
    }
    let mut mask: u8 = 0u8;
    let mut start: usize = 0usize;
    let mut i: usize = 0usize;
    while i <= bs.len()
        decreases (bs.len() + 1usize) - i
    {
        if i == bs.len() || bs[i] == b',' {
            if i == start {
                return Result::Err(String::from_str("error: empty kernel name in `--kernel` list"));
            }
            let mut tok = String::with_capacity(i - start);
            for j in start..i {
                tok.push(bs[j] as char);
            }
            let ts = tok.as_str();
            if ts == "internal" {
                mask = mask | KERNEL_INTERNAL;
            } else if ts == "lean" {
                mask = mask | KERNEL_LEAN;
            } else if ts == "nanoda" || ts == "nando" {
                mask = mask | KERNEL_NANODA;
            } else if ts == "none" {
                mask = mask | KERNEL_NONE;
            } else {
                let mut err = String::from_str("error: unknown kernel in `--kernel`: ");
                err.push_str(ts);
                return Result::Err(err);
            }
            start = i + 1usize;
        }
        i += 1usize;
    }
    if (mask & KERNEL_NONE) != 0u8 && mask != KERNEL_NONE {
        return Result::Err(String::from_str("error: `--kernel none` cannot be combined with other kernels"));
    }
    Result::Ok(mask)
}

/// Formats a kernel bitmask back into a concise comma-separated string for CLI reports.
fn tlc_format_kernel_mask(mask: u8) -> String with Alloc {
    if mask == KERNEL_NONE {
        return String::from_str("none");
    }
    let mut out = String::new();
    if (mask & KERNEL_INTERNAL) != 0u8 {
        out.push_str("internal");
    }
    if (mask & KERNEL_LEAN) != 0u8 {
        if !out.is_empty() { out.push(','); }
        out.push_str("lean");
    }
    if (mask & KERNEL_NANODA) != 0u8 {
        if !out.is_empty() { out.push(','); }
        out.push_str("nanoda");
    }
    if out.is_empty() {
        out.push_str("none");
    }
    out
}

/// Invokes external Lean 4.35 kernel NDJSON replayer (`$TL_REPLAY_BIN` or `build/bin/tl_replay`, zero shell).
fn tlc_run_external_lean_replay(
    base_path: &str,
    base_mode: bool,
    file_path: &str,
) -> Result<(), String> with Alloc + World {
    let replay_bin = match env::var("TL_REPLAY_BIN") {
        Result::Ok(p) => if !p.is_empty() { p } else { String::from_str("build/bin/tl_replay") },
        Result::Err(_) => String::from_str("build/bin/tl_replay"),
    };
    let mut rp_args: Vec<String> = Vec::with_capacity(4usize);
    rp_args.push(replay_bin);
    if !base_path.is_empty() {
        rp_args.push(String::from_str("--base"));
        rp_args.push(String::from_str(base_path));
        rp_args.push(String::from_str(file_path));
    } else if base_mode {
        rp_args.push(String::from_str("--base-mode"));
        rp_args.push(String::from_str(file_path));
    } else {
        rp_args.push(String::from_str("--closed-stream"));
        rp_args.push(String::from_str(file_path));
    }
    match run_exec_args(rp_args.as_slice()) {
        Result::Ok(rc) => {
            if rc != 0i32 {
                return Result::Err(String::from_str("external lean kernel (build/bin/tl_replay) rejected NDJSON"));
            }
            Result::Ok(())
        }
        Result::Err(e) => Result::Err(e),
    }
}

/// Computes a deterministic default `.ndjson` output path without dirtying the source tree.
fn tlc_default_ndjson_path(target_path: &str, obj_out_path: &str) -> String with Alloc + World {
    if !obj_out_path.is_empty() {
        let mut p = String::from_str(obj_out_path);
        p.push_str(".ndjson");
        return p;
    }
    let _ = fs_create_dir_all("build/ndjson");
    let mut p = String::from_str("build/ndjson/");
    p.push_str(pcc_sanitize_unit_ns(target_path).as_str());
    p.push_str(".ndjson");
    p
}

/// Unified verification & compilation entrypoint (`--kernel`, `--ndjson`/`--no-ndjson`).
pub fn pcc_cli_entry(
    mode: u8,
    file_path: &str,
    base_path: &str,
    unit_out_path: &str,
    merged_out_path: &str,
    obj_out_path: &str,
    pcc_out_path: &str,
    store_dir: &str,
    no_elide_notrap: bool,
    kernel_mask: u8,
    emit_ndjson: bool,
) -> (String, u8) with Alloc + div + trap + World {
    pcc_cli_entry_with_pins(
        mode,
        file_path,
        base_path,
        unit_out_path,
        merged_out_path,
        obj_out_path,
        pcc_out_path,
        store_dir,
        no_elide_notrap,
        kernel_mask,
        emit_ndjson,
        "",
    )
}

/// Unified verification & compilation entrypoint with explicit `--accel-pins` manifest path.
pub fn pcc_cli_entry_with_pins(
    mode: u8,
    file_path: &str,
    base_path: &str,
    unit_out_path: &str,
    merged_out_path: &str,
    obj_out_path: &str,
    pcc_out_path: &str,
    store_dir: &str,
    no_elide_notrap: bool,
    kernel_mask: u8,
    emit_ndjson: bool,
    pins_path: &str,
) -> (String, u8) with Alloc + div + trap + World {
    if mode == MODE_BENCH_ACCEL_1000 {
        let pin_rep = match verify_accel_ref_pins(pins_path) {
            Result::Ok(r) => r,
            Result::Err(err) => {
                let mut eout = String::from_str("ACCEL_BENCH_1000 ok=false verdict=reject detail=");
                eout.push_str(err.as_str());
                return (eout, 4u8);
            }
        };
        let (mut out, rc) = bench_accel_1000();
        out.push_str(" ref_pins=");
        push_u64_dec(&mut out, pin_rep.checked as u64);
        out.push_str(" pin_sha256=");
        out.push_str(pin_rep.combined_sha256.as_str());
        out.push_str(if rc == 0u8 { " verdict=pass" } else { " verdict=fail" });
        return (out, rc);
    }
    if mode == MODE_PARITY_14 {
        let pin_rep = match verify_accel_ref_pins(pins_path) {
            Result::Ok(r) => r,
            Result::Err(err) => {
                let mut eout = String::from_str("PARITY_14_NATIVE verdict=reject detail=");
                eout.push_str(err.as_str());
                return (eout, 4u8);
            }
        };
        let (mut out, rc) = run_parity_14_native();
        out.push_str(" ref_pins=");
        push_u64_dec(&mut out, pin_rep.checked as u64);
        out.push_str(if rc == 0u8 { " verdict=pass" } else { " verdict=fail" });
        return (out, rc);
    }
    if mode == MODE_PRECHECK {
        return run_precheck_cli(file_path);
    }

    // Anti-Drift Guard: verify all pinned reference definitions BEFORE running any native accelerator!
    let mut verified_pin_sha256 = String::new();
    if mode == MODE_FAST_CERT || mode == MODE_VERIFY_LEAN {
        match verify_accel_ref_pins(pins_path) {
            Result::Ok(pin_rep) => {
                verified_pin_sha256 = pin_rep.combined_sha256;
            }
            Result::Err(err) => {
                let mut eout = String::from_str("PCC file=");
                eout.push_str(file_path);
                eout.push_str(" verdict=reject detail=");
                eout.push_str(err.as_str());
                return (eout, 4u8);
            }
        }
    }

    let eff_base_owned = if !base_path.is_empty() {
        String::from_str(base_path)
    } else {
        String::from_str("tcb/checker/base/init_closure.ndjson")
    };
    let eff_base = eff_base_owned.as_str();

    let eff_unit_owned = if !emit_ndjson {
        String::new()
    } else if !unit_out_path.is_empty() {
        String::from_str(unit_out_path)
    } else {
        tlc_default_ndjson_path(file_path, obj_out_path)
    };

    let mut tmp_merged_created = false;
    let eff_merged_owned = if !emit_ndjson {
        String::new()
    } else if !merged_out_path.is_empty() {
        String::from_str(merged_out_path)
    } else if (kernel_mask & KERNEL_NANODA) != 0u8 {
        tmp_merged_created = true;
        let mut mp = eff_unit_owned.clone();
        mp.push_str(".merged.ndjson");
        mp
    } else {
        String::new()
    };

    let mut base_bytes_store: Vec<u8> = Vec::new();
    let mut base_spec_store: Option<PinnedBaseSpec> = Option::None;
    let need_base_loaded = (kernel_mask & (KERNEL_INTERNAL | KERNEL_NANODA)) != 0u8
        || !eff_merged_owned.is_empty()
        || !store_dir.is_empty();
    if need_base_loaded && !eff_base.is_empty() {
        match load_base_ndjson(eff_base) {
            Result::Ok((bb, sp)) => {
                base_bytes_store = bb;
                base_spec_store = Option::Some(sp);
            }
            Result::Err(_) => {
                return (String::from_str("error: failed to load base NDJSON"), 4u8);
            }
        }
    }

    let mut rep = if is_manifest_path(file_path) {
        match &base_spec_store {
            Option::Some(sp) => run_workspace_root_pipeline(
                mode,
                file_path,
                Option::Some(base_bytes_store.as_slice()),
                Option::Some(sp),
                eff_unit_owned.as_str(),
                eff_merged_owned.as_str(),
                obj_out_path,
                pcc_out_path,
                store_dir,
                no_elide_notrap,
                kernel_mask,
                emit_ndjson,
            ),
            Option::None => run_workspace_root_pipeline(
                mode,
                file_path,
                Option::None,
                Option::None,
                eff_unit_owned.as_str(),
                eff_merged_owned.as_str(),
                obj_out_path,
                pcc_out_path,
                store_dir,
                no_elide_notrap,
                kernel_mask,
                emit_ndjson,
            ),
        }
    } else {
        let src = match fs_read(file_path) {
            Result::Ok(b) => b,
            Result::Err(_) => return (String::from_str("error: failed to read input .tl file"), 2u8),
        };
        match &base_spec_store {
            Option::Some(sp) => run_standalone_pipeline(
                mode,
                file_path,
                src.as_slice(),
                Option::Some(base_bytes_store.as_slice()),
                Option::Some(sp),
                eff_unit_owned.as_str(),
                eff_merged_owned.as_str(),
                obj_out_path,
                pcc_out_path,
                store_dir,
                no_elide_notrap,
                kernel_mask,
                emit_ndjson,
            ),
            Option::None => run_standalone_pipeline(
                mode,
                file_path,
                src.as_slice(),
                Option::None,
                Option::None,
                eff_unit_owned.as_str(),
                eff_merged_owned.as_str(),
                obj_out_path,
                pcc_out_path,
                store_dir,
                no_elide_notrap,
                kernel_mask,
                emit_ndjson,
            ),
        }
    };

    if rep.status == 0u8 && (kernel_mask & KERNEL_LEAN) != 0u8 {
        if let Result::Err(err_msg) = tlc_run_external_lean_replay(eff_base, false, eff_unit_owned.as_str()) {
            rep.status = 4u8;
            rep.verdict = String::from_str("kernel_reject");
            rep.detail = err_msg;
            rep.formatted_line = format_pcc_report_line(file_path, &rep);
        }
    }
    if rep.status == 0u8 && (kernel_mask & KERNEL_NANODA) != 0u8 {
        if let Result::Err(err_msg) = tlc_run_external_nanoda_replay(eff_merged_owned.as_str()) {
            rep.status = 4u8;
            rep.verdict = String::from_str("kernel_reject");
            rep.detail = err_msg;
            rep.formatted_line = format_pcc_report_line(file_path, &rep);
        }
    }
    if tmp_merged_created {
        let _ = fs_remove_file(eff_merged_owned.as_str());
    }

    // Pillar (iv): Always record a tamper-evident `.acc1` owed receipt when `--store <dir>` is
    // active on a passing verified compile that was NOT already fully discharged by external Lean
    // + Lean PCC (closing both the `--no-ndjson` and omitted-`--emit-pcc` blind spots while
    // writing zero user-visible `.ndjson` files under `--no-ndjson`).
    let mut recorded_receipt_key = String::new();
    if rep.status == 0u8 && !store_dir.is_empty() && !verified_pin_sha256.is_empty() {
        let pcc_bytes_opt: Option<Vec<u8>> = if !pcc_out_path.is_empty() {
            match fs_read(pcc_out_path) {
                Result::Ok(pb) => Option::Some(pb),
                Result::Err(_) => Option::None,
            }
        } else {
            Option::None
        };
        let lean_ran = (kernel_mask & KERNEL_LEAN) != 0u8;
        let has_fast_cert = rep.fast_cert_funs > 0usize;
        let defer_pcc = has_fast_cert && pcc_bytes_opt.is_none();
        let needs_owed_receipt = !lean_ran || has_fast_cert || pcc_bytes_opt.is_some();
        if needs_owed_receipt {
            let unit_bytes_opt: Option<Vec<u8>> = if emit_ndjson && !eff_unit_owned.is_empty() {
                match fs_read(eff_unit_owned.as_str()) {
                    Result::Ok(ub) => Option::Some(ub),
                    Result::Err(_) => Option::None,
                }
            } else {
                Option::None
            };
            let accel_id = if has_fast_cert { "pcc_4stage_a64" } else { "internal_kernel" };
            let lean_confirmed = lean_ran && !has_fast_cert && pcc_bytes_opt.is_none();
            let rec_res = match &unit_bytes_opt {
                Option::Some(ub) => match &pcc_bytes_opt {
                    Option::Some(pb) => record_accel_receipt_ex(
                        store_dir,
                        file_path,
                        accel_id,
                        verified_pin_sha256.as_str(),
                        Option::Some(ub.as_slice()),
                        Option::Some(pb.as_slice()),
                        defer_pcc,
                        lean_confirmed,
                    ),
                    Option::None => record_accel_receipt_ex(
                        store_dir,
                        file_path,
                        accel_id,
                        verified_pin_sha256.as_str(),
                        Option::Some(ub.as_slice()),
                        Option::None,
                        defer_pcc,
                        lean_confirmed,
                    ),
                },
                Option::None => match &pcc_bytes_opt {
                    Option::Some(pb) => record_accel_receipt_ex(
                        store_dir,
                        file_path,
                        accel_id,
                        verified_pin_sha256.as_str(),
                        Option::None,
                        Option::Some(pb.as_slice()),
                        defer_pcc,
                        lean_confirmed,
                    ),
                    Option::None => record_accel_receipt_ex(
                        store_dir,
                        file_path,
                        accel_id,
                        verified_pin_sha256.as_str(),
                        Option::None,
                        Option::None,
                        defer_pcc,
                        lean_confirmed,
                    ),
                },
            };
            if let Result::Ok(khex) = rec_res {
                recorded_receipt_key = khex;
            }
        }
    }

    let mut out_line = rep.formatted_line.clone();
    if mode != MODE_LEAVES && mode != MODE_CHECK {
        out_line.push_str(" kernels=");
        out_line.push_str(tlc_format_kernel_mask(kernel_mask).as_str());
        out_line.push_str(" ndjson=");
        if emit_ndjson {
            out_line.push_str(eff_unit_owned.as_str());
        } else {
            out_line.push_str("none");
        }
        if !recorded_receipt_key.is_empty() {
            out_line.push_str(" accel_receipt=");
            out_line.push_str(recorded_receipt_key.as_str());
        }
    }
    (out_line, rep.status)
}

/// Compatibility helper for in-process callers (`tools/main.tl` `test-runner`): delegates
/// directly onto `pcc_cli_entry` with `--kernel internal --no-ndjson`.
pub fn pcc_cli_entry_in_process(
    mode: u8,
    file_path: &str,
    base_path: &str,
    unit_out_path: &str,
    merged_out_path: &str,
    obj_out_path: &str,
    pcc_out_path: &str,
    store_dir: &str,
    no_elide_notrap: bool,
) -> (String, u8) with Alloc + div + trap + World {
    let emit_nd = !unit_out_path.is_empty() || !merged_out_path.is_empty();
    pcc_cli_entry(
        mode,
        file_path,
        base_path,
        unit_out_path,
        merged_out_path,
        obj_out_path,
        pcc_out_path,
        store_dir,
        no_elide_notrap,
        KERNEL_INTERNAL,
        emit_nd,
    )
}

/// Multi-crate reachability-driven `--no-certify --emit-obj` driver entrypoint backed directly
/// by `a64_mono` + `a64_lower` + `machine::a64::emit` + `compiler::obj::macho`.
pub fn run_no_certify_emit_obj_cli(
    manifest_path: &str,
    extra_mod_path: &str,
    extra_file_path: &str,
    entry_full_path: &str,
    entry_sym_name: &str,
    obj_out_path: &str,
) -> (String, u8) with Alloc + div + World {
    let mut ran_post_ra = false;
    let mut extra_secs_count: usize = 0usize;
    let mut post_ra_passes: Vec<String> = Vec::new();
    let mut post_ra_pkg = String::new();
    if extra_file_path.is_empty() && is_manifest_path(manifest_path) {
        if let Result::Ok(src_txt) = fs_read_to_string(manifest_path) {
            if let Result::Ok(manifest) = parse_manifest(src_txt.as_str(), manifest_path) {
                if manifest.pipeline.post_ra.len() > 0usize {
                    post_ra_pkg = manifest.package.name.clone();
                    for pi in 0usize..manifest.pipeline.post_ra.len() {
                        post_ra_passes.push(manifest.pipeline.post_ra[pi].clone());
                    }
                }
            }
        }
    }

    let out = if post_ra_passes.len() > 0usize {
        ran_post_ra = true;
        let (mod_st, mono_us, emit_us) = match compile_entry_with_layouts(
            manifest_path,
            extra_mod_path,
            extra_file_path,
            entry_full_path,
            entry_sym_name,
            true,
        ) {
            Result::Ok(t) => t,
            Result::Err(msg) => {
                let mut err = String::from_str("error: ");
                err.push_str(msg.as_str());
                return (err, 1u8);
            }
        };
        let extras = match run_external_post_ra_passes(
            manifest_path,
            post_ra_pkg.as_str(),
            post_ra_passes.as_slice(),
            mod_st.frame_layouts.as_slice(),
        ) {
            Result::Ok(xs) => xs,
            Result::Err(msg) => {
                return pcc_err_reply(msg);
            }
        };
        extra_secs_count = extras.len();
        match pack_macho_output_with_extras(&mod_st, extras.as_slice(), mono_us, emit_us) {
            Result::Ok(o) => o,
            Result::Err(msg) => {
                return pcc_err_reply(msg);
            }
        }
    } else {
        match compile_entry_to_a64_macho(
            manifest_path,
            extra_mod_path,
            extra_file_path,
            entry_full_path,
            entry_sym_name,
        ) {
            Result::Ok(o) => o,
            Result::Err(msg) => {
                return pcc_err_reply(msg);
            }
        }
    };
    if !obj_out_path.is_empty() {
        if let Result::Err(_) = fs_write(obj_out_path, out.obj_bytes.as_slice()) {
            return (String::from_str("error: failed to write Mach-O object file"), 1u8);
        }
    }
    let mut line = String::from_str("A64_EMIT out=");
    line.push_str(obj_out_path);
    pcc_push_u64_kv(&mut line, " bytes=", out.obj_bytes.len() as u64);
    pcc_push_u64_kv(&mut line, " funs=", out.fun_count as u64);
    pcc_push_u64_kv(&mut line, " insns=", out.total_insns as u64);
    pcc_push_u64_kv(&mut line, " rodata=", out.rodata_bytes as u64);
    pcc_push_u64_kv(&mut line, " mono_us=", out.mono_us);
    pcc_push_u64_kv(&mut line, " emit_us=", out.emit_us);
    pcc_push_u64_kv(&mut line, " macho_us=", out.macho_us);
    if ran_post_ra {
        pcc_push_u64_kv(&mut line, " extra_secs=", extra_secs_count as u64);
    }
    line.push_str(" verdict=pass");
    (line, 0u8)
}

/// Multi-crate reachability-driven `--no-certify --target c` driver entrypoint backed directly
/// by `a64_mono` + `c_lower` emitting a self-contained strict ISO C99 translation unit.
pub fn run_no_certify_emit_c_cli(
    manifest_path: &str,
    extra_mod_path: &str,
    extra_file_path: &str,
    entry_full_path: &str,
    entry_sym_name: &str,
    c_out_path: &str,
) -> (String, u8) with Alloc + div + World {
    let out = match compile_entry_to_c99(
        manifest_path,
        extra_mod_path,
        extra_file_path,
        entry_full_path,
        entry_sym_name,
    ) {
        Result::Ok(o) => o,
        Result::Err(msg) => {
            return pcc_err_reply(msg);
        }
    };
    if !c_out_path.is_empty() {
        if let Result::Err(_) = fs_write(c_out_path, out.c_source.as_bytes()) {
            return (String::from_str("error: failed to write C99 output file"), 1u8);
        }
    }
    let mut line = String::from_str("C_EMIT out=");
    line.push_str(c_out_path);
    pcc_push_u64_kv(&mut line, " bytes=", out.c_source.len() as u64);
    pcc_push_u64_kv(&mut line, " lines=", out.line_count as u64);
    pcc_push_u64_kv(&mut line, " funs=", out.fun_count as u64);
    pcc_push_u64_kv(&mut line, " rodata=", out.rodata_bytes as u64);
    pcc_push_u64_kv(&mut line, " mono_us=", out.mono_us);
    pcc_push_u64_kv(&mut line, " emit_us=", out.emit_us);
    line.push_str(" verdict=pass");
    (line, 0u8)
}

/// Multi-crate reachability-driven `--no-certify --target c-dir` driver entrypoint backed directly
/// by `a64_mono` + `c_lower` emitting a modular header-free ISO C99 seed directory.
pub fn run_no_certify_emit_c_dir_cli(
    manifest_path: &str,
    extra_mod_path: &str,
    extra_file_path: &str,
    entry_full_path: &str,
    entry_sym_name: &str,
    out_dir: &str,
) -> (String, u8) with Alloc + div + World {
    let out = match compile_entry_to_c_dir(
        manifest_path,
        extra_mod_path,
        extra_file_path,
        entry_full_path,
        entry_sym_name,
    ) {
        Result::Ok(o) => o,
        Result::Err(msg) => {
            return pcc_err_reply(msg);
        }
    };
    if !out_dir.is_empty() {
        if let Result::Err(_) = fs_create_dir_all(out_dir) {
            return (String::from_str("error: failed to create C99 output directory"), 1u8);
        }
        for i in 0usize..out.files.len() {
            let mut fpath = String::with_capacity(out_dir.len() + 1usize + out.files[i].0.len());
            fpath.push_str(out_dir);
            fpath.push('/');
            fpath.push_str(out.files[i].0.as_str());
            if let Result::Err(_) = fs_write(fpath.as_str(), out.files[i].1.as_bytes()) {
                return (String::from_str("error: failed to write C99 module file"), 1u8);
            }
        }
    }
    let mut line = String::from_str("C_DIR_EMIT out=");
    line.push_str(out_dir);
    pcc_push_u64_kv(&mut line, " files=", out.files.len() as u64);
    pcc_push_u64_kv(&mut line, " bytes=", out.total_bytes as u64);
    pcc_push_u64_kv(&mut line, " lines=", out.total_lines as u64);
    pcc_push_u64_kv(&mut line, " funs=", out.fun_count as u64);
    pcc_push_u64_kv(&mut line, " unique_funs=", out.unique_fun_count as u64);
    pcc_push_u64_kv(&mut line, " rodata=", out.rodata_bytes as u64);
    pcc_push_u64_kv(&mut line, " mono_us=", out.mono_us);
    pcc_push_u64_kv(&mut line, " emit_us=", out.emit_us);
    line.push_str(" verdict=pass");
    (line, 0u8)
}

// ---- Unified `tlc` Process CLI (`tlc_main`) -------------------------------------------------

/// Writes `s` followed by a newline (`'\n'`) to `fd` via `std::os::io::write_all`.
fn write_line_fd(fd: Fd, s: &str) with World + div {
    let bytes = s.as_bytes();
    let max_len: usize = isize::MAX.cast_unsigned();
    if bytes.len() <= max_len {
        if bytes.len() > 0usize {
            let _ = write_all(fd, bytes);
        }
        let _ = write_all(fd, b"\n");
    }
}

/// Writes concise `tlc` CLI usage help (orthogonal flag surface) to `fd`.
fn tlc_write_usage(fd: Fd) with World + div {
    write_line_fd(fd, "Usage: tlc <file.tl|tl.toml> [OPTIONS]");
    write_line_fd(fd, "       tlc --replay <file.ndjson>... [--base <ndjson> | --base-mode] [--kernel <list>]");
    write_line_fd(fd, "       tlc --replay-owed <store_dir> [--kernel <lean|lean,nanoda>] [--base <ndjson>] [--accel-pins <file>] [--lean-path <dir>]");
    write_line_fd(fd, "");
    write_line_fd(fd, "Verification & Build Options (typechecking ALWAYS runs):");
    write_line_fd(fd, "  (default)                   Typecheck, prove real CIC, emit NDJSON (--ndjson), verify (--kernel internal)");
    write_line_fd(fd, "  --no-verify                 Typecheck + compile only (no proving, no NDJSON, no kernel)");
    write_line_fd(fd, "  --ndjson                    Emit NDJSON proof stream (default)");
    write_line_fd(fd, "  --no-ndjson                 Skip NDJSON emission (only valid with --kernel internal)");
    write_line_fd(fd, "  --ndjson-out <file>         Write unit NDJSON proof stream to <file>");
    write_line_fd(fd, "  --merged-out <file>         Write closed base+unit NDJSON stream to <file>");
    write_line_fd(fd, "  --kernel <list>             Comma-separated: internal, lean, nanoda (or nando), none");
    write_line_fd(fd, "  --base <ndjson>             Base NDJSON closure (default: tcb/checker/base/init_closure.ndjson)");
    write_line_fd(fd, "  --store <dir>               Content-addressed Merkle proof cache & accel receipt directory");
    write_line_fd(fd, "  --accel-pins <file>         accelerator reference pin manifest (default: pcb/accel_pins.toml)");
    write_line_fd(fd, "  --file <subpath>            Select specific module file(s) within a tl.toml manifest (repeatable)");
    write_line_fd(fd, "  -o <out> | --emit-obj <out> Emit native ARM64 Mach-O object file");
    write_line_fd(fd, "  --target <c|c-dir|aarch64-macos>  Backend target (with --no-verify)");
    write_line_fd(fd, "  --emit-pcc <cert.lean>      Emit Lean 4 Binary PCC certificate");
    write_line_fd(fd, "  --no-elide-notrap           Disable NoTrap elision");
    write_line_fd(fd, "");
    write_line_fd(fd, "Standalone & Utility Commands:");
    write_line_fd(fd, "  --replay <file.ndjson>...   Replay NDJSON through --kernel <list> without compiling");
    write_line_fd(fd, "  --replay-owed <store_dir>   Audit & replay owed accelerated receipts against external Lean");
    write_line_fd(fd, "  --leaves <file.tl|tl.toml>  Report proof obligation leaves");
    write_line_fd(fd, "  --precheck <file.ndjson>    Run pure-L0 NDJSON wire precheck");
    write_line_fd(fd, "  --bench-accel-1000          Benchmark native PCB & reflective accelerators (pin-checked)");
    write_line_fd(fd, "  --parity-14                 Verify 14/14 adversarial certificate parity (pin-checked)");
    write_line_fd(fd, "  --blake3 <file>             Print 64-hex BLAKE3 digest of <file>");
    write_line_fd(fd, "  --help | -h                 Print this help message");
}

/// Writes a CLI usage error message and usage summary to `STDERR` and returns exit status `1`.
fn tlc_usage_err(msg: &str) -> u8 with World + div {
    write_line_fd(STDERR, msg);
    tlc_write_usage(STDERR);
    1u8
}

/// Returns `true` iff `s` begins with `'-'`.
fn tlc_is_flag(s: &str) -> bool {
    let bs = s.as_bytes();
    bs.len() > 0usize && bs[0usize] == b'-'
}

/// Parses a non-empty unsigned ASCII decimal integer string into `usize` without overflow.
fn tlc_parse_usize_dec(s: &str) -> Option<usize> {
    let bs = s.as_bytes();
    if bs.len() == 0usize {
        return Option::None;
    }
    let mut acc: usize = 0usize;
    for i in 0usize..bs.len() {
        let b = bs[i];
        if b < b'0' || b > b'9' {
            return Option::None;
        }
        let digit: usize = (b - b'0') as usize;
        if acc > (usize::MAX - digit) / 10usize {
            return Option::None;
        }
        acc = (acc * 10usize) + digit;
    }
    Option::Some(acc)
}

/// Collects process arguments from `std::os::env::args()` into validated UTF-8 `String`s.
fn tlc_collect_argv() -> Result<Vec<String>, String> with World + Alloc {
    let mut it = env::args();
    let n = it.len();
    let max_bytes: usize = isize::MAX.cast_unsigned();
    let mut out: Vec<String> = Vec::with_capacity(n);
    for _i in 0usize..n {
        match it.next() {
            Option::None => break,
            Option::Some(raw) => {
                if raw.len() > max_bytes {
                    return Result::Err(String::from_str("error: command-line argument exceeds maximum size"));
                }
                let mut bytes: Vec<u8> = Vec::with_capacity(raw.len());
                bytes.extend_from_slice(raw);
                match String::from_utf8(bytes) {
                    Result::Ok(s) => out.push(s),
                    Result::Err(_) => {
                        return Result::Err(String::from_str("error: command-line argument is not valid UTF-8"));
                    }
                }
            }
        }
    }
    Result::Ok(out)
}

/// Compiles a standalone `.tl` file under `--no-verify -o <out.o>` with `proved_hash = Option::None`
/// (retaining every checked arithmetic and bounds `brk` trap per Rule 1 — zero silent UB).
fn compile_standalone_no_verify_to_obj(
    file_path: &str,
    out_path: &str,
) -> (String, u8) with Alloc + div + trap + World {
    let src = match fs_read(file_path) {
        Result::Ok(b) => b,
        Result::Err(_) => {
            let mut m = String::from_str("error: failed to read standalone source: ");
            m.push_str(file_path);
            return (m, 1u8);
        }
    };
    let fid = FileId::from_raw(0u32);
    let mut ast = AstArena::new();
    let ast_file = match pcc_parse_src_into_arena(fid, src.as_slice(), &mut ast) {
        Option::Some(af) => af,
        Option::None => return (String::from_str("error: parse failed"), 1u8),
    };
    let src_str = match String::from_utf8(src.clone()) {
        Result::Ok(s) => s,
        Result::Err(_) => String::new(),
    };
    let mut cg_srcs: Vec<String> = Vec::with_capacity(1usize);
    cg_srcs.push(src_str.clone());
    let mut cg_files: Vec<AstFile> = Vec::with_capacity(1usize);
    cg_files.push(ast_file);

    let (prelude_tab, tactic_scope) = pcc_build_prelude();
    let cfg = CfgEnv {
        target_arch: String::from_str("aarch64"),
        target_os: String::from_str("macos"),
        is_test: false,
    };
    let mut resolver = Resolver::new(CrateId::LOCAL, prelude_tab, tactic_scope, cfg);
    resolver.register_source(fid, src_str);
    let mut tc = TypeChecker::new();
    tc.register_source(fid, cg_srcs[0usize].clone());
    pcc_seed_standalone_extern_enums(file_path, cg_srcs[0usize].as_str(), &cg_files[0usize], &ast, &mut resolver, &mut tc);
    let mut res_map = handle {
        resolver.resolve_crate(cg_files.as_slice(), &ast)
    } with {
        Diag::report(_d) => { resume }
    };
    pcc_seed_lang_items(&mut res_map);

    let types = handle {
        tc.check_crate(cg_files.as_slice(), &ast, &res_map)
    } with {
        Diag::report(_d) => { resume }
    };

    let fdigest = blake3_hash(src.as_slice());
    let hir = lower_crate_to_hir(
        String::from_str("standalone"),
        fdigest,
        src.as_slice(),
        cg_files.as_slice(),
        &ast,
        &res_map,
        &types,
    );
    let core_out = handle {
        handle {
            elaborate_crate_to_core0(&hir)
        } with {
            Steps::tick(_n) => { resume }
        }
    } with {
        Diag::report(_d) => { resume }
    };
    let empty_sites: Vec<(door::types::FunId, u32, DeclHash)> = Vec::new();
    let comp = compile_core_to_a64_macho(
        &core_out,
        Vec::new(),
        empty_sites.as_slice(),
    );
    if !comp.err.is_empty() {
        let mut m = String::from_str("error: standalone codegen failed: ");
        m.push_str(comp.err.as_str());
        return (m, 4u8);
    }
    if let Result::Err(_) = fs_write(out_path, comp.obj_bytes.as_slice()) {
        let mut m = String::from_str("error: failed to write Mach-O object: ");
        m.push_str(out_path);
        return (m, 4u8);
    }
    let mut line = String::from_str("ok=1 mode=no-verify file=");
    line.push_str(file_path);
    line.push_str(" funs=");
    push_u64_dec(&mut line, comp.fun_count as u64);
    line.push_str(" insns=");
    push_u64_dec(&mut line, comp.total_insns as u64);
    line.push_str(" brks=");
    push_u64_dec(&mut line, comp.total_brks as u64);
    line.push_str(" mir_ok=");
    push_u64_dec(&mut line, comp.mir_funs_ok as u64);
    line.push_str(" notrap_facts=");
    push_u64_dec(&mut line, comp.notrap_facts_cited as u64);
    line.push_str(" obj_bytes=");
    push_u64_dec(&mut line, comp.obj_bytes.len() as u64);
    (line, 0u8)
}

/// Executes `--no-verify` (and hidden compatibility alias `--no-certify`):
/// ALWAYS runs full front-end type/loan/borrow/effect checking first, and if an output
/// path is specified, emits ARM64 Mach-O `.o` or portable ISO C99 (`-o` / `--emit-obj` / `--target`).
fn tlc_exec_no_verify(
    manifest: &str,
    out_path: &str,
    target_val: &str,
    extra_mod: &str,
    extra_file: &str,
    entry_path: &str,
    sym_name: &str,
    crate_f: &str,
    phase_f: &str,
    code_f: &str,
    sample_limit: usize,
) -> u8 with Alloc + div + trap + World {
    let is_c_target = target_val == "c";
    let is_c_dir_target = target_val == "c-dir";
    if !target_val.is_empty() && !is_c_target && !is_c_dir_target && target_val != "aarch64-macos" {
        let mut msg = String::from_str("error: unsupported `--target` value (expected `c`, `c-dir`, or `aarch64-macos`): ");
        msg.push_str(target_val);
        return tlc_usage_err(msg.as_str());
    }

    // Typechecking ALWAYS runs (#1)!
    if out_path.is_empty() {
        let (out, rc) = crate::ws_check::ws_check_entry(
            manifest,
            crate_f,
            phase_f,
            code_f,
            sample_limit,
        );
        write_line_fd(STDOUT, out.as_str());
        return rc;
    }

    if extra_file.is_empty() {
        let (chk_out, chk_rc) = crate::ws_check::ws_check_entry(
            manifest,
            crate_f,
            phase_f,
            code_f,
            sample_limit,
        );
        if chk_rc != 0u8 {
            write_line_fd(STDERR, chk_out.as_str());
            return chk_rc;
        }
    }

    // Standalone `.tl` files MUST compile ONLY that file (never fall back to cwd's `tl.toml`)!
    if !is_manifest_path(manifest) && extra_file.is_empty() {
        if is_c_target || is_c_dir_target {
            return tlc_usage_err("error: `--target c` / `--target c-dir` requires a `tl.toml` workspace manifest (standalone `.tl` not supported)");
        }
        let (out, rc) = compile_standalone_no_verify_to_obj(manifest, out_path);
        if rc == 0u8 {
            write_line_fd(STDOUT, out.as_str());
        } else {
            write_line_fd(STDERR, out.as_str());
        }
        return rc;
    }

    let (out, rc) = if is_c_dir_target {
        run_no_certify_emit_c_dir_cli(
            manifest,
            extra_mod,
            extra_file,
            entry_path,
            sym_name,
            out_path,
        )
    } else if is_c_target {
        run_no_certify_emit_c_cli(
            manifest,
            extra_mod,
            extra_file,
            entry_path,
            sym_name,
            out_path,
        )
    } else {
        run_no_certify_emit_obj_cli(
            manifest,
            extra_mod,
            extra_file,
            entry_path,
            sym_name,
            out_path,
        )
    };
    if rc == 0u8 {
        write_line_fd(STDOUT, out.as_str());
    } else {
        write_line_fd(STDERR, out.as_str());
    }
    rc
}

fn str_contains_sub(hay: &str, needle: &str) -> bool {
    let hb = hay.as_bytes();
    let nb = needle.as_bytes();
    if nb.is_empty() {
        return true;
    }
    if nb.len() > hb.len() {
        return false;
    }
    let lim = hb.len() - nb.len() + 1usize;
    for i in 0usize..lim {
        let mut ok = true;
        for j in 0usize..nb.len() {
            if hb[i + j] != nb[j] {
                ok = false;
                break;
            }
        }
        if ok {
            return true;
        }
    }
    false
}

/// Executes multi-file `--file <subpath>` CIC verification under (`--kernel`, `--ndjson`/`--no-ndjson`).
fn tlc_exec_spec_bundle(
    target: &str,
    filters: &[String],
    base_path_in: &str,
    store_dir: &str,
    unit_out_in: &str,
    merged_out_in: &str,
    kernel_mask: u8,
    emit_ndjson: bool,
) -> u8 with Alloc + div + trap + World {
    let base_path = if !base_path_in.is_empty() {
        String::from_str(base_path_in)
    } else {
        String::from_str("tcb/checker/base/init_closure.ndjson")
    };
    let unit_out = if !emit_ndjson {
        String::new()
    } else if !unit_out_in.is_empty() {
        String::from_str(unit_out_in)
    } else {
        tlc_default_ndjson_path(target, "")
    };
    let mut tmp_merged_created = false;
    let merged_out = if !emit_ndjson {
        String::new()
    } else if !merged_out_in.is_empty() {
        String::from_str(merged_out_in)
    } else if (kernel_mask & KERNEL_NANODA) != 0u8 {
        tmp_merged_created = true;
        let mut mp = unit_out.clone();
        mp.push_str(".merged.ndjson");
        mp
    } else {
        String::new()
    };

    let t0 = pcc_now_ns();
    let mut ast = AstArena::new();
    let mut srcs: Vec<String> = Vec::new();
    let mut files: Vec<AstFile> = Vec::new();
    let mut crate_label = String::from_str("spec");
    let (hirs, core_outs): (Vec<HirArena>, Vec<CoreElabOutput>) = if is_manifest_path(target) {
        let ws = match load_workspace(target) {
            Result::Ok(w) => w,
            Result::Err(err) => {
                let mut line = String::from_str("PROVE_SPEC target=");
                line.push_str(target);
                line.push_str(" verdict=load_err detail=");
                line.push_str(err.as_str());
                write_line_fd(STDERR, line.as_str());
                return 1u8;
            }
        };
        let root_idx = ws.root_crate_idx;
        let root_crate = &ws.crates[root_idx];
        crate_label = root_crate.name.clone();
        let mut chosen_idxs: Vec<usize> = Vec::new();
        if filters.len() > 0usize {
            for fi_f in 0usize..filters.len() {
                for i in 0usize..root_crate.files.len() {
                    if str_contains_sub(root_crate.files[i].path.as_str(), filters[fi_f].as_str()) {
                        let mut dup = false;
                        for k in 0usize..chosen_idxs.len() {
                            if chosen_idxs[k] == i {
                                dup = true;
                                break;
                            }
                        }
                        if !dup {
                            chosen_idxs.push(i);
                        }
                    }
                }
            }
        } else {
            for i in 0usize..root_crate.files.len() {
                chosen_idxs.push(i);
            }
        }
        for ci in 0usize..chosen_idxs.len() {
            let fid = FileId::from_raw(u32::truncate(ci));
            let src_str = root_crate.files[chosen_idxs[ci]].source.clone();
            match pcc_parse_src_into_arena(fid, src_str.as_bytes(), &mut ast) {
                Option::Some(af) => {
                    srcs.push(src_str);
                    files.push(af);
                }
                Option::None => {
                    write_line_fd(STDERR, "PROVE_SPEC verdict=parse_err detail=module parse failed");
                    return 1u8;
                }
            }
        }
        let crate_items = pcc_build_crate_item_index(&ws);
        let mut ext_type_env = WorkspaceTypeEnv::new();
        let mut ext_own_map = ExternOwnershipMap::new();
        let _ = ws_collect_workspace_lang_items(&ws, &mut ext_type_env, &mut ext_own_map);
        let n_files = if srcs.len() < files.len() { srcs.len() } else { files.len() };
        let mut hirs_m: Vec<HirArena> = Vec::with_capacity(n_files);
        let mut core_outs_m: Vec<CoreElabOutput> = Vec::with_capacity(n_files);
        for fi in 0usize..n_files {
            let fbytes = srcs[fi].as_bytes();
            let one_file = [pcc_clone_ast_file(&files[fi])];
            let (ptab, tscope) = pcc_build_prelude();
            let cfg_f = CfgEnv {
                target_arch: String::from_str("aarch64"),
                target_os: String::from_str("macos"),
                is_test: false,
            };
            let mut res_f = Resolver::new(root_crate.crate_id, ptab, tscope, cfg_f);
            pcc_populate_resolver_from_ws(&mut res_f, &ws, &crate_items, root_idx);
            let mut tc_f = TypeChecker::new();
            res_f.register_source(one_file[0usize].file, srcs[fi].clone());
            tc_f.register_source(one_file[0usize].file, srcs[fi].clone());
            pcc_seed_standalone_extern_enums(target, srcs[fi].as_str(), &one_file[0usize], &ast, &mut res_f, &mut tc_f);
            let mut rm_f = handle {
                res_f.resolve_crate(&one_file, &ast)
            } with {
                Diag::report(_d) => { resume }
            };
            pcc_seed_lang_items(&mut rm_f);
            let ty_f = handle {
                tc_f.check_crate_with_env(&one_file, &ast, &rm_f, &ext_type_env)
            } with {
                Diag::report(_d) => { resume }
            };
            let h_fi = lower_crate_to_hir(
                crate_label.clone(),
                blake3_hash(fbytes),
                fbytes,
                &one_file,
                &ast,
                &rm_f,
                &ty_f,
            );
            let co_fi = handle {
                handle {
                    elaborate_crate_to_core0(&h_fi)
                } with {
                    Diag::report(_d) => { resume }
                }
            } with {
                Steps::tick(_n) => { resume }
            };
            hirs_m.push(h_fi);
            core_outs_m.push(co_fi);
        }
        (hirs_m, core_outs_m)
    } else {
        let src_str = match fs_read_to_string(target) {
            Result::Ok(s) => s,
            Result::Err(_) => {
                write_line_fd(STDERR, "PROVE_SPEC verdict=io_err detail=failed to read file");
                return 1u8;
            }
        };
        let fid = FileId::from_raw(0u32);
        match pcc_parse_src_into_arena(fid, src_str.as_bytes(), &mut ast) {
            Option::Some(af) => {
                srcs.push(src_str);
                files.push(af);
            }
            Option::None => {
                write_line_fd(STDERR, "PROVE_SPEC verdict=parse_err detail=file parse failed");
                return 1u8;
            }
        }
        let (prelude_tab, tactic_scope) = pcc_build_prelude();
        let cfg = CfgEnv {
            target_arch: String::from_str("aarch64"),
            target_os: String::from_str("macos"),
            is_test: false,
        };
        let mut resolver = Resolver::new(CrateId::ROOT, prelude_tab, tactic_scope, cfg);
        resolver.register_source(fid, srcs[0usize].clone());
        let mut tc = TypeChecker::new();
        tc.register_source(fid, srcs[0usize].clone());
        pcc_seed_standalone_extern_enums(target, srcs[0usize].as_str(), &files[0usize], &ast, &mut resolver, &mut tc);
        let mut rm = handle {
            resolver.resolve_crate(files.as_slice(), &ast)
        } with {
            Diag::report(_d) => { resume }
        };
        pcc_seed_lang_items(&mut rm);
        let ty = handle {
            tc.check_crate(files.as_slice(), &ast, &rm)
        } with {
            Diag::report(_d) => { resume }
        };
        let fbytes = srcs[0usize].as_bytes();
        let one_file = [pcc_clone_ast_file(&files[0usize])];
        let h_0 = lower_crate_to_hir(
            crate_label.clone(),
            blake3_hash(fbytes),
            fbytes,
            &one_file,
            &ast,
            &rm,
            &ty,
        );
        let co_0 = handle {
            handle {
                elaborate_crate_to_core0(&h_0)
            } with {
                Diag::report(_d) => { resume }
            }
        } with {
            Steps::tick(_n) => { resume }
        };
        let mut hirs_s: Vec<HirArena> = Vec::with_capacity(1usize);
        let mut core_outs_s: Vec<CoreElabOutput> = Vec::with_capacity(1usize);
        hirs_s.push(h_0);
        core_outs_s.push(co_0);
        (hirs_s, core_outs_s)
    };
    let check_us = pcc_now_ns().saturating_sub(t0) / 1000u64;

    let t_elab0 = pcc_now_ns();
    let unit_ns = pcc_sanitize_unit_ns(target);
    let run_internal = (kernel_mask & KERNEL_INTERNAL) != 0u8;
    let need_merged = (emit_ndjson && !merged_out.is_empty())
        || (kernel_mask & KERNEL_NANODA) != 0u8
        || !store_dir.is_empty();

    let mut base_bs_opt: Option<Vec<u8>> = Option::None;
    let mut base_sp_opt: Option<PinnedBaseSpec> = Option::None;
    let mut base_dig = Digest::ZERO;
    if !base_path.is_empty() && (run_internal || need_merged) {
        match load_base_ndjson(base_path.as_str()) {
            Result::Ok((bb, sp)) => {
                let mut bh = std::tools::blake3::Hasher::new();
                bh.update_u64_le(sp.ndjson_sha256.w0);
                bh.update_u64_le(sp.ndjson_sha256.w1);
                bh.update_u64_le(sp.ndjson_sha256.w2);
                bh.update_u64_le(sp.ndjson_sha256.w3);
                bh.update_u64_le(sp.ndjson_records_count);
                base_dig = bh.finalize();
                base_bs_opt = Option::Some(bb);
                base_sp_opt = Option::Some(sp);
            }
            Result::Err(_) => {
                write_line_fd(STDERR, "PROVE_SPEC verdict=base_err detail=failed to load base");
                return 1u8;
            }
        }
    }

    let ps_key_hex = if !store_dir.is_empty() {
        pcc_compute_spec_store_key("spec", unit_ns.as_str(), &base_dig, srcs.as_slice())
    } else {
        String::new()
    };

    let mut report_inducts: usize = 0usize;
    let mut report_defs: usize = 0usize;
    let mut report_laws: usize = 0usize;
    let mut report_helpers: usize = 0usize;
    let mut elab_us: u64 = 0u64;
    let mut kernel_us: u64 = 0u64;
    let mut hit_spec_store = false;

    if !store_dir.is_empty() {
        if let Result::Ok(Option::Some(blob)) = pcc_spec_store_load(store_dir, "spec", ps_key_hex.as_str()) {
            let mut ok_hit = true;
            if let Option::Some(base_bs) = &base_bs_opt {
                let mut full: Vec<u8> = Vec::with_capacity(base_bs.len() + blob.merged_suffix.len());
                full.extend_from_slice(base_bs.as_slice());
                full.extend_from_slice(blob.merged_suffix.as_slice());
                if run_internal {
                    let tk0 = pcc_now_ns();
                    let (pc_ok, _pc_detail, _, _, _) = run_precheck_ndjson_bytes(full.as_slice());
                    if !pc_ok {
                        ok_hit = false;
                    } else if let Result::Err(_kerr) = kernel_check_closed_stream(full.as_slice()) {
                        ok_hit = false;
                    }
                    kernel_us = pcc_now_ns().saturating_sub(tk0) / 1000u64;
                }
                if ok_hit && emit_ndjson && !merged_out.is_empty() {
                    let _ = fs_write(merged_out.as_str(), full.as_slice());
                }
            }
            if ok_hit {
                hit_spec_store = true;
                report_inducts = blob.inducts as usize;
                report_defs = blob.defs as usize;
                report_laws = blob.laws as usize;
                report_helpers = blob.helpers as usize;
                if emit_ndjson && !unit_out.is_empty() {
                    let _ = fs_write(unit_out.as_str(), blob.unit_bytes.as_slice());
                }
            } else {
                let bad_p = pcc_spec_store_path(store_dir, "spec", ps_key_hex.as_str());
                let _ = fs_remove_file(bad_p.as_str());
                write_line_fd(STDERR, "PROVE_SPEC verdict=store_tamper detail=tampered cached proof rejected by kernel");
                return 1u8;
            }
        }
    }

    if !hit_spec_store {
        let mut ctx = SpecElabCtx::new(unit_ns.as_str());
        let report = match elaborate_ast_crate_spec_only(&mut ctx, srcs.as_slice(), files.as_slice(), &ast, hirs.as_slice(), core_outs.as_slice()) {
            Result::Ok(r) => r,
            Result::Err(err) => {
                elab_us = pcc_now_ns().saturating_sub(t_elab0) / 1000u64;
                let mut line = String::from_str("PROVE_SPEC target=");
                line.push_str(target);
                line.push_str(" check_us=");
                push_u64_dec(&mut line, check_us);
                line.push_str(" elab_us=");
                push_u64_dec(&mut line, elab_us);
                line.push_str(" verdict=reject detail=");
                line.push_str(err.message().as_str());
                write_line_fd(STDERR, line.as_str());
                return 1u8;
            }
        };
        elab_us = pcc_now_ns().saturating_sub(t_elab0) / 1000u64;
        report_inducts = report.inductives_emitted;
        report_defs = report.defs_emitted;
        report_laws = report.laws_proved;
        report_helpers = report.helper_thms_emitted;

        let budget = ExportBudget {
            machine_insns: 1u64,
            max_records_per_insn: 40u64,
            max_nat_bits: 4096usize,
            enforce_insn_cap: false,
        };

        let b_bs_opt: Option<&[u8]> = match &base_bs_opt { Option::Some(v) => Option::Some(v.as_slice()), Option::None => Option::None };
        let b_sp_opt: Option<&PinnedBaseSpec> = match &base_sp_opt { Option::Some(s) => Option::Some(s), Option::None => Option::None };
        let (unit_bytes, suffix_bytes, _, _, kus) = match pcc_export_and_check_spec(
            &ctx,
            &budget,
            emit_ndjson,
            unit_out.as_str(),
            merged_out.as_str(),
            need_merged,
            run_internal,
            b_bs_opt,
            b_sp_opt,
        ) {
            Result::Ok(v) => v,
            Result::Err(err) => return pcc_write_spec_err(target, "kernel_reject", err.as_str(), 1u8),
        };
        kernel_us = kus;

        if !store_dir.is_empty() {
            let empty_sites: Vec<(door::types::FunId, u32, DeclHash)> = Vec::new();
            pcc_spec_store_save(
                store_dir,
                "spec",
                ps_key_hex.as_str(),
                u32::truncate(report_inducts),
                u32::truncate(report_defs),
                u32::truncate(report_laws),
                u32::truncate(report_helpers),
                0u32,
                u32::truncate(report_laws + report_helpers),
                unit_bytes.as_slice(),
                suffix_bytes.as_slice(),
                empty_sites.as_slice(),
            );
        }
    }

    if (kernel_mask & KERNEL_LEAN) != 0u8 {
        if let Result::Err(err) = tlc_run_external_lean_replay(base_path.as_str(), false, unit_out.as_str()) {
            if tmp_merged_created {
                let _ = fs_remove_file(merged_out.as_str());
            }
            return pcc_write_spec_err(target, "kernel_reject", err.as_str(), 4u8);
        }
    }
    if (kernel_mask & KERNEL_NANODA) != 0u8 {
        if let Result::Err(err) = tlc_run_external_nanoda_replay(merged_out.as_str()) {
            if tmp_merged_created {
                let _ = fs_remove_file(merged_out.as_str());
            }
            return pcc_write_spec_err(target, "kernel_reject", err.as_str(), 4u8);
        }
    }
    if tmp_merged_created {
        let _ = fs_remove_file(merged_out.as_str());
    }

    let mut out = String::from_str("PROVE_SPEC target=");
    out.push_str(target);
    out.push_str(" files=");
    push_u64_dec(&mut out, files.len() as u64);
    out.push_str(" inducts=");
    push_u64_dec(&mut out, report_inducts as u64);
    out.push_str(" defs=");
    push_u64_dec(&mut out, report_defs as u64);
    out.push_str(" laws=");
    push_u64_dec(&mut out, report_laws as u64);
    out.push_str(" helpers=");
    push_u64_dec(&mut out, report_helpers as u64);
    out.push_str(" check_us=");
    push_u64_dec(&mut out, check_us);
    out.push_str(" elab_us=");
    push_u64_dec(&mut out, elab_us);
    out.push_str(" kernel_us=");
    push_u64_dec(&mut out, kernel_us);
    out.push_str(" kernels=");
    out.push_str(tlc_format_kernel_mask(kernel_mask).as_str());
    out.push_str(" ndjson=");
    if emit_ndjson {
        out.push_str(unit_out.as_str());
    } else {
        out.push_str("none");
    }
    out.push_str(" verdict=pass");
    write_line_fd(STDOUT, out.as_str());
    0u8
}

/// Dispatches `--replay <file.ndjson>... [--base <init_closure.ndjson> | --base-mode] [--kernel <list>]`.
fn tlc_dispatch_replay(args: &Vec<String>, start_idx: usize) -> u8 with Alloc + div + World {
    let mut base_path = String::new();
    let mut base_mode = false;
    let mut kernel_mask: u8 = KERNEL_INTERNAL;
    let mut files: Vec<String> = Vec::new();
    let mut idx: usize = start_idx;
    while idx < args.len()
        decreases args.len() - idx
    {
        let arg = args[idx].as_str();
        if arg == "--base" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `--base` requires a path");
            }
            base_path = args[idx + 1usize].clone();
            idx += 2usize;
        } else if arg == "--base-mode" {
            base_mode = true;
            idx += 1usize;
        } else if arg == "--kernel" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `--kernel` requires a kernel list");
            }
            match tlc_parse_kernel_list(args[idx + 1usize].as_str()) {
                Result::Ok(m) => kernel_mask = m,
                Result::Err(e) => return tlc_usage_err(e.as_str()),
            }
            idx += 2usize;
        } else if tlc_is_flag(arg) {
            let mut msg = String::from_str("error: unknown option for `--replay`: ");
            msg.push_str(arg);
            return tlc_usage_err(msg.as_str());
        } else {
            files.push(args[idx].clone());
            idx += 1usize;
        }
    }
    if files.len() == 0usize {
        return tlc_usage_err("error: `--replay` requires at least one `.ndjson` file");
    }
    if (kernel_mask & KERNEL_NONE) != 0u8 {
        return tlc_usage_err("error: `--replay` cannot be combined with `--kernel none`");
    }
    if (kernel_mask & KERNEL_NANODA) != 0u8 && !base_path.is_empty() {
        return tlc_usage_err("error: `--replay --kernel nanoda` requires a closed NDJSON stream (omit `--base`)");
    }

    let mut all_ok = true;

    if (kernel_mask & KERNEL_INTERNAL) != 0u8 {
        if !base_path.is_empty() {
            let base_bs = match fs_read(base_path.as_str()) {
                Result::Ok(b) => b,
                Result::Err(_) => {
                    let mut err = String::from_str("KERNEL_BASE file=");
                    err.push_str(base_path.as_str());
                    err.push_str(" verdict=reject detail=failed to read base file");
                    write_line_fd(STDOUT, err.as_str());
                    return 1u8;
                }
            };
            let t0 = pcc_now_ns();
            let (mut kenv, brep) = match kernel_load_base(base_bs.as_slice(), true) {
                Result::Ok(p) => p,
                Result::Err(msg) => {
                    let dt_us = pcc_now_ns().saturating_sub(t0) / 1000u64;
                    let mut err = String::from_str("KERNEL_BASE file=");
                    err.push_str(base_path.as_str());
                    err.push_str(" us=");
                    push_u64_dec(&mut err, dt_us);
                    err.push_str(" verdict=reject detail=");
                    err.push_str(msg.as_str());
                    write_line_fd(STDOUT, err.as_str());
                    return 1u8;
                }
            };
            let base_us = pcc_now_ns().saturating_sub(t0) / 1000u64;
            let mut bline = String::from_str("KERNEL_BASE file=");
            bline.push_str(base_path.as_str());
            bline.push_str(" decls=");
            push_u64_dec(&mut bline, brep.decl_records);
            bline.push_str(" consts=");
            push_u64_dec(&mut bline, brep.base_consts as u64);
            bline.push_str(" us=");
            push_u64_dec(&mut bline, base_us);
            bline.push_str(" verdict=accept");
            write_line_fd(STDOUT, bline.as_str());

            for fi in 0usize..files.len() {
                let fp = files[fi].as_str();
                let ubs = match fs_read(fp) {
                    Result::Ok(b) => b,
                    Result::Err(_) => {
                        let mut ln = String::from_str("KERNEL_CHECK file=");
                        ln.push_str(fp);
                        ln.push_str(" mode=unit verdict=reject detail=failed to read unit file");
                        write_line_fd(STDOUT, ln.as_str());
                        all_ok = false;
                        continue;
                    }
                };
                let tu0 = pcc_now_ns();
                match kernel_check_unit_on_env(&mut kenv, ubs.as_slice()) {
                    Result::Ok(rep) => {
                        let dt = pcc_now_ns().saturating_sub(tu0) / 1000u64;
                        let mut ln = String::from_str("KERNEL_CHECK file=");
                        ln.push_str(fp);
                        ln.push_str(" mode=unit decls=");
                        push_u64_dec(&mut ln, rep.decl_records);
                        ln.push_str(" base=");
                        push_u64_dec(&mut ln, rep.base_consts as u64);
                        ln.push_str(" unit=");
                        push_u64_dec(&mut ln, rep.unit_consts as u64);
                        ln.push_str(" us=");
                        push_u64_dec(&mut ln, dt);
                        ln.push_str(" verdict=accept");
                        write_line_fd(STDOUT, ln.as_str());
                    }
                    Result::Err(msg) => {
                        let dt = pcc_now_ns().saturating_sub(tu0) / 1000u64;
                        let mut ln = String::from_str("KERNEL_CHECK file=");
                        ln.push_str(fp);
                        ln.push_str(" mode=unit us=");
                        push_u64_dec(&mut ln, dt);
                        ln.push_str(" verdict=reject detail=");
                        ln.push_str(msg.as_str());
                        write_line_fd(STDOUT, ln.as_str());
                        all_ok = false;
                    }
                }
            }
        } else {
            for fi in 0usize..files.len() {
                let fp = files[fi].as_str();
                let bs = match fs_read(fp) {
                    Result::Ok(b) => b,
                    Result::Err(_) => {
                        let mut ln = String::from_str("KERNEL_CHECK file=");
                        ln.push_str(fp);
                        ln.push_str(" mode=closed verdict=reject detail=failed to read file");
                        write_line_fd(STDOUT, ln.as_str());
                        all_ok = false;
                        continue;
                    }
                };
                let t0 = pcc_now_ns();
                let res = if base_mode {
                    match kernel_load_base(bs.as_slice(), true) {
                        Result::Ok((_, rep)) => Result::Ok(rep),
                        Result::Err(e) => Result::Err(e),
                    }
                } else {
                    kernel_check_closed_stream(bs.as_slice())
                };
                let dt = pcc_now_ns().saturating_sub(t0) / 1000u64;
                match res {
                    Result::Ok(rep) => {
                        let mut ln = String::from_str("KERNEL_CHECK file=");
                        ln.push_str(fp);
                        ln.push_str(if base_mode { " mode=base decls=" } else { " mode=closed decls=" });
                        push_u64_dec(&mut ln, rep.decl_records);
                        ln.push_str(" consts=");
                        push_u64_dec(&mut ln, rep.base_consts as u64);
                        ln.push_str(" lines=");
                        push_u64_dec(&mut ln, rep.total_lines);
                        ln.push_str(" us=");
                        push_u64_dec(&mut ln, dt);
                        ln.push_str(" verdict=accept");
                        write_line_fd(STDOUT, ln.as_str());
                    }
                    Result::Err(msg) => {
                        let mut ln = String::from_str("KERNEL_CHECK file=");
                        ln.push_str(fp);
                        ln.push_str(if base_mode { " mode=base us=" } else { " mode=closed us=" });
                        push_u64_dec(&mut ln, dt);
                        ln.push_str(" verdict=reject detail=");
                        ln.push_str(msg.as_str());
                        write_line_fd(STDOUT, ln.as_str());
                        all_ok = false;
                    }
                }
            }
        }
    }

    if (kernel_mask & KERNEL_LEAN) != 0u8 {
        for fi in 0usize..files.len() {
            let fp = files[fi].as_str();
            if let Result::Err(msg) = tlc_run_external_lean_replay(base_path.as_str(), base_mode, fp) {
                let mut ln = String::from_str("REPLAY_LEAN file=");
                ln.push_str(fp);
                ln.push_str(" verdict=reject detail=");
                ln.push_str(msg.as_str());
                write_line_fd(STDERR, ln.as_str());
                all_ok = false;
            }
        }
    }

    if (kernel_mask & KERNEL_NANODA) != 0u8 {
        for fi in 0usize..files.len() {
            let fp = files[fi].as_str();
            if let Result::Err(msg) = tlc_run_external_nanoda_replay(fp) {
                let mut ln = String::from_str("REPLAY_NANODA file=");
                ln.push_str(fp);
                ln.push_str(" verdict=reject detail=");
                ln.push_str(msg.as_str());
                write_line_fd(STDERR, ln.as_str());
                all_ok = false;
            }
        }
    }

    if all_ok { 0u8 } else { 1u8 }
}

/// Dispatches `--leaves <file.tl|tl.toml>`.
fn tlc_dispatch_leaves(args: &Vec<String>, start_idx: usize) -> u8 with Alloc + div + trap + World {
    if start_idx >= args.len() {
        return tlc_usage_err("error: `--leaves` requires a `.tl` file or `tl.toml` manifest");
    }
    if (start_idx + 1usize) < args.len() {
        return tlc_usage_err("error: unexpected extra argument for `--leaves`");
    }
    let fp = args[start_idx].as_str();
    if tlc_is_flag(fp) {
        let mut msg = String::from_str("error: unknown option for `--leaves`: ");
        msg.push_str(fp);
        return tlc_usage_err(msg.as_str());
    }
    let (out, rc) = pcc_cli_entry(MODE_LEAVES, fp, "", "", "", "", "", "", false, KERNEL_NONE, false);
    write_line_fd(STDOUT, out.as_str());
    rc
}

/// Dispatches `--blake3 <file>`, printing its lowercase 64-hex BLAKE3 digest to `STDOUT`.
fn tlc_dispatch_blake3(args: &Vec<String>, start_idx: usize) -> u8 with Alloc + div + World {
    if start_idx >= args.len() {
        return tlc_usage_err("error: `--blake3` requires a file path");
    }
    if (start_idx + 1usize) < args.len() {
        return tlc_usage_err("error: unexpected extra argument for `--blake3`");
    }
    let file_path = args[start_idx].as_str();
    if tlc_is_flag(file_path) {
        let mut msg = String::from_str("error: unknown option for `--blake3`: ");
        msg.push_str(file_path);
        return tlc_usage_err(msg.as_str());
    }
    match fs_read(file_path) {
        Result::Ok(bytes) => {
            let dig = blake3_hash(bytes.as_slice());
            let hex = digest_to_hex(&dig);
            write_line_fd(STDOUT, hex.as_str());
            0u8
        }
        Result::Err(_) => {
            let mut err = String::from_str("error: failed to read file: ");
            err.push_str(file_path);
            write_line_fd(STDERR, err.as_str());
            1u8
        }
    }
}

/// Unified orthogonal CLI parser for `tlc <file.tl|tl.toml> [OPTIONS]` and `--no-verify`.
fn tlc_dispatch_unified(args: &Vec<String>, start_idx: usize) -> u8 with Alloc + div + trap + World {
    let mut no_verify = false;
    let mut emit_ndjson = true;
    let mut ndjson_explicit = false;
    let mut no_ndjson = false;
    let mut kernel_mask: u8 = KERNEL_INTERNAL;
    let mut kernel_explicit = false;
    let mut base_path = String::new();
    let mut store_dir = String::new();
    let mut pins_path = String::new();
    let mut ndjson_out = String::new();
    let mut merged_out = String::new();
    let mut positional = String::new();
    let mut emit_obj_val = String::new();
    let mut dash_o_val = String::new();
    let mut target_val = String::new();
    let mut pcc_out = String::new();
    let mut no_elide_notrap = false;
    let mut filters: Vec<String> = Vec::new();
    let mut crate_f = String::new();
    let mut phase_f = String::new();
    let mut code_f = String::new();
    let mut sample_limit: usize = 16usize;
    let mut extra_mod = String::new();
    let mut extra_file = String::new();
    let mut entry_path = String::new();
    let mut sym_name = String::from_str("tl_main");

    let mut idx: usize = start_idx;
    while idx < args.len()
        decreases args.len() - idx
    {
        let arg = args[idx].as_str();
        if arg == "--help" || arg == "-h" {
            tlc_write_usage(STDOUT);
            return 0u8;
        } else if arg == "--check" || arg == "--prove" || arg == "--fast-cert"
            || arg == "--verify-lean" || arg == "--prove-spec" || arg == "--kernel-check"
            || arg == "--emit-ndjson" || arg == "--emit-merged"
        {
            let mut msg = String::from_str("error: retired legacy flag: ");
            msg.push_str(arg);
            return tlc_usage_err(msg.as_str());
        } else if arg == "--no-verify" || arg == "--no-certify" {
            no_verify = true;
            idx += 1usize;
        } else if arg == "--ndjson" {
            emit_ndjson = true;
            ndjson_explicit = true;
            idx += 1usize;
        } else if arg == "--no-ndjson" {
            emit_ndjson = false;
            no_ndjson = true;
            idx += 1usize;
        } else if arg == "--ndjson-out" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `--ndjson-out` requires an output path");
            }
            ndjson_out = args[idx + 1usize].clone();
            idx += 2usize;
        } else if arg == "--merged-out" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `--merged-out` requires an output path");
            }
            merged_out = args[idx + 1usize].clone();
            idx += 2usize;
        } else if arg == "--kernel" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `--kernel` requires a kernel list (`internal`, `lean`, `nanoda`/`nando`, `none`)");
            }
            match tlc_parse_kernel_list(args[idx + 1usize].as_str()) {
                Result::Ok(m) => {
                    kernel_mask = m;
                    kernel_explicit = true;
                }
                Result::Err(e) => return tlc_usage_err(e.as_str()),
            }
            idx += 2usize;
        } else if arg == "--base" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `--base` requires a path");
            }
            base_path = args[idx + 1usize].clone();
            idx += 2usize;
        } else if arg == "--store" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `--store` requires a directory path");
            }
            store_dir = args[idx + 1usize].clone();
            idx += 2usize;
        } else if arg == "--accel-pins" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `--accel-pins` requires a path");
            }
            pins_path = args[idx + 1usize].clone();
            idx += 2usize;
        } else if arg == "--file" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `--file` requires a path substring");
            }
            filters.push(args[idx + 1usize].clone());
            idx += 2usize;
        } else if arg == "-o" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `-o` requires an output path");
            }
            dash_o_val = args[idx + 1usize].clone();
            idx += 2usize;
        } else if arg == "--emit-obj" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `--emit-obj` requires a path");
            }
            emit_obj_val = args[idx + 1usize].clone();
            idx += 2usize;
        } else if arg == "--target" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `--target` requires `<c|c-dir|aarch64-macos>`");
            }
            target_val = args[idx + 1usize].clone();
            idx += 2usize;
        } else if arg == "--emit-pcc" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `--emit-pcc` requires an output path");
            }
            pcc_out = args[idx + 1usize].clone();
            idx += 2usize;
        } else if arg == "--no-elide-notrap" {
            no_elide_notrap = true;
            idx += 1usize;
        } else if arg == "--crate" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `--crate` requires a crate name");
            }
            crate_f = args[idx + 1usize].clone();
            idx += 2usize;
        } else if arg == "--phase" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `--phase` requires a phase name");
            }
            phase_f = args[idx + 1usize].clone();
            idx += 2usize;
        } else if arg == "--code" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `--code` requires a diagnostic code");
            }
            code_f = args[idx + 1usize].clone();
            idx += 2usize;
        } else if arg == "--samples" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `--samples` requires an integer count");
            }
            match tlc_parse_usize_dec(args[idx + 1usize].as_str()) {
                Option::Some(n) => sample_limit = n,
                Option::None => return tlc_usage_err("error: invalid integer for `--samples`"),
            }
            idx += 2usize;
        } else if arg == "--extra" {
            if (idx + 2usize) >= args.len() {
                return tlc_usage_err("error: `--extra` requires `<mod> <file>`");
            }
            extra_mod = args[idx + 1usize].clone();
            extra_file = args[idx + 2usize].clone();
            idx += 3usize;
        } else if arg == "--entry" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `--entry` requires a `<mod::fn>` path");
            }
            entry_path = args[idx + 1usize].clone();
            idx += 2usize;
        } else if arg == "--sym" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `--sym` requires a symbol name");
            }
            sym_name = args[idx + 1usize].clone();
            idx += 2usize;
        } else if tlc_is_flag(arg) {
            let mut msg = String::from_str("error: unknown option: ");
            msg.push_str(arg);
            return tlc_usage_err(msg.as_str());
        } else if positional.is_empty() {
            positional = args[idx].clone();
            idx += 1usize;
        } else {
            return tlc_usage_err("error: unexpected extra positional argument");
        }
    }

    // Enforce #7 hard CLI conflict rules (exit 1).
    if no_verify && kernel_explicit {
        return tlc_usage_err("error: `--no-verify` cannot be combined with `--kernel`");
    }
    if no_verify && (ndjson_explicit || no_ndjson || !ndjson_out.is_empty() || !merged_out.is_empty()) {
        return tlc_usage_err("error: `--no-verify` cannot be combined with NDJSON flags");
    }
    if no_ndjson && ndjson_explicit {
        return tlc_usage_err("error: `--no-ndjson` cannot be combined with `--ndjson`");
    }
    if no_ndjson && (!ndjson_out.is_empty() || !merged_out.is_empty()) {
        return tlc_usage_err("error: `--no-ndjson` cannot be combined with `--ndjson-out` or `--merged-out`");
    }
    if no_ndjson && ((kernel_mask & (KERNEL_LEAN | KERNEL_NANODA | KERNEL_NONE)) != 0u8) {
        return tlc_usage_err("error: `--no-ndjson` is only valid with `--kernel internal` (not `lean`, `nanoda`/`nando`, or `none`)");
    }

    // Resolve `<input>` and `<out>` cleanly across `-o` and `--emit-obj`.
    let mut input_path = String::new();
    let mut out_path = String::new();
    if !dash_o_val.is_empty() && positional.is_empty() && !emit_obj_val.is_empty() {
        input_path = emit_obj_val.clone();
        out_path = dash_o_val.clone();
    } else if dash_o_val.is_empty() && !positional.is_empty() && !emit_obj_val.is_empty() {
        input_path = positional.clone();
        out_path = emit_obj_val.clone();
    } else if !dash_o_val.is_empty() && !positional.is_empty() && emit_obj_val.is_empty() {
        input_path = positional.clone();
        out_path = dash_o_val.clone();
    } else if dash_o_val.is_empty() && !positional.is_empty() && emit_obj_val.is_empty() {
        input_path = positional.clone();
    } else if !dash_o_val.is_empty() && !positional.is_empty() && !emit_obj_val.is_empty() {
        return tlc_usage_err("error: ambiguous output flags: specify `-o <out>` or `--emit-obj <out>`, not both");
    } else {
        return tlc_usage_err("error: missing input `.tl` file or `tl.toml` manifest");
    }

    if no_verify {
        return tlc_exec_no_verify(
            input_path.as_str(),
            out_path.as_str(),
            target_val.as_str(),
            extra_mod.as_str(),
            extra_file.as_str(),
            entry_path.as_str(),
            sym_name.as_str(),
            crate_f.as_str(),
            phase_f.as_str(),
            code_f.as_str(),
            sample_limit,
        );
    }

    if filters.len() > 0usize {
        return tlc_exec_spec_bundle(
            input_path.as_str(),
            filters.as_slice(),
            base_path.as_str(),
            store_dir.as_str(),
            ndjson_out.as_str(),
            merged_out.as_str(),
            kernel_mask,
            emit_ndjson,
        );
    }

    let (out, rc) = pcc_cli_entry_with_pins(
        MODE_FAST_CERT,
        input_path.as_str(),
        base_path.as_str(),
        ndjson_out.as_str(),
        merged_out.as_str(),
        out_path.as_str(),
        pcc_out.as_str(),
        store_dir.as_str(),
        no_elide_notrap,
        kernel_mask,
        emit_ndjson,
        pins_path.as_str(),
    );
    write_line_fd(STDOUT, out.as_str());
    rc
}

/// Dispatches `--replay-owed <store_dir> [--kernel <lean|lean,nanoda>] [--base <ndjson>] [--accel-pins <file>] [--lean-path <dir>]`.
fn tlc_dispatch_replay_owed(args: &Vec<String>, start_idx: usize) -> u8 with Alloc + div + trap + World {
    let mut store_dir = String::new();
    let mut base_path = String::from_str("tcb/checker/base/init_closure.ndjson");
    let mut pins_path = String::new();
    let mut lean_path_dir = String::from_str("build/lean_out");
    let mut kernel_mask: u8 = KERNEL_LEAN;

    let mut idx = start_idx;
    while idx < args.len()
        decreases args.len() - idx
    {
        let arg = args[idx].as_str();
        if arg == "--kernel" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `--kernel` requires a kernel list (`lean`, `lean,nanoda`)");
            }
            match tlc_parse_kernel_list(args[idx + 1usize].as_str()) {
                Result::Ok(m) => kernel_mask = m,
                Result::Err(e) => return tlc_usage_err(e.as_str()),
            }
            idx += 2usize;
        } else if arg == "--base" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `--base` requires a path");
            }
            base_path = args[idx + 1usize].clone();
            idx += 2usize;
        } else if arg == "--accel-pins" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `--accel-pins` requires a path");
            }
            pins_path = args[idx + 1usize].clone();
            idx += 2usize;
        } else if arg == "--lean-path" {
            if (idx + 1usize) >= args.len() {
                return tlc_usage_err("error: `--lean-path` requires a directory");
            }
            lean_path_dir = args[idx + 1usize].clone();
            idx += 2usize;
        } else if tlc_is_flag(arg) {
            let mut msg = String::from_str("error: unknown option for `--replay-owed`: ");
            msg.push_str(arg);
            return tlc_usage_err(msg.as_str());
        } else if store_dir.is_empty() {
            store_dir = args[idx].clone();
            idx += 1usize;
        } else {
            return tlc_usage_err("error: unexpected extra argument for `--replay-owed`");
        }
    }

    if store_dir.is_empty() {
        return tlc_usage_err("error: `--replay-owed` requires a `<store_dir>` path");
    }
    if (kernel_mask & KERNEL_NONE) != 0u8 || (kernel_mask & KERNEL_LEAN) == 0u8 {
        return tlc_usage_err("error: `--replay-owed` requires external `lean` kernel (`--kernel lean` or `--kernel lean,nanoda`)");
    }

    let pin_rep = match verify_accel_ref_pins(pins_path.as_str()) {
        Result::Ok(r) => r,
        Result::Err(err) => {
            let mut line = String::from_str("ACCEL_OWED_AUDIT store=");
            line.push_str(store_dir.as_str());
            line.push_str(" total=0 owed_replayed=0 already_confirmed=0 lean_pcc=0 evicted=0 verdict=reject detail=");
            line.push_str(err.as_str());
            write_line_fd(STDOUT, line.as_str());
            return 4u8;
        }
    };

    let self_exe = if args.len() > 0usize && !args[0usize].is_empty() {
        args[0usize].as_str()
    } else {
        "build/stage3/tlc"
    };
    let run_nanoda = (kernel_mask & KERNEL_NANODA) != 0u8;
    let (rep, rc) = audit_owed_accel_receipts(
        store_dir.as_str(),
        base_path.as_str(),
        pin_rep.combined_sha256.as_str(),
        run_nanoda,
        lean_path_dir.as_str(),
        self_exe,
        pins_path.as_str(),
    );
    let out_line = format_owed_audit_report(store_dir.as_str(), &rep);
    write_line_fd(STDOUT, out_line.as_str());
    rc
}

/// Unified pure Tactile `tlc` CLI entrypoint (`tl_main`): implements orthogonal
/// verification & kernel flags with zero C flag parsing.
pub fn tlc_main() -> u8 with Alloc + div + trap + World {
    let args = match tlc_collect_argv() {
        Result::Ok(v) => v,
        Result::Err(msg) => {
            write_line_fd(STDERR, msg.as_str());
            return 1u8;
        }
    };

    if args.len() <= 1usize {
        return tlc_usage_err("error: missing input or command");
    }

    let cmd = args[1usize].as_str();
    if cmd == "--help" || cmd == "-h" {
        tlc_write_usage(STDOUT);
        return 0u8;
    }
    if cmd == "--replay" {
        return tlc_dispatch_replay(&args, 2usize);
    }
    if cmd == "--replay-owed" {
        return tlc_dispatch_replay_owed(&args, 2usize);
    }
    if cmd == "--leaves" {
        return tlc_dispatch_leaves(&args, 2usize);
    }
    if cmd == "--bench-accel-1000" {
        let mut pins_p = String::new();
        if args.len() == 4usize && args[2usize].as_str() == "--accel-pins" {
            pins_p = args[3usize].clone();
        } else if args.len() > 2usize {
            return tlc_usage_err("error: `--bench-accel-1000` only accepts optional `--accel-pins <file>`");
        }
        let (out, rc) = pcc_cli_entry_with_pins(MODE_BENCH_ACCEL_1000, "", "", "", "", "", "", "", false, KERNEL_NONE, false, pins_p.as_str());
        write_line_fd(STDOUT, out.as_str());
        return rc;
    }
    if cmd == "--parity-14" {
        let mut pins_p = String::new();
        if args.len() == 4usize && args[2usize].as_str() == "--accel-pins" {
            pins_p = args[3usize].clone();
        } else if args.len() > 2usize {
            return tlc_usage_err("error: `--parity-14` only accepts optional `--accel-pins <file>`");
        }
        let (out, rc) = pcc_cli_entry_with_pins(MODE_PARITY_14, "", "", "", "", "", "", "", false, KERNEL_NONE, false, pins_p.as_str());
        write_line_fd(STDOUT, out.as_str());
        return rc;
    }
    if cmd == "--precheck" {
        if args.len() < 3usize {
            return tlc_usage_err("error: `--precheck` requires an `.ndjson` file");
        }
        if args.len() > 3usize {
            return tlc_usage_err("error: unexpected extra argument for `--precheck`");
        }
        let nd_path = args[2usize].as_str();
        if tlc_is_flag(nd_path) {
            let mut msg = String::from_str("error: unknown option for `--precheck`: ");
            msg.push_str(nd_path);
            return tlc_usage_err(msg.as_str());
        }
        let (out, rc) = pcc_cli_entry(MODE_PRECHECK, nd_path, "", "", "", "", "", "", false, KERNEL_NONE, false);
        write_line_fd(STDOUT, out.as_str());
        return rc;
    }
    if cmd == "--blake3" {
        return tlc_dispatch_blake3(&args, 2usize);
    }

    tlc_dispatch_unified(&args, 1usize)
}
