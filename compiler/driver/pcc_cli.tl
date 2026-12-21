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
use crate::checker_names::checker_names;
use crate::kernel_bind::{check_contract_items, check_hir_bindings};
use crate::pcb_accel::{bench_accel_1000, check_pcc_artifact_fast, run_parity_14_native};
use crate::cert_check::{CERT_LEAN_OK, CERT_LEAN_REJECTED, CERT_NONE, CERT_REFUSED, cert_status_name, certify_obligations};
use crate::plugin_exec::{
    is_external_pass_path, run_exec_args, run_external_mir_passes, run_external_post_ra_passes,
};
use crate::precheck_driver::{pinned_init_base_spec, precheck_file, run_precheck_ndjson_bytes};
use compiler::elab::kernel_contract::{KernelObligations, analyze_kernel_obligations, kernel_bad_name, push_children};
use compiler::elab::law_names::{law_name_mismatch, law_trait_truths};
use compiler::elab::law_scope::outside_run_reference;
use crate::kernel_cert::hir_kernel_bindings;
use crate::x64_backend::{compile_core_to_x64_linux_elf, x64_write_executable};
use compiler::elab::x64_guard::{core0_misreads, x64_guard, x64_guard_names};
use kernel::checker::{
    kernel_check_closed_stream, kernel_check_unit_on_env, kernel_check_unit_with_base,
    kernel_load_base,
};
use crate::core_lean::core_lean_module;
use crate::prove_cli::{MODE_CHECK, MODE_LEAVES, load_base_ndjson};
use crate::prove_synth::{
    KernelFnBinding, ProveStats, name_to_string, push_u64_dec,
};
use crate::store_driver::{
    CachedItemProof, NdjsonDedupSplicer, StoreLookup, compute_unit_merkle_keys, digest_to_hex,
    ensure_store_dirs, splice_ndjson_dedup, store_lookup_item, store_put_item, strip_meta_line,
    write_ndjson_meta_header,
};
use crate::workspace::{
    ExportKind, ExportVis, LoadedCrate, LoadedWorkspace, is_manifest_path, load_workspace,
    parse_manifest, path_basename, path_dirname, path_join, path_normalize, unresolved_library_imports,
    validate_workspace_cross_refs,
};
use crate::ws_check::{
    ws_build_crate_item_index as pcc_build_crate_item_index,
    ws_build_prelude as pcc_build_prelude,
    ws_clone_ast_file as pcc_clone_ast_file,
    ws_collect_reexport_aliases,
    ws_collect_workspace_lang_items,
    ws_export_def,
    ws_count_explicit_root_files as pcc_count_explicit_root_files,
    ws_count_lines as pcc_count_lines,
    ws_flatten_use_tree as pcc_flatten_use_tree,
    ws_flatten_use_tree_aliased,
    WsAliasedUse,
    ws_now_ns as pcc_now_ns,
    ws_path_seg_str as pcc_path_seg_str,
    ws_populate_resolver_from_ws as pcc_populate_resolver_from_ws,
    ws_alias_module_items,
    ws_seed_lang_items_with_ws,
    ws_workspace_prelude,
    ws_new_crate_resolver,
    ws_new_file_resolver,
    WsDefSite,
    ws_record_crate_decls,
    ws_register_all_extern_assocs,
    ws_note_workspace_effects,
    ws_seed_assoc_rows,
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
/// `--emit-core`: elaborate the root file to Core0 and print it; nothing is verified.
pub const MODE_CORE: u8 = 8u8;

pub const KERNEL_INTERNAL: u8 = 1u8;
pub const KERNEL_LEAN: u8 = 2u8;
pub const KERNEL_NANODA: u8 = 4u8;
pub const KERNEL_NONE: u8 = 8u8;
use compiler::elab::core_build::{
    CoreElabOutput, elaborate_crate_to_core0, format_item_path_core, link_file_calls, register_extern_post_from_hir,
};
use compiler::elab::unfaithful::{unfaithful_construct, unfaithful_destructor_reached};
use compiler::front::borrow::BorrowChecker;
use compiler::front::check8::{Check8Config, run_check8};
use compiler::front::hir::{HirArena, HirExprId, HirExprKind, HirItemId, HirItemKind, HirMode};
use compiler::front::lex::{FileId, LexErr, LexOutput, Span, lex};
use compiler::front::loans::{ExternOwnershipMap, LoanMode, LoanSolver};
use compiler::front::lower_hir::{
    ExternEnsuresOut, ExternOpenMap, add_file_int_sigs, lower_crate_to_hir, lower_crate_to_hir_with_extern,
    lower_imported_extern_ensures_into,
};
use compiler::front::parse::{
    AstArena, AstFile, AttrAst, ClauseKind, DeclIdent, EffectMemberKind, ExprKind, FnTail, GenericParamAst, ImplMemberKind, ItemKind, ParseErr,
    Parser, PathSegKind, StmtKind, StructBodyAst, TraitMemberKind, TypeKind, UseTree, UseTreeKind, VisAst,
    parse_file,
};
use compiler::front::resolve::{
    BindingOrigin, CrateId, DefId, DefKind, LocalId, ModId, Namespace, PreludeTable, Resolution,
    ResolveMap, Resolver, ScopeEntry, TacticScope, VisScope,
};
use compiler::front::types::{TypeChecker, TypeTable, WorkspaceTypeEnv};
use compiler::model::core_safety::{link_core_programs, prove_core_prog_safety, refute_core_prog};
use compiler::model::spec_ast::{elaborate_ast_crate, elaborate_ast_crate_spec_only};
use compiler::model::spec_elab::{SpecElabCtx, SpecElabErr};
use door::types::{DeclHash, DiagSeverity, Diagnostic, Digest};
use export::ndjson::{ExportBudget, NdjsonExporter};
use export::prelude::{ExportMeta, ProcessPrelude};
use ir::dialect::{CoreDX, CoreOp, ExternId, TyIx, TyShape};
use ir::fun::{Callee, FunArena, Inst};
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
use std::alloc::arena::{Id, IdRange};
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::{Fail, Steps};
use std::os::env;
use std::os::fs::{
    create_dir_all as fs_create_dir_all, r#exists as fs_exists, read as fs_read,
    read_dir_entries, read_to_string as fs_read_to_string, remove_file as fs_remove_file,
    write as fs_write,
};
use std::os::io::{Fd, STDERR, STDOUT, write_all};
use std::os::time::monotonic_ns;
use std::tools::blake3::hash as blake3_hash;
use tcb::checker::precheck::PinnedBaseSpec;
use tcb::spec::prims::digest256_eq;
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
    /// Outcome of the Lean check for kernel-spec obligations (`cert_check::CERT_*`).
    pub cert_status: u8,
    pub formatted_line: String,
    /// The files proved, what specification elaboration emitted, and the times of elaboration with
    /// the walk and of the internal kernel: the `--file` report line.
    pub spec_files: usize,
    pub inducts: usize,
    pub defs: usize,
    pub spec_laws: usize,
    pub helpers: usize,
    pub elab_us: u64,
    pub kernel_us: u64,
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
            cert_status: _,
            fast_cert_funs: _,
            fast_cert_insns: _,
            fast_cert_ns: _,
            fast_inst_ns: _,
            fast_cm_ns: _,
            fast_ma_ns: _,
            fast_lay_ns: _,
            formatted_line,
            spec_files: _,
            inducts: _,
            defs: _,
            spec_laws: _,
            helpers: _,
            elab_us: _,
            kernel_us: _,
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
    if r.cert_status != CERT_NONE {
        s.push_str(" cert_status=");
        s.push_str(cert_status_name(r.cert_status));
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
        cert_status: CERT_NONE,
        fast_cert_funs: 0usize,
        fast_cert_insns: 0usize,
        fast_cert_ns: 0u64,
        fast_inst_ns: 0u64,
        fast_cm_ns: 0u64,
        fast_ma_ns: 0u64,
        fast_lay_ns: 0u64,
        formatted_line: String::new(),
        spec_files: 0usize,
        inducts: 0usize,
        defs: 0usize,
        spec_laws: 0usize,
        helpers: 0usize,
        elab_us: 0u64,
        kernel_us: 0u64,
    };
    rep.formatted_line = format_pcc_report_line(file_path, &rep);
    rep
}

// ---- Legacy Entry Wrappers & Content-Addressed Spec/Unit Proof Store Helpers ------------------------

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

fn pcc_compute_spec_store_key(
    kind_tag: &str,
    unit_ns: &str,
    base_digest: &Digest,
    srcs: &[String],
) -> String with Alloc {
    let mut h = std::tools::blake3::Hasher::new();
    h.update(b"tactile.spec_store.v2\0");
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

/// Serializes a freshly proven result into the `.tls1` layout.
fn pcc_spec_store_blob(
    inducts: u32,
    defs: u32,
    laws: u32,
    helpers: u32,
    obs: u32,
    thms: u32,
    unit_bytes: &[u8],
    merged_suffix: &[u8],
    site_hashes: &[(door::types::FunId, u32, DeclHash)],
) -> Vec<u8> with Alloc {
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
    full
}

/// The store never supplies proofs or elision facts: every run regenerates the obligations from
/// the current source, proves them and has the kernel check the result. A stored blob is a hit
/// only when it is byte-identical to that result; otherwise it is overwritten. Returns
/// `(hit, mismatch)`.
fn pcc_spec_store_settle(
    store_dir: &str,
    subdir: &str,
    key_hex: &str,
    fresh: &[u8],
) -> (bool, bool) with Alloc + World + div {
    let p = pcc_spec_store_path(store_dir, subdir, key_hex);
    let mut had = false;
    if let Result::Ok(old) = fs_read(p.as_str()) {
        had = true;
        if old.len() == fresh.len() {
            let mut same = true;
            for i in 0usize..fresh.len() {
                if old[i] != fresh[i] { same = false; break; }
            }
            if same { return (true, false); }
        }
    }
    let mut dir = String::from_str(store_dir);
    dir.push('/');
    dir.push_str(subdir);
    let _ = fs_create_dir_all(dir.as_str());
    let _ = fs_write(p.as_str(), fresh);
    (false, had)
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

/// Why `hir` cannot pass when it has contract clauses no item keeps; empty otherwise.
fn unchecked_contract_detail(hir: &HirArena) -> String with Alloc {
    let mut out = String::new();
    if hir.unchecked_contracts.len() > 0usize {
        out.push_str("line ");
        push_u64_dec(&mut out, hir.unchecked_contracts[0usize] as u64);
        out.push_str(": an `ok_if` or `exits` clause, or a contract of a closure, trait member, local item, `asm fn`, effect or handler, is never proven; nothing checks it");
    }
    out
}

/// Why `hir` cannot pass when bodies with obligations are never verified; empty otherwise.
fn unverified_body_detail(hir: &HirArena, checked: &Vec<u64>) -> String with Alloc {
    let mut out = String::new();
    for i in 0usize..hir.unverified_bodies.len() {
        let (line, at) = hir.unverified_bodies[i];
        let mut seen = false;
        for k in 0usize..checked.len() {
            if checked[k] == at { seen = true; break; }
        }
        if seen { continue; }
        out.push_str("line ");
        push_u64_dec(&mut out, line as u64);
        out.push_str(": this body is never verified (a trait default, a local or effect-helper `fn`, or ghost code in an inline module or trait `impl`), so nothing checks its obligations");
        break;
    }
    out
}

/// Whether `src` holds the word `trait`, however it is spaced from the name it declares.
fn pcc_src_mentions_trait(src: &str) -> bool {
    let bs = src.as_bytes();
    let n = bs.len();
    let mut i = 0usize;
    while i + 5usize <= n decreases n - i {
        if bs[i] == b't' && bs[i + 1usize] == b'r' && bs[i + 2usize] == b'a' && bs[i + 3usize] == b'i' && bs[i + 4usize] == b't'
            && (i == 0usize || !pcc_is_ident_byte(bs[i - 1usize]))
            && (i + 5usize == n || !pcc_is_ident_byte(bs[i + 5usize]))
        {
            return true;
        }
        i += 1usize;
    }
    false
}

fn pcc_collect_trait_sources(dir: &str, out: &mut Vec<String>, depth: u32) with Alloc + div + World
    decreases depth
{
    if depth == 0u32 { return; }
    let Result::Ok(entries) = read_dir_entries(dir) else { return; };
    for i in 0usize..entries.len() {
        let (name, is_dir) = &entries[i];
        let n = name.as_str();
        if n == "." || n == ".." { continue; }
        let path = path_join(dir, n);
        if *is_dir {
            pcc_collect_trait_sources(path.as_str(), out, depth - 1u32);
        } else if n.ends_with(".tl") {
            let Result::Ok(src) = fs_read_to_string(path.as_str()) else { continue; };
            if pcc_src_mentions_trait(src.as_str()) { out.push(src); }
        }
    }
}

/// The sources outside the unit that may declare a trait it implements: every file of the
/// workspace, or `lang` and `std` for a standalone file.
fn pcc_trait_decl_sources(file_path: &str, ws_opt: Option<&LoadedWorkspace>) -> Vec<String> with Alloc + div + World {
    let mut out: Vec<String> = Vec::new();
    match ws_opt {
        Option::Some(ws) => {
            for ci in 0usize..ws.crates.len() {
                for fi in 0usize..ws.crates[ci].files.len() {
                    let src = &ws.crates[ci].files[fi].source;
                    if pcc_src_mentions_trait(src.as_str()) { out.push(src.clone()); }
                }
            }
        }
        Option::None => {
            let ancestors = pcc_library_ancestors(file_path);
            for ai in 0usize..ancestors.len() {
                let lang_dir = path_join(ancestors[ai].as_str(), "lang");
                if fs_exists(path_join(lang_dir.as_str(), "int.tl").as_str()) {
                    pcc_collect_trait_sources(lang_dir.as_str(), &mut out, 4u32);
                    pcc_collect_trait_sources(path_join(ancestors[ai].as_str(), "std").as_str(), &mut out, 4u32);
                    break;
                }
            }
        }
    }
    out
}

/// The crates whose declarations the proofs' built-ins model: `lang` and `std`, and a standalone
/// unit's own when it is a file of one of them.
fn pcc_trusted_crates(file_path: &str, ws_opt: Option<&LoadedWorkspace>, own: CrateId) -> Vec<CrateId> with Alloc + div + World {
    let mut out: Vec<CrateId> = Vec::new();
    out.push(CrateId::LANG);
    match ws_opt {
        Option::Some(ws) => {
            for ci in 0usize..ws.crates.len() {
                let name = ws.crates[ci].name.as_str();
                if name == "std" || name == "lang" { out.push(ws.crates[ci].crate_id); }
            }
        }
        Option::None => {
            if let Option::Some(root) = pcc_library_root(file_path) {
                let norm = path_normalize(file_path);
                let std_dir = path_join(root.as_str(), "std/");
                let lang_dir = path_join(root.as_str(), "lang/");
                if norm.as_str().starts_with(std_dir.as_str()) || norm.as_str().starts_with(lang_dir.as_str()) {
                    out.push(own);
                }
            }
        }
    }
    out
}

/// The traits of the workspace's crates, and their re-exports, by the ids the resolver gives them.
fn pcc_extern_traits(ws_opt: Option<&LoadedWorkspace>) -> Vec<(DefId, String)> with Alloc + div {
    let mut out: Vec<(DefId, String)> = Vec::new();
    let Option::Some(ws) = ws_opt else { return out; };
    for i in 0usize..ws.exports.items.len() {
        let item = &ws.exports.items[i];
        if item.kind == ExportKind::Trait { out.push((ws_export_def(item.def_id), item.name.clone())); }
    }
    let aliases = ws_collect_reexport_aliases(ws);
    let traits = out.len();
    for c in 0usize..aliases.len() {
        for a in 0usize..aliases[c].len() {
            let (alias, target) = aliases[c][a];
            let mut name: Option<String> = Option::None;
            for k in 0usize..traits {
                if k < out.len() && out[k].0 == target { name = Option::Some(out[k].1.clone()); }
            }
            if let Option::Some(n) = name { out.push((alias, n)); }
        }
    }
    out
}

fn pcc_implements_trait(ast: &AstArena) -> bool {
    for i in 0usize..ast.items.len() {
        let Option::Some(it) = ast.items.get(Id::from_raw(u32::truncate(i))) else { continue; };
        if let ItemKind::Impl(imp) = &it.kind {
            if imp.trait_ty.is_some() { return true; }
        }
    }
    false
}

/// Whether a trait of `ast` states a clause other than `requires` on a function: nothing proves it
/// of an implementation.
fn pcc_states_trait_contract(ast: &AstArena) -> bool {
    for i in 0usize..ast.items.len() {
        let Option::Some(it) = ast.items.get(Id::from_raw(u32::truncate(i))) else { continue; };
        let ItemKind::Trait(tr) = &it.kind else { continue; };
        for m in 0usize..tr.members.len() {
            let TraitMemberKind::Fn(f) = &tr.members[m].kind else { continue; };
            for c in 0u32..f.tail.clauses.len() {
                let Option::Some(cl) = ast.clauses.get(f.tail.clauses.at(c)) else { continue; };
                if let ClauseKind::Requires = cl.kind { continue; }
                return true;
            }
        }
    }
    false
}

/// Parses `lib` beside the unit, so that the laws each trait `impl` owes can be read. A file's id is
/// the index of its source in `srcs`.
fn pcc_add_trait_decl_files(lib: &Vec<String>, srcs: &mut Vec<String>, ast: &mut AstArena) -> Vec<AstFile> with Alloc + World {
    let mut files: Vec<AstFile> = Vec::new();
    let unit = srcs.len();
    for i in 0usize..lib.len() {
        let mut in_unit = false;
        for k in 0usize..unit {
            if k < srcs.len() && srcs[k].as_str() == lib[i].as_str() { in_unit = true; }
        }
        if in_unit { continue; }
        let fid = FileId::from_raw(u32::truncate(srcs.len()));
        if let Option::Some(af) = pcc_parse_src_into_arena(fid, lib[i].as_bytes(), ast) {
            srcs.push(lib[i].clone());
            files.push(af);
        }
    }
    files
}

fn pcc_collect_spec_elab_inputs(
    file_path: &str,
    ws_opt: Option<&LoadedWorkspace>,
    root_count: usize,
    cg_srcs: &Vec<String>,
) -> (Vec<String>, Vec<AstFile>, AstArena, Vec<String>) with Alloc + World + div {
    let mut elab_ast = AstArena::new();
    let mut elab_srcs: Vec<String> = Vec::with_capacity(root_count + 4usize);
    let mut elab_files: Vec<AstFile> = Vec::with_capacity(root_count + 4usize);
    let mut elab_mods: Vec<String> = Vec::with_capacity(root_count + 4usize);
    let mut loaded_paths: Vec<String> = Vec::new();
    if !is_manifest_path(file_path) {
        loaded_paths.push(path_normalize(file_path));
    }
    // A root file loaded again as a `crate::` module would declare every name in it twice.
    if let Option::Some(ws) = ws_opt {
        let rc = &ws.crates[ws.root_crate_idx];
        for fi in 0usize..root_count {
            if fi < rc.files.len() {
                loaded_paths.push(path_normalize(rc.files[fi].path.as_str()));
            }
        }
    }

    for i in 0usize..root_count {
        if i < cg_srcs.len() {
            let fid = FileId::from_raw(u32::truncate(elab_srcs.len()));
            if let Option::Some(af) = pcc_parse_src_into_arena(fid, cg_srcs[i].as_bytes(), &mut elab_ast) {
                elab_srcs.push(cg_srcs[i].clone());
                elab_files.push(af);
                elab_mods.push(String::new());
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
                                        let mut mp = String::new();
                                        for si in 0usize..k {
                                            if si > 0usize { mp.push_str("::"); }
                                            mp.push_str(segs[si].as_str());
                                        }
                                        elab_mods.push(mp);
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

    (elab_srcs, elab_files, elab_ast, elab_mods)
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
                    parser.parse_source_file(ast, src_bytes)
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

/// The name bindings of one `use` tree, as `(name, path)` pairs, and the first segments of its
/// glob imports.
fn pcc_use_bindings(
    src: &str,
    tree: &UseTree,
    prefix: &Vec<String>,
    names: &mut Vec<String>,
    paths: &mut Vec<Vec<String>>,
    globs: &mut Vec<String>,
) with Alloc + div {
    let mut cur: Vec<String> = Vec::with_capacity(prefix.len() + tree.prefix.segs.len());
    for i in 0usize..prefix.len() { cur.push(prefix[i].clone()); }
    for i in 0usize..tree.prefix.segs.len() { cur.push(pcc_path_seg_str(src, tree.prefix.segs[i])); }
    let bound = match &tree.kind {
        UseTreeKind::Simple => String::new(),
        UseTreeKind::Alias { alias, is_underscore } => {
            if *is_underscore { return; }
            pcc_span_ident(src, *alias)
        }
        UseTreeKind::Glob => {
            if cur.len() > 0usize { globs.push(cur[0usize].clone()); } else { globs.push(String::new()); }
            return;
        }
        UseTreeKind::Group(children) => {
            for ci in 0usize..children.len() { pcc_use_bindings(src, &children[ci], &cur, names, paths, globs); }
            return;
        }
    };
    if cur.len() > 0usize && cur[cur.len() - 1usize].as_str() == "self" { let _ = cur.pop(); }
    if cur.len() == 0usize { return; }
    if bound.is_empty() { names.push(cur[cur.len() - 1usize].clone()); } else { names.push(bound); }
    paths.push(cur);
}

/// Whether `attrs` carry `#[kernel]`.
fn pcc_has_kernel_attr(src: &str, attrs: IdRange<AttrAst>, ast: &AstArena) -> bool with Alloc + div {
    for i in 0u32..attrs.len() {
        let Option::Some(a) = ast.attrs.get(attrs.at(i)) else { continue; };
        if a.path.segs.len() > 0usize
            && pcc_path_seg_str(src, a.path.segs[a.path.segs.len() - 1usize]).as_str() == "kernel" {
            return true;
        }
    }
    false
}

fn pcc_has_u64(v: &Vec<u64>, x: u64) -> bool {
    for i in 0usize..v.len() {
        if v[i] == x { return true; }
    }
    false
}

fn pcc_has_name(v: &Vec<String>, s: &str) -> bool {
    for i in 0usize..v.len() {
        if v[i].as_str() == s { return true; }
    }
    false
}

fn pcc_push_decl_name(src: &str, name: DeclIdent, out: &mut Vec<String>) with Alloc + div {
    if let DeclIdent::Ident(sp) = name { out.push(pcc_span_ident(src, sp)); }
}

/// Names under which the root crate may call a `#[kernel]` spec of a dependency: `(free, methods)`.
/// The free names include the dependencies' other ghost functions (which may wrap a spec) and
/// import aliases. Both are empty when no dependency declares a spec.
fn pcc_dep_spec_names(ws: &LoadedWorkspace) -> (Vec<String>, Vec<String>) with Alloc + div {
    let mut specs = Vec::<String>::new();
    let mut methods = Vec::<String>::new();
    let mut ghosts = Vec::<String>::new();
    let mut bound = Vec::<String>::new();
    let mut paths = Vec::<Vec<String>>::new();
    let mut globs = Vec::<String>::new();
    let empty: Vec<String> = Vec::new();
    for ci in 0usize..ws.crates.len() {
        let krate = &ws.crates[ci];
        if krate.name.as_str() == "std" || krate.name.as_str() == "lang" { continue; }
        let dep = ci != ws.root_crate_idx;
        let items = krate.arena.items.as_slice();
        for ii in 0usize..items.len() {
            let it = &items[ii];
            let mut fi = 0usize;
            while fi < krate.files.len() && krate.files[fi].file_id.0 != it.span.file.0 decreases krate.files.len() - fi {
                fi += 1usize;
            }
            if fi == krate.files.len() { continue; }
            let src = krate.files[fi].source.as_str();
            match &it.kind {
                ItemKind::Use(tree) => { pcc_use_bindings(src, tree, &empty, &mut bound, &mut paths, &mut globs); }
                ItemKind::Fn(f) => {
                    if dep && it.mods.ghost_span.is_some() {
                        pcc_push_decl_name(src, f.name, &mut ghosts);
                        if f.body.is_none() && pcc_has_kernel_attr(src, it.meta.attrs, &krate.arena) {
                            pcc_push_decl_name(src, f.name, &mut specs);
                        }
                    }
                }
                ItemKind::Impl(imp) => {
                    if !dep { continue; }
                    for mi in 0usize..imp.members.len() {
                        let mem = &imp.members[mi];
                        let ImplMemberKind::Fn(f) = &mem.kind else { continue; };
                        if f.body.is_none() && pcc_has_kernel_attr(src, mem.meta.attrs, &krate.arena) {
                            pcc_push_decl_name(src, f.name, &mut methods);
                        }
                    }
                }
                ItemKind::Trait(tr) => {
                    if !dep { continue; }
                    for mi in 0usize..tr.members.len() {
                        let mem = &tr.members[mi];
                        let TraitMemberKind::Fn(f) = &mem.kind else { continue; };
                        if f.body.is_none() && pcc_has_kernel_attr(src, mem.meta.attrs, &krate.arena) {
                            pcc_push_decl_name(src, f.name, &mut methods);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    if specs.len() + methods.len() == 0usize { return (specs, methods); }
    for i in 0usize..ghosts.len() {
        if !pcc_has_name(&specs, ghosts[i].as_str()) { specs.push(ghosts[i].clone()); }
    }
    // `use a::spec as alias;`, transitively.
    for _round in 0usize..(bound.len() + 1usize) {
        let mut changed = false;
        for i in 0usize..bound.len() {
            let p = &paths[i];
            if p.len() == 0usize || !pcc_has_name(&specs, p[p.len() - 1usize].as_str()) { continue; }
            if !pcc_has_name(&specs, bound[i].as_str()) {
                specs.push(bound[i].clone());
                changed = true;
            }
        }
        if !changed { break; }
    }
    (specs, methods)
}

/// What `name` can mean in the root crate: the first component is false when a declaration, a
/// non-`std`/`lang` import or a foreign glob may give it a meaning outside the standard library;
/// the second is the `std`/`lang` path imported under it, if any. An extern stub carries a call's
/// path only as written, so standard-library semantics may be assumed for it only if the name can
/// mean nothing else.
fn pcc_std_meaning(srcs: &[String], ast: &AstArena, name: &str) -> (bool, Option<Vec<String>>) with Alloc + div {
    let mut names = Vec::<String>::new();
    let mut paths = Vec::<Vec<String>>::new();
    let mut globs = Vec::<String>::new();
    let mut mods = Vec::<String>::new();
    let empty: Vec<String> = Vec::new();
    let items = ast.items.as_slice();
    for ii in 0usize..items.len() {
        let it = &items[ii];
        let fi = it.span.file.0 as usize;
        if fi >= srcs.len() { return (false, Option::None); }
        let src = srcs[fi].as_str();
        let decl: DeclIdent = match &it.kind {
            ItemKind::Use(tree) => {
                pcc_use_bindings(src, tree, &empty, &mut names, &mut paths, &mut globs);
                continue;
            }
            ItemKind::Mod(x) => {
                if let DeclIdent::Ident(sp) = x.name { mods.push(pcc_span_ident(src, sp)); }
                x.name
            }
            ItemKind::Fn(x) => x.name,
            ItemKind::AsmFn(x) => x.name,
            ItemKind::Law(x) => x.name,
            ItemKind::Struct(x) => x.name,
            ItemKind::Enum(x) => x.name,
            ItemKind::TypeAlias(x) => x.name,
            ItemKind::Trait(x) => x.name,
            ItemKind::Effect(x) => x.name,
            ItemKind::EffectAlias(x) => x.name,
            ItemKind::Const(x) => x.name,
            ItemKind::Splice(_) => return (false, Option::None),
            _ => continue,
        };
        match decl {
            DeclIdent::Ident(sp) => { if pcc_span_ident(src, sp).as_str() == name { return (false, Option::None); } }
            DeclIdent::Splice(_) => return (false, Option::None),
        }
    }
    for i in 0usize..globs.len() {
        let head = globs[i].as_str();
        let mut ours = head == "std" || head == "lang" || head == "crate" || head == "self" || head == "super";
        for m in 0usize..mods.len() { if mods[m].as_str() == head { ours = true; } }
        if !ours { return (false, Option::None); }
    }
    let mut found: Option<usize> = Option::None;
    for i in 0usize..names.len() {
        if names[i].as_str() != name { continue; }
        let p = &paths[i];
        if p.len() < 2usize || (p[0usize].as_str() != "std" && p[0usize].as_str() != "lang")
            || p[p.len() - 1usize].as_str() != name {
            return (false, Option::None);
        }
        if let Option::Some(j) = found {
            let q = &paths[j];
            if q.len() != p.len() { return (false, Option::None); }
            for k in 0usize..p.len() { if p[k].as_str() != q[k].as_str() { return (false, Option::None); } }
        } else {
            found = Option::Some(i);
        }
    }
    let Option::Some(i) = found else { return (true, Option::None); };
    let mut out: Vec<String> = Vec::with_capacity(paths[i].len());
    for k in 0usize..paths[i].len() { out.push(paths[i][k].clone()); }
    (true, Option::Some(out))
}

/// The names of the methods the program's own crates declare: the root crate's, and those of the
/// workspace's other crates but `std` and `lang`.
fn pcc_own_methods(srcs: &[String], ast: &AstArena, ws_opt: Option<&LoadedWorkspace>) -> Vec<String> with Alloc + div {
    let mut out = Vec::<String>::new();
    let mut own_root = true;
    if let Option::Some(ws) = ws_opt {
        let root = ws.root_manifest.package.name.as_str();
        own_root = root != "std" && root != "lang";
        for ci in 0usize..ws.crates.len() {
            let krate = &ws.crates[ci];
            if ci == ws.root_crate_idx || krate.name.as_str() == "std" || krate.name.as_str() == "lang" { continue; }
            let items = krate.arena.items.as_slice();
            for ii in 0usize..items.len() {
                let it = &items[ii];
                let mut fi = 0usize;
                while fi < krate.files.len() && krate.files[fi].file_id.0 != it.span.file.0 decreases krate.files.len() - fi {
                    fi += 1usize;
                }
                if fi < krate.files.len() { pcc_push_method_names(krate.files[fi].source.as_str(), &it.kind, &mut out); }
            }
        }
    }
    if own_root {
        let items = ast.items.as_slice();
        for ii in 0usize..items.len() {
            let fi = items[ii].span.file.0 as usize;
            if fi < srcs.len() { pcc_push_method_names(srcs[fi].as_str(), &items[ii].kind, &mut out); }
        }
    }
    out
}

/// The names of the methods (functions taking `self`) of an `impl` or `trait` item.
fn pcc_push_method_names(src: &str, kind: &ItemKind, out: &mut Vec<String>) with Alloc + div {
    if let ItemKind::Impl(imp) = kind {
        for mi in 0usize..imp.members.len() {
            let ImplMemberKind::Fn(f) = &imp.members[mi].kind else { continue; };
            if f.params.self_param.is_some() { pcc_push_decl_name(src, f.name, out); }
        }
    }
    if let ItemKind::Trait(tr) = kind {
        for mi in 0usize..tr.members.len() {
            let TraitMemberKind::Fn(f) = &tr.members[mi].kind else { continue; };
            if f.params.self_param.is_some() { pcc_push_decl_name(src, f.name, out); }
        }
    }
}

/// `Seq`, `Option` or `Ordering`, written bare in a spec as the proofs model std's, where the
/// program may give the name another meaning (its own declaration, a `use`, a foreign glob);
/// empty otherwise.
fn pcc_std_spec_misbound(srcs: &[String], ast: &AstArena, co: &CoreElabOutput) -> String with Alloc + div {
    let mut used = Vec::<String>::new();
    for i in 0usize..co.spec_ext_names.len() {
        let name = co.spec_ext_names[i].1.as_str();
        let owner = if name.starts_with("Seq::") || name.starts_with("crate::Seq::") { "Seq" }
            else if name.starts_with("Option::") || name.starts_with("crate::Option::") { "Option" }
            else if name.starts_with("Ordering::") || name.starts_with("crate::Ordering::") { "Ordering" }
            else { continue };
        if !pcc_has_name(&used, owner) { used.push(String::from_str(owner)); }
    }
    for u in 0usize..used.len() {
        let (only_std, _) = pcc_std_meaning(srcs, ast, used[u].as_str());
        if !only_std { return used[u].clone(); }
    }
    String::new()
}

/// Whether a call written `Vec::new` or `Vec::with_capacity`, which the proofs model as std's,
/// may run some other `Vec`'s function.
fn pcc_vec_ctor_misbound(srcs: &[String], ast: &AstArena, co: &CoreElabOutput) -> bool with Alloc + div {
    let mut used = false;
    for ni in 0usize..co.names.entries.len() {
        let eps = &co.names.entries[ni].1.extern_paths.entries;
        for ei in 0usize..eps.len() {
            let p = eps[ei].1.as_str();
            if p == "Vec::new" || p == "Vec::with_capacity" { used = true; }
        }
    }
    if !used { return false; }
    let (only_std, path) = pcc_std_meaning(srcs, ast, "Vec");
    if !only_std { return true; }
    match &path {
        Option::None => false,
        Option::Some(p) => !(p.len() == 4usize && p[0usize].as_str() == "std" && p[1usize].as_str() == "alloc"
            && p[2usize].as_str() == "vec"),
    }
}

// ---- Whose `std` and `lang` ------------------------------------------------------------------------

/// `path` as seen from the directory `cwd`, normalised.
fn pcc_abs_path(cwd: &str, path: &str) -> String with Alloc {
    if path.starts_with("/") { path_normalize(path) } else { path_normalize(path_join(cwd, path).as_str()) }
}

/// Why another crate than the toolchain's answers to `head` (`std` or `lang`), or empty. The proofs
/// assume the `ensures` of those two and model some of their functions by path. tlc runs from the
/// toolchain's root, which holds the pinned proof base, so theirs are `./std` and `./lang`.
fn pcc_foreign_library(head: &str, file_path: &str, ws_opt: Option<&LoadedWorkspace>) -> String with Alloc + div + World {
    let Result::Ok(cwd) = env::current_dir() else {
        return String::from_str("the working directory is unknown, so the toolchain's `std` and `lang` are too");
    };
    let own = if fs_exists("tcb/checker/base/init_closure.ndjson") { pcc_abs_path(cwd.as_str(), head) } else { String::new() };
    let mut other = String::new();
    let mut bound = false;
    if let Option::Some(ws) = ws_opt {
        for ci in 0usize..ws.crates.len() {
            let krate = &ws.crates[ci];
            let root = krate.root_dir.as_str();
            // A crate in a directory `lang` is elaborated as the language's own, whatever its name.
            if krate.name.as_str() != head && !pcc_has_name(&krate.aliases, head)
                && !(head == "lang" && path_basename(root).as_str() == head) { continue; }
            bound = true;
            let dir = pcc_abs_path(cwd.as_str(), root);
            if dir.as_str() != own.as_str() { other = dir; }
        }
    }
    if !bound {
        // Without such a dependency the nearest one above the unit or the executable is read.
        let ancestors = pcc_library_ancestors(file_path);
        for ai in 0usize..ancestors.len() {
            let near = path_join(ancestors[ai].as_str(), head);
            if !fs_exists(near.as_str()) { continue; }
            let dir = pcc_abs_path(cwd.as_str(), near.as_str());
            if dir.as_str() != own.as_str() { other = dir; }
            break;
        }
    }
    if other.is_empty() { return other; }
    let mut why = String::from_str("only the toolchain's own `");
    why.push_str(head);
    why.push_str("` is trusted, and another answers to that name: `");
    why.push_str(other.as_str());
    why.push_str("`");
    why
}

/// `pcc_foreign_library` for both.
fn pcc_foreign_libraries(file_path: &str, ws_opt: Option<&LoadedWorkspace>) -> String with Alloc + div + World {
    let why = pcc_foreign_library("lang", file_path, ws_opt);
    if !why.is_empty() { return why; }
    pcc_foreign_library("std", file_path, ws_opt)
}

// ---- Claims No Prover Walks ------------------------------------------------------------------------

/// Whether the source in `sp` holds an `assert`, `calc` or `induction`.
fn pcc_holds_claim(ast: &AstArena, sp: Span) -> bool {
    let stmts = ast.stmts.as_slice();
    for i in 0usize..stmts.len() {
        let s = stmts[i].span;
        if s.file == sp.file && s.lo >= sp.lo && s.hi <= sp.hi {
            if let StmtKind::Assert { .. } = &stmts[i].kind { return true; }
        }
    }
    let exprs = ast.exprs.as_slice();
    for i in 0usize..exprs.len() {
        let e = exprs[i].span;
        if e.file == sp.file && e.lo >= sp.lo && e.hi <= sp.hi {
            match &exprs[i].kind {
                ExprKind::Calc { .. } | ExprKind::Induction { .. } => return true,
                _ => {}
            }
        }
    }
    false
}

/// Why the unit's ghost functions cannot be accepted, or empty. No walk reaches a ghost `fn` that
/// states no `ensures`, so a claim in its body would be accepted unchecked.
fn pcc_unwalked_ghost_claim(ast: &AstArena, root_count: usize) -> String with Alloc {
    let items = ast.items.as_slice();
    for ii in 0usize..items.len() {
        let it = &items[ii];
        if (it.span.file.0 as usize) >= root_count { continue; }
        let mut claims = false;
        match &it.kind {
            ItemKind::Fn(_) => claims = it.mods.ghost_span.is_some() && pcc_holds_claim(ast, it.span),
            ItemKind::Impl(imp) => {
                for mi in 0usize..imp.members.len() {
                    let mem = &imp.members[mi];
                    let ImplMemberKind::Fn(_) = &mem.kind else { continue; };
                    if mem.mods.ghost_span.is_some() && pcc_holds_claim(ast, mem.span) { claims = true; }
                }
            }
            ItemKind::Trait(tr) => {
                for mi in 0usize..tr.members.len() {
                    let mem = &tr.members[mi];
                    let TraitMemberKind::Fn(_) = &mem.kind else { continue; };
                    if mem.mods.ghost_span.is_some() && pcc_holds_claim(ast, mem.span) { claims = true; }
                }
            }
            _ => {}
        }
        if claims { return String::from_str("an `assert`, `calc` or `induction` in a ghost `fn` is not checked"); }
    }
    String::new()
}

// ---- `requires` of Functions Declared Outside the Unit ---------------------------------------------

/// The declarations a call leaving the unit may mean, and what `use` binds.
struct ForeignIndex {
    /// Name, the `impl` type or trait declaring it, whether a trait does, whether it has `requires`.
    /// An empty owner is an `impl` whose self type may be any type.
    decls: Vec<(String, String, bool, bool)>,
    types: Vec<String>,
    /// Generic parameter names: a qualifier written like one may stand for any type.
    generics: Vec<String>,
    /// `type Z = S;` as `(Z, S)`.
    aliases: Vec<(String, String)>,
    names: Vec<String>,
    paths: Vec<Vec<String>>,
    /// For each of `paths`, the directory `crate::` names; empty for `lang` and `std`.
    dirs: Vec<String>,
    /// The first segment of each glob import met while `own`.
    globs: Vec<String>,
    /// Whether the files being indexed are what the unit's own imports reach.
    own: bool,
}

fn pcc_index_fn(bs: &[u8], ast: &AstArena, name: DeclIdent, tail: &FnTail, owner: &str, in_trait: bool, ix: &mut ForeignIndex) with Alloc {
    let DeclIdent::Ident(sp) = name else { return; };
    let mut requires = false;
    for ci in 0u32..tail.clauses.len() {
        if ast.clauses.as_slice()[(tail.clauses.at(ci)).as_usize()].kind == ClauseKind::Requires { requires = true; }
    }
    ix.decls.push((pcc_slice_span_str(bs, sp), String::from_str(owner), in_trait, requires));
}

/// The last segment of a path type, or empty.
fn pcc_type_last_seg(bs: &[u8], ast: &AstArena, ty: compiler::front::parse::TypeId) -> String with Alloc {
    if let Option::Some(t) = ast.types.get(ty) {
        if let TypeKind::Path { path, .. } = &t.kind {
            if path.segs.len() > 0usize {
                if let PathSegKind::Ident(sp) = path.segs[path.segs.len() - 1usize].kind {
                    return pcc_slice_span_str(bs, sp);
                }
            }
        }
    }
    String::new()
}

fn pcc_push_generics(bs: &[u8], generics: &Vec<GenericParamAst>, out: &mut Vec<String>) with Alloc {
    for i in 0usize..generics.len() {
        if let GenericParamAst::Type { name, .. } = &generics[i] {
            let n = pcc_slice_span_str(bs, *name);
            if !pcc_has_name(out, n.as_str()) { out.push(n); }
        }
    }
}

/// Adds to `set` every name its members stand for under `use .. as` or `type`.
fn pcc_follow_aliases(ix: &ForeignIndex, set: &mut Vec<String>) with Alloc {
    for ni in 0usize..ix.names.len() {
        if ni >= ix.paths.len() || ix.paths[ni].len() == 0usize { continue; }
        let to = ix.paths[ni][ix.paths[ni].len() - 1usize].clone();
        if pcc_has_name(set, ix.names[ni].as_str()) && !pcc_has_name(set, to.as_str()) { set.push(to); }
    }
    for ai in 0usize..ix.aliases.len() {
        let to = ix.aliases[ai].1.clone();
        if pcc_has_name(set, ix.aliases[ai].0.as_str()) && !pcc_has_name(set, to.as_str()) { set.push(to); }
    }
}

fn pcc_index_foreign(bytes: Vec<u8>, dir: &str, ix: &mut ForeignIndex) with Alloc + div {
    let mut ast = AstArena::new();
    if pcc_parse_src_into_arena(FileId::from_raw(0u32), bytes.as_slice(), &mut ast).is_none() { return; }
    let Result::Ok(src) = String::from_utf8(bytes) else { return; };
    let bs = src.as_bytes();
    let empty: Vec<String> = Vec::new();
    let items = ast.items.as_slice();
    for ii in 0usize..items.len() {
        match &items[ii].kind {
            ItemKind::Fn(f) => pcc_push_generics(bs, &f.generics, &mut ix.generics),
            ItemKind::Trait(tr) => {
                pcc_push_generics(bs, &tr.generics, &mut ix.generics);
                for mi in 0usize..tr.members.len() {
                    if let TraitMemberKind::Fn(f) = &tr.members[mi].kind { pcc_push_generics(bs, &f.generics, &mut ix.generics); }
                }
            }
            ItemKind::Impl(imp) => {
                pcc_push_generics(bs, &imp.generics, &mut ix.generics);
                for mi in 0usize..imp.members.len() {
                    if let ImplMemberKind::Fn(f) = &imp.members[mi].kind { pcc_push_generics(bs, &f.generics, &mut ix.generics); }
                }
            }
            ItemKind::TypeAlias(t) => {
                if let DeclIdent::Ident(sp) = t.name {
                    if let Option::Some(ty) = t.aliased {
                        let to = pcc_type_last_seg(bs, &ast, ty);
                        if !to.is_empty() { ix.aliases.push((pcc_slice_span_str(bs, sp), to)); }
                    }
                }
            }
            _ => {}
        }
        match &items[ii].kind {
            ItemKind::Fn(f) => pcc_index_fn(bs, &ast, f.name, &f.tail, "", false, ix),
            ItemKind::AsmFn(f) => pcc_index_fn(bs, &ast, f.name, &f.tail, "", false, ix),
            ItemKind::Struct(x) => pcc_push_decl_name(src.as_str(), x.name, &mut ix.types),
            ItemKind::Enum(x) => pcc_push_decl_name(src.as_str(), x.name, &mut ix.types),
            ItemKind::Trait(tr) => {
                let DeclIdent::Ident(tsp) = tr.name else { continue; };
                let owner = pcc_slice_span_str(bs, tsp);
                ix.types.push(owner.clone());
                for mi in 0usize..tr.members.len() {
                    if let TraitMemberKind::Fn(f) = &tr.members[mi].kind {
                        pcc_index_fn(bs, &ast, f.name, &f.tail, owner.as_str(), true, ix);
                    }
                }
            }
            // An operation's `requires` is checked nowhere, so a call of it has one.
            ItemKind::Effect(ef) => {
                let DeclIdent::Ident(esp) = ef.name else { continue; };
                let owner = pcc_slice_span_str(bs, esp);
                ix.types.push(owner.clone());
                for mi in 0usize..ef.members.len() {
                    match &ef.members[mi].kind {
                        EffectMemberKind::Op(op) => {
                            let DeclIdent::Ident(sp) = op.name else { continue; };
                            let mut requires = false;
                            for ci in 0u32..op.clauses.len() {
                                if ast.clauses.as_slice()[(op.clauses.at(ci)).as_usize()].kind == ClauseKind::Requires { requires = true; }
                            }
                            ix.decls.push((pcc_slice_span_str(bs, sp), owner.clone(), false, requires));
                        }
                        EffectMemberKind::GhostFn { func, .. } => pcc_index_fn(bs, &ast, func.name, &func.tail, owner.as_str(), false, ix),
                    }
                }
            }
            ItemKind::Impl(imp) => {
                let mut owner = pcc_type_last_seg(bs, &ast, imp.self_ty);
                // A blanket `impl<T> .. for T` is for any type.
                let mut own_generics: Vec<String> = Vec::new();
                pcc_push_generics(bs, &imp.generics, &mut own_generics);
                if pcc_has_name(&own_generics, owner.as_str()) { owner = String::new(); }
                for mi in 0usize..imp.members.len() {
                    if let ImplMemberKind::Fn(f) = &imp.members[mi].kind {
                        pcc_index_fn(bs, &ast, f.name, &f.tail, owner.as_str(), false, ix);
                    }
                }
            }
            ItemKind::Use(tree) => {
                let mut globs: Vec<String> = Vec::new();
                pcc_use_bindings(src.as_str(), tree, &empty, &mut ix.names, &mut ix.paths, &mut globs);
                if ix.own {
                    for gi in 0usize..globs.len() { ix.globs.push(globs[gi].clone()); }
                }
            }
            _ => {}
        }
    }
    while ix.dirs.len() < ix.paths.len() decreases ix.paths.len() - ix.dirs.len() { ix.dirs.push(String::from_str(dir)); }
}

fn pcc_index_foreign_dir(dir: &str, ix: &mut ForeignIndex, depth: u32) with Alloc + div + World
    decreases depth
{
    if depth == 0u32 { return; }
    let Result::Ok(entries) = read_dir_entries(dir) else { return; };
    for i in 0usize..entries.len() {
        let (name, is_dir) = &entries[i];
        let n = name.as_str();
        if n == "." || n == ".." { continue; }
        let path = path_join(dir, n);
        if *is_dir {
            pcc_index_foreign_dir(path.as_str(), ix, depth - 1u32);
        } else if n.ends_with(".tl") {
            if let Result::Ok(bytes) = fs_read(path.as_str()) { pcc_index_foreign(bytes, "", ix); }
        }
    }
}

fn pcc_path_segs(name: &str) -> Vec<String> with Alloc {
    let bs = name.as_bytes();
    let mut out: Vec<String> = Vec::new();
    let mut cur = String::new();
    for i in 0usize..bs.len() {
        if bs[i] == b':' {
            if !cur.is_empty() { out.push(cur.clone()); cur = String::new(); }
        } else {
            cur.push(bs[i] as char);
        }
    }
    if !cur.is_empty() { out.push(cur); }
    out
}

/// Whether the walk has the declaration of `raw`, whose `requires` it then proves.
fn pcc_declares_callee(co: &CoreElabOutput, raw: u64) -> bool {
    for i in 0usize..co.prog.funs.entries.len() {
        if co.prog.funs.entries[i].0.raw() == raw { return true; }
    }
    for i in 0usize..co.prog.externs.entries.len() {
        if co.prog.externs.entries[i].0.raw() == raw { return true; }
    }
    false
}

/// Why a call leaving the unit cannot be accepted, or empty. Only the `requires` of declarations
/// the walk has are proven, so a call of any other function is refused when a declaration it may
/// mean (in `lang`, `std`, the unit or what `use` reaches) has a `requires`, or none is found.
fn pcc_unchecked_foreign_requires(
    file_path: &str,
    ws_opt: Option<&LoadedWorkspace>,
    srcs: &[String],
    co: &CoreElabOutput,
    linked: &Vec<u64>,
) -> String with Alloc + div + World {
    let mut calls: Vec<String> = Vec::new();
    for fi in 0usize..co.prog.funs.entries.len() {
        let fid = co.prog.funs.entries[fi].0;
        let fun = &co.prog.funs.entries[fi].1;
        for bi in 0usize..fun.blocks.entries.len() {
            let blk = &fun.blocks.entries[bi].1;
            for ii in 0usize..blk.body.len() {
                let (raw, is_extern) = match &blk.body[ii].0 {
                    Inst::Call(Callee::Direct(g), _) => (g.raw(), false),
                    Inst::Call(Callee::Extern(e), _) => (e.raw(), true),
                    Inst::Op(t, _) => match t.op {
                        CoreOp::FnRef(g) => (g.raw(), false),
                        _ => continue,
                    },
                    _ => continue,
                };
                if pcc_declares_callee(co, raw) { continue; }
                if !is_extern && pcc_has_u64(linked, raw) { continue; }
                for ni in 0usize..co.names.entries.len() {
                    if co.names.entries[ni].0 != fid { continue; }
                    if is_extern {
                        let ps = &co.names.entries[ni].1.extern_paths.entries;
                        for pi in 0usize..ps.len() {
                            if ps[pi].0.raw() == raw && !pcc_has_name(&calls, ps[pi].1.as_str()) { calls.push(ps[pi].1.clone()); }
                        }
                    } else {
                        let ps = &co.names.entries[ni].1.fun_paths.entries;
                        for pi in 0usize..ps.len() {
                            if ps[pi].0.raw() == raw && !pcc_has_name(&calls, ps[pi].1.as_str()) { calls.push(ps[pi].1.clone()); }
                        }
                    }
                }
            }
        }
    }
    if calls.len() == 0usize && co.foreign_spec_calls.len() == 0usize { return String::new(); }

    let mut named: Vec<String> = Vec::new();
    for i in 0usize..calls.len() { named.push(calls[i].clone()); }
    for i in 0usize..co.foreign_spec_calls.len() { named.push(co.foreign_spec_calls[i].clone()); }
    let ix = pcc_foreign_index(file_path, ws_opt, srcs, named.as_slice());

    // A call in ghost code owes the `requires` of what it calls, which nothing checks. A path that
    // names no declaration is a builtin of specifications, with none.
    for ci in 0usize..co.foreign_spec_calls.len() {
        let may = pcc_foreign_candidates(&ix, co.foreign_spec_calls[ci].as_str());
        for i in 0usize..may.len() {
            if ix.decls[may[i]].3 {
                let mut why = String::from_str("the `requires` of a function outside this unit is not checked: `");
                why.push_str(co.foreign_spec_calls[ci].as_str());
                why.push_str("`");
                return why;
            }
        }
    }
    if calls.len() == 0usize { return String::new(); }

    // A glob may supply any name. A workspace indexes every file of its crates, but a unit on its
    // own indexes only the files of the names `use` binds.
    for gi in 0usize..ix.globs.len() {
        let head = ix.globs[gi].as_str();
        let mut indexed = head == "std" || head == "lang";
        if let Option::Some(ws) = ws_opt {
            if head == "crate" || head == "self" || head == "super"
                || ws.exports.crate_by_name.contains_key(&ix.globs[gi]) { indexed = true; }
        }
        if !indexed {
            let mut why = String::from_str("a glob import may supply a called function, so its `requires` is not checked: `use ");
            why.push_str(head);
            why.push_str("::..::*`");
            return why;
        }
    }

    for ci in 0usize..calls.len() {
        let segs = pcc_path_segs(calls[ci].as_str());
        if segs.len() == 0usize { continue; }
        let may = pcc_foreign_candidates(&ix, calls[ci].as_str());
        let found = may.len() > 0usize;
        let mut requires = false;
        for i in 0usize..may.len() {
            if ix.decls[may[i]].3 { requires = true; }
        }
        if requires || !found {
            let mut why = String::from_str(if requires {
                "the `requires` of a function outside this unit is not checked: `"
            } else {
                "no declaration of a called function is found, so its `requires` is not checked: `"
            });
            why.push_str(calls[ci].as_str());
            why.push_str("`");
            return why;
        }
    }
    String::new()
}

/// Indexes the declarations a unit's calls may mean: the unit's, its workspace's, those `use`
/// reaches and, last, `lang` and `std`.
fn pcc_foreign_index(
    file_path: &str,
    ws_opt: Option<&LoadedWorkspace>,
    srcs: &[String],
    calls: &[String],
) -> ForeignIndex with Alloc + div + World {
    let mut ix = ForeignIndex { decls: Vec::new(), types: Vec::new(), generics: Vec::new(), aliases: Vec::new(), names: Vec::new(), paths: Vec::new(), dirs: Vec::new(), globs: Vec::new(), own: true };
    let ancestors = pcc_library_ancestors(file_path);
    let unit_dir = path_dirname(path_normalize(file_path).as_str());
    for si in 0usize..srcs.len() {
        let mut bytes: Vec<u8> = Vec::with_capacity(srcs[si].len());
        bytes.extend_from_slice(srcs[si].as_bytes());
        pcc_index_foreign(bytes, unit_dir.as_str(), &mut ix);
    }
    // A workspace holds every crate the unit can call, whichever of its files declares the item.
    if let Option::Some(ws) = ws_opt {
        for ci in 0usize..ws.crates.len() {
            let krate = &ws.crates[ci];
            for fi in 0usize..krate.files.len() {
                let mut bytes: Vec<u8> = Vec::with_capacity(krate.files[fi].source.len());
                bytes.extend_from_slice(krate.files[fi].source.as_bytes());
                pcc_index_foreign(bytes, krate.root_dir.as_str(), &mut ix);
            }
        }
    }
    // A full path needs no `use`.
    for ci in 0usize..calls.len() {
        let segs = pcc_path_segs(calls[ci].as_str());
        if segs.len() < 2usize { continue; }
        ix.names.push(segs[segs.len() - 1usize].clone());
        ix.paths.push(segs);
        ix.dirs.push(unit_dir.clone());
    }

    let mut seen: Vec<String> = Vec::new();
    let mut pi: usize = 0usize;
    while pi < 8192usize decreases 8192usize - pi {
        if pi >= ix.paths.len() {
            if !ix.own { break; }
            // The libraries come last: only a glob met before them can give the unit a name.
            ix.own = false;
            for ai in 0usize..ancestors.len() {
                let lang_dir = path_join(ancestors[ai].as_str(), "lang");
                if fs_exists(path_join(lang_dir.as_str(), "int.tl").as_str()) {
                    pcc_index_foreign_dir(lang_dir.as_str(), &mut ix, 4u32);
                    pcc_index_foreign_dir(path_join(ancestors[ai].as_str(), "std").as_str(), &mut ix, 4u32);
                    break;
                }
            }
            if pi >= ix.paths.len() { break; }
        }
        let mut path: Vec<String> = Vec::new();
        for k in 0usize..ix.paths[pi].len() { path.push(ix.paths[pi][k].clone()); }
        let dir = ix.dirs[pi].clone();
        pi += 1usize;
        if path.len() == 0usize { continue; }
        let head = path[0usize].clone();
        let h = head.as_str();
        if h == "std" || h == "lang" { continue; }
        let mut found = String::new();
        let mut cdir = String::new();
        if h == "crate" || h == "self" || h == "super" {
            if dir.is_empty() { continue; }
            if let Option::Some(p) = pcc_probe_crate_dir_for_use(dir.as_str(), &path) { found = p; cdir = dir; }
        } else {
            if let Option::Some(ws) = ws_opt {
                if let Option::Some(dc) = ws.exports.crate_by_name.get(&head) {
                    let root = ws.crates[*dc].root_dir.as_str();
                    if let Option::Some(p) = pcc_probe_crate_dir_for_use(root, &path) { found = p; cdir = String::from_str(root); }
                }
            }
            for ai in 0usize..ancestors.len() {
                if !found.is_empty() { break; }
                let cand = path_normalize(path_join(ancestors[ai].as_str(), h).as_str());
                if let Option::Some(p) = pcc_probe_crate_dir_for_use(cand.as_str(), &path) { found = p; cdir = cand.clone(); }
            }
        }
        if found.is_empty() || pcc_has_name(&seen, found.as_str()) { continue; }
        if let Result::Ok(bytes) = fs_read(found.as_str()) { pcc_index_foreign(bytes, cdir.as_str(), &mut ix); }
        seen.push(found);
    }
    ix
}

/// The positions in `ix.decls` that the call written `call` may mean.
fn pcc_foreign_candidates(ix: &ForeignIndex, call: &str) -> Vec<usize> with Alloc {
    let mut may: Vec<usize> = Vec::new();
    let segs = pcc_path_segs(call);
    if segs.len() == 0usize { return may; }
        // What the written name and qualifier may stand for under `use .. as`.
        let mut means: Vec<String> = Vec::new();
        means.push(segs[segs.len() - 1usize].clone());
        let mut quals: Vec<String> = Vec::new();
        if segs.len() >= 2usize { quals.push(segs[segs.len() - 2usize].clone()); }
        pcc_follow_aliases(ix, &mut means);
        pcc_follow_aliases(ix, &mut quals);
        // A qualifier that names no type, or is written like a generic parameter, is a module or
        // a type parameter: any owner may be meant.
        let mut typed = false;
        let mut generic = false;
        for qi in 0usize..quals.len() {
            if pcc_has_name(&ix.types, quals[qi].as_str()) { typed = true; }
            if pcc_has_name(&ix.generics, quals[qi].as_str()) { generic = true; }
        }
        if generic { typed = false; }
    for di in 0usize..ix.decls.len() {
        let d = &ix.decls[di];
        if !pcc_has_name(&means, d.0.as_str()) { continue; }
        if typed && !d.2 && !d.1.is_empty() {
            let mut owners: Vec<String> = Vec::new();
            owners.push(d.1.clone());
            pcc_follow_aliases(ix, &mut owners);
            let mut shared = false;
            for oi in 0usize..owners.len() {
                if pcc_has_name(&quals, owners[oi].as_str()) { shared = true; }
            }
            if !shared { continue; }
        }
        may.push(di);
    }
    may
}

/// Seeds `ExternSig.contract.post` in `co.prog.externs` ONLY for standard-library (`std` / `lang`)
/// external callees referenced by `co.names` (NEVER unverified user/dependency crates!), returning
/// the count of seeded stdlib postconditions so trust assumptions are explicitly reported (`ext_ensures=`).
fn pcc_seed_extern_contracts_from_imports(
    srcs: &[String],
    ast: &AstArena,
    hir: &HirArena,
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

    // 2. For each referenced extern `"Type::method"` (or `"func"`), find the imported `.tl` file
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

        // Strictly trust ONLY `std` and `lang` standard-library contracts (never unverified user
        // deps!), and only for a call that can mean nothing else.
        if !has_ty && hir.has_unresolved_method_call(method_name_s.as_str()) { continue; }
        let (true, Option::Some(segs)) = pcc_std_meaning(srcs, ast, lookup_sym.as_str()) else { continue; };
        // `pcc_foreign_library` has refused any other `std` or `lang`: read the toolchain's.
        let Option::Some(dep_path) = pcc_probe_crate_dir_for_use(segs[0usize].as_str(), &segs) else { continue; };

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
pub fn run_precheck_cli(file_path: &str) -> (String, u8) with Alloc + World + div {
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

/// Front-end diagnostics of files that are about to be proved or compiled.  A program with any
/// error must be neither: counts errors and keeps the first one (`code: message`, with its line
/// when the diagnostic has a span).
fn pcc_note_front_err(d: &Diagnostic, srcs: &Vec<String>, count: &mut usize, first_err: &mut String) with Alloc + div {
    if d.severity != DiagSeverity::Error {
        return;
    }
    *count = (*count).wrapping_add(1usize);
    if !first_err.is_empty() {
        return;
    }
    first_err.push_str(d.code.as_str());
    first_err.push_str(": ");
    first_err.push_str(d.message.as_str());
    if let Option::Some(sp) = &d.span {
        // `line` is the file index plus one and `col` the byte offset plus one.
        let fi = (sp.line as usize).wrapping_sub(1usize);
        if fi < srcs.len() {
            let src = srcs[fi].as_bytes();
            let end = if (sp.col as usize) <= src.len() { (sp.col as usize).wrapping_sub(1usize) } else { src.len() };
            let mut line: u64 = 1u64;
            let mut bi: usize = 0usize;
            while bi < end && bi < src.len()
                decreases src.len() - bi
            {
                if src[bi] == b'\n' {
                    line = line.wrapping_add(1u64);
                }
                bi += 1usize;
            }
            first_err.push_str(" (line ");
            push_u64_dec(first_err, line);
            first_err.push_str(")");
        }
    }
}

/// A program Core₀ cannot model is `unproved` (nothing proved, nothing emitted); any other
/// elaboration error is `check_err`.
fn pcc_elab_fail_report(unsupported_only: bool, detail: String, check_us: u64, file_path: &str) -> PccReport with Alloc {
    if unsupported_only {
        empty_pcc_report(3u8, "unproved", detail, check_us, file_path)
    } else {
        empty_pcc_report(2u8, "check_err", detail, check_us, file_path)
    }
}

/// Core0 elaboration.  A crate with any error diagnostic must not be proved or compiled:
/// `first_err` receives the first one (`code: message`, with its line in `src`), preferring a
/// real error over an `unsupported-construct`.  `unsupported_only` says that every error was a
/// construct Core₀ cannot model: the program is then `unproved`, not wrong.
///
/// `t12-lossy-as-cast` is exempt: the type checker rejects lossy `as`, so only the model width is
/// off (untracked values are 64-bit), and the placeholder is the unchanged value.
fn pcc_elaborate_core0(hir: &HirArena, src: &[u8], first_err: &mut String, unsupported_only: &mut bool) -> CoreElabOutput with Alloc + div {
    *unsupported_only = true;
    let mut exempt: usize = 0usize;
    let co = handle {
        handle {
            elaborate_crate_to_core0(hir)
        } with {
            Steps::tick(_n) => { resume }
        }
    } with {
        Diag::report(d) => {
            if d.severity == DiagSeverity::Error && d.code.as_str() == "t12-lossy-as-cast" {
                exempt = exempt.wrapping_add(1usize);
            } else if d.severity == DiagSeverity::Error {
                let other = d.code.as_str() != "unsupported-construct";
                if first_err.is_empty() || (other && *unsupported_only) {
                    let mut msg = d.code.clone();
                    msg.push_str(": ");
                    msg.push_str(d.message.as_str());
                    if let Option::Some(sp) = &d.span {
                        let mut line: u64 = 1u64;
                        let end = if (sp.col as usize) < src.len() { sp.col as usize } else { src.len() };
                        for bi in 0usize..end {
                            if src[bi] == b'\n' { line = line.wrapping_add(1u64); }
                        }
                        msg.push_str(" (line ");
                        push_u64_dec(&mut msg, line);
                        msg.push_str(")");
                    }
                    *first_err = msg;
                }
                if other {
                    *unsupported_only = false;
                }
            }
            resume
        }
    };
    if co.error_count > exempt && first_err.is_empty() {
        first_err.push_str("elaboration-error");
        *unsupported_only = false;
    }
    co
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

/// The extra lines of a proof failure (`SpecElabErr::notes`), written before its verdict line.
fn pcc_write_notes(notes: String) with World + div {
    let bytes = notes.as_bytes();
    let max_len: usize = isize::MAX.cast_unsigned();
    if bytes.len() > 0usize && bytes.len() <= max_len {
        let _ = write_all(STDERR, bytes);
    }
}

/// A `--file` run: the files it proves, and whether their runtime checks may trap.
struct PccFileRun {
    filters: Vec<String>,
    /// Every function is walked as `with trap`: its runtime checks are kept, not proven.
    allow_traps: bool,
}

impl Drop for PccFileRun {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let PccFileRun { filters, allow_traps } = self;
        let _ = (filters, allow_traps);
    }
}

/// The files of the `mod` tree that `filters` name, in filter order; each filter names one.
fn pcc_chosen_files(root_crate: &LoadedCrate, root_count: usize, filters: &[String]) -> Result<Vec<usize>, String> with Alloc + div {
    let mut chosen: Vec<usize> = Vec::new();
    for f in 0usize..filters.len() {
        let mut found = false;
        for i in 0usize..root_count {
            if i >= root_crate.files.len() || !str_contains_sub(root_crate.files[i].path.as_str(), filters[f].as_str()) { continue; }
            found = true;
            let mut dup = false;
            for k in 0usize..chosen.len() { if chosen[k] == i { dup = true; break; } }
            if !dup { chosen.push(i); }
        }
        if !found {
            let mut why = String::from_str("no file of the root crate matches `--file ");
            why.push_str(filters[f].as_str());
            why.push('`');
            return Result::Err(why);
        }
    }
    Result::Ok(chosen)
}

/// The chosen files of a `--file` run, each checked and lowered on its own, their calls into each
/// other linked.
struct PccFileUnits {
    /// The chosen sources, then those declaring the traits they implement (`lib_files`), then the
    /// crate's other files (`unseen`).
    srcs: Vec<String>,
    files: Vec<AstFile>,
    ast: AstArena,
    lib_files: Vec<AstFile>,
    /// Not part of the unit: read only for the methods they give the unit's types.
    unseen: Vec<AstFile>,
    paths: Vec<String>,
    hirs: Vec<HirArena>,
}

impl Drop for PccFileUnits {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let PccFileUnits { srcs, files, ast, lib_files, unseen, paths, hirs } = self;
        let _ = (srcs, files, ast, lib_files, unseen, paths, hirs);
    }
}

/// The units of the chosen files, or the status (2 `check_err`, 3 `unproved`) and why not.
fn pcc_file_units(ws: &LoadedWorkspace, manifest_path: &str, chosen: &Vec<usize>) -> Result<PccFileUnits, (u8, String)>
    with Alloc + div + trap + World
{
    let root_idx = ws.root_crate_idx;
    let root_crate = &ws.crates[root_idx];
    let mut ast = AstArena::new();
    let mut srcs: Vec<String> = Vec::new();
    let mut files: Vec<AstFile> = Vec::new();
    let mut paths: Vec<String> = Vec::new();
    let mut modules: Vec<String> = Vec::new();
    for ci in 0usize..chosen.len() {
        let f = &root_crate.files[chosen[ci]];
        let src_str = f.source.clone();
        match pcc_parse_src_into_arena(FileId::from_raw(u32::truncate(ci)), src_str.as_bytes(), &mut ast) {
            Option::Some(af) => {
                srcs.push(src_str);
                files.push(af);
            }
            Option::None => return Result::Err((2u8, String::from_str("module parse failed"))),
        }
        paths.push(f.path.clone());
        let is_entry = match &root_crate.entry_rel_path {
            Option::Some(e) => e.as_str() == f.rel_path.as_str(),
            Option::None => false,
        };
        modules.push(if is_entry { String::new() } else { f.mod_path_str.clone() });
    }
    // A law resolves a name by its last segment: refuse one that means a file not chosen.
    if let Option::Some(why) = outside_run_reference(srcs.as_slice(), files.as_slice(), &ast, &modules) {
        return Result::Err((3u8, why));
    }
    let implements = pcc_implements_trait(&ast);
    // A unit does not see a trait's contracts in a file that is not chosen.
    if implements && pcc_states_trait_contract(&root_crate.arena) {
        return Result::Err((3u8, String::from_str("a chosen file implements a trait, and a trait of the crate states a contract, which nothing proves")));
    }
    let trait_sources = if implements { pcc_trait_decl_sources(manifest_path, Option::Some(ws)) } else { Vec::new() };
    let crate_items = pcc_build_crate_item_index(ws);
    // Declarations of every file of the crate, so that each file sees its siblings'.
    let mut ext_type_env = WorkspaceTypeEnv::new();
    let mut sibling_enums: Vec<DefId> = Vec::new();
    let mut def_sites: Vec<WsDefSite> = Vec::new();
    let crate_assocs =
        ws_record_crate_decls(ws, root_idx, &crate_items, true, &mut ext_type_env, &mut sibling_enums, &mut def_sites);
    let mut int_sigs = ExternOpenMap::new();
    for i in 0usize..root_crate.files.len() {
        let f = &root_crate.files[i];
        let is_entry = match &root_crate.entry_rel_path {
            Option::Some(e) => e.as_str() == f.rel_path.as_str(),
            Option::None => false,
        };
        let mp = if is_entry { "" } else { f.mod_path_str.as_str() };
        add_file_int_sigs(&mut int_sigs, mp, f.source.as_bytes(), &f.ast, &root_crate.arena);
    }
    let mut hirs: Vec<HirArena> = Vec::with_capacity(chosen.len());
    for fi in 0usize..chosen.len() {
        if fi >= srcs.len() || fi >= files.len() { break; }
        let fbytes = srcs[fi].as_bytes();
        let one_file: [AstFile; 1] = [pcc_clone_ast_file(&files[fi])];
        let (ptab, tscope, lang_pairs) = ws_workspace_prelude(ws);
        let mut res_f: Resolver = ws_new_file_resolver(ws, root_idx, &crate_items, chosen[fi], ptab, tscope);
        ws_register_all_extern_assocs(&mut res_f, &crate_assocs);
        let mut tc_f: TypeChecker = TypeChecker::new();
        // The workspace check above has the whole program.
        tc_f.unknowns_checked_elsewhere = true;
        if root_crate.name.as_str() != "std" && root_crate.name.as_str() != "lang" {
            tc_f.orphan_home = Option::Some(root_crate.crate_id);
        }
        for ei in 0usize..sibling_enums.len() {
            tc_f.seed_enum_from_env(sibling_enums[ei], &ext_type_env);
        }
        res_f.register_source(one_file[0usize].file, srcs[fi].clone());
        tc_f.register_source(one_file[0usize].file, srcs[fi].clone());
        let mut front_err_count: usize = 0usize;
        let mut first_front_err = String::new();
        let mut rm_f = handle {
            res_f.resolve_crate(&one_file, &ast)
        } with {
            Diag::report(d) => {
                pcc_note_front_err(&d, &srcs, &mut front_err_count, &mut first_front_err);
                resume
            }
        };
        ws_seed_lang_items_with_ws(&mut rm_f, &lang_pairs);
        ws_alias_module_items(ws, root_idx, chosen[fi], &rm_f, &ext_type_env, &mut tc_f);
        let assoc_effects = ws_seed_assoc_rows(ws, &mut tc_f);
        let mut ty_f = handle {
            tc_f.check_crate_with_env(&one_file, &ast, &rm_f, &ext_type_env)
        } with {
            Diag::report(d) => {
                pcc_note_front_err(&d, &srcs, &mut front_err_count, &mut first_front_err);
                resume
            }
        };
        ws_note_workspace_effects(ws, &assoc_effects, &mut ty_f);
        if front_err_count > 0usize {
            let mut why = paths[fi].clone();
            why.push_str(": ");
            why.push_str(first_front_err.as_str());
            return Result::Err((2u8, why));
        }
        // Function ids hash this digest, so two files of the same text need different ones.
        let mut digest = std::tools::blake3::Hasher::new();
        let rel = root_crate.files[chosen[fi]].rel_path.as_str().as_bytes();
        digest.update_u64_le(rel.len() as u64);
        digest.update(rel);
        digest.update(fbytes);
        hirs.push(lower_crate_to_hir_with_extern(
            root_crate.name.clone(),
            digest.finalize(),
            fbytes,
            &one_file,
            &ast,
            &rm_f,
            &ty_f,
            &int_sigs,
        ));
    }
    // A call into another chosen file is a direct call, verified against that function.
    let mut sites: Vec<(DefId, usize, u32)> = Vec::new();
    for k in 0usize..def_sites.len() {
        for j in 0usize..chosen.len() {
            if root_crate.files[chosen[j]].file_id == def_sites[k].file {
                sites.push((def_sites[k].def, j, def_sites[k].lo));
            }
        }
    }
    link_file_calls(&mut hirs, &sites);
    let lib_files = pcc_add_trait_decl_files(&trait_sources, &mut srcs, &mut ast);
    let mut unseen: Vec<AstFile> = Vec::new();
    for i in 0usize..root_crate.files.len() {
        if pcc_is_chosen(chosen, u32::truncate(i)) { continue; }
        let src = root_crate.files[i].source.clone();
        match pcc_parse_src_into_arena(FileId::from_raw(u32::truncate(srcs.len())), src.as_bytes(), &mut ast) {
            Option::Some(af) => {
                srcs.push(src);
                unseen.push(af);
            }
            Option::None => return Result::Err((2u8, String::from_str("module parse failed"))),
        }
    }
    Result::Ok(PccFileUnits { srcs, files, ast, lib_files, unseen, paths, hirs })
}

/// A call cycle through several files that only `decreases` measures end, with a chosen file in
/// it: the walk of one file does not check the measures of calls into another.
fn pcc_cycle_across_files(hir: &HirArena, chosen: &Vec<usize>) -> bool {
    for c in 0usize..hir.measured_cycles.len() {
        let cycle = &hir.measured_cycles[c];
        let mut first: Option<u32> = Option::None;
        let mut spans = false;
        let mut picked = false;
        for m in 0usize..cycle.len() {
            let i = cycle[m].index() as usize;
            if i >= hir.item_files.len() { continue; }
            let f = hir.item_files[i];
            match first {
                Option::Some(g) => { if g != f { spans = true; } }
                Option::None => { first = Option::Some(f); }
            }
            for k in 0usize..chosen.len() { if chosen[k] == f as usize { picked = true; } }
        }
        if spans && picked { return true; }
    }
    false
}

fn pcc_hir_has_main(hir: &HirArena) -> bool with Alloc {
    for i in 0usize..hir.items.len() {
        let HirItemKind::Fn { body, .. } = &hir.items[i].kind else { continue; };
        if body.is_none() { continue; }
        let path = format_item_path_core(hir, hir.items[i].id);
        if path.as_str() == "main" || path.as_str() == "crate::main" { return true; }
    }
    false
}

/// Makes each function outside the `chosen` files a declaration, and forgets what their bodies
/// hold, so that the checks of the code and a back end see only the chosen ones while they know
/// every type's layout.
fn pcc_declare_unchosen(hir: &mut HirArena, chosen: &Vec<usize>) with Alloc + div {
    let mut dropped: Vec<HirExprId> = Vec::new();
    for i in 0usize..hir.items.len() {
        if i >= hir.item_files.len() { break; }
        if pcc_is_chosen(chosen, hir.item_files[i]) { continue; }
        if let HirItemKind::Fn { body, .. } = &hir.items[i].kind {
            if let Option::Some(b) = body { dropped.push(hir.body(*b).root); }
        }
        if let HirItemKind::Fn { body, .. } = &mut hir.items[i].kind { *body = Option::None; }
    }
    for _step in 0usize..(hir.exprs.len() * 4usize + 64usize) {
        let Option::Some(e) = dropped.pop() else { break; };
        let k = e.index() as usize;
        if k >= hir.exprs.len() { continue; }
        push_children(hir, e, true, &mut dropped);
        hir.exprs[k].mode = HirMode::Ghost;
        hir.exprs[k].kind = HirExprKind::LitBool(false);
    }
    // An entry of a file outside the run is marked as a ghost one, which Core0 does not report.
    for i in 0usize..hir.unsupported.len() {
        if i >= hir.unsupported_files.len() { break; }
        if !pcc_is_chosen(chosen, hir.unsupported_files[i]) { hir.unsupported[i].ghost_item = true; }
    }
}

fn pcc_is_chosen(chosen: &Vec<usize>, file: u32) -> bool {
    for k in 0usize..chosen.len() {
        if chosen[k] == file as usize { return true; }
    }
    false
}

/// The `PROVE_SPEC` line of a `--file` run and its exit code; a refused law or walk exits 1.
fn pcc_file_run_line(
    target: &str,
    rep: &PccReport,
    allow_traps: bool,
    kernel_mask: u8,
    emit_ndjson: bool,
    unit_out: &str,
    stored: bool,
) -> (String, u8) with Alloc + div {
    let mut out = String::from_str("PROVE_SPEC target=");
    out.push_str(target);
    if rep.status != 0u8 {
        out.push_str(" verdict=");
        out.push_str(rep.verdict.as_str());
        out.push_str(" detail=");
        out.push_str(rep.detail.as_str());
        return (out, if rep.verdict.as_str() == "reject" { 1u8 } else { rep.status });
    }
    pcc_push_u64_kv(&mut out, " files=", rep.spec_files as u64);
    pcc_push_u64_kv(&mut out, " inducts=", rep.inducts as u64);
    pcc_push_u64_kv(&mut out, " defs=", rep.defs as u64);
    pcc_push_u64_kv(&mut out, " laws=", rep.spec_laws as u64);
    pcc_push_u64_kv(&mut out, " helpers=", rep.helpers as u64);
    pcc_push_u64_kv(&mut out, " check_us=", rep.check_us);
    pcc_push_u64_kv(&mut out, " elab_us=", rep.elab_us);
    pcc_push_u64_kv(&mut out, " kernel_us=", rep.kernel_us);
    out.push_str(" kernels=");
    out.push_str(tlc_format_kernel_mask(kernel_mask).as_str());
    out.push_str(" ndjson=");
    out.push_str(if emit_ndjson { unit_out } else { "none" });
    if allow_traps { out.push_str(" traps=allowed"); }
    if stored {
        pcc_push_u64_kv(&mut out, " store_hits=", if rep.store_hits > 0usize { 1u64 } else { 0u64 });
        pcc_push_u64_kv(&mut out, " store_misses=", rep.store_misses as u64);
        pcc_push_u64_kv(&mut out, " store_tampered=", rep.store_tampered as u64);
    }
    out.push_str(" verdict=pass");
    (out, 0u8)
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
    member_alone: bool,
    dep_unknown: bool,
    t_check0: u64,
    target_x64: bool,
    // The files a `--file` run proves (indices into the root files), and `--allow-traps`.
    chosen_opt: Option<&Vec<usize>>,
    allow_traps: bool,
) -> PccReport with Alloc + div + trap + World {
    if !pcc_out_path.is_empty() {
        let _ = fs_remove_file(pcc_out_path);
    }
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

    // Sibling modules the unit names by `crate::..`; specification lowering types their items.
    let (mut elab_srcs, elab_files, mut elab_ast, elab_mods) = pcc_collect_spec_elab_inputs(file_path, ws_opt, root_count, &cg_srcs);
    let trait_sources = if pcc_implements_trait(&elab_ast) { pcc_trait_decl_sources(file_path, ws_opt) } else { Vec::new() };
    let lib_files = pcc_add_trait_decl_files(&trait_sources, &mut elab_srcs, &mut elab_ast);
    let mut root_hirs: Vec<HirArena> = Vec::with_capacity(1usize);
    if root_count > 0usize {
        let fbytes0 = cg_srcs[0usize].as_bytes();
        let fdigest0 = blake3_hash(fbytes0);
        let mut hir = if root_count == 1usize {
            let one_slice = cg_files.as_slice().sub_slice(0usize, 1usize);
            let mut int_sigs = ExternOpenMap::new();
            for i in root_count..elab_files.len() {
                add_file_int_sigs(&mut int_sigs, elab_mods[i].as_str(), elab_srcs[i].as_bytes(), &elab_files[i], &elab_ast);
            }
            lower_crate_to_hir_with_extern(String::from_str(crate_label), fdigest0, fbytes0, one_slice, &ast, res_map, types, &int_sigs)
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
        hir.certifying = true;
        hir.defer_unknown = !member_alone;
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

        let own = pcc_own_methods(cg_srcs.as_slice(), &ast, ws_opt);
        for i in 0usize..own.len() { hir.own_methods.push(own[i].clone()); }
        if let Option::Some(ws) = ws_opt {
            let (free, methods) = pcc_dep_spec_names(ws);
            for i in 0usize..free.len() { hir.dep_spec_names.push(free[i].clone()); }
            for i in 0usize..methods.len() { hir.dep_spec_methods.push(methods[i].clone()); }
        }

        if let Option::Some(m) = kernel_bad_name(&hir) {
            if c8_diags == 0usize {
                first_c8_err = m;
            }
            c8_diags += 1usize;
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

    if mode == MODE_CORE {
        let mut detail = String::new();
        if root_hirs.len() == 0usize {
            detail = String::from_str("there is no source to elaborate");
        } else {
            let mut unsupported_only = false;
            let co = pcc_elaborate_core0(&root_hirs[0usize], cg_srcs[0usize].as_bytes(), &mut detail, &mut unsupported_only);
            if detail.is_empty() {
                let text = core_lean_module(&root_hirs[0usize], &co);
                if let Result::Err(_) = fs_write(pcc_out_path, text.as_bytes()) {
                    detail = String::from_str("cannot write the `--emit-core` output");
                }
            }
        }
        let mut rep = if detail.is_empty() {
            empty_pcc_report(0u8, "emitted", detail, check_us, file_path)
        } else {
            empty_pcc_report(2u8, "check_err", detail, check_us, file_path)
        };
        pcc_copy_fn_counts(&mut rep, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
        rep.formatted_line = format_pcc_report_line(file_path, &rep);
        return rep;
    }

    if mode == MODE_CHECK && (dep_unknown || (root_hirs.len() > 0usize && root_hirs[0usize].unknown_callees.len() > 0usize)) {
        let why = String::from_str("the effects of a called function are not known here");
        let mut rep = empty_pcc_report(3u8, "unproved", why, check_us, file_path);
        pcc_copy_fn_counts(&mut rep, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
        rep.formatted_line = format_pcc_report_line(file_path, &rep);
        return rep;
    }

    // Neither mode proves anything, so neither may say `pass`.
    if mode == MODE_CHECK || mode == MODE_LEAVES {
        let mut rep = empty_pcc_report(0u8, "unverified", String::new(), check_us, file_path);
        pcc_copy_fn_counts(&mut rep, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
        rep.formatted_line = format_pcc_report_line(file_path, &rep);
        return rep;
    }

    // What is proved: the whole program, or under `--file` the chosen files, each lowered on its
    // own with its calls into the other chosen ones linked, after the checks of the whole.
    let t_model0 = pcc_now_ns();
    let unit_ns = pcc_sanitize_unit_ns(file_path);
    let mut stats = ProveStats::new();
    let mut ext_ensures_seeded: usize = 0usize;
    let mut foreign_requires = String::new();
    // `contract` bindings are checked against whatever base there is: their constants are what
    // the theorems state.
    if root_hirs.len() > 0usize {
        if let Result::Err(msg) = check_contract_items(&root_hirs[0usize], base_bytes_opt) {
            return pcc_fail_model_report("check_err", msg, check_us, t_model0, file_path, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
        }
    }
    // A proof base of its own must declare the `#[kernel]` constants of the root crate at the
    // types their signatures read as. (The pinned Init base declares no specification.)
    if let (Option::Some(base_bs), Option::Some(base_sp)) = (base_bytes_opt, base_spec_opt) {
        if root_hirs.len() > 0usize && !digest256_eq(&base_sp.ndjson_sha256, &pinned_init_base_spec().ndjson_sha256) {
            if let Result::Err(msg) = check_hir_bindings(&root_hirs[0usize], base_bs) {
                return pcc_fail_model_report("check_err", msg, check_us, t_model0, file_path, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
            }
        }
    }
    if root_hirs.len() == 0usize {
        let why = String::from_str("missing Core0 elaboration output");
        return pcc_fail_model_report("unproved", why, check_us, t_model0, file_path, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
    }
    let why = pcc_foreign_libraries(file_path, ws_opt);
    if !why.is_empty() {
        return pcc_fail_model_report("unproved", why, check_us, t_model0, file_path, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
    }
    let mut file_units: Option<PccFileUnits> = Option::None;
    if let (Option::Some(chosen), Option::Some(ws)) = (chosen_opt, ws_opt) {
        if pcc_cycle_across_files(&root_hirs[0usize], chosen) {
            let why = String::from_str("a recursion through calls between files is not checked to end");
            return pcc_fail_model_report("unproved", why, check_us, t_model0, file_path, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
        }
        match pcc_file_units(ws, file_path, chosen) {
            Result::Ok(mut u) => {
                for k in 0usize..u.hirs.len() {
                    for i in 0usize..root_hirs[0usize].own_methods.len() { u.hirs[k].own_methods.push(root_hirs[0usize].own_methods[i].clone()); }
                    for i in 0usize..root_hirs[0usize].dep_spec_names.len() { u.hirs[k].dep_spec_names.push(root_hirs[0usize].dep_spec_names[i].clone()); }
                    for i in 0usize..root_hirs[0usize].dep_spec_methods.len() { u.hirs[k].dep_spec_methods.push(root_hirs[0usize].dep_spec_methods[i].clone()); }
                }
                // `--file` runs no certificate, so it never establishes a `#[kernel]` clause.
                for k in 0usize..u.hirs.len() {
                    let mut why = unchecked_contract_detail(&u.hirs[k]);
                    let obls = analyze_kernel_obligations(&u.hirs[k]);
                    if why.is_empty() && obls.targets.len() + obls.uncovered.len() > 0usize {
                        why = String::from_str("kernel-spec clauses need a Lean certificate, which --file does not check");
                    }
                    if !why.is_empty() {
                        return pcc_fail_model_report("unproved", why, check_us, t_model0, file_path, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
                    }
                }
                file_units = Option::Some(u);
            }
            Result::Err((status, why)) => {
                let verdict = if status == 2u8 { "check_err" } else { "unproved" };
                let mut rep = empty_pcc_report(status, verdict, why, check_us, file_path);
                pcc_copy_fn_counts(&mut rep, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
                rep.formatted_line = format_pcc_report_line(file_path, &rep);
                return rep;
            }
        }
    }
    // The back ends check the whole crate's Core0 under `--file`, as a file's own unit lacks the
    // layouts of its siblings' types: x86_64 all of it, as it links a program, and A64 the chosen
    // files' functions.
    let mut file_full: Option<CoreElabOutput> = Option::None;
    let mut file_chosen: Option<CoreElabOutput> = Option::None;
    // A destructor in a file that is not chosen still runs where a chosen function drops.
    let mut root_drops = String::new();
    if let (Option::Some(_), Option::Some(chosen)) = (&file_units, chosen_opt) {
        let mut roots: Vec<HirItemId> = Vec::new();
        for i in 0usize..root_hirs[0usize].items.len() {
            if i < root_hirs[0usize].item_files.len() && pcc_is_chosen(chosen, root_hirs[0usize].item_files[i]) {
                roots.push(root_hirs[0usize].items[i].id);
            }
        }
        root_drops = unfaithful_destructor_reached(&root_hirs[0usize], &roots);
        let mut err = String::new();
        let mut unsupported_only = false;
        if target_x64 && pcc_hir_has_main(&root_hirs[0usize]) {
            file_full = Option::Some(pcc_elaborate_core0(&root_hirs[0usize], cg_srcs[0usize].as_bytes(), &mut err, &mut unsupported_only));
        }
        if err.is_empty() {
            pcc_declare_unchosen(&mut root_hirs[0usize], chosen);
            file_chosen = Option::Some(pcc_elaborate_core0(&root_hirs[0usize], cg_srcs[0usize].as_bytes(), &mut err, &mut unsupported_only));
        }
        if !err.is_empty() {
            let mut rep = pcc_elab_fail_report(unsupported_only, err, check_us, file_path);
            pcc_copy_fn_counts(&mut rep, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
            rep.formatted_line = format_pcc_report_line(file_path, &rep);
            return rep;
        }
    }
    let hirs: &[HirArena] = match &file_units {
        Option::Some(u) => u.hirs.as_slice(),
        Option::None => root_hirs.as_slice(),
    };
    // Under `--file` a refused law or walk is reported as `reject`.
    let refused = if file_units.is_some() { "reject" } else { "unproved" };

    let mut cores: Vec<CoreElabOutput> = Vec::with_capacity(hirs.len());
    let mut declared_externs: Vec<Vec<ExternId>> = Vec::with_capacity(hirs.len());
    for k in 0usize..hirs.len() {
        let src: &[u8] = match &file_units {
            Option::Some(u) => u.srcs[k].as_bytes(),
            Option::None => cg_srcs[0usize].as_bytes(),
        };
        let mut elab_err = String::new();
        let mut unsupported_only = false;
        let mut co = pcc_elaborate_core0(&hirs[k], src, &mut elab_err, &mut unsupported_only);
        if !elab_err.is_empty() {
            let mut rep = pcc_elab_fail_report(unsupported_only, elab_err, check_us, file_path);
            pcc_copy_fn_counts(&mut rep, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
            rep.formatted_line = format_pcc_report_line(file_path, &rep);
            return rep;
        }
        declared_externs.push(pcc_declared_externs(&co));
        // Before seeding: an entry seeded for its `ensures` carries no `requires`. The walk of a
        // file proves the `requires` of its own functions and of those its calls are linked to.
        let why = match &file_units {
            Option::Some(u) => {
                let mut linked: Vec<u64> = Vec::new();
                for c in 0usize..hirs[k].linked_calls.len() { linked.push(hirs[k].linked_calls[c].1.fid); }
                let own = [u.srcs[k].clone()];
                pcc_unchecked_foreign_requires(u.paths[k].as_str(), ws_opt, &own, &co, &linked)
            }
            Option::None => pcc_unchecked_foreign_requires(file_path, ws_opt, cg_srcs.as_slice(), &co, &Vec::new()),
        };
        if file_units.is_some() && !why.is_empty() {
            return pcc_fail_model_report("unproved", why, check_us, t_model0, file_path, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
        }
        if foreign_requires.is_empty() { foreign_requires = why; }
        ext_ensures_seeded += pcc_seed_extern_contracts_from_imports(
            cg_srcs.as_slice(),
            &ast,
            &hirs[k],
            &mut co,
        );
        if pcc_vec_ctor_misbound(cg_srcs.as_slice(), &ast, &co) {
            let why = String::from_str("`Vec::new` is modelled as std's, but `Vec` may name something else in this crate");
            return pcc_fail_model_report("unproved", why, check_us, t_model0, file_path, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
        }
        let owner = pcc_std_spec_misbound(cg_srcs.as_slice(), &ast, &co);
        if !owner.is_empty() {
            let mut why = String::from_str("a spec's bare `");
            why.push_str(owner.as_str());
            why.push_str("` is modelled as std's, but the program may give the name another meaning");
            return pcc_fail_model_report("unproved", why, check_us, t_model0, file_path, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
        }
        let core_refs = refute_core_prog(&co, allow_traps);
        if core_refs.len() > 0usize {
            return pcc_fail_model_report("refuted", core_refs[0usize].anchor.clone(), check_us, t_model0, file_path, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
        }
        cores.push(co);
    }
    if file_units.is_some() {
        let why: String = link_core_programs(&mut cores);
        if !why.is_empty() {
            return pcc_fail_model_report("unproved", why, check_us, t_model0, file_path, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
        }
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

    let store_kind = if file_units.is_some() { "spec" } else { "unit" };
    let store_key_hex = if !store_dir.is_empty() {
        let key_tag = if file_units.is_none() && target_x64 { "unit@x86_64-linux" } else { store_kind };
        let key_srcs: &[String] = match &file_units {
            Option::Some(u) => u.srcs.as_slice(),
            Option::None => elab_srcs.as_slice(),
        };
        pcc_compute_spec_store_key(key_tag, unit_ns.as_str(), &base_digest, key_srcs)
    } else {
        String::new()
    };

    let run_internal_kernel = (kernel_mask & KERNEL_INTERNAL) != 0u8;
    let need_merged_stream = (emit_ndjson && !merged_out_path.is_empty())
        || (kernel_mask & KERNEL_NANODA) != 0u8
        || !store_dir.is_empty();

    // Obligations and proofs always come from the current source: the store never supplies them,
    // nor the elision facts (see `pcc_spec_store_settle`).
    let t_elab0 = pcc_now_ns();
    let mut site_notrap_hashes: Vec<Vec<(door::types::FunId, u32, DeclHash)>> = Vec::with_capacity(hirs.len());
    let mut spec_ctx = SpecElabCtx::new(unit_ns.as_str());
    // The walk below proves what the functional model leaves to it.
    spec_ctx.model_proofs.walker_follows = true;
    // What the elaborator reads, whose names must mean what they do to the compiler.
    let mut name_files: Vec<AstFile> = Vec::new();
    match (&file_units, chosen_opt) {
        (Option::Some(_), Option::Some(chosen)) => {
            for j in 0usize..chosen.len() {
                if chosen[j] < cg_files.len() { name_files.push(pcc_clone_ast_file(&cg_files[chosen[j]])); }
            }
        }
        _ => {
            for j in 0usize..elab_files.len() { name_files.push(pcc_clone_ast_file(&elab_files[j])); }
        }
    }
    let name_ast: &AstArena = if file_units.is_some() { &ast } else { &elab_ast };
    let name_srcs: &[String] = if file_units.is_some() { cg_srcs.as_slice() } else { elab_srcs.as_slice() };
    let externs = pcc_extern_traits(ws_opt);
    let traits = law_trait_truths(name_files.as_slice(), name_ast, res_map, root_count, &externs);
    let elaborated = match &file_units {
        Option::Some(u) => elaborate_ast_crate_spec_only(&mut spec_ctx, u.srcs.as_slice(), u.files.as_slice(), u.lib_files.as_slice(), u.unseen.as_slice(), &u.ast, traits, hirs, cores.as_slice()),
        Option::None => elaborate_ast_crate(
            &mut spec_ctx,
            elab_srcs.as_slice(),
            elab_files.as_slice(),
            lib_files.as_slice(),
            &elab_ast,
            traits,
            &hirs[0usize],
            &cores[0usize],
        ),
    };
    let elab_report = match elaborated {
        Result::Ok(r) => r,
        Result::Err(err) => {
            pcc_write_notes(err.notes());
            return pcc_fail_model_report(refused, err.message(), check_us, t_model0, file_path, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
        }
    };
    let trusted = pcc_trusted_crates(file_path, ws_opt, res_map.mod_tree.krate);
    if let Option::Some(why) = law_name_mismatch(name_srcs, name_files.as_slice(), name_ast, res_map, root_count, &trusted) {
        return pcc_fail_model_report(refused, why, check_us, t_model0, file_path, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
    }
    // Prove ALL non-`trap` executable machine-safety obligations directly over `core_out.prog.funs`!
    let mut core_safety_sites_proved: usize = 0usize;
    // Clauses only a certificate states, and clauses nothing checks, are reported by those checks
    // below; a refusal of the walk then stands together with theirs.
    let mut defer_walk = false;
    for k in 0usize..hirs.len() {
        let o = analyze_kernel_obligations(&hirs[k]);
        if o.targets.len() + o.uncovered.len() > 0usize || !unchecked_contract_detail(&hirs[k]).is_empty() {
            defer_walk = true;
        }
    }
    let mut walk_refusal = String::new();
    for k in 0usize..hirs.len() {
        match prove_core_prog_safety(&mut spec_ctx, &hirs[k], &cores[k], hirs, cores.as_slice(), allow_traps, defer_walk) {
            Result::Ok(srep) => {
                core_safety_sites_proved += srep.sites_proved;
                if walk_refusal.is_empty() { walk_refusal = srep.refusal.clone(); }
                pcc_write_notes(srep.refusal_notes.clone());
                site_notrap_hashes.push(srep.site_notrap_hashes);
            }
            Result::Err(err) => {
                pcc_write_notes(err.notes());
                if !defer_walk {
                    return pcc_fail_model_report(refused, err.message(), check_us, t_model0, file_path, leaves_count, fn_exec, fn_pure, fn_notrap, fn_trap, fn_div, fn_eff);
                }
                if walk_refusal.is_empty() { walk_refusal = err.message(); }
                site_notrap_hashes.push(Vec::new());
            }
        }
    }
    // A call whose `requires` the walk does not have is never proven.
    if walk_refusal.is_empty() { walk_refusal = foreign_requires; }
    if walk_refusal.is_empty() {
        walk_refusal = match &file_units {
            Option::Some(u) => pcc_unwalked_ghost_claim(&u.ast, hirs.len()),
            Option::None => pcc_unwalked_ghost_claim(&ast, root_count),
        };
    }
    // A call whose callee's effects are not known may do anything.
    if walk_refusal.is_empty() && root_hirs[0usize].unknown_callees.len() > 0usize {
        walk_refusal = String::from_str("the effects of a called function are not known here");
    }
    if walk_refusal.is_empty() && dep_unknown {
        walk_refusal = String::from_str("a dependency calls a function whose effects are not known");
    }
    stats.obligations_total += spec_ctx.safety_obs_proved;
    stats.laws_total += elab_report.laws_proved + core_safety_sites_proved;
    stats.thms_emitted += elab_report.laws_proved + core_safety_sites_proved + elab_report.helper_thms_emitted;
    let elab_us = pcc_now_ns().saturating_sub(t_elab0) / 1000u64;

    let mut u_bytes_out: Vec<u8> = Vec::new();
    let mut m_suffix_out: Vec<u8> = Vec::new();
    let mut kernel_us: u64 = 0u64;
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
        Result::Ok((u_bs, m_suf, ul, ml, kus)) => {
            u_bytes_out = u_bs;
            m_suffix_out = m_suf;
            unit_lines = ul;
            merged_lines = ml;
            kernel_us = kus;
        }
        Result::Err(err) => {
            precheck_err = err;
        }
    }

    if !store_dir.is_empty() && precheck_err.is_empty() && walk_refusal.is_empty() {
        let empty_sites: Vec<(door::types::FunId, u32, DeclHash)> = Vec::new();
        let (laws, obs, thms, sites) = if file_units.is_some() {
            (elab_report.laws_proved, 0usize, elab_report.laws_proved + elab_report.helper_thms_emitted, empty_sites.as_slice())
        } else {
            (stats.laws_total, stats.obligations_total, stats.thms_emitted, site_notrap_hashes[0usize].as_slice())
        };
        let blob = pcc_spec_store_blob(
            u32::truncate(elab_report.inductives_emitted),
            u32::truncate(elab_report.defs_emitted),
            u32::truncate(laws),
            u32::truncate(elab_report.helper_thms_emitted),
            u32::truncate(obs),
            u32::truncate(thms),
            u_bytes_out.as_slice(),
            m_suffix_out.as_slice(),
            sites,
        );
        let (hit, mismatch) = pcc_spec_store_settle(store_dir, store_kind, store_key_hex.as_str(), blob.as_slice());
        if hit {
            store_hits = if stats.thms_emitted > 0usize { stats.thms_emitted } else { 1usize };
        } else {
            store_misses += 1usize;
        }
        if mismatch { store_tampered += 1usize; }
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

    // Clauses that mention a `#[kernel]` spec are proven only by a certificate that Lean accepts
    // (under `--file` they were refused above).
    let root_obls = analyze_kernel_obligations(&root_hirs[0usize]);
    let has_obls = file_units.is_none() && root_obls.targets.len() + root_obls.uncovered.len() > 0usize;
    // A contract clause that no item keeps is never checked, so it is never a pass.
    let mut unchecked = String::new();
    // With or without codegen: what was proved is not what the source says.
    let mut unfaithful = String::new();
    for k in 0usize..hirs.len() {
        if unchecked.is_empty() { unchecked = unchecked_contract_detail(&hirs[k]); }
        if unfaithful.is_empty() { unfaithful = unfaithful_construct(&hirs[k]); }
        if unfaithful.is_empty() { unfaithful = core0_misreads(&hirs[k]); }
    }
    // A body with obligations that no verifier reaches is never a pass.
    if unchecked.is_empty() {
        if file_units.is_some() {
            for k in 0usize..hirs.len() {
                if unchecked.is_empty() { unchecked = unverified_body_detail(&hirs[k], &spec_ctx.checked_bodies); }
            }
        } else if root_hirs.len() > 0usize {
            unchecked = unverified_body_detail(&root_hirs[0usize], &spec_ctx.checked_bodies);
        }
    }
    // Under `--file` the units are what is proved, and the whole crate what is compiled: a unit
    // does not see that another file declares the same `Type::name`, or what a callee there takes.
    if file_units.is_some() {
        if unfaithful.is_empty() { unfaithful = root_drops; }
        if unfaithful.is_empty() { unfaithful = unfaithful_construct(&root_hirs[0usize]); }
        if unfaithful.is_empty() { unfaithful = core0_misreads(&root_hirs[0usize]); }
    }
    let mut cert_status: u8 = if has_obls { CERT_REFUSED } else { CERT_NONE };
    let mut cert_err = if !has_obls {
        String::new()
    } else if target_x64 {
        // There is no x86_64 certificate yet, so these clauses are refused there.
        String::from_str("kernel-spec clauses cannot be certified for x86_64-linux")
    } else {
        String::from_str("kernel-spec clauses were not certified")
    };

    // The back end runs in every verifying mode: some refusals (what it cannot compile as written)
    // are found only there, and `verdict=pass` must mean the same whoever asks. For x86_64 the
    // arm64 back end runs too, for those refusals alone: it writes and certifies nothing.
    {
        let t_cg0 = pcc_now_ns();
        let empty_sites: Vec<(door::types::FunId, u32, DeclHash)> = Vec::new();
        // `--kernel none` checks nothing, so no object may elide a check. A certificate written
        // without one is still checked later, by Lean, against the code it describes.
        let unchecked_obj = kernel_mask == KERNEL_NONE && !obj_out_path.is_empty();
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
        let mut has_ext_mir = false;
        if let Option::Some(ws) = ws_opt {
            for pi in 0usize..ws.root_manifest.pipeline.mir.len() {
                if is_external_pass_path(ws.root_manifest.pipeline.mir[pi].as_str()) {
                    has_ext_mir = true;
                    break;
                }
            }
        }
        // Under `--file` the functions of the chosen files are kept whether or not `main` uses them.
        let prune_bin = file_units.is_none() && match ws_opt {
            Option::Some(ws) => root_count > 1usize && ws.root_manifest.package.kind.as_str() == "bin",
            Option::None => false,
        };
        let chosen_externs: Vec<ExternId> = match &file_chosen {
            Option::Some(co) => pcc_declared_externs(co),
            Option::None => Vec::new(),
        };
        let cg_units = if file_units.is_some() { 1usize } else { cores.len() };
        for k in 0usize..cg_units {
            let core_out = match &file_chosen {
                Option::Some(co) => co,
                Option::None => &cores[k],
            };
            let active_sites: &[(door::types::FunId, u32, DeclHash)] = if no_elide_notrap || unchecked_obj || !precheck_err.is_empty() || file_units.is_some() {
                empty_sites.as_slice()
            } else {
                site_notrap_hashes[k].as_slice()
            };
            let externs = if file_units.is_some() { chosen_externs.as_slice() } else { declared_externs[k].as_slice() };
            let kbinds_vec: Vec<KernelFnBinding> = if file_units.is_some() { hir_kernel_bindings(&root_hirs[0usize]) } else { hir_kernel_bindings(&hirs[k]) };
            let mut back_err = String::new();
            let comp_opt: Option<BackendCompileResult> = if let Option::Some(msg) = pcc_uncompilable_construct(core_out) {
                back_err = msg;
                Option::None
            } else if file_units.is_some() && core_out.prog.funs.entries.len() == 0usize {
                // The chosen files declare no code, so the back end has nothing to refuse.
                Option::None
            } else if has_ext_mir {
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
                            externs,
                            prune_bin,
                            true,
                        )),
                        Result::Err(msg) => {
                            back_err = msg;
                            Option::None
                        }
                    }
                } else {
                    Option::Some(compile_core_to_a64_macho(
                        core_out,
                        kbinds_vec,
                        active_sites,
                        externs,
                        true,
                    ))
                }
            } else if prune_bin {
                let empty_rw: Vec<(String, ir::fun::FunArena<machine::mir::dialect::MirD<ir::dialect::DefaultOracle, pcb::corelang::ext::EmptyExts>>)> = Vec::new();
                Option::Some(compile_core_to_a64_macho_with_rewrites(
                    core_out,
                    kbinds_vec,
                    active_sites,
                    empty_rw.as_slice(),
                    externs,
                    true,
                    true,
                ))
            } else {
                Option::Some(compile_core_to_a64_macho(
                    core_out,
                    kbinds_vec,
                    active_sites,
                    externs,
                    true,
                ))
            };
            if let Option::Some(comp) = comp_opt {
                fun_count += comp.fun_count;
                obj_bytes += comp.obj_bytes.len();
                insns += comp.total_insns;
                brks += comp.total_brks;
                mir_funs_ok += comp.mir_funs_ok;
                notrap_facts += comp.notrap_facts_cited;
                pcc_certs += comp.pcc_artifacts.len();
                for ai in 0usize..comp.pcc_artifacts.len() { cert_insns += comp.pcc_artifacts[ai].raw_words.len(); }
                if !comp.err.is_empty() {
                    if target_x64 { back_err.push_str("arm64 back end, run for its checks: "); }
                    back_err.push_str(comp.err.as_str());
                } else if !target_x64 {
                    if has_obls {
                        let out = certify_obligations(
                            &root_hirs[0usize],
                            &root_obls,
                            comp.pcc_artifacts.as_slice(),
                            comp.kernel_bindings.as_slice(),
                            pcc_out_path,
                        );
                        cert_status = out.status;
                        cert_err = out.detail.clone();
                        pcc_bytes = out.bytes;
                    }
                    if (mode == MODE_FAST_CERT || mode == MODE_VERIFY_LEAN) && comp.pcc_artifacts.len() > 0usize {
                        for ai in 0usize..comp.pcc_artifacts.len() {
                            let fr = check_pcc_artifact_fast(&comp.pcc_artifacts[ai]);
                            if !fr.ok {
                                fast_cert_ok = false;
                                back_err = String::from_str("native --fast-cert 4-stage PCB check refused");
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
                    // After every check on the code: an object this run does not stand behind is
                    // never written.
                    if !obj_out_path.is_empty()
                        && back_err.is_empty()
                        && walk_refusal.is_empty()
                        && unchecked.is_empty()
                        && unfaithful.is_empty()
                        && (!has_obls || cert_status == CERT_LEAN_OK)
                    {
                        if let Result::Err(_) = fs_write(obj_out_path, comp.obj_bytes.as_slice()) {
                            back_err = String::from_str("failed to write Mach-O .o");
                        }
                    }
                }
            }
            if codegen_err.is_empty() && !back_err.is_empty() {
                codegen_err.push_str(back_err.as_str());
            }
        }
        codegen_us = pcc_now_ns().saturating_sub(t_cg0) / 1000u64;
    }

    // x86_64-linux: Core0 -> MIR -> static ELF. No proved-check sites are passed to the lowering,
    // so every check stays in the code, and no machine-code certificate is claimed.
    if target_x64 {
        let t_x0 = pcc_now_ns();
        fun_count = 0usize;
        obj_bytes = 0usize;
        insns = 0usize;
        brks = 0usize;
        mir_funs_ok = 0usize;
        notrap_facts = 0usize;
        pcc_certs = 0usize;
        cert_insns = 0usize;
        if codegen_err.is_empty() && !pcc_out_path.is_empty() {
            codegen_err = String::from_str("--emit-pcc is not supported for x86_64-linux (there is no x86_64 certificate)");
        }
        if codegen_err.is_empty() {
            if let Option::Some(ws) = ws_opt {
                if pcc_has_external_x64_passes(ws) {
                    codegen_err = String::from_str("external [pipeline] passes are not supported for x86_64-linux");
                }
            }
        }
        if codegen_err.is_empty() {
            let root_srcs = cg_srcs.as_slice().sub_slice(0usize, root_count);
            if let Result::Err(e) = x64_guard(&root_hirs[0usize], &ast, root_srcs) {
                codegen_err = e;
            }
        }
        // A library has no code of its own to emit; a program is compiled whether or not it is
        // written, so that the verdict does not depend on `-o`.
        let x64_core = match &file_full {
            Option::Some(co) => co,
            Option::None => &cores[0usize],
        };
        let wants_code = !obj_out_path.is_empty() || (if file_units.is_some() { file_full.is_some() } else { pcc_has_main(x64_core) });
        let names = x64_guard_names(&root_hirs[0usize]);
        if codegen_err.is_empty() && wants_code {
            let comp = compile_core_to_x64_linux_elf(x64_core);
            fun_count = comp.fun_count;
            mir_funs_ok = comp.mir_funs_ok;
            brks = comp.trap_sites;
            if !comp.err.is_empty() {
                codegen_err = comp.err.clone();
            } else if !obj_out_path.is_empty()
                && walk_refusal.is_empty()
                && unchecked.is_empty()
                && unfaithful.is_empty()
                && !has_obls
                && names.is_ok()
            {
                if x64_write_executable(obj_out_path, comp.exe_bytes.as_slice()) {
                    obj_bytes = comp.exe_bytes.len();
                    write_line_fd(STDERR, "note: the x86_64-linux machine code is not certified (source obligations only); all runtime checks are kept");
                } else {
                    codegen_err = String::from_str("failed to write x86_64 ELF executable");
                }
            }
        }
        if codegen_err.is_empty() {
            if let Result::Err(e) = names { codegen_err = e; }
        }
        codegen_us += pcc_now_ns().saturating_sub(t_x0) / 1000u64;
    }

    let cert_refused = cert_status != CERT_NONE && cert_status != CERT_LEAN_OK;
    let certified = !cert_refused && unchecked.is_empty() && walk_refusal.is_empty();
    // An uncertified unit stays `unproved`; a certified one must still be elaborated faithfully.
    if certified && codegen_err.is_empty() {
        codegen_err = unfaithful;
    }
    // The native check covers machine code only; it never stands for an unestablished contract.
    if !certified {
        fast_cert_ok = false;
    }
    let status: u8 = if !certified && codegen_err.is_empty() {
        3u8
    } else if codegen_err.is_empty() && fast_cert_ok {
        0u8
    } else {
        4u8
    };
    let verdict = if status == 0u8 {
        String::from_str("pass")
    } else if status == 3u8 {
        String::from_str("unproved")
    } else {
        String::from_str("codegen_err")
    };
    let none_unchecked = unchecked.is_empty();
    let mut detail = if status != 3u8 { codegen_err } else if !cert_refused && none_unchecked { walk_refusal.clone() } else if none_unchecked { cert_err } else if !has_obls || cert_err.is_empty() { unchecked } else {
        // Report both refusals.
        let mut both = cert_err;
        both.push_str("; ");
        both.push_str(unchecked.as_str());
        both
    };
    // The walk's refusal can be why no certificate applies, so it is reported with the others.
    if status == 3u8 && !walk_refusal.is_empty() && (cert_refused || !none_unchecked) {
        detail.push_str("; ");
        detail.push_str(walk_refusal.as_str());
    }
    let mut rep = PccReport {
        status,
        verdict,
        detail,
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
        cert_status,
        fast_cert_funs,
        fast_cert_insns,
        fast_cert_ns,
        fast_inst_ns,
        fast_cm_ns,
        fast_ma_ns,
        fast_lay_ns,
        formatted_line: String::new(),
        inducts: elab_report.inductives_emitted,
        defs: elab_report.defs_emitted,
        spec_laws: elab_report.laws_proved,
        helpers: elab_report.helper_thms_emitted,
        elab_us,
        kernel_us,
        spec_files: hirs.len(),
    };
    rep.formatted_line = format_pcc_report_line(file_path, &rep);
    rep
}

/// Whether the unit is a program: it has the function `_start` would call.
fn pcc_has_main(co: &CoreElabOutput) -> bool {
    for ni in 0usize..co.names.entries.len() {
        if let Option::Some(h) = &co.names.entries[ni].1.fn_header {
            if h.as_str() == "main" || h.as_str() == "crate::main" { return true; }
        }
    }
    false
}

/// True when the manifest asks for an external `[pipeline]` pass that the x86_64 path does not run.
fn pcc_has_external_x64_passes(ws: &LoadedWorkspace) -> bool {
    let p = &ws.root_manifest.pipeline;
    for i in 0usize..p.mir.len() {
        if is_external_pass_path(p.mir[i].as_str()) { return true; }
    }
    for i in 0usize..p.x64.len() {
        if is_external_pass_path(p.x64[i].as_str()) { return true; }
    }
    for i in 0usize..p.post_ra.len() {
        if is_external_pass_path(p.post_ra[i].as_str()) { return true; }
    }
    match &p.x64_emitter {
        Option::Some(em) => is_external_pass_path(em.as_str()),
        Option::None => false,
    }
}

/// What a single file's imports say about `Copy`. Its checker types neither imported functions nor
/// imported types, so without this their values read as moved.
pub struct PccImportCopy {
    /// Locals holding a value of an imported `Copy` type.
    pub locals: Vec<LocalId>,
    /// The imported enums' `Copy` impls.
    pub ext: ExternOwnershipMap,
}

/// Names, as the unit writes them, that stand for something `Copy`.
struct PccCopyNames {
    types: HashMap<String, bool>,
    /// Functions (`f`, `T::f`) that return a `Copy` value.
    calls: HashMap<String, bool>,
    /// Bounds that imply `Copy`: `Copy` itself and traits with it as a supertrait.
    bounds: HashMap<String, bool>,
}

fn pcc_path_last(bs: &[u8], path: &compiler::front::parse::TypePathAst) -> String with Alloc {
    if path.segs.len() == 0usize {
        return String::new();
    }
    match path.segs[path.segs.len() - 1usize].kind {
        PathSegKind::Ident(sp) => pcc_slice_span_str(bs, sp),
        _ => String::new(),
    }
}

fn pcc_type_last(ast: &AstArena, bs: &[u8], ty: compiler::front::parse::TypeId) -> String with Alloc {
    match ast.types.get(ty) {
        Option::Some(t) => match &t.kind {
            TypeKind::Path { path, .. } => pcc_path_last(bs, path),
            _ => String::new(),
        },
        Option::None => String::new(),
    }
}

fn pcc_decl_name(bs: &[u8], name: DeclIdent) -> String with Alloc {
    match name {
        DeclIdent::Ident(sp) => pcc_slice_span_str(bs, sp),
        DeclIdent::Splice(_) => String::new(),
    }
}

fn pcc_bounds_imply_copy(src_bs: &[u8], bounds: &[compiler::front::parse::BoundAst], names: &HashMap<String, bool>) -> bool with Alloc {
    for i in 0usize..bounds.len() {
        if let compiler::front::parse::BoundAst::Trait { path, .. } = &bounds[i] {
            let n = pcc_path_last(src_bs, path);
            if names.contains_key(&n) {
                return true;
            }
        }
    }
    false
}

/// The last segment of an attribute's path.
fn pcc_attr_name(bs: &[u8], a: &AttrAst) -> String with Alloc {
    if a.path.segs.len() == 0usize {
        return String::new();
    }
    match a.path.segs[a.path.segs.len() - 1usize] {
        PathSegKind::Ident(sp) => pcc_slice_span_str(bs, sp),
        _ => String::new(),
    }
}

/// Whether `it` carries `#[derive(.. Copy ..)]`. Read from the parsed attributes: comments and
/// strings that mention them say nothing.
fn pcc_item_derives_copy(it: &compiler::front::parse::Item, ast: &AstArena, bs: &[u8]) -> bool with Alloc {
    for ai in 0u32..it.meta.attrs.len() {
        let Option::Some(a) = ast.attrs.get(it.meta.attrs.at(ai)) else { continue; };
        if pcc_attr_name(bs, a).as_str() != "derive" { continue; }
        let Option::Some(args) = &a.args else { continue; };
        for gi in 0usize..args.len() {
            let compiler::front::parse::AttrArgAst::Pos(eid) = &args[gi] else { continue; };
            let Option::Some(e) = ast.exprs.get(*eid) else { continue; };
            let ExprKind::Path(tp) = &e.kind else { continue; };
            if pcc_path_last(bs, tp).as_str() == "Copy" { return true; }
        }
    }
    false
}

/// Whether the impl's `Self` fixes one of its type arguments (`W<u32>`), so that it says nothing
/// about the other instances of the type.
fn pcc_impl_fixes_args(im: &compiler::front::parse::ImplItem, ast: &AstArena, bs: &[u8]) -> bool with Alloc {
    let mut params: Vec<String> = Vec::new();
    pcc_push_generics(bs, &im.generics, &mut params);
    let Option::Some(t) = ast.types.get(im.self_ty) else { return false; };
    let TypeKind::Path { path, .. } = &t.kind else { return false; };
    for i in 0usize..path.segs.len() {
        let Option::Some(args) = &path.segs[i].args else { continue; };
        for a in 0usize..args.len() {
            let compiler::front::parse::GenericArgAst::TypeOrRow(tys, _) = &args[a] else { continue; };
            for k in 0usize..tys.len() {
                if !pcc_has_name(&params, pcc_type_last(ast, bs, tys[k]).as_str()) { return true; }
            }
        }
    }
    false
}

/// How a module declares its type `name`: 0 it does not, 1 not `Copy`, 2 always `Copy`, 3 `Copy`
/// when its arguments are.
fn pcc_copy_decl(file: &AstFile, ast: &AstArena, bs: &[u8], name: &str) -> u32 with Alloc {
    let mut declared = false;
    let mut derived = false;
    let mut generic = false;
    for i in 0u32..file.items.len() {
        let Option::Some(it) = ast.items.get(file.items.at(i)) else { continue; };
        match &it.kind {
            ItemKind::Impl(im) => {
                if let Option::Some(tr) = im.trait_ty {
                    let tn = pcc_type_last(ast, bs, tr);
                    let sn = pcc_type_last(ast, bs, im.self_ty);
                    if tn.as_str() == "Copy" && sn.as_str() == name {
                        let mut bounded = pcc_impl_fixes_args(im, ast, bs);
                        for g in 0usize..im.generics.len() {
                            if let GenericParamAst::Type { bounds, .. } = &im.generics[g] {
                                if bounds.len() > 0usize { bounded = true; }
                            }
                        }
                        return if bounded { 3u32 } else { 2u32 };
                    }
                }
            }
            ItemKind::Struct(s) => {
                if let DeclIdent::Ident(sp) = s.name {
                    let n = pcc_slice_span_str(bs, sp);
                    if n.as_str() == name {
                        declared = true;
                        generic = s.generics.len() > 0usize;
                        derived = pcc_item_derives_copy(it, ast, bs);
                    }
                }
            }
            ItemKind::Enum(e) => {
                if let DeclIdent::Ident(sp) = e.name {
                    let n = pcc_slice_span_str(bs, sp);
                    if n.as_str() == name {
                        declared = true;
                        generic = e.generics.len() > 0usize;
                        derived = pcc_item_derives_copy(it, ast, bs);
                    }
                }
            }
            _ => {}
        }
    }
    if derived { if generic { 3u32 } else { 2u32 } } else if declared { 1u32 } else { 0u32 }
}

/// The module, crate and name behind the module's import of `name`.
fn pcc_import_of(
    file: &AstFile,
    ast: &AstArena,
    src: &str,
    head: &str,
    name: &str,
    ancestors: &[String],
) -> Option<(String, String, String)> with Alloc + div + World {
    let empty: Vec<String> = Vec::new();
    for i in 0u32..file.items.len() {
        let Option::Some(it) = ast.items.get(file.items.at(i)) else { continue; };
        let ItemKind::Use(ut) = &it.kind else { continue; };
        let mut uses: Vec<WsAliasedUse> = Vec::new();
        ws_flatten_use_tree_aliased(src, ut, &empty, &mut uses);
        for u in 0usize..uses.len() {
            if uses[u].bound_name.as_str() != name || uses[u].segs.len() < 2usize { continue; }
            let first = uses[u].segs[0usize].as_str();
            let rhead = if first == "crate" { head } else { first };
            if rhead == "self" || rhead == "super" { continue; }
            let mut segs: Vec<String> = Vec::with_capacity(uses[u].segs.len());
            segs.push(String::from_str(rhead));
            for k in 1usize..uses[u].segs.len() {
                segs.push(uses[u].segs[k].clone());
            }
            for a in 0usize..ancestors.len() {
                let cand = path_normalize(path_join(ancestors[a].as_str(), rhead).as_str());
                if let Option::Some(p) = pcc_probe_crate_dir_for_use(cand.as_str(), &segs) {
                    return Option::Some((p, String::from_str(rhead), segs[segs.len() - 1usize].clone()));
                }
            }
        }
    }
    Option::None
}

/// Whether `name`, as the module at `path` uses it, is a type that is always `Copy`.
fn pcc_is_copy_type(path: &str, head: &str, name: &str, ancestors: &[String], depth: u32) -> bool with Alloc + div + World
    decreases depth
{
    if depth == 0u32 {
        return false;
    }
    let Result::Ok(bytes) = fs_read(path) else { return false; };
    let mut ast = AstArena::new();
    let Option::Some(file) = pcc_parse_src_into_arena(FileId::from_raw(901u32), bytes.as_slice(), &mut ast) else { return false; };
    let Result::Ok(src) = String::from_utf8(bytes) else { return false; };
    let how = pcc_copy_decl(&file, &ast, src.as_bytes(), name);
    if how != 0u32 {
        return how == 2u32;
    }
    match pcc_import_of(&file, &ast, src.as_str(), head, name, ancestors) {
        Option::Some((p, h, leaf)) => pcc_is_copy_type(p.as_str(), h.as_str(), leaf.as_str(), ancestors, depth - 1u32),
        Option::None => false,
    }
}

/// The last segment of `f`'s declared return type; empty if there is none or it is applied to arguments.
fn pcc_ret_name(f: &compiler::front::parse::FnItem, ast: &AstArena, bs: &[u8]) -> String with Alloc {
    let ty = match &f.tail.ret {
        Option::None => return String::new(),
        Option::Some(compiler::front::parse::RetTypeAst::Unnamed(t)) => *t,
        Option::Some(compiler::front::parse::RetTypeAst::Named(parts, _)) => {
            if parts.len() != 1usize { return String::new(); }
            parts[0usize].ty
        }
    };
    let Option::Some(t) = ast.types.get(ty) else { return String::new(); };
    let TypeKind::Path { path: tp, .. } = &t.kind else { return String::new(); };
    // A generic application (`Option<T>`, `Vec<T>`) is not decided here.
    for i in 0usize..tp.segs.len() {
        if let Option::Some(_) = &tp.segs[i].args { return String::new(); }
    }
    pcc_path_last(bs, tp)
}

/// Whether calling `f`, declared in the module at `path` (a method of `owner`), yields a `Copy` value.
fn pcc_returns_copy(
    f: &compiler::front::parse::FnItem,
    ast: &AstArena,
    bs: &[u8],
    owner: &str,
    path: &str,
    head: &str,
    ancestors: &[String],
) -> bool with Alloc + div + World {
    let last = pcc_ret_name(f, ast, bs);
    if last.as_str() == "" { return false; }
    let name = if last.as_str() == "Self" { owner } else { last.as_str() };
    if name == "u8" || name == "u16" || name == "u32" || name == "u64" || name == "usize" || name == "i8"
        || name == "i16" || name == "i32" || name == "i64" || name == "isize" || name == "bool" || name == "char" {
        return true;
    }
    pcc_is_copy_type(path, head, name, ancestors, 3u32)
}

/// Records what the unit's import `bound` (`leaf` in the module at `path`) makes `Copy`.
fn pcc_scan_import(
    path: &str,
    head: &str,
    leaf: &str,
    bound: &str,
    ancestors: &[String],
    names: &mut PccCopyNames,
    depth: u32,
) with Alloc + div + World
    decreases depth
{
    if depth == 0u32 {
        return;
    }
    let Result::Ok(bytes) = fs_read(path) else { return; };
    let mut ast = AstArena::new();
    let Option::Some(file) = pcc_parse_src_into_arena(FileId::from_raw(901u32), bytes.as_slice(), &mut ast) else { return; };
    let Result::Ok(src) = String::from_utf8(bytes) else { return; };
    let bs = src.as_bytes();
    let mut here = false;
    for i in 0u32..file.items.len() {
        let Option::Some(it) = ast.items.get(file.items.at(i)) else { continue; };
        match &it.kind {
            ItemKind::Fn(f) => {
                let n = pcc_decl_name(bs, f.name);
                if n.as_str() == leaf {
                    here = true;
                    if pcc_returns_copy(f, &ast, bs, "", path, head, ancestors) {
                        let _ = names.calls.insert(String::from_str(bound), true);
                    }
                }
            }
            ItemKind::Impl(im) => {
                let sn = pcc_type_last(&ast, bs, im.self_ty);
                if let Option::None = im.trait_ty {
                    if sn.as_str() == leaf {
                        for m in 0usize..im.members.len() {
                            if let compiler::front::parse::ImplMemberKind::Fn(f) = &im.members[m].kind {
                                if pcc_returns_copy(f, &ast, bs, leaf, path, head, ancestors) {
                                    let mut key = String::from_str(bound);
                                    key.push_str("::");
                                    key.push_str(pcc_decl_name(bs, f.name).as_str());
                                    let _ = names.calls.insert(key, true);
                                }
                            }
                        }
                    }
                }
            }
            ItemKind::Trait(tr) => {
                let n = pcc_decl_name(bs, tr.name);
                if n.as_str() == leaf {
                    here = true;
                    let mut direct: HashMap<String, bool> = HashMap::new();
                    let _ = direct.insert(String::from_str("Copy"), true);
                    if pcc_bounds_imply_copy(bs, tr.supertraits.as_slice(), &direct) {
                        let _ = names.bounds.insert(String::from_str(bound), true);
                    }
                }
            }
            _ => {}
        }
    }
    let how = pcc_copy_decl(&file, &ast, bs, leaf);
    if how == 2u32 {
        let _ = names.types.insert(String::from_str(bound), true);
    }
    if how == 0u32 && !here {
        if let Option::Some((p, h, next)) = pcc_import_of(&file, &ast, src.as_str(), head, leaf, ancestors) {
            pcc_scan_import(p.as_str(), h.as_str(), next.as_str(), bound, ancestors, names, depth - 1u32);
        }
    }
}

/// `pcc_bounds_imply_copy` in the single file itself, where a bound that resolves to `lang`'s
/// `Copy` also counts: a trait of the file named `Copy` shadows it.
fn pcc_local_bounds_copy(src_bs: &[u8], bounds: &[compiler::front::parse::BoundAst], names: &HashMap<String, bool>, res_map: &ResolveMap) -> bool with Alloc {
    if pcc_bounds_imply_copy(src_bs, bounds, names) {
        return true;
    }
    let Option::Some(copy) = res_map.lang_item("copy") else { return false; };
    for i in 0usize..bounds.len() {
        if let compiler::front::parse::BoundAst::Trait { path, .. } = &bounds[i] {
            if let Option::Some(Option::Some(d)) = res_map.bound_res.get(&(path.span.file.index(), path.span.lo, path.span.hi)) {
                if *d == copy {
                    return true;
                }
            }
        }
    }
    false
}

/// Marks `Copy` the parameters of `f` bounded by one of `names`: a single file loads no `lang`, so
/// the type checker resolves neither `Copy` nor a trait that requires it.
fn pcc_fn_copy_bounds(
    outer: &[GenericParamAst],
    outer_where: &[compiler::front::parse::WherePredAst],
    f: &compiler::front::parse::FnItem,
    ast: &AstArena,
    bs: &[u8],
    names: &HashMap<String, bool>,
    res_map: &ResolveMap,
    types: &mut TypeTable,
) with Alloc {
    let Option::Some(body) = f.body else { return; };
    let mut params: Vec<(String, bool)> = Vec::new();
    for i in 0usize..outer.len() {
        if let GenericParamAst::Type { name, bounds, .. } = &outer[i] {
            params.push((pcc_slice_span_str(bs, *name), pcc_local_bounds_copy(bs, bounds.as_slice(), names, res_map)));
        }
    }
    for i in 0usize..f.generics.len() {
        if let GenericParamAst::Type { name, bounds, .. } = &f.generics[i] {
            params.push((pcc_slice_span_str(bs, *name), pcc_local_bounds_copy(bs, bounds.as_slice(), names, res_map)));
        }
    }
    let mut copy: Vec<u32> = Vec::new();
    if let Option::Some(known) = types.fn_copy_params.get(&body) {
        for i in 0usize..known.len() {
            copy.push(known[i]);
        }
    }
    for p in 0usize..params.len() {
        let mut yes = params[p].1;
        for w in 0usize..outer_where.len() {
            if let compiler::front::parse::WherePredAst::Bound { subject, bounds, .. } = &outer_where[w] {
                let sn = pcc_type_last(ast, bs, *subject);
                if sn.as_str() == params[p].0.as_str() && pcc_local_bounds_copy(bs, bounds.as_slice(), names, res_map) { yes = true; }
            }
        }
        for w in 0usize..f.tail.where_preds.len() {
            if let compiler::front::parse::WherePredAst::Bound { subject, bounds, .. } = &f.tail.where_preds[w] {
                let sn = pcc_type_last(ast, bs, *subject);
                if sn.as_str() == params[p].0.as_str() && pcc_local_bounds_copy(bs, bounds.as_slice(), names, res_map) { yes = true; }
            }
        }
        if yes {
            copy.push(u32::truncate(p));
        }
    }
    if copy.len() > 0usize {
        let _ = types.fn_copy_params.insert(body, copy);
    }
}

/// Adds to the known `Copy` locals the parameters of `f` declared with one of `names`.
fn pcc_copy_params(
    f: &compiler::front::parse::FnItem,
    ast: &AstArena,
    bs: &[u8],
    res_map: &ResolveMap,
    names: &HashMap<String, bool>,
    locals: &mut HashMap<LocalId, bool>,
    copies: &mut Vec<LocalId>,
) with Alloc {
    for i in 0usize..f.params.params.len() {
        if !names.contains_key(&pcc_type_last(ast, bs, f.params.params[i].ty)) { continue; }
        if let Option::Some(Resolution::Local(l)) = res_map.pat_res.get(&f.params.params[i].pat) {
            let _ = locals.insert(*l, true);
            copies.push(*l);
        }
    }
}

/// Reads the single file `file`'s imports for the borrow check; adds to `types` the `Copy` bounds.
pub fn pcc_import_copy(
    file_path: &str,
    src: &str,
    file: &AstFile,
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &mut TypeTable,
    imported_enums: &[(DefId, bool)],
) -> PccImportCopy with Alloc + div + World {
    let bs = src.as_bytes();
    let mut names = PccCopyNames { types: HashMap::new(), calls: HashMap::new(), bounds: HashMap::new() };
    let ancestors = pcc_library_ancestors(file_path);
    let empty: Vec<String> = Vec::new();
    for i in 0u32..file.items.len() {
        let Option::Some(it) = ast.items.get(file.items.at(i)) else { continue; };
        match &it.kind {
            ItemKind::Use(ut) => {
                let mut uses: Vec<WsAliasedUse> = Vec::new();
                ws_flatten_use_tree_aliased(src, ut, &empty, &mut uses);
                for u in 0usize..uses.len() {
                    if uses[u].segs.len() < 2usize { continue; }
                    let head = uses[u].segs[0usize].as_str();
                    if head == "self" || head == "super" || head == "crate" { continue; }
                    for a in 0usize..ancestors.len() {
                        let cand = path_normalize(path_join(ancestors[a].as_str(), head).as_str());
                        if let Option::Some(p) = pcc_probe_crate_dir_for_use(cand.as_str(), &uses[u].segs) {
                            let leaf = uses[u].segs[uses[u].segs.len() - 1usize].as_str();
                            pcc_scan_import(p.as_str(), head, leaf, uses[u].bound_name.as_str(), ancestors.as_slice(), &mut names, 3u32);
                            break;
                        }
                    }
                }
            }
            // Declaration order covers a chain of local supertraits.
            ItemKind::Trait(tr) => {
                if pcc_local_bounds_copy(bs, tr.supertraits.as_slice(), &names.bounds, res_map) {
                    let _ = names.bounds.insert(pcc_decl_name(bs, tr.name), true);
                }
            }
            _ => {}
        }
    }
    let mut locals: HashMap<LocalId, bool> = HashMap::new();
    let mut copies: Vec<LocalId> = Vec::new();
    for i in 0u32..file.items.len() {
        let Option::Some(it) = ast.items.get(file.items.at(i)) else { continue; };
        match &it.kind {
            ItemKind::Fn(f) => {
                let no_generics: Vec<GenericParamAst> = Vec::new();
                let no_where: Vec<compiler::front::parse::WherePredAst> = Vec::new();
                pcc_fn_copy_bounds(no_generics.as_slice(), no_where.as_slice(), f, ast, bs, &names.bounds, res_map, types);
                pcc_copy_params(f, ast, bs, res_map, &names.types, &mut locals, &mut copies);
                if names.types.contains_key(&pcc_ret_name(f, ast, bs)) {
                    let _ = names.calls.insert(pcc_decl_name(bs, f.name), true);
                }
            }
            ItemKind::Impl(im) => {
                for m in 0usize..im.members.len() {
                    if let compiler::front::parse::ImplMemberKind::Fn(f) = &im.members[m].kind {
                        pcc_fn_copy_bounds(im.generics.as_slice(), im.where_preds.as_slice(), f, ast, bs, &names.bounds, res_map, types);
                        pcc_copy_params(f, ast, bs, res_map, &names.types, &mut locals, &mut copies);
                        if names.types.contains_key(&pcc_ret_name(f, ast, bs)) {
                            let mut key = pcc_type_last(ast, bs, im.self_ty);
                            key.push_str("::");
                            key.push_str(pcc_decl_name(bs, f.name).as_str());
                            let _ = names.calls.insert(key, true);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    // `let` statements in source order, so that `let b = a;` sees `a`.
    let stmts = ast.stmts.as_slice();
    for i in 0usize..stmts.len() {
        let StmtKind::Let { pat, ty, init, .. } = &stmts[i].kind else { continue; };
        let lid = match res_map.pat_res.get(pat) {
            Option::Some(Resolution::Local(l)) => *l,
            _ => continue,
        };
        let mut yes = false;
        if let Option::Some(t) = ty {
            let tn = pcc_type_last(ast, bs, *t);
            yes = names.types.contains_key(&tn);
        }
        if let Option::Some(e) = ast.exprs.get(*init) {
            match &e.kind {
                ExprKind::Call { callee, .. } => {
                    if let Option::Some(c) = ast.exprs.get(*callee) {
                        let text = pcc_slice_span_str(bs, c.span);
                        if names.calls.contains_key(&text) { yes = true; }
                    }
                }
                ExprKind::Path(_) => {
                    if let Option::Some(Resolution::Local(from)) = res_map.expr_res.get(init) {
                        if locals.contains_key(from) { yes = true; }
                    }
                }
                ExprKind::StructLit { path, .. } => {
                    if path.segs.len() == 1usize && names.types.contains_key(&pcc_path_last(bs, path)) { yes = true; }
                }
                _ => {}
            }
        }
        if yes {
            let _ = locals.insert(lid, true);
            copies.push(lid);
        }
    }
    let mut ext = ExternOwnershipMap::new();
    for i in 0usize..imported_enums.len() {
        if imported_enums[i].1 {
            ext.register_conditional_copy(imported_enums[i].0);
        } else {
            ext.register_copy(imported_enums[i].0);
        }
    }
    PccImportCopy { locals: copies, ext }
}

fn pcc_run_loan_and_borrow(
    cg_files: &[AstFile],
    srcs: &Vec<String>,
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
    imports: Option<&PccImportCopy>,
    libs_checked_elsewhere: bool,
    front_err_count: &mut usize,
    first_front_err: &mut String,
) with Alloc + div {
    let mut ls = LoanSolver::new(LoanMode::InferredLoanSet);
    let loans = handle {
        ls.solve_crate(cg_files, ast, res_map, types)
    } with {
        Diag::report(d) => {
            pcc_note_front_err(&d, srcs, front_err_count, first_front_err);
            resume
        }
    };
    let mut bc: BorrowChecker = BorrowChecker::new();
    if libs_checked_elsewhere {
        bc.leave_libraries_to_their_check();
    }
    // The model has value semantics, so aliasing it cannot express is fatal: a program that reads a
    // place while another reference writes it would be proved with a different meaning.  A value
    // of an imported `Copy` type is copied, not moved out from under what borrows it.
    let _brep = handle {
        match imports {
            Option::Some(im) => {
                bc.know_copies(im.locals.as_slice());
                bc.check_crate_with_extern(cg_files, ast, res_map, types, &loans, &im.ext)
            }
            Option::None => bc.check_crate(cg_files, ast, res_map, types, &loans),
        }
    } with {
        Diag::report(d) => {
            if pcc_is_aliasing_code(d.code.as_str()) {
                pcc_note_front_err(&d, srcs, front_err_count, first_front_err);
            }
            resume
        }
    };
    // Every other borrow diagnostic stops a proof as it stops a build.  A single file's imports have
    // been read, so what does not resolve is moved.  The other callers (a workspace, which
    // `ws_check` has already checked, and a build) take an undecidable type to be `Copy`.
    let mut rest: BorrowChecker = BorrowChecker::new();
    if libs_checked_elsewhere {
        rest.leave_libraries_to_their_check();
    }
    let _rrep = handle {
        match imports {
            Option::Some(im) => {
                rest.decide_unknown(im.locals.as_slice());
                rest.check_crate_with_extern(cg_files, ast, res_map, types, &loans, &im.ext)
            }
            Option::None => {
                rest.assume_unknown_is_copy();
                rest.check_crate(cg_files, ast, res_map, types, &loans)
            }
        }
    } with {
        Diag::report(d) => {
            pcc_note_front_err(&d, srcs, front_err_count, first_front_err);
            resume
        }
    };
}

/// Borrow diagnostics that report one place reachable through two live names.
fn pcc_is_aliasing_code(code: &str) -> bool {
    code == "borrow-conflict" || code == "aliased-mut-borrows" || code == "aliased-indexed-mut-borrows"
        || code == "second-class-mut-ref" || code == "for-mut-iter"
}

/// A field whose position is unknown is read through a projection nothing defines, so a program
/// using one must not be compiled.
fn pcc_uncompilable_construct(core_out: &CoreElabOutput) -> Option<String> with Alloc + div {
    for ni in 0usize..core_out.names.entries.len() {
        let eps = &core_out.names.entries[ni].1.extern_paths.entries;
        for ei in 0usize..eps.len() {
            if pcc_is_unknown_field_path(eps[ei].1.as_str()) {
                return Option::Some(String::from_str(
                    "cannot compile a read of a field of an external struct, whose layout is unknown",
                ));
            }
        }
    }
    Option::None
}

/// Whether `path` names the projection `core_build` uses for a field of unknown position.
fn pcc_is_unknown_field_path(path: &str) -> bool {
    let pfx = "CoreField::".as_bytes();
    let b = path.as_bytes();
    if b.len() < pfx.len() {
        return false;
    }
    let mut same = true;
    for i in 0usize..pfx.len() {
        if b[i] != pfx[i] {
            same = false;
        }
    }
    same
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

/// The first root-crate file past the `mod` tree (`files[root_count..]`) that declares anything but
/// imports. It is part of the program (`use crate::..` reaches it) but nothing in it is proved.
fn pcc_unverified_root_file(root_crate: &LoadedCrate, root_count: usize) -> Option<String> with Alloc + div {
    for i in root_count..root_crate.files.len() {
        let f = &root_crate.files[i];
        for j in 0u32..f.ast.items.len() {
            if let Option::Some(it) = root_crate.arena.items.get(f.ast.items.at(j)) {
                match &it.kind {
                    ItemKind::Use(_) => {}
                    _ => return Option::Some(f.path.clone()),
                }
            }
        }
    }
    Option::None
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
    target_x64: bool,
) -> PccReport with Alloc + div + trap + World {
    pcc_workspace_run(mode, manifest_path, base_bytes_opt, base_spec_opt, unit_out_path, merged_out_path, obj_out_path,
        pcc_out_path, store_dir, no_elide_notrap, kernel_mask, emit_ndjson, target_x64, Option::None)
}

/// `run_workspace_root_pipeline`, proving only the files of `file_run` when there is one, after
/// every check of the whole crate.
fn pcc_workspace_run(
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
    target_x64: bool,
    file_run: Option<&PccFileRun>,
) -> PccReport with Alloc + div + trap + World {
    let t_check0 = pcc_now_ns();
    let mut dep_unknown = false;
    if mode != MODE_LEAVES {
        let (chk_out, chk_rc) = crate::ws_check::ws_check_for_certification(manifest_path, target_x64);
        dep_unknown = chk_rc == 5u8;
        if chk_rc != 0u8 && chk_rc != 5u8 {
            if file_run.is_some() { write_line_fd(STDERR, chk_out.as_str()); }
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
    if mode != MODE_LEAVES {
        if let Option::Some(path) = pcc_unverified_root_file(root_crate, root_count) {
            let check_us = pcc_now_ns().saturating_sub(t_check0) / 1000u64;
            let mut detail = String::from_str("a file outside the root crate's `mod` tree is not verified: ");
            detail.push_str(path.as_str());
            return empty_pcc_report(3u8, "unproved", detail, check_us, manifest_path);
        }
    }
    let mut chosen: Vec<usize> = Vec::new();
    if let Option::Some(fr) = file_run {
        match pcc_chosen_files(root_crate, root_count, fr.filters.as_slice()) {
            Result::Ok(c) => { chosen = c; }
            Result::Err(why) => {
                let check_us = pcc_now_ns().saturating_sub(t_check0) / 1000u64;
                return empty_pcc_report(2u8, "check_err", why, check_us, manifest_path);
            }
        }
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
    // Declarations of the dependencies: their types, constants and variants.
    let mut ext_type_env = WorkspaceTypeEnv::new();
    let mut dep_enums: Vec<DefId> = Vec::new();
    let dep_assocs =
        ws_record_crate_decls(&ws, root_idx, &crate_items, false, &mut ext_type_env, &mut dep_enums, &mut Vec::new());
    let (prelude_tab, tactic_scope, lang_pairs) = ws_workspace_prelude(&ws);
    let explicit_cnt = pcc_count_explicit_root_files(root_crate);
    let (made, _self_alias, _dup_leaves) = ws_new_crate_resolver(
        &ws,
        root_idx,
        &crate_items,
        explicit_cnt < root_count,
        prelude_tab,
        tactic_scope,
    );
    let mut resolver: Resolver = made;
    ws_register_all_extern_assocs(&mut resolver, &dep_assocs);
    for fi in 0usize..root_count {
        resolver.register_source(FileId::from_raw(u32::truncate(fi)), cg_srcs[fi].clone());
    }
    let mut front_err_count: usize = 0usize;
    let mut first_front_err = String::new();
    let mut res_map = handle {
        resolver.resolve_crate(cg_files.as_slice(), &ast)
    } with {
        Diag::report(d) => {
            pcc_note_front_err(&d, &cg_srcs, &mut front_err_count, &mut first_front_err);
            resume
        }
    };
    ws_seed_lang_items_with_ws(&mut res_map, &lang_pairs);

    let mut tc = TypeChecker::new();
    // The workspace check above has the whole program.
    tc.unknowns_checked_elsewhere = true;
    if root_crate.name.as_str() != "std" && root_crate.name.as_str() != "lang" {
        tc.orphan_home = Option::Some(root_crate.crate_id);
    }
    for ei in 0usize..dep_enums.len() {
        tc.seed_enum_from_env(dep_enums[ei], &ext_type_env);
    }
    for fi in 0usize..root_count {
        tc.register_source(FileId::from_raw(u32::truncate(fi)), cg_srcs[fi].clone());
    }
    let assoc_effects = ws_seed_assoc_rows(&ws, &mut tc);
    let mut types = handle {
        tc.check_crate_with_env(cg_files.as_slice(), &ast, &res_map, &ext_type_env)
    } with {
        Diag::report(d) => {
            pcc_note_front_err(&d, &cg_srcs, &mut front_err_count, &mut first_front_err);
            resume
        }
    };
    ws_note_workspace_effects(&ws, &assoc_effects, &mut types);

    pcc_run_loan_and_borrow(
        cg_files.as_slice(),
        &cg_srcs,
        &ast,
        &res_map,
        &types,
        Option::None,
        true,
        &mut front_err_count,
        &mut first_front_err,
    );
    if front_err_count > 0usize {
        let check_us = pcc_now_ns().saturating_sub(t_check0) / 1000u64;
        return empty_pcc_report(2u8, "check_err", first_front_err, check_us, manifest_path);
    }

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
        false,
        dep_unknown,
        t_check0,
        target_x64,
        if file_run.is_some() { Option::Some(&chosen) } else { Option::None },
        match file_run { Option::Some(fr) => fr.allow_traps, Option::None => false },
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
    resolver.mark_externs_partial();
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
    lang_option_file: bool,
    how: u32,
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
    if how >= 2u32 {
        tc.seed_imported_copy(edid, how == 3u32);
    }
    // By the declaring file: `std::option::Option` is a re-export of it.
    if lang_option_file && ename.as_str() == "Option" {
        tc.seed_imported_option(edid);
    }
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
                        let how = pcc_copy_decl(&dep_af, &tmp_ast, dep_bs, pcc_decl_name(dep_bs, en.name).as_str());
                        pcc_register_parsed_enum_into(head, mod_path, en, dep_bs, &tmp_ast, sp, resolver, tc, next_def_idx, found_path.ends_with("lang/option.tl"), how);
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
    let ancestors = pcc_library_ancestors(file_path);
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

/// The directories searched for library crates: those above the unit and above the executable.
fn pcc_library_ancestors(file_path: &str) -> Vec<String> with Alloc + World {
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
    ancestors
}

/// A function declared by `lang` or `std`: in an `impl` of a primitive (`self_key`), or in a trait.
struct LibMethod {
    self_key: Option<DefId>,
    name: String,
    /// Parameters, not counting `self`.
    argc: usize,
    has_self: bool,
}

/// `builtin_self_key` of the primitive an `impl` is for.
fn pcc_prim_self_key(bs: &[u8], ast: &AstArena, ty: compiler::front::parse::TypeId) -> Option<DefId> with Alloc {
    let Option::Some(t) = ast.types.get(ty) else { return Option::None; };
    let tag: u32 = match &t.kind {
        TypeKind::Path { path, .. } => {
            if path.segs.len() != 1usize {
                return Option::None;
            }
            let PathSegKind::Ident(sp) = path.segs[0usize].kind else { return Option::None; };
            let n = pcc_slice_span_str(bs, sp);
            let s = n.as_str();
            if s == "u8" { 1u32 } else if s == "u16" { 2u32 } else if s == "u32" { 3u32 }
            else if s == "u64" { 4u32 } else if s == "usize" { 5u32 } else if s == "i8" { 6u32 }
            else if s == "i16" { 7u32 } else if s == "i32" { 8u32 } else if s == "i64" { 9u32 }
            else if s == "isize" { 10u32 } else if s == "bool" { 11u32 } else if s == "char" { 12u32 }
            else if s == "str" { 13u32 } else { return Option::None; }
        }
        TypeKind::Slice(_) => 100u32,
        TypeKind::Array(..) => 101u32,
        TypeKind::RawPtr { is_mut, .. } => if *is_mut { 103u32 } else { 102u32 },
        _ => return Option::None,
    };
    Option::Some(DefId::new(CrateId::LANG, 0x7000_0000u32 + tag))
}

fn pcc_collect_lib_methods(
    bs: &[u8],
    ast: &AstArena,
    items: std::alloc::arena::IdRange<compiler::front::parse::Item>,
    out: &mut Vec<LibMethod>,
    depth: u32,
) with Alloc
    decreases depth
{
    if depth == 0u32 {
        return;
    }
    for ii in 0u32..items.len() {
        let Option::Some(it) = ast.items.get(items.at(ii)) else { continue; };
        match &it.kind {
            ItemKind::Impl(im) => {
                let self_key = pcc_prim_self_key(bs, ast, im.self_ty);
                if self_key.is_none() {
                    continue;
                }
                if im.trait_ty.is_some() {
                    continue;
                }
                for mi in 0usize..im.members.len() {
                    let VisAst::Pub(_) = im.members[mi].mods.vis else { continue; };
                    if let ImplMemberKind::Fn(f) = &im.members[mi].kind {
                        if let DeclIdent::Ident(sp) = f.name {
                            let has_self = f.params.self_param.is_some();
                            out.push(LibMethod { self_key, name: pcc_slice_span_str(bs, sp), argc: f.params.params.len(), has_self });
                        }
                    }
                }
            }
            ItemKind::Trait(tr) => {
                for mi in 0usize..tr.members.len() {
                    if let TraitMemberKind::Fn(f) = &tr.members[mi].kind {
                        if let DeclIdent::Ident(sp) = f.name {
                            let has_self = f.params.self_param.is_some();
                            out.push(LibMethod { self_key: Option::None, name: pcc_slice_span_str(bs, sp), argc: f.params.params.len(), has_self });
                        }
                    }
                }
            }
            ItemKind::Mod(m) => {
                if let Option::Some(body) = &m.inline_body {
                    pcc_collect_lib_methods(bs, ast, body.items, out, depth - 1u32);
                }
            }
            _ => {}
        }
    }
}

/// Collects the methods of every `.tl` file under `dir`.  False if a file could not be read or
/// parsed.
fn pcc_scan_lib_dir(dir: &str, out: &mut Vec<LibMethod>, depth: u32) -> bool with Alloc + div + World
    decreases depth
{
    if depth == 0u32 {
        return true;
    }
    let entries = match read_dir_entries(dir) {
        Result::Ok(es) => es,
        Result::Err(_) => return false,
    };
    let mut ok = true;
    for i in 0usize..entries.len() {
        let (name, is_dir) = &entries[i];
        let n = name.as_str();
        if n == "." || n == ".." {
            continue;
        }
        let path = path_join(dir, n);
        if *is_dir {
            ok = pcc_scan_lib_dir(path.as_str(), out, depth - 1u32) && ok;
        } else if n.ends_with(".tl") {
            let Result::Ok(bytes) = fs_read(path.as_str()) else { ok = false; continue; };
            let mut ast = AstArena::new();
            match pcc_parse_src_into_arena(FileId::from_raw(0u32), bytes.as_slice(), &mut ast) {
                Option::Some(af) => pcc_collect_lib_methods(bytes.as_slice(), &ast, af.items, out, 4u32),
                Option::None => { ok = false; }
            }
        }
    }
    ok
}

/// A standalone unit is checked without `lang` and `std`, so the method calls on primitives and on
/// its own types that the type checker could not find are looked up in the library sources.  A call
/// that names no method there, or with another number of arguments, is an error: `(code, message,
/// span)` for each.
pub fn pcc_library_method_errors(
    file_path: &str,
    calls: &Vec<compiler::front::types::UncheckedMethodCall>,
) -> Vec<(String, String, Span)> with Alloc + div + World {
    let mut errors: Vec<(String, String, Span)> = Vec::new();
    if calls.len() == 0usize {
        return errors;
    }
    let ancestors = pcc_library_ancestors(file_path);
    let mut methods: Vec<LibMethod> = Vec::new();
    let mut scanned = false;
    for ai in 0usize..ancestors.len() {
        let lang_dir = path_join(ancestors[ai].as_str(), "lang");
        let std_dir = path_join(ancestors[ai].as_str(), "std");
        if fs_exists(path_join(lang_dir.as_str(), "int.tl").as_str()) {
            scanned = pcc_scan_lib_dir(lang_dir.as_str(), &mut methods, 4u32)
                && pcc_scan_lib_dir(std_dir.as_str(), &mut methods, 4u32);
            break;
        }
    }
    for ci in 0usize..calls.len() {
        let call = &calls[ci];
        let mut named = false;
        let mut matched = false;
        for i in 0usize..methods.len() {
            let m = &methods[i];
            let applies = match (call.self_key, m.self_key) {
                // Arrays have the methods of slices.
                (Option::Some(k), Option::Some(mk)) => mk == k
                    || (k == DefId::new(CrateId::LANG, 0x7000_0000u32 + 101u32)
                        && mk == DefId::new(CrateId::LANG, 0x7000_0000u32 + 100u32)),
                // A type declared in the unit has no primitive's methods.
                (Option::None, Option::Some(_)) => false,
                _ => true,
            };
            // A method call needs `self`; a call by path passes it as an argument.
            let takes = if call.path && m.has_self { m.argc.wrapping_add(1usize) } else { m.argc };
            if applies && (call.path || m.has_self) && m.name.as_str() == call.name.as_str() {
                named = true;
                if takes == call.argc {
                    matched = true;
                    break;
                }
            }
        }
        if matched {
            continue;
        }
        let code = if !scanned || !named { "unknown-name" } else { "wrong-arity" };
        let mut msg = String::from_str(if !scanned {
            "cannot read the library sources to look up the method `"
        } else if named {
            "wrong number of arguments to method `"
        } else if call.path {
            "no function named `"
        } else {
            "no method named `"
        });
        msg.push_str(call.name.as_str());
        msg.push_str("`");
        if scanned && !named {
            msg.push_str(" on `");
            msg.push_str(call.recv.as_str());
            msg.push_str("`");
        }
        errors.push((String::from_str(code), msg, call.span));
    }
    errors
}

/// The imports of a standalone unit from `lang` and `std` that name nothing there.
pub fn pcc_missing_library_imports(
    file_path: &str,
    src: &str,
    ast: &AstArena,
    file: &AstFile,
) -> Result<Vec<String>, String> with Alloc + div + World {
    match pcc_library_root(file_path) {
        Option::Some(root) => unresolved_library_imports(Option::Some(root.as_str()), src, ast, file),
        Option::None => unresolved_library_imports(Option::None, src, ast, file),
    }
}

/// The directory whose `lang` and `std` a standalone unit at `file_path` reads.
pub fn pcc_library_root(file_path: &str) -> Option<String> with Alloc + World {
    let ancestors = pcc_library_ancestors(file_path);
    for ai in 0usize..ancestors.len() {
        if fs_exists(path_join(path_join(ancestors[ai].as_str(), "lang").as_str(), "int.tl").as_str()) {
            return Option::Some(ancestors[ai].clone());
        }
    }
    Option::None
}

/// A standalone unit that passed the checks on it alone is checked for types and ownership as a
/// workspace member is, over the libraries: alone, `v.len()` has no type and `v.push(x)` reads `v`.
fn pcc_check_unit_over_libraries(file_path: &str, ast: &AstArena, types: &mut TypeTable, err_count: &mut usize,
    first_err: &mut String) with Alloc + div + World
{
    if *err_count != 0usize { return; }
    let Option::Some(root) = pcc_library_root(file_path) else { return; };
    let mut rows = crate::ws_check::WsUnitRows::new();
    let found = crate::ws_check::ws_unit_library_error(file_path, root.as_str(), true, &mut rows);
    crate::ws_check::ws_apply_call_rows(&rows, ast, types);
    match found {
        Result::Ok(Option::None) => {}
        Result::Ok(Option::Some(e)) => {
            *err_count = 1usize;
            first_err.push_str(e.code.as_str());
            first_err.push_str(": ");
            first_err.push_str(e.msg.as_str());
            if e.line != 0u32 {
                first_err.push_str(" (line ");
                push_u64_dec(first_err, e.line as u64);
                first_err.push_str(")");
            }
        }
        Result::Err(msg) => {
            *err_count = 1usize;
            first_err.push_str(msg.as_str());
        }
    }
}

/// Reports `pcc_missing_library_imports` as front-end errors.
fn pcc_check_library_imports(
    file_path: &str,
    src: &str,
    ast: &AstArena,
    file: &AstFile,
    err_count: &mut usize,
    first_err: &mut String,
) with Alloc + div + World {
    let mut msg = String::from_str("unknown-name: ");
    match pcc_missing_library_imports(file_path, src, ast, file) {
        Result::Ok(missing) => {
            if missing.len() == 0usize {
                return;
            }
            *err_count = (*err_count).wrapping_add(missing.len());
            msg.push_str("unresolved import `");
            msg.push_str(missing[0usize].as_str());
            msg.push_str("`");
        }
        Result::Err(e) => {
            *err_count = (*err_count).wrapping_add(1usize);
            msg.push_str(e.as_str());
        }
    }
    if first_err.is_empty() {
        first_err.push_str(msg.as_str());
    }
}

/// Reports `pcc_library_method_errors` as front-end errors.
fn pcc_check_library_methods(
    file_path: &str,
    src: &[u8],
    calls: &Vec<compiler::front::types::UncheckedMethodCall>,
    err_count: &mut usize,
    first_err: &mut String,
) with Alloc + div + World {
    let errors = pcc_library_method_errors(file_path, calls);
    for ei in 0usize..errors.len() {
        *err_count = (*err_count).wrapping_add(1usize);
        if !first_err.is_empty() {
            continue;
        }
        let (code, msg, sp) = &errors[ei];
        first_err.push_str(code.as_str());
        first_err.push_str(": ");
        first_err.push_str(msg.as_str());
        let mut line: u64 = 1u64;
        let end = if (sp.lo as usize) < src.len() { sp.lo as usize } else { src.len() };
        for bi in 0usize..end {
            if src[bi] == b'\n' { line = line.wrapping_add(1u64); }
        }
        first_err.push_str(" (line ");
        push_u64_dec(first_err, line);
        first_err.push_str(")");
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
    target_x64: bool,
) -> PccReport with Alloc + div + trap + World {
    let t_check0 = pcc_now_ns();
    // A package member checked alone lacks its dependencies: what they would tell is not known.
    let dirs = pcc_collect_ancestors(path_normalize(file_path).as_str(), true);
    let entry = file_path.ends_with("/main.tl") || file_path == "main.tl";
    let member_alone = entry && dirs.len() > 0usize && fs_exists(path_join(dirs[0usize].as_str(), "tl.toml").as_str());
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
    let mut resolver = Resolver::new(CrateId::LOCAL, prelude_tab, tactic_scope);
    resolver.register_source(fid, src_str);
    let mut tc = TypeChecker::new();
    tc.orphan_home = Option::Some(CrateId::LOCAL);
    tc.register_source(fid, cg_srcs[0usize].clone());
    tc.unknowns_checked_elsewhere = pcc_library_root(file_path).is_some();
    pcc_seed_standalone_extern_enums(file_path, cg_srcs[0usize].as_str(), &cg_files[0usize], &ast, &mut resolver, &mut tc);
    let mut front_err_count: usize = 0usize;
    let mut first_front_err = String::new();
    let mut res_map = handle {
        resolver.resolve_crate(cg_files.as_slice(), &ast)
    } with {
        Diag::report(d) => {
            pcc_note_front_err(&d, &cg_srcs, &mut front_err_count, &mut first_front_err);
            resume
        }
    };
    pcc_seed_lang_items(&mut res_map);

    let mut types = handle {
        tc.check_crate(cg_files.as_slice(), &ast, &res_map)
    } with {
        Diag::report(d) => {
            pcc_note_front_err(&d, &cg_srcs, &mut front_err_count, &mut first_front_err);
            resume
        }
    };
    pcc_check_library_methods(file_path, cg_srcs[0usize].as_bytes(), &tc.unchecked_methods, &mut front_err_count, &mut first_front_err);
    pcc_check_library_imports(file_path, cg_srcs[0usize].as_str(), &ast, &cg_files[0usize], &mut front_err_count, &mut first_front_err);

    let imports = pcc_import_copy(
        file_path,
        cg_srcs[0usize].as_str(),
        &cg_files[0usize],
        &ast,
        &res_map,
        &mut types,
        tc.imported_copy.as_slice(),
    );
    pcc_run_loan_and_borrow(
        cg_files.as_slice(),
        &cg_srcs,
        &ast,
        &res_map,
        &types,
        Option::Some(&imports),
        pcc_library_root(file_path).is_some(),
        &mut front_err_count,
        &mut first_front_err,
    );
    pcc_check_unit_over_libraries(file_path, &ast, &mut types, &mut front_err_count, &mut first_front_err);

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
        member_alone,
        false,
        t_check0,
        target_x64,
        Option::None,
        false,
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
        // tl_replay checks a file as a base when `--base` names it and no unit file follows.
        rp_args.push(String::from_str("--base"));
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
        false,
    )
}

/// Removes an output this run has not (or no longer) stands behind; never a source file.
fn pcc_discard_output(out_path: &str, input_path: &str) with Alloc + World {
    if out_path.is_empty() || out_path == input_path || out_path.ends_with(".tl") || out_path.ends_with(".toml") {
        return;
    }
    let _ = fs_remove_file(out_path);
}

/// Externs elaboration itself declared (`#[ffi]`, `#[syscall]`, bodiless). Snapshot before
/// `pcc_seed_extern_contracts_from_imports` adds assumed contracts for unresolved names.
fn pcc_declared_externs(co: &CoreElabOutput) -> Vec<ExternId> with Alloc {
    let mut out = Vec::with_capacity(co.prog.externs.entries.len());
    for i in 0usize..co.prog.externs.entries.len() {
        out.push(co.prog.externs.entries[i].0);
    }
    out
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
    target_x64: bool,
) -> (String, u8) with Alloc + div + trap + World {
    pcc_cli_run(mode, file_path, base_path, unit_out_path, merged_out_path, obj_out_path, pcc_out_path, store_dir,
        no_elide_notrap, kernel_mask, emit_ndjson, pins_path, target_x64, Option::None)
}

/// `pcc_cli_entry_with_pins`; with `file_run`, a `--file` run, which reports a `PROVE_SPEC` line.
fn pcc_cli_run(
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
    target_x64: bool,
    file_run: Option<&PccFileRun>,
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

    // Outputs left by an earlier run must not survive a failing one.
    pcc_discard_output(obj_out_path, file_path);
    pcc_discard_output(pcc_out_path, file_path);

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

    // Same for the proof exports. The base stream is an input even if named as an output.
    if eff_unit_owned.as_str() != eff_base { pcc_discard_output(eff_unit_owned.as_str(), file_path); }
    if eff_merged_owned.as_str() != eff_base { pcc_discard_output(eff_merged_owned.as_str(), file_path); }

    let mut base_bytes_store: Vec<u8> = Vec::new();
    let mut base_spec_store: Option<PinnedBaseSpec> = Option::None;
    let need_base_loaded = (kernel_mask & (KERNEL_INTERNAL | KERNEL_NANODA)) != 0u8
        // (an explicit base is also what `#[kernel]` bindings are checked against)
        || !base_path.is_empty()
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
            Option::Some(sp) => pcc_workspace_run(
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
                target_x64,
                file_run,
            ),
            Option::None => pcc_workspace_run(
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
                target_x64,
                file_run,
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
                target_x64,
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
                target_x64,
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
    if rep.status != 0u8 {
        // Covers a replay rejection after the object was written.
        pcc_discard_output(obj_out_path, file_path);
        // A certificate Lean rejected is this run's evidence of the refusal; keep it.
        if rep.cert_status != CERT_LEAN_REJECTED {
            pcc_discard_output(pcc_out_path, file_path);
        }
    }

    // Pillar (iv): Always record a tamper-evident `.acc1` owed receipt when `--store <dir>` is
    // active on a passing verified compile that was NOT already fully discharged by external Lean
    // + Lean PCC (closing both the `--no-ndjson` and omitted-`--emit-pcc` blind spots while
    // writing zero user-visible `.ndjson` files under `--no-ndjson`).
    let mut recorded_receipt_key = String::new();
    if rep.status == 0u8 && file_run.is_none() && !store_dir.is_empty() && !verified_pin_sha256.is_empty() {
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

    if let Option::Some(fr) = file_run {
        return pcc_file_run_line(file_path, &rep, fr.allow_traps, kernel_mask, emit_ndjson, eff_unit_owned.as_str(), !store_dir.is_empty());
    }
    let mut out_line = rep.formatted_line.clone();
    if mode != MODE_LEAVES && mode != MODE_CHECK && mode != MODE_CORE {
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

    let checked = match checker_names(manifest_path) {
        Result::Ok(t) => Option::Some(t),
        Result::Err(msg) => return pcc_err_reply(msg),
    };
    let out = if post_ra_passes.len() > 0usize {
        ran_post_ra = true;
        let (mod_st, mono_us, emit_us) = match compile_entry_with_layouts(
            manifest_path,
            extra_mod_path,
            extra_file_path,
            entry_full_path,
            entry_sym_name,
            checked,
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
            checked,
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
    line.push_str(" verdict=unverified");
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
    let checked = match checker_names(manifest_path) {
        Result::Ok(t) => Option::Some(t),
        Result::Err(msg) => return pcc_err_reply(msg),
    };
    let out = match compile_entry_to_c99(
        manifest_path,
        extra_mod_path,
        extra_file_path,
        entry_full_path,
        entry_sym_name,
        checked,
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
    line.push_str(" verdict=unverified");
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
    let checked = match checker_names(manifest_path) {
        Result::Ok(t) => Option::Some(t),
        Result::Err(msg) => return pcc_err_reply(msg),
    };
    let out = match compile_entry_to_c_dir(
        manifest_path,
        extra_mod_path,
        extra_file_path,
        entry_full_path,
        entry_sym_name,
        checked,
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
    line.push_str(" verdict=unverified");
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
    write_line_fd(fd, "  --allow-traps               With --file: keep runtime checks instead of proving them unreachable");
    write_line_fd(fd, "  -o <out> | --emit-obj <out> Emit native ARM64 Mach-O object file (x86_64-linux: ELF executable)");
    write_line_fd(fd, "  --target <c|c-dir|aarch64-macos|x86_64-linux>  Backend target (c, c-dir: with --no-verify)");
    write_line_fd(fd, "  --emit-pcc <cert.lean>      Emit Lean 4 Binary PCC certificate");
    write_line_fd(fd, "  --no-elide-notrap           Disable NoTrap elision");
    write_line_fd(fd, "");
    write_line_fd(fd, "Standalone & Utility Commands:");
    write_line_fd(fd, "  --replay <file.ndjson>...   Replay NDJSON through --kernel <list> without compiling");
    write_line_fd(fd, "  --replay-owed <store_dir>   Audit & replay owed accelerated receipts against external Lean");
    write_line_fd(fd, "  --leaves <file.tl|tl.toml>  Report proof obligation leaves");
    write_line_fd(fd, "  --emit-core <out.lean> <file.tl|tl.toml>  Print elaborated Core0 as Lean terms");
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

/// The arm64 compile of a standalone unit, with every check left in the code.
fn pcc_compile_standalone_a64(core_out: &CoreElabOutput) -> BackendCompileResult
    with Alloc + div + trap
{
    let empty_sites: Vec<(door::types::FunId, u32, DeclHash)> = Vec::new();
    let declared_externs = pcc_declared_externs(core_out);
    compile_core_to_a64_macho(
        core_out,
        Vec::new(),
        empty_sites.as_slice(),
        declared_externs.as_slice(),
        false,
    )
}

/// Compiles a standalone `.tl` file under `--no-verify -o <out>` with `proved_hash = Option::None`
/// (retaining every checked arithmetic and bounds trap per Rule 1 — zero silent UB).
fn compile_standalone_no_verify_to_obj(
    file_path: &str,
    out_path: &str,
    target_x64: bool,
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
    let mut resolver = Resolver::new(CrateId::LOCAL, prelude_tab, tactic_scope);
    resolver.register_source(fid, src_str);
    let mut tc = TypeChecker::new();
    tc.orphan_home = Option::Some(CrateId::LOCAL);
    tc.register_source(fid, cg_srcs[0usize].clone());
    tc.unknowns_checked_elsewhere = pcc_library_root(file_path).is_some();
    pcc_seed_standalone_extern_enums(file_path, cg_srcs[0usize].as_str(), &cg_files[0usize], &ast, &mut resolver, &mut tc);
    let mut front_err_count: usize = 0usize;
    let mut first_front_err = String::new();
    let mut res_map = handle {
        resolver.resolve_crate(cg_files.as_slice(), &ast)
    } with {
        Diag::report(d) => {
            pcc_note_front_err(&d, &cg_srcs, &mut front_err_count, &mut first_front_err);
            resume
        }
    };
    pcc_seed_lang_items(&mut res_map);

    let types = handle {
        tc.check_crate(cg_files.as_slice(), &ast, &res_map)
    } with {
        Diag::report(d) => {
            pcc_note_front_err(&d, &cg_srcs, &mut front_err_count, &mut first_front_err);
            resume
        }
    };
    pcc_check_library_methods(file_path, cg_srcs[0usize].as_bytes(), &tc.unchecked_methods, &mut front_err_count, &mut first_front_err);
    pcc_run_loan_and_borrow(
        cg_files.as_slice(),
        &cg_srcs,
        &ast,
        &res_map,
        &types,
        Option::None,
        pcc_library_root(file_path).is_some(),
        &mut front_err_count,
        &mut first_front_err,
    );
    if front_err_count > 0usize {
        let mut m = String::from_str("error: ");
        m.push_str(first_front_err.as_str());
        return (m, 2u8);
    }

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
    let mut elab_err = String::new();
    let mut unsupported_only = false;
    let core_out = pcc_elaborate_core0(&hir, src.as_slice(), &mut elab_err, &mut unsupported_only);
    if !elab_err.is_empty() {
        let mut m = String::from_str("error: ");
        m.push_str(elab_err.as_str());
        return (m, 2u8);
    }
    if let Option::Some(msg) = pcc_uncompilable_construct(&core_out) {
        let mut m = String::from_str("error: standalone codegen failed: ");
        m.push_str(msg.as_str());
        return (m, 4u8);
    }
    if target_x64 {
        let guarded = x64_guard(&hir, &ast, cg_srcs.as_slice());
        if let Result::Err(e) = guarded {
            let mut m = String::from_str("error: standalone x86_64-linux codegen failed: ");
            m.push_str(e.as_str());
            return (m, 4u8);
        }
        let x = compile_core_to_x64_linux_elf(&core_out);
        if !x.err.is_empty() {
            let mut m = String::from_str("error: standalone x86_64-linux codegen failed: ");
            m.push_str(x.err.as_str());
            return (m, 4u8);
        }
        // What elaboration does not carry into Core0, and what the arm64 back end refuses to
        // compile as written, is refused here too.
        let mut refusal = unfaithful_construct(&hir);
        if refusal.is_empty() {
            if let Result::Err(e) = x64_guard_names(&hir) { refusal = e; }
        }
        if refusal.is_empty() {
            let check = pcc_compile_standalone_a64(&core_out);
            if !check.err.is_empty() {
                refusal.push_str("arm64 back end, run for its checks: ");
                refusal.push_str(check.err.as_str());
            }
        }
        if !refusal.is_empty() {
            let mut m = String::from_str("error: standalone x86_64-linux codegen failed: ");
            m.push_str(refusal.as_str());
            return (m, 4u8);
        }
        if !x64_write_executable(out_path, x.exe_bytes.as_slice()) {
            let mut m = String::from_str("error: failed to write x86_64 ELF executable: ");
            m.push_str(out_path);
            return (m, 4u8);
        }
        let mut line = String::from_str("ok=1 mode=no-verify target=x86_64-linux file=");
        line.push_str(file_path);
        line.push_str(" funs=");
        push_u64_dec(&mut line, x.fun_count as u64);
        line.push_str(" code_bytes=");
        push_u64_dec(&mut line, x.code_bytes as u64);
        line.push_str(" trap_sites=");
        push_u64_dec(&mut line, x.trap_sites as u64);
        line.push_str(" mir_ok=");
        push_u64_dec(&mut line, x.mir_funs_ok as u64);
        line.push_str(" exe_bytes=");
        push_u64_dec(&mut line, x.exe_bytes.len() as u64);
        return (line, 0u8);
    }
    let comp = pcc_compile_standalone_a64(&core_out);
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
    let is_x64_target = target_val == "x86_64-linux";
    if !target_val.is_empty() && !is_c_target && !is_c_dir_target && !is_x64_target && target_val != "aarch64-macos" {
        let mut msg = String::from_str("error: unsupported `--target` value (expected `c`, `c-dir`, `aarch64-macos`, or `x86_64-linux`): ");
        msg.push_str(target_val);
        return tlc_usage_err(msg.as_str());
    }

    // Typechecking ALWAYS runs (#1)!
    if out_path.is_empty() {
        let (out, rc) = crate::ws_check::ws_check_entry_for_target(
            manifest,
            crate_f,
            phase_f,
            code_f,
            sample_limit,
            is_x64_target,
        );
        write_line_fd(STDOUT, out.as_str());
        return rc;
    }

    if extra_file.is_empty() {
        let (chk_out, chk_rc) = crate::ws_check::ws_check_entry_for_target(
            manifest,
            crate_f,
            phase_f,
            code_f,
            sample_limit,
            is_x64_target,
        );
        if chk_rc != 0u8 {
            pcc_discard_output(out_path, manifest);
            write_line_fd(STDERR, chk_out.as_str());
            return chk_rc;
        }
    }

    // Standalone `.tl` files MUST compile ONLY that file (never fall back to cwd's `tl.toml`)!
    if !is_manifest_path(manifest) && extra_file.is_empty() {
        if is_c_target || is_c_dir_target {
            return tlc_usage_err("error: `--target c` / `--target c-dir` requires a `tl.toml` workspace manifest (standalone `.tl` not supported)");
        }
        let (out, rc) = compile_standalone_no_verify_to_obj(manifest, out_path, is_x64_target);
        if rc == 0u8 {
            write_line_fd(STDOUT, out.as_str());
        } else {
            pcc_discard_output(out_path, manifest);
            write_line_fd(STDERR, out.as_str());
        }
        return rc;
    }

    if is_x64_target {
        return tlc_usage_err("error: `--no-verify --target x86_64-linux` compiles standalone `.tl` files only (compile a workspace root crate without `--no-verify`)");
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
        pcc_discard_output(out_path, manifest);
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

/// Dispatches `--emit-core <out.lean> <file.tl|tl.toml>`.
fn tlc_dispatch_emit_core(args: &Vec<String>, start_idx: usize) -> u8 with Alloc + div + trap + World {
    if args.len() != start_idx.wrapping_add(2usize)
        || tlc_is_flag(args[start_idx].as_str())
        || tlc_is_flag(args[start_idx.wrapping_add(1usize)].as_str())
    {
        return tlc_usage_err("error: `--emit-core` requires an output path and a `.tl` file or `tl.toml` manifest");
    }
    let fp = args[start_idx.wrapping_add(1usize)].as_str();
    let (out, rc) = pcc_cli_entry(MODE_CORE, fp, "", "", "", "", args[start_idx].as_str(), "", false, KERNEL_NONE, false);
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
    let mut allow_traps = false;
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
        } else if arg == "--allow-traps" {
            allow_traps = true;
            idx += 1usize;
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
                return tlc_usage_err("error: `--target` requires `<c|c-dir|aarch64-macos|x86_64-linux>`");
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

    let target_x64 = target_val.as_str() == "x86_64-linux";
    if !target_val.is_empty() && !target_x64 && target_val.as_str() != "aarch64-macos" {
        let mut msg = String::from_str("error: the certified path supports `--target aarch64-macos` or `x86_64-linux` (`c` and `c-dir` need `--no-verify`): ");
        msg.push_str(target_val.as_str());
        return tlc_usage_err(msg.as_str());
    }

    if filters.len() > 0usize {
        if target_x64 {
            return tlc_usage_err("error: `--target x86_64-linux` does not apply to a filtered proof run");
        }
        if !is_manifest_path(input_path.as_str()) {
            return tlc_usage_err("error: `--file` selects files of a `tl.toml` crate");
        }
        if !out_path.is_empty() || !pcc_out.is_empty() {
            return tlc_usage_err("error: a `--file` run writes no object or certificate");
        }
        let run = PccFileRun { filters, allow_traps };
        let (out, rc) = pcc_cli_run(MODE_FAST_CERT, input_path.as_str(), base_path.as_str(), ndjson_out.as_str(),
            merged_out.as_str(), "", "", store_dir.as_str(), no_elide_notrap, kernel_mask, emit_ndjson,
            pins_path.as_str(), false, Option::Some(&run));
        write_line_fd(if rc == 0u8 { STDOUT } else { STDERR }, out.as_str());
        return rc;
    }
    if allow_traps {
        return tlc_usage_err("error: `--allow-traps` applies only to a `--file` run");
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
        target_x64,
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
    if cmd == "--emit-core" {
        return tlc_dispatch_emit_core(&args, 2usize);
    }
    if cmd == "--bench-accel-1000" {
        let mut pins_p = String::new();
        if args.len() == 4usize && args[2usize].as_str() == "--accel-pins" {
            pins_p = args[3usize].clone();
        } else if args.len() > 2usize {
            return tlc_usage_err("error: `--bench-accel-1000` only accepts optional `--accel-pins <file>`");
        }
        let (out, rc) = pcc_cli_entry_with_pins(MODE_BENCH_ACCEL_1000, "", "", "", "", "", "", "", false, KERNEL_NONE, false, pins_p.as_str(), false);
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
        let (out, rc) = pcc_cli_entry_with_pins(MODE_PARITY_14, "", "", "", "", "", "", "", false, KERNEL_NONE, false, pins_p.as_str(), false);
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
