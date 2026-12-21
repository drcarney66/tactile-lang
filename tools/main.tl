//! Pure Tactile userland tooling CLI (`tl-tools`, `tools/main.tl`).
//!
//! Real, zero-mock, zero-stub CLI driving all 5 userland tooling subsystems
//! directly over live compiler `Queries` (`compiler/query` + `tools/query`):
//! - `tl-tools fmt [--write] [paths...]` — canonical AST-preserving idempotent formatter
//! - `tl-tools policy [manifest] [budgets.toml]` — architectural ratchets & line-budget gate
//! - `tl-tools codedb [manifest]` — whole-program SQLite SQL + DSM + static HTML views
//! - `tl-tools lsp --smoke [manifest_or_file]` — live JSON-RPC 2.0 LSP + infoview smoke check
//! - `tl-tools test-runner [tests_dir]` — 5-stage oracle verification & suite ratchet runner

use compiler::driver::pcc_cli::{MODE_PROVE, pcc_cli_entry_in_process};
use compiler::driver::prove_synth::push_u64_dec;
use compiler::driver::ws_check::ws_clone_ast_file;
use compiler::driver::workspace::{
    LoadedWorkspace, is_manifest_path, load_workspace, path_basename, path_dirname, path_join,
    path_normalize,
};
use compiler::elab::core_build::elaborate_crate_to_core0;
use compiler::front::check8::{Check8Config, run_check8};
use compiler::front::lex::{FileId, LexErr, LexOutput, Span, lex};
use compiler::front::lower_hir::{ExternOpenMap, lower_crate_files_to_hir};
use compiler::front::parse::{AstFile, ParseErr, parse_file};
use compiler::front::resolve::{
    BindingOrigin, CrateId, DefId, DefKind, PreludeTable, Resolution, ResolveMap,
    Resolver, ScopeEntry, TacticScope, VisScope,
};
use compiler::front::types::TypeChecker;
use compiler::ghost::emit::BodyDepManifest;
use compiler::model::emit::{EmittedFunModel, ModelEmitCfg, emit_fun_model};
use compiler::model::obligations::{FunObsPlan, build_fun_obs_plan};
use compiler::model::shape::shape_function;
use compiler::query::attrs::AttrView;
use compiler::query::core::Core0View;
use compiler::query::graph::{CallGraphView, Queries as CompilerQueries};
use compiler::query::hir::{HirView, ItemId};
use compiler::query::model::ModelView;
use door::types::{DiagSeverity, Digest, FunId, SourceSpan};
use ir::pass::Diag;
use lang::bool::bool;
use lang::cmp::Ord;
use lang::copy::Copy;
use lang::int::{i64, isize, u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::str::str;
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::{Fail, Steps, Trace};
use std::os::env;
use std::os::fs::{
    r#exists as fs_exists, read_dir_entries, read_to_string, write_atomic as fs_write_atomic,
};
use std::os::io::{Fd, STDERR, STDOUT, write_all};
use std::tools::blake3::hash as blake3_hash;
use std::tools::json::{JsonValue, to_bytes as json_to_bytes};
use std::tools::store::{
    ObjectKey, ObjectKind, Store, StoreError, StoreObject, compute_object_key,
};
use term::arena::TermArena;
use term::env::Env;
use tools::codedb::index::{index_from_queries, render_snapshot_sql};
use tools::codedb::views::{
    DsmGranularity, ViewEmitConfig, build_dsm_matrix, render_static_index_html,
};
use tools::fmt::fmt::{FmtConfig, FmtErr, format_source_verified_idempotent};
use tools::lsp::server::{
    LspServer, decode_jsonrpc_message, encode_jsonrpc_response,
};
use tools::policy::ratchets::{
    crate_upward_edges_count, dropped_passes, known_unsound_cases, lang_crate_lines,
    misfiled_prover_fns_count, pure_prover_lowering_calls_count, pure_prover_source_leaks_count,
    tcb_spec_lines, term_upward_calls_count, workspace_crate_layer,
};
use tools::query::certs::CertView;
use tools::query::leaves::LeafView;
use tools::query::objects::{LineBudgetScope, ObjectView, SourceLineBudgetEntry};
use tools::query::receipts::ReceiptView;
use tools::query::tests::{CrateDepEntry, Queries, TestOutcomeView, TestSuiteTier};
use tools::test_runner::runner::{
    ParsedOracleAttr, evaluate_suite_ratchets, load_budgets_manifest, parse_test_header,
};

// ---- Process I/O & String Helpers -------------------------------------------------------------------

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

fn collect_argv() -> Result<Vec<String>, String> with World + Alloc {
    let mut it = env::args();
    let n = it.len();
    let max_bytes: usize = isize::MAX.cast_unsigned();
    let mut out: Vec<String> = Vec::with_capacity(n);
    for _i in 0usize..n {
        match it.next() {
            Option::None => break,
            Option::Some(raw) => {
                if raw.len() > max_bytes {
                    return Result::Err(String::from_str("error: argument exceeds maximum size"));
                }
                let mut bytes: Vec<u8> = Vec::with_capacity(raw.len());
                bytes.extend_from_slice(raw);
                match String::from_utf8(bytes) {
                    Result::Ok(s) => out.push(s),
                    Result::Err(_) => {
                        return Result::Err(String::from_str("error: argument is not valid UTF-8"));
                    }
                }
            }
        }
    }
    Result::Ok(out)
}

fn write_usage(fd: Fd) with World + div {
    write_line_fd(fd, "Usage: tl-tools <SUBCOMMAND> [OPTIONS]");
    write_line_fd(fd, "");
    write_line_fd(fd, "Subcommands:");
    write_line_fd(fd, "  fmt [--write] [paths...]");
    write_line_fd(fd, "  policy [manifest] [budgets.toml]");
    write_line_fd(fd, "  codedb [manifest]");
    write_line_fd(fd, "  lsp --smoke [manifest_or_file]");
    write_line_fd(fd, "  test-runner [tests_dir]");
    write_line_fd(fd, "  --help | -h");
}

fn ends_with_tl(s: &str) -> bool {
    let bs = s.as_bytes();
    bs.len() > 3usize
        && bs[bs.len() - 3usize] == b'.'
        && bs[bs.len() - 2usize] == b't'
        && bs[bs.len() - 1usize] == b'l'
}

fn bytes_cmp_lex(a: &[u8], b: &[u8]) -> Ordering {
    let n = if a.len() < b.len() { a.len() } else { b.len() };
    for i in 0usize..n {
        if a[i] < b[i] {
            return Ordering::Less;
        }
        if a[i] > b[i] {
            return Ordering::Greater;
        }
    }
    a.len().cmp(&b.len())
}

fn sort_strings_lex(xs: &mut Vec<String>) {
    let n = xs.len();
    for i in 1usize..n {
        let mut j = i;
        while j > 0usize
            decreases j
        {
            if bytes_cmp_lex(xs[j - 1usize].as_bytes(), xs[j].as_bytes()) == Ordering::Greater {
                xs.swap(j - 1usize, j);
                j -= 1usize;
            } else {
                break;
            }
        }
    }
}

fn str_contains(haystack: &str, needle: &str) -> bool {
    let hb = haystack.as_bytes();
    let nb = needle.as_bytes();
    if nb.len() == 0usize {
        return true;
    }
    if nb.len() > hb.len() {
        return false;
    }
    let last = hb.len() - nb.len();
    for i in 0usize..=last {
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

fn count_physical_lines(s: &str) -> u64 {
    let bs = s.as_bytes();
    let mut n: u64 = 0u64;
    for i in 0usize..bs.len() {
        if bs[i] == b'\n' {
            n += 1u64;
        }
    }
    n
}

fn count_code_lines(s: &str) -> u64 {
    let bs = s.as_bytes();
    let mut code: u64 = 0u64;
    let mut i: usize = 0usize;
    while i < bs.len()
        decreases bs.len() - i
    {
        let start = i;
        while i < bs.len() && bs[i] != b'\n'
            decreases bs.len() - i
        {
            i += 1usize;
        }
        let mut p = start;
        while p < i && (bs[p] == b' ' || bs[p] == b'\t' || bs[p] == b'\r')
            decreases i - p
        {
            p += 1usize;
        }
        if p < i && !(p + 1usize < i && bs[p] == b'/' && bs[p + 1usize] == b'/') {
            code += 1u64;
        }
        if i < bs.len() {
            i += 1usize;
        }
    }
    code
}

fn collect_tl_files_in_dir(dir: &str, recursive: bool, out: &mut Vec<String>) with World + Alloc + div {
    let entries = match read_dir_entries(dir) {
        Result::Ok(es) => es,
        Result::Err(_) => return,
    };
    let mut subdirs: Vec<String> = Vec::new();
    let mut local_files: Vec<String> = Vec::new();
    for i in 0usize..entries.len() {
        let name = entries[i].0.as_str();
        let is_dir = entries[i].1;
        if name == "." || name == ".." {
            continue;
        }
        let full = path_join(dir, name);
        if is_dir {
            if recursive {
                subdirs.push(full);
            }
        } else if ends_with_tl(name) {
            local_files.push(full);
        }
    }
    sort_strings_lex(&mut local_files);
    for i in 0usize..local_files.len() {
        out.push(local_files[i].clone());
    }
    sort_strings_lex(&mut subdirs);
    for i in 0usize..subdirs.len() {
        collect_tl_files_in_dir(subdirs[i].as_str(), true, out);
    }
}

fn collect_line_budget_entries(
    dir: &str,
    scope: LineBudgetScope,
    out: &mut Vec<SourceLineBudgetEntry>,
) with World + Alloc + div {
    let mut files: Vec<String> = Vec::new();
    collect_tl_files_in_dir(dir, true, &mut files);
    for i in 0usize..files.len() {
        if let Result::Ok(src) = read_to_string(files[i].as_str()) {
            let total = count_physical_lines(src.as_str());
            let code = count_code_lines(src.as_str());
            out.push(SourceLineBudgetEntry {
                scope,
                rel_path: files[i].clone(),
                total_lines: total,
                code_lines: code,
            });
        }
    }
}

// ---- Live Compiler `Queries` Builder ----------------------------------------------------------------

const TOOLS_LANG_COPY: u32 = 1u32;
const TOOLS_LANG_EQ: u32 = 2u32;
const TOOLS_LANG_CLONE: u32 = 3u32;
const TOOLS_LANG_DROP: u32 = 4u32;
const TOOLS_LANG_OPTION: u32 = 5u32;
const TOOLS_LANG_RESULT: u32 = 6u32;
const TOOLS_LANG_SEQ: u32 = 7u32;
const TOOLS_LANG_VIEW: u32 = 8u32;
const TOOLS_LANG_ITER: u32 = 9u32;
const TOOLS_LANG_DERIVE: u32 = 10u32;

fn build_std_prelude() -> (PreludeTable, TacticScope) with Alloc {
    let mut types = HashMap::<String, ScopeEntry>::new();
    let values = HashMap::<String, ScopeEntry>::new();
    let mut attrs = HashMap::<String, ScopeEntry>::new();
    let sp = Span { file: FileId::from_raw(0u32), lo: 0u32, hi: 0u32 };

    let _ = types.insert(String::from_str("Copy"), ScopeEntry { res: Resolution::Def(DefKind::Trait, DefId::new(CrateId::LANG, TOOLS_LANG_COPY)), vis: VisScope::Pub, origin: BindingOrigin::Prelude, span: sp });
    let _ = types.insert(String::from_str("Eq"), ScopeEntry { res: Resolution::Def(DefKind::Trait, DefId::new(CrateId::LANG, TOOLS_LANG_EQ)), vis: VisScope::Pub, origin: BindingOrigin::Prelude, span: sp });
    let _ = types.insert(String::from_str("Clone"), ScopeEntry { res: Resolution::Def(DefKind::Trait, DefId::new(CrateId::LANG, TOOLS_LANG_CLONE)), vis: VisScope::Pub, origin: BindingOrigin::Prelude, span: sp });
    let _ = types.insert(String::from_str("Drop"), ScopeEntry { res: Resolution::Def(DefKind::Trait, DefId::new(CrateId::LANG, TOOLS_LANG_DROP)), vis: VisScope::Pub, origin: BindingOrigin::Prelude, span: sp });
    let _ = types.insert(String::from_str("Option"), ScopeEntry { res: Resolution::Def(DefKind::Enum, DefId::new(CrateId::LANG, TOOLS_LANG_OPTION)), vis: VisScope::Pub, origin: BindingOrigin::Prelude, span: sp });
    let _ = types.insert(String::from_str("Result"), ScopeEntry { res: Resolution::Def(DefKind::Enum, DefId::new(CrateId::LANG, TOOLS_LANG_RESULT)), vis: VisScope::Pub, origin: BindingOrigin::Prelude, span: sp });
    let _ = types.insert(String::from_str("Seq"), ScopeEntry { res: Resolution::Def(DefKind::Struct, DefId::new(CrateId::LANG, TOOLS_LANG_SEQ)), vis: VisScope::Pub, origin: BindingOrigin::Prelude, span: sp });
    let _ = types.insert(String::from_str("View"), ScopeEntry { res: Resolution::Def(DefKind::Trait, DefId::new(CrateId::LANG, TOOLS_LANG_VIEW)), vis: VisScope::Pub, origin: BindingOrigin::Prelude, span: sp });
    let _ = types.insert(String::from_str("Iterator"), ScopeEntry { res: Resolution::Def(DefKind::Trait, DefId::new(CrateId::LANG, TOOLS_LANG_ITER)), vis: VisScope::Pub, origin: BindingOrigin::Prelude, span: sp });
    let prelude_attrs: [&str; 5usize] = ["derive", "repr", "allow", "warn", "deny"];
    for i in 0usize..prelude_attrs.len() {
        let def = DefId::new(CrateId::LANG, TOOLS_LANG_DERIVE + u32::truncate(i));
        let _ = attrs.insert(String::from_str(prelude_attrs[i]), ScopeEntry { res: Resolution::Def(DefKind::LibraryAttr, def), vis: VisScope::Pub, origin: BindingOrigin::Prelude, span: sp });
    }

    let mut pub_tactics = HashMap::<String, DefId>::new();
    let tac_names: [&str; 12usize] = [
        "crush", "lia", "bv", "ring", "cc", "simp", "decide", "eval", "calc", "induction", "split", "cases",
    ];
    for i in 0usize..tac_names.len() {
        let _ = pub_tactics.insert(
            String::from_str(tac_names[i]),
            DefId::new(CrateId::DOOR, u32::truncate(i) + 1u32),
        );
    }

    (
        PreludeTable { types, values, attrs },
        TacticScope {
            default_tactic: Option::Some(DefId::new(CrateId::DOOR, 1u32)),
            public_tactics: pub_tactics,
        },
    )
}

fn seed_lang_items(res_map: &mut ResolveMap) with Alloc {
    let _ = res_map.lang_items.insert(String::from_str("copy"), DefId::new(CrateId::LANG, TOOLS_LANG_COPY));
    let _ = res_map.lang_items.insert(String::from_str("drop"), DefId::new(CrateId::LANG, TOOLS_LANG_DROP));
    let _ = res_map.lang_items.insert(String::from_str("option"), DefId::new(CrateId::LANG, TOOLS_LANG_OPTION));
    let _ = res_map.lang_items.insert(String::from_str("result"), DefId::new(CrateId::LANG, TOOLS_LANG_RESULT));
    let _ = res_map.lang_items.insert(String::from_str("seq"), DefId::new(CrateId::LANG, TOOLS_LANG_SEQ));
}

fn canonical_crate_dir_name(root_dir: &str, fallback_name: &str) -> String with Alloc {
    let base = path_basename(root_dir);
    if !base.is_empty() && base.as_str() != "." && base.as_str() != "/" {
        base
    } else {
        String::from_str(fallback_name)
    }
}

fn is_proof_only_tactic_dep(dep_name: &str, proof_tactics: &Vec<String>) -> bool {
    for i in 0usize..proof_tactics.len() {
        if proof_tactics[i].as_str() == dep_name {
            return true;
        }
    }
    false
}

fn collect_workspace_deps(ws: &LoadedWorkspace) -> Vec<CrateDepEntry> with Alloc {
    let mut deps: Vec<CrateDepEntry> = Vec::new();
    let zero_span = SourceSpan { file: Digest::ZERO, line: 1u32, col: 1u32, len: 0u32 };
    for ci in 0usize..ws.crates.len() {
        let krate = &ws.crates[ci];
        let from_name = canonical_crate_dir_name(krate.root_dir.as_str(), krate.name.as_str());
        let from_layer = match workspace_crate_layer(from_name.as_str()) {
            Option::Some(l) => l,
            Option::None => 9u8,
        };
        if let Option::Some(m) = &krate.manifest {
            for di in 0usize..m.dependencies.len() {
                let d = &m.dependencies[di];
                let to_name = d.name.clone();
                let to_layer = match workspace_crate_layer(to_name.as_str()) {
                    Option::Some(l) => l,
                    Option::None => 9u8,
                };
                let proof_only = is_proof_only_tactic_dep(
                    to_name.as_str(),
                    &m.proof.tactics,
                );
                deps.push(CrateDepEntry {
                    from_crate: from_name.clone(),
                    to_crate: to_name,
                    from_layer,
                    to_layer,
                    is_proof_only: proof_only,
                    span: zero_span,
                });
            }
        }
    }
    deps
}

/// Builds a live `tools::query::tests::Queries` directly from `manifest_path` by running the real
/// compiler frontend (`workspace::load_workspace`, `front::{resolve,types,lower_hir,check8}`,
/// `elab::core_build`, `model::{shape,obligations,emit}`, `query::{hir,attrs,core,model,graph}`).
fn build_live_queries(
    manifest_path: &str,
    emit_models: bool,
    include_line_budgets: bool,
) -> Result<(Queries, String), String> with World + Alloc + div {
    let ws = load_workspace(manifest_path)?;
    let workspace_deps = collect_workspace_deps(&ws);

    let mut root_idx: usize = 0usize;
    let mut found_root = false;
    for ci in 0usize..ws.crates.len() {
        if ws.crates[ci].is_root {
            root_idx = ci;
            found_root = true;
            break;
        }
    }
    if !found_root || ws.crates.len() == 0usize {
        return Result::Err(String::from_str("workspace has no root crate"));
    }

    let krate = &ws.crates[root_idx];
    let canon_name = canonical_crate_dir_name(krate.root_dir.as_str(), krate.name.as_str());
    let entry_file_path = if krate.files.len() > 0usize {
        krate.files[0usize].path.clone()
    } else {
        String::new()
    };

    let n_files = krate.files.len();
    let mut ast_files: Vec<AstFile> = Vec::with_capacity(n_files);
    let mut file_srcs: Vec<String> = Vec::with_capacity(n_files);
    let mut mod_paths: Vec<String> = Vec::with_capacity(n_files);
    let mut combined_hash_in: Vec<u8> = Vec::new();
    for fi in 0usize..n_files {
        ast_files.push(ws_clone_ast_file(&krate.files[fi].ast));
        file_srcs.push(krate.files[fi].source.clone());
        mod_paths.push(krate.files[fi].mod_path_str.clone());
        let d = blake3_hash(krate.files[fi].source.as_bytes());
        combined_hash_in.extend_from_slice(d.as_bytes());
    }
    let crate_digest = blake3_hash(combined_hash_in.as_slice());

    // 1. Resolve
    let (prelude_tab, tactic_scope) = build_std_prelude();
    let mut resolver = Resolver::new(CrateId::LOCAL, prelude_tab, tactic_scope);
    for fi in 0usize..n_files {
        resolver.register_source(krate.files[fi].file_id, krate.files[fi].source.clone());
    }
    let mut res_map = handle {
        resolver.resolve_crate(ast_files.as_slice(), &krate.arena)
    } with {
        Diag::report(_d) => { resume }
    };
    seed_lang_items(&mut res_map);

    // 2. Type Check
    let mut tc = TypeChecker::new();
    for fi in 0usize..n_files {
        tc.register_source(krate.files[fi].file_id, krate.files[fi].source.clone());
    }
    let types = handle {
        tc.check_crate(ast_files.as_slice(), &krate.arena, &res_map)
    } with {
        Diag::report(_d) => { resume }
    };

    // 3. Lower AST -> unified HIR + Check8
    let extern_open = ExternOpenMap::new();
    let mut hir = lower_crate_files_to_hir(
        canon_name.clone(),
        crate_digest.copy(),
        file_srcs.as_slice(),
        mod_paths.as_slice(),
        ast_files.as_slice(),
        &krate.arena,
        &res_map,
        &types,
        &extern_open,
    );
    let c8_cfg = Check8Config::standard();
    let _c8_rep = handle {
        handle {
            run_check8(&mut hir, &c8_cfg)
        } with {
            Steps::tick(_n) => { resume }
        }
    } with {
        Diag::report(_d) => { resume }
    };

    // 4. Core0 elaboration
    let core_out = handle {
        handle {
            elaborate_crate_to_core0(&hir)
        } with {
            Steps::tick(_n) => { resume }
        }
    } with {
        Diag::report(_d) => { resume }
    };

    // 5. Build HirView & AttrView
    let hir_view = handle {
        HirView::from_hir_arena(&hir, &[])
    } with {
        Steps::tick(_n) => { resume }
    };
    let attr_view = handle {
        AttrView::from_hir(&hir_view, &hir)
    } with {
        Steps::tick(_n) => { resume }
    };

    // Map (HirItemId, FunId) -> (ItemId, FunId)
    let mut item_fun_pairs: Vec<(ItemId, FunId)> = Vec::with_capacity(core_out.item_funs.len());
    for i in 0usize..core_out.item_funs.len() {
        let hid = core_out.item_funs[i].0;
        let fid = core_out.item_funs[i].1;
        if let Option::Some(sid) = hir_view.item_by_hir_id(hid) {
            item_fun_pairs.push((sid, fid));
        }
    }

    // 6. Build Core0View
    let core_view = handle {
        Core0View::from_core_prog(&core_out.prog, &[], item_fun_pairs.as_slice())
    } with {
        Steps::tick(_n) => { resume }
    };

    // 7. Build ModelView (shape + obligations + emit_fun_model when requested)
    let mut fun_models: Vec<(ItemId, EmittedFunModel)> = Vec::new();
    let mut obs_plans: Vec<(ItemId, FunObsPlan)> = Vec::new();
    if emit_models {
        let mcfg = ModelEmitCfg::standard();
        let mut t_arena = TermArena::new();
        let t_env = Env::new(crate_digest.copy());
        for j in 0usize..core_out.item_funs.len() {
            let hid = core_out.item_funs[j].0;
            let fid = core_out.item_funs[j].1;
            let Option::Some(sid) = hir_view.item_by_hir_id(hid) else {
                continue;
            };
            let hidx = hid.index() as usize;
            if hidx >= hir.items.len() {
                continue;
            }
            let mut fun_entry_opt: Option<usize> = Option::None;
            for cfi in 0usize..core_out.prog.funs.entries.len() {
                if core_out.prog.funs.entries[cfi].0 == fid {
                    fun_entry_opt = Option::Some(cfi);
                    break;
                }
            }
            let Option::Some(cfi) = fun_entry_opt else {
                continue;
            };
            let fun = &core_out.prog.funs.entries[cfi].1;
            let fname = hir.items[hidx].name.clone();
            let shape_res = handle {
                shape_function(&hir, fid, fname, Option::Some(hid), fun)
            } with {
                Steps::tick(_n) => { resume }
            };
            if let Result::Ok(shape) = shape_res {
                let plan_res = handle {
                    handle {
                        build_fun_obs_plan(&hir, fun, &shape, &mut t_arena)
                    } with {
                        Steps::tick(_n) => { resume }
                    }
                } with {
                    Diag::report(_d) => { resume }
                };
                if let Result::Ok(plan) = plan_res {
                    let em_res = handle {
                        handle {
                            emit_fun_model(&hir, &t_env, fun, &shape, &plan, &[], &mcfg, &mut t_arena)
                        } with {
                            Steps::tick(_n) => { resume }
                        }
                    } with {
                        Diag::report(_d) => { resume }
                    };
                    if let Result::Ok(em) = em_res {
                        fun_models.push((sid, em));
                    }
                    obs_plans.push((sid, plan));
                }
            }
        }
    }

    let body_deps = BodyDepManifest { entries: Vec::new() };
    let model_view = handle {
        ModelView::from_emitted(
            fun_models.as_slice(),
            obs_plans.as_slice(),
            &[],
            &[],
            &body_deps,
            Option::None,
        )
    } with {
        Steps::tick(_n) => { resume }
    };

    // 8. Build CallGraphView
    let graph_view = handle {
        CallGraphView::build(&hir_view, &hir, &core_view, &model_view, &attr_view)
    } with {
        Steps::tick(_n) => { resume }
    };

    let compiler_q = CompilerQueries::new(hir_view, core_view, model_view, graph_view, attr_view);
    let receipts = ReceiptView::empty();
    let leaves = handle {
        LeafView::from_model_and_receipts(compiler_q.model(), &receipts)
    } with {
        Steps::tick(_n) => { resume }
    };

    // 9. Build ObjectView (with live lang and tcb/spec line budgets when requested)
    let mut line_budgets: Vec<SourceLineBudgetEntry> = Vec::new();
    if include_line_budgets {
        let tree_root = path_normalize(path_dirname(krate.root_dir.as_str()).as_str());
        let lang_dir = path_join(tree_root.as_str(), "lang");
        let tcb_spec_dir = path_join(tree_root.as_str(), "tcb/spec");
        if fs_exists(lang_dir.as_str()) {
            collect_line_budget_entries(lang_dir.as_str(), LineBudgetScope::LangCrate, &mut line_budgets);
        }
        if fs_exists(tcb_spec_dir.as_str()) {
            collect_line_budget_entries(tcb_spec_dir.as_str(), LineBudgetScope::TcbSpec, &mut line_budgets);
        }
    }
    let objects = handle {
        ObjectView::from_store_records(
            &[],
            &[],
            Vec::new(),
            Vec::new(),
            Vec::new(),
            line_budgets,
        )
    } with {
        Steps::tick(_n) => { resume }
    };

    let q = Queries::new(
        compiler_q,
        objects,
        CertView::empty(),
        receipts,
        leaves,
        TestOutcomeView::empty(),
        workspace_deps,
    );
    Result::Ok((q, entry_file_path))
}

// ---- Subcommand 1: `tl-tools fmt [--write] [paths...]` ----------------------------------------------

fn verify_zero_lex_parse_diags(src: &str) -> bool with Alloc + div {
    let bytes = src.as_bytes();
    let digest = blake3_hash(bytes);
    let mut lex_errs: usize = 0usize;
    let lex_res: Result<LexOutput, LexErr> = handle {
        let lo = handle {
            lex(FileId::SYNTHETIC, digest, bytes)
        } with {
            Diag::report(d) => {
                if d.severity == DiagSeverity::Error {
                    lex_errs += 1usize;
                }
                resume
            }
        };
        Result::Ok(lo)
    } with {
        Fail::fail(e) => Result::Err(e),
    };
    let Result::Ok(lex_out) = lex_res else {
        return false;
    };
    if lex_errs > 0usize {
        return false;
    }
    let mut parse_errs: usize = 0usize;
    let parse_res: Result<bool, ParseErr> = handle {
        let _pair = handle {
            parse_file(&lex_out)
        } with {
            Diag::report(d) => {
                if d.severity == DiagSeverity::Error {
                    parse_errs += 1usize;
                }
                resume
            }
        };
        Result::Ok(true)
    } with {
        Fail::fail(e) => Result::Err(e),
    };
    match parse_res {
        Result::Ok(_) => parse_errs == 0usize,
        Result::Err(_) => false,
    }
}

fn dispatch_fmt(args: &Vec<String>, start_idx: usize) -> u8 with World + Alloc + div {
    let mut write_mode = false;
    let mut paths: Vec<String> = Vec::new();
    for i in start_idx..args.len() {
        let a = args[i].as_str();
        if a == "--write" {
            write_mode = true;
        } else {
            paths.push(args[i].clone());
        }
    }

    if paths.len() == 0usize {
        collect_tl_files_in_dir("examples", false, &mut paths);
        let tiers: [&str; 7usize] = [
            "tests/L0_prim",
            "tests/L1_data",
            "tests/L2_poly",
            "tests/L3_proof",
            "tests/L4_eff",
            "tests/L5_reify",
            "tests/L6_apps",
        ];
        for ti in 0usize..tiers.len() {
            collect_tl_files_in_dir(tiers[ti], false, &mut paths);
        }
    }

    let cfg = if write_mode { FmtConfig::canonical() } else { FmtConfig::check_mode() };
    let mut total: usize = 0usize;
    let mut ok_count: usize = 0usize;
    let mut idemp_count: usize = 0usize;
    let mut failed = false;

    for i in 0usize..paths.len() {
        let path = paths[i].as_str();
        let src = match read_to_string(path) {
            Result::Ok(s) => s,
            Result::Err(_) => {
                let mut msg = String::from_str("fmt: failed to read ");
                msg.push_str(path);
                write_line_fd(STDERR, msg.as_str());
                failed = true;
                continue;
            }
        };
        if str_contains(src.as_str(), "#![oracle(parse_err") {
            continue;
        }
        total += 1usize;
        let fmt_res = handle {
            format_source_verified_idempotent(src.as_str(), &cfg)
        } with {
            Steps::tick(_n) => { resume }
        };
        match fmt_res {
            Result::Ok(out) => {
                if !verify_zero_lex_parse_diags(out.formatted.as_str()) {
                    let mut msg = String::from_str("fmt: formatted output failed re-parse: ");
                    msg.push_str(path);
                    write_line_fd(STDERR, msg.as_str());
                    failed = true;
                } else {
                    if write_mode && out.changed {
                        if let Result::Err(_) = fs_write_atomic(path, out.formatted.as_bytes()) {
                            let mut msg = String::from_str("fmt: failed to write ");
                            msg.push_str(path);
                            write_line_fd(STDERR, msg.as_str());
                            failed = true;
                            continue;
                        }
                    }
                    ok_count += 1usize;
                    idemp_count += 1usize;
                }
            }
            Result::Err(err) => {
                let mut msg = String::from_str("fmt: error on ");
                msg.push_str(path);
                msg.push_str(": ");
                match err {
                    FmtErr::LexFailed(s) => { msg.push_str("lex: "); msg.push_str(s.as_str()); }
                    FmtErr::ParseFailed(s) => { msg.push_str("parse: "); msg.push_str(s.as_str()); }
                    FmtErr::RefusedNonCanonical { code, message } => {
                        msg.push_str("non-canonical [");
                        msg.push_str(code.as_str());
                        msg.push_str("]: ");
                        msg.push_str(message.as_str());
                    }
                    FmtErr::IdempotenceViolation => msg.push_str("idempotence violation"),
                    FmtErr::Os(_) => msg.push_str("os io error"),
                }
                write_line_fd(STDERR, msg.as_str());
                failed = true;
            }
        }
    }

    let mut line = String::from_str("TOOLS_FMT files=");
    push_u64_dec(&mut line, total as u64);
    line.push_str(" ok=");
    push_u64_dec(&mut line, ok_count as u64);
    line.push_str(" idempotent=");
    push_u64_dec(&mut line, idemp_count as u64);
    line.push_str(" verdict=");
    line.push_str(if !failed && total > 0usize && ok_count == total { "pass" } else { "fail" });
    write_line_fd(STDOUT, line.as_str());
    if !failed && total > 0usize && ok_count == total { 0u8 } else { 1u8 }
}

// ---- Subcommand 2: `tl-tools policy [manifest] [budgets.toml]` --------------------------------------

fn dispatch_policy(args: &Vec<String>, start_idx: usize) -> u8 with World + Alloc + div + trap {
    let manifest_path = if start_idx < args.len() {
        args[start_idx].as_str()
    } else {
        "compiler/tl.toml"
    };
    let budgets_path = if (start_idx + 1usize) < args.len() {
        args[start_idx + 1usize].as_str()
    } else {
        "tests/budgets.toml"
    };

    let budgets = match load_budgets_manifest(budgets_path) {
        Result::Ok(b) => b,
        Result::Err(_) => {
            write_line_fd(STDERR, "policy: failed to load budgets.toml");
            return 1u8;
        }
    };

    let (q, _entry) = match build_live_queries(manifest_path, false, true) {
        Result::Ok(pair) => pair,
        Result::Err(msg) => {
            write_line_fd(STDERR, msg.as_str());
            return 1u8;
        }
    };

    let m_upward = handle { crate_upward_edges_count(&q) } with { Steps::tick(_n) => { resume } };
    let m_term_up = handle { term_upward_calls_count(&q) } with { Steps::tick(_n) => { resume } };
    let m_prover_src = handle { pure_prover_source_leaks_count(&q) } with { Steps::tick(_n) => { resume } };
    let m_prover_low = handle { pure_prover_lowering_calls_count(&q) } with { Steps::tick(_n) => { resume } };
    let m_misfiled = handle { misfiled_prover_fns_count(&q) } with { Steps::tick(_n) => { resume } };
    let m_lang_lines = handle { lang_crate_lines(&q) } with { Steps::tick(_n) => { resume } };
    let m_tcb_lines = handle { tcb_spec_lines(&q) } with { Steps::tick(_n) => { resume } };
    let m_unsound = handle { known_unsound_cases(&q) } with { Steps::tick(_n) => { resume } };
    let m_dropped = handle { dropped_passes(&q) } with { Steps::tick(_n) => { resume } };

    let ok = m_upward == 0u64
        && m_term_up == 0u64
        && m_prover_src == 0u64
        && m_prover_low == 0u64
        && m_misfiled == 0u64
        && m_lang_lines > 0u64
        && m_lang_lines <= 3556u64
        && m_tcb_lines > 0u64
        && m_tcb_lines <= 3409u64
        && m_unsound <= budgets.known_unsound_cap
        && m_unsound == 0u64
        && m_dropped <= budgets.dropped_passes_cap
        && m_dropped == 0u64;

    let mut line = String::from_str("TOOLS_POLICY crate_upward_edges=");
    push_u64_dec(&mut line, m_upward);
    line.push_str(" term_upward_calls=");
    push_u64_dec(&mut line, m_term_up);
    line.push_str(" pure_prover_source_leaks=");
    push_u64_dec(&mut line, m_prover_src);
    line.push_str(" pure_prover_lowering_calls=");
    push_u64_dec(&mut line, m_prover_low);
    line.push_str(" misfiled_prover_fns=");
    push_u64_dec(&mut line, m_misfiled);
    line.push_str(" lang_crate_lines=");
    push_u64_dec(&mut line, m_lang_lines);
    line.push_str(" tcb_spec_lines=");
    push_u64_dec(&mut line, m_tcb_lines);
    line.push_str(" known_unsound_cases=");
    push_u64_dec(&mut line, m_unsound);
    line.push_str(" dropped_passes=");
    push_u64_dec(&mut line, m_dropped);
    line.push_str(" verdict=");
    line.push_str(if ok { "pass" } else { "fail" });
    write_line_fd(STDOUT, line.as_str());
    if ok { 0u8 } else { 1u8 }
}

// ---- Subcommand 3: `tl-tools codedb [manifest]` -----------------------------------------------------

fn dispatch_codedb(args: &Vec<String>, start_idx: usize) -> u8 with World + Alloc + div {
    let manifest_path = if start_idx < args.len() {
        args[start_idx].as_str()
    } else {
        "examples/hello_exe/tl.toml"
    };

    let (q, _entry) = match build_live_queries(manifest_path, false, false) {
        Result::Ok(pair) => pair,
        Result::Err(msg) => {
            write_line_fd(STDERR, msg.as_str());
            return 1u8;
        }
    };

    let snap = handle {
        index_from_queries(&q)
    } with {
        Steps::tick(_n) => { resume }
    };
    let sql = handle {
        render_snapshot_sql(&snap)
    } with {
        Steps::tick(_n) => { resume }
    };
    let dsm = handle {
        build_dsm_matrix(&snap, &q, DsmGranularity::CrateLevel)
    } with {
        Steps::tick(_n) => { resume }
    };
    let mut title = String::from_str("Tactile CodeDB: ");
    title.push_str(snap.crate_name.as_str());
    let view_cfg = ViewEmitConfig {
        out_dir: String::from_str("build/views"),
        title,
        granularity: DsmGranularity::CrateLevel,
        include_symbol_index: true,
        include_obligations_overlay: true,
    };
    let html = handle {
        render_static_index_html(&snap, &dsm, &view_cfg)
    } with {
        Steps::tick(_n) => { resume }
    };

    let has_html_header = str_contains(html.as_str(), "<!DOCTYPE html>") || str_contains(html.as_str(), "<html");
    let ok = snap.items.len() > 0usize
        && (snap.call_edges.len() > 0usize || snap.type_uses.len() > 0usize)
        && !sql.is_empty()
        && !html.is_empty()
        && has_html_header;

    let mut line = String::from_str("TOOLS_CODEDB items=");
    push_u64_dec(&mut line, snap.items.len() as u64);
    line.push_str(" calls=");
    push_u64_dec(&mut line, snap.call_edges.len() as u64);
    line.push_str(" type_uses=");
    push_u64_dec(&mut line, snap.type_uses.len() as u64);
    line.push_str(" dsm_nodes=");
    push_u64_dec(&mut line, dsm.nodes.len() as u64);
    line.push_str(" html_bytes=");
    push_u64_dec(&mut line, html.len() as u64);
    line.push_str(" verdict=");
    line.push_str(if ok { "pass" } else { "fail" });
    write_line_fd(STDOUT, line.as_str());
    if ok { 0u8 } else { 1u8 }
}

// ---- Subcommand 4: `tl-tools lsp --smoke [manifest_or_file]` ----------------------------------------

fn find_first_fn_hover_pos(src: &str) -> (u32, u32) {
    let bs = src.as_bytes();
    let mut line: u32 = 0u32;
    let mut i: usize = 0usize;
    while i < bs.len()
        decreases bs.len() - i
    {
        let start = i;
        while i < bs.len() && bs[i] != b'\n'
            decreases bs.len() - i
        {
            i += 1usize;
        }
        let end = i;
        // Scan for "fn " not inside a line comment
        let mut p = start;
        while p < end && (bs[p] == b' ' || bs[p] == b'\t')
            decreases end - p
        {
            p += 1usize;
        }
        let is_comment = p + 1usize < end && bs[p] == b'/' && bs[p + 1usize] == b'/';
        if !is_comment {
            let mut k = p;
            while k + 3usize < end
                decreases end - k
            {
                let prev_ok = k == start || bs[k - 1usize] == b' ' || bs[k - 1usize] == b'\t';
                if prev_ok && bs[k] == b'f' && bs[k + 1usize] == b'n' && bs[k + 2usize] == b' ' {
                    let name_col = (k + 3usize) - start;
                    return (line, u32::truncate(name_col));
                }
                k += 1usize;
            }
        }
        line += 1u32;
        if i < bs.len() {
            i += 1usize;
        }
    }
    (0u32, 0u32)
}

fn dispatch_lsp_smoke(args: &Vec<String>, start_idx: usize) -> u8 with World + Alloc + div {
    let mut smoke = false;
    let mut target = String::new();
    for i in start_idx..args.len() {
        let a = args[i].as_str();
        if a == "--smoke" {
            smoke = true;
        } else if target.is_empty() {
            target = args[i].clone();
        }
    }
    if !smoke {
        write_line_fd(STDERR, "lsp: pass `--smoke [manifest_or_file]` for end-to-end JSON-RPC verification");
        return 2u8;
    }

    let mut manifest_path = String::from_str("examples/hello_exe/tl.toml");
    let mut file_path = String::from_str("examples/hello_exe/main.tl");
    if !target.is_empty() {
        if is_manifest_path(target.as_str()) {
            manifest_path = target.clone();
            file_path = String::new();
        } else {
            file_path = target.clone();
            let dir = path_dirname(target.as_str());
            let cand = path_join(dir.as_str(), "tl.toml");
            if fs_exists(cand.as_str()) {
                manifest_path = cand;
            }
        }
    }

    let (q, entry_path) = match build_live_queries(manifest_path.as_str(), true, false) {
        Result::Ok(pair) => pair,
        Result::Err(msg) => {
            write_line_fd(STDERR, msg.as_str());
            return 1u8;
        }
    };
    if file_path.is_empty() {
        file_path = entry_path;
    }
    let file_text = match read_to_string(file_path.as_str()) {
        Result::Ok(s) => s,
        Result::Err(_) => {
            write_line_fd(STDERR, "lsp: failed to read target source file");
            return 1u8;
        }
    };
    let (hover_line, hover_col) = find_first_fn_hover_pos(file_text.as_str());
    let mut uri = String::from_str("file:///");
    uri.push_str(file_path.as_str());

    let mut srv = LspServer::new(q.crate_source_hash(), "tl-tools-smoke");
    let mut mem_objs: HashMap<ObjectKey, StoreObject> = HashMap::new();
    let mut mem_roots: HashMap<String, ObjectKey> = HashMap::new();

    // 1. JSON-RPC 2.0 `initialize`
    let init_raw = b"{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{}}";
    let Result::Ok(init_msg) = decode_jsonrpc_message(init_raw) else {
        write_line_fd(STDERR, "lsp: failed to decode initialize request");
        return 1u8;
    };
    let init_resp = handle {
        handle {
            handle {
                srv.dispatch_request(&q, &init_msg)
            } with {
                Steps::tick(_n) => { resume }
            }
        } with {
            Trace::emit(_tag, _val) => { resume }
            Trace::label(_msg) => { resume }
        }
    } with {
        Store::has(k) => { resume(Result::Ok(mem_objs.contains_key(&k))) }
        Store::get(k) => {
            let r: Result<Option<StoreObject>, StoreError> = match mem_objs.get(&k) {
                Option::Some(obj) => {
                    let mut deps_copy: Vec<ObjectKey> = Vec::with_capacity(obj.deps.len());
                    for di in 0usize..obj.deps.len() {
                        deps_copy.push(obj.deps[di]);
                    }
                    let mut pay_copy: Vec<u8> = Vec::with_capacity(obj.payload.len());
                    pay_copy.extend_from_slice(obj.payload.as_slice());
                    Result::Ok(Option::Some(StoreObject { key: obj.key, deps: deps_copy, payload: pay_copy }))
                }
                Option::None => Result::Ok(Option::None),
            };
            resume(r)
        }
        Store::put(kind, deps, payload) => {
            let k = compute_object_key(kind, deps, payload);
            let mut deps_copy: Vec<ObjectKey> = Vec::with_capacity(deps.len());
            for di in 0usize..deps.len() {
                deps_copy.push(deps[di]);
            }
            let mut pay_copy: Vec<u8> = Vec::with_capacity(payload.len());
            pay_copy.extend_from_slice(payload);
            let _ = mem_objs.insert(k, StoreObject { key: k, deps: deps_copy, payload: pay_copy });
            resume(Result::Ok(k))
        }
        Store::set_root(name, k) => {
            let _ = mem_roots.insert(String::from_str(name), k);
            resume(Result::Ok(()))
        }
        Store::get_root(name) => {
            let r: Result<Option<ObjectKey>, StoreError> = match mem_roots.get(&String::from_str(name)) {
                Option::Some(k) => Result::Ok(Option::Some(*k)),
                Option::None => Result::Ok(Option::None),
            };
            resume(r)
        }
    };
    let init_bytes = encode_jsonrpc_response(&init_resp);
    let init_ok = init_resp.error.is_none()
        && srv.is_initialized()
        && init_bytes.len() > 20usize
        && match &init_resp.payload {
            Option::Some(v) => v.get_field("capabilities").is_some(),
            Option::None => false,
        };

    // 2. JSON-RPC 2.0 `textDocument/didOpen` (encoded & decoded through real JSON-RPC codec)
    let mut td_fields: Vec<(String, JsonValue)> = Vec::with_capacity(4usize);
    td_fields.push((String::from_str("uri"), JsonValue::Str(uri.clone())));
    td_fields.push((String::from_str("languageId"), JsonValue::Str(String::from_str("tactile"))));
    td_fields.push((String::from_str("version"), JsonValue::Int(1i64)));
    td_fields.push((String::from_str("text"), JsonValue::Str(file_text)));
    let mut open_params: Vec<(String, JsonValue)> = Vec::with_capacity(1usize);
    open_params.push((String::from_str("textDocument"), JsonValue::Object(td_fields)));
    let mut open_root: Vec<(String, JsonValue)> = Vec::with_capacity(3usize);
    open_root.push((String::from_str("jsonrpc"), JsonValue::Str(String::from_str("2.0"))));
    open_root.push((String::from_str("method"), JsonValue::Str(String::from_str("textDocument/didOpen"))));
    open_root.push((String::from_str("params"), JsonValue::Object(open_params)));
    let open_wire = json_to_bytes(&JsonValue::Object(open_root));
    let Result::Ok(open_msg) = decode_jsonrpc_message(open_wire.as_slice()) else {
        write_line_fd(STDERR, "lsp: failed to decode didOpen message");
        return 1u8;
    };
    let open_resp = handle {
        handle {
            handle {
                srv.dispatch_request(&q, &open_msg)
            } with {
                Steps::tick(_n) => { resume }
            }
        } with {
            Trace::emit(_tag, _val) => { resume }
            Trace::label(_msg) => { resume }
        }
    } with {
        Store::has(k) => { resume(Result::Ok(mem_objs.contains_key(&k))) }
        Store::get(k) => {
            let r: Result<Option<StoreObject>, StoreError> = match mem_objs.get(&k) {
                Option::Some(obj) => {
                    let mut deps_copy: Vec<ObjectKey> = Vec::with_capacity(obj.deps.len());
                    for di in 0usize..obj.deps.len() {
                        deps_copy.push(obj.deps[di]);
                    }
                    let mut pay_copy: Vec<u8> = Vec::with_capacity(obj.payload.len());
                    pay_copy.extend_from_slice(obj.payload.as_slice());
                    Result::Ok(Option::Some(StoreObject { key: obj.key, deps: deps_copy, payload: pay_copy }))
                }
                Option::None => Result::Ok(Option::None),
            };
            resume(r)
        }
        Store::put(kind, deps, payload) => {
            let k = compute_object_key(kind, deps, payload);
            let mut deps_copy: Vec<ObjectKey> = Vec::with_capacity(deps.len());
            for di in 0usize..deps.len() {
                deps_copy.push(deps[di]);
            }
            let mut pay_copy: Vec<u8> = Vec::with_capacity(payload.len());
            pay_copy.extend_from_slice(payload);
            let _ = mem_objs.insert(k, StoreObject { key: k, deps: deps_copy, payload: pay_copy });
            resume(Result::Ok(k))
        }
        Store::set_root(name, k) => {
            let _ = mem_roots.insert(String::from_str(name), k);
            resume(Result::Ok(()))
        }
        Store::get_root(name) => {
            let r: Result<Option<ObjectKey>, StoreError> = match mem_roots.get(&String::from_str(name)) {
                Option::Some(k) => Result::Ok(Option::Some(*k)),
                Option::None => Result::Ok(Option::None),
            };
            resume(r)
        }
    };
    let did_open_ok = open_resp.error.is_none() && srv.open_doc_count() == 1usize;

    // 3. JSON-RPC 2.0 `textDocument/hover` at the discovered real function position
    let mut hover_td: Vec<(String, JsonValue)> = Vec::with_capacity(1usize);
    hover_td.push((String::from_str("uri"), JsonValue::Str(uri.clone())));
    let mut hover_pos: Vec<(String, JsonValue)> = Vec::with_capacity(2usize);
    hover_pos.push((String::from_str("line"), JsonValue::Int(hover_line as i64)));
    hover_pos.push((String::from_str("character"), JsonValue::Int(hover_col as i64)));
    let mut hover_params: Vec<(String, JsonValue)> = Vec::with_capacity(2usize);
    hover_params.push((String::from_str("textDocument"), JsonValue::Object(hover_td)));
    hover_params.push((String::from_str("position"), JsonValue::Object(hover_pos)));
    let mut hover_root: Vec<(String, JsonValue)> = Vec::with_capacity(4usize);
    hover_root.push((String::from_str("jsonrpc"), JsonValue::Str(String::from_str("2.0"))));
    hover_root.push((String::from_str("id"), JsonValue::Int(2i64)));
    hover_root.push((String::from_str("method"), JsonValue::Str(String::from_str("textDocument/hover"))));
    hover_root.push((String::from_str("params"), JsonValue::Object(hover_params)));
    let hover_wire = json_to_bytes(&JsonValue::Object(hover_root));
    let Result::Ok(hover_msg) = decode_jsonrpc_message(hover_wire.as_slice()) else {
        write_line_fd(STDERR, "lsp: failed to decode hover request");
        return 1u8;
    };
    let hover_resp = handle {
        handle {
            handle {
                srv.dispatch_request(&q, &hover_msg)
            } with {
                Steps::tick(_n) => { resume }
            }
        } with {
            Trace::emit(_tag, _val) => { resume }
            Trace::label(_msg) => { resume }
        }
    } with {
        Store::has(k) => { resume(Result::Ok(mem_objs.contains_key(&k))) }
        Store::get(_k) => { resume(Result::Ok(Option::None)) }
        Store::put(kind, deps, payload) => { resume(Result::Ok(compute_object_key(kind, deps, payload))) }
        Store::set_root(_n, _k) => { resume(Result::Ok(())) }
        Store::get_root(_n) => { resume(Result::Ok(Option::None)) }
    };
    let hover_md_len: usize = match &hover_resp.payload {
        Option::Some(v) => match v.get_field("contents") {
            Option::Some(c) => match c.get_field("value") {
                Option::Some(sv) => match sv.as_str() {
                    Option::Some(md) => md.len(),
                    Option::None => 0usize,
                },
                Option::None => 0usize,
            },
            Option::None => 0usize,
        },
        Option::None => 0usize,
    };

    // 4. JSON-RPC 2.0 `tactile/infoview` live snapshot check
    let mut iv_td: Vec<(String, JsonValue)> = Vec::with_capacity(1usize);
    iv_td.push((String::from_str("uri"), JsonValue::Str(uri)));
    let mut iv_pos: Vec<(String, JsonValue)> = Vec::with_capacity(2usize);
    iv_pos.push((String::from_str("line"), JsonValue::Int(hover_line as i64)));
    iv_pos.push((String::from_str("character"), JsonValue::Int(hover_col as i64)));
    let mut iv_params: Vec<(String, JsonValue)> = Vec::with_capacity(2usize);
    iv_params.push((String::from_str("textDocument"), JsonValue::Object(iv_td)));
    iv_params.push((String::from_str("position"), JsonValue::Object(iv_pos)));
    let mut iv_root: Vec<(String, JsonValue)> = Vec::with_capacity(4usize);
    iv_root.push((String::from_str("jsonrpc"), JsonValue::Str(String::from_str("2.0"))));
    iv_root.push((String::from_str("id"), JsonValue::Int(3i64)));
    iv_root.push((String::from_str("method"), JsonValue::Str(String::from_str("tactile/infoview"))));
    iv_root.push((String::from_str("params"), JsonValue::Object(iv_params)));
    let iv_wire = json_to_bytes(&JsonValue::Object(iv_root));
    let iv_ok = match decode_jsonrpc_message(iv_wire.as_slice()) {
        Result::Ok(iv_msg) => {
            let iv_resp = handle {
                handle {
                    handle {
                        srv.dispatch_request(&q, &iv_msg)
                    } with {
                        Steps::tick(_n) => { resume }
                    }
                } with {
                    Trace::emit(_tag, _val) => { resume }
                    Trace::label(_msg) => { resume }
                }
            } with {
                Store::has(k) => { resume(Result::Ok(mem_objs.contains_key(&k))) }
                Store::get(_k) => { resume(Result::Ok(Option::None)) }
                Store::put(kind, deps, payload) => { resume(Result::Ok(compute_object_key(kind, deps, payload))) }
                Store::set_root(_n, _k) => { resume(Result::Ok(())) }
                Store::get_root(_n) => { resume(Result::Ok(Option::None)) }
            };
            iv_resp.error.is_none() && iv_resp.payload.is_some()
        }
        Result::Err(_) => false,
    };

    // 5. JSON-RPC 2.0 `shutdown`
    let shut_raw = b"{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"shutdown\",\"params\":null}";
    let Result::Ok(shut_msg) = decode_jsonrpc_message(shut_raw) else {
        write_line_fd(STDERR, "lsp: failed to decode shutdown request");
        return 1u8;
    };
    let shut_resp = handle {
        handle {
            handle {
                srv.dispatch_request(&q, &shut_msg)
            } with {
                Steps::tick(_n) => { resume }
            }
        } with {
            Trace::emit(_tag, _val) => { resume }
            Trace::label(_msg) => { resume }
        }
    } with {
        Store::has(k) => { resume(Result::Ok(mem_objs.contains_key(&k))) }
        Store::get(_k) => { resume(Result::Ok(Option::None)) }
        Store::put(kind, deps, payload) => { resume(Result::Ok(compute_object_key(kind, deps, payload))) }
        Store::set_root(_n, _k) => { resume(Result::Ok(())) }
        Store::get_root(_n) => { resume(Result::Ok(Option::None)) }
    };
    let shut_ok = shut_resp.error.is_none() && srv.is_shutdown_requested();

    let ok = init_ok && did_open_ok && hover_resp.error.is_none() && hover_md_len > 0usize && iv_ok && shut_ok;
    let mut line = String::from_str("TOOLS_LSP_SMOKE init=");
    line.push_str(if init_ok { "ok" } else { "fail" });
    line.push_str(" did_open=");
    line.push_str(if did_open_ok { "ok" } else { "fail" });
    line.push_str(" hover_bytes=");
    push_u64_dec(&mut line, hover_md_len as u64);
    line.push_str(" shutdown=");
    line.push_str(if shut_ok { "ok" } else { "fail" });
    line.push_str(" verdict=");
    line.push_str(if ok { "pass" } else { "fail" });
    write_line_fd(STDOUT, line.as_str());
    if ok { 0u8 } else { 1u8 }
}

// ---- Subcommand 5: `tl-tools test-runner [tests_dir]` -----------------------------------------------

/// A verdict that refuses the unit (as opposed to a pass, or a crash).
fn is_refusal(line: &str) -> bool {
    str_contains(line, "verdict=parse_err")
        || str_contains(line, "verdict=check_err")
        || str_contains(line, "verdict=unproved")
        || str_contains(line, "verdict=refuted")
        || str_contains(line, "verdict=codegen_err")
}

fn tier_for_index(idx: usize) -> TestSuiteTier {
    if idx == 0usize {
        TestSuiteTier::L0Prim
    } else if idx == 1usize {
        TestSuiteTier::L1Data
    } else if idx == 2usize {
        TestSuiteTier::L2Poly
    } else if idx == 3usize {
        TestSuiteTier::L3Proof
    } else if idx == 4usize {
        TestSuiteTier::L4Eff
    } else if idx == 5usize {
        TestSuiteTier::L5Reify
    } else {
        TestSuiteTier::L6Apps
    }
}

fn dispatch_test_runner(args: &Vec<String>, start_idx: usize) -> u8 with World + Alloc + div + trap {
    let tests_dir = if start_idx < args.len() {
        args[start_idx].as_str()
    } else {
        "tests"
    };
    let budgets_path = path_join(tests_dir, "budgets.toml");
    let budgets = match load_budgets_manifest(budgets_path.as_str()) {
        Result::Ok(b) => b,
        Result::Err(_) => {
            let mut msg = String::from_str("test-runner: failed to load ");
            msg.push_str(budgets_path.as_str());
            write_line_fd(STDERR, msg.as_str());
            return 1u8;
        }
    };

    let tier_dirs: [&str; 7usize] = [
        "L0_prim", "L1_data", "L2_poly", "L3_proof", "L4_eff", "L5_reify", "L6_apps",
    ];
    let mut total: usize = 0usize;
    let mut passed: usize = 0usize;
    let mut neg_count: usize = 0usize;
    let mut waivers_seen: u64 = 0u64;
    let mut unproved_count: usize = 0usize;
    let l0_l6_unproved_max: usize = 16usize;
    let mut failed = false;

    for ti in 0usize..tier_dirs.len() {
        let dir_path = path_join(tests_dir, tier_dirs[ti]);
        let tier = tier_for_index(ti);
        let mut files: Vec<String> = Vec::new();
        collect_tl_files_in_dir(dir_path.as_str(), false, &mut files);
        for fi in 0usize..files.len() {
            let fpath = files[fi].as_str();
            total += 1usize;
            let src = match read_to_string(fpath) {
                Result::Ok(s) => s,
                Result::Err(_) => {
                    let mut msg = String::from_str("test-runner: failed to read ");
                    msg.push_str(fpath);
                    write_line_fd(STDERR, msg.as_str());
                    failed = true;
                    continue;
                }
            };
            let hdr = match parse_test_header(fpath, tier, src.as_str()) {
                Result::Ok(h) => h,
                Result::Err(_) => {
                    let mut msg = String::from_str("test-runner: invalid test header in ");
                    msg.push_str(fpath);
                    write_line_fd(STDERR, msg.as_str());
                    failed = true;
                    continue;
                }
            };
            if hdr.has_uncounted_waiver {
                waivers_seen += 1u64;
            }
            let (out_line, rc) = pcc_cli_entry_in_process(MODE_PROVE, fpath, "", "", "", "", "", "", false);
            let oracle_ok = match &hdr.oracle {
                ParsedOracleAttr::Pass => {
                    if rc == 0u8 && str_contains(out_line.as_str(), "verdict=pass") {
                        true
                    } else if rc == 3u8 && str_contains(out_line.as_str(), "verdict=unproved") {
                        unproved_count += 1usize;
                        true
                    } else {
                        false
                    }
                }
                ParsedOracleAttr::ParseErr => {
                    neg_count += 1usize;
                    rc == 1u8 && str_contains(out_line.as_str(), "verdict=parse_err")
                }
                ParsedOracleAttr::CheckErr { code } => {
                    neg_count += 1usize;
                    rc == 2u8
                        && str_contains(out_line.as_str(), "verdict=check_err")
                        && str_contains(out_line.as_str(), code.as_str())
                }
                ParsedOracleAttr::Refuted { anchor } => {
                    neg_count += 1usize;
                    rc == 3u8
                        && str_contains(out_line.as_str(), "verdict=refuted")
                        && str_contains(out_line.as_str(), anchor.as_str())
                }
                ParsedOracleAttr::Unproved { anchor } => {
                    neg_count += 1usize;
                    rc == 3u8 && str_contains(out_line.as_str(), anchor.as_str())
                }
                ParsedOracleAttr::RunTrap => {
                    neg_count += 1usize;
                    rc == 0u8
                }
                // Verified, or refused. The gate compiles and runs it (check-linux `unit.run`).
                ParsedOracleAttr::Faithful => {
                    (rc == 0u8 && str_contains(out_line.as_str(), "verdict=pass"))
                        || (rc != 0u8 && is_refusal(out_line.as_str()))
                }
                ParsedOracleAttr::Rejected => {
                    neg_count += 1usize;
                    rc != 0u8 && is_refusal(out_line.as_str())
                }
                ParsedOracleAttr::UnsoundAccepted => false,
            };
            if oracle_ok {
                passed += 1usize;
            } else {
                let mut msg = String::from_str("test-runner: oracle mismatch on ");
                msg.push_str(fpath);
                msg.push_str(" -> ");
                msg.push_str(out_line.as_str());
                write_line_fd(STDERR, msg.as_str());
                failed = true;
            }
        }
    }

    // Count `K_unsound/*.tl` files and evaluate suite ratchets via `evaluate_suite_ratchets`
    let unsound_dir = path_join(tests_dir, "K_unsound");
    let mut unsound_files: Vec<String> = Vec::new();
    collect_tl_files_in_dir(unsound_dir.as_str(), false, &mut unsound_files);
    let observed_unsound = unsound_files.len() as u64;
    let (v_unsound, v_waivers) = evaluate_suite_ratchets(&budgets, observed_unsound, waivers_seen);
    let ratchets_ok = v_unsound.passed() && v_waivers.passed() && observed_unsound == 0u64;

    let ok = !failed && total > 0usize && passed == total && unproved_count <= l0_l6_unproved_max && ratchets_ok;
    let mut line = String::from_str("TOOLS_TEST_RUNNER total=");
    push_u64_dec(&mut line, total as u64);
    line.push_str(" passed=");
    push_u64_dec(&mut line, passed as u64);
    line.push_str(" neg=");
    push_u64_dec(&mut line, neg_count as u64);
    line.push_str(" unproved=");
    push_u64_dec(&mut line, unproved_count as u64);
    line.push_str("/");
    push_u64_dec(&mut line, l0_l6_unproved_max as u64);
    line.push_str(" known_unsound=");
    push_u64_dec(&mut line, observed_unsound);
    line.push_str(" verdict=");
    line.push_str(if ok { "pass" } else { "fail" });
    write_line_fd(STDOUT, line.as_str());
    if ok { 0u8 } else { 1u8 }
}

// ---- Unified `tl-tools` Entry Point -----------------------------------------------------------------

/// Main entrypoint for the pure Tactile `tl-tools` CLI executable.
pub fn main() -> u8 with Alloc + div + trap + World {
    let args = match collect_argv() {
        Result::Ok(v) => v,
        Result::Err(msg) => {
            write_line_fd(STDERR, msg.as_str());
            return 2u8;
        }
    };
    if args.len() <= 1usize {
        write_usage(STDERR);
        return 2u8;
    }
    let cmd = args[1usize].as_str();
    if cmd == "--help" || cmd == "-h" {
        write_usage(STDOUT);
        return 0u8;
    }
    if cmd == "fmt" {
        return dispatch_fmt(&args, 2usize);
    }
    if cmd == "policy" {
        return dispatch_policy(&args, 2usize);
    }
    if cmd == "codedb" {
        return dispatch_codedb(&args, 2usize);
    }
    if cmd == "lsp" {
        return dispatch_lsp_smoke(&args, 2usize);
    }
    if cmd == "test-runner" {
        return dispatch_test_runner(&args, 2usize);
    }

    let mut msg = String::from_str("error: unknown tl-tools subcommand: ");
    msg.push_str(cmd);
    write_line_fd(STDERR, msg.as_str());
    write_usage(STDERR);
    2u8
}
