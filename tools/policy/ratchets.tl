//! Userland architectural ratchets, proof-debt/proof-surface metrics, and ergonomic policy lints
//! (`tools/policy/ratchets.tl`).
//!
//! L9 userland policy crate:
//! - Every policy rule is an ordinary userland `#[lint] pub fn(q: &Queries[, item: ItemId]) ->
//!   Vec<Diag> with Steps + Alloc + div + trap` or `#[metric] pub fn(q: &Queries) -> u64 with
//!   Steps + Alloc + div + trap` running inside sandboxed workers over read-only `tools/query`.
//! - **Zero hardcoded ratchet caps:** test-tree & policy numeric ceilings live authoritatively in
//!   `tests/budgets.toml` `[ratchets]` (and workspace overrides in `tl.toml` `[lints]` / `[ratchets]`),
//!   so tightening or adjusting a budget is never a compiler change.
//! - Carries the architectural, layer-boundary, crate-split, compiler-magic, perf-smell,
//!   proof-debt, and proof-surface ratchets, plus Tactile's `dropped_passes`, closed `#[lang]` key-count ratchet, `tcb/spec` &
//!   `lang` line-count ratchets, `binary_size_bytes`, `residual_check_sites`, `prelude_shadowing`,
//!  and `tactic_unchecked_arith`.

use compiler::front::hir::{BuiltinAttrKind, HirMode, OpenScope};
use compiler::passes::policy::DIAG_CODE_PASS_DROPPED;
use compiler::query::hir::{HirItemView, HirItemViewKind};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Nat;
use lang::int::{u8, u64, usize};
use lang::option::Option;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use tactics_api::attrs::simp;
use term::names::{Name, NameComponent};
use tools::query::tests::{Diag, ItemId, Queries, lint, metric};

// ---- Canonical Policy Diagnostic & Ratchet Metric Codes ---------------------------------------------

/// Diagnostic code for an L0–L9 upward crate dependency violation (`crate_upward_edges`).
pub const DIAG_CODE_CRATE_UPWARD_EDGE: &'static str = "crate-upward-edge";

/// Diagnostic code for an upward call or type reference out of `term/` (`term_upward_calls`).
pub const DIAG_CODE_TERM_UPWARD_CALL: &'static str = "term-upward-call";

/// Diagnostic code for source-env types (`HirArena`/`Core0View`) leaking into `tactics/`.
pub const DIAG_CODE_PROVER_SOURCE_LEAK: &'static str = "pure-prover-source-leak";

/// Diagnostic code for `tactics/` calling `compiler/` lowering or model emission.
pub const DIAG_CODE_PROVER_LOWERING_CALL: &'static str = "pure-prover-lowering-call";

/// Diagnostic code for prover/tactic functions misfiled inside `compiler/`.
pub const DIAG_CODE_MISFILED_PROVER_FN: &'static str = "misfiled-prover-fn";

/// Diagnostic code for kernel-term utilities misfiled outside `term/`.
pub const DIAG_CODE_MISFILED_TERM_FN: &'static str = "misfiled-term-fn";

/// Diagnostic code for exec items or compiler/machine references inside ghost-only `pcb/`.
pub const DIAG_CODE_PCB_LAYER_LEAK: &'static str = "pcb-layer-leak";

/// Diagnostic code for `std` references or `Alloc` inside zero-allocation `lang/`.
pub const DIAG_CODE_LANG_LAYER_LEAK: &'static str = "lang-layer-leak";

/// Diagnostic code for `#[lang("..")]` declared outside `lang` or `door`.
pub const DIAG_CODE_LANG_KEY_CRATE: &'static str = "lang-key-disallowed-crate";

/// Diagnostic code for `#[prim]` or `#[lang]` built-in items placed inside `std/`.
pub const DIAG_CODE_STD_BUILTIN_ITEM: &'static str = "std-builtin-item";

/// Diagnostic code for matching library names by string literal in `compiler/`.
pub const DIAG_CODE_STD_NAME_LITERAL: &'static str = "std-name-literal";

/// Diagnostic code for `span_is_*` byte-compare keyword predicates in `compiler/`.
pub const DIAG_CODE_BYTE_COMPARE_PRED: &'static str = "byte-compare-predicate";

/// Diagnostic code for linear scans over signature/symbol tables where indexed lookup exists.
pub const DIAG_CODE_LINEAR_SIG_SCAN: &'static str = "linear-sig-scan";

/// Diagnostic code for `open` / `open(crate)` / `open(pub)` exec functions (`open_fns`).
pub const DIAG_CODE_OPEN_EXEC_FN: &'static str = "open-exec-fn";

/// Diagnostic code for an unclosed `law` or target lacking a theorem (`unproved_laws`).
pub const DIAG_CODE_UNPROVED_LAW: &'static str = "unproved-law";

/// Diagnostic code for a counted `//! MAIN_LAW: none <why>` waiver (`main_law_waivers`).
pub const DIAG_CODE_MAIN_LAW_WAIVER: &'static str = "main-law-waiver";

/// Diagnostic code for a `std` item rejected by native code generation (`std_known_codegen_errors`).
pub const DIAG_CODE_STD_CODEGEN_ERROR: &'static str = "std-codegen-error";

/// Diagnostic code for an undischarged runtime trapping check site (`residual_check_sites`).
pub const DIAG_CODE_RESIDUAL_CHECK: &'static str = "residual-check-site";

/// Diagnostic code for a local declaration shadowing a prelude name.
pub const DIAG_CODE_PRELUDE_SHADOW: &'static str = "prelude-shadowing";

/// Diagnostic code for unchecked trapping arithmetic inside a `#[tactic] fn`.
pub const DIAG_CODE_TACTIC_TRAPPING_ARITH: &'static str = "tactic-unchecked-arith";

// ---- Manifest-Driven Monotonic Ratchet Evaluator (Zero Hardcoded Caps) ------------------------------

/// Manifest `[ratchets]` budget entry read from `tl.toml` (`name = max_allowed`).
pub struct RatchetSpec {
    /// Canonical metric key in `tl.toml` `[ratchets]` (e.g. `"open_fns"`, `"dropped_passes"`).
    pub name: String,
    /// Monotonic ceiling loaded from `tl.toml` (may only decrease over time, never increase).
    pub max_allowed: u64,
}

impl Drop for RatchetSpec {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RatchetSpec { name, max_allowed: _ } = self;
        let _ = name;
    }
}

/// Outcome of comparing one measured `#[metric]` value against its manifest `[ratchets]` cap.
pub enum RatchetVerdict {
    /// Measured count exactly matches `max_allowed`.
    Ok,
    /// Measured count improved strictly below `max_allowed`; manifest cap should be tightened.
    Tighten {
        /// Amount by which `tl.toml` `[ratchets]` can be lowered (`max_allowed - measured`).
        saved: u64,
    },
    /// Measured count exceeded `max_allowed`; gate fails.
    Exceeded {
        /// Amount over budget (`measured - max_allowed`).
        over_by: u64,
    },
}

impl RatchetVerdict {
    /// Whether this ratchet verdict passes the gate (`Ok` or `Tighten`, never `Exceeded`).
    pub open(pub) fn passed(self) -> (ok: bool)
        ensures ok <==> (match self {
            RatchetVerdict::Ok | RatchetVerdict::Tighten { .. } => true,
            RatchetVerdict::Exceeded { .. } => false,
        })
    {
        match self {
            RatchetVerdict::Ok | RatchetVerdict::Tighten { .. } => true,
            RatchetVerdict::Exceeded { .. } => false,
        }
    }
}

impl Copy for RatchetVerdict {
    open(pub) fn copy(&self) -> (r: RatchetVerdict)
        ensures r == *self
    {
        match self {
            RatchetVerdict::Ok => RatchetVerdict::Ok,
            RatchetVerdict::Tighten { saved } => RatchetVerdict::Tighten { saved: *saved },
            RatchetVerdict::Exceeded { over_by } => RatchetVerdict::Exceeded { over_by: *over_by },
        }
    }
}

impl Clone for RatchetVerdict {
    open(pub) fn clone(&self) -> (c: RatchetVerdict)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for RatchetVerdict {
    open(pub) fn eq(&self, other: &RatchetVerdict) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (RatchetVerdict::Ok, RatchetVerdict::Ok) => true,
            (RatchetVerdict::Tighten { saved: a }, RatchetVerdict::Tighten { saved: b }) => *a == *b,
            (RatchetVerdict::Exceeded { over_by: a }, RatchetVerdict::Exceeded { over_by: b }) => {
                *a == *b
            }
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([RatchetVerdict::eq]);
}

/// Evaluates one measured `#[metric]` count against its manifest-supplied `[ratchets]` cap.
pub open(pub) fn evaluate_ratchet(spec: &RatchetSpec, measured: u64) -> (v: RatchetVerdict)
    ensures v.passed() <==> (measured <= spec.max_allowed)
    ensures (measured == spec.max_allowed) ==> (v == RatchetVerdict::Ok)
    ensures (measured < spec.max_allowed)
        ==> (v == RatchetVerdict::Tighten { saved: spec.max_allowed - measured })
    ensures (measured > spec.max_allowed)
        ==> (v == RatchetVerdict::Exceeded { over_by: measured - spec.max_allowed })
{
    if measured > spec.max_allowed {
        RatchetVerdict::Exceeded { over_by: measured - spec.max_allowed }
    } else if measured < spec.max_allowed {
        RatchetVerdict::Tighten { saved: spec.max_allowed - measured }
    } else {
        RatchetVerdict::Ok
    }
}

/// Canonical architectural layer number `L0..L9` for a workspace crate name.
///
/// Returns `Option::Some(layer)` for known Tactile architectural layers (`0..=9`), or `Option::None`
/// for external userland crates (which sit at or above L9).
pub open(pub) fn workspace_crate_layer(crate_name: &str) -> (layer: Option<u8>)
    ensures match layer {
        Option::Some(l) => l <= 9u8,
        Option::None => true,
    }
{
    if crate_name == "tcb" {
        Option::Some(0u8)
    } else if crate_name == "lang" {
        Option::Some(1u8)
    } else if crate_name == "pcb" {
        Option::Some(2u8)
    } else if crate_name == "tactics_api" {
        Option::Some(3u8)
    } else if crate_name == "std" {
        Option::Some(4u8)
    } else if crate_name == "derive"
        || crate_name == "term"
        || crate_name == "export"
        || crate_name == "kernel"
        || crate_name == "store"
        || crate_name == "ir"
        || crate_name == "door"
    {
        Option::Some(5u8)
    } else if crate_name == "machine" {
        Option::Some(6u8)
    } else if crate_name == "compiler" {
        Option::Some(7u8)
    } else if crate_name == "tactics" {
        Option::Some(8u8)
    } else if crate_name == "tools" {
        Option::Some(9u8)
    } else {
        Option::None
    }
}

// ---- Private Helpers for Crate & Symbol Classification ----------------------------------------------

fn bytes_starts_with(haystack: &[u8], prefix: &[u8]) -> bool {
    if prefix.len() > haystack.len() {
        return false;
    }
    let mut i: usize = 0usize;
    while i < prefix.len()
        invariant i <= prefix.len()
        decreases prefix.len() - i
    {
        if haystack[i] != prefix[i] {
            return false;
        }
        i += 1usize;
    }
    true
}

fn crate_root_name(crate_name: &str) -> &str {
    if crate_name == "tcb" || bytes_starts_with(crate_name.as_bytes(), b"tcb/") {
        "tcb"
    } else if crate_name == "lang" || bytes_starts_with(crate_name.as_bytes(), b"lang/") {
        "lang"
    } else if crate_name == "pcb" || bytes_starts_with(crate_name.as_bytes(), b"pcb/") {
        "pcb"
    } else if crate_name == "tactics_api"
        || bytes_starts_with(crate_name.as_bytes(), b"tactics_api/")
    {
        "tactics_api"
    } else if crate_name == "std" || bytes_starts_with(crate_name.as_bytes(), b"std/") {
        "std"
    } else if crate_name == "derive" || bytes_starts_with(crate_name.as_bytes(), b"derive/") {
        "derive"
    } else if crate_name == "term" || bytes_starts_with(crate_name.as_bytes(), b"term/") {
        "term"
    } else if crate_name == "export" || bytes_starts_with(crate_name.as_bytes(), b"export/") {
        "export"
    } else if crate_name == "kernel" || bytes_starts_with(crate_name.as_bytes(), b"kernel/") {
        "kernel"
    } else if crate_name == "store" || bytes_starts_with(crate_name.as_bytes(), b"store/") {
        "store"
    } else if crate_name == "ir" || bytes_starts_with(crate_name.as_bytes(), b"ir/") {
        "ir"
    } else if crate_name == "door" || bytes_starts_with(crate_name.as_bytes(), b"door/") {
        "door"
    } else if crate_name == "machine" || bytes_starts_with(crate_name.as_bytes(), b"machine/") {
        "machine"
    } else if crate_name == "compiler" || bytes_starts_with(crate_name.as_bytes(), b"compiler/") {
        "compiler"
    } else if crate_name == "tactics" || bytes_starts_with(crate_name.as_bytes(), b"tactics/") {
        "tactics"
    } else if crate_name == "tools" || bytes_starts_with(crate_name.as_bytes(), b"tools/") {
        "tools"
    } else {
        crate_name
    }
}

fn name_first_str(name: &Name) -> Option<&str> {
    let cs = name.components();
    if cs.len() == 0usize {
        return Option::None;
    }
    match &cs[0usize] {
        NameComponent::Str(s) => Option::Some(s.as_str()),
        NameComponent::Num(_) => Option::None,
    }
}

fn name_last_str(name: &Name) -> Option<&str> {
    let cs = name.components();
    if cs.len() == 0usize {
        return Option::None;
    }
    match &cs[cs.len() - 1usize] {
        NameComponent::Str(s) => Option::Some(s.as_str()),
        NameComponent::Num(_) => Option::None,
    }
}

fn item_belongs_to_crate(q: &Queries, it: &HirItemView, root: &str) -> bool {
    match name_first_str(&it.path) {
        Option::Some(seg) => seg == root,
        Option::None => crate_root_name(q.crate_name()) == root,
    }
}

fn item_id_belongs_to_crate(q: &Queries, id: ItemId, root: &str) -> bool {
    match q.item(id) {
        Option::Some(it) => item_belongs_to_crate(q, it, root),
        Option::None => false,
    }
}

fn is_source_env_type_name(leaf: &str) -> bool {
    leaf == "HirArena"
        || leaf == "HirView"
        || leaf == "HirItem"
        || leaf == "HirExpr"
        || leaf == "HirType"
        || leaf == "Core0View"
        || leaf == "AstArena"
        || leaf == "CheckEnv"
        || leaf == "NdjsonSt"
}

fn is_prover_fn_name(leaf: &str) -> bool {
    let bs = leaf.as_bytes();
    bytes_starts_with(bs, b"crush_")
        || bytes_starts_with(bs, b"egraph_")
        || bytes_starts_with(bs, b"farkas_")
        || bytes_starts_with(bs, b"diff_logic_")
        || bytes_starts_with(bs, b"discr_tree_")
        || bytes_starts_with(bs, b"tactic_run")
        || bytes_starts_with(bs, b"tactic_solve")
        || bytes_starts_with(bs, b"tactic_prove")
        || bytes_starts_with(bs, b"tactic_eval")
        || bytes_starts_with(bs, b"tactic_step")
        || bytes_starts_with(bs, b"tactic_crush")
}

fn is_term_helper_fn_name(leaf: &str) -> bool {
    let bs = leaf.as_bytes();
    bytes_starts_with(bs, b"term_dag_")
        || bytes_starts_with(bs, b"term_arena_")
        || bytes_starts_with(bs, b"term_merkle_")
        || bytes_starts_with(bs, b"name_table_")
}

fn is_std_name_literal_helper(leaf: &str) -> bool {
    let bs = leaf.as_bytes();
    leaf == "p_span_eq_view"
        || bytes_starts_with(bs, b"nd_seed_")
        || bytes_starts_with(bs, b"std_emit_")
        || bytes_starts_with(bs, b"std_bv_")
        || bytes_starts_with(bs, b"CN_")
}

fn is_linear_sig_scan_name(leaf: &str) -> bool {
    let bs = leaf.as_bytes();
    bytes_starts_with(bs, b"find_sig_linear")
        || bytes_starts_with(bs, b"lookup_sig_linear")
        || bytes_starts_with(bs, b"scan_sigs_")
        || bytes_starts_with(bs, b"linear_sig_scan")
}

// ---- 1. Architectural Layer-Boundary & Crate-Split Lints & Metrics (Carried Over from v1) -----------

/// Unit-wide lint enforcing strict L0–L9 downward-only crate dependencies.
///
/// Permits `[proof] tactics` proof-check-only edges (`dep.is_proof_only == true`) while
/// rejecting every upward code dependency (`from_layer < to_layer`).
#[lint]
pub fn crate_upward_edges(q: &Queries) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures diags.len() <= q.workspace_deps().len()
{
    let mut out: Vec<Diag> = Vec::new();
    let deps = q.workspace_deps();
    for i in 0usize..deps.len()
        invariant out.len() <= i
    {
        Steps::tick(1u64);
        let dep = &deps[i];
        if !dep.is_proof_only {
            let from_l = match workspace_crate_layer(crate_root_name(dep.from_crate.as_str())) {
                Option::Some(l) => l,
                Option::None => dep.from_layer,
            };
            let to_l = match workspace_crate_layer(crate_root_name(dep.to_crate.as_str())) {
                Option::Some(l) => l,
                Option::None => dep.to_layer,
            };
            if from_l < to_l {
                let d = Diag::error(
                    String::from_str(DIAG_CODE_CRATE_UPWARD_EDGE),
                    String::from_str("upward crate dependency violates strict L0–L9 layer order"),
                )
                .with_span(dep.span)
                .with_help(String::from_str(
                    "remove the upward dependency or move shared abstractions to a lower layer (only `[proof] tactics` edges are exempt)",
                ));
                out.push(d);
            }
        }
    }
    out
}

/// Ratchet metric counting L0–L9 upward crate dependency violations (`crate_upward_edges`).
#[metric]
pub fn crate_upward_edges_count(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures (n as Nat) <= q.workspace_deps().view().len()
{
    crate_upward_edges(q).len() as u64
}

/// Unit-wide lint verifying `term/` depends only on `std` and `term` (zero `compiler`/`tactics`/
/// `machine` calls or type references).
#[lint]
pub fn term_upward_calls(q: &Queries) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures true
{
    let mut out: Vec<Diag> = Vec::new();
    let calls = q.graph().all_call_edges();
    for i in 0usize..calls.len() {
        Steps::tick(1u64);
        let e = &calls[i];
        if item_id_belongs_to_crate(q, e.caller, "term")
            && (item_id_belongs_to_crate(q, e.callee, "compiler")
                || item_id_belongs_to_crate(q, e.callee, "tactics")
                || item_id_belongs_to_crate(q, e.callee, "machine")
                || item_id_belongs_to_crate(q, e.callee, "tools"))
        {
            let d = Diag::error(
                String::from_str(DIAG_CODE_TERM_UPWARD_CALL),
                String::from_str("`term/` item calls into a higher layer (`compiler`, `tactics`, `machine`, or `tools`)"),
            )
            .with_span(e.span)
            .with_item(e.caller)
            .with_help(String::from_str(
                "keep `term/` self-contained over `tcb`/`lang`/`pcb`/`std`/`term` only",
            ));
            out.push(d);
        }
    }
    let tuses = q.graph().all_type_use_edges();
    for j in 0usize..tuses.len() {
        Steps::tick(1u64);
        let e = &tuses[j];
        if item_id_belongs_to_crate(q, e.user, "term")
            && (item_id_belongs_to_crate(q, e.used_type, "compiler")
                || item_id_belongs_to_crate(q, e.used_type, "tactics")
                || item_id_belongs_to_crate(q, e.used_type, "machine")
                || item_id_belongs_to_crate(q, e.used_type, "tools"))
        {
            let d = Diag::error(
                String::from_str(DIAG_CODE_TERM_UPWARD_CALL),
                String::from_str("`term/` item references a type from a higher layer (`compiler`, `tactics`, `machine`, or `tools`)"),
            )
            .with_span(e.span)
            .with_item(e.user)
            .with_help(String::from_str(
                "keep `term/` free of compiler/prover/machine types",
            ));
            out.push(d);
        }
    }
    out
}

/// Ratchet metric counting upward calls or type references out of `term/` (`term_upward_calls`).
#[metric]
pub fn term_upward_calls_count(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures true
{
    term_upward_calls(q).len() as u64
}

/// Unit-wide lint verifying `tactics/` takes `door`/`term` terms only and never references
/// compiler HIR/Core₀ source-env types.
#[lint]
pub fn pure_prover_source_leaks(q: &Queries) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures true
{
    let mut out: Vec<Diag> = Vec::new();
    let tuses = q.graph().all_type_use_edges();
    for i in 0usize..tuses.len() {
        Steps::tick(1u64);
        let e = &tuses[i];
        if item_id_belongs_to_crate(q, e.user, "tactics") {
            if let Option::Some(ty_it) = q.item(e.used_type) {
                let in_compiler = item_belongs_to_crate(q, ty_it, "compiler");
                let named_source_env = match name_last_str(&ty_it.path) {
                    Option::Some(leaf) => is_source_env_type_name(leaf),
                    Option::None => false,
                };
                if in_compiler || named_source_env {
                    let d = Diag::error(
                        String::from_str(DIAG_CODE_PROVER_SOURCE_LEAK),
                        String::from_str("`tactics/` references compiler source-environment types; prover must take `door`/`term` terms only"),
                    )
                    .with_span(e.span)
                    .with_item(e.user)
                    .with_help(String::from_str(
                        "pass kernel `door::api::TermId` / `term` values instead of HIR/Core0 compiler views",
                    ));
                    out.push(d);
                }
            }
        }
    }
    out
}

/// Ratchet metric counting source-environment type leaks into `tactics/` (`pure_prover_source_leaks`).
#[metric]
pub fn pure_prover_source_leaks_count(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures true
{
    pure_prover_source_leaks(q).len() as u64
}

/// Unit-wide lint verifying `tactics/` never calls `compiler/` lowering or model emission.
#[lint]
pub fn pure_prover_lowering_calls(q: &Queries) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures true
{
    let mut out: Vec<Diag> = Vec::new();
    let calls = q.graph().all_call_edges();
    for i in 0usize..calls.len() {
        Steps::tick(1u64);
        let e = &calls[i];
        if item_id_belongs_to_crate(q, e.caller, "tactics")
            && item_id_belongs_to_crate(q, e.callee, "compiler")
        {
            let d = Diag::error(
                String::from_str(DIAG_CODE_PROVER_LOWERING_CALL),
                String::from_str("`tactics/` calls into `compiler/` lowering or model emission"),
            )
            .with_span(e.span)
            .with_item(e.caller)
            .with_help(String::from_str(
                "keep tactics strictly over `door`, `term`, and `tactics_api` with zero `compiler` calls",
            ));
            out.push(d);
        }
    }
    out
}

/// Ratchet metric counting `tactics/` -> `compiler/` lowering calls (`pure_prover_lowering_calls`).
#[metric]
pub fn pure_prover_lowering_calls_count(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures true
{
    pure_prover_lowering_calls(q).len() as u64
}

/// Unit-wide lint verifying `#[tactic]` and reflective prover functions live in `tactics/`, never
/// inside `compiler/`.
#[lint]
pub fn misfiled_prover_fns(q: &Queries) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures true
{
    let mut out: Vec<Diag> = Vec::new();
    let items = q.all_items();
    for i in 0usize..items.len() {
        Steps::tick(1u64);
        let it = &items[i];
        if item_belongs_to_crate(q, it, "compiler") && it.kind == HirItemViewKind::Fn {
            let is_tac_attr = q.attrs().is_tactic(it.id);
            let named_prover = match name_last_str(&it.path) {
                Option::Some(leaf) => is_prover_fn_name(leaf),
                Option::None => false,
            };
            if is_tac_attr || named_prover {
                let d = Diag::error(
                    String::from_str(DIAG_CODE_MISFILED_PROVER_FN),
                    String::from_str("prover or `#[tactic]` function is misfiled inside `compiler/`"),
                )
                .with_span(it.span)
                .with_item(it.id)
                .with_help(String::from_str(
                    "move prover/tactic implementations into L8 `tactics/`",
                ));
                out.push(d);
            }
        }
    }
    out
}

/// Ratchet metric counting prover/tactic functions misfiled inside `compiler/` (`misfiled_prover_fns`).
#[metric]
pub fn misfiled_prover_fns_count(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures true
{
    misfiled_prover_fns(q).len() as u64
}

/// Unit-wide lint verifying kernel-term DAG/arena helpers live in `term/`, never duplicated in
/// `compiler/`.
#[lint]
pub fn misfiled_term_fns(q: &Queries) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures true
{
    let mut out: Vec<Diag> = Vec::new();
    let items = q.all_items();
    for i in 0usize..items.len() {
        Steps::tick(1u64);
        let it = &items[i];
        if item_belongs_to_crate(q, it, "compiler") && it.kind == HirItemViewKind::Fn {
            let named_term = match name_last_str(&it.path) {
                Option::Some(leaf) => is_term_helper_fn_name(leaf),
                Option::None => false,
            };
            if named_term {
                let d = Diag::warning(
                    String::from_str(DIAG_CODE_MISFILED_TERM_FN),
                    String::from_str("kernel-term DAG/arena helper is misfiled inside `compiler/`"),
                )
                .with_span(it.span)
                .with_item(it.id)
                .with_help(String::from_str(
                    "move kernel-term utilities into L5 `term/`",
                ));
                out.push(d);
            }
        }
    }
    out
}

/// Ratchet metric counting kernel-term helpers misfiled outside `term/` (`misfiled_term_fns`).
#[metric]
pub fn misfiled_term_fns_count(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures true
{
    misfiled_term_fns(q).len() as u64
}

/// Unit-wide lint enforcing that L2 `pcb/` holds ghost items only and never names `compiler` or
/// `machine` items.
#[lint]
pub fn pcb_exec_or_compiler_leaks(q: &Queries) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures true
{
    let mut out: Vec<Diag> = Vec::new();
    let items = q.all_items();
    for i in 0usize..items.len() {
        Steps::tick(1u64);
        let it = &items[i];
        if item_belongs_to_crate(q, it, "pcb")
            && it.kind != HirItemViewKind::Mod
            && it.mode == HirMode::Exec
        {
            let d = Diag::error(
                String::from_str(DIAG_CODE_PCB_LAYER_LEAK),
                String::from_str("executable item declared inside ghost-only L2 `pcb/` crate"),
            )
            .with_span(it.span)
            .with_item(it.id)
            .with_help(String::from_str(
                "mark items in `pcb/` `ghost` or move executable counterparts to `ir/` or `compiler/`",
            ));
            out.push(d);
        }
    }
    let calls = q.graph().all_call_edges();
    for j in 0usize..calls.len() {
        Steps::tick(1u64);
        let e = &calls[j];
        if item_id_belongs_to_crate(q, e.caller, "pcb")
            && (item_id_belongs_to_crate(q, e.callee, "compiler")
                || item_id_belongs_to_crate(q, e.callee, "machine")
                || item_id_belongs_to_crate(q, e.callee, "tactics")
                || item_id_belongs_to_crate(q, e.callee, "tools"))
        {
            let d = Diag::error(
                String::from_str(DIAG_CODE_PCB_LAYER_LEAK),
                String::from_str("L2 `pcb/` references a `compiler`, `machine`, `tactics`, or `tools` item"),
            )
            .with_span(e.span)
            .with_item(e.caller)
            .with_help(String::from_str(
                "keep `pcb/` strictly at L2 depending only on `tcb` and `lang`",
            ));
            out.push(d);
        }
    }
    let tuses = q.graph().all_type_use_edges();
    for k in 0usize..tuses.len() {
        Steps::tick(1u64);
        let e = &tuses[k];
        if item_id_belongs_to_crate(q, e.user, "pcb")
            && (item_id_belongs_to_crate(q, e.used_type, "compiler")
                || item_id_belongs_to_crate(q, e.used_type, "machine")
                || item_id_belongs_to_crate(q, e.used_type, "tactics")
                || item_id_belongs_to_crate(q, e.used_type, "tools"))
        {
            let d = Diag::error(
                String::from_str(DIAG_CODE_PCB_LAYER_LEAK),
                String::from_str("L2 `pcb/` uses a type from `compiler`, `machine`, `tactics`, or `tools`"),
            )
            .with_span(e.span)
            .with_item(e.user)
            .with_help(String::from_str(
                "keep `pcb/` ghost types free of higher-layer compiler or machine definitions",
            ));
            out.push(d);
        }
    }
    out
}

/// Ratchet metric counting exec items or compiler/machine leaks inside `pcb/`.
#[metric]
pub fn pcb_exec_or_compiler_leaks_count(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures true
{
    pcb_exec_or_compiler_leaks(q).len() as u64
}

/// Unit-wide lint enforcing that L1 `lang/` names no `std` item and performs zero `Alloc`.
#[lint]
pub fn lang_std_or_alloc_leaks(q: &Queries) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures true
{
    let mut out: Vec<Diag> = Vec::new();
    let items = q.all_items();
    for i in 0usize..items.len() {
        Steps::tick(1u64);
        let it = &items[i];
        if item_belongs_to_crate(q, it, "lang") {
            if let Option::Some(fv) = it.fn_view {
                if fv.has_alloc {
                    let d = Diag::error(
                        String::from_str(DIAG_CODE_LANG_LAYER_LEAK),
                        String::from_str("L1 `lang/` function uses `Alloc` effect (must remain zero-allocation)"),
                    )
                    .with_span(it.span)
                    .with_item(it.id)
                    .with_help(String::from_str(
                        "remove `Alloc` from `lang/` or move allocating helpers into L4 `std/`",
                    ));
                    out.push(d);
                }
            }
        }
    }
    let calls = q.graph().all_call_edges();
    for j in 0usize..calls.len() {
        Steps::tick(1u64);
        let e = &calls[j];
        if item_id_belongs_to_crate(q, e.caller, "lang")
            && item_id_belongs_to_crate(q, e.callee, "std")
        {
            let d = Diag::error(
                String::from_str(DIAG_CODE_LANG_LAYER_LEAK),
                String::from_str("L1 `lang/` calls into L4 `std/`"),
            )
            .with_span(e.span)
            .with_item(e.caller)
            .with_help(String::from_str(
                "keep `lang/` independent of `std/`",
            ));
            out.push(d);
        }
    }
    let tuses = q.graph().all_type_use_edges();
    for k in 0usize..tuses.len() {
        Steps::tick(1u64);
        let e = &tuses[k];
        if item_id_belongs_to_crate(q, e.user, "lang")
            && item_id_belongs_to_crate(q, e.used_type, "std")
        {
            let d = Diag::error(
                String::from_str(DIAG_CODE_LANG_LAYER_LEAK),
                String::from_str("L1 `lang/` references a type from L4 `std/`"),
            )
            .with_span(e.span)
            .with_item(e.user)
            .with_help(String::from_str(
                "keep `lang/` free of `std/` types",
            ));
            out.push(d);
        }
    }
    let deps = q.workspace_deps();
    for m in 0usize..deps.len() {
        Steps::tick(1u64);
        let dep = &deps[m];
        if !dep.is_proof_only
            && crate_root_name(dep.from_crate.as_str()) == "lang"
            && crate_root_name(dep.to_crate.as_str()) == "std"
        {
            let d = Diag::error(
                String::from_str(DIAG_CODE_LANG_LAYER_LEAK),
                String::from_str("L1 `lang/` declares a dependency on L4 `std/`"),
            )
            .with_span(dep.span)
            .with_help(String::from_str(
                "remove the `std` dependency from `lang/tl.toml`",
            ));
            out.push(d);
        }
    }
    out
}

/// Ratchet metric counting `std` references or `Alloc` effects inside `lang/`.
#[metric]
pub fn lang_std_or_alloc_leaks_count(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures true
{
    lang_std_or_alloc_leaks(q).len() as u64
}

// ---- 2. Compiler-Magic & Performance-Smell Lints & Metrics ------------------------------------------

/// Ratchet metric counting all registered `#[lang("..")]` keys across the workspace.
///
/// Cap lives in `tl.toml` `[ratchets]` (`lang_key_count`) and never rises silently.
#[metric]
pub fn lang_key_count(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures (n as Nat) == q.attrs().lang_keys().view().len()
{
    q.attrs().lang_key_count() as u64
}

/// Unit-wide lint verifying `#[lang("..")]` appears ONLY inside `lang` or `door`.
#[lint]
pub fn lang_key_crate_restriction(q: &Queries) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures diags.len() <= q.attrs().lang_key_count()
{
    let mut out: Vec<Diag> = Vec::new();
    let keys = q.attrs().lang_keys();
    for i in 0usize..keys.len()
        invariant out.len() <= i
    {
        Steps::tick(1u64);
        let k = &keys[i];
        let c = k.crate_name.as_str();
        if c != "lang" && c != "door" {
            let d = Diag::error(
                String::from_str(DIAG_CODE_LANG_KEY_CRATE),
                String::from_str("`#[lang(\"..\")]` is restricted exclusively to `lang` and `door`"),
            )
            .with_span(k.span)
            .with_item(k.item_id)
            .with_help(String::from_str(
                "move the language binding to `lang` (or tactic key to `door`), or use a regular trait/attribute",
            ));
            out.push(d);
        }
    }
    out
}

/// Unit-wide lint flagging built-in `#[prim]` or `#[lang]` declarations inside `std/`
/// (primitives live in `lang/`).
#[lint]
pub fn std_builtin_items(q: &Queries) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures true
{
    let mut out: Vec<Diag> = Vec::new();
    let items = q.all_items();
    for i in 0usize..items.len() {
        Steps::tick(1u64);
        let it = &items[i];
        if item_belongs_to_crate(q, it, "std")
            && (q.attrs().has_builtin_attr(it.id, BuiltinAttrKind::Prim)
                || q.attrs().has_builtin_attr(it.id, BuiltinAttrKind::Lang))
        {
            let d = Diag::error(
                String::from_str(DIAG_CODE_STD_BUILTIN_ITEM),
                String::from_str("`std/` item carries `#[prim]` or `#[lang]` (primitives live strictly in `lang/`)"),
            )
            .with_span(it.span)
            .with_item(it.id)
            .with_help(String::from_str(
                "move `#[prim]` / `#[lang]` items into `lang/` and build userland `std/` abstractions on top",
            ));
            out.push(d);
        }
    }
    out
}

/// Ratchet metric counting built-in `#[prim]` / `#[lang]` items inside `std/` (`std_builtin_items`).
#[metric]
pub fn std_builtin_items_count(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures true
{
    std_builtin_items(q).len() as u64
}

/// Unit-wide lint flagging compiler functions matching library names by string literal instead of
/// `#[lang]` / `#[prim]` attributes.
#[lint]
pub fn std_name_literals(q: &Queries) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures true
{
    let mut out: Vec<Diag> = Vec::new();
    let items = q.all_items();
    for i in 0usize..items.len() {
        Steps::tick(1u64);
        let it = &items[i];
        if item_belongs_to_crate(q, it, "compiler") {
            let matches_magic = match name_last_str(&it.path) {
                Option::Some(leaf) => is_std_name_literal_helper(leaf),
                Option::None => false,
            };
            if matches_magic {
                let d = Diag::error(
                    String::from_str(DIAG_CODE_STD_NAME_LITERAL),
                    String::from_str("compiler item matches library names by string spelling instead of `#[lang]` / `#[prim]` attributes"),
                )
                .with_span(it.span)
                .with_item(it.id)
                .with_help(String::from_str(
                    "resolve library items through `#[lang]` / `#[prim]` attributes or generic `ItemId` queries",
                ));
                out.push(d);
            }
        }
    }
    out
}

/// Ratchet metric counting string-literal library name matches in `compiler/` (`std_name_literals`).
#[metric]
pub fn std_name_literals_count(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures true
{
    std_name_literals(q).len() as u64
}

/// Unit-wide lint flagging `span_is_*` byte-compare keyword-matching predicates in `compiler/`.
#[lint]
pub fn byte_compare_predicates(q: &Queries) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures true
{
    let mut out: Vec<Diag> = Vec::new();
    let items = q.all_items();
    for i in 0usize..items.len() {
        Steps::tick(1u64);
        let it = &items[i];
        if item_belongs_to_crate(q, it, "compiler") && it.kind == HirItemViewKind::Fn {
            let is_byte_pred = match name_last_str(&it.path) {
                Option::Some(leaf) => bytes_starts_with(leaf.as_bytes(), b"span_is_"),
                Option::None => false,
            };
            if is_byte_pred {
                let d = Diag::error(
                    String::from_str(DIAG_CODE_BYTE_COMPARE_PRED),
                    String::from_str("`span_is_*` byte-compare predicate in `compiler/` violates interned token/ID discipline"),
                )
                .with_span(it.span)
                .with_item(it.id)
                .with_help(String::from_str(
                    "match on lexer `TokKind` tags or resolved `ItemId` / `BuiltinAttrKind` instead of byte-comparing spans",
                ));
                out.push(d);
            }
        }
    }
    out
}

/// Ratchet metric counting byte-compare name predicates in `compiler/` (`byte_compare_predicates`).
#[metric]
pub fn byte_compare_predicates_count(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures true
{
    byte_compare_predicates(q).len() as u64
}

/// Unit-wide lint flagging linear scans over signature/symbol tables where O(1) indexed lookup
/// exists.
#[lint]
pub fn linear_sig_scans(q: &Queries) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures true
{
    let mut out: Vec<Diag> = Vec::new();
    let items = q.all_items();
    for i in 0usize..items.len() {
        Steps::tick(1u64);
        let it = &items[i];
        if item_belongs_to_crate(q, it, "compiler") && it.kind == HirItemViewKind::Fn {
            let is_linear = match name_last_str(&it.path) {
                Option::Some(leaf) => is_linear_sig_scan_name(leaf),
                Option::None => false,
            };
            if is_linear {
                let d = Diag::warning(
                    String::from_str(DIAG_CODE_LINEAR_SIG_SCAN),
                    String::from_str("linear signature/symbol-table scan in `compiler/` where O(1) indexed lookup exists"),
                )
                .with_span(it.span)
                .with_item(it.id)
                .with_help(String::from_str(
                    "replace the linear table scan with an indexed `HashMap` or dense `ItemId`/`FunId` table lookup",
                ));
                out.push(d);
            }
        }
    }
    out
}

/// Ratchet metric counting linear signature-table scans (`linear_sig_scans`).
#[metric]
pub fn linear_sig_scans_count(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures true
{
    linear_sig_scans(q).len() as u64
}

// ---- 3. Proof-Surface, Proof-Debt, Build-Output & Size Ratchets -------------------------------------

/// Per-item cached lint reporting `open` / `open(crate)` / `open(pub)` exec functions
/// (diagnostic-count cap lives in `tl.toml` `[lints]`).
#[lint]
pub fn open_body(q: &Queries, item: ItemId) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures diags.len() <= 1usize
{
    Steps::tick(1u64);
    let mut out: Vec<Diag> = Vec::new();
    if let Option::Some(it) = q.item(item) {
        if it.is_open_exec_fn() {
            let d = Diag::warning(
                String::from_str(DIAG_CODE_OPEN_EXEC_FN),
                String::from_str("`open` exec function exports its body into caller proof contexts"),
            )
            .with_span(it.span)
            .with_item(it.id)
            .with_help(String::from_str(
                "prefer a closed `fn` with an `ensures` contract unless callers must unfold its body",
            ));
            out.push(d);
        }
    }
    out
}

/// Ratchet metric counting `open` / `open(crate)` / `open(pub)` exec functions (`open_fns`).
#[metric]
pub fn open_fns(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures (n as Nat) <= q.all_items().view().len()
{
    let items = q.all_items();
    let mut count: u64 = 0u64;
    for i in 0usize..items.len()
        invariant (count as Nat) <= (i as Nat)
    {
        Steps::tick(1u64);
        if items[i].is_open_exec_fn() {
            count = count.saturating_add(1u64);
        }
    }
    count
}

/// Ratchet metric counting non-prelude unclosed `law` units (`unproved_laws`).
#[metric]
pub fn unproved_laws(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures n == q.leaves().unproved_law_count()
{
    Steps::tick(1u64);
    q.leaves().unproved_law_count()
}

/// Unit-wide lint emitting `DIAG_CODE_UNPROVED_LAW` for every non-prelude unclosed `law` unit
/// (a target with no theorem is red).
#[lint]
pub fn unproved_laws_lint(q: &Queries) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures diags.len() <= q.leaves().all_leaves().len()
{
    let mut out: Vec<Diag> = Vec::new();
    let leaves = q.leaves().all_leaves();
    for i in 0usize..leaves.len()
        invariant out.len() <= i
    {
        Steps::tick(1u64);
        let leaf = &leaves[i];
        if !leaf.is_prelude && leaf.is_law_unit && !leaf.is_closed() {
            let d = Diag::error(
                String::from_str(DIAG_CODE_UNPROVED_LAW),
                String::from_str("top-level `law` lacks a kernel-accepted theorem (unproved law leaf)"),
            )
            .with_span(leaf.span)
            .with_item(leaf.owner_item)
            .with_help(String::from_str(
                "complete the `law` proof and admit it through a fresh supervised checker so `unproved_laws == 0`",
            ));
            out.push(d);
        }
    }
    out
}

/// Ratchet metric counting known soundness hole regression fixtures under `tests/K_unsound`
/// (`known_unsound_cases`).
#[metric]
pub fn known_unsound_cases(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures n == q.tests().known_unsound_count()
{
    Steps::tick(1u64);
    q.tests().known_unsound_count()
}

/// Ratchet metric counting `//! MAIN_LAW: none <why>` waivers (`main_law_waivers`, target `0`).
#[metric]
pub fn main_law_waivers(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures n == q.tests().main_law_waiver_count()
{
    Steps::tick(1u64);
    q.tests().main_law_waiver_count()
}

/// Unit-wide lint flagging every `//! MAIN_LAW: none <why>` waiver in `TestOutcomeView`.
#[lint]
pub fn main_law_waivers_lint(q: &Queries) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures diags.len() <= q.tests().all_cases().len()
{
    let mut out: Vec<Diag> = Vec::new();
    let cases = q.tests().all_cases();
    for i in 0usize..cases.len()
        invariant out.len() <= i
    {
        Steps::tick(1u64);
        let c = &cases[i];
        if c.main_law.is_waived() {
            let mut msg = String::from_str("test carries a `main_law` waiver: ");
            msg.push_str(c.test_path.as_str());
            let d = Diag::warning(
                String::from_str(DIAG_CODE_MAIN_LAW_WAIVER),
                msg,
            )
            .with_help(String::from_str(
                "add a proved `pub law main_returns_run() ensures main() == N` theorem so `main_law_waivers == 0`",
            ));
            out.push(d);
        }
    }
    out
}

/// Ratchet metric counting `std` items rejected by code generation (`std_known_codegen_errors`,
/// starts at `0` in Tactile).
#[metric]
pub fn std_known_codegen_errors(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures n == q.objects().std_codegen_error_count()
{
    Steps::tick(1u64);
    q.objects().std_codegen_error_count()
}

/// Unit-wide lint emitting a diagnostic for every `std` item rejected by native code generation.
#[lint]
pub fn std_known_codegen_errors_lint(q: &Queries) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures diags.len() <= q.objects().std_codegen_errors().len()
{
    let mut out: Vec<Diag> = Vec::new();
    let errs = q.objects().std_codegen_errors();
    for i in 0usize..errs.len()
        invariant out.len() <= i
    {
        Steps::tick(1u64);
        let err = &errs[i];
        let mut msg = String::from_str("`std` item rejected by native codegen (");
        msg.push_str(err.symbol.as_str());
        msg.push_str("): ");
        msg.push_str(err.reason.as_str());
        let mut d = Diag::error(
            String::from_str(DIAG_CODE_STD_CODEGEN_ERROR),
            msg,
        )
        .with_help(String::from_str(
            "implement missing lowering/codegen support so `std_known_codegen_errors` stays 0",
        ));
        if let Option::Some(sp) = err.span {
            d = d.with_span(sp);
        }
        if let Option::Some(id) = err.item_id {
            d = d.with_item(id);
        }
        out.push(d);
    }
    out
}

/// Ratchet metric counting optimization passes dropped by `on_uncertified = "drop-pass"`
/// (`dropped_passes = 0` in `tl.toml` `[ratchets]`).
#[metric]
pub fn dropped_passes(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures n == q.certs().dropped_pass_count()
{
    Steps::tick(1u64);
    q.certs().dropped_pass_count()
}

/// Unit-wide lint surfacing every pass dropped under `on_uncertified = "drop-pass"`.
#[lint]
pub fn dropped_passes_lint(q: &Queries) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures diags.len() <= q.certs().dropped_passes().len()
{
    let mut out: Vec<Diag> = Vec::new();
    let dropped = q.certs().dropped_passes();
    for i in 0usize..dropped.len()
        invariant out.len() <= i
    {
        Steps::tick(1u64);
        let rec = &dropped[i];
        let d = Diag::warning(
            String::from_str(DIAG_CODE_PASS_DROPPED),
            rec.diag.message.clone(),
        )
        .with_help(String::from_str(
            "fix the pass witness or checker refusal so verified builds keep `dropped_passes = 0`",
        ));
        out.push(d);
    }
    out
}

/// Ratchet metric reporting the largest linked executable/library size in bytes (`binary_size_bytes`).
#[metric]
pub fn binary_size_bytes(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures n == q.objects().max_image_bytes()
{
    Steps::tick(1u64);
    q.objects().max_image_bytes()
}

/// Ratchet metric counting remaining undischarged runtime trapping check sites after proof
/// (`residual_check_sites`).
#[metric]
pub fn residual_check_sites(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures n == q.objects().residual_check_count()
{
    Steps::tick(1u64);
    q.objects().residual_check_count()
}

/// Unit-wide lint listing every undischarged runtime trapping check site in `ObjectView`.
#[lint]
pub fn residual_check_sites_lint(q: &Queries) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures diags.len() <= q.objects().residual_checks().len()
{
    let mut out: Vec<Diag> = Vec::new();
    let checks = q.objects().residual_checks();
    for i in 0usize..checks.len()
        invariant out.len() <= i
    {
        Steps::tick(1u64);
        let chk = &checks[i];
        if !chk.discharged_by_notrap {
            let mut d = Diag::warning(
                String::from_str(DIAG_CODE_RESIDUAL_CHECK),
                String::from_str("undischarged runtime trapping check site remains after proof"),
            )
            .with_help(String::from_str(
                "strengthen preconditions or loop invariants so `NoTrap` eliminates this runtime trap check",
            ));
            if let Option::Some(sp) = chk.span {
                d = d.with_span(sp);
            }
            if let Option::Some(id) = chk.item_id {
                d = d.with_item(id);
            }
            out.push(d);
        }
    }
    out
}

/// Ratchet metric reporting total lines in trusted `tcb/spec/` (`tcb_spec_lines`).
#[metric]
pub fn tcb_spec_lines(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures n == q.objects().tcb_spec_total_lines()
{
    Steps::tick(1u64);
    q.objects().tcb_spec_total_lines()
}

/// Ratchet metric reporting total lines in L1 `lang/` (`lang_crate_lines`).
#[metric]
pub fn lang_crate_lines(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures n == q.objects().lang_crate_total_lines()
{
    Steps::tick(1u64);
    q.objects().lang_crate_total_lines()
}

// ---- 4. Ergonomic & Soundness Policy Lints ----------------------------------------------------------

/// Per-item cached lint warning whenever a local declaration shadows a prelude name.
#[lint]
pub fn prelude_shadowing(q: &Queries, item: ItemId) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures diags.len() <= 1usize
{
    Steps::tick(1u64);
    let mut out: Vec<Diag> = Vec::new();
    if let Option::Some(it) = q.item(item) {
        if it.shadows_prelude {
            let d = Diag::warning(
                String::from_str(DIAG_CODE_PRELUDE_SHADOW),
                String::from_str("local declaration shadows an item from the `std` prelude"),
            )
            .with_span(it.span)
            .with_item(it.id)
            .with_help(String::from_str(
                "rename the local item or qualify references explicitly to avoid shadowing the prelude",
            ));
            out.push(d);
        }
    }
    out
}

/// Per-item cached lint forbidding unchecked trapping arithmetic inside `#[tactic] fn` bodies.
///
/// Tactics run under per-branch `Steps` sub-budget isolation in `door::Tactics::run`; unchecked
/// integer overflow/division traps abort the tactic slice instead of returning a structured
/// `TacFail` diagnostic. Recommends `checked_*` / `saturating_*` arithmetic or explicit `TacFail`.
#[lint]
pub fn tactic_unchecked_arith(q: &Queries, item: ItemId) -> (diags: Vec<Diag>)
    with Steps + Alloc + div + trap
    ensures diags.len() <= 1usize
{
    Steps::tick(1u64);
    let mut out: Vec<Diag> = Vec::new();
    if !q.attrs().is_tactic(item) {
        return out;
    }
    if let Option::Some(it) = q.item(item) {
        if let Option::Some(fv) = it.fn_view {
            if fv.has_trapping_arith_in_body {
                let d = Diag::warning(
                    String::from_str(DIAG_CODE_TACTIC_TRAPPING_ARITH),
                    String::from_str("unchecked trapping arithmetic inside `#[tactic] fn` body"),
                )
                .with_span(it.span)
                .with_item(it.id)
                .with_help(String::from_str(
                    "use `checked_*` / `saturating_*` arithmetic or return `Result::Err(TacFail::..)` on overflow",
                ));
                out.push(d);
            }
        }
    }
    out
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// Monotonic ratchet law: a ratchet passes iff `measured <= spec.max_allowed`, and strictly lower
/// measurements always emit `RatchetVerdict::Tighten`.
#[simp]
pub law evaluate_ratchet_monotonic(spec: &RatchetSpec, m1: u64, m2: u64)
    requires m1 <= m2 && evaluate_ratchet(spec, m2).passed()
    ensures evaluate_ratchet(spec, m1).passed()
    by crush([evaluate_ratchet, RatchetVerdict::passed]);

/// L0–L9 architectural layer ordering places `tcb < lang < pcb < tactics_api < std < door < machine
/// < compiler < tactics < tools`.
pub law workspace_layer_hierarchy_ordered()
    ensures workspace_crate_layer("tcb") == Option::Some(0u8)
        && workspace_crate_layer("lang") == Option::Some(1u8)
        && workspace_crate_layer("pcb") == Option::Some(2u8)
        && workspace_crate_layer("tactics_api") == Option::Some(3u8)
        && workspace_crate_layer("std") == Option::Some(4u8)
        && workspace_crate_layer("derive") == Option::Some(5u8)
        && workspace_crate_layer("door") == Option::Some(5u8)
        && workspace_crate_layer("machine") == Option::Some(6u8)
        && workspace_crate_layer("compiler") == Option::Some(7u8)
        && workspace_crate_layer("tactics") == Option::Some(8u8)
        && workspace_crate_layer("tools") == Option::Some(9u8)
    by crush([workspace_crate_layer]);

/// Confirming no `#[prim]` or `#[lang]` leaks are misclassified: `HirItemViewKind::Fn` with
/// `HirMode::Exec` and `OpenScope::Closed` is never flagged by `HirItemView::is_open_exec_fn`.
#[simp]
pub law closed_fn_not_open_exec(it: &HirItemView)
    requires it.open_scope == OpenScope::Closed
    ensures !it.is_open_exec_fn()
    by crush([HirItemView::is_open_exec_fn]);
