//! Pre-proving `--check` 8-gate verification orchestrator (`compiler/front/check8.tl`).
//!
//! Implements all eight pre-proving `--check` verifications specified:
//! 1. **Annotation equivalence:** bounded `Proof[P]` annotation check (`Accept` / `Reject` / `Defer`).
//! 2. **Bidirectional tactic goals:** `by` head resolution (scope + `[proof] tactics`), `#[tactic]`
//!    signature/effect-row validation, and goal typing.
//! 3. **`calc` single-rewrite steps:** `Trans` composition and unique closing-instance matching.
//! 4. **Decidability:** `bool` vs `Prop` separation, decidable splits, finite bounded quantifiers.
//! 5. **Totality, partiality & `spec_wf`:** `div`, `trap`, `#[no_trap]`, `returns`, `ok_if`,
//!    `exits`, clause order, trait-impl `requires` refusal, and left-to-right `spec_wf` obligations.
//! 6. **Induction principles:** arm names, binder counts, and recursive-call decrease.
//! 7. **Visibility & opacity:** `open(..)` bounds, bare `open ghost fn` refusal, closed-body
//!    unfolding vs `law`-only `f::body`, and extended private-in-public contract/body visibility.
//! 8. **Leaves:** complete `--leaves` enumeration without running any prover.
//!
//! Failing steps are reported and assumed so a single `--check` run reports all failures
//! (17 D-7(b)).

use crate::effects::{
    EffectsReport, check_crate_effects, item_has_no_trap_pin, verify_no_trap_call_cone,
};
use crate::hir::{
    BuiltinAttrKind, ClauseKind, EffectAtom, FrontDiagCode, HirArena, HirAttrKind, HirByArg,
    HirByStep, HirClauseId, HirExprId, HirExprKind, HirItemId, HirItemKind, HirMode, HirModId,
    HirQuantBinder, HirStmtKind, HirTyId, HirType, OpenScope, Visibility, make_front_diag,
};
use crate::modes::{ModesReport, check_crate_modes};
use crate::proof_types::{
    BidirectionalGoal, CalcMatchOutcome, InductionCheckResult, LeafEntry, LeafKind, LeavesReport,
    MAX_PROOF_LET_UNFOLD_DEPTH, ProofEqOutcome, TacticGoalCheck, check_by_step_bidirectional,
    check_calc_chain, check_induction_expr, check_proof_annotation_eq, enumerate_leaves,
    leaves_counts_consistent, leaves_have_no_hash_ordinals, make_leaf_ob_label,
};
use crate::spec_wf::{SpecWfReport, check_crate_spec_wf};
use door::types::{DiagSeverity, ObKind, SourceSpan};
use ir::pass::Diag;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Int, Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::Steps;
use tactics_api::attrs::simp;
use term::names::{Name, NameComponent};

// ---- Gate Identifiers, Config, and Per-Gate Results -------------------------------------------------

/// Canonical identifier for each of the 8 pre-proving `--check` gates.
pub enum Check8Gate {
    /// Gate 1: bounded `Proof[P]` annotation equivalence (`Accept`/`Reject`/`Defer`).
    AnnotationEquiv,
    /// Gate 2: bidirectional tactic goal typing (`by` heads and arguments).
    TacticGoals,
    /// Gate 3: single-rewrite `calc` step verification.
    CalcSteps,
    /// Gate 4: decidability of splits and `bool` specifications.
    Decidability,
    /// Gate 5: totality, partiality (`div`/`trap`/`returns`/`ok_if`/`exits`), and `spec_wf`.
    TotalityAndSpecWf,
    /// Gate 6: induction cases against named/generated principles.
    InductionPrinciples,
    /// Gate 7: `open(..)` scope bounds, `f::body`, and private-in-public contract visibility.
    VisibilityAndOpacity,
    /// Gate 8: `--leaves` enumeration without proving.
    CollectLeaves,
}

impl Check8Gate {
    /// 1-based gate number (`1..=8`).
    pub open(pub) fn number(self) -> (n: u8)
        ensures 1u8 <= n && n <= 8u8
    {
        match self {
            Check8Gate::AnnotationEquiv => 1u8,
            Check8Gate::TacticGoals => 2u8,
            Check8Gate::CalcSteps => 3u8,
            Check8Gate::Decidability => 4u8,
            Check8Gate::TotalityAndSpecWf => 5u8,
            Check8Gate::InductionPrinciples => 6u8,
            Check8Gate::VisibilityAndOpacity => 7u8,
            Check8Gate::CollectLeaves => 8u8,
        }
    }
}

impl Copy for Check8Gate {
    open(pub) fn copy(&self) -> (r: Check8Gate) ensures r == *self {
        match self {
            Check8Gate::AnnotationEquiv => Check8Gate::AnnotationEquiv,
            Check8Gate::TacticGoals => Check8Gate::TacticGoals,
            Check8Gate::CalcSteps => Check8Gate::CalcSteps,
            Check8Gate::Decidability => Check8Gate::Decidability,
            Check8Gate::TotalityAndSpecWf => Check8Gate::TotalityAndSpecWf,
            Check8Gate::InductionPrinciples => Check8Gate::InductionPrinciples,
            Check8Gate::VisibilityAndOpacity => Check8Gate::VisibilityAndOpacity,
            Check8Gate::CollectLeaves => Check8Gate::CollectLeaves,
        }
    }
}
impl Clone for Check8Gate { open(pub) fn clone(&self) -> (c: Check8Gate) ensures c == *self { self.copy() } }
impl Eq for Check8Gate {
    open(pub) fn eq(&self, other: &Check8Gate) -> (b: bool) ensures b <==> (*self == *other) {
        self.copy().number() == other.copy().number()
    }
    law eq_spec(a, b) by crush([Check8Gate::eq, Check8Gate::number]);
}

/// Summary of running one of the 8 `--check` gates.
pub struct GateSummary {
    pub gate: Check8Gate,
    pub errors: usize,
    pub warnings: usize,
    /// Number of failing steps assumed so subsequent checks could still run.
    pub assumed_failures: usize,
}

impl Copy for GateSummary {
    open(pub) fn copy(&self) -> (r: GateSummary) ensures r == *self {
        GateSummary {
            gate: self.gate,
            errors: self.errors,
            warnings: self.warnings,
            assumed_failures: self.assumed_failures,
        }
    }
}
impl Clone for GateSummary { open(pub) fn clone(&self) -> (c: GateSummary) ensures c == *self { self.copy() } }

/// Configuration for `run_check8`.
pub struct Check8Config {
    /// True when `[proof] tactics` interfaces are loaded (false during bottom-up `std` check before tactics exist).
    pub resolve_proof_tactics: bool,
    /// True when a failing step is assumed to continue collecting all diagnostics (default `true`, 17 D-7(b)).
    pub assume_on_failure: bool,
    /// True when checking `tl/std` (skips prelude law leaves when requested by `--leaves`).
    pub skip_prelude_leaves: bool,
}

impl Copy for Check8Config {
    open(pub) fn copy(&self) -> (r: Check8Config) ensures r == *self {
        Check8Config {
            resolve_proof_tactics: self.resolve_proof_tactics,
            assume_on_failure: self.assume_on_failure,
            skip_prelude_leaves: self.skip_prelude_leaves,
        }
    }
}
impl Clone for Check8Config { open(pub) fn clone(&self) -> (c: Check8Config) ensures c == *self { self.copy() } }

impl Check8Config {
    /// Default configuration for standard `--check` / `--leaves` invocations.
    pub open(pub) fn standard() -> (cfg: Check8Config)
        ensures cfg.resolve_proof_tactics && cfg.assume_on_failure && cfg.skip_prelude_leaves
    {
        Check8Config {
            resolve_proof_tactics: true,
            assume_on_failure: true,
            skip_prelude_leaves: true,
        }
    }
}

// ---- Pure Decision Predicates for Gates 4, 5, and 7 -------------------------------------------------

/// Gate 4 decidability rule: may a `match`/`if` branch split on an expression of type `(is_bool, has_decidable)`?
pub open(pub) fn split_condition_is_decidable(is_bool: bool, has_decidable_inst: bool) -> (ok: bool)
    ensures ok <==> (is_bool || has_decidable_inst)
{
    is_bool || has_decidable_inst
}

/// Gate 5 `returns` result-type rule: `e returns v` is `Prop` iff the callee
/// carries `div`, and `bool` when the callee is `trap`-only (or total).
pub open(pub) fn returns_expr_is_prop(callee_has_div: bool) -> (is_prop: bool)
    ensures is_prop == callee_has_div
{
    callee_has_div
}

/// Gate 5 `div`-call guard: a `div` function may enter a specification or law
/// statement ONLY as the direct callee of `e returns v`.
pub open(pub) fn div_call_allowed_in_spec(callee_has_div: bool, directly_under_returns: bool) -> (ok: bool)
    ensures ok <==> (!callee_has_div || directly_under_returns)
{
    !callee_has_div || directly_under_returns
}

/// Gate 5 clause ordering check (the syntax rules `error[clause-order]`): `prev` may precede `next`
/// iff `prev.sig_order_rank() <= next.sig_order_rank()`.
pub open(pub) fn clause_order_valid(prev: ClauseKind, next: ClauseKind) -> (ok: bool)
    ensures ok <==> (prev.sig_order_rank() <= next.sig_order_rank())
{
    prev.sig_order_rank() <= next.sig_order_rank()
}

/// Gate 7 `open(..)` declaration check:
/// - Local items and laws may never carry `open(..)`;
/// - Bare `open` on a `ghost fn` is refused (`had_bare_open_on_ghost == true`);
/// - `open_scope` must be bounded by `effective_vis` (item `vis`, or `min(vis(Trait), vis(Self))`
///   for trait `impl` members).
pub open(pub) fn open_modifier_valid(
    is_local: bool,
    is_law: bool,
    had_bare_open_on_ghost: bool,
    open_scope: OpenScope,
    effective_vis: Visibility,
) -> (ok: bool)
    ensures ok <==> (
        !had_bare_open_on_ghost
            && (!(is_local || is_law) || open_scope == OpenScope::Closed)
            && open_scope.bounded_by(effective_vis)
    )
{
    if had_bare_open_on_ghost {
        return false;
    }
    if (is_local || is_law) && open_scope != OpenScope::Closed {
        return false;
    }
    open_scope.bounded_by(effective_vis)
}

/// Gate 7 body-unfolding permission:
/// - Plain hint `f` or `f::eq` succeeds iff `callee_open` reaches the caller's scope (`same_mod`, `same_crate`);
/// - `f::body` is legal ONLY inside a `law` (never a `fn` contract) and marks that law body-dependent.
pub open(pub) fn body_unfold_allowed(
    callee_open: OpenScope,
    same_mod: bool,
    same_crate: bool,
    is_body_hint: bool,
    caller_is_law: bool,
) -> (ok: bool)
    ensures (is_body_hint && !caller_is_law) ==> !ok
{
    if is_body_hint {
        caller_is_law
    } else {
        match callee_open {
            OpenScope::Closed => false,
            OpenScope::Module => same_mod,
            OpenScope::Crate => same_crate,
            OpenScope::Pub => true,
        }
    }
}

/// Gate 7 extended private-in-public check: an item with visibility `ref_vis`
/// may be named inside a contract, law statement, or `open` body reaching visibility `reached_vis`
/// iff `ref_vis.rank() >= reached_vis.rank()` (or `is_pub_ghost_abstraction`).
pub open(pub) fn contract_ref_visibility_ok(
    ref_vis: Visibility,
    reached_vis: Visibility,
    is_pub_ghost_abstraction: bool,
) -> (ok: bool)
    ensures ok <==> (ref_vis.rank() >= reached_vis.rank() || is_pub_ghost_abstraction)
{
    ref_vis.rank() >= reached_vis.rank() || is_pub_ghost_abstraction
}

// ---- Internal Helpers for Gates 1–8 -----------------------------------------------------------------

/// Returns true iff `name`'s last segment matches `seg`.
fn check8_name_tail_eq(name: &Name, seg: &str) -> bool {
    let cs = name.components();
    if cs.len() == 0usize {
        return false;
    }
    match &cs[cs.len() - 1usize] {
        NameComponent::Str(s) => s.as_str() == seg,
        NameComponent::Num(_) => false,
    }
}

/// Returns true iff item `item_id` carries built-in attribute `kind` (optionally matching `key_filter`).
fn item_has_builtin_attr(
    hir: &HirArena,
    item_id: HirItemId,
    target_kind: BuiltinAttrKind,
    key_filter: Option<&str>,
) -> bool {
    if (item_id.index() as usize) >= hir.items.len() {
        return false;
    }
    let it = hir.item(item_id);
    for i in 0usize..it.attrs.len() {
        let aid = it.attrs[i];
        if (aid.index() as usize) < hir.attrs.len() {
            match &hir.attr(aid).kind {
                HirAttrKind::Builtin { kind, key, .. } => {
                    if *kind == target_kind {
                        match key_filter {
                            Option::None => return true,
                            Option::Some(want) => match key {
                                Option::Some(found_key) => {
                                    if found_key.as_str() == want {
                                        return true;
                                    }
                                }
                                Option::None => {}
                            },
                        }
                    }
                }
                _ => {}
            }
        }
    }
    false
}

/// Looks up the `HirItemId` tagged with `#[lang(key)]` in `hir`, if present.
fn find_lang_item(hir: &HirArena, key: &str) -> Option<HirItemId> {
    for i in 0usize..hir.items.len() {
        let id = hir.items[i].id;
        if item_has_builtin_attr(hir, id, BuiltinAttrKind::Lang, Option::Some(key)) {
            return Option::Some(id);
        }
    }
    Option::None
}

/// Validates every `#[tactic]` item in `hir` against `door`'s `#[lang]` keys via `check_tactic_fn_sig`.
fn validate_all_tactic_items(hir: &HirArena) -> usize with Diag + Alloc + Steps {
    let goal_key = find_lang_item(hir, "goal");
    let tac_result_key = find_lang_item(hir, "tac_result");
    let prover_key = find_lang_item(hir, "prover");
    let mut errors = 0usize;

    for i in 0usize..hir.items.len() {
        Steps::tick(1u64);
        let it = &hir.items[i];
        if !item_has_builtin_attr(hir, it.id, BuiltinAttrKind::Tactic, Option::None) {
            continue;
        }
        let mut is_exec_fn = false;
        let mut first_param_is_goal_ref = false;
        let mut ret_is_tac_result = false;
        let mut row_within_prover = true;
        let mut row_has_world_or_diag = false;

        match &it.kind {
            HirItemKind::Fn { mode, params, ret_ty, row, .. } => {
                is_exec_fn = *mode == HirMode::Exec;
                if params.len() >= 1usize {
                    let pid = params[0usize];
                    if (pid.index() as usize) < hir.locals.len() {
                        match hir.get_ty(hir.local(pid).ty) {
                            Option::Some(HirType::Ref { inner, .. }) => {
                                first_param_is_goal_ref = match (goal_key, hir.get_ty(*inner)) {
                                    (Option::Some(gk), Option::Some(HirType::Adt { item, .. })) => item.eq(&gk),
                                    (Option::None, Option::Some(HirType::Adt { item, .. })) => {
                                        (item.index() as usize) < hir.items.len()
                                            && check8_name_tail_eq(&hir.item(*item).name, "Goal")
                                    }
                                    _ => false,
                                };
                            }
                            _ => {}
                        }
                    }
                }
                ret_is_tac_result = match (tac_result_key, hir.get_ty(*ret_ty)) {
                    (Option::Some(rk), Option::Some(HirType::Adt { item, .. })) => item.eq(&rk),
                    (Option::None, Option::Some(HirType::Adt { item, .. })) => {
                        (item.index() as usize) < hir.items.len()
                            && check8_name_tail_eq(&hir.item(*item).name, "TacResult")
                    }
                    _ => false,
                };
                if (row.index() as usize) < hir.rows.len() {
                    let hr = hir.row(*row);
                    for ai in 0usize..hr.atoms.len() {
                        match &hr.atoms[ai] {
                            EffectAtom::Named { effect_id, .. } => {
                                if (effect_id.index() as usize) < hir.items.len() {
                                    let ename = &hir.item(*effect_id).name;
                                    if check8_name_tail_eq(ename, "World") || check8_name_tail_eq(ename, "Diag") {
                                        row_has_world_or_diag = true;
                                    } else {
                                        let is_prover_eff = match prover_key {
                                            Option::Some(pk) => effect_id.eq(&pk),
                                            Option::None => false,
                                        };
                                        if !is_prover_eff
                                            && !check8_name_tail_eq(ename, "Prover")
                                            && !check8_name_tail_eq(ename, "Alloc")
                                            && !check8_name_tail_eq(ename, "Steps")
                                            && !check8_name_tail_eq(ename, "Fresh")
                                            && !check8_name_tail_eq(ename, "Trace")
                                            && !check8_name_tail_eq(ename, "Door")
                                        {
                                            row_within_prover = false;
                                        }
                                    }
                                }
                            }
                            EffectAtom::Div | EffectAtom::Trap => {}
                            _ => {
                                row_within_prover = false;
                            }
                        }
                    }
                }
            }
            _ => {}
        }

        match check_tactic_fn_sig(
            is_exec_fn,
            first_param_is_goal_ref,
            ret_is_tac_result,
            row_within_prover,
            row_has_world_or_diag,
        ) {
            Option::None => {}
            Option::Some(TacticSigErr::NotExecFn) => {
                Diag::report(make_front_diag(
                    FrontDiagCode::SpecWfFailed,
                    DiagSeverity::Error,
                    "`#[tactic]` may only be attached to an executable `fn`",
                    it.span.copy(),
                    Option::Some("declare the tactic as `pub fn name(g: &Goal, ..) -> TacResult with Prover`"),
                ));
                errors += 1usize;
            }
            Option::Some(TacticSigErr::FirstParamNotGoalRef) => {
                Diag::report(make_front_diag(
                    FrontDiagCode::SpecWfFailed,
                    DiagSeverity::Error,
                    "`#[tactic] fn` first parameter must be `&Goal` (`#[lang(\"goal\")]`)",
                    it.span.copy(),
                    Option::Some("add `g: &Goal` as the first parameter"),
                ));
                errors += 1usize;
            }
            Option::Some(TacticSigErr::ReturnTypeNotTacResult) => {
                Diag::report(make_front_diag(
                    FrontDiagCode::SpecWfFailed,
                    DiagSeverity::Error,
                    "`#[tactic] fn` must return `TacResult` (`#[lang(\"tac_result\")]`)",
                    it.span.copy(),
                    Option::Some("change the return type to `TacResult`"),
                ));
                errors += 1usize;
            }
            Option::Some(TacticSigErr::EffectRowExceedsProver) => {
                Diag::report(make_front_diag(
                    FrontDiagCode::RowOutgrowsBoundary,
                    DiagSeverity::Error,
                    "`#[tactic] fn` effect row must stay within `Prover` and may never include `World` or `Diag`",
                    it.span.copy(),
                    Option::Some("restrict the tactic's effect row to `with Prover`"),
                ));
                errors += 1usize;
            }
        }
    }
    errors
}

/// Scans an expression inside `owner` for `ByExpr` and `Assert` `by_step`s and checks them bidirectionally.
fn gate2_scan_expr(
    hir: &HirArena,
    owner: HirItemId,
    in_law: bool,
    expr_id: HirExprId,
    cfg: &Check8Config,
    errors: &mut usize,
    assumed: &mut usize,
    limit: u32,
) with Diag + Alloc + Steps
    requires (owner.index() as usize) < hir.items.len()
    decreases limit
{
    Steps::tick(1u64);
    if limit == 0u32 || (expr_id.index() as usize) >= hir.exprs.len() {
        return;
    }
    let next = limit - 1u32;
    match &hir.expr(expr_id).kind {
        HirExprKind::ByExpr(step) => {
            let goal = BidirectionalGoal {
                target_prop: expr_id,
                hypotheses: Vec::new(),
                owner_item: owner,
            };
            let res = check_by_step_bidirectional(hir, step, &goal, in_law);
            if !res.ok {
                *errors += 1usize;
                if cfg.assume_on_failure {
                    *assumed += 1usize;
                }
            }
        }
        HirExprKind::Block { stmts, tail } => {
            for si in 0usize..stmts.len() {
                let sid = stmts[si];
                if (sid.index() as usize) < hir.stmts.len() {
                    match &hir.stmt(sid).kind {
                        HirStmtKind::Assert { prop, by_step: Option::Some(step), .. } => {
                            let goal = BidirectionalGoal {
                                target_prop: *prop,
                                hypotheses: Vec::new(),
                                owner_item: owner,
                            };
                            let res = check_by_step_bidirectional(hir, step, &goal, in_law);
                            if !res.ok {
                                *errors += 1usize;
                                if cfg.assume_on_failure {
                                    *assumed += 1usize;
                                }
                            }
                        }
                        HirStmtKind::Let { init, else_block, .. } => {
                            gate2_scan_expr(hir, owner, in_law, *init, cfg, errors, assumed, next);
                            match else_block {
                                Option::Some(eb) => gate2_scan_expr(hir, owner, in_law, *eb, cfg, errors, assumed, next),
                                Option::None => {}
                            }
                        }
                        HirStmtKind::Expr { expr: e, .. }
                        | HirStmtKind::GhostStmt(e)
                        | HirStmtKind::Defer(e) => {
                            gate2_scan_expr(hir, owner, in_law, *e, cfg, errors, assumed, next);
                        }
                        _ => {}
                    }
                }
            }
            match tail {
                Option::Some(t) => gate2_scan_expr(hir, owner, in_law, *t, cfg, errors, assumed, next),
                Option::None => {}
            }
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            gate2_scan_expr(hir, owner, in_law, *cond, cfg, errors, assumed, next);
            gate2_scan_expr(hir, owner, in_law, *then_branch, cfg, errors, assumed, next);
            match else_branch {
                Option::Some(eb) => gate2_scan_expr(hir, owner, in_law, *eb, cfg, errors, assumed, next),
                Option::None => {}
            }
        }
        HirExprKind::Match { scrutinee, arms } => {
            gate2_scan_expr(hir, owner, in_law, *scrutinee, cfg, errors, assumed, next);
            for ai in 0usize..arms.len() {
                gate2_scan_expr(hir, owner, in_law, arms[ai].body, cfg, errors, assumed, next);
            }
        }
        HirExprKind::Loop { body, .. }
        | HirExprKind::While { body, .. }
        | HirExprKind::For { body, .. }
        | HirExprKind::GhostBlock(body) => {
            gate2_scan_expr(hir, owner, in_law, *body, cfg, errors, assumed, next);
        }
        HirExprKind::Handle { scrutinee, arms, .. } => {
            gate2_scan_expr(hir, owner, in_law, *scrutinee, cfg, errors, assumed, next);
            for ai in 0usize..arms.len() {
                gate2_scan_expr(hir, owner, in_law, arms[ai].body, cfg, errors, assumed, next);
            }
        }
        HirExprKind::Induction { arms, .. } => {
            for ai in 0usize..arms.len() {
                gate2_scan_expr(hir, owner, in_law, arms[ai].body, cfg, errors, assumed, next);
            }
        }
        _ => {}
    }
}

/// Checks for illegal `div` calls inside specification expressions not directly under `returns`.
fn gate5_check_div_in_spec_expr(
    hir: &HirArena,
    effects: &EffectsReport,
    expr_id: HirExprId,
    directly_under_returns: bool,
    limit: u32,
) -> usize with Diag + Alloc + Steps
    decreases limit
{
    Steps::tick(1u64);
    if limit == 0u32 || (expr_id.index() as usize) >= hir.exprs.len() {
        return 0usize;
    }
    let next = limit - 1u32;
    let expr = hir.expr(expr_id);
    match &expr.kind {
        HirExprKind::Returns { call, expected, is_prop } => {
            let mut errs = 0usize;
            if (call.index() as usize) < hir.exprs.len() {
                match &hir.expr(*call).kind {
                    HirExprKind::Call { callee, args, .. } => {
                        let cidx = callee.index() as usize;
                        let callee_has_div = cidx < effects.item_rows.len() && effects.item_rows[cidx].has_div();
                        if returns_expr_is_prop(callee_has_div) != *is_prop {
                            Diag::report(make_front_diag(
                                FrontDiagCode::DivCallWithoutReturns,
                                DiagSeverity::Error,
                                "`e returns v` must have type `Prop` for `div` callees and `bool` for `trap`-only/total callees",
                                expr.span.copy(),
                                Option::Some("match the `returns` expression type to the callee's `div` effect"),
                            ));
                            errs += 1usize;
                        }
                        for ai in 0usize..args.len() {
                            let (ae, _) = args[ai];
                            errs += gate5_check_div_in_spec_expr(hir, effects, ae, false, next);
                        }
                    }
                    _ => {
                        errs += gate5_check_div_in_spec_expr(hir, effects, *call, true, next);
                    }
                }
            }
            errs + gate5_check_div_in_spec_expr(hir, effects, *expected, false, next)
        }
        HirExprKind::Call { callee, args, .. } => {
            let mut errs = 0usize;
            let cidx = callee.index() as usize;
            let callee_has_div = cidx < effects.item_rows.len() && effects.item_rows[cidx].has_div();
            if !div_call_allowed_in_spec(callee_has_div, directly_under_returns) {
                Diag::report(make_front_diag(
                    FrontDiagCode::DivCallWithoutReturns,
                    DiagSeverity::Error,
                    "a `div` function cannot be called directly in a specification without `returns`",
                    expr.span.copy(),
                    Option::Some("write `f(args) returns v` to state a partial-correctness fact"),
                ));
                errs += 1usize;
            }
            for ai in 0usize..args.len() {
                let (ae, _) = args[ai];
                errs += gate5_check_div_in_spec_expr(hir, effects, ae, false, next);
            }
            errs
        }
        HirExprKind::Binary { lhs, rhs, .. } => {
            gate5_check_div_in_spec_expr(hir, effects, *lhs, false, next)
                + gate5_check_div_in_spec_expr(hir, effects, *rhs, false, next)
        }
        HirExprKind::Unary { operand, .. }
        | HirExprKind::Cast { expr: operand, .. }
        | HirExprKind::Field { base: operand, .. }
        | HirExprKind::GhostBlock(operand) => {
            gate5_check_div_in_spec_expr(hir, effects, *operand, false, next)
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            let mut errs = gate5_check_div_in_spec_expr(hir, effects, *cond, false, next)
                + gate5_check_div_in_spec_expr(hir, effects, *then_branch, false, next);
            match else_branch {
                Option::Some(eb) => { errs += gate5_check_div_in_spec_expr(hir, effects, *eb, false, next); }
                Option::None => {}
            }
            errs
        }
        HirExprKind::Quant { body, .. } => gate5_check_div_in_spec_expr(hir, effects, *body, false, next),
        _ => 0usize,
    }
}

/// Scans an expression inside `owner` for `Induction` expressions and validates each one.
fn gate6_scan_expr(
    hir: &HirArena,
    owner: HirItemId,
    expr_id: HirExprId,
    cfg: &Check8Config,
    errors: &mut usize,
    assumed: &mut usize,
    limit: u32,
) with Diag + Alloc + Steps
    decreases limit
{
    Steps::tick(1u64);
    if limit == 0u32 || (expr_id.index() as usize) >= hir.exprs.len() {
        return;
    }
    let next = limit - 1u32;
    match &hir.expr(expr_id).kind {
        HirExprKind::Induction { arms, .. } => {
            let goal = BidirectionalGoal {
                target_prop: expr_id,
                hypotheses: Vec::new(),
                owner_item: owner,
            };
            let res = check_induction_expr(hir, expr_id, &goal);
            if !res.ok {
                *errors += 1usize;
                if cfg.assume_on_failure {
                    *assumed += 1usize;
                }
            }
            for ai in 0usize..arms.len() {
                gate6_scan_expr(hir, owner, arms[ai].body, cfg, errors, assumed, next);
            }
        }
        HirExprKind::Block { stmts, tail } => {
            for si in 0usize..stmts.len() {
                let sid = stmts[si];
                if (sid.index() as usize) < hir.stmts.len() {
                    match &hir.stmt(sid).kind {
                        HirStmtKind::Let { init, else_block, .. } => {
                            gate6_scan_expr(hir, owner, *init, cfg, errors, assumed, next);
                            match else_block {
                                Option::Some(eb) => gate6_scan_expr(hir, owner, *eb, cfg, errors, assumed, next),
                                Option::None => {}
                            }
                        }
                        HirStmtKind::Expr { expr: e, .. }
                        | HirStmtKind::GhostStmt(e)
                        | HirStmtKind::Defer(e) => {
                            gate6_scan_expr(hir, owner, *e, cfg, errors, assumed, next);
                        }
                        HirStmtKind::Assert { by_step: Option::Some(HirByStep::ProofExpr(pe)), .. } => {
                            gate6_scan_expr(hir, owner, *pe, cfg, errors, assumed, next);
                        }
                        _ => {}
                    }
                }
            }
            match tail {
                Option::Some(t) => gate6_scan_expr(hir, owner, *t, cfg, errors, assumed, next),
                Option::None => {}
            }
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            gate6_scan_expr(hir, owner, *cond, cfg, errors, assumed, next);
            gate6_scan_expr(hir, owner, *then_branch, cfg, errors, assumed, next);
            match else_branch {
                Option::Some(eb) => gate6_scan_expr(hir, owner, *eb, cfg, errors, assumed, next),
                Option::None => {}
            }
        }
        HirExprKind::Match { scrutinee, arms } => {
            gate6_scan_expr(hir, owner, *scrutinee, cfg, errors, assumed, next);
            for ai in 0usize..arms.len() {
                gate6_scan_expr(hir, owner, arms[ai].body, cfg, errors, assumed, next);
            }
        }
        HirExprKind::GhostBlock(inner) => {
            gate6_scan_expr(hir, owner, *inner, cfg, errors, assumed, next);
        }
        _ => {}
    }
}

/// Scans an expression inside a contract or `open` body for private-in-public references.
fn gate7_check_expr_visibility(
    hir: &HirArena,
    reached_vis: Visibility,
    expr_id: HirExprId,
    limit: u32,
) -> usize with Diag + Alloc + Steps
    decreases limit
{
    Steps::tick(1u64);
    if limit == 0u32 || (expr_id.index() as usize) >= hir.exprs.len() {
        return 0usize;
    }
    let next = limit - 1u32;
    let expr = hir.expr(expr_id);
    match &expr.kind {
        HirExprKind::ItemRef { item, .. } => {
            if (item.index() as usize) < hir.items.len() {
                let target = hir.item(*item);
                let is_pub_ghost_abs = target.vis == Visibility::Pub && match &target.kind {
                    HirItemKind::Fn { mode: HirMode::Ghost, .. } => true,
                    _ => false,
                };
                if !contract_ref_visibility_ok(target.vis, reached_vis, is_pub_ghost_abs) {
                    Diag::report(make_front_diag(
                        FrontDiagCode::PrivateInPublic,
                        DiagSeverity::Error,
                        "private item referenced in a wider-visibility contract, law, or `open` body",
                        expr.span.copy(),
                        Option::Some("widen the referenced item's visibility or expose a `pub ghost fn` abstraction"),
                    ));
                    1usize
                } else {
                    0usize
                }
            } else {
                0usize
            }
        }
        HirExprKind::Call { callee, args, .. } => {
            let mut errs = 0usize;
            if (callee.index() as usize) < hir.items.len() {
                let target = hir.item(*callee);
                let is_pub_ghost_abs = target.vis == Visibility::Pub && match &target.kind {
                    HirItemKind::Fn { mode: HirMode::Ghost, .. } => true,
                    _ => false,
                };
                if !contract_ref_visibility_ok(target.vis, reached_vis, is_pub_ghost_abs) {
                    Diag::report(make_front_diag(
                        FrontDiagCode::PrivateInPublic,
                        DiagSeverity::Error,
                        "private function called inside a wider-visibility contract, law, or `open` body",
                        expr.span.copy(),
                        Option::Some("expose a `pub ghost fn` abstraction or widen the callee's visibility"),
                    ));
                    errs += 1usize;
                }
            }
            for ai in 0usize..args.len() {
                let (ae, _) = args[ai];
                errs += gate7_check_expr_visibility(hir, reached_vis, ae, next);
            }
            errs
        }
        HirExprKind::Binary { lhs, rhs, .. } => {
            gate7_check_expr_visibility(hir, reached_vis, *lhs, next)
                + gate7_check_expr_visibility(hir, reached_vis, *rhs, next)
        }
        HirExprKind::Unary { operand, .. }
        | HirExprKind::Cast { expr: operand, .. }
        | HirExprKind::Field { base: operand, .. }
        | HirExprKind::GhostBlock(operand) => {
            gate7_check_expr_visibility(hir, reached_vis, *operand, next)
        }
        HirExprKind::Block { stmts, tail } => {
            let mut errs = 0usize;
            for si in 0usize..stmts.len() {
                let sid = stmts[si];
                if (sid.index() as usize) < hir.stmts.len() {
                    match &hir.stmt(sid).kind {
                        HirStmtKind::Let { init, .. } => {
                            errs += gate7_check_expr_visibility(hir, reached_vis, *init, next);
                        }
                        HirStmtKind::Expr { expr: e, .. } | HirStmtKind::GhostStmt(e) => {
                            errs += gate7_check_expr_visibility(hir, reached_vis, *e, next);
                        }
                        HirStmtKind::Assert { prop, .. } => {
                            errs += gate7_check_expr_visibility(hir, reached_vis, *prop, next);
                        }
                        _ => {}
                    }
                }
            }
            match tail {
                Option::Some(t) => errs + gate7_check_expr_visibility(hir, reached_vis, *t, next),
                Option::None => errs,
            }
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            let mut errs = gate7_check_expr_visibility(hir, reached_vis, *cond, next)
                + gate7_check_expr_visibility(hir, reached_vis, *then_branch, next);
            match else_branch {
                Option::Some(eb) => { errs += gate7_check_expr_visibility(hir, reached_vis, *eb, next); }
                Option::None => {}
            }
            errs
        }
        HirExprKind::Quant { body, .. } => gate7_check_expr_visibility(hir, reached_vis, *body, next),
        _ => 0usize,
    }
}

/// Checks unfolding hints (`f`, `f::eq`, `f::body`) inside a `HirByStep`, collecting legal `f::body` targets.
fn gate7_check_by_step_unfolds(
    hir: &HirArena,
    caller_mod: HirModId,
    caller_is_law: bool,
    step: &HirByStep,
    body_deps: &mut Vec<HirItemId>,
    limit: u32,
) -> usize with Diag + Alloc + Steps
    decreases limit
{
    Steps::tick(1u64);
    if limit == 0u32 {
        return 0usize;
    }
    let next = limit - 1u32;
    let mut errs = 0usize;
    match step {
        HirByStep::TacticCall { args, .. } => {
            for ai in 0usize..args.len() {
                match &args[ai] {
                    HirByArg::HintArg { is_body_hint, target_item, span, .. } => {
                        match target_item {
                            Option::Some(tid) => {
                                if (tid.index() as usize) < hir.items.len() {
                                    let target = hir.item(*tid);
                                    let callee_open = match &target.kind {
                                        HirItemKind::Fn { open_scope, .. } => *open_scope,
                                        _ => OpenScope::Pub,
                                    };
                                    let same_mod = target.parent_mod == caller_mod;
                                    let same_crate = true;
                                    if !body_unfold_allowed(
                                        callee_open,
                                        same_mod,
                                        same_crate,
                                        *is_body_hint,
                                        caller_is_law,
                                    ) {
                                        Diag::report(make_front_diag(
                                            FrontDiagCode::ClosedBodyUnfold,
                                            DiagSeverity::Error,
                                            if *is_body_hint {
                                                "`f::body` unfolding hint is legal only inside a `law` (never a `fn` contract)"
                                            } else {
                                                "cannot unfold closed or out-of-scope function body with plain hint"
                                            },
                                            span.copy(),
                                            Option::Some(if *is_body_hint {
                                                "prove a helper `law` using `f::body` or mark `f` `open`"
                                            } else {
                                                "use `f::body` inside a `law` or widen `f`'s `open(..)` scope"
                                            }),
                                        ));
                                        errs += 1usize;
                                    } else if *is_body_hint {
                                        body_deps.push(*tid);
                                    }
                                }
                            }
                            Option::None => {}
                        }
                    }
                    HirByArg::TacArg(inner) => {
                        errs += gate7_check_by_step_unfolds(hir, caller_mod, caller_is_law, inner, body_deps, next);
                    }
                    _ => {}
                }
            }
        }
        HirByStep::ProofExpr(pe) => {
            errs += gate7_scan_expr_unfolds(hir, caller_mod, caller_is_law, *pe, body_deps, next);
        }
        _ => {}
    }
    errs
}

/// Scans an expression for nested `ByExpr` / `Assert` / `Calc` unfolding hints.
fn gate7_scan_expr_unfolds(
    hir: &HirArena,
    caller_mod: HirModId,
    caller_is_law: bool,
    expr_id: HirExprId,
    body_deps: &mut Vec<HirItemId>,
    limit: u32,
) -> usize with Diag + Alloc + Steps
    decreases limit
{
    Steps::tick(1u64);
    if limit == 0u32 || (expr_id.index() as usize) >= hir.exprs.len() {
        return 0usize;
    }
    let next = limit - 1u32;
    let mut errs = 0usize;
    match &hir.expr(expr_id).kind {
        HirExprKind::ByExpr(step) => {
            errs += gate7_check_by_step_unfolds(hir, caller_mod, caller_is_law, step, body_deps, next);
        }
        HirExprKind::Block { stmts, tail } => {
            for si in 0usize..stmts.len() {
                let sid = stmts[si];
                if (sid.index() as usize) < hir.stmts.len() {
                    match &hir.stmt(sid).kind {
                        HirStmtKind::Assert { by_step: Option::Some(step), .. } => {
                            errs += gate7_check_by_step_unfolds(hir, caller_mod, caller_is_law, step, body_deps, next);
                        }
                        HirStmtKind::Let { init, .. } => {
                            errs += gate7_scan_expr_unfolds(hir, caller_mod, caller_is_law, *init, body_deps, next);
                        }
                        HirStmtKind::Expr { expr: e, .. } | HirStmtKind::GhostStmt(e) => {
                            errs += gate7_scan_expr_unfolds(hir, caller_mod, caller_is_law, *e, body_deps, next);
                        }
                        _ => {}
                    }
                }
            }
            match tail {
                Option::Some(t) => {
                    errs += gate7_scan_expr_unfolds(hir, caller_mod, caller_is_law, *t, body_deps, next);
                }
                Option::None => {}
            }
        }
        HirExprKind::Calc { steps, .. } => {
            for si in 0usize..steps.len() {
                match &steps[si].by_step {
                    Option::Some(step) => {
                        errs += gate7_check_by_step_unfolds(hir, caller_mod, caller_is_law, step, body_deps, next);
                    }
                    Option::None => {}
                }
            }
        }
        HirExprKind::If { then_branch, else_branch, .. } => {
            errs += gate7_scan_expr_unfolds(hir, caller_mod, caller_is_law, *then_branch, body_deps, next);
            match else_branch {
                Option::Some(eb) => {
                    errs += gate7_scan_expr_unfolds(hir, caller_mod, caller_is_law, *eb, body_deps, next);
                }
                Option::None => {}
            }
        }
        HirExprKind::Match { arms, .. } => {
            for ai in 0usize..arms.len() {
                errs += gate7_scan_expr_unfolds(hir, caller_mod, caller_is_law, arms[ai].body, body_deps, next);
            }
        }
        HirExprKind::Induction { arms, .. } => {
            for ai in 0usize..arms.len() {
                errs += gate7_scan_expr_unfolds(hir, caller_mod, caller_is_law, arms[ai].body, body_deps, next);
            }
        }
        HirExprKind::GhostBlock(inner) => {
            errs += gate7_scan_expr_unfolds(hir, caller_mod, caller_is_law, *inner, body_deps, next);
        }
        _ => {}
    }
    errs
}

// ---- Individual `--check` Gate Entry Points ---------------------------------------------------------

/// Gate 1: checks every `Proof[P]` annotation across `hir` via bounded
/// `check_proof_annotation_eq`, reporting `Reject`s and recording `Defer`s for `--leaves`.
pub fn gate1_annotation_equiv(
    hir: &HirArena,
    cfg: &Check8Config,
) -> (summary: GateSummary) with Diag + Alloc + Steps
    ensures summary.gate == Check8Gate::AnnotationEquiv
{
    let mut errors = 0usize;
    let mut assumed_failures = 0usize;

    for si in 0usize..hir.stmts.len() {
        Steps::tick(1u64);
        let s = &hir.stmts[si];
        match &s.kind {
            HirStmtKind::Let { ascribed_ty: Option::Some(ty_id), init, .. } => {
                if (ty_id.index() as usize) < hir.types.len()
                    && (init.index() as usize) < hir.exprs.len()
                {
                    let init_ty = hir.expr(*init).ty;
                    if (init_ty.index() as usize) < hir.types.len() {
                        match (hir.ty(*ty_id), hir.ty(init_ty)) {
                            (HirType::Proof(exp_p), HirType::Proof(inf_p)) => {
                                if (exp_p.index() as usize) < hir.exprs.len()
                                    && (inf_p.index() as usize) < hir.exprs.len()
                                {
                                    let out = check_proof_annotation_eq(
                                        hir,
                                        *exp_p,
                                        *inf_p,
                                        MAX_PROOF_LET_UNFOLD_DEPTH,
                                    );
                                    if out == ProofEqOutcome::Reject {
                                        Diag::report(make_front_diag(
                                            FrontDiagCode::SpecWfFailed,
                                            DiagSeverity::Error,
                                            "`Proof[P]` annotation has provably incompatible proposition head or arity",
                                            s.span.copy(),
                                            Option::Some("align the `Proof[..]` annotation with the proof expression's proposition"),
                                        ));
                                        errors += 1usize;
                                        if cfg.assume_on_failure {
                                            assumed_failures += 1usize;
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            _ => {}
        }
    }

    GateSummary {
        gate: Check8Gate::AnnotationEquiv,
        errors,
        warnings: 0usize,
        assumed_failures,
    }
}

/// Gate 2: checks every `by J` tactic goal bidirectionally across `hir`
/// (resolving heads in scope + `[proof] tactics`, refusing `by lia()`/`by simp([])` and
/// `error[ambiguous-hint]`), and validates every `#[tactic] fn` signature/effect row.
pub fn gate2_tactic_goals(
    hir: &HirArena,
    cfg: &Check8Config,
) -> (summary: GateSummary) with Diag + Alloc + Steps
    ensures summary.gate == Check8Gate::TacticGoals
{
    let mut errors = validate_all_tactic_items(hir);
    let mut assumed_failures = if cfg.assume_on_failure { errors } else { 0usize };

    if cfg.resolve_proof_tactics {
        for i in 0usize..hir.items.len() {
            Steps::tick(1u64);
            let it = &hir.items[i];
            match &it.kind {
                HirItemKind::Fn { clauses, body, .. } => {
                    for ci in 0usize..clauses.len() {
                        let cid = clauses[ci];
                        if (cid.index() as usize) < hir.clauses.len() {
                            let cl = hir.clause(cid);
                            match &cl.by_step {
                                Option::Some(step) => {
                                    let goal = BidirectionalGoal {
                                        target_prop: cl.expr,
                                        hypotheses: Vec::new(),
                                        owner_item: it.id,
                                    };
                                    let res = check_by_step_bidirectional(hir, step, &goal, false);
                                    if !res.ok {
                                        errors += 1usize;
                                        if cfg.assume_on_failure {
                                            assumed_failures += 1usize;
                                        }
                                    }
                                }
                                Option::None => {}
                            }
                        }
                    }
                    match body {
                        Option::Some(bid) => {
                            if (bid.index() as usize) < hir.bodies.len() {
                                gate2_scan_expr(
                                    hir,
                                    it.id,
                                    false,
                                    hir.body(*bid).root,
                                    cfg,
                                    &mut errors,
                                    &mut assumed_failures,
                                    48u32,
                                );
                            }
                        }
                        Option::None => {}
                    }
                }
                HirItemKind::Law { clauses, body, .. } => {
                    for ci in 0usize..clauses.len() {
                        let cid = clauses[ci];
                        if (cid.index() as usize) < hir.clauses.len() {
                            let cl = hir.clause(cid);
                            match &cl.by_step {
                                Option::Some(step) => {
                                    let goal = BidirectionalGoal {
                                        target_prop: cl.expr,
                                        hypotheses: Vec::new(),
                                        owner_item: it.id,
                                    };
                                    let res = check_by_step_bidirectional(hir, step, &goal, true);
                                    if !res.ok {
                                        errors += 1usize;
                                        if cfg.assume_on_failure {
                                            assumed_failures += 1usize;
                                        }
                                    }
                                }
                                Option::None => {}
                            }
                        }
                    }
                    match body {
                        Option::Some(bid) => {
                            if (bid.index() as usize) < hir.bodies.len() {
                                gate2_scan_expr(
                                    hir,
                                    it.id,
                                    true,
                                    hir.body(*bid).root,
                                    cfg,
                                    &mut errors,
                                    &mut assumed_failures,
                                    48u32,
                                );
                            }
                        }
                        Option::None => {}
                    }
                }
                _ => {}
            }
        }
    }

    GateSummary {
        gate: Check8Gate::TacticGoals,
        errors,
        warnings: 0usize,
        assumed_failures,
    }
}

/// Gate 3: verifies every `calc` chain as single-rewrite steps and
/// `Trans` compositions (`error[calc-step]` on 0 or >= 2 matches).
pub fn gate3_calc_steps(
    hir: &HirArena,
    cfg: &Check8Config,
) -> (summary: GateSummary) with Diag + Alloc + Steps
    ensures summary.gate == Check8Gate::CalcSteps
{
    let mut errors = 0usize;
    let mut assumed_failures = 0usize;

    for ei in 0usize..hir.exprs.len() {
        Steps::tick(1u64);
        let expr_id = hir.exprs[ei].id;
        match &hir.exprs[ei].kind {
            HirExprKind::Calc { .. } => {
                let outcomes = check_calc_chain(hir, expr_id, Option::None);
                for oi in 0usize..outcomes.len() {
                    match &outcomes[oi] {
                        CalcMatchOutcome::NoMatch | CalcMatchOutcome::Ambiguous(_) => {
                            errors += 1usize;
                            if cfg.assume_on_failure {
                                assumed_failures += 1usize;
                            }
                        }
                        CalcMatchOutcome::Unique(_) | CalcMatchOutcome::TacticLeaf => {}
                    }
                }
            }
            _ => {}
        }
    }

    GateSummary {
        gate: Check8Gate::CalcSteps,
        errors,
        warnings: 0usize,
        assumed_failures,
    }
}

/// Gate 4: enforces `bool` vs `Prop` separation, decidability of
/// every split and `bool` specification, finite bounded quantifier domains (refusing `a..`), and
/// ghost `==` decidability rules.
pub fn gate4_decidability(
    hir: &HirArena,
    cfg: &Check8Config,
) -> (summary: GateSummary) with Diag + Alloc + Steps
    ensures summary.gate == Check8Gate::Decidability
{
    let mut errors = 0usize;
    let mut assumed_failures = 0usize;

    for ei in 0usize..hir.exprs.len() {
        Steps::tick(1u64);
        let e = &hir.exprs[ei];
        match &e.kind {
            HirExprKind::If { cond, .. } | HirExprKind::While { cond, .. } => {
                if (cond.index() as usize) < hir.exprs.len() {
                    let is_prop = match hir.get_ty(hir.expr(*cond).ty) {
                        Option::Some(HirType::Prop) => true,
                        _ => false,
                    };
                    if is_prop && !split_condition_is_decidable(false, false) {
                        Diag::report(make_front_diag(
                            FrontDiagCode::NonDecidableSplit,
                            DiagSeverity::Error,
                            "branch condition has abstract `Prop` type; case splits require decidable `bool`",
                            hir.expr(*cond).span.copy(),
                            Option::Some("use a `bool` predicate or eliminate an explicit decidability witness"),
                        ));
                        errors += 1usize;
                        if cfg.assume_on_failure {
                            assumed_failures += 1usize;
                        }
                    }
                }
            }
            HirExprKind::Match { scrutinee, arms } => {
                if (scrutinee.index() as usize) < hir.exprs.len() {
                    let is_prop = match hir.get_ty(hir.expr(*scrutinee).ty) {
                        Option::Some(HirType::Prop) => true,
                        _ => false,
                    };
                    if is_prop && !split_condition_is_decidable(false, false) {
                        Diag::report(make_front_diag(
                            FrontDiagCode::NonDecidableSplit,
                            DiagSeverity::Error,
                            "cannot `match` on an abstract `Prop` value",
                            hir.expr(*scrutinee).span.copy(),
                            Option::Some("split on `bool` or inductive/data values instead"),
                        ));
                        errors += 1usize;
                        if cfg.assume_on_failure {
                            assumed_failures += 1usize;
                        }
                    }
                }
                for ai in 0usize..arms.len() {
                    match arms[ai].guard {
                        Option::Some(g) => {
                            if (g.index() as usize) < hir.exprs.len() {
                                let is_prop = match hir.get_ty(hir.expr(g).ty) {
                                    Option::Some(HirType::Prop) => true,
                                    _ => false,
                                };
                                if is_prop {
                                    Diag::report(make_front_diag(
                                        FrontDiagCode::NonDecidableSplit,
                                        DiagSeverity::Error,
                                        "`match` arm guard must be `bool`, not `Prop`",
                                        hir.expr(g).span.copy(),
                                        Option::Some("replace the `Prop` guard with a `bool` expression"),
                                    ));
                                    errors += 1usize;
                                    if cfg.assume_on_failure {
                                        assumed_failures += 1usize;
                                    }
                                }
                            }
                        }
                        Option::None => {}
                    }
                }
            }
            HirExprKind::Quant { binders, is_bounded, .. } => {
                if *is_bounded {
                    for bi in 0usize..binders.len() {
                        match &binders[bi] {
                            HirQuantBinder::Bounded { domain_is_finite: false, .. } => {
                                Diag::report(make_front_diag(
                                    FrontDiagCode::NonDecidableSplit,
                                    DiagSeverity::Error,
                                    "bounded quantifier requires a finite `IntoIter` domain (infinite range `a..` is not decidable)",
                                    e.span.copy(),
                                    Option::Some("use a finite range `a..b` or an unbounded typed `Prop` quantifier `forall x: T`"),
                                ));
                                errors += 1usize;
                                if cfg.assume_on_failure {
                                    assumed_failures += 1usize;
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            _ => {}
        }
    }

    GateSummary {
        gate: Check8Gate::Decidability,
        errors,
        warnings: 0usize,
        assumed_failures,
    }
}

/// Gate 5: checks `div`/`trap`/`#[no_trap]`/`returns`/
/// `ok_if`/`exits` discipline, clause ordering (`error[clause-order]`), trait-impl `requires` refusal,
/// bodiless law proof requirements, and runs left-to-right `spec_wf` obligation generation.
pub fn gate5_totality_and_spec_wf(
    hir: &HirArena,
    effects: &EffectsReport,
    cfg: &Check8Config,
) -> (out: (GateSummary, SpecWfReport)) with Diag + Alloc + Steps + div
    ensures out.0.gate == Check8Gate::TotalityAndSpecWf
{
    let mut errors = 0usize;
    let mut assumed_failures = 0usize;

    for i in 0usize..hir.items.len() {
        Steps::tick(1u64);
        let it = &hir.items[i];
        match &it.kind {
            HirItemKind::Fn { row, clauses, parent_impl, .. } => {
                let is_trait_impl_method = match parent_impl {
                    Option::Some(imp_id) => {
                        (imp_id.index() as usize) < hir.items.len() && match &hir.item(*imp_id).kind {
                            HirItemKind::Impl { trait_item, .. } => trait_item.is_some(),
                            _ => false,
                        }
                    }
                    Option::None => false,
                };
                let fn_has_trap = ((row.index() as usize) < hir.rows.len() && hir.row(*row).has_trap())
                    || (i < effects.item_rows.len() && effects.item_rows[i].has_trap());

                // First-class `no-trap` (`with ()` / `#[no_trap]`) check.
                if item_has_no_trap_pin(hir, it.id)
                    && effects.item_rows.len() == hir.items.len()
                    && !verify_no_trap_call_cone(hir, effects, it.id)
                {
                    errors += 1usize;
                    if cfg.assume_on_failure {
                        assumed_failures += 1usize;
                    }
                }

                let mut prev_kind: Option<ClauseKind> = Option::None;
                for ci in 0usize..clauses.len() {
                    let cid = clauses[ci];
                    if (cid.index() as usize) < hir.clauses.len() {
                        let cl = hir.clause(cid);
                        match prev_kind {
                            Option::Some(pk) => {
                                if !clause_order_valid(pk, cl.kind) {
                                    Diag::report(make_front_diag(
                                        FrontDiagCode::ClauseOrder,
                                        DiagSeverity::Error,
                                        "contract clauses out of canonical order (`requires`, `ok_if`, `ensures`, `exits`, `decreases`)",
                                        cl.span.copy(),
                                        Option::Some("reorder clauses to `requires`, `ok_if`, `ensures`, `exits`, `decreases`"),
                                    ));
                                    errors += 1usize;
                                    if cfg.assume_on_failure {
                                        assumed_failures += 1usize;
                                    }
                                }
                            }
                            Option::None => {}
                        }
                        prev_kind = Option::Some(cl.kind);

                        if cl.kind == ClauseKind::OkIf && !fn_has_trap {
                            Diag::report(make_front_diag(
                                FrontDiagCode::SpecWfFailed,
                                DiagSeverity::Error,
                                "`ok_if` clause is only allowed on functions whose effect row includes `trap`",
                                cl.span.copy(),
                                Option::Some("remove `ok_if` or declare `with trap` on the function"),
                            ));
                            errors += 1usize;
                            if cfg.assume_on_failure {
                                assumed_failures += 1usize;
                            }
                        }
                        if cl.kind == ClauseKind::Requires && is_trait_impl_method {
                            Diag::report(make_front_diag(
                                FrontDiagCode::ImplRequires,
                                DiagSeverity::Error,
                                "trait `impl` methods inherit the trait's `requires` and may not add new `requires` clauses",
                                cl.span.copy(),
                                Option::Some("strengthen preconditions via a trait hook method (the `add_ok` pattern) instead"),
                            ));
                            errors += 1usize;
                            if cfg.assume_on_failure {
                                assumed_failures += 1usize;
                            }
                        }
                        let div_errs = gate5_check_div_in_spec_expr(hir, effects, cl.expr, false, 32u32);
                        errors += div_errs;
                        if cfg.assume_on_failure {
                            assumed_failures += div_errs;
                        }
                    }
                }
            }
            HirItemKind::Law { clauses, body, is_trait_member, is_kernel_bound, .. } => {
                let mut prev_kind: Option<ClauseKind> = Option::None;
                let mut has_ensures_by = false;
                for ci in 0usize..clauses.len() {
                    let cid = clauses[ci];
                    if (cid.index() as usize) < hir.clauses.len() {
                        let cl = hir.clause(cid);
                        match prev_kind {
                            Option::Some(pk) => {
                                if !clause_order_valid(pk, cl.kind) {
                                    Diag::report(make_front_diag(
                                        FrontDiagCode::ClauseOrder,
                                        DiagSeverity::Error,
                                        "`law` clauses out of canonical order (`requires`, `ensures`, `decreases`)",
                                        cl.span.copy(),
                                        Option::Some("reorder clauses to `requires`, `ensures`, `decreases`"),
                                    ));
                                    errors += 1usize;
                                    if cfg.assume_on_failure {
                                        assumed_failures += 1usize;
                                    }
                                }
                            }
                            Option::None => {}
                        }
                        prev_kind = Option::Some(cl.kind);
                        if cl.kind == ClauseKind::Ensures && cl.by_step.is_some() {
                            has_ensures_by = true;
                        }
                        let div_errs = gate5_check_div_in_spec_expr(hir, effects, cl.expr, false, 32u32);
                        errors += div_errs;
                        if cfg.assume_on_failure {
                            assumed_failures += div_errs;
                        }
                    }
                }
                if body.is_none() && !(*is_trait_member) && !(*is_kernel_bound) && !has_ensures_by {
                    Diag::report(make_front_diag(
                        FrontDiagCode::MissingLawProof,
                        DiagSeverity::Error,
                        "top-level `law` must provide a proof body `{ .. }` or a `by` justification",
                        it.span.copy(),
                        Option::Some("add `by crush;` or a `{ .. }` proof block"),
                    ));
                    errors += 1usize;
                    if cfg.assume_on_failure {
                        assumed_failures += 1usize;
                    }
                }
            }
            _ => {}
        }
    }

    let spec_wf = check_crate_spec_wf(hir);
    errors += spec_wf.error_count;
    if cfg.assume_on_failure {
        assumed_failures += spec_wf.error_count;
    }

    let summary = GateSummary {
        gate: Check8Gate::TotalityAndSpecWf,
        errors,
        warnings: 0usize,
        assumed_failures,
    };
    (summary, spec_wf)
}

/// Gate 6: validates every `induction x using P { arms }` against its
/// principle (`f::induct` included) and verifies recursive-call decrease.
pub fn gate6_induction_principles(
    hir: &HirArena,
    cfg: &Check8Config,
) -> (summary: GateSummary) with Diag + Alloc + Steps
    ensures summary.gate == Check8Gate::InductionPrinciples
{
    let mut errors = 0usize;
    let mut assumed_failures = 0usize;

    for i in 0usize..hir.items.len() {
        Steps::tick(1u64);
        let it = &hir.items[i];
        match &it.kind {
            HirItemKind::Fn { body: Option::Some(bid), .. }
            | HirItemKind::Law { body: Option::Some(bid), .. } => {
                if (bid.index() as usize) < hir.bodies.len() {
                    gate6_scan_expr(
                        hir,
                        it.id,
                        hir.body(*bid).root,
                        cfg,
                        &mut errors,
                        &mut assumed_failures,
                        48u32,
                    );
                }
            }
            _ => {}
        }
    }

    GateSummary {
        gate: Check8Gate::InductionPrinciples,
        errors,
        warnings: 0usize,
        assumed_failures,
    }
}

/// Gate 7: enforces `open(..)` scope bounds, refuses bare `open` on
/// `ghost fn` (`error[open-ghost-fn]`), warns on module-visible `ghost fn` without `open(..)` or
/// `ensures`, checks `f`/`f::eq` unfolding vs `law`-only `f::body`, and enforces extended
/// private-in-public visibility across contracts, laws, and `open(S)` bodies.
pub fn gate7_visibility_and_opacity(
    hir: &mut HirArena,
    cfg: &Check8Config,
) -> (summary: GateSummary) with Diag + Alloc + Steps
    ensures summary.gate == Check8Gate::VisibilityAndOpacity
{
    let mut errors = 0usize;
    let mut warnings = 0usize;
    let mut assumed_failures = 0usize;
    let n = hir.items.len();

    for i in 0usize..n {
        Steps::tick(1u64);
        let item_vis = hir.items[i].vis;
        let item_mod = hir.items[i].parent_mod;
        let item_span = hir.items[i].span.copy();
        let mut recorded_body_deps: Vec<HirItemId> = Vec::new();
        let mut is_law_item = false;

        match &hir.items[i].kind {
            HirItemKind::Fn {
                mode,
                open_scope,
                had_bare_open_on_ghost,
                is_local,
                clauses,
                body,
                parent_impl,
                ..
            } => {
                // Compute effective visibility (`min(vis(Trait), vis(Self))` for trait impl members).
                let eff_vis = match parent_impl {
                    Option::Some(imp_id) => {
                        if (imp_id.index() as usize) < hir.items.len() {
                            match &hir.item(*imp_id).kind {
                                HirItemKind::Impl { trait_item: Option::Some(tid), self_ty, .. } => {
                                    let t_vis = if (tid.index() as usize) < hir.items.len() {
                                        hir.item(*tid).vis
                                    } else {
                                        item_vis
                                    };
                                    let s_vis = match hir.get_ty(*self_ty) {
                                        Option::Some(HirType::Adt { item: sid, .. }) => {
                                            if (sid.index() as usize) < hir.items.len() {
                                                hir.item(*sid).vis
                                            } else {
                                                Visibility::Pub
                                            }
                                        }
                                        _ => Visibility::Pub,
                                    };
                                    t_vis.min_with(s_vis)
                                }
                                _ => item_vis,
                            }
                        } else {
                            item_vis
                        }
                    }
                    Option::None => item_vis,
                };

                if !open_modifier_valid(*is_local, false, *had_bare_open_on_ghost, *open_scope, eff_vis) {
                    if *had_bare_open_on_ghost {
                        Diag::report(make_front_diag(
                            FrontDiagCode::OpenGhostFn,
                            DiagSeverity::Error,
                            "bare `open` is refused on `ghost fn` (`ghost fn` is module-open by default)",
                            item_span.copy(),
                            Option::Some("omit `open` for module-open or write `open(crate)` / `open(pub)`"),
                        ));
                    } else {
                        Diag::report(make_front_diag(
                            FrontDiagCode::OpenGhostFn,
                            DiagSeverity::Error,
                            "`open(..)` modifier is forbidden on local items and cannot exceed item visibility",
                            item_span.copy(),
                            Option::Some("reduce the `open(..)` scope to fit within the item's visibility"),
                        ));
                    }
                    errors += 1usize;
                    if cfg.assume_on_failure {
                        assumed_failures += 1usize;
                    }
                }

                // Warn on module-visible `ghost fn` with neither `open(crate)`/`open(pub)` nor `ensures`.
                if *mode == HirMode::Ghost && item_vis.is_module_visible() && *open_scope == OpenScope::Module {
                    let mut has_ensures = false;
                    for ci in 0usize..clauses.len() {
                        let cid = clauses[ci];
                        if (cid.index() as usize) < hir.clauses.len()
                            && hir.clause(cid).kind == ClauseKind::Ensures
                        {
                            has_ensures = true;
                            break;
                        }
                    }
                    if !has_ensures {
                        Diag::report(make_front_diag(
                            FrontDiagCode::OpenGhostFn,
                            DiagSeverity::Warning,
                            "module-visible `ghost fn` is opaque outside its module and has no `ensures` clause",
                            item_span.copy(),
                            Option::Some("mark it `open(crate)` / `open(pub)` or add an `ensures` specification"),
                        ));
                        warnings += 1usize;
                    }
                }

                // Extended private-in-public check on contracts & `open` bodies, plus `f::body` check.
                let mut tmp_deps: Vec<HirItemId> = Vec::new();
                for ci in 0usize..clauses.len() {
                    let cid = clauses[ci];
                    if (cid.index() as usize) < hir.clauses.len() {
                        let cl = hir.clause(cid);
                        if item_vis.is_module_visible() {
                            let vis_errs = gate7_check_expr_visibility(hir, item_vis, cl.expr, 32u32);
                            errors += vis_errs;
                            if cfg.assume_on_failure {
                                assumed_failures += vis_errs;
                            }
                        }
                        match &cl.by_step {
                            Option::Some(step) => {
                                let uerrs = gate7_check_by_step_unfolds(hir, item_mod, false, step, &mut tmp_deps, 32u32);
                                errors += uerrs;
                                if cfg.assume_on_failure {
                                    assumed_failures += uerrs;
                                }
                            }
                            Option::None => {}
                        }
                    }
                }
                match body {
                    Option::Some(bid) => {
                        if (bid.index() as usize) < hir.bodies.len() {
                            let root = hir.body(*bid).root;
                            let body_reached_vis = match open_scope {
                                OpenScope::Pub => Option::Some(Visibility::Pub),
                                OpenScope::Crate => Option::Some(Visibility::Crate),
                                _ => Option::None,
                            };
                            match body_reached_vis {
                                Option::Some(rv) => {
                                    let vis_errs = gate7_check_expr_visibility(hir, rv, root, 48u32);
                                    errors += vis_errs;
                                    if cfg.assume_on_failure {
                                        assumed_failures += vis_errs;
                                    }
                                }
                                Option::None => {}
                            }
                            let uerrs = gate7_scan_expr_unfolds(hir, item_mod, false, root, &mut tmp_deps, 48u32);
                            errors += uerrs;
                            if cfg.assume_on_failure {
                                assumed_failures += uerrs;
                            }
                        }
                    }
                    Option::None => {}
                }
            }
            HirItemKind::Law { clauses, body, .. } => {
                is_law_item = true;
                for ci in 0usize..clauses.len() {
                    let cid = clauses[ci];
                    if (cid.index() as usize) < hir.clauses.len() {
                        let cl = hir.clause(cid);
                        if item_vis.is_module_visible() {
                            let vis_errs = gate7_check_expr_visibility(hir, item_vis, cl.expr, 32u32);
                            errors += vis_errs;
                            if cfg.assume_on_failure {
                                assumed_failures += vis_errs;
                            }
                        }
                        match &cl.by_step {
                            Option::Some(step) => {
                                let uerrs = gate7_check_by_step_unfolds(
                                    hir,
                                    item_mod,
                                    true,
                                    step,
                                    &mut recorded_body_deps,
                                    32u32,
                                );
                                errors += uerrs;
                                if cfg.assume_on_failure {
                                    assumed_failures += uerrs;
                                }
                            }
                            Option::None => {}
                        }
                    }
                }
                match body {
                    Option::Some(bid) => {
                        if (bid.index() as usize) < hir.bodies.len() {
                            let uerrs = gate7_scan_expr_unfolds(
                                hir,
                                item_mod,
                                true,
                                hir.body(*bid).root,
                                &mut recorded_body_deps,
                                48u32,
                            );
                            errors += uerrs;
                            if cfg.assume_on_failure {
                                assumed_failures += uerrs;
                            }
                        }
                    }
                    Option::None => {}
                }
            }
            _ => {}
        }

        // Populate `Law.body_dep_targets` on `hir` for any `f::body` unfolding hints discovered in this law.
        if is_law_item && recorded_body_deps.len() > 0usize {
            hir.items.update(i, |it| {
                match &mut it.kind {
                    HirItemKind::Law { body_dep_targets, .. } => {
                        for di in 0usize..recorded_body_deps.len() {
                            let dep = recorded_body_deps[di];
                            let mut dup = false;
                            for ei in 0usize..body_dep_targets.len() {
                                if body_dep_targets[ei].eq(&dep) {
                                    dup = true;
                                    break;
                                }
                            }
                            if !dup {
                                body_dep_targets.push(dep);
                            }
                        }
                    }
                    _ => {}
                }
            });
        }
    }

    GateSummary {
        gate: Check8Gate::VisibilityAndOpacity,
        errors,
        warnings,
        assumed_failures,
    }
}

/// Gate 8: enumerates every open proof leaf, deferred annotation,
/// `spec_wf` obligation, `todo` hole, and `f::body`-dependent law without running any prover.
pub fn gate8_collect_leaves(
    hir: &HirArena,
    effects: &EffectsReport,
    modes: &ModesReport,
    spec_wf: &SpecWfReport,
    cfg: &Check8Config,
) -> (out: (GateSummary, LeavesReport)) with Alloc + Steps
    ensures out.0.gate == Check8Gate::CollectLeaves
        && leaves_counts_consistent(&out.1)
        && leaves_have_no_hash_ordinals(&out.1)
{
    let _ = (modes, cfg);
    let mut leaves = enumerate_leaves(hir);

    // Append every `spec_wf` partial-op obligation with a sanitized `#k`-free `ObLabel`.
    for i in 0usize..spec_wf.obligations.len()
        invariant leaves_counts_consistent(&leaves) && leaves_have_no_hash_ordinals(&leaves)
    {
        Steps::tick(1u64);
        let ob = &spec_wf.obligations[i];
        if (ob.owner_item.index() as usize) < hir.items.len() {
            let lbl = make_leaf_ob_label(
                hir,
                ob.owner_item,
                Option::None,
                ob.kind.copy().to_ob_kind(),
                Option::None,
                "spec_wf",
            );
            leaves.push(LeafEntry {
                owner_item: ob.owner_item,
                label: lbl,
                kind: LeafKind::SpecWfObligation,
                span: ob.span.copy(),
                summary: String::from_str("spec_wf"),
                body_dep_target: Option::None,
            });
        }
    }

    // Append checked `trap` call sites inside non-`trap` callers (`!g(args).traps()`).
    for i in 0usize..effects.checked_trap_calls.len()
        invariant leaves_counts_consistent(&leaves) && leaves_have_no_hash_ordinals(&leaves)
    {
        Steps::tick(1u64);
        let site = &effects.checked_trap_calls[i];
        if (site.caller.index() as usize) < hir.items.len() {
            let lbl = make_leaf_ob_label(
                hir,
                site.caller,
                Option::None,
                ObKind::SpecWf,
                Option::None,
                "no_trap",
            );
            leaves.push(LeafEntry {
                owner_item: site.caller,
                label: lbl,
                kind: LeafKind::CheckedTrapSite,
                span: site.span.copy(),
                summary: String::from_str("!traps()"),
                body_dep_target: Option::None,
            });
        }
    }

    // Append implicit drop obligations (`T::Drop`).
    for i in 0usize..effects.implicit_drops.len()
        invariant leaves_counts_consistent(&leaves) && leaves_have_no_hash_ordinals(&leaves)
    {
        Steps::tick(1u64);
        let d = &effects.implicit_drops[i];
        if (d.owner.index() as usize) < hir.items.len() {
            let lbl = make_leaf_ob_label(
                hir,
                d.owner,
                Option::None,
                ObKind::Requires,
                Option::None,
                "drop",
            );
            leaves.push(LeafEntry {
                owner_item: d.owner,
                label: lbl,
                kind: LeafKind::ImplicitDropObligation,
                span: d.span.copy(),
                summary: String::from_str("Drop::drop"),
                body_dep_target: Option::None,
            });
        }
    }

    let summary = GateSummary {
        gate: Check8Gate::CollectLeaves,
        errors: 0usize,
        warnings: 0usize,
        assumed_failures: 0usize,
    };
    (summary, leaves)
}

// ---- Full `--check` Orchestrator --------------------------------------------------------------------

/// Complete output of running effects, modes, and all 8 pre-proving `--check` gates on a crate.
pub struct Check8Report {
    /// Per-gate summaries for all 8 gates in canonical order `1..=8`.
    pub gates: [GateSummary; 8],
    pub effects: EffectsReport,
    pub modes: ModesReport,
    pub spec_wf: SpecWfReport,
    pub leaves: LeavesReport,
    pub total_errors: usize,
    pub total_warnings: usize,
}

impl Drop for Check8Report {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let Check8Report {
            gates: _,
            effects,
            modes,
            spec_wf,
            leaves,
            total_errors: _,
            total_warnings: _,
        } = self;
        let _ = (effects, modes, spec_wf, leaves);
    }
}

/// Ghost predicate asserting that `report` ran all 8 gates in exact order `1..=8` and recorded
/// zero errors.
pub open(pub) ghost fn check8_passed(report: &Check8Report) -> bool {
    report.gates[0usize].gate == Check8Gate::AnnotationEquiv
        && report.gates[1usize].gate == Check8Gate::TacticGoals
        && report.gates[2usize].gate == Check8Gate::CalcSteps
        && report.gates[3usize].gate == Check8Gate::Decidability
        && report.gates[4usize].gate == Check8Gate::TotalityAndSpecWf
        && report.gates[5usize].gate == Check8Gate::InductionPrinciples
        && report.gates[6usize].gate == Check8Gate::VisibilityAndOpacity
        && report.gates[7usize].gate == Check8Gate::CollectLeaves
        && report.total_errors == 0usize
}

/// Runs effect checking, mode/invariant checking, and all 8 pre-proving `--check` gates over `hir`,
/// continuing past failing steps so a single run surfaces every error in the crate.
pub fn run_check8(
    hir: &mut HirArena,
    cfg: &Check8Config,
) -> (report: Check8Report) with Diag + Alloc + Steps + div
    ensures report.gates[0usize].gate == Check8Gate::AnnotationEquiv
        && report.gates[7usize].gate == Check8Gate::CollectLeaves
        && leaves_counts_consistent(&report.leaves)
        && leaves_have_no_hash_ordinals(&report.leaves)
{
    let effects = check_crate_effects(hir);
    let modes = check_crate_modes(hir);
    let g1 = gate1_annotation_equiv(hir, cfg);
    let g2 = gate2_tactic_goals(hir, cfg);
    let g3 = gate3_calc_steps(hir, cfg);
    let g4 = gate4_decidability(hir, cfg);
    let (g5, spec_wf) = gate5_totality_and_spec_wf(hir, &effects, cfg);
    let g6 = gate6_induction_principles(hir, cfg);
    let g7 = gate7_visibility_and_opacity(hir, cfg);
    let (g8, leaves) = gate8_collect_leaves(hir, &effects, &modes, &spec_wf, cfg);

    let total_errors = effects.error_count
        + modes.error_count
        + g1.errors
        + g2.errors
        + g3.errors
        + g4.errors
        + g5.errors
        + g6.errors
        + g7.errors
        + g8.errors;
    let total_warnings = g1.warnings
        + g2.warnings
        + g3.warnings
        + g4.warnings
        + g5.warnings
        + g6.warnings
        + g7.warnings
        + g8.warnings;

    Check8Report {
        gates: [g1, g2, g3, g4, g5, g6, g7, g8],
        effects,
        modes,
        spec_wf,
        leaves,
        total_errors,
        total_warnings,
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// Bare `open` on a `ghost fn` is always refused by Gate 7.
#[simp]
pub law bare_open_ghost_fn_refused(is_local: bool, is_law: bool, scope: OpenScope, vis: Visibility)
    ensures !open_modifier_valid(is_local, is_law, true, scope, vis)
    by crush([open_modifier_valid]);

/// Laws are never allowed to carry any non-`Closed` `open` scope.
pub law laws_never_open(scope: OpenScope, vis: Visibility)
    requires scope != OpenScope::Closed
    ensures !open_modifier_valid(false, true, false, scope, vis)
    by crush([open_modifier_valid]);

/// `f::body` is refused outside `law`s (never permitted in `fn` contracts).
#[simp]
pub law body_hint_only_in_laws(open_scope: OpenScope, same_mod: bool, same_crate: bool)
    ensures !body_unfold_allowed(open_scope, same_mod, same_crate, true, false)
        && body_unfold_allowed(open_scope, same_mod, same_crate, true, true)
    by crush([body_unfold_allowed]);

/// A `div` callee cannot appear directly in a specification without `returns`.
#[simp]
pub law div_callee_requires_returns()
    ensures !div_call_allowed_in_spec(true, false) && div_call_allowed_in_spec(true, true)
    by crush([div_call_allowed_in_spec]);

/// Canonical clause ordering places `requires <= ok_if <= ensures <= exits <= decreases`.
pub law canonical_clause_order_chain()
    ensures clause_order_valid(ClauseKind::Requires, ClauseKind::OkIf)
        && clause_order_valid(ClauseKind::OkIf, ClauseKind::Ensures)
        && clause_order_valid(ClauseKind::Ensures, ClauseKind::Exits)
        && clause_order_valid(ClauseKind::Exits, ClauseKind::Decreases)
        && !clause_order_valid(ClauseKind::Ensures, ClauseKind::Requires)
    by crush([clause_order_valid, ClauseKind::sig_order_rank]);

// ---- `#[tactic]` Signature & Effect-Row Validator (Keyed Strictly on `door`'s 6 `#[lang]` Keys) ----

/// Resolved `HirItemId`s of `door`'s 6 `#[lang]` tactic keys (`goal`, `hint`, `term`, `tac`,
/// `tac_result`, `prover`).
pub struct TacticLangKeys {
    pub goal_ty: HirItemId,
    pub hint_ty: HirItemId,
    pub term_ty: HirItemId,
    pub tac_ty: HirItemId,
    pub tac_result_ty: HirItemId,
    pub prover_row: HirItemId,
    pub world_eff: HirItemId,
    pub diag_eff: HirItemId,
}

/// Reason a `#[tactic] fn` declaration failed signature or effect-row validation.
pub enum TacticSigErr {
    /// `#[tactic]` was attached to a `ghost fn` or non-function item.
    NotExecFn,
    /// First parameter is missing or not `&Goal` (keyed on `#[lang("goal")]`).
    FirstParamNotGoalRef,
    /// Return type is not `TacResult` (keyed on `#[lang("tac_result")]`).
    ReturnTypeNotTacResult,
    /// Effect row includes `World` or `Diag`, or exceeds `Prover` (keyed on `#[lang("prover")]`).
    EffectRowExceedsProver,
}

/// Pure signature and effect-row validator for `#[tactic] fn` items.
/// Checks: executable `fn`, first parameter `&Goal`, return type `TacResult`, and effect row
/// contained within `Prover` (strictly excluding `World` and `Diag`).
pub open(pub) fn check_tactic_fn_sig(
    is_exec_fn: bool,
    first_param_is_goal_ref: bool,
    ret_is_tac_result: bool,
    row_within_prover: bool,
    row_has_world_or_diag: bool,
) -> (res: Option<TacticSigErr>)
    ensures res.is_none() <==> (
        is_exec_fn
            && first_param_is_goal_ref
            && ret_is_tac_result
            && row_within_prover
            && !row_has_world_or_diag
    )
{
    if !is_exec_fn {
        Option::Some(TacticSigErr::NotExecFn)
    } else if !first_param_is_goal_ref {
        Option::Some(TacticSigErr::FirstParamNotGoalRef)
    } else if !ret_is_tac_result {
        Option::Some(TacticSigErr::ReturnTypeNotTacResult)
    } else if !row_within_prover || row_has_world_or_diag {
        Option::Some(TacticSigErr::EffectRowExceedsProver)
    } else {
        Option::None
    }
}

/// Any `#[tactic]` declaring `World` or `Diag` is unconditionally refused by `check_tactic_fn_sig`.
pub law tactic_world_or_diag_refused(
    is_exec_fn: bool,
    first_goal: bool,
    ret_ok: bool,
    within_prover: bool,
)
    ensures check_tactic_fn_sig(is_exec_fn, first_goal, ret_ok, within_prover, true).is_some()
    by crush([check_tactic_fn_sig]);
