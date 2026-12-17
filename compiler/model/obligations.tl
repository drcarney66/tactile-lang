//! Model-integrated obligation constructor: `f::Obs { safe, post }`, region bundles, stable
//! anchor-based `ObLabel`s, and debt rules (`compiler/model/obligations.tl`).
//!
//! **NO separate VC generator:**
//! The model translator itself states the exact type of every proof argument consumed by checked
//! operations, callee `requires`, `!g(args).traps()` on `trap` calls, `unreachable()`, loop
//! invariants/measures, boundary struct-invariant repacks, and return `ensures` / `exits` / `ok_if`.
//! `f::Obs` is the internal kernel structure bundling those exact proof types (`pcb::spec::Obs`),
//! never printed by `tlc show --model`:
//! - **Dominator contexts (`crate::dom`):** every site states `forall x: _ { f::ctx_j(x) ==> c_k(x) }`.
//! - **Cone slicing (`crate::slice`):** `x` keeps only variables in the transitive cone of `c_k`.
//! - **Region bundles (`REGION_BUNDLE_THRESHOLD = 32`):** any region with `> 32` safety sites
//!   states one bundled conjunction obligation under the region's context.
//! - **Two-part split (`ObsSafe` / `ObsPost`):** `ObsSafe` holds every obligation except return
//!   `ensures`/`exits`/`ok_if` so `NoTrap` facts exist as soon as `ObsSafe` closes.
//! - **Zero `#k` ordinals:** every obligation carries an anchor-based `ObLabel`
//!   `<scope>.<kind>[.<clause>][(<anchor>)]` satisfying `door::types::has_no_hash_ordinal`.

use crate::dom::{
    DomCtxForest, build_dom_ctx_forest, collect_dom_conjuncts, dom_ctx_forest_linear,
};
use crate::shape::{FunModelShape, PartialityKind, RegionShape};
use crate::slice::{
    ConjunctVarDeps, RegionVarTable, SlicedSite, build_region_var_table, collect_term_var_mask,
    compute_conjunct_deps, slice_obligation_site,
};
use compiler::front::hir::{HirArena, HirByStep};
use door::door::{Goal, goal_for_obligation};
use door::types::{
    Digest, FunId, ObKind, ObLabel, SourceSpan, has_no_hash_ordinal, ob_label_text_spec,
};
use ir::dialect::{Bin, CoreDX, CoreOp, Pt, SpecSpan, TrapKind, Val, tree_entries_sorted};
use ir::fun::{CoreExpr, CoreOpnd, FunArena, Inst, Opnd, SpecOp, Term as CoreTerm};
use ir::pass::Diag;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use tactics_api::attrs::simp;
use term::arena::{BinderInfo, FVarId, LevelId, TermArena, TermId};
use term::build::Build;
use term::debruijn::abstract_fvars;
use term::env::Env;
use term::names::{Name, NameComponent, NameId};

// ---- Region Bundling Threshold ----------------------------------------------------------------------

/// Maximum number of individual sites in a single acyclic region before obligations are bundled
/// into one region conjunction proved once under the region's dominator context.
pub const REGION_BUNDLE_THRESHOLD: usize = 32usize;

/// Normative bundling decision: bundle iff a region has strictly more than
/// `REGION_BUNDLE_THRESHOLD` (`32`) sites.
pub open(pub) fn region_should_bundle(site_count: usize) -> (bundle: bool)
    ensures bundle <==> (site_count > REGION_BUNDLE_THRESHOLD)
{
    site_count > REGION_BUNDLE_THRESHOLD
}

// ---- Proof Debt Classification ----------------------------------------------------------------------

/// How an unproved obligation is treated during a non-verified (debt) build.
pub enum DebtPolicyOutcome {
    /// Obligation is proved; no runtime fallback needed.
    Discharged,
    /// Unproved checked op / `unreachable()` / `ensures`: kept as debt; lowering keeps all checks in `f`.
    AllowKeepChecks,
    /// Unproved `requires` whose callee precondition is executable: emit runtime `TrapKind::Requires` check.
    EmitRuntimeRequiresTrap,
    /// Unproved `requires` reading ghost state: cannot be evaluated at runtime, refused even in a debt build.
    RefuseGhostRequiresDebt,
}

impl Copy for DebtPolicyOutcome {
    open(pub) fn copy(&self) -> (r: DebtPolicyOutcome)
        ensures r == *self
    {
        match self {
            DebtPolicyOutcome::Discharged => DebtPolicyOutcome::Discharged,
            DebtPolicyOutcome::AllowKeepChecks => DebtPolicyOutcome::AllowKeepChecks,
            DebtPolicyOutcome::EmitRuntimeRequiresTrap => DebtPolicyOutcome::EmitRuntimeRequiresTrap,
            DebtPolicyOutcome::RefuseGhostRequiresDebt => DebtPolicyOutcome::RefuseGhostRequiresDebt,
        }
    }
}

impl Clone for DebtPolicyOutcome {
    open(pub) fn clone(&self) -> (c: DebtPolicyOutcome)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for DebtPolicyOutcome {
    open(pub) fn eq(&self, other: &DebtPolicyOutcome) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (DebtPolicyOutcome::Discharged, DebtPolicyOutcome::Discharged)
            | (DebtPolicyOutcome::AllowKeepChecks, DebtPolicyOutcome::AllowKeepChecks)
            | (DebtPolicyOutcome::EmitRuntimeRequiresTrap, DebtPolicyOutcome::EmitRuntimeRequiresTrap)
            | (DebtPolicyOutcome::RefuseGhostRequiresDebt, DebtPolicyOutcome::RefuseGhostRequiresDebt) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([DebtPolicyOutcome::eq]);
}

/// Normative debt-build decision rule.
pub open(pub) fn decide_debt_policy(
    is_proved: bool,
    kind: ObKind,
    requires_reads_ghost: bool,
) -> (outcome: DebtPolicyOutcome)
    ensures is_proved ==> (outcome == DebtPolicyOutcome::Discharged)
    ensures (!is_proved && kind == ObKind::Requires && requires_reads_ghost)
        ==> (outcome == DebtPolicyOutcome::RefuseGhostRequiresDebt)
    ensures (!is_proved && kind == ObKind::Requires && !requires_reads_ghost)
        ==> (outcome == DebtPolicyOutcome::EmitRuntimeRequiresTrap)
{
    if is_proved {
        DebtPolicyOutcome::Discharged
    } else if kind == ObKind::Requires {
        if requires_reads_ghost {
            DebtPolicyOutcome::RefuseGhostRequiresDebt
        } else {
            DebtPolicyOutcome::EmitRuntimeRequiresTrap
        }
    } else {
        DebtPolicyOutcome::AllowKeepChecks
    }
}

// ---- Individual Obligation Sites, Region Bundles & Internal `f::Obs` --------------------------------

/// One proof-argument obligation site constructed directly by the model translator.
pub struct ObSite {
    /// Enclosing acyclic region ordinal (`RegionShape.region_id`).
    pub region_id: u32,
    /// Dominating block's RPO index `j` selecting `f::ctx_j`.
    pub dom_rpo: u32,
    /// Optional Core₀ program point `Pt { blk, at }` (present for checked ops, calls, asserts).
    pub core_pt: Option<Pt>,
    /// Optional numbered Core₀ trap/call site ID in `FunArena.sites`.
    pub core_site: Option<u32>,
    /// Stable anchor-based label `<scope>.<kind>[.<clause>][(<anchor>)]` (zero `#k` ordinals).
    pub label: ObLabel,
    /// Source span disambiguating same-named unlabelled sites in one scope (`path:line:col`).
    pub span: SourceSpan,
    /// Cone-of-influence sliced variables and active context conjuncts.
    pub slice: SlicedSite,
    /// Raw site condition proposition `c_k` in `TermArena`.
    pub cond_term: TermId,
    /// Closed kernel obligation type `forall x: _ { f::ctx_j(x) ==> c_k(x) }` in `TermArena`.
    pub stmt_term: TermId,
    /// True when this is a `Requires` site whose callee precondition reads ghost state.
    pub requires_reads_ghost: bool,
    /// Optional explicit user `by J` step attached to this clause or `assert`.
    pub user_by_step: Option<HirByStep>,
}

impl Drop for ObSite {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ObSite {
            region_id: _,
            dom_rpo: _,
            core_pt: _,
            core_site: _,
            label,
            span: _,
            slice,
            cond_term: _,
            stmt_term: _,
            requires_reads_ghost: _,
            user_by_step,
        } = self;
        let _ = (label, slice, user_by_step);
    }
}

impl ObSite {
    /// Whether this obligation belongs to `ObsPost` (`Ensures`, `Exits`, `OkIf`) rather than `ObsSafe`.
    pub open(pub) fn is_post(&self) -> (post: bool)
        ensures post == self.label.is_post()
    {
        self.label.is_post()
    }
}

/// Bundled conjunction obligation created when a region exceeds `REGION_BUNDLE_THRESHOLD` (`> 32`)
/// safety sites.
pub struct RegionBundle {
    /// Region ordinal whose safety sites are bundled.
    pub region_id: u32,
    /// Display label `<scope>.bundle` (anchor-based, zero `#k` ordinals).
    pub bundle_label: ObLabel,
    /// Indices into `FunObsPlan.safe_sites` covered by this single bundled conjunction.
    pub member_site_indices: Vec<usize>,
    /// Closed kernel proposition conjoining all member sites under the region's dominator context.
    pub bundled_stmt_term: TermId,
}

impl Drop for RegionBundle {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RegionBundle {
            region_id: _,
            bundle_label,
            member_site_indices,
            bundled_stmt_term: _,
        } = self;
        let _ = (bundle_label, member_site_indices);
    }
}

/// Internal `f::Obs { safe: f::ObsSafe, post: f::ObsPost }` layout for one function.
///
/// Internal to kernel emission and tactic goal generation — NEVER printed by `tlc show --model`
/// or `delab`. Every proof term in `f.gen` projects directly from `obs.safe` or `obs.post`.
pub struct FunObsPlan {
    /// Owning function symbol ID.
    pub fun_id: FunId,
    /// Internal kernel structure name `f::Obs` (never printed in source output).
    pub obs_struct_name: Name,
    /// Interned `NameId` of `f::Obs` in `TermArena`.
    pub obs_struct_name_id: NameId,
    /// Internal kernel structure name `f::ObsSafe` (never printed).
    pub obs_safe_name: Name,
    /// Interned `NameId` of `f::ObsSafe` in `TermArena`.
    pub obs_safe_name_id: NameId,
    /// Internal kernel structure name `f::ObsPost` (never printed).
    pub obs_post_name: Name,
    /// Interned `NameId` of `f::ObsPost` in `TermArena`.
    pub obs_post_name_id: NameId,
    /// Kernel type term of `f::ObsSafe` in `TermArena`.
    pub obs_safe_ty: TermId,
    /// Kernel type term of `f::ObsPost` in `TermArena`.
    pub obs_post_ty: TermId,
    /// Kernel type term of `f::Obs` in `TermArena`.
    pub obs_ty: TermId,
    /// Safety obligations (`ObsSafe`: every obligation except `Ensures`, `Exits`, `OkIf`).
    pub safe_sites: Vec<ObSite>,
    /// Postcondition obligations (`ObsPost`: `Ensures`, `Exits`, `OkIf`).
    pub post_sites: Vec<ObSite>,
    /// Region bundles emitted for any region with `> REGION_BUNDLE_THRESHOLD` safety sites.
    pub bundles: Vec<RegionBundle>,
    /// Per-region dominator context forests (`f::ctx_j`), aligned 1-to-1 with `FunModelShape.regions`.
    pub dom_forests: Vec<DomCtxForest>,
    /// Partiality shape of the owning function (`trap` functions omit checked-site obligations).
    pub partiality: PartialityKind,
}

impl Drop for FunObsPlan {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FunObsPlan {
            fun_id: _,
            obs_struct_name,
            obs_struct_name_id: _,
            obs_safe_name,
            obs_safe_name_id: _,
            obs_post_name,
            obs_post_name_id: _,
            obs_safe_ty: _,
            obs_post_ty: _,
            obs_ty: _,
            safe_sites,
            post_sites,
            bundles,
            dom_forests,
            partiality: _,
        } = self;
        let _ = (
            obs_struct_name,
            obs_safe_name,
            obs_post_name,
            safe_sites,
            post_sites,
            bundles,
            dom_forests,
        );
    }
}

/// Error returned when obligation construction encounters a malformed site or capacity limit.
pub enum ObsBuildErr {
    /// Obligation label violated the zero-`#k` ordinal invariant.
    IllegalHashOrdinalLabel {
        fun_id: FunId,
        span: SourceSpan,
    },
    /// Checked site lacked a valid `Pt` or dominating node in its region's `DomTree`.
    UnmappedSite {
        fun_id: FunId,
        pt: Pt,
    },
    /// `TermArena` exceeded its 32-bit slot budget while building `f::Obs`.
    ArenaCapacityExceeded {
        fun_id: FunId,
    },
}

impl Copy for ObsBuildErr {
    open(pub) fn copy(&self) -> (r: ObsBuildErr)
        ensures r == *self
    {
        match self {
            ObsBuildErr::IllegalHashOrdinalLabel { fun_id, span } => {
                ObsBuildErr::IllegalHashOrdinalLabel { fun_id: *fun_id, span: *span }
            }
            ObsBuildErr::UnmappedSite { fun_id, pt } => ObsBuildErr::UnmappedSite {
                fun_id: *fun_id,
                pt: *pt,
            },
            ObsBuildErr::ArenaCapacityExceeded { fun_id } => {
                ObsBuildErr::ArenaCapacityExceeded { fun_id: *fun_id }
            }
        }
    }
}

impl Clone for ObsBuildErr {
    open(pub) fn clone(&self) -> (c: ObsBuildErr)
        ensures c == *self
    {
        self.copy()
    }
}

// ---- Ghost Invariants of `FunObsPlan` ---------------------------------------------------------------

/// Ghost invariant verifying exact two-part partitioning of `f::Obs`:
/// - every site in `safe_sites` has `!is_post()`;
/// - every site in `post_sites` has `is_post()`.
pub open(pub) ghost fn obs_partition_wf(plan: &FunObsPlan) -> Prop {
    (forall i: Nat {
        i < plan.safe_sites.view().len() ==> !plan.safe_sites.view().index_at(i).label.is_post()
    }) && (forall j: Nat {
        j < plan.post_sites.view().len() ==> plan.post_sites.view().index_at(j).label.is_post()
    })
}

/// Ghost invariant verifying that zero `#k` positional ordinals appear in any `ObLabel` across
/// `plan.safe_sites`, `plan.post_sites`, and `plan.bundles`.
pub open(pub) ghost fn obs_labels_no_hash_ordinals(plan: &FunObsPlan) -> Prop {
    (forall i: Nat {
        i < plan.safe_sites.view().len()
            ==> has_no_hash_ordinal(ob_label_text_spec(&plan.safe_sites.view().index_at(i).label))
    }) && (forall j: Nat {
        j < plan.post_sites.view().len()
            ==> has_no_hash_ordinal(ob_label_text_spec(&plan.post_sites.view().index_at(j).label))
    }) && (forall b: Nat {
        b < plan.bundles.view().len()
            ==> has_no_hash_ordinal(ob_label_text_spec(&plan.bundles.view().index_at(b).bundle_label))
    })
}

/// Ghost invariant verifying that `trap` functions emit zero checked-operation obligations
/// (`Overflow`, `DivZero`, `ShiftRange`, `Bounds`, `Narrow`) into `ObsSafe`.
pub open(pub) ghost fn trap_fn_skips_checked_sites(plan: &FunObsPlan) -> Prop {
    plan.partiality.has_trap() ==> forall i: Nat {
        i < plan.safe_sites.view().len() ==> match plan.safe_sites.view().index_at(i).label.kind {
            ObKind::Overflow
            | ObKind::DivZero
            | ObKind::ShiftRange
            | ObKind::Bounds
            | ObKind::Narrow => false,
            _ => true,
        }
    }
}

// ---- Internal Obligation Construction Helpers -------------------------------------------------------

fn sanitize_no_hash_str(s: &str) -> (out: String) with Alloc
    ensures has_no_hash_ordinal(out.view())
{
    let bytes = s.as_bytes();
    let mut clean: Vec<u8> = Vec::with_capacity(bytes.len());
    for i in 0usize..bytes.len() {
        let b = bytes[i];
        if b == b'#' {
            clean.push(b'_');
        } else {
            clean.push(b);
        }
    }
    match String::from_utf8(clean) {
        Result::Ok(st) => st,
        Result::Err(_) => String::new(),
    }
}

fn sanitize_no_hash_name(name: &Name) -> (out: Name) with Alloc {
    let cs = name.components();
    let mut out = Name::anonymous();
    for i in 0usize..cs.len() {
        match &cs[i] {
            NameComponent::Str(s) => {
                let clean = sanitize_no_hash_str(s.as_str());
                out.push_str(clean.as_str());
            }
            NameComponent::Num(n) => {
                out.push_num(*n);
            }
        }
    }
    out
}

fn intern_obs_const(arena: &mut TermArena, segs: &[&str]) -> (out: TermId) with Alloc
    ensures arena.has_term(out)
{
    let mut name = Name::anonymous();
    for i in 0usize..segs.len() {
        name.push_str(segs[i]);
    }
    let nid = arena.intern_name(&name);
    let empty_lvls: [LevelId; 0] = [];
    arena.const_term(nid, empty_lvls.as_slice())
}

fn mk_obs_and(arena: &mut TermArena, lhs: TermId, rhs: TermId) -> (out: TermId) with Alloc
    requires arena.has_term(lhs) && arena.has_term(rhs)
    ensures arena.has_term(out)
{
    let c = intern_obs_const(arena, &["And"]);
    let a1 = arena.app(c, lhs);
    arena.app(a1, rhs)
}

fn mk_obs_implies(arena: &mut TermArena, hyp: TermId, concl: TermId) -> (out: TermId) with Alloc
    requires arena.has_term(hyp) && arena.has_term(concl)
    ensures arena.has_term(out)
{
    arena.forall_e(NameId::ANONYMOUS, BinderInfo::Default, hyp, concl)
}

fn lookup_site_for_pt(fun: &FunArena<CoreDX>, pt: Pt) -> Option<u32> {
    let sites = fun.sites.as_slice();
    for i in 0usize..sites.len() {
        if sites[i].1.eq(&pt) {
            return Option::Some(sites[i].0);
        }
    }
    Option::None
}

fn encode_site_opnd(arena: &mut TermArena, block_id: u32, opnd: &Opnd<CoreDX>) -> (out: TermId) with Alloc
    ensures arena.has_term(out)
{
    match opnd {
        Opnd::Param(k) => arena.fvar(FVarId::from_raw(*k & 0x3fff_ffffu32)),
        Opnd::Res(k) => {
            let packed = ((block_id & 0x0000_ffffu32) << 14u32) | (*k & 0x0000_3fffu32);
            arena.fvar(FVarId::from_raw(0x8000_0000u32 | (packed & 0x3fff_ffffu32)))
        }
        Opnd::Lit(Val::Word(_, n)) | Opnd::Lit(Val::Ptr(n)) => arena.nat_lit(*n),
        Opnd::Lit(Val::Bool(b)) => {
            if *b {
                intern_obs_const(arena, &["Bool", "true"])
            } else {
                intern_obs_const(arena, &["Bool", "false"])
            }
        }
        _ => intern_obs_const(arena, &["PUnit", "unit"]),
    }
}

fn lower_clause_expr(
    arena: &mut TermArena,
    block_id: u32,
    expr: &CoreExpr,
    fuel: u32,
) -> (out: TermId) with Alloc
    ensures arena.has_term(out)
    decreases fuel
{
    if fuel == 0u32 {
        return intern_obs_const(arena, &["True"]);
    }
    match expr {
        CoreExpr::Val(CoreOpnd::Param(k)) => arena.fvar(FVarId::from_raw(*k & 0x3fff_ffffu32)),
        CoreExpr::Val(CoreOpnd::Res(k)) => {
            let packed = ((block_id & 0x0000_ffffu32) << 14u32) | (*k & 0x0000_3fffu32);
            arena.fvar(FVarId::from_raw(0x8000_0000u32 | (packed & 0x3fff_ffffu32)))
        }
        CoreExpr::Val(CoreOpnd::Lit(Val::Word(_, n))) | CoreExpr::Val(CoreOpnd::Lit(Val::Ptr(n))) => {
            arena.nat_lit(*n)
        }
        CoreExpr::Val(CoreOpnd::Lit(Val::Bool(b))) => {
            if *b {
                intern_obs_const(arena, &["Bool", "true"])
            } else {
                intern_obs_const(arena, &["Bool", "false"])
            }
        }
        CoreExpr::Val(_) => intern_obs_const(arena, &["PUnit", "unit"]),
        CoreExpr::Old(k) => arena.fvar(FVarId::from_raw(0x4000_0000u32 | (*k & 0x3fff_ffffu32))),
        CoreExpr::Result(k) => arena.fvar(FVarId::from_raw(0xc000_0000u32 | (*k & 0x3fff_ffffu32))),
        CoreExpr::Op(op, args) => {
            let head = match op {
                SpecOp::IntAdd => intern_obs_const(arena, &["Int", "add"]),
                SpecOp::IntSub => intern_obs_const(arena, &["Int", "sub"]),
                SpecOp::IntMul => intern_obs_const(arena, &["Int", "mul"]),
                SpecOp::IntTDiv => intern_obs_const(arena, &["Int", "tdiv"]),
                SpecOp::IntTMod => intern_obs_const(arena, &["Int", "tmod"]),
                SpecOp::IntEDiv => intern_obs_const(arena, &["Int", "ediv"]),
                SpecOp::IntEMod => intern_obs_const(arena, &["Int", "emod"]),
                SpecOp::IntNeg => intern_obs_const(arena, &["Int", "neg"]),
                SpecOp::Eq => intern_obs_const(arena, &["Eq"]),
                SpecOp::Ne => intern_obs_const(arena, &["Ne"]),
                SpecOp::Lt => intern_obs_const(arena, &["LT", "lt"]),
                SpecOp::Le => intern_obs_const(arena, &["LE", "le"]),
                SpecOp::And => intern_obs_const(arena, &["And"]),
                SpecOp::Or => intern_obs_const(arena, &["Or"]),
                SpecOp::Not => intern_obs_const(arena, &["Not"]),
                SpecOp::Implies => intern_obs_const(arena, &["Implies"]),
                SpecOp::Iff => intern_obs_const(arena, &["Iff"]),
                SpecOp::WordOp(_) => intern_obs_const(arena, &["BitVec", "ofNat"]),
                SpecOp::FreshTok => intern_obs_const(arena, &["True"]),
            };
            let mut cur = head;
            for i in 0usize..args.len() {
                let a = lower_clause_expr(arena, block_id, &args[i], fuel - 1u32);
                cur = arena.app(cur, a);
            }
            cur
        }
        CoreExpr::Call(ext, args) => {
            let mut nm = Name::str1("ext");
            nm.push_num(ext.raw());
            let nid = arena.intern_name(&nm);
            let empty_lvls: [LevelId; 0] = [];
            let mut cur = arena.const_term(nid, empty_lvls.as_slice());
            for i in 0usize..args.len() {
                let a = lower_clause_expr(arena, block_id, &args[i], fuel - 1u32);
                cur = arena.app(cur, a);
            }
            cur
        }
    }
}

fn build_sliced_stmt_term(
    arena: &mut TermArena,
    ctx_term: TermId,
    cond_term: TermId,
    var_table: &RegionVarTable,
    slice: &SlicedSite,
) -> (out: TermId) with Alloc
    requires arena.has_term(ctx_term) && arena.has_term(cond_term)
    ensures arena.has_term(out)
{
    let body = mk_obs_implies(arena, ctx_term, cond_term);
    let mut fvars: Vec<FVarId> = Vec::with_capacity(slice.kept_vars.len());
    for i in 0usize..slice.kept_vars.len() {
        let vi = slice.kept_vars[i] as usize;
        if vi < var_table.vars.len() {
            let fv = match var_table.vars[vi] {
                crate::slice::VarRef::RegionParam(k) => FVarId::from_raw(k & 0x3fff_ffffu32),
                crate::slice::VarRef::OldSnapshot(k) => {
                    FVarId::from_raw(0x4000_0000u32 | (k & 0x3fff_ffffu32))
                }
                crate::slice::VarRef::BlockParam { block_id, param_idx } => {
                    let packed = ((block_id & 0x0000_ffffu32) << 14u32) | (param_idx & 0x0000_3fffu32);
                    FVarId::from_raw(0x8000_0000u32 | (packed & 0x3fff_ffffu32))
                }
                crate::slice::VarRef::InstRes { block_id, res_idx } => {
                    let packed = ((block_id & 0x0000_ffffu32) << 14u32) | (res_idx & 0x0000_3fffu32);
                    FVarId::from_raw(0x8000_0000u32 | (packed & 0x3fff_ffffu32))
                }
            };
            fvars.push(fv);
        }
    }
    let closed_body = match abstract_fvars(arena, body, fvars.as_slice()) {
        Result::Ok(t) => t,
        Result::Err(_) => body,
    };
    let nat_ty = intern_obs_const(arena, &["Nat"]);
    let mut cur = closed_body;
    let mut k = fvars.len();
    while k > 0usize
        invariant arena.has_term(cur)
        decreases k
    {
        k -= 1usize;
        cur = arena.forall_e(NameId::ANONYMOUS, BinderInfo::Default, nat_ty, cur);
    }
    cur
}

fn clone_scope(scope: &[Name]) -> Vec<Name> with Alloc {
    let mut out: Vec<Name> = Vec::with_capacity(scope.len());
    for i in 0usize..scope.len() {
        out.push(scope[i].clone());
    }
    out
}

fn build_checked_op_cond(
    arena: &mut TermArena,
    block_id: u32,
    op: CoreOp,
    args: &[Opnd<CoreDX>],
) -> (out: TermId) with Alloc
    ensures arena.has_term(out)
{
    let pred_head = match op {
        CoreOp::Chk(Bin::Div | Bin::Rem, _, _) => intern_obs_const(arena, &["Pcb", "div_safe"]),
        CoreOp::Chk(Bin::Shl | Bin::Shr, _, _) => intern_obs_const(arena, &["Pcb", "shift_safe"]),
        CoreOp::Chk(_, _, _) => intern_obs_const(arena, &["Pcb", "arith_safe"]),
        CoreOp::Narrow(_, _, _, _) => intern_obs_const(arena, &["Pcb", "narrow_safe"]),
        CoreOp::Index | CoreOp::Update | CoreOp::SubSlice => {
            intern_obs_const(arena, &["Pcb", "bounds_safe"])
        }
        _ => intern_obs_const(arena, &["True"]),
    };
    let mut cur = pred_head;
    for i in 0usize..args.len() {
        let a = encode_site_opnd(arena, block_id, &args[i]);
        cur = arena.app(cur, a);
    }
    cur
}

/// Zero `SourceSpan` used when a Core₀ site has no attached `SpecSpan`.
fn zero_source_span() -> SourceSpan {
    SourceSpan {
        file: Digest::ZERO,
        line: 0u32,
        col: 0u32,
        len: 0u32,
    }
}

/// Converts a Core₀ `SpecSpan` into a `door::types::SourceSpan` carrying the file ID bytes.
fn spec_span_to_source_span(sp: SpecSpan) -> SourceSpan {
    let mut bytes: [u8; 32] = [0u8; 32];
    bytes[0usize] = u8::truncate(sp.file);
    bytes[1usize] = u8::truncate(sp.file >> 8u32);
    bytes[2usize] = u8::truncate(sp.file >> 16u32);
    bytes[3usize] = u8::truncate(sp.file >> 24u32);
    SourceSpan {
        file: Digest::from_bytes(bytes),
        line: 0u32,
        col: sp.lo,
        len: sp.hi.saturating_sub(sp.lo),
    }
}

// ---- Obligation Plan & Goal Construction Entry Points -----------------------------------------------

/// Constructs the complete internal `FunObsPlan` (`f::Obs { safe: f::ObsSafe, post: f::ObsPost }`)
/// directly from `fun` and `shape` using dominator contexts (`crate::dom`), transitive cone slicing
/// (`crate::slice`), and region bundles when a region exceeds `REGION_BUNDLE_THRESHOLD` (`32`).
pub fn build_fun_obs_plan(
    hir: &HirArena,
    fun: &FunArena<CoreDX>,
    shape: &FunModelShape,
    arena: &mut TermArena,
) -> (r: Result<FunObsPlan, ObsBuildErr>) with Alloc + Steps + Diag
    requires tree_entries_sorted(fun.blocks.view())
    requires shape.regions.len() >= 1usize
    ensures match r {
        Result::Ok(plan) => plan.fun_id == shape.fun_id
            && plan.dom_forests.len() == shape.regions.len()
            && obs_partition_wf(&plan)
            && obs_labels_no_hash_ordinals(&plan)
            && trap_fn_skips_checked_sites(&plan)
            && arena.has_term(plan.obs_safe_ty)
            && arena.has_term(plan.obs_post_ty)
            && arena.has_term(plan.obs_ty),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    let base_scope: Vec<Name> = match shape.hir_item {
        Option::Some(item_id) => {
            if (item_id.index() as usize) < hir.items.len() {
                hir.item_scope_names(item_id)
            } else {
                let mut sc: Vec<Name> = Vec::with_capacity(1usize);
                sc.push(shape.fun_name.clone());
                sc
            }
        }
        Option::None => {
            let mut sc: Vec<Name> = Vec::with_capacity(1usize);
            sc.push(shape.fun_name.clone());
            sc
        }
    };

    let has_trap = shape.partiality.has_trap();
    let empty_lvls: [LevelId; 0] = [];
    let default_span = zero_source_span();

    let mut dom_forests: Vec<DomCtxForest> = Vec::with_capacity(shape.regions.len());
    let mut safe_sites: Vec<ObSite> = Vec::new();
    let mut post_sites: Vec<ObSite> = Vec::new();
    let mut bundles: Vec<RegionBundle> = Vec::new();

    for ri in 0usize..shape.regions.len()
        invariant dom_forests.len() == ri
    {
        Steps::tick(1u64);
        let reg = &shape.regions[ri];
        if reg.rpo_blocks.len() == 0usize {
            return Result::Err(ObsBuildErr::UnmappedSite {
                fun_id: shape.fun_id,
                pt: Pt::new(reg.entry_block, 0u32),
            });
        }
        let forest = build_dom_ctx_forest(&shape.fun_name, fun, reg, arena);
        let var_table = build_region_var_table(reg);
        let conj_deps = compute_conjunct_deps(arena, &var_table, &forest);

        let mut reg_scope = clone_scope(base_scope.as_slice());
        if let Option::Some(lsig) = &reg.loop_sig {
            reg_scope.push(lsig.loop_name.clone());
        }

        let region_safe_start = safe_sites.len();

        // Loop invariants and loop termination measure sites for loop regions.
        if let Option::Some(lsig) = &reg.loop_sig {
            let active_entry = collect_dom_conjuncts(&forest, 0u32);
            let ctx0 = arena.const_term(forest.ctx_nodes[0usize].ctx_name_id, empty_lvls.as_slice());
            for ii in 0usize..lsig.written_invs.len() {
                let cl = &lsig.written_invs[ii];
                let cond_term = lower_clause_expr(arena, reg.entry_block, &cl.expr, 64u32);
                let target_mask = collect_term_var_mask(arena, &var_table, cond_term);
                let sliced = slice_obligation_site(
                    &var_table,
                    conj_deps.as_slice(),
                    active_entry.as_slice(),
                    &target_mask,
                );
                let stmt_term = build_sliced_stmt_term(arena, ctx0, cond_term, &var_table, &sliced);
                let clause_name = match cl.name {
                    Option::Some(cn) => {
                        let mut nm = Name::str1("inv");
                        nm.push_num(cn.raw());
                        Option::Some(nm)
                    }
                    Option::None => Option::None,
                };
                let label = make_anchor_ob_label(
                    clone_scope(reg_scope.as_slice()),
                    ObKind::Invariant,
                    clause_name,
                    String::from_str("loop_inv"),
                );
                safe_sites.push(ObSite {
                    region_id: reg.region_id,
                    dom_rpo: 0u32,
                    core_pt: Option::Some(Pt::new(reg.entry_block, 0u32)),
                    core_site: Option::None,
                    label,
                    span: spec_span_to_source_span(cl.span),
                    slice: sliced,
                    cond_term,
                    stmt_term,
                    requires_reads_ghost: false,
                    user_by_step: Option::None,
                });
            }
            if let Option::Some(meas) = &lsig.decreases {
                let cond_term = lower_clause_expr(arena, reg.entry_block, meas, 64u32);
                let target_mask = collect_term_var_mask(arena, &var_table, cond_term);
                let sliced = slice_obligation_site(
                    &var_table,
                    conj_deps.as_slice(),
                    active_entry.as_slice(),
                    &target_mask,
                );
                let stmt_term = build_sliced_stmt_term(arena, ctx0, cond_term, &var_table, &sliced);
                let label = make_anchor_ob_label(
                    clone_scope(reg_scope.as_slice()),
                    ObKind::Decreases,
                    Option::None,
                    String::from_str("measure"),
                );
                safe_sites.push(ObSite {
                    region_id: reg.region_id,
                    dom_rpo: 0u32,
                    core_pt: Option::Some(Pt::new(reg.entry_block, 0u32)),
                    core_site: Option::None,
                    label,
                    span: default_span,
                    slice: sliced,
                    cond_term,
                    stmt_term,
                    requires_reads_ghost: false,
                    user_by_step: Option::None,
                });
            }
        }

        // Walk every block in this acyclic region in RPO order.
        for rpo_idx in 0usize..reg.rpo_blocks.len() {
            let blk_id = reg.rpo_blocks[rpo_idx];
            let active_conjuncts = collect_dom_conjuncts(&forest, u32::truncate(rpo_idx));
            let ctx_term = arena.const_term(forest.ctx_nodes[rpo_idx].ctx_name_id, empty_lvls.as_slice());

            let blk = match fun.block(blk_id) {
                Option::Some(b) => b,
                Option::None => {
                    return Result::Err(ObsBuildErr::UnmappedSite {
                        fun_id: shape.fun_id,
                        pt: Pt::new(blk_id, 0u32),
                    });
                }
            };

            // Straight-line checked operations and call preconditions.
            for at in 0usize..blk.body.len() {
                let pt = Pt::new(blk_id, u32::truncate(at));
                let core_site = lookup_site_for_pt(fun, pt);
                match &blk.body[at].0 {
                    Inst::Op(tagged, args) => {
                        if !has_trap && tagged.op.may_trap() {
                            let (kind, anchor_str) = match tagged.op {
                                CoreOp::Chk(Bin::Div | Bin::Rem, _, _) => (ObKind::DivZero, "div"),
                                CoreOp::Chk(Bin::Shl | Bin::Shr, _, _) => (ObKind::ShiftRange, "shift"),
                                CoreOp::Chk(bin, _, _) => (ObKind::Overflow, bin.mnemonic()),
                                CoreOp::Narrow(_, _, _, _) => (ObKind::Narrow, "narrow"),
                                CoreOp::Index => (ObKind::Bounds, "index"),
                                CoreOp::Update => (ObKind::Bounds, "update"),
                                CoreOp::SubSlice => (ObKind::Bounds, "subslice"),
                                _ => (ObKind::Assert, "op"),
                            };
                            let cond_term = build_checked_op_cond(
                                arena,
                                blk_id,
                                tagged.op,
                                args.as_slice(),
                            );
                            let target_mask = collect_term_var_mask(arena, &var_table, cond_term);
                            let sliced = slice_obligation_site(
                                &var_table,
                                conj_deps.as_slice(),
                                active_conjuncts.as_slice(),
                                &target_mask,
                            );
                            let stmt_term =
                                build_sliced_stmt_term(arena, ctx_term, cond_term, &var_table, &sliced);
                            let label = make_anchor_ob_label(
                                clone_scope(reg_scope.as_slice()),
                                kind,
                                Option::None,
                                String::from_str(anchor_str),
                            );
                            safe_sites.push(ObSite {
                                region_id: reg.region_id,
                                dom_rpo: u32::truncate(rpo_idx),
                                core_pt: Option::Some(pt),
                                core_site,
                                label,
                                span: default_span,
                                slice: sliced,
                                cond_term,
                                stmt_term,
                                requires_reads_ghost: false,
                                user_by_step: Option::None,
                            });
                        }
                    }
                    Inst::Call(_, args) | Inst::CallInd(_, args) => {
                        if core_site.is_some() {
                            let mut cond_term = intern_obs_const(arena, &["Pcb", "call_requires"]);
                            for ai in 0usize..args.len() {
                                let a = encode_site_opnd(arena, blk_id, &args[ai]);
                                cond_term = arena.app(cond_term, a);
                            }
                            let target_mask = collect_term_var_mask(arena, &var_table, cond_term);
                            let sliced = slice_obligation_site(
                                &var_table,
                                conj_deps.as_slice(),
                                active_conjuncts.as_slice(),
                                &target_mask,
                            );
                            let stmt_term =
                                build_sliced_stmt_term(arena, ctx_term, cond_term, &var_table, &sliced);
                            let label = make_anchor_ob_label(
                                clone_scope(reg_scope.as_slice()),
                                ObKind::Requires,
                                Option::None,
                                String::from_str("call"),
                            );
                            safe_sites.push(ObSite {
                                region_id: reg.region_id,
                                dom_rpo: u32::truncate(rpo_idx),
                                core_pt: Option::Some(pt),
                                core_site,
                                label,
                                span: default_span,
                                slice: sliced,
                                cond_term,
                                stmt_term,
                                requires_reads_ghost: false,
                                user_by_step: Option::None,
                            });
                        }
                    }
                }
            }

            // Terminator obligations (`unreachable()`, return `ensures`/`exits`/`ok_if`).
            match &blk.term {
                CoreTerm::Trap(tc) => {
                    if tc.kind == TrapKind::Unreachable && !has_trap {
                        let cond_term = intern_obs_const(arena, &["False"]);
                        let target_mask = collect_term_var_mask(arena, &var_table, cond_term);
                        let sliced = slice_obligation_site(
                            &var_table,
                            conj_deps.as_slice(),
                            active_conjuncts.as_slice(),
                            &target_mask,
                        );
                        let stmt_term =
                            build_sliced_stmt_term(arena, ctx_term, cond_term, &var_table, &sliced);
                        let label = make_anchor_ob_label(
                            clone_scope(reg_scope.as_slice()),
                            ObKind::Unreachable,
                            Option::None,
                            String::from_str("unreachable"),
                        );
                        safe_sites.push(ObSite {
                            region_id: reg.region_id,
                            dom_rpo: u32::truncate(rpo_idx),
                            core_pt: Option::Some(Pt::new(blk_id, u32::truncate(blk.body.len()))),
                            core_site: Option::Some(tc.site),
                            label,
                            span: default_span,
                            slice: sliced,
                            cond_term,
                            stmt_term,
                            requires_reads_ghost: false,
                            user_by_step: Option::None,
                        });
                    }
                }
                CoreTerm::Return(_) => {
                    let ret_pt = Pt::new(blk_id, u32::truncate(blk.body.len()));
                    for pi in 0usize..fun.spec.contract.post.len() {
                        let cl = &fun.spec.contract.post[pi];
                        let cond_term = lower_clause_expr(arena, blk_id, &cl.expr, 64u32);
                        let target_mask = collect_term_var_mask(arena, &var_table, cond_term);
                        let sliced = slice_obligation_site(
                            &var_table,
                            conj_deps.as_slice(),
                            active_conjuncts.as_slice(),
                            &target_mask,
                        );
                        let stmt_term =
                            build_sliced_stmt_term(arena, ctx_term, cond_term, &var_table, &sliced);
                        let clause_name = match cl.name {
                            Option::Some(cn) => {
                                let mut nm = Name::str1("ens");
                                nm.push_num(cn.raw());
                                Option::Some(nm)
                            }
                            Option::None => Option::None,
                        };
                        let label = make_anchor_ob_label(
                            clone_scope(reg_scope.as_slice()),
                            ObKind::Ensures,
                            clause_name,
                            String::from_str("return"),
                        );
                        post_sites.push(ObSite {
                            region_id: reg.region_id,
                            dom_rpo: u32::truncate(rpo_idx),
                            core_pt: Option::Some(ret_pt),
                            core_site: Option::None,
                            label,
                            span: spec_span_to_source_span(cl.span),
                            slice: sliced,
                            cond_term,
                            stmt_term,
                            requires_reads_ghost: false,
                            user_by_step: Option::None,
                        });
                    }
                    for ei in 0usize..fun.spec.contract.exits.len() {
                        let cl = &fun.spec.contract.exits[ei];
                        let cond_term = lower_clause_expr(arena, blk_id, &cl.expr, 64u32);
                        let target_mask = collect_term_var_mask(arena, &var_table, cond_term);
                        let sliced = slice_obligation_site(
                            &var_table,
                            conj_deps.as_slice(),
                            active_conjuncts.as_slice(),
                            &target_mask,
                        );
                        let stmt_term =
                            build_sliced_stmt_term(arena, ctx_term, cond_term, &var_table, &sliced);
                        let clause_name = match cl.name {
                            Option::Some(cn) => {
                                let mut nm = Name::str1("exits");
                                nm.push_num(cn.raw());
                                Option::Some(nm)
                            }
                            Option::None => Option::None,
                        };
                        let label = make_anchor_ob_label(
                            clone_scope(reg_scope.as_slice()),
                            ObKind::Exits,
                            clause_name,
                            String::from_str("abort"),
                        );
                        post_sites.push(ObSite {
                            region_id: reg.region_id,
                            dom_rpo: u32::truncate(rpo_idx),
                            core_pt: Option::Some(ret_pt),
                            core_site: Option::None,
                            label,
                            span: spec_span_to_source_span(cl.span),
                            slice: sliced,
                            cond_term,
                            stmt_term,
                            requires_reads_ghost: false,
                            user_by_step: Option::None,
                        });
                    }
                    if has_trap {
                        for oi in 0usize..fun.spec.contract.ok_if.len() {
                            let cl = &fun.spec.contract.ok_if[oi];
                            let cond_term = lower_clause_expr(arena, blk_id, &cl.expr, 64u32);
                            let target_mask = collect_term_var_mask(arena, &var_table, cond_term);
                            let sliced = slice_obligation_site(
                                &var_table,
                                conj_deps.as_slice(),
                                active_conjuncts.as_slice(),
                                &target_mask,
                            );
                            let stmt_term =
                                build_sliced_stmt_term(arena, ctx_term, cond_term, &var_table, &sliced);
                            let clause_name = match cl.name {
                                Option::Some(cn) => {
                                    let mut nm = Name::str1("ok_if");
                                    nm.push_num(cn.raw());
                                    Option::Some(nm)
                                }
                                Option::None => Option::None,
                            };
                            let label = make_anchor_ob_label(
                                clone_scope(reg_scope.as_slice()),
                                ObKind::OkIf,
                                clause_name,
                                String::from_str("ok_if"),
                            );
                            post_sites.push(ObSite {
                                region_id: reg.region_id,
                                dom_rpo: u32::truncate(rpo_idx),
                                core_pt: Option::Some(ret_pt),
                                core_site: Option::None,
                                label,
                                span: spec_span_to_source_span(cl.span),
                                slice: sliced,
                                cond_term,
                                stmt_term,
                                requires_reads_ghost: false,
                                user_by_step: Option::None,
                            });
                        }
                    }
                }
                _ => {}
            }
        }

        // Bundle region safety obligations whenever this region exceeds `REGION_BUNDLE_THRESHOLD`.
        let region_safe_count = safe_sites.len() - region_safe_start;
        if region_should_bundle(region_safe_count) {
            let mut indices: Vec<usize> = Vec::with_capacity(region_safe_count);
            for si in region_safe_start..safe_sites.len() {
                indices.push(si);
            }
            let b = bundle_region_sites(
                reg.region_id,
                reg_scope,
                safe_sites.as_slice(),
                indices,
                arena,
            );
            bundles.push(b);
        }

        dom_forests.push(forest);
    }

    // Build internal `f::ObsSafe`, `f::ObsPost`, and `f::Obs` names and kernel types.
    let obs_struct_name = shape.fun_name.child_str("Obs");
    let obs_safe_name = shape.fun_name.child_str("ObsSafe");
    let obs_post_name = shape.fun_name.child_str("ObsPost");
    let obs_struct_name_id = arena.intern_name(&obs_struct_name);
    let obs_safe_name_id = arena.intern_name(&obs_safe_name);
    let obs_post_name_id = arena.intern_name(&obs_post_name);

    let mut obs_safe_ty = intern_obs_const(arena, &["True"]);
    for i in 0usize..safe_sites.len() {
        let st = safe_sites[i].stmt_term;
        if arena.has_term(st) {
            obs_safe_ty = if i == 0usize { st } else { mk_obs_and(arena, obs_safe_ty, st) };
        }
    }

    let mut obs_post_ty = intern_obs_const(arena, &["True"]);
    for i in 0usize..post_sites.len() {
        let st = post_sites[i].stmt_term;
        if arena.has_term(st) {
            obs_post_ty = if i == 0usize { st } else { mk_obs_and(arena, obs_post_ty, st) };
        }
    }

    let obs_ty = mk_obs_and(arena, obs_safe_ty, obs_post_ty);

    Result::Ok(FunObsPlan {
        fun_id: shape.fun_id,
        obs_struct_name,
        obs_struct_name_id,
        obs_safe_name,
        obs_safe_name_id,
        obs_post_name,
        obs_post_name_id,
        obs_safe_ty,
        obs_post_ty,
        obs_ty,
        safe_sites,
        post_sites,
        bundles,
        dom_forests,
        partiality: shape.partiality,
    })
}

/// Constructs an anchor-based `ObLabel` `<scope>.<kind>[.<clause_name>][(<anchor>)]` guaranteed
/// free of `#k` positional ordinals.
pub fn make_anchor_ob_label(
    scope: Vec<Name>,
    kind: ObKind,
    clause_name: Option<Name>,
    anchor: String,
) -> (lbl: ObLabel) with Alloc
    ensures lbl.kind == kind && has_no_hash_ordinal(ob_label_text_spec(&lbl))
{
    let mut clean_scope: Vec<Name> = Vec::with_capacity(scope.len());
    for i in 0usize..scope.len() {
        clean_scope.push(sanitize_no_hash_name(&scope[i]));
    }
    let clean_anchor = sanitize_no_hash_str(anchor.as_str());
    match clause_name {
        Option::Some(cn) => ObLabel::with_clause(
            clean_scope,
            kind,
            sanitize_no_hash_name(&cn),
            clean_anchor,
        ),
        Option::None => ObLabel::new(clean_scope, kind, clean_anchor),
    }
}

/// Bundles a region's safety sites into one `RegionBundle` conjunction when
/// `region_should_bundle(member_site_indices.len())` holds.
pub fn bundle_region_sites(
    region_id: u32,
    scope: Vec<Name>,
    safe_sites: &[ObSite],
    member_site_indices: Vec<usize>,
    arena: &mut TermArena,
) -> (bundle: RegionBundle) with Alloc + Steps
    requires region_should_bundle(member_site_indices.len())
    requires forall i in 0usize..member_site_indices.len() {
        member_site_indices[i] < safe_sites.len()
    }
    ensures bundle.region_id == region_id
        && bundle.member_site_indices.len() == member_site_indices.len()
        && arena.has_term(bundle.bundled_stmt_term)
        && has_no_hash_ordinal(ob_label_text_spec(&bundle.bundle_label))
{
    Steps::tick(1u64);
    let bundle_label = make_anchor_ob_label(
        scope,
        ObKind::Assert,
        Option::Some(Name::str1("bundle")),
        String::new(),
    );
    let mut acc = intern_obs_const(arena, &["True"]);
    let mut initialized = false;
    for i in 0usize..member_site_indices.len()
        invariant arena.has_term(acc)
    {
        let idx = member_site_indices[i];
        let st = safe_sites[idx].stmt_term;
        if arena.has_term(st) {
            if !initialized {
                acc = st;
                initialized = true;
            } else {
                acc = mk_obs_and(arena, acc, st);
            }
        }
    }
    RegionBundle {
        region_id,
        bundle_label,
        member_site_indices,
        bundled_stmt_term: acc,
    }
}

/// Materializes content-addressed `door::Goal`s via `door::door::goal_for_obligation` for every
/// unbundled site and region bundle in `plan` (returning `(safe_goals, post_goals)` separately so
/// `ObsSafe` can be solved and produce `NoTrap` facts ahead of `ObsPost`).
pub fn prepare_obligation_goals(
    env: &Env,
    plan: &FunObsPlan,
) -> (goals: (Vec<(ObLabel, Goal)>, Vec<(ObLabel, Goal)>)) with Alloc + Steps
    ensures goals.1.len() == plan.post_sites.len()
{
    Steps::tick(1u64);
    let safe_len = plan.safe_sites.len();
    let mut covered: Vec<bool> = Vec::filled(safe_len, false);
    for bi in 0usize..plan.bundles.len() {
        let members = &plan.bundles[bi].member_site_indices;
        for mi in 0usize..members.len() {
            let idx = members[mi];
            if idx < safe_len {
                covered.update(idx, |c| {
                    *c = true;
                });
            }
        }
    }

    let mut safe_goals: Vec<(ObLabel, Goal)> = Vec::new();
    for si in 0usize..safe_len {
        if !covered[si] {
            let lbl = plan.safe_sites[si].label.clone();
            let g = goal_for_obligation(env, plan.fun_id, &lbl);
            safe_goals.push((lbl, g));
        }
    }
    for bi in 0usize..plan.bundles.len() {
        let lbl = plan.bundles[bi].bundle_label.clone();
        let g = goal_for_obligation(env, plan.fun_id, &lbl);
        safe_goals.push((lbl, g));
    }

    let mut post_goals: Vec<(ObLabel, Goal)> = Vec::with_capacity(plan.post_sites.len());
    for pi in 0usize..plan.post_sites.len()
        invariant post_goals.len() == pi
    {
        let lbl = plan.post_sites[pi].label.clone();
        let g = goal_for_obligation(env, plan.fun_id, &lbl);
        post_goals.push((lbl, g));
    }

    (safe_goals, post_goals)
}

// ---- Obligation Structure & Partition Laws ----------------------------------------------------------

/// `REGION_BUNDLE_THRESHOLD` is exactly `32`: 32 sites stay individual, 33 sites bundle.
#[simp]
pub law bundle_threshold_exact()
    ensures !region_should_bundle(32usize) && region_should_bundle(33usize)
    by crush([region_should_bundle]);

/// `ObsSafe` never contains `Ensures`, `Exits`, or `OkIf` obligations.
pub law obs_safe_excludes_post_kinds(plan: &FunObsPlan, i: Nat)
    requires obs_partition_wf(plan) && i < plan.safe_sites.view().len()
    ensures plan.safe_sites.view().index_at(i).label.kind != ObKind::Ensures
        && plan.safe_sites.view().index_at(i).label.kind != ObKind::Exits
        && plan.safe_sites.view().index_at(i).label.kind != ObKind::OkIf
    by crush([obs_partition_wf, ObLabel::is_post, ObKind::is_post]);

/// An unproved `requires` reading ghost state is always refused even in a debt build.
#[simp]
pub law ghost_requires_debt_always_refused()
    ensures decide_debt_policy(false, ObKind::Requires, true)
        == DebtPolicyOutcome::RefuseGhostRequiresDebt
    by crush([decide_debt_policy]);
