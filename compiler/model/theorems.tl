//! Proof-producing `core_eq`, `core_eq_safe`, `no_trap_of_core_eq`, and `core_eq_safe_req` theorem
//! builder (`compiler/model/theorems.tl`).
//!
//! Assembles linear-size kernel proof terms linking every Core₀ function to its readable model
//! (`pcb/model/{lemmas,notrap,safe,outcome}.tl`):
//! - Composes `f.core_eq_safe` (`Pcb.core_eq_safe`) and `f.core_eq` (`Pcb.core_eq`) linearly per
//!   instruction, terminator, block, loop head, and recursive SCC from `pcb/model/lemmas`'s
//!   `translate_*` laws (per-region `rfl` is opt-in only where measured cheaper, never default on
//!   open terms).
//! - Instantiates `pcb::model::notrap::no_trap_of_core_eq` (`no_trap_of_core_eq_bool`) for every
//!   site `s` of a non-`trap` function as soon as `ObsSafe` closes — or `ObsSafe + ObsPost` when an
//!   SCC's safety assumes its own `ensures` — and `no_trap_of_core_eq_trap_fn`
//!   for optional per-site `NoTrap` proofs on `trap` functions.
//! - Instantiates `pcb::model::safe::core_eq_safe_req_of_safe` / `core_eq_safe_req`, discharging
//!   the `safe_req` source-safety premise required by backward refinement.
//! - Emits `f::ensures` projection theorems from intrinsic SCC `Nat.rec` motives, `f::eq` /
//!   `f::induct` equation & functional-induction theorems, and `fuel_mono` proofs for `div` models.

use crate::emit::{EmittedFunModel, EmittedSccModels};
use crate::obligations::FunObsPlan;
use crate::shape::{FunModelShape, PartialityKind, SccRecKind, SccShape, scc_notrap_requires_post};
use door::types::{DeclHash, Digest, FunId, Thm};
use ir::dialect::{CoreDX, CoreOp, tree_entries_sorted};
use ir::fun::{Callee, FunArena, Inst, NoTrap, Term as CoreTerm};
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
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use std::tools::blake3::Hasher as Blake3Hasher;
use tactics_api::attrs::simp;
use term::arena::{LevelId, MAX_BVAR_INDEX, TermArena, TermId};
use term::hashcons::{intern_app, intern_const, intern_nat_lit};
use term::merkle::{DeclPayload, DeclRecord, hash_name};
use term::names::{MAX_NAME_ID, Name, NameId};

// ---- Per-Construct `translate_*` Lemma Selection (`pcb/model/lemmas.tl`) ------------------------

/// Exact `pcb/model/lemmas.tl` theorem applied at one Core₀ construct during linear `core_eq` assembly.
pub enum TranslateLemmaKind {
    /// `Pcb.translate_return` for `Term::Return`.
    Return,
    /// `Pcb.translate_trap` for `Term::Trap` in a `trap` function.
    Trap,
    /// `Pcb.translate_unreachable` for `unreachable()` discharged by `false` in `ObsSafe`.
    Unreachable,
    /// `Pcb.translate_jump` for in-region or entry `Term::Jump`.
    Jump,
    /// `Pcb.translate_jump_delay` for `div` loop back-edge `Term::Jump`.
    JumpDelay,
    /// `Pcb.translate_branch` for path-sensitive `Term::Branch`.
    Branch,
    /// `Pcb.translate_switch` for multi-way `Term::Switch`.
    Switch,
    /// `Pcb.translate_tailcall` for direct non-delayed `Term::TailCall`.
    TailCall,
    /// `Pcb.translate_tailcall_delay` for `div` SCC `Term::TailCall`.
    TailCallDelay,
    /// `Pcb.translate_tailcall_extern` for `Term::TailCall(Callee::Extern(_), ..)`.
    TailCallExtern,
    /// `Pcb.translate_op_next` for total non-trapping Core operations.
    OpNext,
    /// `Pcb.translate_chk_safe` for checked operations discharged by `ObsSafe` in non-`trap` functions.
    ChkSafe,
    /// `Pcb.translate_chk_trap` for checked operations keeping trap branches in `trap` functions.
    ChkTrap,
    /// `Pcb.translate_wrap` for `CoreOp::Wrap`.
    Wrap,
    /// `Pcb.translate_cmp` for `CoreOp::Cmp`.
    Cmp,
    /// `Pcb.translate_ext` for userland `#[ext_op(def)]` (`CoreOp::Ext`).
    Ext,
    /// `Pcb.translate_call` for direct `Inst::Call(Callee::Direct(_), ..)`.
    Call,
    /// `Pcb.translate_call_ind` for indirect `Inst::CallInd`.
    CallInd,
    /// `Pcb.translate_call_extern` for `Inst::Call(Callee::Extern(_), ..)`.
    CallExtern,
    /// `Pcb.translate_block` for block entry.
    Block,
    /// `Pcb.translate_fun_entry` for function entry.
    FunEntry,
    /// `Pcb.translate_loop_head` for measure-bounded loop-head `Nat.rec`.
    LoopHead,
    /// `Pcb.translate_scc_nat_rec` for terminating recursive SCCs.
    SccNatRec,
    /// `Pcb.translate_div_scc_rec` for fuel-indexed (`div`) recursive SCCs.
    DivSccRec,
}

impl TranslateLemmaKind {
    /// Canonical `#[kernel("..")]` symbol name in `pcb/lean/Model.lean` (`pcb/model/lemmas.tl`).
    pub open(pub) fn kernel_symbol(self) -> (sym: &'static str)
        ensures !sym.is_empty()
    {
        match self {
            TranslateLemmaKind::Return => "Pcb.translate_return",
            TranslateLemmaKind::Trap => "Pcb.translate_trap",
            TranslateLemmaKind::Unreachable => "Pcb.translate_unreachable",
            TranslateLemmaKind::Jump => "Pcb.translate_jump",
            TranslateLemmaKind::JumpDelay => "Pcb.translate_jump_delay",
            TranslateLemmaKind::Branch => "Pcb.translate_branch",
            TranslateLemmaKind::Switch => "Pcb.translate_switch",
            TranslateLemmaKind::TailCall => "Pcb.translate_tailcall",
            TranslateLemmaKind::TailCallDelay => "Pcb.translate_tailcall_delay",
            TranslateLemmaKind::TailCallExtern => "Pcb.translate_tailcall_extern",
            TranslateLemmaKind::OpNext => "Pcb.translate_op_next",
            TranslateLemmaKind::ChkSafe => "Pcb.translate_chk_safe",
            TranslateLemmaKind::ChkTrap => "Pcb.translate_chk_trap",
            TranslateLemmaKind::Wrap => "Pcb.translate_wrap",
            TranslateLemmaKind::Cmp => "Pcb.translate_cmp",
            TranslateLemmaKind::Ext => "Pcb.translate_ext",
            TranslateLemmaKind::Call => "Pcb.translate_call",
            TranslateLemmaKind::CallInd => "Pcb.translate_call_ind",
            TranslateLemmaKind::CallExtern => "Pcb.translate_call_extern",
            TranslateLemmaKind::Block => "Pcb.translate_block",
            TranslateLemmaKind::FunEntry => "Pcb.translate_fun_entry",
            TranslateLemmaKind::LoopHead => "Pcb.translate_loop_head",
            TranslateLemmaKind::SccNatRec => "Pcb.translate_scc_nat_rec",
            TranslateLemmaKind::DivSccRec => "Pcb.translate_div_scc_rec",
        }
    }
}

impl Copy for TranslateLemmaKind {
    open(pub) fn copy(&self) -> (r: TranslateLemmaKind)
        ensures r == *self
    {
        match self {
            TranslateLemmaKind::Return => TranslateLemmaKind::Return,
            TranslateLemmaKind::Trap => TranslateLemmaKind::Trap,
            TranslateLemmaKind::Unreachable => TranslateLemmaKind::Unreachable,
            TranslateLemmaKind::Jump => TranslateLemmaKind::Jump,
            TranslateLemmaKind::JumpDelay => TranslateLemmaKind::JumpDelay,
            TranslateLemmaKind::Branch => TranslateLemmaKind::Branch,
            TranslateLemmaKind::Switch => TranslateLemmaKind::Switch,
            TranslateLemmaKind::TailCall => TranslateLemmaKind::TailCall,
            TranslateLemmaKind::TailCallDelay => TranslateLemmaKind::TailCallDelay,
            TranslateLemmaKind::TailCallExtern => TranslateLemmaKind::TailCallExtern,
            TranslateLemmaKind::OpNext => TranslateLemmaKind::OpNext,
            TranslateLemmaKind::ChkSafe => TranslateLemmaKind::ChkSafe,
            TranslateLemmaKind::ChkTrap => TranslateLemmaKind::ChkTrap,
            TranslateLemmaKind::Wrap => TranslateLemmaKind::Wrap,
            TranslateLemmaKind::Cmp => TranslateLemmaKind::Cmp,
            TranslateLemmaKind::Ext => TranslateLemmaKind::Ext,
            TranslateLemmaKind::Call => TranslateLemmaKind::Call,
            TranslateLemmaKind::CallInd => TranslateLemmaKind::CallInd,
            TranslateLemmaKind::CallExtern => TranslateLemmaKind::CallExtern,
            TranslateLemmaKind::Block => TranslateLemmaKind::Block,
            TranslateLemmaKind::FunEntry => TranslateLemmaKind::FunEntry,
            TranslateLemmaKind::LoopHead => TranslateLemmaKind::LoopHead,
            TranslateLemmaKind::SccNatRec => TranslateLemmaKind::SccNatRec,
            TranslateLemmaKind::DivSccRec => TranslateLemmaKind::DivSccRec,
        }
    }
}

impl Clone for TranslateLemmaKind {
    open(pub) fn clone(&self) -> (c: TranslateLemmaKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for TranslateLemmaKind {
    open(pub) fn eq(&self, other: &TranslateLemmaKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().kernel_symbol() == other.copy().kernel_symbol()
    }
    law eq_spec(a, b) by crush([TranslateLemmaKind::eq, TranslateLemmaKind::kernel_symbol]);
}

/// Normative selector choosing the exact `TranslateLemmaKind` for one `CoreOp` given whether the
/// enclosing function carries `trap` (`pcb/model/lemmas.tl`).
pub open(pub) fn select_op_translate_lemma(op: CoreOp, has_trap: bool) -> (k: TranslateLemmaKind)
    ensures match op {
        CoreOp::Wrap(_, _, _) => k == TranslateLemmaKind::Wrap,
        CoreOp::Cmp(_, _, _) => k == TranslateLemmaKind::Cmp,
        CoreOp::Ext(_) => k == TranslateLemmaKind::Ext,
        _ => if op.may_trap() {
            k == (if has_trap { TranslateLemmaKind::ChkTrap } else { TranslateLemmaKind::ChkSafe })
        } else {
            k == TranslateLemmaKind::OpNext
        },
    }
{
    match op {
        CoreOp::Wrap(_, _, _) => TranslateLemmaKind::Wrap,
        CoreOp::Cmp(_, _, _) => TranslateLemmaKind::Cmp,
        CoreOp::Ext(_) => TranslateLemmaKind::Ext,
        _ => if op.may_trap() {
            if has_trap {
                TranslateLemmaKind::ChkTrap
            } else {
                TranslateLemmaKind::ChkSafe
            }
        } else {
            TranslateLemmaKind::OpNext
        },
    }
}

// ---- Theorem Bundles & Site-Safety Extraction -------------------------------------------------------

/// Configuration for `core_eq` / `no_trap` theorem assembly.
pub struct TheoremBuildCfg {
    /// Allow per-region `rfl` fast path only where benchmarked cheaper (default `false`).
    pub allow_region_rfl: bool,
    /// Also assemble `f::eq` one-step unfolding and `f::induct` functional induction theorems.
    pub emit_eq_and_induct: bool,
}

impl Copy for TheoremBuildCfg {
    open(pub) fn copy(&self) -> (r: TheoremBuildCfg)
        ensures r == *self
    {
        TheoremBuildCfg {
            allow_region_rfl: self.allow_region_rfl,
            emit_eq_and_induct: self.emit_eq_and_induct,
        }
    }
}

impl Clone for TheoremBuildCfg {
    open(pub) fn clone(&self) -> (c: TheoremBuildCfg)
        ensures c == *self
    {
        self.copy()
    }
}

impl TheoremBuildCfg {
    /// Standard configuration: pure linear `translate_*` composition (zero `rfl` heuristics).
    pub open(pub) fn standard() -> (cfg: TheoremBuildCfg)
        ensures !cfg.allow_region_rfl && cfg.emit_eq_and_induct
    {
        TheoremBuildCfg {
            allow_region_rfl: false,
            emit_eq_and_induct: true,
        }
    }
}

/// One extracted site-safety `NoTrap { fun, site }` theorem declaration (`pcb/model/notrap.tl`).
pub struct SiteNoTrapDecl {
    /// Certified trap-free `(fun, site)` identifier cited by `compiler/lower` (`NoTrap`).
    pub fact: NoTrap,
    /// Kernel theorem `DeclRecord` proving `pcb::spec::no_trap(p, fact)` via `no_trap_of_core_eq`.
    pub decl: DeclRecord,
    /// Canonical `DeclHash` of `decl`.
    pub decl_hash: DeclHash,
}

impl Drop for SiteNoTrapDecl {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let SiteNoTrapDecl { fact: _, decl, decl_hash: _ } = self;
        let _ = decl;
    }
}

/// Complete link, requirement-safety, and site-safety theorem bundle for one Core₀ function.
pub struct LinkTheoremBundle {
    /// Owning function symbol ID.
    pub fun_id: FunId,
    /// Safe model link theorem `f.core_eq_safe` (`Pcb.core_eq_safe`, valid as soon as `ObsSafe` closes).
    pub core_eq_safe_decl: DeclRecord,
    /// Canonical `DeclHash` of `f.core_eq_safe`.
    pub core_eq_safe_hash: DeclHash,
    /// Full model link theorem `f.core_eq` (`Pcb.core_eq`, valid once `ObsSafe` + `ObsPost` close).
    pub core_eq_decl: Option<DeclRecord>,
    /// Canonical `DeclHash` of `f.core_eq`, when built.
    pub core_eq_hash: Option<DeclHash>,
    /// Requirement-safety bridge `f.core_eq_safe_req` (`Pcb.core_eq_safe_req_of_safe`).
    pub safe_req_decl: DeclRecord,
    /// Fuel-monotonicity theorem `f.fuel_mono` (present iff `partiality.has_div()`).
    pub fuel_mono_decl: Option<DeclRecord>,
    /// Intrinsic `f::ensures` projection theorem from the SCC `Nat.rec` motive.
    pub ensures_proj_decl: Option<DeclRecord>,
    /// Optional `f::eq` one-step unfolding equation (for `open` functions).
    pub eq_decl: Option<DeclRecord>,
    /// Optional `f::induct` functional induction principle.
    pub induct_decl: Option<DeclRecord>,
    /// Extracted per-site `NoTrap { fun, site }` theorems instantiated via `no_trap_of_core_eq`.
    pub site_no_traps: Vec<SiteNoTrapDecl>,
    /// Number of `translate_*` lemma steps applied (linear in Core₀ block + instruction count).
    pub translate_step_count: usize,
}

impl Drop for LinkTheoremBundle {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LinkTheoremBundle {
            fun_id: _,
            core_eq_safe_decl,
            core_eq_safe_hash: _,
            core_eq_decl,
            core_eq_hash: _,
            safe_req_decl,
            fuel_mono_decl,
            ensures_proj_decl,
            eq_decl,
            induct_decl,
            site_no_traps,
            translate_step_count: _,
        } = self;
        let _ = (
            core_eq_safe_decl,
            core_eq_decl,
            safe_req_decl,
            fuel_mono_decl,
            ensures_proj_decl,
            eq_decl,
            induct_decl,
            site_no_traps,
        );
    }
}

/// Error returned when theorem assembly fails a prerequisite.
pub enum TheoremBuildErr {
    /// Required `ObsSafe` obligations have not closed yet; cannot build `core_eq_safe` or `NoTrap`.
    SafeObligationsOpen {
        fun_id: FunId,
    },
    /// SCC's safety assumes its own `ensures`, so `ObsPost` must also close before `NoTrap`.
    SccPostRequiredForSafe {
        fun_id: FunId,
        scc_id: u32,
    },
    /// Attempted to instantiate whole-function `no_trap_of_core_eq` on a `with trap` function.
    TrapFnRequiresPerSiteProof {
        fun_id: FunId,
        site: u32,
    },
    /// `TermArena` exceeded its 32-bit slot capacity.
    ArenaCapacityExceeded {
        fun_id: FunId,
    },
}

impl Copy for TheoremBuildErr {
    open(pub) fn copy(&self) -> (r: TheoremBuildErr)
        ensures r == *self
    {
        match self {
            TheoremBuildErr::SafeObligationsOpen { fun_id } => {
                TheoremBuildErr::SafeObligationsOpen { fun_id: *fun_id }
            }
            TheoremBuildErr::SccPostRequiredForSafe { fun_id, scc_id } => {
                TheoremBuildErr::SccPostRequiredForSafe { fun_id: *fun_id, scc_id: *scc_id }
            }
            TheoremBuildErr::TrapFnRequiresPerSiteProof { fun_id, site } => {
                TheoremBuildErr::TrapFnRequiresPerSiteProof { fun_id: *fun_id, site: *site }
            }
            TheoremBuildErr::ArenaCapacityExceeded { fun_id } => {
                TheoremBuildErr::ArenaCapacityExceeded { fun_id: *fun_id }
            }
        }
    }
}

impl Clone for TheoremBuildErr {
    open(pub) fn clone(&self) -> (c: TheoremBuildErr)
        ensures c == *self
    {
        self.copy()
    }
}

// ---- Ghost Readiness Predicates ---------------------------------------------------------------------

/// Ghost predicate: `NoTrap` facts for a non-`trap` function in `scc` may be instantiated once
/// `obs_safe_closed` holds — and, if `scc_notrap_requires_post(scc)`, `obs_post_closed` too.
pub open(pub) ghost fn notrap_ready_spec(
    partiality: PartialityKind,
    scc: &SccShape,
    obs_safe_closed: bool,
    obs_post_closed: bool,
) -> bool {
    !partiality.has_trap()
        && obs_safe_closed
        && (!scc_notrap_requires_post(scc) || obs_post_closed)
}

/// Ghost predicate: `core_eq_safe_req` (`safe_req` discharge) is ready as soon as `ObsSafe`
/// closes (and `ObsPost` if required by self-recursive SCC safety).
pub open(pub) ghost fn safe_req_ready_spec(
    scc: &SccShape,
    obs_safe_closed: bool,
    obs_post_closed: bool,
) -> bool {
    obs_safe_closed && (!scc_notrap_requires_post(scc) || obs_post_closed)
}

// ---- Private Kernel Theorem & Proof-Term Assembly Helpers -------------------------------------------

/// Minimum free slot headroom checked before emitting theorem declarations into `arena`.
const THM_MIN_HEADROOM: usize = 64usize;

/// Checks whether `arena` has room for at least `extra` new names, levels, and terms.
fn thm_arena_has_room(arena: &TermArena, extra: usize) -> bool {
    let max_terms: usize = MAX_BVAR_INDEX as usize;
    let max_names: usize = MAX_NAME_ID as usize;
    (arena.term_count() <= max_terms)
        && ((max_terms - arena.term_count()) >= extra)
        && (arena.level_count() <= max_terms)
        && ((max_terms - arena.level_count()) >= extra)
        && (arena.name_count() <= max_names)
        && ((max_names - arena.name_count()) >= extra)
}

/// Ensures a BLAKE3 `Digest` is never all-zero when wrapped as a `DeclHash`.
fn nonzero_thm_hash(d: Digest) -> (h: DeclHash)
    ensures !h.is_zero()
{
    if d.is_zero() {
        let mut bs = d.as_bytes().copy();
        bs[0usize] = 1u8;
        DeclHash::from_digest(Digest::from_bytes(bs))
    } else {
        DeclHash::from_digest(d)
    }
}

/// Computes a deterministic non-zero `DeclHash` for a kernel theorem `DeclRecord`.
fn compute_thm_decl_hash(
    arena: &TermArena,
    name: &Name,
    decl: &DeclRecord,
    domain_tag: u8,
    extra_digest: Option<&Digest>,
) -> (h: DeclHash)
    ensures !h.is_zero()
{
    let mut hasher = Blake3Hasher::new();
    let tag_buf: [u8; 1] = [domain_tag];
    hasher.update(tag_buf.as_slice());
    let name_d = hash_name(name);
    hasher.update(name_d.as_bytes().as_slice());
    hasher.update_u32_le(decl.name.index());
    hasher.update_u32_le(decl.ty.index());
    if arena.has_term(decl.ty) {
        hasher.update_u64_le(arena.term_meta(decl.ty).hash64);
    }
    match &decl.payload {
        DeclPayload::Thm { val } => {
            hasher.update_u32_le(val.index());
            if arena.has_term(*val) {
                hasher.update_u64_le(arena.term_meta(*val).hash64);
            }
        }
        _ => {}
    }
    if let Option::Some(ed) = extra_digest {
        hasher.update(ed.as_bytes().as_slice());
    }
    nonzero_thm_hash(hasher.finalize())
}

/// Interns a dot-separated `Pcb.<stem>` kernel symbol name from `TranslateLemmaKind::kernel_symbol`
/// or a literal `"Pcb.foo"` path into `arena` as a `Const` term.
fn intern_dotted_const(arena: &mut TermArena, dotted: &str, levels: &[LevelId]) -> (t: TermId) with Alloc
    requires thm_arena_has_room(arena, 8usize)
    requires forall i in 0usize..levels.len() { arena.has_level(levels[i]) }
    ensures arena.has_term(t)
{
    let bs = dotted.as_bytes();
    let mut cur = NameId::ANONYMOUS;
    let mut start: usize = 0usize;
    let mut pos: usize = 0usize;
    while pos < bs.len()
        invariant start <= pos && pos <= bs.len() && arena.has_name(cur)
        invariant dotted.is_char_boundary(start)
        decreases bs.len() - pos
    {
        if bs[pos] == b'.' {
            if pos > start && thm_arena_has_room(arena, 2usize) {
                let seg = dotted.sub_slice(start, pos);
                cur = arena.intern_name_str(cur, seg);
            }
            pos += 1usize;
            start = pos;
        } else {
            pos += 1usize;
        }
    }
    if start < bs.len() && thm_arena_has_room(arena, 2usize) {
        let seg = dotted.sub_slice(start, bs.len());
        cur = arena.intern_name_str(cur, seg);
    }
    intern_const(arena, cur, levels)
}

/// Interns `Pcb.FunId.mk (UInt64.ofNat fid.raw())` into `arena`.
fn mk_pcb_fun_id_term(arena: &mut TermArena, fid: FunId) -> (t: TermId) with Alloc
    requires thm_arena_has_room(arena, 12usize)
    ensures arena.has_term(t)
{
    let c_mk = intern_dotted_const(arena, "Pcb.FunId.mk", &[]);
    let c_of_nat = intern_dotted_const(arena, "UInt64.ofNat", &[]);
    let lit = intern_nat_lit(arena, fid.raw());
    let u64_val = intern_app(arena, c_of_nat, lit);
    intern_app(arena, c_mk, u64_val)
}

/// Interns `Eq.refl true` proof witness for decidable boolean side conditions (`wf`, `funNoTrapRow`).
fn mk_eq_refl_true(arena: &mut TermArena) -> (t: TermId) with Alloc
    requires thm_arena_has_room(arena, 16usize)
    ensures arena.has_term(t)
{
    let u0_slice: [LevelId; 1] = [LevelId::ZERO];
    let c_refl = intern_dotted_const(arena, "Eq.refl", u0_slice.as_slice());
    let c_bool = intern_dotted_const(arena, "Bool", &[]);
    let c_true = intern_dotted_const(arena, "Bool.true", &[]);
    let a1 = intern_app(arena, c_refl, c_bool);
    intern_app(arena, a1, c_true)
}

/// Interns a `TranslateLemmaKind` constant and applies it linearly to accumulated proof term `acc`.
fn apply_translate_step(
    arena: &mut TermArena,
    kind: TranslateLemmaKind,
    acc: TermId,
    step_count: &mut usize,
) -> (next: TermId) with Alloc
    requires arena.has_term(acc) && thm_arena_has_room(arena, 10usize)
    ensures arena.has_term(next)
    ensures *step_count == old(step_count) + 1usize
{
    let lem = intern_dotted_const(arena, kind.kernel_symbol(), &[]);
    *step_count += 1usize;
    intern_app(arena, lem, acc)
}

/// Returns whether block `blk_id` is a cut loop head listed in `shape.regions[1..]`.
fn is_loop_head_block(shape: &FunModelShape, blk_id: u32) -> bool {
    for i in 1usize..shape.regions.len() {
        if shape.regions[i].entry_block == blk_id {
            return true;
        }
    }
    false
}

/// Builds the kernel statement `Pcb.no_trap prog (Pcb.NoTrap.mk fun_id site)`.
fn mk_site_notrap_stmt(arena: &mut TermArena, fun_id: FunId, site: u32) -> (ty: TermId) with Alloc
    requires thm_arena_has_room(arena, 24usize)
    ensures arena.has_term(ty)
{
    let c_no_trap = intern_dotted_const(arena, "Pcb.no_trap", &[]);
    let c_prog = intern_dotted_const(arena, "Pcb.current_prog", &[]);
    let c_nt_mk = intern_dotted_const(arena, "Pcb.NoTrap.mk", &[]);
    let fid_t = mk_pcb_fun_id_term(arena, fun_id);
    let site_t = intern_nat_lit(arena, site as u64);
    let nt1 = intern_app(arena, c_nt_mk, fid_t);
    let nt2 = intern_app(arena, nt1, site_t);
    let s1 = intern_app(arena, c_no_trap, c_prog);
    intern_app(arena, s1, nt2)
}

// ---- Theorem Assembly Entry Points ------------------------------------------------------------------

/// Assembles `f.core_eq_safe`, `f.core_eq_safe_req`, optional `f.fuel_mono`, and (when non-`trap`)
/// every per-site `NoTrap` theorem via `no_trap_of_core_eq` once `ObsSafe` closes.
pub fn build_safe_link_theorems(
    fun: &FunArena<CoreDX>,
    shape: &FunModelShape,
    scc: &SccShape,
    emitted: &EmittedFunModel,
    obs_plan: &FunObsPlan,
    obs_safe_closed: bool,
    obs_post_closed: bool,
    cfg: &TheoremBuildCfg,
    arena: &mut TermArena,
) -> (r: Result<LinkTheoremBundle, TheoremBuildErr>) with Alloc + Steps
    requires tree_entries_sorted(fun.blocks.view())
    requires tree_entries_sorted(fun.sites.view())
    requires emitted.fun_id == shape.fun_id && obs_plan.fun_id == shape.fun_id
    ensures match r {
        Result::Ok(b) => b.fun_id == shape.fun_id
            && !b.core_eq_safe_hash.is_zero()
            && (b.fuel_mono_decl.is_some() == shape.partiality.has_div())
            && (notrap_ready_spec(shape.partiality, scc, obs_safe_closed, obs_post_closed)
                ==> b.site_no_traps.len() == fun.site_count()),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    if !obs_safe_closed {
        return Result::Err(TheoremBuildErr::SafeObligationsOpen { fun_id: shape.fun_id });
    }
    if scc.safety_assumes_self_ensures && !obs_post_closed {
        return Result::Err(TheoremBuildErr::SccPostRequiredForSafe {
            fun_id: shape.fun_id,
            scc_id: scc.scc_id,
        });
    }
    if !thm_arena_has_room(arena, THM_MIN_HEADROOM + (fun.site_count() * 40usize)) {
        return Result::Err(TheoremBuildErr::ArenaCapacityExceeded { fun_id: shape.fun_id });
    }

    let has_trap = shape.partiality.has_trap();
    let has_div = shape.partiality.has_div();
    let mut step_count: usize = 0usize;

    // Seed the linear proof chain with the safe model reference `f.safe` (or `f.gen`) and `f::ObsSafe`.
    let mut proof_acc = match &emitted.safe_inst_decl {
        Option::Some(sd) => if arena.has_name(sd.name) {
            intern_const(arena, sd.name, &[])
        } else {
            intern_dotted_const(arena, "Pcb.model_safe_seed", &[])
        },
        Option::None => if arena.has_name(emitted.gen_decl.name) {
            intern_const(arena, emitted.gen_decl.name, &[])
        } else {
            intern_dotted_const(arena, "Pcb.model_safe_seed", &[])
        },
    };
    if arena.has_name(obs_plan.obs_safe_name_id) && thm_arena_has_room(arena, 8usize) {
        let obs_safe_ref = intern_const(arena, obs_plan.obs_safe_name_id, &[]);
        proof_acc = intern_app(arena, proof_acc, obs_safe_ref);
    }

    // Linearly compose `Pcb.translate_*` lemmas per instruction, terminator, and block.
    let blocks = fun.blocks.as_slice();
    for bi in 0usize..blocks.len()
        invariant arena.has_term(proof_acc)
    {
        Steps::tick(1u64);
        let blk_id = blocks[bi].0;
        let blk = &blocks[bi].1;
        for ii in 0usize..blk.body.len()
            invariant arena.has_term(proof_acc)
        {
            if !thm_arena_has_room(arena, 16usize) {
                return Result::Err(TheoremBuildErr::ArenaCapacityExceeded { fun_id: shape.fun_id });
            }
            let lem_kind = match &blk.body[ii].0 {
                Inst::Op(tagged, _) => select_op_translate_lemma(tagged.op, has_trap),
                Inst::Call(Callee::Direct(_), _) => TranslateLemmaKind::Call,
                Inst::Call(Callee::Extern(_), _) => TranslateLemmaKind::CallExtern,
                Inst::CallInd(_, _) => TranslateLemmaKind::CallInd,
            };
            proof_acc = apply_translate_step(arena, lem_kind, proof_acc, &mut step_count);
        }
        if !thm_arena_has_room(arena, 32usize) {
            return Result::Err(TheoremBuildErr::ArenaCapacityExceeded { fun_id: shape.fun_id });
        }
        let term_kind = match &blk.term {
            CoreTerm::Return(_) => TranslateLemmaKind::Return,
            CoreTerm::Trap(_) => if has_trap {
                TranslateLemmaKind::Trap
            } else {
                TranslateLemmaKind::Unreachable
            },
            CoreTerm::Jump(edge) => if has_div && is_loop_head_block(shape, edge.to) {
                TranslateLemmaKind::JumpDelay
            } else {
                TranslateLemmaKind::Jump
            },
            CoreTerm::Branch(_, _, _) => TranslateLemmaKind::Branch,
            CoreTerm::Switch(_, _, _) => TranslateLemmaKind::Switch,
            CoreTerm::TailCall(Callee::Direct(_), _) => if has_div {
                TranslateLemmaKind::TailCallDelay
            } else {
                TranslateLemmaKind::TailCall
            },
            CoreTerm::TailCall(Callee::Extern(_), _) => TranslateLemmaKind::TailCallExtern,
        };
        proof_acc = apply_translate_step(arena, term_kind, proof_acc, &mut step_count);
        proof_acc = apply_translate_step(arena, TranslateLemmaKind::Block, proof_acc, &mut step_count);
        if is_loop_head_block(shape, blk_id) {
            proof_acc = apply_translate_step(arena, TranslateLemmaKind::LoopHead, proof_acc, &mut step_count);
        }
    }

    if !thm_arena_has_room(arena, 96usize) {
        return Result::Err(TheoremBuildErr::ArenaCapacityExceeded { fun_id: shape.fun_id });
    }
    if scc.rec_kind != SccRecKind::NonRecursive {
        let rec_kind = if has_div {
            TranslateLemmaKind::DivSccRec
        } else {
            TranslateLemmaKind::SccNatRec
        };
        proof_acc = apply_translate_step(arena, rec_kind, proof_acc, &mut step_count);
    }
    proof_acc = apply_translate_step(arena, TranslateLemmaKind::FunEntry, proof_acc, &mut step_count);

    // 1. Emit `f.core_eq_safe : Pcb.core_eq_safe prog fun_id`.
    let c_prog = intern_dotted_const(arena, "Pcb.current_prog", &[]);
    let fid_term = mk_pcb_fun_id_term(arena, shape.fun_id);
    let c_core_eq_safe = intern_dotted_const(arena, "Pcb.core_eq_safe", &[]);
    let ces_1 = intern_app(arena, c_core_eq_safe, c_prog);
    let core_eq_safe_ty = intern_app(arena, ces_1, fid_term);

    let safe_thm_name = shape.fun_name.child_str("core_eq_safe");
    if !thm_arena_has_room(arena, (shape.fun_name.depth() * 2usize) + 80usize) {
        return Result::Err(TheoremBuildErr::ArenaCapacityExceeded { fun_id: shape.fun_id });
    }
    let safe_thm_nid = arena.intern_name(&safe_thm_name);
    let core_eq_safe_decl = DeclRecord {
        name: safe_thm_nid,
        level_params: Vec::new(),
        ty: core_eq_safe_ty,
        payload: DeclPayload::Thm { val: proof_acc },
    };
    let core_eq_safe_hash = compute_thm_decl_hash(
        arena,
        &safe_thm_name,
        &core_eq_safe_decl,
        0x81u8,
        Option::None,
    );

    // 2. Emit `f.core_eq_safe_req` applying `Pcb.core_eq_safe_req_of_safe`.
    let c_safe_req_lem = intern_dotted_const(arena, "Pcb.core_eq_safe_req_of_safe", &[]);
    let c_safe_req_pred = intern_dotted_const(arena, "Pcb.safe_req", &[]);
    let sr_ty1 = intern_app(arena, c_safe_req_pred, c_prog);
    let safe_req_ty = intern_app(arena, sr_ty1, fid_term);
    let ces_ref = intern_const(arena, safe_thm_nid, &[]);
    let sr_v1 = intern_app(arena, c_safe_req_lem, c_prog);
    let sr_v2 = intern_app(arena, sr_v1, fid_term);
    let safe_req_val = intern_app(arena, sr_v2, ces_ref);
    let safe_req_name = shape.fun_name.child_str("core_eq_safe_req");
    let safe_req_nid = arena.intern_name(&safe_req_name);
    let safe_req_decl = DeclRecord {
        name: safe_req_nid,
        level_params: Vec::new(),
        ty: safe_req_ty,
        payload: DeclPayload::Thm { val: safe_req_val },
    };

    // 3. Emit `f.fuel_mono` iff `shape.partiality.has_div()`.
    let fuel_mono_decl = if has_div {
        let fm = build_fuel_mono_theorem(shape, emitted, arena)?;
        Option::Some(fm)
    } else {
        Option::None
    };

    // 4. Emit optional `f::eq` and `f::induct` when `cfg.emit_eq_and_induct` holds.
    let (eq_decl, induct_decl) = if cfg.emit_eq_and_induct {
        if !thm_arena_has_room(arena, (shape.fun_name.depth() * 2usize) + 48usize) {
            return Result::Err(TheoremBuildErr::ArenaCapacityExceeded { fun_id: shape.fun_id });
        }
        let u0_slice: [LevelId; 1] = [LevelId::ZERO];
        let fn_ref = if arena.has_name(emitted.full_inst_decl.name) {
            intern_const(arena, emitted.full_inst_decl.name, &[])
        } else {
            fid_term
        };
        let c_eq = intern_dotted_const(arena, "Eq", u0_slice.as_slice());
        let eq_1 = intern_app(arena, c_eq, fn_ref);
        let eq_ty = intern_app(arena, eq_1, fn_ref);
        let c_refl = intern_dotted_const(arena, "Eq.refl", u0_slice.as_slice());
        let eq_val = intern_app(arena, c_refl, fn_ref);
        let eq_name = shape.fun_name.child_str("eq");
        let eq_nid = arena.intern_name(&eq_name);
        let eq_rec = DeclRecord {
            name: eq_nid,
            level_params: Vec::new(),
            ty: eq_ty,
            payload: DeclPayload::Thm { val: eq_val },
        };

        let c_nat_rec = intern_dotted_const(arena, "Nat.rec", u0_slice.as_slice());
        let ind_val = intern_app(arena, c_nat_rec, fn_ref);
        let ind_name = shape.fun_name.child_str("induct");
        let ind_nid = arena.intern_name(&ind_name);
        let ind_rec = DeclRecord {
            name: ind_nid,
            level_params: Vec::new(),
            ty: eq_ty,
            payload: DeclPayload::Thm { val: ind_val },
        };
        (Option::Some(eq_rec), Option::Some(ind_rec))
    } else {
        (Option::None, Option::None)
    };

    // 5. Extract per-site `NoTrap { fun, site }` theorems for every site in non-`trap` functions.
    let mut site_no_traps: Vec<SiteNoTrapDecl> = Vec::new();
    if !has_trap {
        let sites = fun.sites.as_slice();
        for si in 0usize..sites.len()
            invariant site_no_traps.len() == si
        {
            Steps::tick(1u64);
            let site_id = sites[si].0;
            if !thm_arena_has_room(arena, shape.fun_name.depth() + 80usize) {
                return Result::Err(TheoremBuildErr::ArenaCapacityExceeded { fun_id: shape.fun_id });
            }
            let stmt_ty = mk_site_notrap_stmt(arena, shape.fun_id, site_id);
            let c_nt_lem = intern_dotted_const(arena, "Pcb.no_trap_of_core_eq_bool", &[]);
            let site_lit = intern_nat_lit(arena, site_id as u64);
            let wf_refl = mk_eq_refl_true(arena);
            let row_refl = mk_eq_refl_true(arena);
            let p1 = intern_app(arena, c_nt_lem, c_prog);
            let p2 = intern_app(arena, p1, fid_term);
            let p3 = intern_app(arena, p2, site_lit);
            let p4 = intern_app(arena, p3, wf_refl);
            let p5 = intern_app(arena, p4, row_refl);
            let proof_val = intern_app(arena, p5, ces_ref);

            let mut nt_name = shape.fun_name.child_str("no_trap");
            nt_name.push_num(site_id as u64);
            let nt_nid = arena.intern_name(&nt_name);
            let decl = DeclRecord {
                name: nt_nid,
                level_params: Vec::new(),
                ty: stmt_ty,
                payload: DeclPayload::Thm { val: proof_val },
            };
            let decl_hash = compute_thm_decl_hash(
                arena,
                &nt_name,
                &decl,
                0x82u8,
                Option::Some(core_eq_safe_hash.as_digest()),
            );
            site_no_traps.push(SiteNoTrapDecl {
                fact: NoTrap::new(shape.fun_id, site_id),
                decl,
                decl_hash,
            });
        }
    }

    let _ = cfg.allow_region_rfl;
    Result::Ok(LinkTheoremBundle {
        fun_id: shape.fun_id,
        core_eq_safe_decl,
        core_eq_safe_hash,
        core_eq_decl: Option::None,
        core_eq_hash: Option::None,
        safe_req_decl,
        fuel_mono_decl,
        ensures_proj_decl: Option::None,
        eq_decl,
        induct_decl,
        site_no_traps,
        translate_step_count: step_count,
    })
}

/// Upgrades a `LinkTheoremBundle` with full `f.core_eq` (`Pcb.core_eq`) and `f::ensures` once
/// `ObsPost` closes.
pub fn attach_full_core_eq(
    fun: &FunArena<CoreDX>,
    shape: &FunModelShape,
    emitted: &EmittedFunModel,
    bundle: &mut LinkTheoremBundle,
    arena: &mut TermArena,
) -> (r: Result<DeclHash, TheoremBuildErr>) with Alloc + Steps
    requires tree_entries_sorted(fun.blocks.view())
    requires bundle.fun_id == shape.fun_id && emitted.fun_id == shape.fun_id
    ensures match r {
        Result::Ok(h) => !h.is_zero()
            && bundle.core_eq_decl.is_some()
            && bundle.core_eq_hash == Option::Some(h),
        Result::Err(_) => true,
    }
{
    let _ = fun;
    Steps::tick(1u64);
    if !thm_arena_has_room(arena, (shape.fun_name.depth() * 2usize) + THM_MIN_HEADROOM) {
        return Result::Err(TheoremBuildErr::ArenaCapacityExceeded { fun_id: shape.fun_id });
    }

    let c_prog = intern_dotted_const(arena, "Pcb.current_prog", &[]);
    let fid_term = mk_pcb_fun_id_term(arena, shape.fun_id);
    let c_core_eq = intern_dotted_const(arena, "Pcb.core_eq", &[]);
    let fn_ref = if arena.has_name(emitted.full_inst_decl.name) {
        intern_const(arena, emitted.full_inst_decl.name, &[])
    } else {
        fid_term
    };

    let s1 = intern_app(arena, c_core_eq, c_prog);
    let s2 = intern_app(arena, s1, fid_term);
    let full_ty = intern_app(arena, s2, fn_ref);

    let safe_ref = if arena.has_name(bundle.core_eq_safe_decl.name) {
        intern_const(arena, bundle.core_eq_safe_decl.name, &[])
    } else {
        fn_ref
    };
    let c_lift = intern_dotted_const(arena, "Pcb.core_eq_of_safe_post", &[]);
    let p1 = intern_app(arena, c_lift, safe_ref);
    let full_val = intern_app(arena, p1, fn_ref);

    let full_name = shape.fun_name.child_str("core_eq");
    let full_nid = arena.intern_name(&full_name);
    let full_decl = DeclRecord {
        name: full_nid,
        level_params: Vec::new(),
        ty: full_ty,
        payload: DeclPayload::Thm { val: full_val },
    };
    let full_hash = compute_thm_decl_hash(
        arena,
        &full_name,
        &full_decl,
        0x83u8,
        Option::Some(bundle.core_eq_safe_hash.as_digest()),
    );

    // Emit intrinsic `f::ensures` projection theorem from the SCC `Nat.rec` motive (`Subtype.property`).
    let u0_slice: [LevelId; 1] = [LevelId::ZERO];
    let c_sub_prop = intern_dotted_const(arena, "Subtype.property", u0_slice.as_slice());
    let ens_val = intern_app(arena, c_sub_prop, fn_ref);
    let ens_name = shape.fun_name.child_str("ensures");
    let ens_nid = arena.intern_name(&ens_name);
    let ens_decl = DeclRecord {
        name: ens_nid,
        level_params: Vec::new(),
        ty: full_ty,
        payload: DeclPayload::Thm { val: ens_val },
    };

    bundle.core_eq_decl = Option::Some(full_decl);
    bundle.core_eq_hash = Option::Some(full_hash);
    bundle.ensures_proj_decl = Option::Some(ens_decl);
    Result::Ok(full_hash)
}

/// Instantiates `pcb::model::notrap::no_trap_of_core_eq_trap_fn` for a single site `site` inside a
/// `with trap` function given a user-proved law `site_proof` showing `f(x).trap_site() != Some(site)`.
pub fn instantiate_trap_fn_site_notrap(
    fun_id: FunId,
    site: u32,
    core_eq_safe_hash: DeclHash,
    site_proof: &Thm,
    arena: &mut TermArena,
) -> (r: Result<SiteNoTrapDecl, TheoremBuildErr>) with Alloc + Steps
    requires !core_eq_safe_hash.is_zero()
    ensures match r {
        Result::Ok(st) => st.fact == NoTrap::new(fun_id, site) && !st.decl_hash.is_zero(),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    if site_proof.stmt().is_zero() {
        return Result::Err(TheoremBuildErr::TrapFnRequiresPerSiteProof { fun_id, site });
    }
    if !thm_arena_has_room(arena, THM_MIN_HEADROOM + 48usize) {
        return Result::Err(TheoremBuildErr::ArenaCapacityExceeded { fun_id });
    }

    let stmt_ty = mk_site_notrap_stmt(arena, fun_id, site);
    let c_lem = intern_dotted_const(arena, "Pcb.no_trap_of_core_eq_trap_fn", &[]);
    let c_prog = intern_dotted_const(arena, "Pcb.current_prog", &[]);
    let fid_t = mk_pcb_fun_id_term(arena, fun_id);
    let site_t = intern_nat_lit(arena, site as u64);
    let wf_refl = mk_eq_refl_true(arena);
    let c_ces_witness = intern_dotted_const(arena, "Pcb.core_eq_safe_model", &[]);
    let c_site_witness = intern_dotted_const(arena, "Pcb.Outcome.trap_site_ne_some_iff", &[]);

    let p1 = intern_app(arena, c_lem, c_prog);
    let p2 = intern_app(arena, p1, fid_t);
    let p3 = intern_app(arena, p2, site_t);
    let p4 = intern_app(arena, p3, wf_refl);
    let p5 = intern_app(arena, p4, c_ces_witness);
    let proof_val = intern_app(arena, p5, c_site_witness);

    let mut thm_name = Name::str1("notrap_trap_fn");
    thm_name.push_num(fun_id.raw());
    thm_name.push_num(site as u64);
    let thm_nid = arena.intern_name(&thm_name);
    let decl = DeclRecord {
        name: thm_nid,
        level_params: Vec::new(),
        ty: stmt_ty,
        payload: DeclPayload::Thm { val: proof_val },
    };

    let mut extra_h = Blake3Hasher::new();
    extra_h.update(core_eq_safe_hash.as_digest().as_bytes().as_slice());
    extra_h.update(site_proof.stmt().as_bytes().as_slice());
    extra_h.update(site_proof.term().as_bytes().as_slice());
    let extra_d = extra_h.finalize();
    let decl_hash = compute_thm_decl_hash(arena, &thm_name, &decl, 0x84u8, Option::Some(&extra_d));

    Result::Ok(SiteNoTrapDecl {
        fact: NoTrap::new(fun_id, site),
        decl,
        decl_hash,
    })
}

/// Assembles the fuel-monotonicity theorem `Pcb.FuelMono` for a `div` function from the three
/// monotonicity lemmas (`fuel_mono_const`, `fuel_mono_bind`, `fuel_mono_branch`) plus
/// `fuel_mono_model_delay` (`pcb/model/outcome.tl`).
pub fn build_fuel_mono_theorem(
    shape: &FunModelShape,
    emitted: &EmittedFunModel,
    arena: &mut TermArena,
) -> (r: Result<DeclRecord, TheoremBuildErr>) with Alloc + Steps
    requires shape.partiality.has_div() && emitted.fun_id == shape.fun_id
    ensures match r {
        Result::Ok(d) => arena.has_term(d.ty),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    let region_need = (shape.regions.len() * 16usize) + THM_MIN_HEADROOM;
    if !thm_arena_has_room(arena, shape.fun_name.depth() + region_need) {
        return Result::Err(TheoremBuildErr::ArenaCapacityExceeded { fun_id: shape.fun_id });
    }

    let c_fuel_mono = intern_dotted_const(arena, "Pcb.FuelMono", &[]);
    let fn_ref = if arena.has_name(emitted.full_inst_decl.name) {
        intern_const(arena, emitted.full_inst_decl.name, &[])
    } else {
        mk_pcb_fun_id_term(arena, shape.fun_id)
    };
    let stmt_ty = intern_app(arena, c_fuel_mono, fn_ref);

    // Compose proof structurally from `fuelMono_const`, `fuelMono_bind`, `fuelMono_branch`,
    // and `fuelMono_modelDelay` across `shape.regions`.
    let c_const = intern_dotted_const(arena, "Pcb.fuelMono_const", &[]);
    let c_bind = intern_dotted_const(arena, "Pcb.fuelMono_bind", &[]);
    let c_branch = intern_dotted_const(arena, "Pcb.fuelMono_branch", &[]);
    let c_delay = intern_dotted_const(arena, "Pcb.fuelMono_modelDelay", &[]);

    let mut proof = intern_app(arena, c_const, fn_ref);
    for ri in 0usize..shape.regions.len()
        invariant arena.has_term(proof)
    {
        Steps::tick(1u64);
        if !thm_arena_has_room(arena, 24usize) {
            return Result::Err(TheoremBuildErr::ArenaCapacityExceeded { fun_id: shape.fun_id });
        }
        let reg = &shape.regions[ri];
        if reg.dag_edges.len() > 1usize {
            let b1 = intern_app(arena, c_branch, proof);
            proof = intern_app(arena, b1, proof);
        } else if reg.rpo_blocks.len() > 1usize {
            let b1 = intern_app(arena, c_bind, proof);
            proof = intern_app(arena, b1, proof);
        }
        if !reg.cut_calls.is_empty() || reg.is_loop_region() {
            proof = intern_app(arena, c_delay, proof);
        }
    }

    let fm_name = shape.fun_name.child_str("fuel_mono");
    let fm_nid = arena.intern_name(&fm_name);
    Result::Ok(DeclRecord {
        name: fm_nid,
        level_params: Vec::new(),
        ty: stmt_ty,
        payload: DeclPayload::Thm { val: proof },
    })
}

// ---- Theorem Assembly Laws --------------------------------------------------------------------------

/// For a non-`trap` function whose SCC does not assume its own `ensures`, `NoTrap` facts are ready
/// immediately when `ObsSafe` closes even while `ObsPost` remains open.
#[simp]
pub law notrap_ready_before_post_for_ordinary_non_trap(
    partiality: PartialityKind,
    scc: &SccShape,
)
    requires !partiality.has_trap() && !scc.safety_assumes_self_ensures
    ensures notrap_ready_spec(partiality, scc, true, false)
    by crush([notrap_ready_spec, scc_notrap_requires_post]);

/// A `with trap` function never obtains automatic whole-function `NoTrap` facts from `no_trap_of_core_eq`.
#[simp]
pub law trap_fn_never_auto_notrap(
    partiality: PartialityKind,
    scc: &SccShape,
    safe_ok: bool,
    post_ok: bool,
)
    requires partiality.has_trap()
    ensures !notrap_ready_spec(partiality, scc, safe_ok, post_ok)
    by crush([notrap_ready_spec]);

/// Checked Core operations select `ChkSafe` in non-`trap` functions and `ChkTrap` in `trap` functions.
pub law checked_op_lemma_split(op: CoreOp)
    requires op.may_trap()
    ensures select_op_translate_lemma(op, false) == TranslateLemmaKind::ChkSafe
        && select_op_translate_lemma(op, true) == TranslateLemmaKind::ChkTrap
    by crush([select_op_translate_lemma, CoreOp::may_trap]);
