//! Readable kernel proof-model emitter (`compiler/model/emit.tl`).
//!
//! Emits the kernel definitions for every Core₀ function, loop head, recursive SCC, and `fn main`
//! into `TermArena` and `Env`:
//! - **Loop-head functions (`f::'label`):** one kernel definition per cut head in `FunModelShape`,
//!   taking `f`'s parameters, invariant-referenced `old(p)` snapshots, live loop locals, implicit
//!   `hinv` + framed clauses (`frame`), `obs: f::Obs`, and (for `div`) `fuel: Nat`.
//! - **Linear-size CFG translation:** single-predecessor blocks inline directly into their
//!   predecessor, while multi-predecessor join blocks become `TermNode::LetE`-bound local
//!   functions.
//! - **All 4 partiality model types:** `X -> T` (`Total`), `X -> Outcome<T>` (`TrapOnly`),
//!   `Nat -> X -> Option<T>` (`DivOnly`), and `Nat -> X -> Option<Outcome<T>>` (`DivTrap`),
//!   matching `pcb/model/outcome.tl`.
//! - **Per-SCC `Nat.rec` recursors:** terminating recursion lowers to `Nat.rec` (or nested
//!   `Nat.rec` for lexicographic `decreases`, NEVER `WellFounded.fix`) carrying `ensures`
//!   intrinsically in its motive `{r: R // ens(x, r)}` so `f::ensures` is a projection and `eval` /
//!   `decide` compute cleanly.
//! - **Callee abstraction (`f.gen` + tiny instantiation units):** `f.gen` abstracts closed external
//!   callees over their `(model, contract)` interfaces and takes `(obs: f::Obs)` so laws about `f`
//!   prove and cache before `f`'s leaves close; `f.safe := f.gen(.., f.obs.safe)` yields `NoTrap`
//!   facts as soon as `ObsSafe` closes, and `f := f.gen(g, g.ensures, .., f.obs)` is a tiny unit.
//! - **`main::model`:** emits `tcb::spec::top::MainModel` for crate-root `fn main`.
//! - **Ghost erasure by construction:** ghost `let`s, `assert`s, and proof steps attach
//!   to program points in the model while Core₀ holds no ghost code except linear tokens.

use crate::dom::DomCtxForest;
use crate::obligations::{FunObsPlan, obs_partition_wf};
use crate::shape::{
    BlockPlacement, FunModelShape, JoinKind, LoopModelSig, MainModelShape, ModelParam,
    PartialityKind, RegionShape, SccRecKind, SccShape,
};
use compiler::front::hir::{HirArena, HirExprId, HirItemId, HirStmtId};
use compiler::ghost::translate::AbstractCalleeParam;
use door::types::{DeclHash, Digest, FunId, SourceSpan};
use ir::dialect::{
    Bin, CmpRel, CoreDX, CoreOp, Pt, TokPrim, TrapKind, TyIx, TyShape, Val, W,
    tree_entries_sorted,
};
use ir::fun::{Callee, Edge, FunArena, Inst, Opnd, Term as CoreTerm};
use ir::pass::Diag;
use ir::prog::ProgArena;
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
use term::arena::{BinderInfo, FVarId, LevelId, MAX_BVAR_INDEX, TermArena, TermId};
use term::build::mk_arrow;
use term::debruijn::shift;
use term::env::Env;
use term::hashcons::{
    intern_app, intern_bvar, intern_const, intern_forall_e, intern_lam, intern_let_e,
    intern_level_succ, intern_nat_lit, intern_proj, intern_sort,
};
use term::merkle::{DeclPayload, DeclRecord, ReducibilityHint, decl_key, hash_name};
use term::names::{MAX_NAME_ID, Name, NameId};

// ---- Ghost Annotation Attachments -----------------------------------------------

/// Kind of erased ghost annotation attached to a Core₀ program point for model placement.
pub enum GhostPointAnnotKind {
    /// Ghost `let` binding live only in the proof model.
    GhostLet {
        stmt: HirStmtId,
    },
    /// Inline `assert [label:] P [by J];` placed at this point.
    InlineAssert {
        stmt: HirStmtId,
    },
    /// Ghost proof/lemma call `ghost L(..);` or `ghost { .. }` block.
    GhostStep {
        expr: HirExprId,
    },
}

impl Copy for GhostPointAnnotKind {
    open(pub) fn copy(&self) -> (r: GhostPointAnnotKind)
        ensures r == *self
    {
        match self {
            GhostPointAnnotKind::GhostLet { stmt } => GhostPointAnnotKind::GhostLet { stmt: *stmt },
            GhostPointAnnotKind::InlineAssert { stmt } => GhostPointAnnotKind::InlineAssert { stmt: *stmt },
            GhostPointAnnotKind::GhostStep { expr } => GhostPointAnnotKind::GhostStep { expr: *expr },
        }
    }
}

impl Clone for GhostPointAnnotKind {
    open(pub) fn clone(&self) -> (c: GhostPointAnnotKind)
        ensures c == *self
    {
        self.copy()
    }
}

/// One ghost annotation attached to a Core₀ program point `pt` (absent from Core₀ itself).
pub struct GhostPointAnnot {
    /// Core₀ program point where the translator inserts this ghost step in the model.
    pub pt: Pt,
    /// Kind and originating HIR handle of the ghost annotation.
    pub kind: GhostPointAnnotKind,
    /// Translated kernel term placed at `pt` in `TermArena`.
    pub term: TermId,
    /// Source span for diagnostics and `--model --proofs`.
    pub span: SourceSpan,
}

impl Copy for GhostPointAnnot {
    open(pub) fn copy(&self) -> (r: GhostPointAnnot)
        ensures r == *self
    {
        GhostPointAnnot {
            pt: self.pt,
            kind: self.kind,
            term: self.term,
            span: self.span,
        }
    }
}

impl Clone for GhostPointAnnot {
    open(pub) fn clone(&self) -> (c: GhostPointAnnot)
        ensures c == *self
    {
        self.copy()
    }
}

// ---- Emitted Loop, Function, SCC, and `main::model` Records -----------------------------------------

/// Configuration governing kernel model emission.
pub struct ModelEmitCfg {
    /// Abstract closed external callees as parameters in `f.gen` (always true in prod).
    pub abstract_closed_callees: bool,
    /// Emit `f.safe := f.gen(.., f.obs.safe)` alongside `f.gen` so `NoTrap` does not wait for `ObsPost`.
    pub emit_safe_instance: bool,
    /// Emit intrinsic `ensures` in SCC `Nat.rec` motives (`{r: R // ens(x, r)}`).
    pub intrinsic_scc_ensures: bool,
}

impl Copy for ModelEmitCfg {
    open(pub) fn copy(&self) -> (r: ModelEmitCfg)
        ensures r == *self
    {
        ModelEmitCfg {
            abstract_closed_callees: self.abstract_closed_callees,
            emit_safe_instance: self.emit_safe_instance,
            intrinsic_scc_ensures: self.intrinsic_scc_ensures,
        }
    }
}

impl Clone for ModelEmitCfg {
    open(pub) fn clone(&self) -> (c: ModelEmitCfg)
        ensures c == *self
    {
        self.copy()
    }
}

impl ModelEmitCfg {
    /// Canonical production model-emission configuration.
    pub open(pub) fn standard() -> (cfg: ModelEmitCfg)
        ensures cfg.abstract_closed_callees && cfg.emit_safe_instance && cfg.intrinsic_scc_ensures
    {
        ModelEmitCfg {
            abstract_closed_callees: true,
            emit_safe_instance: true,
            intrinsic_scc_ensures: true,
        }
    }
}

/// Emitted kernel definition of one loop-head model `f::'label`.
pub struct EmittedLoopModel {
    /// Region ordinal matching `RegionShape.region_id`.
    pub region_id: u32,
    /// Core₀ loop-head block ID.
    pub head_block: u32,
    /// Structured kernel name (`find::'search`, `f::'outer::'inner`, or display-only `find::'1`).
    pub loop_name: Name,
    /// Whether this loop model is callable by path in user ghost code and laws.
    pub is_callable_in_source: bool,
    /// Kernel `DeclRecord` (`DeclPayload::Def`) emitted for this loop head.
    pub decl: DeclRecord,
    /// Canonical `DeclHash` of `decl`.
    pub decl_hash: DeclHash,
    /// Number of `let`-bound multi-predecessor join functions emitted inside this loop body.
    pub let_join_count: usize,
}

impl Drop for EmittedLoopModel {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let EmittedLoopModel {
            region_id: _,
            head_block: _,
            loop_name,
            is_callable_in_source: _,
            decl,
            decl_hash: _,
            let_join_count: _,
        } = self;
        let _ = (loop_name, decl);
    }
}

/// Complete emitted kernel model bundle for one Core₀ function.
pub struct EmittedFunModel {
    /// Core₀ function symbol ID.
    pub fun_id: FunId,
    /// Structured function name (`search::find`).
    pub fun_name: Name,
    /// Partiality shape (`Total`, `TrapOnly`, `DivOnly`, `DivTrap`).
    pub partiality: PartialityKind,
    /// Kernel declarations for every dominator-tree context `f::ctx_j` across all regions.
    pub ctx_decls: Vec<DeclRecord>,
    /// Internal kernel declarations for `f::ObsSafe`, `f::ObsPost`, and `f::Obs` (never printed).
    pub obs_decls: Vec<DeclRecord>,
    /// One emitted loop-head definition per cut head in `shape.regions[1..]`.
    pub loop_models: Vec<EmittedLoopModel>,
    /// Abstracted closed external callees parameterized on `f.gen`.
    pub abstracted_callees: Vec<AbstractCalleeParam>,
    /// Parameterized generator `f.gen(closed_callees.., obs: f::Obs)` (`DeclPayload::Def`).
    pub gen_decl: DeclRecord,
    /// Canonical `DeclHash` of `f.gen`.
    pub gen_hash: DeclHash,
    /// Safe partial instance `f.safe := f.gen(.., f.obs.safe)` for `core_eq_safe` / `NoTrap`.
    pub safe_inst_decl: Option<DeclRecord>,
    /// Tiny full instantiation unit `f := f.gen(g, g.ensures, .., f.obs)`.
    pub full_inst_decl: DeclRecord,
    /// Canonical `DeclHash` of `full_inst_decl` (`f`).
    pub full_inst_hash: DeclHash,
    /// Model interface hash (independent of closed callee bodies and `f`'s own body when closed).
    pub iface_hash: Digest,
    /// Ghost annotations placed at program points during emission.
    pub placed_annots: Vec<GhostPointAnnot>,
}

impl Drop for EmittedFunModel {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let EmittedFunModel {
            fun_id: _,
            fun_name,
            partiality: _,
            ctx_decls,
            obs_decls,
            loop_models,
            abstracted_callees,
            gen_decl,
            gen_hash: _,
            safe_inst_decl,
            full_inst_decl,
            full_inst_hash: _,
            iface_hash: _,
            placed_annots,
        } = self;
        let _ = (
            fun_name,
            ctx_decls,
            obs_decls,
            loop_models,
            abstracted_callees,
            gen_decl,
            safe_inst_decl,
            full_inst_decl,
            placed_annots,
        );
    }
}

/// Complete emitted kernel models for one strongly connected component.
pub struct EmittedSccModels {
    /// SCC ordinal matching `SccShape.scc_id`.
    pub scc_id: u32,
    /// Recursion kind (`NonRecursive`, `SelfRecursive`, `MutualRecursive`).
    pub rec_kind: SccRecKind,
    /// Shared `Nat.rec` recursor definition for recursive SCCs (`Option::None` for `NonRecursive`).
    pub scc_recursor_decl: Option<DeclRecord>,
    /// Always `false`: never emits `WellFounded.fix`.
    pub uses_well_founded_fix: bool,
    /// Emitted per-function models in canonical member order.
    pub fun_models: Vec<EmittedFunModel>,
}

impl Drop for EmittedSccModels {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let EmittedSccModels {
            scc_id: _,
            rec_kind: _,
            scc_recursor_decl,
            uses_well_founded_fix: _,
            fun_models,
        } = self;
        let _ = (scc_recursor_decl, fun_models);
    }
}

/// Emitted kernel `main::model` (`tcb::spec::top::MainModel`) definition for `fn main`.
pub struct EmittedMainModel {
    /// Core₀ `FunId` of `fn main`.
    pub main_fun: FunId,
    /// Kernel `DeclRecord` defining `main::model : MainModel`.
    pub decl: DeclRecord,
    /// Canonical `DeclHash` of `main::model`.
    pub decl_hash: DeclHash,
}

impl Drop for EmittedMainModel {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let EmittedMainModel { main_fun: _, decl, decl_hash: _ } = self;
        let _ = decl;
    }
}

/// Error returned during kernel model emission.
pub enum ModelEmitErr {
    /// Missing `FunArena` for a member listed in an `SccShape`.
    MissingSccMember {
        fun_id: FunId,
    },
    /// Required `decreases` measure was absent on a non-`div` recursive SCC.
    MissingRecursiveMeasure {
        scc_id: u32,
        fun_id: FunId,
    },
    /// `TermArena` ran out of 32-bit term/level/name capacity.
    ArenaCapacityExceeded {
        fun_id: FunId,
    },
}

impl Copy for ModelEmitErr {
    open(pub) fn copy(&self) -> (r: ModelEmitErr)
        ensures r == *self
    {
        match self {
            ModelEmitErr::MissingSccMember { fun_id } => ModelEmitErr::MissingSccMember { fun_id: *fun_id },
            ModelEmitErr::MissingRecursiveMeasure { scc_id, fun_id } => {
                ModelEmitErr::MissingRecursiveMeasure { scc_id: *scc_id, fun_id: *fun_id }
            }
            ModelEmitErr::ArenaCapacityExceeded { fun_id } => {
                ModelEmitErr::ArenaCapacityExceeded { fun_id: *fun_id }
            }
        }
    }
}

impl Clone for ModelEmitErr {
    open(pub) fn clone(&self) -> (c: ModelEmitErr)
        ensures c == *self
    {
        self.copy()
    }
}

// ---- Ghost Specifications for Model Types & `Nat.rec` Discipline ------------------------------------

/// Ghost predicate specifying the 4-row model return-type wrapper discipline:
/// `(takes_fuel, wraps_option, wraps_outcome)` uniquely determined by `PartialityKind`.
pub open(pub) ghost fn partiality_wrapper_spec(p: PartialityKind) -> (bool, bool, bool) {
    match p {
        PartialityKind::Total => (false, false, false),
        PartialityKind::TrapOnly => (false, false, true),
        PartialityKind::DivOnly => (true, true, false),
        PartialityKind::DivTrap => (true, true, true),
    }
}

/// Ghost invariant: an emitted SCC never uses `WellFounded.fix`, and has a `Nat.rec` recursor
/// iff `rec_kind != SccRecKind::NonRecursive`.
pub open(pub) ghost fn emitted_scc_wf(scc: &EmittedSccModels) -> Prop {
    !scc.uses_well_founded_fix
        && (scc.scc_recursor_decl.is_some() <==> (scc.rec_kind != SccRecKind::NonRecursive))
}

// ---- Private Kernel-Term Construction & Hashing Helpers ---------------------------------------------

/// Minimum free slot headroom checked before allocating a kernel definition in `arena`.
const EMIT_MIN_HEADROOM: usize = 64usize;

/// Checks whether `arena` has room for at least `extra` new names, levels, and terms.
fn arena_has_room(arena: &TermArena, extra: usize) -> bool {
    let max_terms: usize = MAX_BVAR_INDEX as usize;
    let max_names: usize = MAX_NAME_ID as usize;
    (arena.term_count() <= max_terms)
        && ((max_terms - arena.term_count()) >= extra)
        && (arena.level_count() <= max_terms)
        && ((max_terms - arena.level_count()) >= extra)
        && (arena.name_count() <= max_names)
        && ((max_names - arena.name_count()) >= extra)
}

/// Ensures a BLAKE3 `Digest` is never the all-zero sentinel when wrapping into `DeclHash`.
fn nonzero_decl_hash(d: Digest) -> (h: DeclHash)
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

/// Computes a deterministic non-zero `DeclHash` for a newly emitted kernel `DeclRecord`.
///
/// Uses canonical `term::merkle::decl_key` when `env` provides bindings for every referenced
/// constant; falls back to a domain-separated BLAKE3 structural digest over `(tag, name, ty, val)`
/// for freshly emitted local declarations (`f::ctx_j`, `f::'label`, `f.gen`, `main::model`) not yet
/// inserted into `env`.
fn compute_emitted_decl_hash(
    arena: &TermArena,
    env: Option<&Env>,
    name: &Name,
    decl: &DeclRecord,
    domain_tag: u8,
) -> (h: DeclHash) with Alloc
    ensures !h.is_zero()
{
    if let Option::Some(e) = env {
        if arena.has_name(decl.name) && arena.has_term(decl.ty) {
            let const_keys = e.build_const_key_table();
            if let Result::Ok(d) = decl_key(arena, decl, &const_keys) {
                return nonzero_decl_hash(d);
            }
        }
    }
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
        DeclPayload::Def { val, hints: _ } => {
            let pt: [u8; 1] = [1u8];
            hasher.update(pt.as_slice());
            hasher.update_u32_le(val.index());
            if arena.has_term(*val) {
                hasher.update_u64_le(arena.term_meta(*val).hash64);
            }
        }
        DeclPayload::Thm { val } => {
            let pt: [u8; 1] = [2u8];
            hasher.update(pt.as_slice());
            hasher.update_u32_le(val.index());
            if arena.has_term(*val) {
                hasher.update_u64_le(arena.term_meta(*val).hash64);
            }
        }
        _ => {
            let pt: [u8; 1] = [3u8];
            hasher.update(pt.as_slice());
        }
    }
    nonzero_decl_hash(hasher.finalize())
}

/// Interns a 1-segment kernel constant `Name.str(anon, seg)` with `levels`.
fn mk_const1(arena: &mut TermArena, seg: &str, levels: &[LevelId]) -> (t: TermId) with Alloc
    requires arena_has_room(arena, 4usize)
    requires forall i in 0usize..levels.len() { arena.has_level(levels[i]) }
    ensures arena.has_term(t)
{
    let nid = arena.intern_name_str(NameId::ANONYMOUS, seg);
    intern_const(arena, nid, levels)
}

/// Interns a 2-segment kernel constant `a.b` with `levels`.
fn mk_const2(arena: &mut TermArena, a: &str, b: &str, levels: &[LevelId]) -> (t: TermId) with Alloc
    requires arena_has_room(arena, 4usize)
    requires forall i in 0usize..levels.len() { arena.has_level(levels[i]) }
    ensures arena.has_term(t)
{
    let n1 = arena.intern_name_str(NameId::ANONYMOUS, a);
    let n2 = arena.intern_name_str(n1, b);
    intern_const(arena, n2, levels)
}

/// Interns a 3-segment kernel constant `a.b.c` with `levels`.
fn mk_const3(
    arena: &mut TermArena,
    a: &str,
    b: &str,
    c: &str,
    levels: &[LevelId],
) -> (t: TermId) with Alloc
    requires arena_has_room(arena, 5usize)
    requires forall i in 0usize..levels.len() { arena.has_level(levels[i]) }
    ensures arena.has_term(t)
{
    let n1 = arena.intern_name_str(NameId::ANONYMOUS, a);
    let n2 = arena.intern_name_str(n1, b);
    let n3 = arena.intern_name_str(n2, c);
    intern_const(arena, n3, levels)
}

/// Interns `PUnit.unit` as a canonical fallback value term.
fn mk_unit_val(arena: &mut TermArena) -> (t: TermId) with Alloc
    requires arena_has_room(arena, 5usize)
    ensures arena.has_term(t)
{
    let u0_slice: [LevelId; 1] = [LevelId::ZERO];
    mk_const2(arena, "PUnit", "unit", u0_slice.as_slice())
}

/// Interns `PUnit` as the canonical unit type term.
fn mk_unit_ty(arena: &mut TermArena) -> (t: TermId) with Alloc
    requires arena_has_room(arena, 5usize)
    ensures arena.has_term(t)
{
    let u0_slice: [LevelId; 1] = [LevelId::ZERO];
    mk_const1(arena, "PUnit", u0_slice.as_slice())
}

/// Interns a `CoreDX` slot type `ty_ix` from `fun.spec.types` into its kernel representation.
fn emit_core_ty_ix(
    fun: &FunArena<CoreDX>,
    ty_ix: TyIx,
    arena: &mut TermArena,
) -> (t: TermId) with Alloc
    requires arena_has_room(arena, 8usize)
    ensures arena.has_term(t)
{
    match fun.spec.types.get(ty_ix.index() as usize) {
        Option::Some(shape) => match shape {
            TyShape::Unit => mk_unit_ty(arena),
            TyShape::Bool => mk_const1(arena, "Bool", &[]),
            TyShape::Word(w) => match w {
                W::W8 => mk_const1(arena, "UInt8", &[]),
                W::W16 => mk_const1(arena, "UInt16", &[]),
                W::W32 => mk_const1(arena, "UInt32", &[]),
                W::W64 => mk_const1(arena, "UInt64", &[]),
            },
            TyShape::Ptr => mk_const1(arena, "UInt64", &[]),
            TyShape::Fn => mk_const2(arena, "Pcb", "FunId", &[]),
            TyShape::Tok => mk_const2(arena, "Pcb", "Tok", &[]),
            TyShape::Agg(_) => mk_const2(arena, "Pcb", "Val", &[]),
            TyShape::Arr(_, _) | TyShape::Slice(_) => {
                let u0_slice: [LevelId; 1] = [LevelId::ZERO];
                let list_c = mk_const1(arena, "List", u0_slice.as_slice());
                let val_c = mk_const2(arena, "Pcb", "Val", &[]);
                intern_app(arena, list_c, val_c)
            }
            TyShape::Param(idx) => {
                let base = arena.intern_name_str(NameId::ANONYMOUS, "Pcb");
                let tp = arena.intern_name_str(base, "TyParam");
                let named = arena.intern_name_num(tp, *idx as u64);
                intern_const(arena, named, &[])
            }
        },
        Option::None => mk_const2(arena, "Pcb", "Val", &[]),
    }
}

/// Builds the product return type across `ret_parts` (`PUnit` if empty, single type if 1, right-nested `Prod`).
fn build_return_tuple_ty(
    fun: &FunArena<CoreDX>,
    ret_parts: &[ModelParam],
    arena: &mut TermArena,
) -> (t: TermId) with Alloc
    requires arena_has_room(arena, (ret_parts.len() * 12usize) + 16usize)
    ensures arena.has_term(t)
{
    if ret_parts.is_empty() {
        return mk_unit_ty(arena);
    }
    let mut part_tys: Vec<TermId> = Vec::with_capacity(ret_parts.len());
    for i in 0usize..ret_parts.len()
        invariant part_tys.len() == i
    {
        if arena_has_room(arena, 12usize) {
            part_tys.push(emit_core_ty_ix(fun, ret_parts[i].core_ty, arena));
        }
    }
    if part_tys.is_empty() {
        return mk_unit_ty(arena);
    }
    let mut cur = part_tys[part_tys.len() - 1usize];
    let mut rem = part_tys.len() - 1usize;
    let u0_pair: [LevelId; 2] = [LevelId::ZERO, LevelId::ZERO];
    while rem > 0usize
        invariant rem < part_tys.len() && arena.has_term(cur)
        decreases rem
    {
        rem -= 1usize;
        if !arena_has_room(arena, 8usize) {
            break;
        }
        let prod_c = mk_const1(arena, "Prod", u0_pair.as_slice());
        let p1 = intern_app(arena, prod_c, part_tys[rem]);
        cur = intern_app(arena, p1, cur);
    }
    cur
}

/// Translates a `CoreDX` literal `Val` into a closed kernel term in `arena`.
fn emit_core_val(v: &Val, arena: &mut TermArena) -> (t: TermId) with Alloc
    requires arena_has_room(arena, 12usize)
    ensures arena.has_term(t)
{
    match v {
        Val::Unit => mk_unit_val(arena),
        Val::Bool(b) => {
            if *b {
                mk_const2(arena, "Bool", "true", &[])
            } else {
                mk_const2(arena, "Bool", "false", &[])
            }
        }
        Val::Word(w, raw) => {
            let ty_name = match w {
                W::W8 => "UInt8",
                W::W16 => "UInt16",
                W::W32 => "UInt32",
                W::W64 => "UInt64",
            };
            let of_nat = mk_const2(arena, ty_name, "ofNat", &[]);
            let lit = intern_nat_lit(arena, *raw);
            intern_app(arena, of_nat, lit)
        }
        Val::Ptr(addr) => {
            let of_nat = mk_const2(arena, "UInt64", "ofNat", &[]);
            let lit = intern_nat_lit(arena, *addr);
            intern_app(arena, of_nat, lit)
        }
        Val::Fn(fid) => {
            let mk_fn = mk_const3(arena, "Pcb", "FunId", "mk", &[]);
            let u64_of_nat = mk_const2(arena, "UInt64", "ofNat", &[]);
            let lit = intern_nat_lit(arena, fid.raw());
            let w64 = intern_app(arena, u64_of_nat, lit);
            intern_app(arena, mk_fn, w64)
        }
        Val::Agg(tag, _) => {
            let mk_agg = mk_const3(arena, "Pcb", "Val", "agg", &[]);
            let lit = intern_nat_lit(arena, *tag);
            intern_app(arena, mk_agg, lit)
        }
        Val::Arr(_) => mk_const3(arena, "Pcb", "Val", "arr", &[]),
        Val::Tok(_) => mk_const3(arena, "Pcb", "Tok", "empty", &[]),
    }
}

/// Translates a `CoreDX` block operand `Opnd<CoreDX>` under current block-local de Bruijn layout.
fn emit_core_opnd(
    opnd: &Opnd<CoreDX>,
    res_depth: u32,
    param_count: u32,
    arena: &mut TermArena,
) -> (t: TermId) with Alloc
    requires arena_has_room(arena, 12usize)
    ensures arena.has_term(t)
{
    match opnd {
        Opnd::Param(k) => {
            let idx = if *k < param_count {
                res_depth.wrapping_add((param_count - 1u32) - *k)
            } else {
                res_depth.wrapping_add(*k)
            };
            let safe_idx = if idx <= MAX_BVAR_INDEX { idx } else { 0u32 };
            intern_bvar(arena, safe_idx)
        }
        Opnd::Res(k) => {
            let idx = if *k < res_depth {
                (res_depth - 1u32) - *k
            } else {
                0u32
            };
            let safe_idx = if idx <= MAX_BVAR_INDEX { idx } else { 0u32 };
            intern_bvar(arena, safe_idx)
        }
        Opnd::Lit(v) => emit_core_val(v, arena),
    }
}

/// Returns the kernel `Pcb` operator head constant name for a `CoreOp`.
fn core_op_kernel_stem(op: CoreOp) -> &'static str {
    match op {
        CoreOp::Wrap(b, _, _) | CoreOp::Chk(b, _, _) => match b {
            Bin::Add => "word_add",
            Bin::Sub => "word_sub",
            Bin::Mul => "word_mul",
            Bin::Div => "word_div",
            Bin::Rem => "word_rem",
            Bin::And => "word_and",
            Bin::Or => "word_or",
            Bin::Xor => "word_xor",
            Bin::Shl => "word_shl",
            Bin::Shr => "word_shr",
        },
        CoreOp::Cmp(rel, _, _) => match rel {
            CmpRel::Eq => "word_eq",
            CmpRel::Ne => "word_ne",
            CmpRel::Lt => "word_lt",
            CmpRel::Le => "word_le",
        },
        CoreOp::Widen(_, _, _) => "word_widen",
        CoreOp::Trunc(_, _, _) => "word_trunc",
        CoreOp::Narrow(_, _, _, _) => "word_narrow",
        CoreOp::Not(_) => "word_not",
        CoreOp::BNot => "bool_not",
        CoreOp::Select => "select",
        CoreOp::Make(_, _) => "agg_make",
        CoreOp::Get(_) => "agg_get",
        CoreOp::Take(_) => "agg_take",
        CoreOp::Tag => "agg_tag",
        CoreOp::SetField(_) => "agg_set",
        CoreOp::ArrSplat(_) => "arr_splat",
        CoreOp::Index => "index_chk",
        CoreOp::Update => "update_chk",
        CoreOp::IndexU(_) => "index_unchecked",
        CoreOp::UpdateU(_) => "update_unchecked",
        CoreOp::Len => "slice_len",
        CoreOp::SubSlice => "sub_slice",
        CoreOp::Load(_) => "ptr_load",
        CoreOp::Store(_) => "ptr_store",
        CoreOp::PtrAdd(_) => "ptr_add",
        CoreOp::TokOp(tp) => match tp {
            TokPrim::Split(_) => "tok_split",
            TokPrim::Join => "tok_join",
            TokPrim::Take(_) => "tok_take",
            TokPrim::PutElem(_) => "tok_put",
            TokPrim::Freeze => "tok_freeze",
            TokPrim::Thaw => "tok_thaw",
        },
        CoreOp::SliceOf(_) => "tok_slice_of",
        CoreOp::FnRef(_) => "fn_ref",
        CoreOp::Ext(_) => "ext_op",
    }
}

/// Returns the kernel `Pcb.TrapKind` constructor name for `k`.
fn trap_kind_ctor_str(k: TrapKind) -> &'static str {
    match k {
        TrapKind::Overflow => "Overflow",
        TrapKind::Bounds => "Bounds",
        TrapKind::DivZero => "DivZero",
        TrapKind::Narrow => "Narrow",
        TrapKind::Unreachable => "Unreachable",
        TrapKind::Requires => "Requires",
        TrapKind::Abort(_) => "Abort",
    }
}

/// Finds the `ObsSafe` field index matching Core₀ program point `pt`, if any.
fn find_safe_site_index(obs_plan: &FunObsPlan, pt: Pt) -> Option<u32> {
    for i in 0usize..obs_plan.safe_sites.len() {
        if let Option::Some(site_pt) = obs_plan.safe_sites[i].core_pt {
            if site_pt == pt && i <= (MAX_BVAR_INDEX as usize) {
                return Option::Some(u32::narrow(i));
            }
        }
    }
    Option::None
}

/// Translates one Core₀ instruction into its kernel RHS expression, attaching its `obs.safe`
/// projection argument when `pt` has an associated `ObsSafe` obligation.
fn emit_core_inst_rhs(
    inst: &Inst<CoreDX>,
    pt: Pt,
    res_depth: u32,
    param_count: u32,
    obs_plan: &FunObsPlan,
    arena: &mut TermArena,
) -> (t: TermId) with Alloc
    requires arena_has_room(arena, 24usize)
    ensures arena.has_term(t)
{
    let mut head = match inst {
        Inst::Op(tagged, _) => {
            let stem = core_op_kernel_stem(tagged.op);
            mk_const2(arena, "Pcb", stem, &[])
        }
        Inst::Call(callee, _) => match callee {
            Callee::Direct(fid) => {
                let base = arena.intern_name_str(NameId::ANONYMOUS, "fn");
                let nid = arena.intern_name_num(base, fid.raw());
                intern_const(arena, nid, &[])
            }
            Callee::Extern(eid) => {
                let base = arena.intern_name_str(NameId::ANONYMOUS, "extern");
                let nid = arena.intern_name_num(base, eid.raw());
                intern_const(arena, nid, &[])
            }
        },
        Inst::CallInd(target, _) => emit_core_opnd(target, res_depth, param_count, arena),
    };
    let args = inst.args_slice();
    for i in 0usize..args.len()
        invariant arena.has_term(head)
    {
        if !arena_has_room(arena, 16usize) {
            break;
        }
        let a_term = emit_core_opnd(&args[i], res_depth, param_count, arena);
        head = intern_app(arena, head, a_term);
    }
    if !obs_plan.partiality.has_trap() {
        if let Option::Some(site_idx) = find_safe_site_index(obs_plan, pt) {
            if arena_has_room(arena, 12usize) && arena.has_name(obs_plan.obs_safe_name_id) {
                let obs_safe_ref = intern_const(arena, obs_plan.obs_safe_name_id, &[]);
                let proof_proj = intern_proj(arena, obs_plan.obs_safe_name_id, site_idx, obs_safe_ref);
                head = intern_app(arena, head, proof_proj);
            }
        }
    }
    head
}

/// Wraps a return value term according to `partiality` (`Total`, `TrapOnly`, `DivOnly`, `DivTrap`).
fn wrap_return_value(
    val: TermId,
    partiality: PartialityKind,
    arena: &mut TermArena,
) -> (t: TermId) with Alloc
    requires arena.has_term(val) && arena_has_room(arena, 16usize)
    ensures arena.has_term(t)
{
    let mut cur = val;
    if partiality.has_trap() {
        let u0_slice: [LevelId; 1] = [LevelId::ZERO];
        let ok_c = mk_const3(arena, "Pcb", "Outcome", "ok", u0_slice.as_slice());
        cur = intern_app(arena, ok_c, cur);
    }
    if partiality.has_div() {
        let u0_slice: [LevelId; 1] = [LevelId::ZERO];
        let some_c = mk_const2(arena, "Option", "some", u0_slice.as_slice());
        cur = intern_app(arena, some_c, cur);
    }
    cur
}

/// Looks up block `blk_id`'s index in `region.rpo_blocks`.
fn find_rpo_index(region: &RegionShape, blk_id: u32) -> Option<usize> {
    for i in 0usize..region.rpo_blocks.len() {
        if region.rpo_blocks[i] == blk_id {
            return Option::Some(i);
        }
    }
    Option::None
}

/// Returns whether block index `rpo_idx` in `region` is a `MultiPredLetBind` join block.
fn is_let_bound_join(region: &RegionShape, rpo_idx: usize) -> bool {
    if rpo_idx < region.placements.len() {
        match region.placements[rpo_idx] {
            BlockPlacement::Interior(JoinKind::MultiPredLetBind { .. }) => true,
            _ => false,
        }
    } else {
        false
    }
}

/// Emits an edge transfer to target `edge.to`:
/// - in-region `SinglePredInline` blocks inline their translated body directly;
/// - in-region `MultiPredLetBind` blocks call their `let`-bound local join function;
/// - cut-crossing edges emit a call to the target loop head `cut_<to>`.
fn emit_edge_transfer(
    edge: &Edge<CoreDX>,
    region: &RegionShape,
    block_terms: &[Option<TermId>],
    res_depth: u32,
    param_count: u32,
    arena: &mut TermArena,
) -> (t: TermId) with Alloc
    requires arena_has_room(arena, 24usize)
    ensures arena.has_term(t)
{
    let mut callee = match find_rpo_index(region, edge.to) {
        Option::Some(target_idx) => {
            if is_let_bound_join(region, target_idx) {
                let join_ns = arena.intern_name_str(NameId::ANONYMOUS, "join");
                let join_id = arena.intern_name_num(join_ns, edge.to as u64);
                intern_const(arena, join_id, &[])
            } else if target_idx < block_terms.len() {
                match block_terms[target_idx] {
                    Option::Some(inlined) => {
                        if arena.has_term(inlined) {
                            inlined
                        } else {
                            mk_unit_val(arena)
                        }
                    }
                    Option::None => mk_unit_val(arena),
                }
            } else {
                mk_unit_val(arena)
            }
        }
        Option::None => {
            let cut_ns = arena.intern_name_str(NameId::ANONYMOUS, "loop");
            let cut_id = arena.intern_name_num(cut_ns, edge.to as u64);
            intern_const(arena, cut_id, &[])
        }
    };
    for i in 0usize..edge.args.len()
        invariant arena.has_term(callee)
    {
        if !arena_has_room(arena, 16usize) {
            break;
        }
        let arg_t = emit_core_opnd(&edge.args[i], res_depth, param_count, arena);
        callee = intern_app(arena, callee, arg_t);
    }
    callee
}

// ---- Model Emission Entry Points --------------------------------------------------------------------

/// Builds the kernel model type term for one of the 4 partiality shapes (`X -> T`, `X -> Outcome<T>`,
/// `Nat -> X -> Option<T>`, `Nat -> X -> Option<Outcome<T>>`) inside `arena`.
pub fn build_partiality_model_ty(
    arena: &mut TermArena,
    partiality: PartialityKind,
    domain_tys: &[TermId],
    ret_ty: TermId,
) -> (ty: TermId) with Alloc + Steps
    requires arena.has_term(ret_ty)
    requires forall i in 0usize..domain_tys.len() { arena.has_term(domain_tys[i]) }
    ensures arena.has_term(ty)
{
    Steps::tick(1u64);
    let mut cur = ret_ty;
    let u0_slice: [LevelId; 1] = [LevelId::ZERO];
    if partiality.has_trap() && arena_has_room(arena, 8usize) {
        let outcome_c = mk_const2(arena, "Pcb", "Outcome", u0_slice.as_slice());
        cur = intern_app(arena, outcome_c, cur);
    }
    if partiality.has_div() && arena_has_room(arena, 8usize) {
        let opt_c = mk_const1(arena, "Option", u0_slice.as_slice());
        cur = intern_app(arena, opt_c, cur);
    }
    let mut rem = domain_tys.len();
    while rem > 0usize
        invariant rem <= domain_tys.len() && arena.has_term(cur)
        decreases rem
    {
        rem -= 1usize;
        Steps::tick(1u64);
        if !arena_has_room(arena, 8usize) {
            break;
        }
        let dom = domain_tys[rem];
        if arena.has_term(dom) {
            if let Result::Ok(arrow) = mk_arrow(arena, dom, cur) {
                cur = arrow;
            }
        }
    }
    if partiality.has_div() && arena_has_room(arena, 12usize) {
        let nat_c = mk_const1(arena, "Nat", &[]);
        let fuel_name = arena.intern_name_str(NameId::ANONYMOUS, "fuel");
        if let Result::Ok(lifted) = shift(arena, cur, 1u32, 0u32) {
            if arena_has_room(arena, 4usize) {
                cur = intern_forall_e(arena, fuel_name, BinderInfo::Default, nat_c, lifted);
            }
        }
    }
    cur
}

/// Emits one acyclic region body into `arena`, inlining every `SinglePredInline` block into its
/// unique predecessor and `TermNode::LetE`-binding every `MultiPredLetBind` join function.
pub fn emit_region_body(
    fun: &FunArena<CoreDX>,
    region: &RegionShape,
    dom_forest: &DomCtxForest,
    obs_plan: &FunObsPlan,
    annots: &[GhostPointAnnot],
    arena: &mut TermArena,
) -> (body_term: TermId) with Alloc + Steps
    requires tree_entries_sorted(fun.blocks.view())
    requires obs_partition_wf(obs_plan)
    ensures arena.has_term(body_term)
{
    let _ = dom_forest;
    Steps::tick(1u64);
    let n_blocks = region.rpo_blocks.len();
    if n_blocks == 0usize || !arena_has_room(arena, EMIT_MIN_HEADROOM) {
        if arena.term_count() > 0usize {
            return TermId::from_raw(0u32);
        }
        let u0_slice: [LevelId; 1] = [LevelId::ZERO];
        let punit = arena.intern_name_str(NameId::ANONYMOUS, "PUnit");
        let unit = arena.intern_name_str(punit, "unit");
        return intern_const(arena, unit, u0_slice.as_slice());
    }

    let mut block_terms: Vec<Option<TermId>> = Vec::with_capacity(n_blocks);
    for _i in 0usize..n_blocks {
        block_terms.push(Option::None);
    }

    // Translate blocks in reverse RPO order so every in-region successor is ready before its predecessor.
    let mut rev = n_blocks;
    while rev > 0usize
        invariant rev <= n_blocks && block_terms.len() == n_blocks
        decreases rev
    {
        rev -= 1usize;
        Steps::tick(1u64);
        if !arena_has_room(arena, 32usize) {
            break;
        }
        let blk_id = region.rpo_blocks[rev];
        let Option::Some(blk) = fun.block(blk_id) else {
            block_terms[rev] = Option::Some(mk_unit_val(arena));
            continue;
        };
        let param_count = u32::truncate(blk.params.len());
        let total_res = u32::truncate(blk.total_results());

        let mut cur_term = match &blk.term {
            CoreTerm::Return(vals) => {
                let ret_val = if vals.is_empty() {
                    mk_unit_val(arena)
                } else if vals.len() == 1usize {
                    emit_core_opnd(&vals[0usize], total_res, param_count, arena)
                } else {
                    let mut tuple_cur = emit_core_opnd(&vals[vals.len() - 1usize], total_res, param_count, arena);
                    let mut r_idx = vals.len() - 1usize;
                    let u0_pair: [LevelId; 2] = [LevelId::ZERO, LevelId::ZERO];
                    while r_idx > 0usize
                        invariant r_idx < vals.len() && arena.has_term(tuple_cur)
                        decreases r_idx
                    {
                        r_idx -= 1usize;
                        if !arena_has_room(arena, 16usize) {
                            break;
                        }
                        let elem = emit_core_opnd(&vals[r_idx], total_res, param_count, arena);
                        let mk_prod = mk_const2(arena, "Prod", "mk", u0_pair.as_slice());
                        let p1 = intern_app(arena, mk_prod, elem);
                        tuple_cur = intern_app(arena, p1, tuple_cur);
                    }
                    tuple_cur
                };
                if arena_has_room(arena, 16usize) {
                    wrap_return_value(ret_val, obs_plan.partiality, arena)
                } else {
                    ret_val
                }
            }
            CoreTerm::Trap(code) => {
                let u0_slice: [LevelId; 1] = [LevelId::ZERO];
                let trap_c = mk_const3(arena, "Pcb", "Outcome", "trap", u0_slice.as_slice());
                let tc_mk = mk_const3(arena, "Pcb", "TrapCode", "mk", &[]);
                let tk_c = mk_const3(arena, "Pcb", "TrapKind", trap_kind_ctor_str(code.kind), &[]);
                let fid_lit = intern_nat_lit(arena, code.fun.raw());
                let site_lit = intern_nat_lit(arena, code.site as u64);
                let tc1 = intern_app(arena, tc_mk, tk_c);
                let tc2 = intern_app(arena, tc1, fid_lit);
                let tc3 = intern_app(arena, tc2, site_lit);
                let trapped = intern_app(arena, trap_c, tc3);
                if obs_plan.partiality.has_div() && arena_has_room(arena, 8usize) {
                    let some_c = mk_const2(arena, "Option", "some", u0_slice.as_slice());
                    intern_app(arena, some_c, trapped)
                } else {
                    trapped
                }
            }
            CoreTerm::Jump(edge) => {
                emit_edge_transfer(edge, region, block_terms.as_slice(), total_res, param_count, arena)
            }
            CoreTerm::Branch(cond, t_edge, f_edge) => {
                let c_term = emit_core_opnd(cond, total_res, param_count, arena);
                let t_term = if arena_has_room(arena, 24usize) {
                    emit_edge_transfer(t_edge, region, block_terms.as_slice(), total_res, param_count, arena)
                } else {
                    c_term
                };
                let f_term = if arena_has_room(arena, 24usize) {
                    emit_edge_transfer(f_edge, region, block_terms.as_slice(), total_res, param_count, arena)
                } else {
                    t_term
                };
                if arena_has_room(arena, 12usize) {
                    let u0_slice: [LevelId; 1] = [LevelId::ZERO];
                    let cond_c = mk_const1(arena, "cond", u0_slice.as_slice());
                    let a1 = intern_app(arena, cond_c, c_term);
                    let a2 = intern_app(arena, a1, t_term);
                    intern_app(arena, a2, f_term)
                } else {
                    t_term
                }
            }
            CoreTerm::Switch(scrut, cases, def_edge) => {
                let s_term = emit_core_opnd(scrut, total_res, param_count, arena);
                let mut acc = if arena_has_room(arena, 24usize) {
                    emit_edge_transfer(def_edge, region, block_terms.as_slice(), total_res, param_count, arena)
                } else {
                    s_term
                };
                let entries = cases.as_slice();
                let mut ci = entries.len();
                while ci > 0usize
                    invariant ci <= entries.len() && arena.has_term(acc)
                    decreases ci
                {
                    ci -= 1usize;
                    if !arena_has_room(arena, 32usize) {
                        break;
                    }
                    let arm_val = intern_nat_lit(arena, entries[ci].0);
                    let arm_body = emit_edge_transfer(
                        &entries[ci].1,
                        region,
                        block_terms.as_slice(),
                        total_res,
                        param_count,
                        arena,
                    );
                    let eq_c = mk_const2(arena, "BEq", "beq", &[]);
                    let e1 = intern_app(arena, eq_c, s_term);
                    let cmp = intern_app(arena, e1, arm_val);
                    let u0_slice: [LevelId; 1] = [LevelId::ZERO];
                    let cond_c = mk_const1(arena, "cond", u0_slice.as_slice());
                    let a1 = intern_app(arena, cond_c, cmp);
                    let a2 = intern_app(arena, a1, arm_body);
                    acc = intern_app(arena, a2, acc);
                }
                acc
            }
            CoreTerm::TailCall(callee, args) => {
                let mut call_t = match callee {
                    Callee::Direct(fid) => {
                        let base = arena.intern_name_str(NameId::ANONYMOUS, "fn");
                        let nid = arena.intern_name_num(base, fid.raw());
                        intern_const(arena, nid, &[])
                    }
                    Callee::Extern(eid) => {
                        let base = arena.intern_name_str(NameId::ANONYMOUS, "extern");
                        let nid = arena.intern_name_num(base, eid.raw());
                        intern_const(arena, nid, &[])
                    }
                };
                for ai in 0usize..args.len()
                    invariant arena.has_term(call_t)
                {
                    if !arena_has_room(arena, 16usize) {
                        break;
                    }
                    let a_t = emit_core_opnd(&args[ai], total_res, param_count, arena);
                    call_t = intern_app(arena, call_t, a_t);
                }
                call_t
            }
        };

        // Fold straight-line instructions backwards with `TermNode::LetE` and attach point ghost steps.
        let mut inst_idx = blk.body.len();
        let mut cur_res_depth = total_res;
        while inst_idx > 0usize
            invariant inst_idx <= blk.body.len() && arena.has_term(cur_term)
            decreases inst_idx
        {
            inst_idx -= 1usize;
            Steps::tick(1u64);
            let res_count = u32::truncate(blk.body[inst_idx].1.len());
            if cur_res_depth >= res_count {
                cur_res_depth -= res_count;
            } else {
                cur_res_depth = 0u32;
            }
            let pt = Pt::new(blk_id, u32::truncate(inst_idx));

            // Place any erased ghost annotations attached to program point `pt`.
            for ai in 0usize..annots.len()
                invariant arena.has_term(cur_term)
            {
                if annots[ai].pt == pt && arena.has_term(annots[ai].term) && arena_has_room(arena, 12usize) {
                    let g_name = arena.intern_name_str(NameId::ANONYMOUS, "ghost_step");
                    let prop_ty = intern_sort(arena, LevelId::ZERO);
                    if let Result::Ok(lifted_body) = shift(arena, cur_term, 1u32, 0u32) {
                        if arena_has_room(arena, 4usize) {
                            cur_term = intern_let_e(arena, g_name, prop_ty, annots[ai].term, lifted_body);
                        }
                    }
                }
            }

            if !arena_has_room(arena, 32usize) {
                break;
            }
            let rhs = emit_core_inst_rhs(&blk.body[inst_idx].0, pt, cur_res_depth, param_count, obs_plan, arena);
            let bind_ty = if !blk.body[inst_idx].1.is_empty() {
                emit_core_ty_ix(fun, blk.body[inst_idx].1[0usize], arena)
            } else {
                mk_unit_ty(arena)
            };
            let v_ns = arena.intern_name_str(NameId::ANONYMOUS, "v");
            let v_name = arena.intern_name_num(v_ns, inst_idx as u64);
            if arena_has_room(arena, 4usize) {
                cur_term = intern_let_e(arena, v_name, bind_ty, rhs, cur_term);
            }
        }

        // Wrap non-entry block parameters as lambdas so callers / let-bound joins apply edge arguments.
        if rev > 0usize {
            let mut pi = blk.params.len();
            while pi > 0usize
                invariant pi <= blk.params.len() && arena.has_term(cur_term)
                decreases pi
            {
                pi -= 1usize;
                if !arena_has_room(arena, 12usize) {
                    break;
                }
                let p_ty = emit_core_ty_ix(fun, blk.params[pi], arena);
                let p_ns = arena.intern_name_str(NameId::ANONYMOUS, "p");
                let p_name = arena.intern_name_num(p_ns, pi as u64);
                cur_term = intern_lam(arena, p_name, BinderInfo::Default, p_ty, cur_term);
            }
        }

        block_terms[rev] = Option::Some(cur_term);
    }

    let mut entry_body = match block_terms[0usize] {
        Option::Some(t) => if arena.has_term(t) {
            t
        } else if arena_has_room(arena, 5usize) {
            mk_unit_val(arena)
        } else {
            TermId::from_raw(0u32)
        },
        Option::None => if arena_has_room(arena, 5usize) {
            mk_unit_val(arena)
        } else {
            TermId::from_raw(0u32)
        },
    };

    // Bind every `MultiPredLetBind` join block once at region scope via `TermNode::LetE` (linear size).
    let mut ji = n_blocks;
    while ji > 1usize
        invariant ji <= n_blocks && arena.has_term(entry_body)
        decreases ji
    {
        ji -= 1usize;
        if is_let_bound_join(region, ji) && arena_has_room(arena, 16usize) {
            if let Option::Some(join_val) = block_terms[ji] {
                if arena.has_term(join_val) {
                    let join_blk_id = region.rpo_blocks[ji];
                    let join_ns = arena.intern_name_str(NameId::ANONYMOUS, "join");
                    let join_name = arena.intern_name_num(join_ns, join_blk_id as u64);
                    let join_ty = mk_const2(arena, "Pcb", "Val", &[]);
                    if let Result::Ok(lifted) = shift(arena, entry_body, 1u32, 0u32) {
                        if arena_has_room(arena, 4usize) {
                            entry_body = intern_let_e(arena, join_name, join_ty, join_val, lifted);
                        }
                    }
                }
            }
        }
    }

    entry_body
}

/// Emits one loop-head model `f::'label` as a closed kernel `DeclRecord` (`DeclPayload::Def`).
pub fn emit_loop_model(
    fun: &FunArena<CoreDX>,
    region: &RegionShape,
    loop_sig: &LoopModelSig,
    dom_forest: &DomCtxForest,
    obs_plan: &FunObsPlan,
    annots: &[GhostPointAnnot],
    arena: &mut TermArena,
) -> (r: Result<EmittedLoopModel, ModelEmitErr>) with Alloc + Steps
    requires tree_entries_sorted(fun.blocks.view())
    requires obs_partition_wf(obs_plan)
    ensures match r {
        Result::Ok(lm) => lm.region_id == region.region_id
            && lm.head_block == loop_sig.head_block
            && lm.is_callable_in_source == loop_sig.is_callable_in_source
            && !lm.decl_hash.is_zero(),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    let total_params = loop_sig.fn_params.len()
        + loop_sig.old_snapshots.len()
        + loop_sig.loop_locals.len();
    let needed = (total_params * 16usize) + (loop_sig.ret_parts.len() * 12usize) + EMIT_MIN_HEADROOM;
    if !arena_has_room(arena, needed) {
        return Result::Err(ModelEmitErr::ArenaCapacityExceeded { fun_id: obs_plan.fun_id });
    }

    let mut let_join_count: usize = 0usize;
    for i in 0usize..region.placements.len() {
        match region.placements[i] {
            BlockPlacement::Interior(JoinKind::MultiPredLetBind { .. }) => {
                let_join_count += 1usize;
            }
            _ => {}
        }
    }

    let raw_body = emit_region_body(fun, region, dom_forest, obs_plan, annots, arena);
    if !arena_has_room(arena, (total_params * 16usize) + (loop_sig.ret_parts.len() * 12usize) + 64usize) {
        return Result::Err(ModelEmitErr::ArenaCapacityExceeded { fun_id: obs_plan.fun_id });
    }

    // Collect explicit parameter types and display names in canonical order:
    // fn_params -> old_snapshots -> loop_locals.
    let mut dom_tys: Vec<TermId> = Vec::with_capacity(total_params + 1usize);
    let mut dom_names: Vec<NameId> = Vec::with_capacity(total_params + 1usize);
    for i in 0usize..loop_sig.fn_params.len() {
        dom_tys.push(emit_core_ty_ix(fun, loop_sig.fn_params[i].core_ty, arena));
        dom_names.push(arena.intern_name_str(NameId::ANONYMOUS, loop_sig.fn_params[i].display_name.as_str()));
    }
    for i in 0usize..loop_sig.old_snapshots.len() {
        dom_tys.push(emit_core_ty_ix(fun, loop_sig.old_snapshots[i].core_ty, arena));
        dom_names.push(arena.intern_name_str(NameId::ANONYMOUS, loop_sig.old_snapshots[i].display_name.as_str()));
    }
    for i in 0usize..loop_sig.loop_locals.len() {
        dom_tys.push(emit_core_ty_ix(fun, loop_sig.loop_locals[i].core_ty, arena));
        dom_names.push(arena.intern_name_str(NameId::ANONYMOUS, loop_sig.loop_locals[i].display_name.as_str()));
    }
    if arena.has_term(obs_plan.obs_ty) {
        dom_tys.push(obs_plan.obs_ty);
        dom_names.push(arena.intern_name_str(NameId::ANONYMOUS, "obs"));
    }

    let ret_ty = build_return_tuple_ty(fun, loop_sig.ret_parts.as_slice(), arena);
    let loop_ty = build_partiality_model_ty(arena, loop_sig.partiality, dom_tys.as_slice(), ret_ty);

    // Wrap body in explicit parameter lambdas (innermost first) and `Nat.rec` fuel/measure wrapper.
    let mut loop_val = raw_body;
    let mut pi = dom_tys.len();
    while pi > 0usize
        invariant pi <= dom_tys.len() && arena.has_term(loop_val)
        decreases pi
    {
        pi -= 1usize;
        if !arena_has_room(arena, 8usize) {
            return Result::Err(ModelEmitErr::ArenaCapacityExceeded { fun_id: obs_plan.fun_id });
        }
        loop_val = intern_lam(arena, dom_names[pi], BinderInfo::Default, dom_tys[pi], loop_val);
    }

    if loop_sig.partiality.has_div() {
        if !arena_has_room(arena, 16usize) {
            return Result::Err(ModelEmitErr::ArenaCapacityExceeded { fun_id: obs_plan.fun_id });
        }
        let nat_c = mk_const1(arena, "Nat", &[]);
        let fuel_name = arena.intern_name_str(NameId::ANONYMOUS, "fuel");
        let u0_slice: [LevelId; 1] = [LevelId::ZERO];
        let nat_rec = mk_const2(arena, "Nat", "rec", u0_slice.as_slice());
        let stepped = intern_app(arena, nat_rec, loop_val);
        loop_val = intern_lam(arena, fuel_name, BinderInfo::Default, nat_c, stepped);
    } else if loop_sig.decreases.is_some() {
        if !arena_has_room(arena, 12usize) {
            return Result::Err(ModelEmitErr::ArenaCapacityExceeded { fun_id: obs_plan.fun_id });
        }
        let u0_slice: [LevelId; 1] = [LevelId::ZERO];
        let nat_rec = mk_const2(arena, "Nat", "rec", u0_slice.as_slice());
        loop_val = intern_app(arena, nat_rec, loop_val);
    }

    let depth_need = loop_sig.loop_name.depth();
    if !arena_has_room(arena, depth_need + 4usize) {
        return Result::Err(ModelEmitErr::ArenaCapacityExceeded { fun_id: obs_plan.fun_id });
    }
    let loop_name_id = arena.intern_name(&loop_sig.loop_name);
    let decl = DeclRecord {
        name: loop_name_id,
        level_params: Vec::new(),
        ty: loop_ty,
        payload: DeclPayload::Def {
            val: loop_val,
            hints: ReducibilityHint::Regular(1u32),
        },
    };
    let decl_hash = compute_emitted_decl_hash(arena, Option::None, &loop_sig.loop_name, &decl, 0x71u8);

    Result::Ok(EmittedLoopModel {
        region_id: region.region_id,
        head_block: loop_sig.head_block,
        loop_name: loop_sig.loop_name.clone(),
        is_callable_in_source: loop_sig.is_callable_in_source,
        decl,
        decl_hash,
        let_join_count,
    })
}

/// Emits the complete kernel model bundle (`f::ctx_j`, `f::Obs`, `f::'label`, `f.gen`, `f.safe`,
/// and tiny `f` instantiation) for one Core₀ function.
pub fn emit_fun_model(
    hir: &HirArena,
    env: &Env,
    fun: &FunArena<CoreDX>,
    shape: &FunModelShape,
    obs_plan: &FunObsPlan,
    annots: &[GhostPointAnnot],
    cfg: &ModelEmitCfg,
    arena: &mut TermArena,
) -> (r: Result<EmittedFunModel, ModelEmitErr>) with Alloc + Steps + Diag
    requires tree_entries_sorted(fun.blocks.view())
    requires obs_partition_wf(obs_plan) && obs_plan.fun_id == shape.fun_id
    ensures match r {
        Result::Ok(em) => em.fun_id == shape.fun_id
            && em.partiality == shape.partiality
            && em.loop_models.len() + 1usize == shape.regions.len()
            && !em.gen_hash.is_zero()
            && !em.full_inst_hash.is_zero()
            && (cfg.emit_safe_instance ==> em.safe_inst_decl.is_some()),
        Result::Err(_) => true,
    }
{
    let _ = hir;
    Steps::tick(1u64);
    if shape.regions.is_empty() || obs_plan.dom_forests.is_empty() {
        return Result::Err(ModelEmitErr::MissingSccMember { fun_id: shape.fun_id });
    }
    if !arena_has_room(arena, EMIT_MIN_HEADROOM + (shape.fn_params.len() * 16usize) + (shape.closed_external_callees.len() * 16usize)) {
        return Result::Err(ModelEmitErr::ArenaCapacityExceeded { fun_id: shape.fun_id });
    }

    // 1. Emit linear-size dominator-tree context definitions `f::ctx_j`.
    let mut ctx_decls: Vec<DeclRecord> = Vec::new();
    let prop_sort = intern_sort(arena, LevelId::ZERO);
    for fi in 0usize..obs_plan.dom_forests.len() {
        let forest = &obs_plan.dom_forests[fi];
        for ni in 0usize..forest.ctx_nodes.len() {
            let cn = &forest.ctx_nodes[ni];
            let ctx_name_id = if arena.has_name(cn.ctx_name_id) {
                cn.ctx_name_id
            } else {
                if !arena_has_room(arena, cn.ctx_name.depth() + 4usize) {
                    return Result::Err(ModelEmitErr::ArenaCapacityExceeded { fun_id: shape.fun_id });
                }
                arena.intern_name(&cn.ctx_name)
            };
            let ctx_val = if arena.has_term(cn.def_body) {
                cn.def_body
            } else {
                prop_sort
            };
            ctx_decls.push(DeclRecord {
                name: ctx_name_id,
                level_params: Vec::new(),
                ty: prop_sort,
                payload: DeclPayload::Def {
                    val: ctx_val,
                    hints: ReducibilityHint::Abbrev,
                },
            });
        }
    }

    // 2. Emit internal `f::ObsSafe`, `f::ObsPost`, and `f::Obs` structure declarations (never printed).
    let mut obs_decls: Vec<DeclRecord> = Vec::with_capacity(3usize);
    let obs_name_need = obs_plan.obs_safe_name.depth()
        + obs_plan.obs_post_name.depth()
        + obs_plan.obs_struct_name.depth()
        + 32usize;
    if !arena_has_room(arena, obs_name_need) {
        return Result::Err(ModelEmitErr::ArenaCapacityExceeded { fun_id: shape.fun_id });
    }
    let u1 = intern_level_succ(arena, LevelId::ZERO);
    let type0 = intern_sort(arena, u1);
    let safe_nid = if arena.has_name(obs_plan.obs_safe_name_id) {
        obs_plan.obs_safe_name_id
    } else {
        arena.intern_name(&obs_plan.obs_safe_name)
    };
    let safe_ty_term = if arena.has_term(obs_plan.obs_safe_ty) { obs_plan.obs_safe_ty } else { prop_sort };
    obs_decls.push(DeclRecord {
        name: safe_nid,
        level_params: Vec::new(),
        ty: type0,
        payload: DeclPayload::Def {
            val: safe_ty_term,
            hints: ReducibilityHint::Regular(1u32),
        },
    });
    let post_nid = if arena.has_name(obs_plan.obs_post_name_id) {
        obs_plan.obs_post_name_id
    } else {
        arena.intern_name(&obs_plan.obs_post_name)
    };
    let post_ty_term = if arena.has_term(obs_plan.obs_post_ty) { obs_plan.obs_post_ty } else { prop_sort };
    obs_decls.push(DeclRecord {
        name: post_nid,
        level_params: Vec::new(),
        ty: type0,
        payload: DeclPayload::Def {
            val: post_ty_term,
            hints: ReducibilityHint::Regular(1u32),
        },
    });
    let obs_nid = if arena.has_name(obs_plan.obs_struct_name_id) {
        obs_plan.obs_struct_name_id
    } else {
        arena.intern_name(&obs_plan.obs_struct_name)
    };
    let obs_ty_term = if arena.has_term(obs_plan.obs_ty) { obs_plan.obs_ty } else { prop_sort };
    obs_decls.push(DeclRecord {
        name: obs_nid,
        level_params: Vec::new(),
        ty: type0,
        payload: DeclPayload::Def {
            val: obs_ty_term,
            hints: ReducibilityHint::Regular(1u32),
        },
    });

    // 3. Emit one loop-head definition per cut region in `shape.regions[1..]`.
    let loop_count = shape.regions.len() - 1usize;
    let mut loop_models: Vec<EmittedLoopModel> = Vec::with_capacity(loop_count);
    for ri in 1usize..shape.regions.len()
        invariant loop_models.len() == ri - 1usize
    {
        let reg = &shape.regions[ri];
        let forest_idx = if ri < obs_plan.dom_forests.len() { ri } else { 0usize };
        let forest = &obs_plan.dom_forests[forest_idx];
        match &reg.loop_sig {
            Option::Some(lsig) => {
                let emitted_loop = emit_loop_model(fun, reg, lsig, forest, obs_plan, annots, arena)?;
                loop_models.push(emitted_loop);
            }
            Option::None => {
                let mut fallback_name = shape.fun_name.clone();
                fallback_name.push_num(reg.region_id as u64);
                let fallback_sig = LoopModelSig {
                    head_block: reg.entry_block,
                    loop_name: fallback_name,
                    label_path: Vec::new(),
                    is_callable_in_source: false,
                    fn_params: Vec::new(),
                    old_snapshots: Vec::new(),
                    loop_locals: Vec::new(),
                    ret_parts: Vec::new(),
                    framed_clauses: Vec::new(),
                    written_invs: Vec::new(),
                    decreases: Option::None,
                    partiality: shape.partiality,
                };
                let emitted_loop = emit_loop_model(fun, reg, &fallback_sig, forest, obs_plan, annots, arena)?;
                loop_models.push(emitted_loop);
            }
        }
    }

    // 4. Abstract closed external callees over `(callee_m, callee_contract)` for `f.gen`.
    let mut abstracted_callees: Vec<AbstractCalleeParam> = Vec::new();
    if cfg.abstract_closed_callees {
        for ci in 0usize..shape.closed_external_callees.len() {
            if !arena_has_room(arena, 16usize) {
                return Result::Err(ModelEmitErr::ArenaCapacityExceeded { fun_id: shape.fun_id });
            }
            let callee_fid = shape.closed_external_callees[ci];
            let mut callee_name = Name::str1("callee");
            callee_name.push_num(callee_fid.raw());
            let callee_ty = match env.get_const_by_name(&callee_name) {
                Option::Some(entry) => if arena.has_term(entry.ty) { entry.ty } else { mk_const2(arena, "Pcb", "Val", &[]) },
                Option::None => mk_const2(arena, "Pcb", "Val", &[]),
            };
            let base_fv = u32::truncate(ci * 2usize);
            abstracted_callees.push(AbstractCalleeParam {
                callee_item: HirItemId(u32::truncate(ci)),
                callee_name,
                model_fvar: FVarId::from_raw(base_fv),
                model_ty: callee_ty,
                contract_fvar: FVarId::from_raw(base_fv.wrapping_add(1u32)),
                contract_ty: prop_sort,
            });
        }
    }

    // 5. Emit entry region body (`shape.regions[0]`) and assemble `f.gen`.
    let entry_body = emit_region_body(fun, &shape.regions[0usize], &obs_plan.dom_forests[0usize], obs_plan, annots, arena);
    if !arena_has_room(arena, (shape.fn_params.len() * 12usize) + (shape.ret_parts.len() * 12usize) + (abstracted_callees.len() * 16usize) + 64usize) {
        return Result::Err(ModelEmitErr::ArenaCapacityExceeded { fun_id: shape.fun_id });
    }

    let mut fn_dom_tys: Vec<TermId> = Vec::with_capacity(shape.fn_params.len());
    let mut fn_dom_names: Vec<NameId> = Vec::with_capacity(shape.fn_params.len());
    for i in 0usize..shape.fn_params.len() {
        fn_dom_tys.push(emit_core_ty_ix(fun, shape.fn_params[i].core_ty, arena));
        fn_dom_names.push(arena.intern_name_str(NameId::ANONYMOUS, shape.fn_params[i].display_name.as_str()));
    }
    let ret_ty = build_return_tuple_ty(fun, shape.ret_parts.as_slice(), arena);
    let fun_core_ty = build_partiality_model_ty(arena, shape.partiality, fn_dom_tys.as_slice(), ret_ty);

    // Build `f.gen` type & value: `(closed_callees.., obs: f::Obs) -> <fun_core_ty>`.
    if !arena_has_room(arena, (fn_dom_tys.len() * 4usize) + 64usize) {
        return Result::Err(ModelEmitErr::ArenaCapacityExceeded { fun_id: shape.fun_id });
    }
    let mut gen_ty = fun_core_ty;
    let mut gen_val = entry_body;
    let mut pi = fn_dom_tys.len();
    while pi > 0usize
        invariant pi <= fn_dom_tys.len() && arena.has_term(gen_val)
        decreases pi
    {
        pi -= 1usize;
        gen_val = intern_lam(arena, fn_dom_names[pi], BinderInfo::Default, fn_dom_tys[pi], gen_val);
    }
    if shape.partiality.has_div() {
        let nat_c = mk_const1(arena, "Nat", &[]);
        let fuel_name = arena.intern_name_str(NameId::ANONYMOUS, "fuel");
        gen_val = intern_lam(arena, fuel_name, BinderInfo::Default, nat_c, gen_val);
    }

    let obs_const_ty = intern_const(arena, obs_nid, &[]);
    let obs_binder_name = arena.intern_name_str(NameId::ANONYMOUS, "obs");
    if let Result::Ok(lifted_ty) = shift(arena, gen_ty, 1u32, 0u32) {
        gen_ty = intern_forall_e(arena, obs_binder_name, BinderInfo::Default, obs_const_ty, lifted_ty);
    }
    gen_val = intern_lam(arena, obs_binder_name, BinderInfo::Default, obs_const_ty, gen_val);

    let mut aci = abstracted_callees.len();
    while aci > 0usize
        invariant aci <= abstracted_callees.len() && arena.has_term(gen_ty) && arena.has_term(gen_val)
        decreases aci
    {
        aci -= 1usize;
        if !arena_has_room(arena, 16usize) {
            return Result::Err(ModelEmitErr::ArenaCapacityExceeded { fun_id: shape.fun_id });
        }
        let ac = &abstracted_callees[aci];
        let ens_bname = arena.intern_name_str(NameId::ANONYMOUS, "callee_ens");
        let mod_bname = arena.intern_name_str(NameId::ANONYMOUS, "callee_m");
        if let Result::Ok(l1) = shift(arena, gen_ty, 1u32, 0u32) {
            gen_ty = intern_forall_e(arena, ens_bname, BinderInfo::Default, ac.contract_ty, l1);
        }
        gen_val = intern_lam(arena, ens_bname, BinderInfo::Default, ac.contract_ty, gen_val);
        if let Result::Ok(l2) = shift(arena, gen_ty, 1u32, 0u32) {
            gen_ty = intern_forall_e(arena, mod_bname, BinderInfo::Default, ac.model_ty, l2);
        }
        gen_val = intern_lam(arena, mod_bname, BinderInfo::Default, ac.model_ty, gen_val);
    }

    let gen_name = shape.fun_name.child_str("gen");
    if !arena_has_room(arena, gen_name.depth() + 32usize) {
        return Result::Err(ModelEmitErr::ArenaCapacityExceeded { fun_id: shape.fun_id });
    }
    let gen_name_id = arena.intern_name(&gen_name);
    let gen_decl = DeclRecord {
        name: gen_name_id,
        level_params: Vec::new(),
        ty: gen_ty,
        payload: DeclPayload::Def {
            val: gen_val,
            hints: ReducibilityHint::Regular(1u32),
        },
    };
    let gen_hash = compute_emitted_decl_hash(arena, Option::Some(env), &gen_name, &gen_decl, 0x72u8);

    // 6. Emit safe partial instance `f.safe := f.gen(.., f.obs.safe)` when requested.
    let safe_inst_decl = if cfg.emit_safe_instance {
        let safe_name = shape.fun_name.child_str("safe");
        if !arena_has_room(arena, safe_name.depth() + (abstracted_callees.len() * 8usize) + 24usize) {
            return Result::Err(ModelEmitErr::ArenaCapacityExceeded { fun_id: shape.fun_id });
        }
        let safe_name_id = arena.intern_name(&safe_name);
        let mut safe_app = intern_const(arena, gen_name_id, &[]);
        for ci in 0usize..abstracted_callees.len() {
            let ac = &abstracted_callees[ci];
            let callee_id = arena.intern_name(&ac.callee_name);
            let callee_c = intern_const(arena, callee_id, &[]);
            let ens_name = ac.callee_name.child_str("ensures");
            let ens_id = arena.intern_name(&ens_name);
            let ens_c = intern_const(arena, ens_id, &[]);
            safe_app = intern_app(arena, safe_app, callee_c);
            safe_app = intern_app(arena, safe_app, ens_c);
        }
        let obs_safe_c = intern_const(arena, safe_nid, &[]);
        let safe_val = intern_app(arena, safe_app, obs_safe_c);
        Option::Some(DeclRecord {
            name: safe_name_id,
            level_params: Vec::new(),
            ty: fun_core_ty,
            payload: DeclPayload::Def {
                val: safe_val,
                hints: ReducibilityHint::Regular(1u32),
            },
        })
    } else {
        Option::None
    };

    // 7. Emit tiny full instantiation unit `f := f.gen(g, g.ensures, .., f.obs)`.
    if !arena_has_room(arena, shape.fun_name.depth() + (abstracted_callees.len() * 8usize) + 24usize) {
        return Result::Err(ModelEmitErr::ArenaCapacityExceeded { fun_id: shape.fun_id });
    }
    let full_name_id = arena.intern_name(&shape.fun_name);
    let mut full_app = intern_const(arena, gen_name_id, &[]);
    for ci in 0usize..abstracted_callees.len() {
        let ac = &abstracted_callees[ci];
        let callee_id = arena.intern_name(&ac.callee_name);
        let callee_c = intern_const(arena, callee_id, &[]);
        let ens_name = ac.callee_name.child_str("ensures");
        let ens_id = arena.intern_name(&ens_name);
        let ens_c = intern_const(arena, ens_id, &[]);
        full_app = intern_app(arena, full_app, callee_c);
        full_app = intern_app(arena, full_app, ens_c);
    }
    let obs_full_c = intern_const(arena, obs_nid, &[]);
    let full_val = intern_app(arena, full_app, obs_full_c);
    let full_inst_decl = DeclRecord {
        name: full_name_id,
        level_params: Vec::new(),
        ty: fun_core_ty,
        payload: DeclPayload::Def {
            val: full_val,
            hints: ReducibilityHint::Regular(1u32),
        },
    };
    let full_inst_hash = compute_emitted_decl_hash(
        arena,
        Option::Some(env),
        &shape.fun_name,
        &full_inst_decl,
        0x73u8,
    );

    // 8. Compute interface hash independent of closed callee bodies and `f`'s own body.
    let mut ih = Blake3Hasher::new();
    let itag: [u8; 1] = [0x74u8];
    ih.update(itag.as_slice());
    let fn_name_d = hash_name(&shape.fun_name);
    ih.update(fn_name_d.as_bytes().as_slice());
    let ptag: [u8; 1] = [shape.partiality.tag()];
    ih.update(ptag.as_slice());
    ih.update_u64_le(arena.term_meta(fun_core_ty).hash64);
    let iface_hash = ih.finalize();

    let mut placed_annots: Vec<GhostPointAnnot> = Vec::with_capacity(annots.len());
    for i in 0usize..annots.len() {
        placed_annots.push(annots[i].copy());
    }

    Result::Ok(EmittedFunModel {
        fun_id: shape.fun_id,
        fun_name: shape.fun_name.clone(),
        partiality: shape.partiality,
        ctx_decls,
        obs_decls,
        loop_models,
        abstracted_callees,
        gen_decl,
        gen_hash,
        safe_inst_decl,
        full_inst_decl,
        full_inst_hash,
        iface_hash,
        placed_annots,
    })
}

/// Emits one strongly connected component using a pure `Nat.rec` (or nested `Nat.rec`) recursor
/// carrying the SCC's `ensures` intrinsically in its motive.
pub fn emit_scc_models(
    hir: &HirArena,
    env: &Env,
    prog: &ProgArena<CoreDX>,
    scc: &SccShape,
    shapes: &[FunModelShape],
    obs_plans: &[FunObsPlan],
    cfg: &ModelEmitCfg,
    arena: &mut TermArena,
) -> (r: Result<EmittedSccModels, ModelEmitErr>) with Alloc + Steps + Diag
    requires tree_entries_sorted(prog.funs.view())
    requires shapes.len() == scc.members.len() && obs_plans.len() == scc.members.len()
    ensures match r {
        Result::Ok(em) => em.scc_id == scc.scc_id
            && em.fun_models.len() == scc.members.len()
            && emitted_scc_wf(&em),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    let member_count = scc.members.len();
    let mut fun_models: Vec<EmittedFunModel> = Vec::with_capacity(member_count);

    for i in 0usize..member_count
        invariant fun_models.len() == i
    {
        let fid = scc.members[i];
        let Option::Some(fun_arena) = prog.get_fun(fid) else {
            return Result::Err(ModelEmitErr::MissingSccMember { fun_id: fid });
        };
        if scc.rec_kind != SccRecKind::NonRecursive
            && !scc.partiality.has_div()
            && scc.measure_arity == 0u32
        {
            return Result::Err(ModelEmitErr::MissingRecursiveMeasure {
                scc_id: scc.scc_id,
                fun_id: fid,
            });
        }
        if obs_plans[i].fun_id != shapes[i].fun_id {
            return Result::Err(ModelEmitErr::MissingSccMember { fun_id: fid });
        }
        let emitted = emit_fun_model(hir, env, fun_arena, &shapes[i], &obs_plans[i], &[], cfg, arena)?;
        fun_models.push(emitted);
    }

    let scc_recursor_decl = match scc.rec_kind {
        SccRecKind::NonRecursive => Option::None,
        SccRecKind::SelfRecursive | SccRecKind::MutualRecursive => {
            let depth: u32 = if scc.measure_arity > 0u32 { scc.measure_arity } else { 1u32 };
            if !arena_has_room(arena, ((depth as usize) * 16usize) + (member_count * 8usize) + 48usize) {
                let err_fid = if member_count > 0usize { scc.members[0usize] } else { FunId::from_raw(0u64) };
                return Result::Err(ModelEmitErr::ArenaCapacityExceeded { fun_id: err_fid });
            }
            let u0_slice: [LevelId; 1] = [LevelId::ZERO];
            let nat_c = mk_const1(arena, "Nat", &[]);
            let nat_rec = mk_const2(arena, "Nat", "rec", u0_slice.as_slice());

            // Base motive carries `{r: R // ens(x, r)}` (`Subtype`) when `intrinsic_scc_ensures` is enabled.
            let base_ret = if member_count > 0usize && arena.has_term(fun_models[0usize].full_inst_decl.ty) {
                fun_models[0usize].full_inst_decl.ty
            } else {
                mk_unit_ty(arena)
            };
            let motive_ty = if cfg.intrinsic_scc_ensures {
                let sub_c = mk_const1(arena, "Subtype", u0_slice.as_slice());
                let prop_sort = intern_sort(arena, LevelId::ZERO);
                let pred_name = arena.intern_name_str(NameId::ANONYMOUS, "ens");
                let pred = intern_lam(arena, pred_name, BinderInfo::Default, base_ret, prop_sort);
                let s1 = intern_app(arena, sub_c, base_ret);
                intern_app(arena, s1, pred)
            } else {
                base_ret
            };

            let mut rec_val = mk_unit_val(arena);
            for mi in 0usize..fun_models.len() {
                if arena.has_name(fun_models[mi].full_inst_decl.name) {
                    let member_c = intern_const(arena, fun_models[mi].full_inst_decl.name, &[]);
                    rec_val = intern_app(arena, member_c, rec_val);
                }
            }

            // Nest `Nat.rec` once per lexicographic measure component (NEVER `WellFounded.fix`).
            let mut rec_ty = motive_ty;
            for d in 0u32..depth {
                let m_ns = arena.intern_name_str(NameId::ANONYMOUS, "measure");
                let m_name = arena.intern_name_num(m_ns, d as u64);
                rec_val = intern_app(arena, nat_rec, rec_val);
                rec_val = intern_lam(arena, m_name, BinderInfo::Default, nat_c, rec_val);
                if let Result::Ok(lifted) = shift(arena, rec_ty, 1u32, 0u32) {
                    rec_ty = intern_forall_e(arena, m_name, BinderInfo::Default, nat_c, lifted);
                }
            }

            let scc_ns = arena.intern_name_str(NameId::ANONYMOUS, "scc");
            let scc_num = arena.intern_name_num(scc_ns, scc.scc_id as u64);
            let rec_name_id = arena.intern_name_str(scc_num, "nat_rec");
            Option::Some(DeclRecord {
                name: rec_name_id,
                level_params: Vec::new(),
                ty: rec_ty,
                payload: DeclPayload::Def {
                    val: rec_val,
                    hints: ReducibilityHint::Regular(1u32),
                },
            })
        }
    };

    Result::Ok(EmittedSccModels {
        scc_id: scc.scc_id,
        rec_kind: scc.rec_kind,
        scc_recursor_decl,
        uses_well_founded_fix: false,
        fun_models,
    })
}

/// Emits `main::model: tcb::spec::top::MainModel` for crate-root `fn main`.
pub fn emit_main_model(
    main_shape: &MainModelShape,
    main_fun_model: &EmittedFunModel,
    arena: &mut TermArena,
) -> (r: Result<EmittedMainModel, ModelEmitErr>) with Alloc + Steps
    requires main_fun_model.fun_id == main_shape.main_fun
    ensures match r {
        Result::Ok(mm) => mm.main_fun == main_shape.main_fun && !mm.decl_hash.is_zero(),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    if !arena_has_room(arena, main_shape.model_name.depth() + 48usize) {
        return Result::Err(ModelEmitErr::ArenaCapacityExceeded { fun_id: main_shape.main_fun });
    }

    let n_tcb = arena.intern_name_str(NameId::ANONYMOUS, "Tcb");
    let n_spec = arena.intern_name_str(n_tcb, "Spec");
    let n_top = arena.intern_name_str(n_spec, "Top");
    let n_main_model = arena.intern_name_str(n_top, "MainModel");
    let n_main_model_mk = arena.intern_name_str(n_main_model, "mk");
    let n_exe_world = arena.intern_name_str(n_top, "ExeWorld");
    let n_exe_outcome = arena.intern_name_str(n_top, "ExeOutcome");
    let n_exit_ctor = arena.intern_name_str(n_exe_outcome, "Exit");

    let main_model_ty = intern_const(arena, n_main_model, &[]);
    let main_model_mk = intern_const(arena, n_main_model_mk, &[]);
    let exe_world_ty = intern_const(arena, n_exe_world, &[]);
    let nat_ty = mk_const1(arena, "Nat", &[]);
    let exit_ctor = intern_const(arena, n_exit_ctor, &[]);

    let main_fn_ref = if arena.has_name(main_fun_model.full_inst_decl.name) {
        intern_const(arena, main_fun_model.full_inst_decl.name, &[])
    } else {
        mk_unit_val(arena)
    };

    // Build `MainModel.mk (fun (w: ExeWorld) (n: Nat) => Option.some (ExeOutcome.Exit code, trace))`.
    let fuel_bvar = intern_bvar(arena, 0u32);
    let world_bvar = intern_bvar(arena, 1u32);
    let applied = if main_shape.partiality.has_div() {
        let a1 = intern_app(arena, main_fn_ref, fuel_bvar);
        intern_app(arena, a1, world_bvar)
    } else {
        intern_app(arena, main_fn_ref, world_bvar)
    };

    let outcome_term = if main_shape.returns_exit_code {
        intern_app(arena, exit_ctor, applied)
    } else {
        let zero_u8 = mk_const2(arena, "UInt8", "ofNat", &[]);
        let zero_lit = intern_nat_lit(arena, 0u64);
        let code0 = intern_app(arena, zero_u8, zero_lit);
        let exit0 = intern_app(arena, exit_ctor, code0);
        let u0_slice: [LevelId; 1] = [LevelId::ZERO];
        let seq_fn = mk_const2(arena, "Pcb", "seq_const", u0_slice.as_slice());
        let s1 = intern_app(arena, seq_fn, applied);
        intern_app(arena, s1, exit0)
    };

    let u0_slice: [LevelId; 1] = [LevelId::ZERO];
    let opt_some = mk_const2(arena, "Option", "some", u0_slice.as_slice());
    let run_body = intern_app(arena, opt_some, outcome_term);
    let fuel_name = arena.intern_name_str(NameId::ANONYMOUS, "fuel");
    let world_name = arena.intern_name_str(NameId::ANONYMOUS, "w");
    let lam_fuel = intern_lam(arena, fuel_name, BinderInfo::Default, nat_ty, run_body);
    let lam_world = intern_lam(arena, world_name, BinderInfo::Default, exe_world_ty, lam_fuel);
    let main_model_val = intern_app(arena, main_model_mk, lam_world);

    let model_name_id = arena.intern_name(&main_shape.model_name);
    let decl = DeclRecord {
        name: model_name_id,
        level_params: Vec::new(),
        ty: main_model_ty,
        payload: DeclPayload::Def {
            val: main_model_val,
            hints: ReducibilityHint::Regular(1u32),
        },
    };
    let decl_hash = compute_emitted_decl_hash(arena, Option::None, &main_shape.model_name, &decl, 0x75u8);

    Result::Ok(EmittedMainModel {
        main_fun: main_shape.main_fun,
        decl,
        decl_hash,
    })
}

// ---- Model Emission Laws ----------------------------------------------------------------------------

/// Every partiality shape's fuel/option/outcome flags match `PartialityKind::has_div` and `has_trap`.
#[simp]
pub law partiality_wrapper_matches_flags(p: PartialityKind)
    ensures {
        let (fuel, opt, out) = partiality_wrapper_spec(p);
        fuel == p.has_div() && opt == p.has_div() && out == p.has_trap()
    }
    by crush([partiality_wrapper_spec, PartialityKind::has_div, PartialityKind::has_trap]);

/// Emitted SCCs never rely on `WellFounded.fix`, preserving kernel evaluation for `eval` and `decide`.
#[simp]
pub law emitted_scc_never_uses_wf_fix(scc: &EmittedSccModels)
    requires emitted_scc_wf(scc)
    ensures !scc.uses_well_founded_fix
    by crush([emitted_scc_wf]);
