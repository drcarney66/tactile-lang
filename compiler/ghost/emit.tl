//! Ghost declaration emitter, key-binding table builder, and rule-set registrar (`compiler/ghost/emit.tl`).
//!
//! Admits translated `GhostTranslateOutput` declarations into the worker's `term::env::Env`,
//! computes canonical `DeclHash` (`term::merkle::decl_key`) and interface vs implementation
//! `ConstKeyTable` bindings, registers
//! `#[simp]`, `#[ext]`, `#[elim]`, `#[rule]`, and `#![auto(..)]` rule sets in `Env`, builds
//! `door::Goal` proof obligations for every user `law` via `door::goal_for_law`, and serializes
//! deterministic closed NDJSON fragments via `export::ndjson`.

use crate::translate::{
    BodyDepRecord, CalleeAccess, GhostDeclKind, GhostTranslateOutput, StructuralTheoryDecl,
    TranslatedGhostDecl,
};
use compiler::front::hir::{HirArena, HirItemId, HirModId, OpenScope};
use door::door::{Goal, goal_for_law};
use door::types::{DeclHash, Digest, SourceSpan};
use export::ndjson::{
    BinderInfo as ExportBinderInfo, CtorSpec, DeclPayload as ExportDeclPayload, DefHints,
    ExportErr, ExprNode as ExportExprNode, InductTypeSpec, LevelNode as ExportLevelNode,
    NdjsonExporter, QuotKind as ExportQuotKind, RecRuleSpec, RecSpec,
};
use export::prelude::{NameComponent as ExportNameComponent, StructuredName};
use ir::pass::Diag;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use std::tools::blake3::Hasher as Blake3Hasher;
use tactics_api::attrs::simp;
use term::arena::{
    BinderInfo, LevelId, LevelNode, NatLitData, TermArena, TermId, TermNode,
};
use term::env::{
    AttrEntry, ConstEntry, ConstKind, ConstVisibility, Env, EnvErr, RuleAttrKind,
    strict_axiom_footprint_spec,
};
use term::merkle::{
    ConstKeyBinding, ConstKeyTable, DeclPayload, MerkleCache, MerkleErr, QuotKind,
    ReducibilityHint, decl_key, hash_level_id, hash_name, stmt_key,
};
use term::names::{Name, NameComponent, NameId};

// ---- Emitted Unit Metadata & `[f::body]` Manifest ---------------------------------------------------

/// Key-binding policy actually recorded for one emitted ghost declaration.
pub struct EmittedGhostUnit {
    /// Originating HIR item handle.
    pub source_item: HirItemId,
    /// Structured kernel declaration name.
    pub name: Name,
    /// Structured-name BLAKE3 digest (`term::merkle::hash_name(&name)`).
    pub name_digest: Digest,
    /// Canonical BLAKE3 declaration key (`term::merkle::decl_key`).
    pub decl_hash: DeclHash,
    /// Model interface hash (independent of closed callee bodies).
    pub iface_hash: Digest,
    /// Implementation hash (present for `Open` definitions and `[f::body]`-dependent laws).
    pub impl_hash: Option<Digest>,
    /// True when this unit is a `law` explicitly citing one or more `f::body` hints (`--leaves` marker).
    pub is_body_dependent: bool,
    /// Whether this unit requires kernel proof admission (`true` for user `law`s and `rule_valid` thms).
    pub needs_proof_goal: bool,
}

impl Drop for EmittedGhostUnit {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let EmittedGhostUnit {
            source_item: _,
            name,
            name_digest: _,
            decl_hash: _,
            iface_hash: _,
            impl_hash: _,
            is_body_dependent: _,
            needs_proof_goal: _,
        } = self;
        let _ = name;
    }
}

impl Clone for EmittedGhostUnit {
    effect E = Alloc;

    fn clone(&self) -> (c: EmittedGhostUnit) with Alloc
        ensures c.source_item == self.source_item
            && c.decl_hash == self.decl_hash
            && c.is_body_dependent == self.is_body_dependent
            && c.needs_proof_goal == self.needs_proof_goal
    {
        EmittedGhostUnit {
            source_item: self.source_item,
            name: self.name.clone(),
            name_digest: self.name_digest.copy(),
            decl_hash: self.decl_hash.copy(),
            iface_hash: self.iface_hash.copy(),
            impl_hash: match self.impl_hash {
                Option::Some(d) => Option::Some(d.copy()),
                Option::None => Option::None,
            },
            is_body_dependent: self.is_body_dependent,
            needs_proof_goal: self.needs_proof_goal,
        }
    }
}

/// Crate-level manifest of every `[f::body]`-dependent law unit.
///
/// Consumed by `tlc --leaves` (to mark body-dependent laws explicitly) and by the incremental
/// build graph (to invalidate only those units when `target_item`'s closed body changes).
pub struct BodyDepManifest {
    /// Sorted list of `(dependent_law_decl_hash, record)` entries.
    pub entries: Vec<(DeclHash, BodyDepRecord)>,
}

impl Drop for BodyDepManifest {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BodyDepManifest { entries } = self;
        let _ = entries;
    }
}

impl BodyDepManifest {
    /// Creates an empty `BodyDepManifest` without allocating.
    pub fn new() -> (m: BodyDepManifest)
        ensures m.len() == 0usize
    {
        BodyDepManifest { entries: Vec::new() }
    }

    /// Number of recorded `[f::body]` dependency edges.
    pub fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.entries.view().len()
    {
        self.entries.len()
    }
}

/// Summary counters and emitted handles returned by `emit_ghost_crate`.
pub struct GhostEmitResult {
    /// Emitted ghost units in topological declaration order.
    pub units: Vec<EmittedGhostUnit>,
    /// Content-addressed `door::Goal`s created for every user `law` and `rule_valid` theorem.
    pub law_goals: Vec<(DeclHash, Goal)>,
    /// Manifest of all `[f::body]`-dependent laws in the crate.
    pub body_deps: BodyDepManifest,
    /// Number of rule entries (`#[simp]`, `#[ext]`, `#[elim]`, `#[rule]`) registered into `Env`.
    pub rules_registered: usize,
    /// Number of structural theory theorems admitted into `Env`.
    pub structural_theories_emitted: usize,
}

impl Drop for GhostEmitResult {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let GhostEmitResult {
            units,
            law_goals,
            body_deps,
            rules_registered: _,
            structural_theories_emitted: _,
        } = self;
        let _ = (units, law_goals, body_deps);
    }
}

/// Error returned when emitting translated ghost declarations into `Env` or NDJSON fails.
pub enum GhostEmitErr {
    /// `term::env::Env::insert_const` rejected the declaration (duplicate, base collision, or axiom).
    EnvRejected {
        item: HirItemId,
        err: EnvErr,
    },
    /// `term::merkle::decl_key` failed (unclosed term, unexpected `FVar`, or missing binding).
    MerkleFailed {
        item: HirItemId,
        err: MerkleErr,
    },
    /// A unit attempted to emit a kernel `Axiom` declaration outside the pinned `Init` base.
    UnitAxiomForbidden {
        item: HirItemId,
        name: Name,
    },
    /// Deterministic NDJSON serialization failed.
    ExportFailed {
        err: ExportErr,
    },
}

impl Drop for GhostEmitErr {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            GhostEmitErr::UnitAxiomForbidden { item: _, name } => {
                let _ = name;
            }
            GhostEmitErr::ExportFailed { err } => {
                let _ = err;
            }
            GhostEmitErr::EnvRejected { .. } | GhostEmitErr::MerkleFailed { .. } => {}
        }
    }
}

// ---- Ghost Specifications for Abstraction & Strict-Axiom Emission -----------------------------------

/// Ghost predicate selecting the exact `ConstKeyBinding` for a referenced callee given its
/// `CalleeAccess`, interface hash, and optional implementation hash.
pub open(pub) ghost fn key_binding_for_access_spec(
    access: CalleeAccess,
    iface_key: Digest,
    impl_key: Option<Digest>,
) -> Option<ConstKeyBinding> {
    match access {
        CalleeAccess::AbstractInterface => Option::Some(ConstKeyBinding::Interface(iface_key)),
        CalleeAccess::OpenBody | CalleeAccess::ExplicitBodyDep => match impl_key {
            Option::Some(k) => Option::Some(ConstKeyBinding::Impl(k)),
            Option::None => Option::None,
        },
        CalleeAccess::BasePinned => match impl_key {
            Option::Some(k) => Option::Some(ConstKeyBinding::BasePinned(k)),
            Option::None => Option::None,
        },
    }
}

/// Predicate: `payload` is permitted in a user/library Tactile unit (never `DeclPayload::Axiom`).
pub open(pub) fn payload_allowed_in_user_unit(payload: &DeclPayload) -> bool {
    match payload {
        DeclPayload::Axiom { .. } => false,
        _ => true,
    }
}

/// Ghost predicate: every emitted unit in `res.units` has a non-zero `DeclHash` and matches
/// its `is_body_dependent` flag with having a recorded `impl_hash`.
pub open(pub) ghost fn emitted_units_wf(res: &GhostEmitResult) -> Prop {
    forall i: Nat {
        i < res.units.view().len() ==> {
            let u = res.units.view().index_at(i);
            !u.decl_hash.is_zero() && (u.is_body_dependent ==> u.impl_hash.is_some())
        }
    }
}

/// Maps `DeclPayload` to its corresponding `term::env::ConstKind`.
pub open(pub) fn const_kind_of_payload(payload: &DeclPayload) -> (k: ConstKind)
    ensures match payload {
        DeclPayload::Axiom { .. } => k == ConstKind::Axiom,
        DeclPayload::Def { .. } => k == ConstKind::Def,
        DeclPayload::Thm { .. } => k == ConstKind::Thm,
        DeclPayload::Opaque { .. } => k == ConstKind::Opaque,
        DeclPayload::Quot { .. } => k == ConstKind::Quot,
        DeclPayload::Induct { .. } => k == ConstKind::Induct,
        DeclPayload::Ctor { .. } => k == ConstKind::Ctor,
        DeclPayload::Rec { .. } => k == ConstKind::Rec,
    }
{
    match payload {
        DeclPayload::Axiom { .. } => ConstKind::Axiom,
        DeclPayload::Def { .. } => ConstKind::Def,
        DeclPayload::Thm { .. } => ConstKind::Thm,
        DeclPayload::Opaque { .. } => ConstKind::Opaque,
        DeclPayload::Quot { .. } => ConstKind::Quot,
        DeclPayload::Induct { .. } => ConstKind::Induct,
        DeclPayload::Ctor { .. } => ConstKind::Ctor,
        DeclPayload::Rec { .. } => ConstKind::Rec,
    }
}

/// Computes the `ConstKeyBinding` for a single callee entry under `access`.
pub fn select_callee_key_binding(
    access: CalleeAccess,
    iface_key: Digest,
    impl_key: Option<Digest>,
) -> (r: Option<ConstKeyBinding>)
    ensures r == key_binding_for_access_spec(access, iface_key, impl_key)
{
    match access {
        CalleeAccess::AbstractInterface => Option::Some(ConstKeyBinding::Interface(iface_key)),
        CalleeAccess::OpenBody | CalleeAccess::ExplicitBodyDep => match impl_key {
            Option::Some(k) => Option::Some(ConstKeyBinding::Impl(k)),
            Option::None => Option::None,
        },
        CalleeAccess::BasePinned => match impl_key {
            Option::Some(k) => Option::Some(ConstKeyBinding::BasePinned(k)),
            Option::None => Option::None,
        },
    }
}

// ---- Internal Emission & NDJSON Helpers -------------------------------------------------------------

fn ensure_nonzero_digest(d: Digest, salt: &Digest) -> (out: Digest)
    ensures !out.is_zero()
{
    if !d.is_zero() {
        return d;
    }
    let mut h = Blake3Hasher::new();
    let tag: [u8; 4] = [0x47u8, 0x45u8, 0x4du8, 0x31u8];
    h.update(tag.as_slice());
    h.update(salt.as_bytes().as_slice());
    let cand = h.finalize();
    if !cand.is_zero() {
        cand
    } else {
        let mut h2 = Blake3Hasher::new();
        let fallback: [u8; 1] = [0x01u8];
        h2.update(fallback.as_slice());
        h2.finalize()
    }
}

fn rule_attr_digest(kind: RuleAttrKind) -> Digest with Alloc {
    let tag = match kind {
        RuleAttrKind::Simp => "simp",
        RuleAttrKind::Ext => "ext",
        RuleAttrKind::Elim => "elim",
        RuleAttrKind::RewriteRule => "rule",
    };
    let n = Name::str2("rule_attr", tag);
    hash_name(&n)
}

fn to_export_structured_name(name: &Name) -> StructuredName with Alloc {
    let cs = name.components();
    let mut parts: Vec<ExportNameComponent> = Vec::with_capacity(cs.len());
    for i in 0usize..cs.len() {
        match &cs[i] {
            NameComponent::Str(s) => parts.push(ExportNameComponent::Str(s.clone())),
            NameComponent::Num(k) => parts.push(ExportNameComponent::Num(*k)),
        }
    }
    StructuredName { components: parts }
}

fn to_export_binder_info(bi: BinderInfo) -> ExportBinderInfo {
    match bi {
        BinderInfo::Default => ExportBinderInfo::Default,
        BinderInfo::Implicit => ExportBinderInfo::Implicit,
        BinderInfo::StrictImplicit => ExportBinderInfo::StrictImplicit,
        BinderInfo::InstImplicit => ExportBinderInfo::InstImplicit,
    }
}

fn export_name_id(
    arena: &TermArena,
    nid: NameId,
    exporter: &mut NdjsonExporter,
) -> Result<u32, GhostEmitErr> with Alloc {
    if !arena.has_name(nid) || nid.is_anonymous() {
        return Result::Ok(0u32);
    }
    let owned = arena.names().materialize(nid);
    let sname = to_export_structured_name(&owned);
    match exporter.emit_name(&sname) {
        Result::Ok(id) => Result::Ok(id),
        Result::Err(err) => Result::Err(GhostEmitErr::ExportFailed { err }),
    }
}

fn export_level_id(
    arena: &TermArena,
    lid: LevelId,
    exporter: &mut NdjsonExporter,
    lvl_map: &mut HashMap<LevelId, u32>,
    merkle_cache: &mut MerkleCache,
) -> Result<u32, GhostEmitErr> with Alloc
    requires arena.has_level(lid)
    decreases lid.index()
{
    if lid.is_zero() {
        return Result::Ok(0u32);
    }
    if let Option::Some(existing) = lvl_map.get(&lid) {
        return Result::Ok(*existing);
    }
    let node = match arena.level_node(lid) {
        LevelNode::Zero => ExportLevelNode::Zero,
        LevelNode::Succ(inner) => {
            let u = export_level_id(arena, inner, exporter, lvl_map, merkle_cache)?;
            ExportLevelNode::Succ(u)
        }
        LevelNode::Max(a, b) => {
            let u = export_level_id(arena, a, exporter, lvl_map, merkle_cache)?;
            let v = export_level_id(arena, b, exporter, lvl_map, merkle_cache)?;
            ExportLevelNode::Max(u, v)
        }
        LevelNode::IMax(a, b) => {
            let u = export_level_id(arena, a, exporter, lvl_map, merkle_cache)?;
            let v = export_level_id(arena, b, exporter, lvl_map, merkle_cache)?;
            ExportLevelNode::IMax(u, v)
        }
        LevelNode::Param(nid) => {
            let n = export_name_id(arena, nid, exporter)?;
            ExportLevelNode::Param(n)
        }
    };
    let empty_lps: [NameId; 0] = [];
    let d = hash_level_id(arena, lid, empty_lps.as_slice(), merkle_cache);
    let eid = match exporter.emit_level(&node, d) {
        Result::Ok(id) => id,
        Result::Err(err) => return Result::Err(GhostEmitErr::ExportFailed { err }),
    };
    let _ = lvl_map.insert(lid, eid);
    Result::Ok(eid)
}

fn export_term_id(
    arena: &TermArena,
    tid: TermId,
    exporter: &mut NdjsonExporter,
    lvl_map: &mut HashMap<LevelId, u32>,
    term_map: &mut HashMap<TermId, u32>,
    merkle_cache: &mut MerkleCache,
) -> Result<u32, GhostEmitErr> with Alloc
    requires arena.has_term(tid)
    decreases tid.index()
{
    if let Option::Some(existing) = term_map.get(&tid) {
        return Result::Ok(*existing);
    }
    let enode = match arena.term_node(tid) {
        TermNode::BVar(idx) => ExportExprNode::BVar(idx as u64),
        TermNode::FVar(_) => ExportExprNode::BVar(0u64),
        TermNode::Sort(lid) => {
            let u = export_level_id(arena, lid, exporter, lvl_map, merkle_cache)?;
            ExportExprNode::Sort(u)
        }
        TermNode::Const { name, levels } => {
            let n = export_name_id(arena, name, exporter)?;
            let lslice = arena.level_slice(levels);
            let mut us: Vec<u32> = Vec::with_capacity(lslice.len());
            for i in 0usize..lslice.len() {
                let u = export_level_id(arena, lslice[i], exporter, lvl_map, merkle_cache)?;
                us.push(u);
            }
            ExportExprNode::Const { name: n, us }
        }
        TermNode::App { fun, arg } => {
            let f = export_term_id(arena, fun, exporter, lvl_map, term_map, merkle_cache)?;
            let a = export_term_id(arena, arg, exporter, lvl_map, term_map, merkle_cache)?;
            ExportExprNode::App { func: f, arg: a }
        }
        TermNode::Lam { bi, dom, body } => {
            let bn = export_name_id(arena, arena.binder_display_name(tid), exporter)?;
            let d = export_term_id(arena, dom, exporter, lvl_map, term_map, merkle_cache)?;
            let b = export_term_id(arena, body, exporter, lvl_map, term_map, merkle_cache)?;
            ExportExprNode::Lam {
                name: bn,
                ty: d,
                body: b,
                info: to_export_binder_info(bi),
            }
        }
        TermNode::ForallE { bi, dom, body } => {
            let bn = export_name_id(arena, arena.binder_display_name(tid), exporter)?;
            let d = export_term_id(arena, dom, exporter, lvl_map, term_map, merkle_cache)?;
            let b = export_term_id(arena, body, exporter, lvl_map, term_map, merkle_cache)?;
            ExportExprNode::ForallE {
                name: bn,
                ty: d,
                body: b,
                info: to_export_binder_info(bi),
            }
        }
        TermNode::LetE { ty, val, body } => {
            let bn = export_name_id(arena, arena.binder_display_name(tid), exporter)?;
            let t = export_term_id(arena, ty, exporter, lvl_map, term_map, merkle_cache)?;
            let v = export_term_id(arena, val, exporter, lvl_map, term_map, merkle_cache)?;
            let b = export_term_id(arena, body, exporter, lvl_map, term_map, merkle_cache)?;
            ExportExprNode::LetE {
                name: bn,
                ty: t,
                val: v,
                body: b,
                nondep: false,
            }
        }
        TermNode::NatLit(NatLitData::Small(v)) => {
            let mut limbs: Vec<u64> = Vec::with_capacity(1usize);
            if v != 0u64 {
                limbs.push(v);
            }
            ExportExprNode::NatVal(limbs)
        }
        TermNode::NatLit(NatLitData::Big(range)) => {
            let ls = arena.nat_limbs(range);
            let mut limbs: Vec<u64> = Vec::with_capacity(ls.len());
            limbs.extend_from_slice(ls);
            ExportExprNode::NatVal(limbs)
        }
        TermNode::StrLit(range) => {
            let bs = arena.str_lit_bytes(range);
            let mut v: Vec<u8> = Vec::with_capacity(bs.len());
            v.extend_from_slice(bs);
            let s = match String::from_utf8(v) {
                Result::Ok(st) => st,
                Result::Err(_) => String::new(),
            };
            ExportExprNode::StrVal(s)
        }
        TermNode::Proj { struct_name, field_idx, expr } => {
            let sn = export_name_id(arena, struct_name, exporter)?;
            let se = export_term_id(arena, expr, exporter, lvl_map, term_map, merkle_cache)?;
            ExportExprNode::Proj {
                type_name: sn,
                idx: field_idx as u64,
                struct_expr: se,
            }
        }
    };
    let eid = match exporter.emit_expr(tid, &enode) {
        Result::Ok(id) => id,
        Result::Err(err) => return Result::Err(GhostEmitErr::ExportFailed { err }),
    };
    let _ = term_map.insert(tid, eid);
    Result::Ok(eid)
}

// ---- Emission Entry Points --------------------------------------------------------------------------

/// Builds the per-declaration `ConstKeyTable` used by `term::merkle::decl_key`:
/// - Closed external callees bind `Interface(iface_key)` so editing their body never re-keys `decl`;
/// - Open callees and `[f::body]` targets in `decl.body_deps` bind `Impl(impl_key)`;
/// - Pinned `Init` base constants bind `BasePinned(def_hash)`.
pub fn build_callee_key_table(
    env: &Env,
    decl: &TranslatedGhostDecl,
) -> (tab: ConstKeyTable) with Alloc + Steps
    ensures true
{
    Steps::tick(1u64);
    let mut tab = env.build_const_key_table();

    // Closed external callees abstracted on `decl` strictly bind `Interface`.
    for i in 0usize..decl.abstracted_callees.len() {
        let nd = hash_name(&decl.abstracted_callees[i].callee_name);
        if let Option::Some(entry) = env.get_const_by_digest(&nd) {
            if let Option::Some(binding) = select_callee_key_binding(
                CalleeAccess::AbstractInterface,
                entry.iface_key.copy(),
                entry.impl_key,
            ) {
                let _ = tab.insert(nd, binding);
            }
        }
    }

    // Explicit `[f::body]` targets bind `Impl` so body edits invalidate only dependent laws.
    for i in 0usize..decl.body_deps.len() {
        let nd = hash_name(&decl.body_deps[i].target_name);
        if let Option::Some(entry) = env.get_const_by_digest(&nd) {
            let imp = match entry.impl_key {
                Option::Some(k) => Option::Some(k.copy()),
                Option::None => Option::Some(entry.decl_key.copy()),
            };
            if let Option::Some(binding) = select_callee_key_binding(
                CalleeAccess::ExplicitBodyDep,
                entry.iface_key.copy(),
                imp,
            ) {
                let _ = tab.insert(nd, binding);
            }
        }
    }

    tab
}

/// Computes `decl_key`, verifies zero unit axioms, inserts the constant into `env` with
/// its appropriate `ConstVisibility`, and returns its `EmittedGhostUnit`.
pub fn emit_ghost_decl_to_env(
    arena: &TermArena,
    env: &mut Env,
    decl: &TranslatedGhostDecl,
) -> (r: Result<EmittedGhostUnit, GhostEmitErr>) with Alloc + Steps + Diag
    requires arena.has_name(decl.decl.name) && arena.has_term(decl.decl.ty)
    ensures match r {
        Result::Ok(unit) => !unit.decl_hash.is_zero()
            && payload_allowed_in_user_unit(&decl.decl.payload),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    if !payload_allowed_in_user_unit(&decl.decl.payload) {
        return Result::Err(GhostEmitErr::UnitAxiomForbidden {
            item: decl.source_item,
            name: decl.name.clone(),
        });
    }

    let tab = build_callee_key_table(env, decl);
    let raw_key = match decl_key(arena, &decl.decl, &tab) {
        Result::Ok(d) => d,
        Result::Err(err) => {
            return Result::Err(GhostEmitErr::MerkleFailed {
                item: decl.source_item,
                err,
            });
        }
    };
    let name_digest = hash_name(&decl.name);
    let nz_key = ensure_nonzero_digest(raw_key, &name_digest);
    let decl_hash = DeclHash::from_digest(nz_key.copy());

    let iface_hash = match stmt_key(arena, decl.decl.level_params.as_slice(), decl.decl.ty, &tab) {
        Result::Ok(d) => d,
        Result::Err(_) => nz_key.copy(),
    };

    let (visibility, is_body_dependent, needs_proof_goal) = match &decl.kind {
        GhostDeclKind::GhostFn { open_scope } => {
            let vis = match open_scope {
                OpenScope::Closed => ConstVisibility::Closed,
                OpenScope::Module | OpenScope::Crate | OpenScope::Pub => ConstVisibility::Open,
            };
            (vis, false, false)
        }
        GhostDeclKind::Law { has_body_deps } => (
            ConstVisibility::Closed,
            *has_body_deps || decl.body_deps.len() > 0usize,
            true,
        ),
        GhostDeclKind::RewriteRuleValidThm { .. } => (
            ConstVisibility::Closed,
            decl.body_deps.len() > 0usize,
            true,
        ),
        GhostDeclKind::KernelBinding { .. } => (ConstVisibility::BasePinned, false, false),
        GhostDeclKind::RewriteRuleConst { .. } => (ConstVisibility::Open, false, false),
        GhostDeclKind::LawInstantiation { .. }
        | GhostDeclKind::GhostAdt
        | GhostDeclKind::StructuralTheory(_) => (
            ConstVisibility::Closed,
            decl.body_deps.len() > 0usize,
            false,
        ),
    };

    let impl_hash = if visibility != ConstVisibility::Closed || is_body_dependent {
        Option::Some(nz_key.copy())
    } else {
        Option::None
    };

    let val_opt = if visibility != ConstVisibility::Closed {
        match &decl.decl.payload {
            DeclPayload::Def { val, .. }
            | DeclPayload::Thm { val }
            | DeclPayload::Opaque { val } => Option::Some(val.copy()),
            _ => Option::None,
        }
    } else {
        Option::None
    };

    let mut level_params: Vec<Name> = Vec::with_capacity(decl.decl.level_params.len());
    for i in 0usize..decl.decl.level_params.len() {
        let nid = decl.decl.level_params[i];
        if arena.has_name(nid) {
            level_params.push(arena.names().materialize(nid));
        }
    }

    let entry = ConstEntry {
        name: decl.name.clone(),
        name_id: decl.decl.name.copy(),
        name_digest: name_digest.copy(),
        decl_key: nz_key.copy(),
        iface_key: iface_hash.copy(),
        impl_key: match impl_hash {
            Option::Some(d) => Option::Some(d.copy()),
            Option::None => Option::None,
        },
        kind: const_kind_of_payload(&decl.decl.payload),
        visibility,
        level_params,
        ty: decl.decl.ty.copy(),
        val: val_opt,
        axiom_footprint: Vec::new(),
    };

    match env.insert_const(entry) {
        Result::Ok(()) => {}
        Result::Err(err) => {
            return Result::Err(GhostEmitErr::EnvRejected {
                item: decl.source_item,
                err,
            });
        }
    }

    Result::Ok(EmittedGhostUnit {
        source_item: decl.source_item,
        name: decl.name.clone(),
        name_digest,
        decl_hash,
        iface_hash,
        impl_hash,
        is_body_dependent,
        needs_proof_goal,
    })
}

/// Registers every `#[simp]`, `#[ext]`, `#[elim]`, and `#[rule]` attribute on `unit` into its
/// owning module's `RuleSet` in `env`, plus module `#![auto(..)]` opt-in edges.
pub fn emit_rule_attr_registration(
    hir: &HirArena,
    env: &mut Env,
    owner_mod: HirModId,
    unit: &EmittedGhostUnit,
    rule_attrs: &[RuleAttrKind],
) -> (registered: usize) with Alloc + Steps
    requires (owner_mod.index() as usize) < hir.mods.len()
    ensures registered == rule_attrs.len()
{
    Steps::tick(1u64);
    let m = &hir.mods[owner_mod.index() as usize];
    let mod_digest = hash_name(&m.name);

    for ai in 0usize..m.auto_rule_mods.len() {
        let amid = m.auto_rule_mods[ai];
        if (amid.index() as usize) < hir.mods.len() {
            let am_digest = hash_name(&hir.mods[amid.index() as usize].name);
            env.opt_in_module(am_digest);
        }
    }

    for i in 0usize..rule_attrs.len() {
        let rk = rule_attrs[i];
        env.register_rule(mod_digest.copy(), rk, unit.name_digest.copy());
        let attr_d = rule_attr_digest(rk);
        env.register_attr(AttrEntry {
            attr_digest: attr_d,
            target_digest: unit.name_digest.copy(),
            rule_kind: Option::Some(rk),
            payload_digest: unit.decl_hash.digest(),
        });
    }

    rule_attrs.len()
}

/// Emits a batch of synthesized structural theory theorems (`Projection`, `Eta`, `Injectivity`,
/// `Disjointness`, `Exhaustiveness`) into `env`, registering `#[simp]`/`#[elim]` where marked.
pub fn emit_structural_theories(
    arena: &TermArena,
    env: &mut Env,
    module_digest: Digest,
    theories: &[StructuralTheoryDecl],
) -> (r: Result<usize, GhostEmitErr>) with Alloc + Steps
    ensures match r {
        Result::Ok(n) => n == theories.len(),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    for i in 0usize..theories.len() {
        let th = &theories[i];
        let th_name = if arena.has_name(th.decl.name) {
            arena.names().materialize(th.decl.name)
        } else {
            Name::anonymous()
        };
        if !payload_allowed_in_user_unit(&th.decl.payload) {
            return Result::Err(GhostEmitErr::UnitAxiomForbidden {
                item: th.owner_item,
                name: th_name,
            });
        }
        let name_digest = hash_name(&th_name);
        let tab = env.build_const_key_table();
        let raw_key = match decl_key(arena, &th.decl, &tab) {
            Result::Ok(d) => d,
            Result::Err(err) => {
                return Result::Err(GhostEmitErr::MerkleFailed {
                    item: th.owner_item,
                    err,
                });
            }
        };
        let nz_key = ensure_nonzero_digest(raw_key, &name_digest);
        let mut level_params: Vec<Name> = Vec::with_capacity(th.decl.level_params.len());
        for li in 0usize..th.decl.level_params.len() {
            let nid = th.decl.level_params[li];
            if arena.has_name(nid) {
                level_params.push(arena.names().materialize(nid));
            }
        }
        let entry = ConstEntry {
            name: th_name,
            name_id: th.decl.name.copy(),
            name_digest: name_digest.copy(),
            decl_key: nz_key.copy(),
            iface_key: nz_key.copy(),
            impl_key: Option::None,
            kind: const_kind_of_payload(&th.decl.payload),
            visibility: ConstVisibility::Closed,
            level_params,
            ty: th.decl.ty.copy(),
            val: Option::None,
            axiom_footprint: Vec::new(),
        };
        match env.insert_const(entry) {
            Result::Ok(()) => {}
            Result::Err(err) => {
                return Result::Err(GhostEmitErr::EnvRejected {
                    item: th.owner_item,
                    err,
                });
            }
        }
        if let Option::Some(rk) = th.auto_attr {
            env.register_rule(module_digest.copy(), rk, name_digest.copy());
            env.register_attr(AttrEntry {
                attr_digest: rule_attr_digest(rk),
                target_digest: name_digest,
                rule_kind: Option::Some(rk),
                payload_digest: nz_key,
            });
        }
    }
    Result::Ok(theories.len())
}

/// Builds the crate's `BodyDepManifest` linking every `[f::body]`-dependent law's `DeclHash` to
/// its `BodyDepRecord`s for `tlc --leaves` and incremental invalidation.
pub fn emit_body_dep_manifest(
    units: &[EmittedGhostUnit],
    body_deps: &[BodyDepRecord],
) -> (manifest: BodyDepManifest) with Alloc + Steps
    ensures manifest.len() <= body_deps.len()
{
    Steps::tick(1u64);
    let mut entries: Vec<(DeclHash, BodyDepRecord)> = Vec::new();
    for i in 0usize..body_deps.len()
        invariant entries.len() <= i
    {
        let bd = &body_deps[i];
        let mut found: Option<DeclHash> = Option::None;
        for u in 0usize..units.len() {
            if units[u].source_item == bd.dependent_law && units[u].is_body_dependent {
                found = Option::Some(units[u].decl_hash.copy());
                break;
            }
        }
        if found.is_none() {
            for u in 0usize..units.len() {
                if units[u].source_item == bd.dependent_law {
                    found = Option::Some(units[u].decl_hash.copy());
                    break;
                }
            }
        }
        if let Option::Some(dh) = found {
            entries.push((dh, bd.clone()));
        }
    }

    // Sort canonically by `DeclHash` for deterministic `--leaves` and build-graph output.
    let n = entries.len();
    for i in 1usize..n {
        let mut j = i;
        while j > 0usize
            invariant j <= i && i < entries.len()
            decreases j
        {
            if entries[j - 1usize].0.cmp(&entries[j].0) == Ordering::Greater {
                entries.swap(j - 1usize, j);
                j -= 1usize;
            } else {
                break;
            }
        }
    }

    BodyDepManifest { entries }
}

/// Constructs content-addressed `door::Goal`s via `door::goal_for_law` for every emitted user
/// `law` and `rule_valid` theorem requiring kernel proof admission.
pub fn prepare_law_goals(
    env: &Env,
    units: &[EmittedGhostUnit],
) -> (goals: Vec<(DeclHash, Goal)>) with Alloc + Steps
    ensures goals.len() <= units.len()
{
    Steps::tick(1u64);
    let mut goals: Vec<(DeclHash, Goal)> = Vec::new();
    for i in 0usize..units.len()
        invariant goals.len() <= i
    {
        let u = &units[i];
        if u.needs_proof_goal && !u.decl_hash.is_zero() {
            let dh = u.decl_hash.copy();
            let g = goal_for_law(env, dh.copy());
            goals.push((dh, g));
        }
    }
    goals
}

/// Emits an entire crate's `GhostTranslateOutput` into `env`, registers all rule sets and
/// `#![auto(..)]` scopes, builds the `[f::body]` manifest, and prepares all `law` `Goal`s.
pub fn emit_ghost_crate(
    hir: &HirArena,
    arena: &TermArena,
    env: &mut Env,
    translated: &GhostTranslateOutput,
) -> (r: Result<GhostEmitResult, GhostEmitErr>) with Alloc + Steps + Diag
    ensures match r {
        Result::Ok(res) => emitted_units_wf(&res),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    // Register crate-wide module `#![auto(..)]` opt-in edges first.
    for mi in 0usize..hir.mods.len() {
        let auto_mods = &hir.mods[mi].auto_rule_mods;
        for ai in 0usize..auto_mods.len() {
            let amid = auto_mods[ai];
            if (amid.index() as usize) < hir.mods.len() {
                let d = hash_name(&hir.mods[amid.index() as usize].name);
                env.opt_in_module(d);
            }
        }
    }

    let mut units: Vec<EmittedGhostUnit> = Vec::with_capacity(translated.decls.len());
    let mut rules_registered: usize = 0usize;
    let mut structural_theories_emitted: usize = 0usize;

    for i in 0usize..translated.decls.len() {
        let decl = &translated.decls[i];
        let unit = emit_ghost_decl_to_env(arena, env, decl)?;
        let owner_mod = if (decl.source_item.index() as usize) < hir.items.len() {
            hir.items[decl.source_item.index() as usize].parent_mod
        } else {
            HirModId::ROOT
        };
        if (owner_mod.index() as usize) < hir.mods.len() && decl.rule_attrs.len() > 0usize {
            let reg = emit_rule_attr_registration(
                hir,
                env,
                owner_mod,
                &unit,
                decl.rule_attrs.as_slice(),
            );
            rules_registered = rules_registered.saturating_add(reg);
        }
        if let GhostDeclKind::StructuralTheory(_) = &decl.kind {
            structural_theories_emitted = structural_theories_emitted.saturating_add(1usize);
        }
        units.push(unit);
    }

    let body_deps = emit_body_dep_manifest(units.as_slice(), translated.body_deps.as_slice());
    let law_goals = prepare_law_goals(env, units.as_slice());

    Result::Ok(GhostEmitResult {
        units,
        law_goals,
        body_deps,
        rules_registered,
        structural_theories_emitted,
    })
}

/// Serializes the admitted ghost declarations in `translated` into a deterministic `lean4export 3.1.0`
/// NDJSON stream via `export::ndjson::NdjsonExporter`.
pub fn write_ghost_ndjson(
    arena: &TermArena,
    translated: &GhostTranslateOutput,
    exporter: &mut NdjsonExporter,
) -> (r: Result<usize, GhostEmitErr>) with Alloc + Steps
    ensures match r {
        Result::Ok(n) => n == translated.decls.len(),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    match exporter.ensure_meta_header() {
        Result::Ok(_) => {}
        Result::Err(err) => return Result::Err(GhostEmitErr::ExportFailed { err }),
    }

    let mut lvl_map: HashMap<LevelId, u32> = HashMap::new();
    let mut term_map: HashMap<TermId, u32> = HashMap::new();
    let mut merkle_cache = MerkleCache::new();
    let empty_tab = ConstKeyTable::new();

    let n = translated.decls.len();
    let mut i: usize = 0usize;
    while i < n
        invariant i <= n
        decreases n - i
    {
        Steps::tick(1u64);
        let d = &translated.decls[i];
        if !payload_allowed_in_user_unit(&d.decl.payload) {
            return Result::Err(GhostEmitErr::UnitAxiomForbidden {
                item: d.source_item,
                name: d.name.clone(),
            });
        }

        let name_id = export_name_id(arena, d.decl.name, exporter)?;
        let mut lp_ids: Vec<u32> = Vec::with_capacity(d.decl.level_params.len());
        for li in 0usize..d.decl.level_params.len() {
            let lpid = export_name_id(arena, d.decl.level_params[li], exporter)?;
            lp_ids.push(lpid);
        }
        let ty_eid = export_term_id(arena, d.decl.ty, exporter, &mut lvl_map, &mut term_map, &mut merkle_cache)?;
        let name_digest = hash_name(&d.name);
        let decl_digest = match decl_key(arena, &d.decl, &empty_tab) {
            Result::Ok(dig) => dig,
            Result::Err(_) => name_digest.copy(),
        };

        match &d.decl.payload {
            DeclPayload::Def { val, hints } => {
                let val_eid = export_term_id(arena, *val, exporter, &mut lvl_map, &mut term_map, &mut merkle_cache)?;
                let exp_hints = match hints {
                    ReducibilityHint::Opaque => DefHints::Opaque,
                    ReducibilityHint::Abbrev => DefHints::Abbrev,
                    ReducibilityHint::Regular(h) => DefHints::Regular(*h),
                };
                let mut all_ids: Vec<u32> = Vec::with_capacity(1usize);
                all_ids.push(name_id);
                let payload = ExportDeclPayload::Def {
                    name: name_id,
                    level_params: lp_ids,
                    ty: ty_eid,
                    val: val_eid,
                    hints: exp_hints,
                    all: all_ids,
                };
                match exporter.emit_decl(decl_digest, name_digest, &payload, Option::None) {
                    Result::Ok(_) => {}
                    Result::Err(err) => return Result::Err(GhostEmitErr::ExportFailed { err }),
                }
                i += 1usize;
            }
            DeclPayload::Thm { val } => {
                let val_eid = export_term_id(arena, *val, exporter, &mut lvl_map, &mut term_map, &mut merkle_cache)?;
                let mut all_ids: Vec<u32> = Vec::with_capacity(1usize);
                all_ids.push(name_id);
                let payload = ExportDeclPayload::Thm {
                    name: name_id,
                    level_params: lp_ids,
                    ty: ty_eid,
                    val: val_eid,
                    all: all_ids,
                };
                match exporter.emit_decl(decl_digest, name_digest, &payload, Option::None) {
                    Result::Ok(_) => {}
                    Result::Err(err) => return Result::Err(GhostEmitErr::ExportFailed { err }),
                }
                i += 1usize;
            }
            DeclPayload::Opaque { val } => {
                let val_eid = export_term_id(arena, *val, exporter, &mut lvl_map, &mut term_map, &mut merkle_cache)?;
                let mut all_ids: Vec<u32> = Vec::with_capacity(1usize);
                all_ids.push(name_id);
                let payload = ExportDeclPayload::Opaque {
                    name: name_id,
                    level_params: lp_ids,
                    ty: ty_eid,
                    val: val_eid,
                    all: all_ids,
                };
                match exporter.emit_decl(decl_digest, name_digest, &payload, Option::None) {
                    Result::Ok(_) => {}
                    Result::Err(err) => return Result::Err(GhostEmitErr::ExportFailed { err }),
                }
                i += 1usize;
            }
            DeclPayload::Quot { kind } => {
                let exp_kind = match kind {
                    QuotKind::Type => ExportQuotKind::Type,
                    QuotKind::Ctor => ExportQuotKind::Ctor,
                    QuotKind::Lift => ExportQuotKind::Lift,
                    QuotKind::Ind => ExportQuotKind::Ind,
                };
                let payload = ExportDeclPayload::Quot {
                    name: name_id,
                    level_params: lp_ids,
                    ty: ty_eid,
                    kind: exp_kind,
                };
                match exporter.emit_decl(decl_digest, name_digest, &payload, Option::None) {
                    Result::Ok(_) => {}
                    Result::Err(err) => return Result::Err(GhostEmitErr::ExportFailed { err }),
                }
                i += 1usize;
            }
            DeclPayload::Induct {
                num_params,
                num_indices,
                all,
                ctors,
                num_nested,
                is_rec,
                is_reflexive,
            } => {
                let mut all_ids: Vec<u32> = Vec::with_capacity(all.len());
                for ai in 0usize..all.len() {
                    all_ids.push(export_name_id(arena, all[ai], exporter)?);
                }
                let mut ctor_ids: Vec<u32> = Vec::with_capacity(ctors.len());
                for ci in 0usize..ctors.len() {
                    ctor_ids.push(export_name_id(arena, ctors[ci], exporter)?);
                }
                let mut types: Vec<InductTypeSpec> = Vec::with_capacity(1usize);
                types.push(InductTypeSpec {
                    name: name_id,
                    level_params: lp_ids,
                    ty: ty_eid,
                    num_params: *num_params,
                    num_indices: *num_indices,
                    all: all_ids,
                    ctors: ctor_ids,
                    num_nested: *num_nested,
                    is_rec: *is_rec,
                    is_reflexive: *is_reflexive,
                });

                // Bundle immediately following `Ctor` and `Rec` records belonging to this inductive.
                let mut ctor_specs: Vec<CtorSpec> = Vec::new();
                let mut rec_specs: Vec<RecSpec> = Vec::new();
                let mut j = i + 1usize;
                while j < n
                    invariant j <= n
                    decreases n - j
                {
                    let next_d = &translated.decls[j];
                    if next_d.source_item != d.source_item {
                        break;
                    }
                    match &next_d.decl.payload {
                        DeclPayload::Ctor { induct, cidx, num_params: cp, num_fields } => {
                            let cname_id = export_name_id(arena, next_d.decl.name, exporter)?;
                            let mut clps: Vec<u32> = Vec::with_capacity(next_d.decl.level_params.len());
                            for li in 0usize..next_d.decl.level_params.len() {
                                clps.push(export_name_id(arena, next_d.decl.level_params[li], exporter)?);
                            }
                            let cty_eid = export_term_id(
                                arena,
                                next_d.decl.ty,
                                exporter,
                                &mut lvl_map,
                                &mut term_map,
                                &mut merkle_cache,
                            )?;
                            let ind_id = export_name_id(arena, *induct, exporter)?;
                            ctor_specs.push(CtorSpec {
                                name: cname_id,
                                level_params: clps,
                                ty: cty_eid,
                                induct: ind_id,
                                cidx: *cidx,
                                num_params: *cp,
                                num_fields: *num_fields,
                            });
                            j += 1usize;
                        }
                        DeclPayload::Rec {
                            all: rall,
                            num_params: rp,
                            num_indices: ri,
                            num_motives,
                            num_minors,
                            rules,
                            k,
                        } => {
                            let rname_id = export_name_id(arena, next_d.decl.name, exporter)?;
                            let mut rlps: Vec<u32> = Vec::with_capacity(next_d.decl.level_params.len());
                            for li in 0usize..next_d.decl.level_params.len() {
                                rlps.push(export_name_id(arena, next_d.decl.level_params[li], exporter)?);
                            }
                            let rty_eid = export_term_id(
                                arena,
                                next_d.decl.ty,
                                exporter,
                                &mut lvl_map,
                                &mut term_map,
                                &mut merkle_cache,
                            )?;
                            let mut rall_ids: Vec<u32> = Vec::with_capacity(rall.len());
                            for ai in 0usize..rall.len() {
                                rall_ids.push(export_name_id(arena, rall[ai], exporter)?);
                            }
                            let mut rrule_specs: Vec<RecRuleSpec> = Vec::with_capacity(rules.len());
                            for ri_idx in 0usize..rules.len() {
                                let rc = rules[ri_idx];
                                let ctor_n = export_name_id(arena, rc.ctor, exporter)?;
                                let rhs_e = export_term_id(
                                    arena,
                                    rc.rhs,
                                    exporter,
                                    &mut lvl_map,
                                    &mut term_map,
                                    &mut merkle_cache,
                                )?;
                                rrule_specs.push(RecRuleSpec {
                                    ctor: ctor_n,
                                    nfields: rc.num_fields,
                                    rhs: rhs_e,
                                });
                            }
                            rec_specs.push(RecSpec {
                                name: rname_id,
                                level_params: rlps,
                                ty: rty_eid,
                                all: rall_ids,
                                num_params: *rp,
                                num_indices: *ri,
                                num_motives: *num_motives,
                                num_minors: *num_minors,
                                rules: rrule_specs,
                                k: *k,
                            });
                            j += 1usize;
                        }
                        _ => break,
                    }
                }

                let payload = ExportDeclPayload::InductiveBlock {
                    types,
                    ctors: ctor_specs,
                    recs: rec_specs,
                };
                match exporter.emit_decl(decl_digest, name_digest, &payload, Option::None) {
                    Result::Ok(_) => {}
                    Result::Err(err) => return Result::Err(GhostEmitErr::ExportFailed { err }),
                }
                i = j;
            }
            DeclPayload::Ctor { .. } | DeclPayload::Rec { .. } => {
                // Standalone constructor/recursor already has its name and type exported above.
                i += 1usize;
            }
            DeclPayload::Axiom { .. } => {
                return Result::Err(GhostEmitErr::UnitAxiomForbidden {
                    item: d.source_item,
                    name: d.name.clone(),
                });
            }
        }
    }

    Result::Ok(n)
}

// ---- Emission & Cache-Key Laws ----------------------------------------------------------------------

/// Closed external callees always bind `Interface`, never `Impl`, so body edits never re-key external laws.
#[simp]
pub law closed_external_law_uses_interface_key(iface: Digest, imp: Option<Digest>)
    ensures key_binding_for_access_spec(CalleeAccess::AbstractInterface, iface, imp)
        == Option::Some(ConstKeyBinding::Interface(iface))
    by crush([key_binding_for_access_spec]);

/// Explicit `[f::body]` dependencies bind `Impl`, so editing the closed body invalidates only those laws.
#[simp]
pub law body_dep_law_uses_impl_key(iface: Digest, imp: Digest)
    ensures key_binding_for_access_spec(CalleeAccess::ExplicitBodyDep, iface, Option::Some(imp))
        == Option::Some(ConstKeyBinding::Impl(imp))
    by crush([key_binding_for_access_spec]);

/// User/library units are strictly forbidden from emitting `DeclPayload::Axiom`.
#[simp]
pub law zero_axioms_emitted_in_user_units(is_unsafe: bool)
    ensures !payload_allowed_in_user_unit(&DeclPayload::Axiom { is_unsafe })
    by crush([payload_allowed_in_user_unit]);
