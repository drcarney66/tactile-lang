//! Proved `NoTrap` site-safety registry and check-elision lowering rules (`compiler/lower/notrap.tl`).
//!
//! Connects proved `NoTrap { fun, site }` theorems from `compiler/model/theorems.tl` (and carried
//! across `inst` via `InstWitness.site_origins`) to Core->MIR check elimination (`pcb/model/notrap.tl`, `machine/mir/sym.tl`):
//! - Tracks per-function proved `NoTrap` sites in `FunNoTrapSet` and whole-program `NoTrapRegistry`
//!   (each backed by a verified `DeclHash` of `Pcb.no_trap`);
//! - Replaces `CoreOp::Chk` -> `MirOpX::Wrap`, `CoreOp::Narrow` -> `MirOpX::Trunc`,
//!   `CoreOp::Index` -> `MirOpX::IndexU`, `CoreOp::Update` -> `MirOpX::UpdateU`, and
//!   `Term::Trap` -> unreachable/direct jump ONLY when `has_site(site)` holds;
//! - Emits a mandatory `ir::witness::FactUse { tgt_pt, src_pt, site }` whenever any check is
//!   elided so `Sim<CoreMir>` verifies that every dropped check is backed by a cited theorem.

use compiler::model::theorems::{LinkTheoremBundle, SiteNoTrapDecl};
use derive::copy::derive;
use door::types::{DeclHash, FunId};
use ir::dialect::{
    Bin, CoreOp, PrimKey, Pt, Sg, TrapCode, Tree, W, tree_entries_sorted,
};
use ir::fun::NoTrap;
use ir::witness::{FactUse, InstWitness};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, usize};
use lang::option::Option;
use machine::mir::dialect::MirOpX;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use tactics_api::attrs::simp;

// ---- Per-Function & Program-Wide `NoTrap` Registries ------------------------------------------------

/// One proved `NoTrap` certificate entry indexing a site-safety theorem declaration.
#[derive(Copy, Clone, Eq)]
pub struct NoTrapEntry {
    /// Certified trap-free `(fun, site)` fact.
    pub fact: NoTrap,
    /// Verified kernel `DeclHash` proving `pcb::spec::no_trap(p, fact)`.
    pub proof_hash: DeclHash,
    /// True if proved per-site on a `with trap` function via `no_trap_of_core_eq_trap_fn`.
    pub per_site_trap_fn: bool,
}

/// Strictly-sorted set of proved `NoTrap` sites for a single function `fun_id`.
#[derive(Clone, Eq)]
pub struct FunNoTrapSet {
    /// Owning function identifier.
    pub fun_id: FunId,
    /// Strictly sorted map `site_id -> NoTrapEntry` (every entry has `entry.fact.fun == fun_id`).
    pub sites: Tree<u32, NoTrapEntry>,
}

impl Drop for FunNoTrapSet {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FunNoTrapSet { fun_id: _, sites } = self;
        let _ = sites;
    }
}

impl FunNoTrapSet {
    /// Constructs an empty `FunNoTrapSet` for `fun_id` (no checks may be elided).
    pub fn empty(fun_id: FunId) -> (s: FunNoTrapSet)
        ensures s.fun_id == fun_id
            && s.sites.len() == 0usize
            && tree_entries_sorted(s.sites.view())
    {
        FunNoTrapSet {
            fun_id,
            sites: Tree::new(),
        }
    }

    /// Inserts a proved `NoTrapEntry` for `(self.fun_id, site)` into `self.sites`.
    pub fn insert(&mut self, entry: NoTrapEntry) -> (prev: Option<NoTrapEntry>) with Alloc
        requires entry.fact.fun == self.fun_id && !entry.proof_hash.is_zero()
        requires tree_entries_sorted(self.sites.view())
        ensures tree_entries_sorted(self.sites.view())
        ensures self.sites.contains_key(&entry.fact.site)
    {
        self.sites.insert(entry.fact.site, entry)
    }

    /// Returns whether numbered site `site` has a proved `NoTrap` theorem in `self`.
    pub fn has_site(&self, site: u32) -> (proved: bool)
        requires tree_entries_sorted(self.sites.view())
        ensures proved <==> self.sites.contains_key(&site)
    {
        self.sites.contains_key(&site)
    }

    /// Looks up the proved `NoTrapEntry` for `site`, if any.
    pub fn get_site(&self, site: u32) -> (entry: Option<NoTrapEntry>)
        requires tree_entries_sorted(self.sites.view())
        ensures entry.is_some() <==> self.has_site(site)
    {
        match self.sites.get(&site) {
            Option::Some(e) => Option::Some(e.copy()),
            Option::None => Option::None,
        }
    }
}

/// Whole-program registry mapping each `FunId` to its proved `FunNoTrapSet`.
#[derive(Clone, Eq)]
pub struct NoTrapRegistry {
    /// Strictly sorted map `FunId -> FunNoTrapSet`.
    pub per_fun: Tree<FunId, FunNoTrapSet>,
}

impl Drop for NoTrapRegistry {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let NoTrapRegistry { per_fun } = self;
        let _ = per_fun;
    }
}

impl Default for NoTrapRegistry {
    fn default() -> (r: NoTrapRegistry)
        ensures r.per_fun.len() == 0usize && tree_entries_sorted(r.per_fun.view())
    {
        NoTrapRegistry::empty()
    }
}

impl NoTrapRegistry {
    /// Constructs an empty `NoTrapRegistry` (used under `--no-certify` or before proving).
    pub fn empty() -> (r: NoTrapRegistry)
        ensures r.per_fun.len() == 0usize && tree_entries_sorted(r.per_fun.view())
    {
        NoTrapRegistry { per_fun: Tree::new() }
    }

    /// Registers all `SiteNoTrapDecl` proofs emitted in `bundle` for `bundle.fun_id`.
    pub fn register_bundle(&mut self, bundle: &LinkTheoremBundle) with Alloc
        requires tree_entries_sorted(self.per_fun.view())
        ensures tree_entries_sorted(self.per_fun.view())
    {
        for i in 0usize..bundle.site_no_traps.len()
            invariant tree_entries_sorted(self.per_fun.view())
        {
            let decl = &bundle.site_no_traps[i];
            if !decl.decl_hash.is_zero() {
                self.register_site(decl, false);
            }
        }
    }

    /// Registers a single proved `SiteNoTrapDecl` (e.g. from `instantiate_trap_fn_site_notrap`).
    pub fn register_site(&mut self, decl: &SiteNoTrapDecl, per_site_trap_fn: bool) with Alloc
        requires !decl.decl_hash.is_zero()
        requires tree_entries_sorted(self.per_fun.view())
        ensures tree_entries_sorted(self.per_fun.view())
    {
        let fid = decl.fact.fun;
        let entry = NoTrapEntry {
            fact: decl.fact,
            proof_hash: decl.decl_hash,
            per_site_trap_fn,
        };
        let mut fun_set = match self.per_fun.remove(&fid) {
            Option::Some(existing) => existing,
            Option::None => FunNoTrapSet::empty(fid),
        };
        if !u32_tree_is_sorted(&fun_set.sites) {
            fun_set.sites = rebuild_sorted_u32_tree(fun_set.sites);
        }
        if fun_set.fun_id == fid {
            let _ = fun_set.insert(entry);
        }
        let _ = self.per_fun.insert(fid, fun_set);
    }

    /// Looks up the `FunNoTrapSet` registered for `fun_id`.
    pub fn for_fun(&self, fun_id: FunId) -> (s: Option<&FunNoTrapSet>)
        requires tree_entries_sorted(self.per_fun.view())
        ensures s.is_some() <==> self.per_fun.contains_key(&fun_id)
    {
        self.per_fun.get(&fun_id)
    }
}

// ---- Check-Elision Decisions & Ghost Specifications -------------------------------------------------

/// Lowering outcome for a trapping Core operation (`Chk`, `Narrow`, `Index`, `Update`, `SubSlice`).
#[derive(Copy, Clone, Eq)]
pub enum LoweredCheckOp {
    /// Elided check backed by a proved `NoTrap` fact (`FactUse` MUST be appended to `SimWitness.facts`).
    Elided {
        mir_op: MirOpX,
        fact: FactUse,
    },
    /// Unproved site (or `elide_enabled == false`): kept as a checked trapping MIR op.
    KeptChecked {
        mir_op: MirOpX,
    },
}

/// Lowering outcome for an explicit `Term::Trap(code)` terminator (`unreachable()` vs `trap(k)`).
#[derive(Copy, Clone, Eq)]
pub enum LoweredTrapTerm {
    /// Proved unreachable (`NoTrap` covers `code.site`): elided to a direct jump / dead fallthrough
    /// with its mandatory `FactUse` citation.
    ElidedUnreachable {
        fact: FactUse,
    },
    /// Unproved or deliberate `trap(kind)`: preserved as `Term::Trap(code)` in MIR.
    KeptTrap {
        code: TrapCode,
    },
}

/// Ghost specification: check elision for `op` at `(src_pt, site_opt)` is authorized ONLY when
/// `elide_enabled` is true, `op.may_trap()` holds, `site_opt` is `Some(site)`, and `has_notrap`
/// certifies `NoTrap { fun, site }`.
pub open(pub) ghost fn check_elision_authorized_spec(
    op: CoreOp,
    elide_enabled: bool,
    site_opt: Option<u32>,
    has_notrap: bool,
) -> bool {
    elide_enabled && op.may_trap() && site_opt.is_some() && has_notrap
}

/// Checks in O(n) whether a `Tree<u32, NoTrapEntry>` is strictly sorted by site ID.
fn u32_tree_is_sorted(t: &Tree<u32, NoTrapEntry>) -> (ok: bool)
    ensures ok <==> tree_entries_sorted(t.view())
{
    let s = t.as_slice();
    for i in 1usize..s.len() {
        if !(s[i - 1usize].0 < s[i].0) {
            return false;
        }
    }
    true
}

/// Rebuilds a `Tree<u32, NoTrapEntry>` into strictly ascending site-ID order.
fn rebuild_sorted_u32_tree(t: Tree<u32, NoTrapEntry>) -> (out: Tree<u32, NoTrapEntry>) with Alloc
    ensures tree_entries_sorted(out.view())
{
    let Tree { entries } = t;
    let mut out: Tree<u32, NoTrapEntry> = Tree::new();
    for (k, v) in entries.into_iter()
        invariant tree_entries_sorted(out.view())
    {
        let _ = out.insert(k, v);
    }
    out
}

/// Translates a `NoTrapRegistry` from generic Core₀ through `InstWitness.site_origins` to build
/// the monomorphized function's `FunNoTrapSet` (`inst_maps_notrap`).
pub fn transport_notraps_across_inst(
    src_registry: &NoTrapRegistry,
    mono_fun: FunId,
    inst_witness: &InstWitness,
) -> (dst_set: FunNoTrapSet) with Alloc
    requires tree_entries_sorted(src_registry.per_fun.view())
    requires tree_entries_sorted(inst_witness.site_origins.view())
    ensures dst_set.fun_id == mono_fun && tree_entries_sorted(dst_set.sites.view())
{
    let mut dst_set = FunNoTrapSet::empty(mono_fun);
    let origins = inst_witness.site_origins.as_slice();
    for i in 0usize..origins.len()
        invariant dst_set.fun_id == mono_fun && tree_entries_sorted(dst_set.sites.view())
    {
        let (tgt_site, origin) = origins[i];
        match src_registry.for_fun(origin.fun) {
            Option::Some(src_set) => {
                if u32_tree_is_sorted(&src_set.sites) {
                    match src_set.get_site(origin.site) {
                        Option::Some(src_entry) => {
                            if !src_entry.proof_hash.is_zero() {
                                let transported = NoTrapEntry {
                                    fact: NoTrap::new(mono_fun, tgt_site),
                                    proof_hash: src_entry.proof_hash,
                                    per_site_trap_fn: src_entry.per_site_trap_fn,
                                };
                                let _ = dst_set.insert(transported);
                            }
                        }
                        Option::None => {}
                    }
                }
            }
            Option::None => {}
        }
    }
    dst_set
}

/// Decides how a trapping Core operation `op` at `src_pt` lowers into MIR at `tgt_pt`, replacing
/// `Chk` -> `Wrap`, `Narrow` -> `Trunc`, `Index` -> `IndexU`, and `Update` -> `UpdateU` ONLY when
/// `site_opt` is covered by a proved `NoTrap` entry in `notraps`.
pub open fn lower_trapping_core_op(
    op: CoreOp,
    src_pt: Pt,
    tgt_pt: Pt,
    site_opt: Option<u32>,
    notraps: &FunNoTrapSet,
    elide_enabled: bool,
) -> (res: LoweredCheckOp)
    requires op.may_trap()
    requires tree_entries_sorted(notraps.sites.view())
    ensures match res {
        LoweredCheckOp::Elided { mir_op, fact } => {
            !mir_op.has_trap_if()
                && elide_enabled
                && site_opt == Option::Some(fact.site)
                && notraps.has_site(fact.site)
                && fact.src_pt == src_pt
                && fact.tgt_pt == tgt_pt
        }
        LoweredCheckOp::KeptChecked { mir_op } => mir_op.has_trap_if(),
    }
{
    let can_elide = match site_opt {
        Option::Some(site) => elide_enabled && notraps.has_site(site),
        Option::None => false,
    };
    match (op, site_opt, can_elide) {
        (CoreOp::Chk(bin, sg, w), Option::Some(site), true) => LoweredCheckOp::Elided {
            mir_op: MirOpX::Wrap(bin, w, PrimKey::ArithWrap(bin, sg, w)),
            fact: FactUse::new(tgt_pt, src_pt, site),
        },
        (CoreOp::Narrow(_, w_from, _, w_to), Option::Some(site), true) => LoweredCheckOp::Elided {
            mir_op: MirOpX::Trunc(w_from, w_to),
            fact: FactUse::new(tgt_pt, src_pt, site),
        },
        (CoreOp::Index, Option::Some(site), true) => LoweredCheckOp::Elided {
            mir_op: MirOpX::IndexU,
            fact: FactUse::new(tgt_pt, src_pt, site),
        },
        (CoreOp::Update, Option::Some(site), true) => LoweredCheckOp::Elided {
            mir_op: MirOpX::UpdateU,
            fact: FactUse::new(tgt_pt, src_pt, site),
        },
        (CoreOp::Chk(bin, sg, w), _, _) => LoweredCheckOp::KeptChecked {
            mir_op: MirOpX::Chk(bin, sg, w),
        },
        (CoreOp::Narrow(sg_f, w_f, sg_t, w_t), _, _) => LoweredCheckOp::KeptChecked {
            mir_op: MirOpX::Narrow(sg_f, w_f, sg_t, w_t),
        },
        (CoreOp::Index, _, _) => LoweredCheckOp::KeptChecked { mir_op: MirOpX::Index },
        (CoreOp::Update, _, _) => LoweredCheckOp::KeptChecked { mir_op: MirOpX::Update },
        _ => LoweredCheckOp::KeptChecked { mir_op: MirOpX::SubSlice },
    }
}

/// Decides whether an explicit `Term::Trap(code)` at `(src_pt, tgt_pt)` may be elided as proved
/// unreachable using `notraps`.
pub fn lower_trap_terminator(
    code: TrapCode,
    src_pt: Pt,
    tgt_pt: Pt,
    notraps: &FunNoTrapSet,
    elide_enabled: bool,
) -> (res: LoweredTrapTerm)
    requires tree_entries_sorted(notraps.sites.view())
    ensures match res {
        LoweredTrapTerm::ElidedUnreachable { fact } => {
            elide_enabled
                && notraps.has_site(code.site)
                && fact == FactUse::new(tgt_pt, src_pt, code.site)
        }
        LoweredTrapTerm::KeptTrap { code: c } => c == code,
    }
{
    if elide_enabled && notraps.has_site(code.site) {
        LoweredTrapTerm::ElidedUnreachable {
            fact: FactUse::new(tgt_pt, src_pt, code.site),
        }
    } else {
        LoweredTrapTerm::KeptTrap { code }
    }
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// When a site has no proved `NoTrap` entry (or elision is disabled), `lower_trapping_core_op`
/// ALWAYS preserves the checked trapping MIR operation.
#[simp]
pub law unproved_site_never_elides_check(
    op: CoreOp,
    src_pt: Pt,
    tgt_pt: Pt,
    site: u32,
    notraps: FunNoTrapSet,
)
    requires op.may_trap()
    requires tree_entries_sorted(notraps.sites.view())
    requires !notraps.has_site(site)
    ensures match lower_trapping_core_op(op, src_pt, tgt_pt, Option::Some(site), &notraps, true) {
        LoweredCheckOp::KeptChecked { mir_op } => mir_op.has_trap_if(),
        LoweredCheckOp::Elided { .. } => false,
    }
    by crush([lower_trapping_core_op::ensures(op, src_pt, tgt_pt, Option::Some(site), &notraps, true)]);

/// A proved `CoreOp::Chk(bin, sg, w)` lowers to wrapping `MirOpX::Wrap` with a matching `FactUse`.
#[simp]
pub law proved_chk_lowers_to_wrap_with_fact(
    bin: Bin,
    sg: Sg,
    w: W,
    src_pt: Pt,
    tgt_pt: Pt,
    site: u32,
    notraps: FunNoTrapSet,
)
    requires tree_entries_sorted(notraps.sites.view())
    requires notraps.has_site(site)
    ensures lower_trapping_core_op(
        CoreOp::Chk(bin, sg, w),
        src_pt,
        tgt_pt,
        Option::Some(site),
        &notraps,
        true,
    ) == (LoweredCheckOp::Elided {
        mir_op: MirOpX::Wrap(bin, w, PrimKey::ArithWrap(bin, sg, w)),
        fact: FactUse::new(tgt_pt, src_pt, site),
    })
    by crush([lower_trapping_core_op, CoreOp::may_trap]);

/// A proved `CoreOp::Index` lowers to unchecked `MirOpX::IndexU` with a matching `FactUse`.
#[simp]
pub law proved_index_lowers_to_index_u(
    src_pt: Pt,
    tgt_pt: Pt,
    site: u32,
    notraps: FunNoTrapSet,
)
    requires tree_entries_sorted(notraps.sites.view())
    requires notraps.has_site(site)
    ensures lower_trapping_core_op(
        CoreOp::Index,
        src_pt,
        tgt_pt,
        Option::Some(site),
        &notraps,
        true,
    ) == (LoweredCheckOp::Elided {
        mir_op: MirOpX::IndexU,
        fact: FactUse::new(tgt_pt, src_pt, site),
    })
    by crush([lower_trapping_core_op, CoreOp::may_trap]);
