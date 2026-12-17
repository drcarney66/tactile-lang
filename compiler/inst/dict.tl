//! `#[dict]` polymorphic preservation, per-crate code-size budget valve, and `CallInd` dictionary
//! specialization (`compiler/inst/dict.tl`).
//!
//! Implements the polymorphic size-control side of `inst`:
//! - Honors explicit `#[dict]` attributes by keeping a single polymorphic Core body with indirect
//!   dictionary calls (`Inst::CallInd`) rather than exploding code size across type instances;
//! - Enforces a per-crate `CodeSizeBudget` valve that falls back to `#[dict]` polymorphic dispatch
//!   once monomorphized code estimates exceed the crate's configured byte cap;
//! - Specializes `Inst::CallInd` through statically known constant dictionaries into direct
//!   `Inst::Call(Callee::Direct(..))` instructions, recording every specialization in
//!   `InstWitness.dict_specs` for `pcb::inst::inst::inst_check`.

use derive::copy::derive;
use door::types::FunId;
use ir::dialect::{CoreDX, CoreOp, Pt, Tree, TyIx, TyShape, Val, tree_entries_sorted};
use ir::fun::{Block, Callee, Edge, FunArena, Inst, Opnd, Term};
use ir::pass::{PassErr, PassRow};
use ir::witness::InstWitness;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::hash::Hash;
use tactics_api::attrs::simp;

// ---- Code-Size Budget & Polymorphic Dispatch Strategy -----------------------------------------------

/// Default per-crate monomorphization code-size budget in estimated machine bytes (`256 KiB`).
pub const DEFAULT_CRATE_MONO_BUDGET_BYTES: u64 = 262144u64;

/// Default per-function maximum number of concrete specializations before falling back to `#[dict]`.
pub const DEFAULT_MAX_INSTANCES_PER_FN: u32 = 32u32;

/// Dispatch policy governing whether a generic Core₀ function is monomorphized or kept polymorphic.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum PolyDecision {
    /// Specialize a dedicated monomorphic `FunId` for this concrete type-argument tuple.
    Monomorphize,
    /// Keep one polymorphic Core body passing explicit trait dictionaries (`Inst::CallInd`).
    KeepPolymorphicDict,
}

/// Reason a generic call was kept polymorphic instead of monomorphized.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum DictKeepReason {
    /// Function carries an explicit `#[dict]` source attribute.
    ExplicitDictAttr,
    /// Per-crate monomorphization byte budget would be exceeded.
    CrateBudgetExceeded,
    /// Generic function reached its per-function specialization cap.
    PerFnCapReached,
}

/// Per-crate monomorphization code-size budget tracker.
#[derive(Copy, Clone, Eq)]
pub struct CodeSizeBudget {
    /// Maximum cumulative estimated monomorphized bytes allowed for this crate.
    pub max_bytes: u64,
    /// Estimated monomorphized bytes committed so far.
    pub used_bytes: u64,
    /// Maximum concrete specializations allowed for any single generic function.
    pub max_instances_per_fn: u32,
    /// Count of generic calls that fell back to `#[dict]` due to budget pressure.
    pub dict_fallbacks: u32,
}

impl Default for CodeSizeBudget {
    open(pub) fn default() -> (b: CodeSizeBudget)
        ensures b.max_bytes == DEFAULT_CRATE_MONO_BUDGET_BYTES
            && b.used_bytes == 0u64
            && b.max_instances_per_fn == DEFAULT_MAX_INSTANCES_PER_FN
            && b.dict_fallbacks == 0u32
    {
        CodeSizeBudget {
            max_bytes: DEFAULT_CRATE_MONO_BUDGET_BYTES,
            used_bytes: 0u64,
            max_instances_per_fn: DEFAULT_MAX_INSTANCES_PER_FN,
            dict_fallbacks: 0u32,
        }
    }
}

impl CodeSizeBudget {
    /// Constructs a `CodeSizeBudget` with explicit byte cap and per-function specialization cap.
    pub open(pub) fn new(max_bytes: u64, max_instances_per_fn: u32) -> (b: CodeSizeBudget)
        ensures b.max_bytes == max_bytes
            && b.used_bytes == 0u64
            && b.max_instances_per_fn == max_instances_per_fn
            && b.dict_fallbacks == 0u32
    {
        CodeSizeBudget {
            max_bytes,
            used_bytes: 0u64,
            max_instances_per_fn,
            dict_fallbacks: 0u32,
        }
    }

    /// Remaining monomorphization byte budget before `#[dict]` fallback activates.
    pub open(pub) fn remaining_bytes(self) -> (rem: u64)
        ensures rem == self.max_bytes.saturating_sub(self.used_bytes)
    {
        self.max_bytes.saturating_sub(self.used_bytes)
    }

    /// Whether allocating `est_bytes` for one more monomorphic instance fits within `self`.
    pub open(pub) fn can_afford(self, est_bytes: u64, existing_instances: u32) -> (ok: bool)
        ensures ok <==> (existing_instances < self.max_instances_per_fn
            && est_bytes <= self.remaining_bytes())
    {
        existing_instances < self.max_instances_per_fn && est_bytes <= self.remaining_bytes()
    }

    /// Commits `est_bytes` to `self.used_bytes` (saturating at `u64::MAX`).
    pub fn charge(&mut self, est_bytes: u64)
        ensures self.used_bytes == old(self).used_bytes.saturating_add(est_bytes)
            && self.max_bytes == old(self).max_bytes
    {
        self.used_bytes = self.used_bytes.saturating_add(est_bytes);
    }

    /// Increments the counted `#[dict]` fallback telemetry counter.
    pub fn record_fallback(&mut self)
        ensures self.dict_fallbacks == old(self).dict_fallbacks.saturating_add(1u32)
    {
        self.dict_fallbacks = self.dict_fallbacks.saturating_add(1u32);
    }
}

// ---- Dictionary Vtable Descriptors & Known-Dict Specialization Records ------------------------------

/// One method slot inside a runtime trait dictionary vtable (`#[dict]`).
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub struct DictMethodSlot {
    /// Zero-based field index inside the dictionary aggregate.
    pub slot_ix: u32,
    /// Concrete target `FunId` stored in this dictionary slot.
    pub target_fun: FunId,
}

/// Concrete trait dictionary layout mapping method slots to their resolved `FunId`s.
#[derive(Clone, Eq)]
pub struct DictLayout {
    /// Unique identifier of this concrete `(Trait, SelfTy, Args)` dictionary instance.
    pub dict_id: u64,
    /// Core₀ aggregate `TyIx` representing this dictionary tuple of `TyShape::Fn` entries.
    pub dict_ty: TyIx,
    /// Ordered method slots in ascending `slot_ix` order.
    pub slots: Vec<DictMethodSlot>,
}

impl Drop for DictLayout {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DictLayout { dict_id: _, dict_ty: _, slots } = self;
        let _ = slots;
    }
}

impl DictLayout {
    /// Looks up the concrete `FunId` bound at method slot `slot_ix`.
    pub fn method_at(&self, slot_ix: u32) -> (target: Option<FunId>)
        ensures match target {
            Option::Some(fid) => exists i: Nat {
                i < self.slots.view().len()
                    && self.slots.view().index_at(i).slot_ix == slot_ix
                    && self.slots.view().index_at(i).target_fun == fid
            },
            Option::None => true,
        }
    {
        for i in 0usize..self.slots.len() {
            let slot = self.slots[i];
            if slot.slot_ix == slot_ix {
                return Option::Some(slot.target_fun);
            }
        }
        Option::None
    }
}

/// Recorded `Inst::CallInd` specialization into `Inst::Call(Callee::Direct(callee))` for
/// `InstWitness.dict_specs` (`pcb::inst::inst::InstWitness`).
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub struct DictSpecSite {
    /// Numbered site or instruction key stored in `InstWitness.dict_specs`.
    pub site_key: u32,
    /// Program point of the specialized `Inst::CallInd` instruction.
    pub pt: Pt,
    /// Concrete direct callee `FunId` resolved from the statically known dictionary slot.
    pub callee: FunId,
}

/// Table of concrete trait dictionaries available during monomorphization and devirtualization.
#[derive(Clone, Eq)]
pub struct DictTable {
    /// Sorted map from dictionary ID to its concrete `DictLayout`.
    pub layouts: Tree<u64, DictLayout>,
}

impl Drop for DictTable {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DictTable { layouts } = self;
        let _ = layouts;
    }
}

impl Default for DictTable {
    fn default() -> (t: DictTable)
        ensures t.layouts.len() == 0usize && tree_entries_sorted(t.layouts.view())
    {
        DictTable { layouts: Tree::new() }
    }
}

impl DictTable {
    /// Creates an empty `DictTable`.
    pub fn new() -> (t: DictTable)
        ensures t.layouts.len() == 0usize && tree_entries_sorted(t.layouts.view())
    {
        DictTable { layouts: Tree::new() }
    }

    /// Registers a concrete `DictLayout` in `self.layouts`.
    pub fn insert(&mut self, layout: DictLayout) -> (prev: Option<DictLayout>) with Alloc
        requires tree_entries_sorted(self.layouts.view())
        ensures tree_entries_sorted(self.layouts.view())
    {
        let id = layout.dict_id;
        self.layouts.insert(id, layout)
    }

    /// Looks up a registered `DictLayout` by `dict_id`.
    pub fn get(&self, dict_id: u64) -> (r: Option<&DictLayout>)
        requires tree_entries_sorted(self.layouts.view())
        ensures r.is_some() <==> self.layouts.contains_key(&dict_id)
    {
        self.layouts.get(&dict_id)
    }
}

// ---- Ghost Specifications & Decision Routines -------------------------------------------------------

/// Normative `#[dict]` / code-size budget decision predicate:
/// monomorphization is allowed iff the function does NOT carry `#[dict]` and `budget` can afford
/// both the estimated byte footprint and the per-function specialization count.
pub open(pub) ghost fn dict_budget_allows_mono(
    has_dict_attr: bool,
    est_bytes: u64,
    existing_instances: u32,
    budget: CodeSizeBudget,
) -> bool {
    !has_dict_attr && budget.can_afford(est_bytes, existing_instances)
}

/// Normative dispatch rule: a function kept polymorphic under `PolyDecision::KeepPolymorphicDict`
/// leaves its trait-method calls as `Inst::CallInd` through the passed dictionary.
pub open(pub) ghost fn dict_call_stays_call_ind_spec(decision: PolyDecision) -> bool {
    decision == PolyDecision::KeepPolymorphicDict
}

/// Decides whether a generic function instantiation should monomorphize or fall back to `#[dict]`,
/// returning an optional `DictKeepReason` when kept polymorphic.
pub open(pub) fn choose_poly_strategy(
    has_dict_attr: bool,
    est_bytes: u64,
    existing_instances: u32,
    budget: CodeSizeBudget,
) -> (res: (PolyDecision, Option<DictKeepReason>))
    ensures (res.0 == PolyDecision::Monomorphize)
        <==> dict_budget_allows_mono(has_dict_attr, est_bytes, existing_instances, budget)
    ensures (res.0 == PolyDecision::KeepPolymorphicDict) <==> res.1.is_some()
{
    if has_dict_attr {
        (PolyDecision::KeepPolymorphicDict, Option::Some(DictKeepReason::ExplicitDictAttr))
    } else if existing_instances >= budget.max_instances_per_fn {
        (PolyDecision::KeepPolymorphicDict, Option::Some(DictKeepReason::PerFnCapReached))
    } else if est_bytes > budget.remaining_bytes() {
        (PolyDecision::KeepPolymorphicDict, Option::Some(DictKeepReason::CrateBudgetExceeded))
    } else {
        (PolyDecision::Monomorphize, Option::None)
    }
}

/// Estimates the monomorphized machine-code footprint in bytes of Core₀ function `f` for
/// `CodeSizeBudget` accounting (proportional to straight-line instructions and block count).
pub fn estimate_mono_code_bytes(f: &FunArena<CoreDX>) -> (bytes: u64)
    requires tree_entries_sorted(f.blocks.view())
    ensures true
{
    let mut total: u64 = 32u64;
    let blocks = f.blocks.as_slice();
    for bi in 0usize..blocks.len() {
        let blk = &blocks[bi].1;
        total = total.saturating_add(16u64);
        for ii in 0usize..blk.body.len() {
            let inst_bytes: u64 = match &blk.body[ii].0 {
                Inst::Op(tagged, _) => match tagged.op {
                    CoreOp::TokOp(_) => 0u64,
                    CoreOp::ArrSplat(n) => 8u64.saturating_add((n as u64).saturating_mul(4u64)),
                    CoreOp::Chk(_, _, _)
                    | CoreOp::Narrow(_, _, _, _)
                    | CoreOp::Index
                    | CoreOp::Update
                    | CoreOp::SubSlice => 12u64,
                    _ => 8u64,
                },
                Inst::Call(_, _) => 16u64,
                Inst::CallInd(_, _) => 20u64,
            };
            total = total.saturating_add(inst_bytes);
        }
        let term_bytes: u64 = match &blk.term {
            Term::Jump(_) | Term::Return(_) | Term::Trap(_) => 4u64,
            Term::Branch(_, _, _) => 8u64,
            Term::TailCall(_, _) => 12u64,
            Term::Switch(_, cases, _) => {
                16u64.saturating_add((cases.len() as u64).saturating_mul(8u64))
            }
        };
        total = total.saturating_add(term_bytes);
    }
    total
}

/// Builds a concrete `DictLayout` from ordered `(slot_ix, target_fun)` method pairs and its Core₀
/// dictionary `TyIx`.
pub fn build_dict_layout(
    dict_id: u64,
    dict_ty: TyIx,
    methods: &[(u32, FunId)],
) -> (layout: DictLayout) with Alloc
    ensures layout.dict_id == dict_id
        && layout.dict_ty == dict_ty
        && layout.slots.len() == methods.len()
{
    let mut slots: Vec<DictMethodSlot> = Vec::with_capacity(methods.len());
    for i in 0usize..methods.len()
        invariant slots.len() == i
    {
        let (slot_ix, target_fun) = methods[i];
        slots.push(DictMethodSlot { slot_ix, target_fun });
    }
    for i in 1usize..slots.len()
        invariant slots.len() == methods.len()
    {
        let mut j = i;
        while j > 0usize && slots[j - 1usize].slot_ix > slots[j].slot_ix
            invariant j <= i && slots.len() == methods.len()
            decreases j
        {
            slots.swap(j - 1usize, j);
            j -= 1usize;
        }
    }
    DictLayout { dict_id, dict_ty, slots }
}

/// Looks up a `u32 -> u64` dictionary binding in a small association slice.
fn lookup_u32_u64(pairs: &[(u32, u64)], key: u32) -> Option<u64> {
    for i in 0usize..pairs.len() {
        if pairs[i].0 == key {
            return Option::Some(pairs[i].1);
        }
    }
    Option::None
}

/// Looks up a `u32 -> FunId` constant-function binding in a small association slice.
fn lookup_u32_fun(pairs: &[(u32, FunId)], key: u32) -> Option<FunId> {
    for i in 0usize..pairs.len() {
        if pairs[i].0 == key {
            return Option::Some(pairs[i].1);
        }
    }
    Option::None
}

/// Resolves an operand to a statically known dictionary ID inside the current block.
fn resolve_opnd_dict(
    opnd: &Opnd<CoreDX>,
    param_dicts: &[(u32, u64)],
    res_dicts: &[(u32, u64)],
) -> Option<u64> {
    match opnd {
        Opnd::Param(k) => lookup_u32_u64(param_dicts, *k),
        Opnd::Res(r) => lookup_u32_u64(res_dicts, *r),
        Opnd::Lit(_) => Option::None,
    }
}

/// Resolves an indirect-call target operand to a statically known `FunId`.
fn resolve_opnd_fun(opnd: &Opnd<CoreDX>, res_funs: &[(u32, FunId)]) -> Option<FunId> {
    match opnd {
        Opnd::Res(r) => lookup_u32_fun(res_funs, *r),
        Opnd::Lit(Val::Fn(fid)) => Option::Some(*fid),
        _ => Option::None,
    }
}

/// Propagates known dictionary parameter bindings along a single outgoing edge `edge`.
fn propagate_edge_dicts(
    edge: &Edge<CoreDX>,
    src_param_dicts: &[(u32, u64)],
    src_res_dicts: &[(u32, u64)],
    block_dicts: &mut Tree<u32, Vec<(u32, u64)>>,
) with Alloc
    requires tree_entries_sorted(block_dicts.view())
    ensures tree_entries_sorted(block_dicts.view())
{
    let mut forwarded: Vec<(u32, u64)> = Vec::new();
    for pi in 0usize..edge.args.len() {
        match resolve_opnd_dict(&edge.args[pi], src_param_dicts, src_res_dicts) {
            Option::Some(did) => forwarded.push((u32::truncate(pi), did)),
            Option::None => {}
        }
    }
    match block_dicts.get(&edge.to) {
        Option::None => {
            let _ = block_dicts.insert(edge.to, forwarded);
        }
        Option::Some(existing) => {
            let mut intersected: Vec<(u32, u64)> = Vec::new();
            for i in 0usize..existing.len() {
                let (k, d0) = existing[i];
                match lookup_u32_u64(forwarded.as_slice(), k) {
                    Option::Some(d1) => {
                        if d0 == d1 {
                            intersected.push((k, d0));
                        }
                    }
                    Option::None => {}
                }
            }
            let _ = block_dicts.insert(edge.to, intersected);
        }
    }
}

/// Performs intra-block dictionary constant propagation over `fun`, rewriting every `Inst::CallInd`
/// whose target is extracted (`CoreOp::Get(slot)`) from a known dictionary in `dict_table` into a
/// direct `Inst::Call(Callee::Direct(fid), args)` and recording each specialization in
/// `witness.dict_specs` (`pcb::inst::inst::inst_check`).
pub fn specialize_known_dict_calls(
    fun: &mut FunArena<CoreDX>,
    dict_table: &DictTable,
    known_param_dicts: &[(u32, u64)],
    witness: &mut InstWitness,
) -> (specs: Result<Vec<DictSpecSite>, PassErr>) with PassRow
    requires tree_entries_sorted(fun.blocks.view())
    requires tree_entries_sorted(fun.sites.view())
    requires tree_entries_sorted(dict_table.layouts.view())
    requires tree_entries_sorted(witness.dict_specs.view())
    ensures tree_entries_sorted(fun.blocks.view())
    ensures tree_entries_sorted(witness.dict_specs.view())
{
    let mut entry_dicts: Vec<(u32, u64)> = Vec::with_capacity(known_param_dicts.len());
    for i in 0usize..known_param_dicts.len() {
        entry_dicts.push(known_param_dicts[i]);
    }
    let mut block_dicts: Tree<u32, Vec<(u32, u64)>> = Tree::new();
    let _ = block_dicts.insert(fun.entry, entry_dicts);

    let mut specs: Vec<DictSpecSite> = Vec::new();
    let mut updated_blocks: Vec<(u32, Block<CoreDX>)> = Vec::new();
    let mut fallback_site_key: u32 = 0u32;
    let site_entries = fun.sites.as_slice();
    for si in 0usize..site_entries.len() {
        if site_entries[si].0 >= fallback_site_key {
            fallback_site_key = site_entries[si].0.saturating_add(1u32);
        }
    }

    let blocks_slice = fun.blocks.as_slice();
    for bi in 0usize..blocks_slice.len()
        invariant tree_entries_sorted(block_dicts.view())
        invariant tree_entries_sorted(witness.dict_specs.view())
    {
        let blk_id = blocks_slice[bi].0;
        let blk = &blocks_slice[bi].1;
        let param_dicts: Vec<(u32, u64)> = match block_dicts.get(&blk_id) {
            Option::Some(ds) => ds.clone(),
            Option::None => Vec::new(),
        };
        let mut res_dicts: Vec<(u32, u64)> = Vec::new();
        let mut res_funs: Vec<(u32, FunId)> = Vec::new();
        let mut new_body: Vec<(Inst<CoreDX>, Vec<TyIx>)> = Vec::with_capacity(blk.body.len());
        let mut changed = false;
        let mut next_res: u32 = 0u32;

        for at in 0usize..blk.body.len()
            invariant tree_entries_sorted(witness.dict_specs.view())
        {
            let inst = &blk.body[at].0;
            let res_tys = &blk.body[at].1;
            let pt = Pt::new(blk_id, u32::truncate(at));

            match inst {
                Inst::Op(tagged, args) => {
                    match tagged.op {
                        CoreOp::Get(slot_ix) => {
                            if args.len() >= 1usize {
                                match resolve_opnd_dict(
                                    &args[0usize],
                                    param_dicts.as_slice(),
                                    res_dicts.as_slice(),
                                ) {
                                    Option::Some(did) => {
                                        match dict_table.get(did) {
                                            Option::Some(layout) => {
                                                match layout.method_at(slot_ix) {
                                                    Option::Some(fid) => {
                                                        res_funs.push((next_res, fid));
                                                    }
                                                    Option::None => {}
                                                }
                                            }
                                            Option::None => {}
                                        }
                                    }
                                    Option::None => {}
                                }
                            }
                        }
                        CoreOp::FnRef(fid) => {
                            res_funs.push((next_res, fid));
                        }
                        CoreOp::Select => {
                            if args.len() >= 3usize {
                                match (
                                    resolve_opnd_dict(
                                        &args[1usize],
                                        param_dicts.as_slice(),
                                        res_dicts.as_slice(),
                                    ),
                                    resolve_opnd_dict(
                                        &args[2usize],
                                        param_dicts.as_slice(),
                                        res_dicts.as_slice(),
                                    ),
                                ) {
                                    (Option::Some(d1), Option::Some(d2)) => {
                                        if d1 == d2 {
                                            res_dicts.push((next_res, d1));
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                        _ => {}
                    }
                    new_body.push((inst.clone(), res_tys.clone()));
                }
                Inst::Call(_, _) => {
                    new_body.push((inst.clone(), res_tys.clone()));
                }
                Inst::CallInd(target, args) => {
                    match resolve_opnd_fun(target, res_funs.as_slice()) {
                        Option::Some(fid) => {
                            let site_key = match fun.site_of(pt) {
                                Option::Some(sk) => sk,
                                Option::None => {
                                    let sk = fallback_site_key;
                                    fallback_site_key = fallback_site_key.saturating_add(1u32);
                                    sk
                                }
                            };
                            let _ = witness.add_dict_spec(site_key, fid);
                            specs.push(DictSpecSite { site_key, pt, callee: fid });
                            new_body.push((
                                Inst::Call(Callee::Direct(fid), args.clone()),
                                res_tys.clone(),
                            ));
                            changed = true;
                        }
                        Option::None => {
                            new_body.push((inst.clone(), res_tys.clone()));
                        }
                    }
                }
            }
            next_res = next_res.wrapping_add(u32::truncate(res_tys.len()));
        }

        match &blk.term {
            Term::Jump(e) => {
                propagate_edge_dicts(e, param_dicts.as_slice(), res_dicts.as_slice(), &mut block_dicts);
            }
            Term::Branch(_, t_edge, f_edge) => {
                propagate_edge_dicts(t_edge, param_dicts.as_slice(), res_dicts.as_slice(), &mut block_dicts);
                propagate_edge_dicts(f_edge, param_dicts.as_slice(), res_dicts.as_slice(), &mut block_dicts);
            }
            Term::Switch(_, cases, def_edge) => {
                let cs = cases.as_slice();
                for ci in 0usize..cs.len()
                    invariant tree_entries_sorted(block_dicts.view())
                {
                    propagate_edge_dicts(&cs[ci].1, param_dicts.as_slice(), res_dicts.as_slice(), &mut block_dicts);
                }
                propagate_edge_dicts(def_edge, param_dicts.as_slice(), res_dicts.as_slice(), &mut block_dicts);
            }
            Term::TailCall(_, _) | Term::Return(_) | Term::Trap(_) => {}
        }

        if changed {
            updated_blocks.push((
                blk_id,
                Block::new(blk.params.clone(), new_body, blk.term.clone()),
            ));
        }
    }

    for (blk_id, new_blk) in updated_blocks.into_iter()
        invariant tree_entries_sorted(fun.blocks.view())
    {
        let _ = fun.insert_block(blk_id, new_blk);
    }

    Result::Ok(specs)
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// Any function annotated with `#[dict]` is always preserved as a single polymorphic copy,
/// regardless of how much crate code-size budget remains.
#[simp]
pub law dict_attr_preserves_polymorphic_copy(
    est_bytes: u64,
    existing: u32,
    budget: CodeSizeBudget,
)
    ensures choose_poly_strategy(true, est_bytes, existing, budget).0
        == PolyDecision::KeepPolymorphicDict
    by crush([choose_poly_strategy]);

/// An instantiation whose estimated size exceeds `budget.remaining_bytes()` falls back to `#[dict]`.
#[simp]
pub law over_budget_falls_back_to_dict(
    est_bytes: u64,
    existing: u32,
    budget: CodeSizeBudget,
)
    requires est_bytes > budget.remaining_bytes()
    ensures !dict_budget_allows_mono(false, est_bytes, existing, budget)
        && choose_poly_strategy(false, est_bytes, existing, budget).0
            == PolyDecision::KeepPolymorphicDict
    by crush([dict_budget_allows_mono, choose_poly_strategy, CodeSizeBudget::can_afford]);
