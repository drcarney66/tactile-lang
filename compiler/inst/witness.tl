//! `InstWitness` builder and pre-validation helpers for `pcb::inst::inst::inst_check`
//! (`compiler/inst/witness.tl`).
//!
//! Produces `ir::witness::InstWitness` records (`pcb/inst/inst.tl`):
//! - Builds `ty_map: Radix<TyIx>` and `param_map: Radix<TyIx>` mapping generic source `FunSpec.types`
//!   into monomorphized target `FunSpec.types` while preserving components-first order and packed
//!   `FunSpec.linear` linearity bits;
//! - Records `CallInd` dictionary specializations in strictly-sorted `dict_specs: Tree<u32, FunId>`;
//! - Records sequential affine-renamed `InlineSite` entries, cited `callee_facts: Vec<NoTrap>`, and
//!   strictly-sorted `site_origins: Tree<u32, NoTrap>` for `inst_maps_notrap`;
//! - Tracks the exact set of `InlinedCalleeDep` implementation hashes so the caller's `CertKey`
//!   depends on every inlined callee's body and on no other callee's body.

use crate::dict::DictSpecSite;
use crate::inline::{InlinedCalleeDep, InlinedSiteOutcome};
use derive::copy::derive;
use door::types::{Digest, FunId};
use ir::dialect::{Radix, Tree, TyIx, TyShape, tree_entries_sorted};
use ir::fun::{FunSpec, NoTrap};
use ir::pass::PassErr;
use ir::witness::{InlineSite, InstWitness};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use tactics_api::attrs::simp;

// ---- Witness Validation Errors & Builder State ------------------------------------------------------

/// Pre-check diagnostic returned when an assembled `InstWitness` violates an `inst_check` invariant.
#[derive(Copy, Clone, Eq)]
pub enum InstWitnessErr {
    /// Source type table index `src_ix` had no target mapping in `ty_map`.
    UnmappedSourceType { src_ix: u32 },
    /// Generic type parameter `param_ix` had no target mapping in `param_map`.
    UnmappedGenericParam { param_ix: u32 },
    /// Mapped target `TyIx` disagreed on linearity bit with its source type shape.
    LinearityMismatch { src_ix: u32, dst_ix: u32 },
    /// Target trap site `tgt_site` lacked a valid `(orig_fun, orig_site)` entry in `site_origins`.
    MissingSiteOrigin { tgt_site: u32 },
    /// An `InlineSite` referenced a non-disjoint affine offset or out-of-range block ID.
    InvalidInlineOffsets { src_blk: u32, src_at: u32 },
}

/// Completed per-function instantiation witness paired with its caller certificate-key dependencies.
#[derive(Clone, Eq)]
pub struct BuiltInstWitness {
    /// Target monomorphized function identifier.
    pub mono_fun_id: FunId,
    /// Executable `InstWitness` quoting directly to `pcb::inst::inst::InstWitness`.
    pub witness: InstWitness,
    /// Deduplicated `(callee_id, impl_hash)` pairs of every callee inlined into this function.
    pub inlined_deps: Vec<InlinedCalleeDep>,
}

impl Drop for BuiltInstWitness {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BuiltInstWitness { mono_fun_id: _, witness, inlined_deps } = self;
        let _ = (witness, inlined_deps);
    }
}

/// Stateful producer assembling one `ir::witness::InstWitness` during monomorphization and inlining.
pub struct InstWitnessBuilder {
    /// Target monomorphized function ID.
    pub mono_fun_id: FunId,
    /// Source generic function ID (`source_fun_id` for non-inlined `site_origins`).
    pub source_fun_id: FunId,
    /// Underlying `InstWitness` under construction.
    pub witness: InstWitness,
    /// Implementation hashes of every callee inlined into this function.
    pub inlined_deps: Vec<InlinedCalleeDep>,
}

impl Drop for InstWitnessBuilder {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let InstWitnessBuilder {
            mono_fun_id: _,
            source_fun_id: _,
            witness,
            inlined_deps,
        } = self;
        let _ = (witness, inlined_deps);
    }
}

impl InstWitnessBuilder {
    /// Starts a fresh `InstWitnessBuilder` for `(source_fun_id -> mono_fun_id)`.
    pub fn new(source_fun_id: FunId, mono_fun_id: FunId) -> (b: InstWitnessBuilder)
        ensures b.source_fun_id == source_fun_id
            && b.mono_fun_id == mono_fun_id
            && b.witness.inline_count() == 0usize
            && b.witness.callee_fact_count() == 0usize
            && b.inlined_deps.len() == 0usize
            && tree_entries_sorted(b.witness.dict_specs.view())
            && tree_entries_sorted(b.witness.site_origins.view())
    {
        InstWitnessBuilder {
            mono_fun_id,
            source_fun_id,
            witness: InstWitness::empty(),
            inlined_deps: Vec::new(),
        }
    }

    /// Sets the `ty_map` and `param_map` radix tables mapping source generic `FunSpec.types` into
    /// monomorphized target `FunSpec.types`.
    pub fn set_type_maps(&mut self, ty_map: Radix<TyIx>, param_map: Radix<TyIx>) with Alloc
        ensures self.witness.ty_map.len() == ty_map.len()
            && self.witness.param_map.len() == param_map.len()
    {
        self.witness.ty_map = ty_map;
        self.witness.param_map = param_map;
    }

    /// Records one `CallInd` -> `Call(Direct)` dictionary specialization in `self.witness.dict_specs`.
    pub fn record_dict_spec(&mut self, spec: DictSpecSite) with Alloc
        requires tree_entries_sorted(self.witness.dict_specs.view())
        ensures tree_entries_sorted(self.witness.dict_specs.view())
        ensures self.witness.dict_specs.contains_key(&spec.site_key)
    {
        let _ = self.witness.add_dict_spec(spec.site_key, spec.callee);
    }

    /// Records a source function's own surviving trap site `tgt_site -> (source_fun_id, orig_site)`.
    pub fn record_self_site_origin(&mut self, tgt_site: u32, orig_site: u32) with Alloc
        requires tree_entries_sorted(self.witness.site_origins.view())
        ensures tree_entries_sorted(self.witness.site_origins.view())
        ensures self.witness.site_origins.contains_key(&tgt_site)
    {
        let origin = NoTrap::new(self.source_fun_id, orig_site);
        let _ = self.witness.record_site_origin(tgt_site, origin);
    }

    /// Absorbs a completed `InlinedSiteOutcome`, appending its `InlineSite`, citing its callee
    /// `NoTrap` facts, recording its shifted `site_origins`, and adding `callee_dep` to
    /// `self.inlined_deps`.
    pub fn record_inline_outcome(&mut self, outcome: InlinedSiteOutcome) with Alloc
        requires tree_entries_sorted(self.witness.site_origins.view())
        ensures tree_entries_sorted(self.witness.site_origins.view())
        ensures self.witness.inline_count() == old(self).witness.inline_count() + 1usize
    {
        let InlinedSiteOutcome { witness_site, callee_dep, site_origins, callee_facts } = outcome;
        self.witness.add_inline(witness_site);
        for fact in callee_facts.into_iter() {
            self.witness.cite_callee_fact(fact);
        }
        for (tgt_site, origin) in site_origins.into_iter()
            invariant tree_entries_sorted(self.witness.site_origins.view())
        {
            let _ = self.witness.record_site_origin(tgt_site, origin);
        }
        let mut seen = false;
        for i in 0usize..self.inlined_deps.len() {
            if self.inlined_deps[i] == callee_dep {
                seen = true;
                break;
            }
        }
        if !seen {
            self.inlined_deps.push(callee_dep);
        }
    }

    /// Seals `self` into a `BuiltInstWitness`, deduplicating `inlined_deps` by `(callee_id, impl_hash)`.
    pub fn finish(self) -> (built: BuiltInstWitness) with Alloc
        requires tree_entries_sorted(self.witness.dict_specs.view())
        requires tree_entries_sorted(self.witness.site_origins.view())
        ensures built.mono_fun_id == self.mono_fun_id
            && built.inlined_deps.len() <= self.inlined_deps.len()
            && tree_entries_sorted(built.witness.dict_specs.view())
            && tree_entries_sorted(built.witness.site_origins.view())
    {
        let InstWitnessBuilder { mono_fun_id, source_fun_id: _, witness, mut inlined_deps } = self;
        let orig_len = inlined_deps.len();
        for i in 1usize..inlined_deps.len()
            invariant inlined_deps.len() == orig_len
        {
            let mut j = i;
            while j > 0usize
                && dep_less_than(inlined_deps[j], inlined_deps[j - 1usize])
                invariant j <= i && inlined_deps.len() == orig_len
                decreases j
            {
                inlined_deps.swap(j - 1usize, j);
                j -= 1usize;
            }
        }
        let mut dedup: Vec<InlinedCalleeDep> = Vec::with_capacity(orig_len);
        for i in 0usize..inlined_deps.len()
            invariant dedup.len() <= i
        {
            let dep = inlined_deps[i];
            if dedup.len() == 0usize || dedup[dedup.len() - 1usize] != dep {
                dedup.push(dep);
            }
        }
        BuiltInstWitness {
            mono_fun_id,
            witness,
            inlined_deps: dedup,
        }
    }
}

// ---- Ghost Specifications & Type-Map / Validation Helpers -------------------------------------------

/// Ghost predicate: `w` satisfies the sorted-tree invariants required before quoting to
/// `pcb::inst::inst::InstWitness`.
pub open(pub) ghost fn inst_witness_trees_sorted_spec(w: &InstWitness) -> Prop {
    tree_entries_sorted(w.dict_specs.view()) && tree_entries_sorted(w.site_origins.view())
}

/// Strict lexicographic ordering on `InlinedCalleeDep` by `(callee_id, impl_hash)`.
fn dep_less_than(a: InlinedCalleeDep, b: InlinedCalleeDep) -> bool {
    if a.callee_id < b.callee_id {
        true
    } else if a.callee_id > b.callee_id {
        false
    } else {
        a.impl_hash.cmp(&b.impl_hash) == Ordering::Less
    }
}

/// Interns `(shape, is_linear)` into `dst_spec.types` (reusing an existing matching slot with the
/// same linearity bit, or appending a new dense slot in components-first order).
fn intern_dst_ty_shape(
    dst_spec: &mut FunSpec,
    shape: TyShape,
    is_linear: bool,
) -> Result<TyIx, PassErr> with Alloc {
    for i in 0usize..dst_spec.types.len() {
        let idx_u32 = u32::truncate(i);
        if dst_spec.types.slots[i] == shape && dst_spec.linear.test(idx_u32) == is_linear {
            return Result::Ok(TyIx::new(idx_u32));
        }
    }
    if dst_spec.types.len() >= (u32::MAX as usize) {
        return Result::Err(PassErr::refused(
            "compiler::inst::witness",
            "ty-table-overflow",
            "target FunSpec.types table exceeded u32::MAX entries",
        ));
    }
    let idx = dst_spec.types.push(shape);
    let idx_u32 = u32::truncate(idx);
    if is_linear {
        dst_spec.linear.set(idx_u32);
    }
    Result::Ok(TyIx::new(idx_u32))
}

/// Builds `(ty_map, param_map)` substituting concrete type arguments `param_tys` across every
/// `TyShape` in `src_spec.types` into `dst_spec.types` (`pcb::inst::inst::check_ty_map`).
pub fn build_ty_and_param_maps(
    src_spec: &FunSpec,
    dst_spec: &mut FunSpec,
    param_tys: &[TyIx],
) -> (res: Result<(Radix<TyIx>, Radix<TyIx>), PassErr>) with Alloc
    ensures match res {
        Result::Ok((ty_map, param_map)) => {
            ty_map.len() == src_spec.types.len() && param_map.len() == param_tys.len()
        }
        Result::Err(_) => true,
    }
{
    let mut param_map_vec: Vec<TyIx> = Vec::with_capacity(param_tys.len());
    for pi in 0usize..param_tys.len()
        invariant param_map_vec.len() == pi
    {
        let pty = param_tys[pi];
        if (pty.index() as usize) >= dst_spec.types.len() {
            return Result::Err(PassErr::refused(
                "compiler::inst::witness",
                "param-ty-oob",
                "concrete type argument TyIx is out of range of dst_spec.types",
            ));
        }
        param_map_vec.push(pty);
    }

    let src_len = src_spec.types.len();
    let mut ty_map_vec: Vec<TyIx> = Vec::with_capacity(src_len);
    for si in 0usize..src_len
        invariant ty_map_vec.len() == si
    {
        let src_lin = src_spec.linear.test(u32::truncate(si));
        let mapped: TyIx = match &src_spec.types.slots[si] {
            TyShape::Param(p_idx) => {
                let pi = *p_idx as usize;
                if pi < param_tys.len() {
                    param_tys[pi]
                } else {
                    intern_dst_ty_shape(dst_spec, TyShape::Param(*p_idx), src_lin)?
                }
            }
            TyShape::Unit => intern_dst_ty_shape(dst_spec, TyShape::Unit, src_lin)?,
            TyShape::Bool => intern_dst_ty_shape(dst_spec, TyShape::Bool, src_lin)?,
            TyShape::Word(w) => intern_dst_ty_shape(dst_spec, TyShape::Word(*w), src_lin)?,
            TyShape::Ptr => intern_dst_ty_shape(dst_spec, TyShape::Ptr, src_lin)?,
            TyShape::Fn => intern_dst_ty_shape(dst_spec, TyShape::Fn, src_lin)?,
            TyShape::Tok => intern_dst_ty_shape(dst_spec, TyShape::Tok, true)?,
            TyShape::Agg(fields) => {
                let mut new_fields: Vec<TyIx> = Vec::with_capacity(fields.len());
                let mut any_lin = src_lin;
                let fs = fields.as_slice();
                for fi in 0usize..fs.len() {
                    let f_src = fs[fi].index() as usize;
                    if f_src >= si {
                        return Result::Err(PassErr::refused(
                            "compiler::inst::witness",
                            "non-topological-agg",
                            "source TyShape::Agg references a non-preceding component TyIx",
                        ));
                    }
                    let mapped_f = ty_map_vec[f_src];
                    if dst_spec.linear.test(mapped_f.index()) {
                        any_lin = true;
                    }
                    new_fields.push(mapped_f);
                }
                intern_dst_ty_shape(dst_spec, TyShape::Agg(Radix::from_vec(new_fields)), any_lin)?
            }
            TyShape::Arr(elem, len) => {
                let e_src = elem.index() as usize;
                if e_src >= si {
                    return Result::Err(PassErr::refused(
                        "compiler::inst::witness",
                        "non-topological-arr",
                        "source TyShape::Arr references a non-preceding element TyIx",
                    ));
                }
                let mapped_e = ty_map_vec[e_src];
                let is_lin = src_lin || dst_spec.linear.test(mapped_e.index());
                intern_dst_ty_shape(dst_spec, TyShape::Arr(mapped_e, *len), is_lin)?
            }
            TyShape::Slice(elem) => {
                let e_src = elem.index() as usize;
                if e_src >= si {
                    return Result::Err(PassErr::refused(
                        "compiler::inst::witness",
                        "non-topological-slice",
                        "source TyShape::Slice references a non-preceding element TyIx",
                    ));
                }
                let mapped_e = ty_map_vec[e_src];
                let is_lin = src_lin || dst_spec.linear.test(mapped_e.index());
                intern_dst_ty_shape(dst_spec, TyShape::Slice(mapped_e), is_lin)?
            }
        };
        ty_map_vec.push(mapped);
    }

    Result::Ok((Radix::from_vec(ty_map_vec), Radix::from_vec(param_map_vec)))
}

/// Untrusted local sanity check verifying that `w` satisfies `check_ty_map`, sorted `dict_specs`,
/// sorted `site_origins`, and `inst_check` structural shape before invoking `pcb/native` or Lean.
pub fn validate_inst_witness_shape(
    src_spec: &FunSpec,
    dst_spec: &FunSpec,
    w: &InstWitness,
) -> (res: Result<(), InstWitnessErr>)
    requires inst_witness_trees_sorted_spec(w)
    ensures match res {
        Result::Ok(()) => w.ty_map.len() == src_spec.types.len(),
        Result::Err(_) => true,
    }
{
    if w.ty_map.len() != src_spec.types.len() {
        return Result::Err(InstWitnessErr::UnmappedSourceType {
            src_ix: u32::truncate(w.ty_map.len()),
        });
    }

    for pi in 0usize..w.param_map.len() {
        let p_dst = w.param_map.slots[pi];
        if (p_dst.index() as usize) >= dst_spec.types.len() {
            return Result::Err(InstWitnessErr::UnmappedGenericParam {
                param_ix: u32::truncate(pi),
            });
        }
    }

    for si in 0usize..src_spec.types.len() {
        let dst_ix = w.ty_map.slots[si];
        if (dst_ix.index() as usize) >= dst_spec.types.len() {
            return Result::Err(InstWitnessErr::UnmappedSourceType {
                src_ix: u32::truncate(si),
            });
        }
        match &src_spec.types.slots[si] {
            TyShape::Param(p_idx) => {
                let pi = *p_idx as usize;
                if w.param_map.len() > 0usize && pi >= w.param_map.len() {
                    return Result::Err(InstWitnessErr::UnmappedGenericParam { param_ix: *p_idx });
                }
            }
            _ => {
                let src_lin = src_spec.linear.test(u32::truncate(si));
                let dst_lin = dst_spec.linear.test(dst_ix.index());
                if src_lin && !dst_lin {
                    return Result::Err(InstWitnessErr::LinearityMismatch {
                        src_ix: u32::truncate(si),
                        dst_ix: dst_ix.index(),
                    });
                }
            }
        }
    }

    for ii in 0usize..w.inlines.len() {
        let site = &w.inlines[ii];
        if site.blk_off <= site.cont_blk {
            return Result::Err(InstWitnessErr::InvalidInlineOffsets {
                src_blk: site.src_blk,
                src_at: site.src_at,
            });
        }
    }

    Result::Ok(())
}

/// Collects the sorted, deduplicated `(FunId, Digest)` slice of inlined callee implementation
/// hashes for inclusion in the caller's `CertKey`.
pub fn collect_inlined_impl_hashes(
    deps: &[InlinedCalleeDep],
) -> (hashes: Vec<(FunId, Digest)>) with Alloc
    ensures hashes.len() <= deps.len()
{
    let mut sorted: Vec<InlinedCalleeDep> = Vec::with_capacity(deps.len());
    for i in 0usize..deps.len()
        invariant sorted.len() == i
    {
        sorted.push(deps[i]);
    }
    for i in 1usize..sorted.len()
        invariant sorted.len() == deps.len()
    {
        let mut j = i;
        while j > 0usize
            && dep_less_than(sorted[j], sorted[j - 1usize])
            invariant j <= i && sorted.len() == deps.len()
            decreases j
        {
            sorted.swap(j - 1usize, j);
            j -= 1usize;
        }
    }
    let mut hashes: Vec<(FunId, Digest)> = Vec::with_capacity(deps.len());
    for i in 0usize..sorted.len()
        invariant hashes.len() <= i
    {
        let dep = sorted[i];
        let pair = (dep.callee_id, dep.impl_hash);
        if hashes.len() == 0usize || hashes[hashes.len() - 1usize] != pair {
            hashes.push(pair);
        }
    }
    hashes
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// A freshly created `InstWitnessBuilder` satisfies `inst_witness_trees_sorted_spec`.
#[simp]
pub law fresh_inst_witness_builder_sorted(src: FunId, mono: FunId)
    ensures inst_witness_trees_sorted_spec(&InstWitnessBuilder::new(src, mono).witness)
    by crush([InstWitnessBuilder::new::ensures(src, mono), inst_witness_trees_sorted_spec]);
