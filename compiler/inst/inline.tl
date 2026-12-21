//! Small-and-`open` call inlining with affine `(blk_offset, val_offset)` renaming (`compiler/inst/inline.tl`).
//!
//! Implements the inlining stage of `inst` ((5)):
//! - Honors manifest `[inst] inline = "small-and-open" | "copies-only" | "never"`: only small or
//!   `open` non-recursive callees (plus monomorphized `Copy::copy` impls) are inlined;
//! - Renames every inlined callee's blocks, parameters, and trap sites by pure affine addition
//!   (`cb |-> blk_off + cb`, `Param k |-> Param (val_off + k)`, `cs |-> site_off + cs`), avoiding
//!   per-operand lookup maps inside `pcb::inst::inst::inst_check`;
//! - Splits the caller block at the call point into pre-call + continuation block `cont_blk`
//!   receiving `passthrough ++ call_res`, computes the packed `dead_mask` bitset of already-consumed
//!   linear caller slots `< val_off`, and emits one `ir::witness::InlineSite`;
//! - Records the `(callee_id, impl_hash)` of every inlined callee in `InlinedCalleeDep` so the
//!   caller's certificate key records every inlined callee's implementation hash
//!   and no other callee's.

use compiler::front::hir::OpenScope;
use derive::copy::derive;
use door::types::{Digest, FunId};
use ir::dialect::{BitSet, CoreDX, Pt, Radix, TrapCode, Tree, TyIx, tree_entries_sorted};
use ir::fun::{Block, Callee, Edge, FunArena, Inst, NoTrap, Opnd, Term};
use ir::pass::{PassErr, PassRow};
use ir::witness::{InlineSite, InstWitness};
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

// ---- Inlining Policy, Callee Metadata & Implementation-Hash Tracking --------------------------------

/// Default instruction-count ceiling for non-`open` small functions under `"small-and-open"`.
pub const DEFAULT_INLINE_MAX_INSTS: u32 = 24u32;

/// Default basic-block ceiling for inlined callees under `"small-and-open"`.
pub const DEFAULT_INLINE_MAX_BLOCKS: u32 = 4u32;

/// Default nested inlining level ceiling (prevents exponential blowup on deep call chains).
pub const DEFAULT_INLINE_MAX_DEPTH: u32 = 4u32;

/// Manifest `[inst] inline` policy controlling which direct calls `inst` inlines.
#[derive(Copy, Clone, Eq, Hash)]
pub enum InlinePolicy {
    /// Inline nothing (useful for bisection and minimal-diff testing).
    Never,
    /// Inline only monomorphized `Copy::copy` implementations.
    CopiesOnly,
    /// Default `[inst] inline = "small-and-open"`: inline `Copy::copy`, `open` functions within
    /// size bounds, and small non-recursive callees.
    SmallAndOpen {
        max_insts: u32,
        max_blocks: u32,
        max_depth: u32,
    },
}

impl Default for InlinePolicy {
    open(pub) fn default() -> (p: InlinePolicy)
        ensures p == (InlinePolicy::SmallAndOpen {
            max_insts: DEFAULT_INLINE_MAX_INSTS,
            max_blocks: DEFAULT_INLINE_MAX_BLOCKS,
            max_depth: DEFAULT_INLINE_MAX_DEPTH,
        })
    {
        InlinePolicy::SmallAndOpen {
            max_insts: DEFAULT_INLINE_MAX_INSTS,
            max_blocks: DEFAULT_INLINE_MAX_BLOCKS,
            max_depth: DEFAULT_INLINE_MAX_DEPTH,
        }
    }
}

/// Summary metadata of a candidate callee consulted by `eligible_for_inline`.
#[derive(Copy, Clone, Eq)]
pub struct CalleeMeta {
    /// Stable callee `FunId`.
    pub fun_id: FunId,
    /// Content hash of the callee's Core₀ implementation recorded in the caller's cert key if inlined.
    pub impl_hash: Digest,
    /// Visibility/transparency scope of the callee (`Closed`, `Module`, `Crate`, `Pub`).
    pub open_scope: OpenScope,
    /// Straight-line instruction count across all blocks of the callee.
    pub inst_count: u32,
    /// Basic-block count of the callee.
    pub block_count: u32,
    /// Whether the callee belongs to a recursive SCC (never blindly inlined).
    pub is_recursive_scc: bool,
    /// Whether the callee is a monomorphized `Copy::copy` implementation.
    pub is_copy_impl: bool,
    /// Whether the callee carries `#[dict]` (kept out-of-line for code size).
    pub is_dict_fn: bool,
}

/// Dependency entry recorded whenever `inst` inlines `callee_id` into a caller.
///
/// The caller's certificate key includes `impl_hash` for every `InlinedCalleeDep` and for NO
/// non-inlined callee, keeping closed-body edits localized to callers that actually inlined them.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub struct InlinedCalleeDep {
    /// Inlined callee symbol identifier.
    pub callee_id: FunId,
    /// Core₀ implementation hash of `callee_id` at the time of inlining.
    pub impl_hash: Digest,
}

// ---- Affine `(blk_off, val_off, site_off)` Renaming -------------------------------------------------

/// Pure affine renaming offsets applied to an inlined callee's blocks, parameters, and trap sites
/// (`cb |-> blk_off + cb`, `Param k |-> Param (val_off + k)`, `cs |-> site_off + cs`).
#[derive(Copy, Clone, Eq, Hash)]
pub struct AffineRename {
    /// Additive offset shifting callee block IDs strictly past every existing caller block ID.
    pub blk_off: u32,
    /// Additive offset shifting callee parameter slots past live caller passthrough slots.
    pub val_off: u32,
    /// Additive offset shifting callee numbered trap/call sites past existing caller sites.
    pub site_off: u32,
    /// Caller continuation block ID receiving `passthrough ++ callee_returns`.
    pub cont_blk: u32,
}

impl AffineRename {
    /// Maps a callee block ID `cb` to its affine-renamed caller block ID `blk_off + cb`.
    pub open(pub) fn map_blk(self, cb: u32) -> (mapped: Option<u32>)
        ensures match mapped {
            Option::Some(b) => (b as Nat) == (self.blk_off as Nat) + (cb as Nat),
            Option::None => (self.blk_off as Nat) + (cb as Nat) > (u32::MAX as Nat),
        }
    {
        self.blk_off.checked_add(cb)
    }

    /// Maps a callee parameter slot index `k` to its affine-renamed slot `val_off + k`.
    pub open(pub) fn map_param(self, k: u32) -> (mapped: Option<u32>)
        ensures match mapped {
            Option::Some(p) => (p as Nat) == (self.val_off as Nat) + (k as Nat),
            Option::None => (self.val_off as Nat) + (k as Nat) > (u32::MAX as Nat),
        }
    {
        self.val_off.checked_add(k)
    }

    /// Maps a callee numbered site ID `cs` to its affine-renamed site `site_off + cs`.
    pub open(pub) fn map_site(self, cs: u32) -> (mapped: Option<u32>)
        ensures match mapped {
            Option::Some(s) => (s as Nat) == (self.site_off as Nat) + (cs as Nat),
            Option::None => (self.site_off as Nat) + (cs as Nat) > (u32::MAX as Nat),
        }
    {
        self.site_off.checked_add(cs)
    }
}

/// Output of inlining one direct call site inside a caller function.
pub struct InlinedSiteOutcome {
    /// Witness record appended to `InstWitness.inlines` for `pcb::inst::inst::inst_check`.
    pub witness_site: InlineSite,
    /// Callee implementation-hash dependency recorded in the caller's cert key.
    pub callee_dep: InlinedCalleeDep,
    /// Site-origin entries `(renamed_site, NoTrap { fun: callee_id, site: orig_site })` for `site_origins`.
    pub site_origins: Vec<(u32, NoTrap)>,
    /// Cited callee `NoTrap` facts needed by the inlined body.
    pub callee_facts: Vec<NoTrap>,
}

impl Drop for InlinedSiteOutcome {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let InlinedSiteOutcome { witness_site, callee_dep: _, site_origins, callee_facts } = self;
        let _ = (witness_site, site_origins, callee_facts);
    }
}

// ---- Ghost Specifications ---------------------------------------------------------------------------

/// Normative inlining eligibility specification ((5)):
/// never inlines recursive SCCs or `#[dict]` functions; respects `InlinePolicy` size & nesting caps.
pub open(pub) ghost fn eligible_for_inline_spec(
    policy: InlinePolicy,
    callee: &CalleeMeta,
    same_open_scope: bool,
    current_depth: u32,
) -> bool {
    if callee.is_recursive_scc || callee.is_dict_fn {
        false
    } else {
        match policy {
            InlinePolicy::Never => false,
            InlinePolicy::CopiesOnly => callee.is_copy_impl,
            InlinePolicy::SmallAndOpen { max_insts, max_blocks, max_depth } => {
                if current_depth >= max_depth {
                    false
                } else if callee.is_copy_impl {
                    true
                } else {
                    callee.block_count <= max_blocks
                        && (callee.inst_count <= max_insts
                            || (same_open_scope
                                && callee.open_scope != OpenScope::Closed
                                && callee.inst_count <= max_insts.saturating_mul(2u32)))
                }
            }
        }
    }
}

/// Ghost predicate: affine block offset `blk_off` places every renamed callee block strictly above
/// `caller_max_blk` and strictly distinct from `cont_blk` without 32-bit overflow.
pub open(pub) ghost fn affine_renaming_disjoint_spec(
    caller_max_blk: u32,
    callee_max_blk: u32,
    rename: AffineRename,
) -> bool {
    rename.cont_blk > caller_max_blk
        && rename.blk_off > rename.cont_blk
        && ((rename.blk_off as Nat) + (callee_max_blk as Nat)) <= (u32::MAX as Nat)
}

// ---- Executable Inlining & Affine Renaming Routines -------------------------------------------------

/// Executable eligibility decision matching `eligible_for_inline_spec`.
pub open(pub) fn is_eligible_for_inline(
    policy: InlinePolicy,
    callee: &CalleeMeta,
    same_open_scope: bool,
    current_depth: u32,
) -> (ok: bool)
    ensures ok == eligible_for_inline_spec(policy, callee, same_open_scope, current_depth)
{
    if callee.is_recursive_scc || callee.is_dict_fn {
        false
    } else {
        match policy {
            InlinePolicy::Never => false,
            InlinePolicy::CopiesOnly => callee.is_copy_impl,
            InlinePolicy::SmallAndOpen { max_insts, max_blocks, max_depth } => {
                if current_depth >= max_depth {
                    false
                } else if callee.is_copy_impl {
                    true
                } else {
                    callee.block_count <= max_blocks
                        && (callee.inst_count <= max_insts
                            || (same_open_scope
                                && callee.open_scope != OpenScope::Closed
                                && callee.inst_count <= max_insts.saturating_mul(2u32)))
                }
            }
        }
    }
}

/// Applies pure affine renaming `rename` to a callee operand: shifts `Opnd::Param(k)` by
/// `rename.val_off`, leaving `Opnd::Res(r)` and `Opnd::Lit(v)` unchanged.
pub fn rename_opnd_affine(
    opnd: &Opnd<CoreDX>,
    rename: AffineRename,
) -> (res: Option<Opnd<CoreDX>>) with Alloc
    ensures match (opnd, res) {
        (Opnd::Param(k), Option::Some(Opnd::Param(k2))) => {
            (k2 as Nat) == (rename.val_off as Nat) + (*k as Nat)
        }
        (Opnd::Res(r), Option::Some(Opnd::Res(r2))) => r2 == *r,
        _ => true,
    }
{
    match opnd {
        Opnd::Param(k) => match rename.map_param(*k) {
            Option::Some(shifted) => Option::Some(Opnd::Param(shifted)),
            Option::None => Option::None,
        },
        Opnd::Res(r) => Option::Some(Opnd::Res(*r)),
        Opnd::Lit(v) => Option::Some(Opnd::Lit(v.clone())),
    }
}

/// Computes fresh disjoint `AffineRename` offsets for inlining `callee` into `caller`, placing
/// `cont_blk` at `caller_max_blk + 1` and `blk_off` at `cont_blk + 1`.
pub fn allocate_affine_rename(
    caller: &FunArena<CoreDX>,
    callee: &FunArena<CoreDX>,
    passthrough_count: u32,
) -> (res: Result<AffineRename, PassErr>) with Alloc
    requires tree_entries_sorted(caller.blocks.view())
    requires tree_entries_sorted(callee.blocks.view())
    requires tree_entries_sorted(caller.sites.view())
    ensures match res {
        Result::Ok(r) => r.val_off == passthrough_count && r.blk_off > r.cont_blk,
        Result::Err(_) => true,
    }
{
    let caller_blks = caller.blocks.as_slice();
    let cont_blk: u32 = if caller_blks.len() == 0usize {
        0u32
    } else {
        let max_blk = caller_blks[caller_blks.len() - 1usize].0;
        match max_blk.checked_add(1u32) {
            Option::Some(b) => b,
            Option::None => {
                return Result::Err(PassErr::refused(
                    "compiler::inst::inline",
                    "inline-blk-overflow",
                    "caller block IDs exhausted while allocating continuation block",
                ));
            }
        }
    };

    let blk_off: u32 = match cont_blk.checked_add(1u32) {
        Option::Some(b) => b,
        Option::None => {
            return Result::Err(PassErr::refused(
                "compiler::inst::inline",
                "inline-blk-overflow",
                "block ID space exhausted while allocating affine block offset",
            ));
        }
    };

    let callee_blks = callee.blocks.as_slice();
    if callee_blks.len() > 0usize {
        let callee_max_blk = callee_blks[callee_blks.len() - 1usize].0;
        if blk_off.checked_add(callee_max_blk).is_none() {
            return Result::Err(PassErr::refused(
                "compiler::inst::inline",
                "inline-blk-overflow",
                "callee block IDs overflow u32 under affine block offset",
            ));
        }
        for i in 0usize..callee_blks.len() {
            let p_len = callee_blks[i].1.params.len();
            if p_len > (u32::MAX as usize)
                || passthrough_count.checked_add(u32::truncate(p_len)).is_none()
            {
                return Result::Err(PassErr::refused(
                    "compiler::inst::inline",
                    "inline-param-overflow",
                    "callee parameter slots overflow u32 under affine value offset",
                ));
            }
        }
    }

    let caller_sites = caller.sites.as_slice();
    let site_off: u32 = if caller_sites.len() == 0usize {
        0u32
    } else {
        let max_site = caller_sites[caller_sites.len() - 1usize].0;
        match max_site.checked_add(1u32) {
            Option::Some(s) => s,
            Option::None => {
                return Result::Err(PassErr::refused(
                    "compiler::inst::inline",
                    "inline-site-overflow",
                    "caller site IDs exhausted while allocating affine site offset",
                ));
            }
        }
    };

    let callee_sites = callee.sites.as_slice();
    for i in 0usize..callee_sites.len() {
        if site_off.checked_add(callee_sites[i].0).is_none() {
            return Result::Err(PassErr::refused(
                "compiler::inst::inline",
                "inline-site-overflow",
                "callee site IDs overflow u32 under affine site offset",
            ));
        }
    }

    Result::Ok(AffineRename {
        blk_off,
        val_off: passthrough_count,
        site_off,
        cont_blk,
    })
}

/// Maps a block-local operand into its passthrough slot index (`0..param_cnt` for params,
/// `param_cnt + r` for earlier results), returning `Option::None` for literals or out-of-range slots.
fn opnd_to_passthrough_slot(opnd: &Opnd<CoreDX>, param_cnt: u32, val_off: u32) -> Option<u32> {
    match opnd {
        Opnd::Param(k) => {
            if *k < val_off {
                Option::Some(*k)
            } else {
                Option::None
            }
        }
        Opnd::Res(r) => match param_cnt.checked_add(*r) {
            Option::Some(slot) => {
                if slot < val_off {
                    Option::Some(slot)
                } else {
                    Option::None
                }
            }
            Option::None => Option::None,
        },
        Opnd::Lit(_) => Option::None,
    }
}

/// Marks a consumed linear slot `< val_off` in `mask` if `slot_linear` marks it linear.
fn mark_linear_use(
    mask: &mut BitSet,
    opnd: &Opnd<CoreDX>,
    param_cnt: u32,
    val_off: u32,
    slot_linear: &BitSet,
    force_mark: bool,
) with Alloc {
    match opnd_to_passthrough_slot(opnd, param_cnt, val_off) {
        Option::Some(slot) => {
            if force_mark || slot_linear.test(slot) {
                mask.set(slot);
            }
        }
        Option::None => {}
    }
}

/// Computes the packed `BitSet` of already-consumed linear caller slots `< val_off` at call site
/// `src_pt` for `InlineSite.dead_mask`.
pub fn compute_dead_linear_mask(
    caller: &FunArena<CoreDX>,
    src_pt: Pt,
    val_off: u32,
) -> (mask: BitSet) with Alloc
    requires tree_entries_sorted(caller.blocks.view())
    ensures true
{
    let mut mask = BitSet::empty();
    let blk = match caller.block(src_pt.blk) {
        Option::Some(b) => b,
        Option::None => return mask,
    };
    let param_cnt = u32::truncate(blk.params.len());
    let mut slot_linear = BitSet::empty();
    let linear: &BitSet = &caller.spec.linear;
    for pi in 0usize..blk.params.len() {
        let p_slot = u32::truncate(pi);
        if p_slot < val_off && linear.test(blk.params[pi].index()) {
            slot_linear.set(p_slot);
        }
    }

    let at_idx = src_pt.at as usize;
    let pre_limit = if at_idx < blk.body.len() { at_idx } else { blk.body.len() };
    let mut next_res: u32 = 0u32;
    for ii in 0usize..pre_limit {
        let res_tys = &blk.body[ii].1;
        for ri in 0usize..res_tys.len() {
            let slot = param_cnt.wrapping_add(next_res);
            if slot < val_off && linear.test(res_tys[ri].index()) {
                slot_linear.set(slot);
            }
            next_res = next_res.wrapping_add(1u32);
        }
    }

    let scan_limit = if at_idx < blk.body.len() { at_idx + 1usize } else { blk.body.len() };
    for ii in 0usize..scan_limit {
        match &blk.body[ii].0 {
            Inst::Op(tagged, args) => {
                let consumes_first = tagged.op.consumes_target_slot();
                for ai in 0usize..args.len() {
                    let force = consumes_first && ai == 0usize;
                    mark_linear_use(&mut mask, &args[ai], param_cnt, val_off, &slot_linear, force);
                }
            }
            Inst::Call(_, args) => {
                for ai in 0usize..args.len() {
                    mark_linear_use(&mut mask, &args[ai], param_cnt, val_off, &slot_linear, false);
                }
            }
            Inst::CallInd(target, args) => {
                mark_linear_use(&mut mask, target, param_cnt, val_off, &slot_linear, false);
                for ai in 0usize..args.len() {
                    mark_linear_use(&mut mask, &args[ai], param_cnt, val_off, &slot_linear, false);
                }
            }
        }
    }

    mask
}

/// Renames a slice of callee operands under `rename`, returning `PassErr` on 32-bit overflow.
fn rename_opnds_affine(
    opnds: &[Opnd<CoreDX>],
    rename: AffineRename,
) -> Result<Vec<Opnd<CoreDX>>, PassErr> with Alloc {
    let mut out: Vec<Opnd<CoreDX>> = Vec::with_capacity(opnds.len());
    for i in 0usize..opnds.len() {
        match rename_opnd_affine(&opnds[i], rename) {
            Option::Some(o) => out.push(o),
            Option::None => {
                return Result::Err(PassErr::refused(
                    "compiler::inst::inline",
                    "inline-opnd-overflow",
                    "operand parameter index overflowed u32 during affine renaming",
                ));
            }
        }
    }
    Result::Ok(out)
}

/// Renames a callee outgoing edge under `rename`, prepending caller passthrough operands.
fn rename_edge_affine(
    edge: &Edge<CoreDX>,
    passthrough_count: usize,
    rename: AffineRename,
) -> Result<Edge<CoreDX>, PassErr> with Alloc {
    let target_blk = match rename.map_blk(edge.to) {
        Option::Some(b) => b,
        Option::None => {
            return Result::Err(PassErr::refused(
                "compiler::inst::inline",
                "inline-edge-blk-overflow",
                "callee edge target block overflowed u32 during affine renaming",
            ));
        }
    };
    let mut new_args: Vec<Opnd<CoreDX>> = Vec::with_capacity(passthrough_count.saturating_add(edge.args.len()));
    for pi in 0usize..passthrough_count {
        new_args.push(Opnd::Param(u32::truncate(pi)));
    }
    let renamed = rename_opnds_affine(edge.args.as_slice(), rename)?;
    for o in renamed.into_iter() {
        new_args.push(o);
    }
    Result::Ok(Edge::new(target_blk, new_args))
}

/// Rewrites one callee `Block<CoreDX>` under affine offsets `rename`, prepending `passthrough_tys`
/// to every block's parameters and turning each `Term::Return(vals)` into `Term::Jump` to
/// `rename.cont_blk` carrying `passthrough_opnds ++ vals`.
pub fn rename_callee_block_affine(
    callee_blk: &Block<CoreDX>,
    passthrough_tys: &[TyIx],
    rename: AffineRename,
) -> (res: Result<Block<CoreDX>, PassErr>) with Alloc
    ensures true
{
    let pt_cnt = passthrough_tys.len();
    let mut new_params: Vec<TyIx> = Vec::with_capacity(pt_cnt.saturating_add(callee_blk.params.len()));
    for i in 0usize..pt_cnt {
        new_params.push(passthrough_tys[i]);
    }
    for i in 0usize..callee_blk.params.len() {
        new_params.push(callee_blk.params[i]);
    }

    let mut new_body: Vec<(Inst<CoreDX>, Vec<TyIx>)> = Vec::with_capacity(callee_blk.body.len());
    for i in 0usize..callee_blk.body.len() {
        let inst = &callee_blk.body[i].0;
        let res_tys = callee_blk.body[i].1.clone();
        let renamed_inst: Inst<CoreDX> = match inst {
            Inst::Op(tagged, args) => {
                Inst::Op(*tagged, rename_opnds_affine(args.as_slice(), rename)?)
            }
            Inst::Call(callee, args) => {
                Inst::Call(*callee, rename_opnds_affine(args.as_slice(), rename)?)
            }
            Inst::CallInd(target, args) => {
                let rt = match rename_opnd_affine(target, rename) {
                    Option::Some(o) => o,
                    Option::None => {
                        return Result::Err(PassErr::refused(
                            "compiler::inst::inline",
                            "inline-opnd-overflow",
                            "indirect call target overflowed u32 during affine renaming",
                        ));
                    }
                };
                Inst::CallInd(rt, rename_opnds_affine(args.as_slice(), rename)?)
            }
        };
        new_body.push((renamed_inst, res_tys));
    }

    let new_term: Term<CoreDX> = match &callee_blk.term {
        Term::Jump(e) => Term::Jump(rename_edge_affine(e, pt_cnt, rename)?),
        Term::Branch(cond, t_e, f_e) => {
            let rc = match rename_opnd_affine(cond, rename) {
                Option::Some(o) => o,
                Option::None => {
                    return Result::Err(PassErr::refused(
                        "compiler::inst::inline",
                        "inline-opnd-overflow",
                        "branch condition overflowed u32 during affine renaming",
                    ));
                }
            };
            Term::Branch(
                rc,
                rename_edge_affine(t_e, pt_cnt, rename)?,
                rename_edge_affine(f_e, pt_cnt, rename)?,
            )
        }
        Term::Switch(scrut, cases, def_e) => {
            let rs = match rename_opnd_affine(scrut, rename) {
                Option::Some(o) => o,
                Option::None => {
                    return Result::Err(PassErr::refused(
                        "compiler::inst::inline",
                        "inline-opnd-overflow",
                        "switch scrutinee overflowed u32 during affine renaming",
                    ));
                }
            };
            let mut new_cases: Tree<u64, Edge<CoreDX>> = Tree::new();
            let cs = cases.as_slice();
            for ci in 0usize..cs.len()
                invariant tree_entries_sorted(new_cases.view())
            {
                let re = rename_edge_affine(&cs[ci].1, pt_cnt, rename)?;
                let _ = new_cases.insert(cs[ci].0, re);
            }
            Term::Switch(rs, new_cases, rename_edge_affine(def_e, pt_cnt, rename)?)
        }
        Term::TailCall(callee, args) => {
            Term::TailCall(*callee, rename_opnds_affine(args.as_slice(), rename)?)
        }
        Term::Return(vals) => {
            let mut cont_args: Vec<Opnd<CoreDX>> = Vec::with_capacity(pt_cnt.saturating_add(vals.len()));
            for pi in 0usize..pt_cnt {
                cont_args.push(Opnd::Param(u32::truncate(pi)));
            }
            let rvals = rename_opnds_affine(vals.as_slice(), rename)?;
            for v in rvals.into_iter() {
                cont_args.push(v);
            }
            Term::Jump(Edge::new(rename.cont_blk, cont_args))
        }
        Term::Trap(code) => {
            let mapped_site = match rename.map_site(code.site) {
                Option::Some(s) => s,
                Option::None => {
                    return Result::Err(PassErr::refused(
                        "compiler::inst::inline",
                        "inline-site-overflow",
                        "callee trap site overflowed u32 during affine renaming",
                    ));
                }
            };
            Term::Trap(TrapCode::new(code.kind, code.fun, mapped_site))
        }
    };

    Result::Ok(Block::new(new_params, new_body, new_term))
}

/// Remaps an operand from the post-call tail of a split caller block into `cont_blk`'s parameter
/// and result numbering (`passthrough_params ++ pre_call_res ++ call_ret_vals`).
fn remap_cont_opnd(
    opnd: &Opnd<CoreDX>,
    param_cnt: u32,
    pre_res_cnt: u32,
    call_ret_cnt: u32,
) -> Opnd<CoreDX> with Alloc {
    match opnd {
        Opnd::Param(k) => Opnd::Param(*k),
        Opnd::Res(r) => {
            let call_end = pre_res_cnt.saturating_add(call_ret_cnt);
            if *r < pre_res_cnt {
                Opnd::Param(param_cnt.wrapping_add(*r))
            } else if *r < call_end {
                Opnd::Param(param_cnt.wrapping_add(*r))
            } else {
                Opnd::Res(r.wrapping_sub(call_end))
            }
        }
        Opnd::Lit(v) => Opnd::Lit(v.clone()),
    }
}

/// Remaps a slice of operands for the split continuation block `cont_blk`.
fn remap_cont_opnds(
    opnds: &[Opnd<CoreDX>],
    param_cnt: u32,
    pre_res_cnt: u32,
    call_ret_cnt: u32,
) -> Vec<Opnd<CoreDX>> with Alloc {
    let mut out: Vec<Opnd<CoreDX>> = Vec::with_capacity(opnds.len());
    for i in 0usize..opnds.len() {
        out.push(remap_cont_opnd(&opnds[i], param_cnt, pre_res_cnt, call_ret_cnt));
    }
    out
}

/// Remaps an outgoing edge for the split continuation block `cont_blk`.
fn remap_cont_edge(
    edge: &Edge<CoreDX>,
    param_cnt: u32,
    pre_res_cnt: u32,
    call_ret_cnt: u32,
) -> Edge<CoreDX> with Alloc {
    Edge::new(
        edge.to,
        remap_cont_opnds(edge.args.as_slice(), param_cnt, pre_res_cnt, call_ret_cnt),
    )
}

/// Remaps a block terminator for the split continuation block `cont_blk`.
fn remap_cont_term(
    term: &Term<CoreDX>,
    param_cnt: u32,
    pre_res_cnt: u32,
    call_ret_cnt: u32,
) -> Term<CoreDX> with Alloc {
    match term {
        Term::Jump(e) => Term::Jump(remap_cont_edge(e, param_cnt, pre_res_cnt, call_ret_cnt)),
        Term::Branch(c, t_e, f_e) => Term::Branch(
            remap_cont_opnd(c, param_cnt, pre_res_cnt, call_ret_cnt),
            remap_cont_edge(t_e, param_cnt, pre_res_cnt, call_ret_cnt),
            remap_cont_edge(f_e, param_cnt, pre_res_cnt, call_ret_cnt),
        ),
        Term::Switch(s, cases, def_e) => {
            let mut new_cases: Tree<u64, Edge<CoreDX>> = Tree::new();
            let cs = cases.as_slice();
            for i in 0usize..cs.len()
                invariant tree_entries_sorted(new_cases.view())
            {
                let _ = new_cases.insert(
                    cs[i].0,
                    remap_cont_edge(&cs[i].1, param_cnt, pre_res_cnt, call_ret_cnt),
                );
            }
            Term::Switch(
                remap_cont_opnd(s, param_cnt, pre_res_cnt, call_ret_cnt),
                new_cases,
                remap_cont_edge(def_e, param_cnt, pre_res_cnt, call_ret_cnt),
            )
        }
        Term::TailCall(callee, args) => Term::TailCall(
            *callee,
            remap_cont_opnds(args.as_slice(), param_cnt, pre_res_cnt, call_ret_cnt),
        ),
        Term::Return(vals) => {
            Term::Return(remap_cont_opnds(vals.as_slice(), param_cnt, pre_res_cnt, call_ret_cnt))
        }
        Term::Trap(code) => Term::Trap(*code),
    }
}

/// Inlines direct call `Callee::Direct(callee_meta.fun_id)` at `src_pt` inside `caller`, splicing
/// the affine-renamed callee blocks, creating `cont_blk`, and returning its `InlinedSiteOutcome`
/// (including `InlineSite` and `InlinedCalleeDep` for the caller's cert key).
pub fn inline_direct_call(
    caller: &mut FunArena<CoreDX>,
    src_pt: Pt,
    callee: &FunArena<CoreDX>,
    callee_meta: &CalleeMeta,
    callee_notrap_sites: &[u32],
) -> (res: Result<InlinedSiteOutcome, PassErr>) with PassRow
    requires tree_entries_sorted(caller.blocks.view())
    requires tree_entries_sorted(caller.sites.view())
    requires tree_entries_sorted(callee.blocks.view())
    requires tree_entries_sorted(callee.sites.view())
    ensures tree_entries_sorted(caller.blocks.view())
    ensures tree_entries_sorted(caller.sites.view())
    ensures match res {
        Result::Ok(out) => out.witness_site.callee_id == callee_meta.fun_id
            && out.callee_dep.callee_id == callee_meta.fun_id
            && out.callee_dep.impl_hash == callee_meta.impl_hash,
        Result::Err(_) => true,
    }
{
    let src_blk: Block<CoreDX> = match caller.block(src_pt.blk) {
        Option::Some(b) => b.clone(),
        Option::None => {
            return Result::Err(PassErr::refused(
                "compiler::inst::inline",
                "missing-caller-block",
                "inline call site references a block missing from caller",
            ));
        }
    };
    let at_idx = src_pt.at as usize;
    if at_idx >= src_blk.body.len() {
        return Result::Err(PassErr::refused(
            "compiler::inst::inline",
            "missing-call-inst",
            "inline call site instruction index is out of bounds",
        ));
    }

    let call_args: Vec<Opnd<CoreDX>> = match &src_blk.body[at_idx].0 {
        Inst::Call(Callee::Direct(fid), args) => {
            if *fid != callee_meta.fun_id {
                return Result::Err(PassErr::refused(
                    "compiler::inst::inline",
                    "callee-mismatch",
                    "direct call target does not match callee_meta.fun_id",
                ));
            }
            args.clone()
        }
        _ => {
            return Result::Err(PassErr::refused(
                "compiler::inst::inline",
                "not-direct-call",
                "instruction at inline site is not a direct call",
            ));
        }
    };
    let call_ret_tys: Vec<TyIx> = src_blk.body[at_idx].1.clone();
    let call_ret_cnt: u32 = u32::truncate(call_ret_tys.len());

    let param_cnt: u32 = u32::truncate(src_blk.params.len());
    let mut passthrough_tys: Vec<TyIx> = Vec::new();
    let mut entry_pass_opnds: Vec<Opnd<CoreDX>> = Vec::new();
    for pi in 0usize..src_blk.params.len() {
        passthrough_tys.push(src_blk.params[pi]);
        entry_pass_opnds.push(Opnd::Param(u32::truncate(pi)));
    }
    let mut pre_res_cnt: u32 = 0u32;
    for ii in 0usize..at_idx {
        let rtys = &src_blk.body[ii].1;
        for ri in 0usize..rtys.len() {
            passthrough_tys.push(rtys[ri]);
            entry_pass_opnds.push(Opnd::Res(pre_res_cnt));
            pre_res_cnt = pre_res_cnt.wrapping_add(1u32);
        }
    }
    let passthrough_count: u32 = u32::truncate(passthrough_tys.len());

    let rename = allocate_affine_rename(caller, callee, passthrough_count)?;
    let dead_mask = compute_dead_linear_mask(caller, src_pt, rename.val_off);
    let mapped_callee_entry = match rename.map_blk(callee.entry) {
        Option::Some(b) => b,
        Option::None => {
            return Result::Err(PassErr::refused(
                "compiler::inst::inline",
                "inline-entry-overflow",
                "callee entry block ID overflowed u32",
            ));
        }
    };

    // Build pre-call caller block jumping into the affine-renamed callee entry block.
    let mut pre_body: Vec<(Inst<CoreDX>, Vec<TyIx>)> = Vec::with_capacity(at_idx);
    for ii in 0usize..at_idx {
        pre_body.push((src_blk.body[ii].0.clone(), src_blk.body[ii].1.clone()));
    }
    let mut entry_jump_args: Vec<Opnd<CoreDX>> = Vec::with_capacity(
        entry_pass_opnds.len().saturating_add(call_args.len()),
    );
    for o in entry_pass_opnds.into_iter() {
        entry_jump_args.push(o);
    }
    for a in call_args.into_iter() {
        entry_jump_args.push(a);
    }
    let pre_block = Block::new(
        src_blk.params.clone(),
        pre_body,
        Term::Jump(Edge::new(mapped_callee_entry, entry_jump_args)),
    );

    // Build continuation block receiving `passthrough ++ call_ret_tys`.
    let mut cont_params: Vec<TyIx> = Vec::with_capacity(
        passthrough_tys.len().saturating_add(call_ret_tys.len()),
    );
    for i in 0usize..passthrough_tys.len() {
        cont_params.push(passthrough_tys[i]);
    }
    for i in 0usize..call_ret_tys.len() {
        cont_params.push(call_ret_tys[i]);
    }
    let tail_len = src_blk.body.len() - (at_idx + 1usize);
    let mut cont_body: Vec<(Inst<CoreDX>, Vec<TyIx>)> = Vec::with_capacity(tail_len);
    for ii in (at_idx + 1usize)..src_blk.body.len() {
        let inst = &src_blk.body[ii].0;
        let rtys = src_blk.body[ii].1.clone();
        let remapped_inst: Inst<CoreDX> = match inst {
            Inst::Op(tagged, args) => Inst::Op(
                *tagged,
                remap_cont_opnds(args.as_slice(), param_cnt, pre_res_cnt, call_ret_cnt),
            ),
            Inst::Call(c, args) => Inst::Call(
                *c,
                remap_cont_opnds(args.as_slice(), param_cnt, pre_res_cnt, call_ret_cnt),
            ),
            Inst::CallInd(target, args) => Inst::CallInd(
                remap_cont_opnd(target, param_cnt, pre_res_cnt, call_ret_cnt),
                remap_cont_opnds(args.as_slice(), param_cnt, pre_res_cnt, call_ret_cnt),
            ),
        };
        cont_body.push((remapped_inst, rtys));
    }
    let cont_term = remap_cont_term(&src_blk.term, param_cnt, pre_res_cnt, call_ret_cnt);
    let cont_block = Block::new(cont_params, cont_body, cont_term);

    // Rename all callee blocks before mutating `caller.blocks`.
    let callee_blk_entries = callee.blocks.as_slice();
    let mut renamed_callee_blks: Vec<(u32, Block<CoreDX>)> = Vec::with_capacity(callee_blk_entries.len());
    for bi in 0usize..callee_blk_entries.len() {
        let cb = callee_blk_entries[bi].0;
        let mapped_cb = match rename.map_blk(cb) {
            Option::Some(b) => b,
            Option::None => {
                return Result::Err(PassErr::refused(
                    "compiler::inst::inline",
                    "inline-blk-overflow",
                    "callee block ID overflowed u32 during splicing",
                ));
            }
        };
        let rblk = rename_callee_block_affine(&callee_blk_entries[bi].1, passthrough_tys.as_slice(), rename)?;
        renamed_callee_blks.push((mapped_cb, rblk));
    }

    // Splice pre-call block, continuation block, and affine-renamed callee blocks into `caller`.
    let _ = caller.insert_block(src_pt.blk, pre_block);
    let _ = caller.insert_block(rename.cont_blk, cont_block);
    for (mapped_cb, rblk) in renamed_callee_blks.into_iter()
        invariant tree_entries_sorted(caller.blocks.view())
    {
        let _ = caller.insert_block(mapped_cb, rblk);
    }

    // Rebuild `caller.sites` relocating post-call caller sites into `cont_blk` and adding shifted callee sites.
    let mut rebuilt_sites: Tree<u32, Pt> = Tree::new();
    let old_sites = caller.sites.as_slice();
    for si in 0usize..old_sites.len()
        invariant tree_entries_sorted(rebuilt_sites.view())
    {
        let (sid, pt) = old_sites[si];
        if pt.blk == src_pt.blk {
            if pt.at == src_pt.at {
                continue;
            } else if pt.at > src_pt.at {
                let new_at = pt.at.wrapping_sub(src_pt.at).wrapping_sub(1u32);
                let _ = rebuilt_sites.insert(sid, Pt::new(rename.cont_blk, new_at));
            } else {
                let _ = rebuilt_sites.insert(sid, pt);
            }
        } else {
            let _ = rebuilt_sites.insert(sid, pt);
        }
    }

    let mut site_origins: Vec<(u32, NoTrap)> = Vec::new();
    let callee_sites = callee.sites.as_slice();
    for si in 0usize..callee_sites.len()
        invariant tree_entries_sorted(rebuilt_sites.view())
    {
        let (cs, cpt) = callee_sites[si];
        let mapped_sid = match rename.map_site(cs) {
            Option::Some(s) => s,
            Option::None => {
                return Result::Err(PassErr::refused(
                    "compiler::inst::inline",
                    "inline-site-overflow",
                    "callee site ID overflowed u32 during splicing",
                ));
            }
        };
        let mapped_blk = match rename.map_blk(cpt.blk) {
            Option::Some(b) => b,
            Option::None => {
                return Result::Err(PassErr::refused(
                    "compiler::inst::inline",
                    "inline-blk-overflow",
                    "callee site block ID overflowed u32 during splicing",
                ));
            }
        };
        let _ = rebuilt_sites.insert(mapped_sid, Pt::new(mapped_blk, cpt.at));
        site_origins.push((mapped_sid, NoTrap::new(callee_meta.fun_id, cs)));
    }
    caller.sites = rebuilt_sites;

    // Collect callee parameter types and local type table summary for `InlineSite`.
    let mut callee_params_vec: Vec<TyIx> = Vec::new();
    match callee.entry_block() {
        Option::Some(eb) => {
            for i in 0usize..eb.params.len() {
                callee_params_vec.push(eb.params[i]);
            }
        }
        Option::None => {}
    }
    let mut callee_tys_vec: Vec<TyIx> = Vec::with_capacity(callee.spec.types.len());
    for ti in 0usize..callee.spec.types.len() {
        callee_tys_vec.push(TyIx::new(u32::truncate(ti)));
    }

    let mut callee_facts: Vec<NoTrap> = Vec::with_capacity(callee_notrap_sites.len());
    for fi in 0usize..callee_notrap_sites.len() {
        callee_facts.push(NoTrap::new(callee_meta.fun_id, callee_notrap_sites[fi]));
    }

    let witness_site = InlineSite {
        src_blk: src_pt.blk,
        src_at: src_pt.at,
        callee_id: callee_meta.fun_id,
        blk_off: rename.blk_off,
        val_off: rename.val_off,
        cont_blk: rename.cont_blk,
        site_off: rename.site_off,
        callee_params: Radix::from_vec(callee_params_vec),
        callee_tys: Radix::from_vec(callee_tys_vec),
        dead_mask,
    };
    let callee_dep = InlinedCalleeDep {
        callee_id: callee_meta.fun_id,
        impl_hash: callee_meta.impl_hash,
    };

    Result::Ok(InlinedSiteOutcome {
        witness_site,
        callee_dep,
        site_origins,
        callee_facts,
    })
}

/// Checks whether `dep` is already recorded in `deps`.
fn deps_contains(deps: &[InlinedCalleeDep], dep: InlinedCalleeDep) -> bool {
    for i in 0usize..deps.len() {
        if deps[i] == dep {
            return true;
        }
    }
    false
}

/// Runs bounded small-and-`open` inlining across `caller`, appending every `InlineSite`,
/// `callee_facts`, and `site_origins` into `witness` and returning the deduplicated list of
/// `InlinedCalleeDep` records to hash into the caller's `CertKey`.
pub fn run_inline_pass(
    caller: &mut FunArena<CoreDX>,
    policy: InlinePolicy,
    callees: &Tree<FunId, FunArena<CoreDX>>,
    callee_metas: &Tree<FunId, CalleeMeta>,
    witness: &mut InstWitness,
) -> (res: Result<Vec<InlinedCalleeDep>, PassErr>) with PassRow
    requires tree_entries_sorted(caller.blocks.view())
    requires tree_entries_sorted(caller.sites.view())
    requires tree_entries_sorted(callees.view())
    requires tree_entries_sorted(callee_metas.view())
    requires tree_entries_sorted(witness.site_origins.view())
    ensures tree_entries_sorted(caller.blocks.view())
    ensures tree_entries_sorted(caller.sites.view())
    ensures tree_entries_sorted(witness.site_origins.view())
{
    let max_rounds: u32 = match policy {
        InlinePolicy::Never => return Result::Ok(Vec::new()),
        InlinePolicy::CopiesOnly => 1u32,
        InlinePolicy::SmallAndOpen { max_depth, .. } => max_depth,
    };

    let mut deps: Vec<InlinedCalleeDep> = Vec::new();
    let mut frontier: Vec<u32> = Vec::with_capacity(caller.blocks.len());
    let init_blks = caller.blocks.as_slice();
    for bi in 0usize..init_blks.len() {
        frontier.push(init_blks[bi].0);
    }

    for inline_level in 0u32..max_rounds
        invariant tree_entries_sorted(caller.blocks.view())
        invariant tree_entries_sorted(caller.sites.view())
        invariant tree_entries_sorted(witness.site_origins.view())
    {
        if frontier.is_empty() {
            break;
        }
        let mut next_frontier: Vec<u32> = Vec::new();
        let mut step_budget: usize = frontier.len();
        for sbi in 0usize..frontier.len() {
            match caller.block(frontier[sbi]) {
                Option::Some(b) => {
                    step_budget = step_budget.saturating_add(b.body.len());
                }
                Option::None => {}
            }
        }
        let mut fi: usize = 0usize;
        while fi < frontier.len() && step_budget > 0usize
            invariant tree_entries_sorted(caller.blocks.view())
            invariant tree_entries_sorted(caller.sites.view())
            invariant tree_entries_sorted(witness.site_origins.view())
            decreases step_budget
        {
            step_budget -= 1usize;
            let blk_id = frontier[fi];
            fi += 1usize;

            let mut candidate: Option<(u32, FunId)> = Option::None;
            match caller.block(blk_id) {
                Option::Some(blk) => {
                    for at in 0usize..blk.body.len() {
                        match &blk.body[at].0 {
                            Inst::Call(Callee::Direct(cid), _) => {
                                match (callee_metas.get(cid), callees.get(cid)) {
                                    (Option::Some(meta), Option::Some(_)) => {
                                        let same_open = meta.open_scope != OpenScope::Closed;
                                        if is_eligible_for_inline(
                                            policy,
                                            meta,
                                            same_open,
                                            inline_level,
                                        ) {
                                            candidate = Option::Some((u32::truncate(at), *cid));
                                            break;
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            _ => {}
                        }
                    }
                }
                Option::None => {}
            }

            match candidate {
                Option::Some((at, cid)) => {
                    match (callees.get(&cid), callee_metas.get(&cid)) {
                        (Option::Some(callee_fun), Option::Some(meta)) => {
                            let mut callee_notrap_sites: Vec<u32> =
                                Vec::with_capacity(callee_fun.sites.len());
                            let cs_entries = callee_fun.sites.as_slice();
                            for si in 0usize..cs_entries.len() {
                                callee_notrap_sites.push(cs_entries[si].0);
                            }
                            let outcome = inline_direct_call(
                                caller,
                                Pt::new(blk_id, at),
                                callee_fun,
                                meta,
                                callee_notrap_sites.as_slice(),
                            )?;
                            let cont_blk = outcome.witness_site.cont_blk;
                            let blk_off = outcome.witness_site.blk_off;
                            let dep = outcome.callee_dep;
                            let InlinedSiteOutcome {
                                witness_site,
                                callee_dep: _,
                                site_origins,
                                callee_facts,
                            } = outcome;
                            witness.add_inline(witness_site);
                            for fact in callee_facts.into_iter() {
                                witness.cite_callee_fact(fact);
                            }
                            for (sid, orig) in site_origins.into_iter()
                                invariant tree_entries_sorted(witness.site_origins.view())
                            {
                                let _ = witness.record_site_origin(sid, orig);
                            }
                            if !deps_contains(deps.as_slice(), dep) {
                                deps.push(dep);
                            }
                            frontier.push(cont_blk);
                            let cb_entries = callee_fun.blocks.as_slice();
                            for cbi in 0usize..cb_entries.len() {
                                match blk_off.checked_add(cb_entries[cbi].0) {
                                    Option::Some(mapped_b) => next_frontier.push(mapped_b),
                                    Option::None => {}
                                }
                            }
                        }
                        _ => {}
                    }
                }
                Option::None => {}
            }
        }
        frontier = next_frontier;
    }

    Result::Ok(deps)
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// `InlinePolicy::Never` never marks any callee eligible for inlining.
#[simp]
pub law never_policy_inlines_nothing(callee: CalleeMeta, same_scope: bool, inline_level: u32)
    ensures !eligible_for_inline_spec(InlinePolicy::Never, &callee, same_scope, inline_level)
    by crush([eligible_for_inline_spec]);

/// Recursive SCC functions and `#[dict]` functions are never inlined under any `InlinePolicy`.
#[simp]
pub law recursive_or_dict_never_inlined(
    policy: InlinePolicy,
    callee: CalleeMeta,
    same_scope: bool,
    inline_level: u32,
)
    requires callee.is_recursive_scc || callee.is_dict_fn
    ensures !eligible_for_inline_spec(policy, &callee, same_scope, inline_level)
    by crush([eligible_for_inline_spec]);

/// Under `affine_renaming_disjoint_spec`, every callee block `cb <= callee_max_blk` maps strictly
/// above `caller_max_blk` and distinct from `rename.cont_blk`.
pub law affine_blk_offset_disjoint(
    caller_max_blk: u32,
    callee_max_blk: u32,
    rename: AffineRename,
    cb: u32,
)
    requires affine_renaming_disjoint_spec(caller_max_blk, callee_max_blk, rename)
    requires cb <= callee_max_blk
    ensures match rename.map_blk(cb) {
        Option::Some(b) => b > caller_max_blk && b != rename.cont_blk,
        Option::None => false,
    }
    by crush([affine_renaming_disjoint_spec, AffineRename::map_blk]);
