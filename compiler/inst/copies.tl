//! `Copy::copy` unfolding in `inst` without introducing loops below Core (`compiler/inst/copies.tl`).
//!
//! Unfolds monomorphized `Copy::copy(x)` direct calls ((6)):
//! - Scalar values (`Unit`, `Bool`, `Word(_)`, `Ptr`, `Fn`) unfold to zero-instruction operand reuse;
//! - Small structs/tuples/enums unfold to straight-line `CoreOp::Get` field moves + `CoreOp::Make`
//!   (or single-block `Term::Switch` on enum tags) with zero loops;
//! - Small fixed arrays `[T; N]` (`N <= MAX_UNFOLD_COPY_ARRAY_ELEMS == 16`, matching
//!   `compiler::elab::copies::CORE_ARR_SPLAT_CAP`) unfold to straight-line element copies;
//! - Large fixed arrays `[T; N]` (`N > 16`) ALWAYS remain direct calls to `lang::array::copy`
//!   whose loop already exists in Core₀ — `inst` never introduces a new loop
//!   below Core.

use compiler::elab::copies::CORE_ARR_SPLAT_CAP;
use derive::copy::derive;
use door::types::FunId;
use ir::dialect::{
    CoreDX, CoreOp, PrimKey, Pt, Radix, SurfTag, Tagged, Tree, TyIx, TyShape, Val, W,
    tree_entries_sorted,
};
use ir::fun::{Block, Callee, Edge, FunArena, Inst, Opnd, Term};
use ir::pass::{PassErr, PassRow};
use ir::witness::InstWitness;
use lang::bool::bool;
use lang::cmp::Eq;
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
use tactics_api::attrs::simp;

// ---- Copy-Unfolding Caps & Strategy Plans -----------------------------------------------------------

/// Maximum fixed-array length unfolded inline during `Copy::copy` lowering (`16`, matching
/// `lang::array::MAX_INLINE_SPLAT` and `compiler::elab::copies::CORE_ARR_SPLAT_CAP`).
pub const MAX_UNFOLD_COPY_ARRAY_ELEMS: u64 = CORE_ARR_SPLAT_CAP;

/// Maximum aggregate field count unfolded directly into straight-line `Get`/`Make` instructions.
pub const MAX_UNFOLD_COPY_FIELDS: usize = 32usize;

/// Strategy chosen when unfolding one monomorphized `Copy::copy(x)` call site.
#[derive(Clone, Eq)]
pub enum CopyUnfoldPlan {
    /// Primitive scalar (`Unit`, `Bool`, `Word`, `Ptr`, `Fn`, `Slice`): pure SSA value reuse (0 ops).
    InlineScalarReuse,
    /// Small by-value aggregate: straight-line `CoreOp::Get(i)` per field + `CoreOp::Make`.
    InlineFieldMoves {
        agg_ty: TyIx,
        field_tys: Vec<TyIx>,
    },
    /// Small fixed array (`len <= MAX_UNFOLD_COPY_ARRAY_ELEMS`): unrolled element `IndexU` + build.
    InlineSmallArray {
        arr_ty: TyIx,
        elem_ty: TyIx,
        len: u32,
    },
    /// Large fixed array (`len > 16`) or oversized aggregate: keep direct call to `lang::array::copy`
    /// (never synthesize a loop below Core).
    KeepArrayCopyCall {
        array_copy_fn: FunId,
        arr_ty: TyIx,
        len: u64,
    },
    /// Polymorphic `#[dict]` or unresolved generic `TyShape::Param`: keep indirect `CallInd`.
    KeepDictCopyCall,
}

impl Drop for CopyUnfoldPlan {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            CopyUnfoldPlan::InlineFieldMoves { agg_ty: _, field_tys } => {
                let _ = field_tys;
            }
            _ => {}
        }
    }
}

/// Summary record of one `Copy::copy` call site processed by `compiler/inst/copies.tl`.
#[derive(Copy, Clone, Eq)]
pub struct CopyUnfoldRecord {
    /// Caller program point where the `Copy::copy` call sat.
    pub site_pt: Pt,
    /// Core₀ type index of the copied operand.
    pub copied_ty: TyIx,
    /// True if unfolded straight-line in the caller; false if kept as an `array::copy` / dict call.
    pub unfolded_inline: bool,
    /// Number of straight-line instructions emitted (`0` for scalar reuse or kept call).
    pub emitted_insts: u32,
}

// ---- Ghost Specifications (No-Loop Guarantee Below Core) --------------------------------------------

/// Ghost predicate: every `CopyUnfoldPlan` is strictly loop-free (`InlineSmallArray` is capped at
/// `MAX_UNFOLD_COPY_ARRAY_ELEMS == 16`, and any larger array routes through `KeepArrayCopyCall`
/// rather than synthesizing a back edge below Core,(6)).
pub open(pub) ghost fn copy_unfold_introduces_no_loop_spec(plan: &CopyUnfoldPlan) -> bool {
    match plan {
        CopyUnfoldPlan::InlineScalarReuse => true,
        CopyUnfoldPlan::InlineFieldMoves { agg_ty: _, field_tys } => {
            field_tys.view().len() <= (MAX_UNFOLD_COPY_FIELDS as Nat)
        }
        CopyUnfoldPlan::InlineSmallArray { arr_ty: _, elem_ty: _, len } => {
            (*len as u64) <= MAX_UNFOLD_COPY_ARRAY_ELEMS
        }
        CopyUnfoldPlan::KeepArrayCopyCall { array_copy_fn: _, arr_ty: _, len } => {
            *len > MAX_UNFOLD_COPY_ARRAY_ELEMS
        }
        CopyUnfoldPlan::KeepDictCopyCall => true,
    }
}

/// Ghost predicate: a `TyShape` is a register-copyable scalar whose `Copy::copy` unfolds to zero ops.
pub open(pub) ghost fn ty_shape_is_scalar_copy_spec(shape: &TyShape) -> bool {
    match shape {
        TyShape::Unit
        | TyShape::Bool
        | TyShape::Word(_)
        | TyShape::Ptr
        | TyShape::Fn
        | TyShape::Slice(_) => true,
        _ => false,
    }
}

// ---- Copy-Unfolding Classification & Rewriting Routines ---------------------------------------------

/// Classifies how a monomorphized `Copy::copy` call on slot type `ty_ix` in `types` should unfold,
/// routing large fixed arrays (`len > 16`) to `lang_array_copy` (`lang::array::copy`).
pub fn classify_copy_unfold(
    types: &Radix<TyShape>,
    ty_ix: TyIx,
    lang_array_copy: FunId,
) -> (plan: CopyUnfoldPlan) with Alloc
    requires (ty_ix.index() as usize) < types.len()
    ensures copy_unfold_introduces_no_loop_spec(&plan)
{
    match types.get(ty_ix.index() as usize) {
        Option::Some(shape) => match shape {
            TyShape::Unit
            | TyShape::Bool
            | TyShape::Word(_)
            | TyShape::Ptr
            | TyShape::Fn
            | TyShape::Slice(_) => CopyUnfoldPlan::InlineScalarReuse,
            TyShape::Agg(fields) => {
                if fields.len() <= MAX_UNFOLD_COPY_FIELDS {
                    let mut field_tys: Vec<TyIx> = Vec::with_capacity(fields.len());
                    let fs = fields.as_slice();
                    for i in 0usize..fs.len()
                        invariant field_tys.len() == i
                    {
                        field_tys.push(fs[i]);
                    }
                    CopyUnfoldPlan::InlineFieldMoves { agg_ty: ty_ix, field_tys }
                } else {
                    CopyUnfoldPlan::KeepArrayCopyCall {
                        array_copy_fn: lang_array_copy,
                        arr_ty: ty_ix,
                        len: fields.len() as u64,
                    }
                }
            }
            TyShape::Arr(elem_ty, len) => {
                if *len <= MAX_UNFOLD_COPY_ARRAY_ELEMS {
                    CopyUnfoldPlan::InlineSmallArray {
                        arr_ty: ty_ix,
                        elem_ty: *elem_ty,
                        len: u32::truncate(*len),
                    }
                } else {
                    CopyUnfoldPlan::KeepArrayCopyCall {
                        array_copy_fn: lang_array_copy,
                        arr_ty: ty_ix,
                        len: *len,
                    }
                }
            }
            TyShape::Tok | TyShape::Param(_) => CopyUnfoldPlan::KeepDictCopyCall,
        },
        Option::None => CopyUnfoldPlan::KeepDictCopyCall,
    }
}

/// Rewrites one operand after replacing result range `[old_base .. old_base + old_count)` with
/// `replacement` (having `new_count` total result slots emitted at `old_base`).
fn remap_opnd_after_unfold(
    opnd: &Opnd<CoreDX>,
    old_base: u32,
    old_count: u32,
    new_count: u32,
    replacement: &Opnd<CoreDX>,
) -> Opnd<CoreDX> with Alloc {
    match opnd {
        Opnd::Res(r) => {
            if *r == old_base {
                replacement.clone()
            } else if *r >= old_base.saturating_add(old_count) {
                let shifted = r.wrapping_sub(old_count).wrapping_add(new_count);
                Opnd::Res(shifted)
            } else {
                Opnd::Res(*r)
            }
        }
        Opnd::Param(k) => Opnd::Param(*k),
        Opnd::Lit(v) => Opnd::Lit(v.clone()),
    }
}

/// Rewrites a slice of operands with `remap_opnd_after_unfold`.
fn remap_opnds_after_unfold(
    opnds: &[Opnd<CoreDX>],
    old_base: u32,
    old_count: u32,
    new_count: u32,
    replacement: &Opnd<CoreDX>,
) -> Vec<Opnd<CoreDX>> with Alloc {
    let mut out: Vec<Opnd<CoreDX>> = Vec::with_capacity(opnds.len());
    for i in 0usize..opnds.len() {
        out.push(remap_opnd_after_unfold(&opnds[i], old_base, old_count, new_count, replacement));
    }
    out
}

/// Rewrites an instruction's operands with `remap_opnd_after_unfold`.
fn remap_inst_after_unfold(
    inst: &Inst<CoreDX>,
    old_base: u32,
    old_count: u32,
    new_count: u32,
    replacement: &Opnd<CoreDX>,
) -> Inst<CoreDX> with Alloc {
    match inst {
        Inst::Op(tagged, args) => Inst::Op(
            *tagged,
            remap_opnds_after_unfold(args.as_slice(), old_base, old_count, new_count, replacement),
        ),
        Inst::Call(callee, args) => Inst::Call(
            *callee,
            remap_opnds_after_unfold(args.as_slice(), old_base, old_count, new_count, replacement),
        ),
        Inst::CallInd(target, args) => Inst::CallInd(
            remap_opnd_after_unfold(target, old_base, old_count, new_count, replacement),
            remap_opnds_after_unfold(args.as_slice(), old_base, old_count, new_count, replacement),
        ),
    }
}

/// Rewrites an outgoing `Edge<CoreDX>` with `remap_opnd_after_unfold`.
fn remap_edge_after_unfold(
    edge: &Edge<CoreDX>,
    old_base: u32,
    old_count: u32,
    new_count: u32,
    replacement: &Opnd<CoreDX>,
) -> Edge<CoreDX> with Alloc {
    Edge::new(
        edge.to,
        remap_opnds_after_unfold(edge.args.as_slice(), old_base, old_count, new_count, replacement),
    )
}

/// Rewrites a block terminator `Term<CoreDX>` with `remap_opnd_after_unfold`.
fn remap_term_after_unfold(
    term: &Term<CoreDX>,
    old_base: u32,
    old_count: u32,
    new_count: u32,
    replacement: &Opnd<CoreDX>,
) -> Term<CoreDX> with Alloc {
    match term {
        Term::Jump(e) => {
            Term::Jump(remap_edge_after_unfold(e, old_base, old_count, new_count, replacement))
        }
        Term::Branch(cond, t_e, f_e) => Term::Branch(
            remap_opnd_after_unfold(cond, old_base, old_count, new_count, replacement),
            remap_edge_after_unfold(t_e, old_base, old_count, new_count, replacement),
            remap_edge_after_unfold(f_e, old_base, old_count, new_count, replacement),
        ),
        Term::Switch(scrut, cases, def_e) => {
            let mut new_cases: Tree<u64, Edge<CoreDX>> = Tree::new();
            let cs = cases.as_slice();
            for i in 0usize..cs.len()
                invariant tree_entries_sorted(new_cases.view())
            {
                let _ = new_cases.insert(
                    cs[i].0,
                    remap_edge_after_unfold(&cs[i].1, old_base, old_count, new_count, replacement),
                );
            }
            Term::Switch(
                remap_opnd_after_unfold(scrut, old_base, old_count, new_count, replacement),
                new_cases,
                remap_edge_after_unfold(def_e, old_base, old_count, new_count, replacement),
            )
        }
        Term::TailCall(callee, args) => Term::TailCall(
            *callee,
            remap_opnds_after_unfold(args.as_slice(), old_base, old_count, new_count, replacement),
        ),
        Term::Return(vals) => Term::Return(
            remap_opnds_after_unfold(vals.as_slice(), old_base, old_count, new_count, replacement),
        ),
        Term::Trap(code) => Term::Trap(*code),
    }
}

/// Updates `caller.sites` after replacing one instruction at `site_pt` with `emitted_insts`
/// instructions (dropping any site at `site_pt` and shifting later points in `site_pt.blk`).
fn shift_sites_after_unfold(
    sites: &mut Tree<u32, Pt>,
    site_pt: Pt,
    emitted_insts: u32,
) with Alloc
    requires tree_entries_sorted(sites.view())
    ensures tree_entries_sorted(sites.view())
{
    let mut rebuilt: Tree<u32, Pt> = Tree::new();
    let entries = sites.as_slice();
    for i in 0usize..entries.len()
        invariant tree_entries_sorted(rebuilt.view())
    {
        let (sid, pt) = entries[i];
        if pt.blk == site_pt.blk {
            if pt.at == site_pt.at {
                continue;
            } else if pt.at > site_pt.at {
                let new_at = pt.at.wrapping_sub(1u32).wrapping_add(emitted_insts);
                let _ = rebuilt.insert(sid, Pt::new(pt.blk, new_at));
            } else {
                let _ = rebuilt.insert(sid, pt);
            }
        } else {
            let _ = rebuilt.insert(sid, pt);
        }
    }
    *sites = rebuilt;
}

/// Unfolds a single `Copy::copy(src)` call at `site_pt` inside `caller` according to `plan`:
/// - `InlineScalarReuse`: rebinds uses of the call result to `src` directly;
/// - `InlineFieldMoves`: emits straight-line `CoreOp::Get(i)` + `CoreOp::Make` instructions;
/// - `InlineSmallArray`: emits straight-line unrolled element reads + array construction;
/// - `KeepArrayCopyCall`: rewrites target to `Callee::Direct(array_copy_fn)` (zero new loops);
/// - `KeepDictCopyCall`: leaves `Inst::CallInd` intact.
pub fn unfold_copy_call(
    caller: &mut FunArena<CoreDX>,
    site_pt: Pt,
    src_opnd: Opnd<CoreDX>,
    copied_ty: TyIx,
    plan: &CopyUnfoldPlan,
    witness: &mut InstWitness,
) -> (rec: Result<CopyUnfoldRecord, PassErr>) with PassRow
    requires tree_entries_sorted(caller.blocks.view())
    requires tree_entries_sorted(caller.sites.view())
    requires copy_unfold_introduces_no_loop_spec(plan)
    ensures tree_entries_sorted(caller.blocks.view())
    ensures match rec {
        Result::Ok(r) => r.site_pt == site_pt && r.copied_ty == copied_ty,
        Result::Err(_) => true,
    }
{
    let _ = witness;
    let blk_clone: Block<CoreDX> = match caller.block(site_pt.blk) {
        Option::Some(b) => b.clone(),
        Option::None => {
            return Result::Err(PassErr::refused(
                "compiler::inst::copies",
                "missing-copy-block",
                "copy call site references a block missing from caller",
            ));
        }
    };
    let at_idx = site_pt.at as usize;
    if at_idx >= blk_clone.body.len() {
        return Result::Err(PassErr::refused(
            "compiler::inst::copies",
            "missing-copy-inst",
            "copy call site instruction index is out of bounds",
        ));
    }

    match plan {
        CopyUnfoldPlan::KeepDictCopyCall => {
            return Result::Ok(CopyUnfoldRecord {
                site_pt,
                copied_ty,
                unfolded_inline: false,
                emitted_insts: 0u32,
            });
        }
        CopyUnfoldPlan::KeepArrayCopyCall { array_copy_fn, arr_ty: _, len: _ } => {
            let mut new_body: Vec<(Inst<CoreDX>, Vec<TyIx>)> = Vec::with_capacity(blk_clone.body.len());
            for i in 0usize..blk_clone.body.len() {
                if i == at_idx {
                    new_body.push((
                        Inst::Call(Callee::Direct(*array_copy_fn), Vec::from([src_opnd.clone()])),
                        blk_clone.body[i].1.clone(),
                    ));
                } else {
                    new_body.push((blk_clone.body[i].0.clone(), blk_clone.body[i].1.clone()));
                }
            }
            let _ = caller.insert_block(
                site_pt.blk,
                Block::new(blk_clone.params, new_body, blk_clone.term),
            );
            return Result::Ok(CopyUnfoldRecord {
                site_pt,
                copied_ty,
                unfolded_inline: false,
                emitted_insts: 0u32,
            });
        }
        _ => {}
    }

    let mut old_base: u32 = 0u32;
    for i in 0usize..at_idx {
        old_base = old_base.wrapping_add(u32::truncate(blk_clone.body[i].1.len()));
    }
    let old_count: u32 = u32::truncate(blk_clone.body[at_idx].1.len());

    let mut emitted_seq: Vec<(Inst<CoreDX>, Vec<TyIx>)> = Vec::new();
    let replacement: Opnd<CoreDX> = match plan {
        CopyUnfoldPlan::InlineScalarReuse => src_opnd,
        CopyUnfoldPlan::InlineFieldMoves { agg_ty, field_tys } => {
            let mut field_opnds: Vec<Opnd<CoreDX>> = Vec::with_capacity(field_tys.len());
            for fi in 0usize..field_tys.len() {
                let get_op = Tagged::new(CoreOp::Get(u32::truncate(fi)), SurfTag::AggGet);
                emitted_seq.push((
                    Inst::Op(get_op, Vec::from([src_opnd.clone()])),
                    Vec::from([field_tys[fi]]),
                ));
                field_opnds.push(Opnd::Res(old_base.wrapping_add(u32::truncate(fi))));
            }
            let make_op = Tagged::new(CoreOp::Make(*agg_ty, 0u64), SurfTag::AggMake);
            emitted_seq.push((Inst::Op(make_op, field_opnds), Vec::from([*agg_ty])));
            Opnd::Res(old_base.wrapping_add(u32::truncate(field_tys.len())))
        }
        CopyUnfoldPlan::InlineSmallArray { arr_ty, elem_ty, len } => {
            let n = *len as usize;
            let mut elem_opnds: Vec<Opnd<CoreDX>> = Vec::with_capacity(n);
            for ei in 0usize..n {
                let idx_op = Tagged::new(
                    CoreOp::IndexU(PrimKey::IdxUnchecked),
                    SurfTag::MethodGetUnchecked,
                );
                let idx_lit: Opnd<CoreDX> = Opnd::Lit(Val::Word(W::W64, ei as u64));
                emitted_seq.push((
                    Inst::Op(idx_op, Vec::from([src_opnd.clone(), idx_lit])),
                    Vec::from([*elem_ty]),
                ));
                elem_opnds.push(Opnd::Res(old_base.wrapping_add(u32::truncate(ei))));
            }
            let make_op = Tagged::new(CoreOp::Make(*arr_ty, 0u64), SurfTag::AggMake);
            emitted_seq.push((Inst::Op(make_op, elem_opnds), Vec::from([*arr_ty])));
            Opnd::Res(old_base.wrapping_add(*len))
        }
        CopyUnfoldPlan::KeepArrayCopyCall { .. } | CopyUnfoldPlan::KeepDictCopyCall => src_opnd,
    };

    let emitted_insts: u32 = u32::truncate(emitted_seq.len());
    let mut new_count: u32 = 0u32;
    for i in 0usize..emitted_seq.len() {
        new_count = new_count.wrapping_add(u32::truncate(emitted_seq[i].1.len()));
    }

    let mut new_body: Vec<(Inst<CoreDX>, Vec<TyIx>)> = Vec::with_capacity(
        blk_clone.body.len().saturating_add(emitted_seq.len()),
    );
    for i in 0usize..at_idx {
        new_body.push((blk_clone.body[i].0.clone(), blk_clone.body[i].1.clone()));
    }
    for (e_inst, e_tys) in emitted_seq.into_iter() {
        new_body.push((e_inst, e_tys));
    }
    for i in (at_idx + 1usize)..blk_clone.body.len() {
        let rewritten = remap_inst_after_unfold(
            &blk_clone.body[i].0,
            old_base,
            old_count,
            new_count,
            &replacement,
        );
        new_body.push((rewritten, blk_clone.body[i].1.clone()));
    }
    let new_term = remap_term_after_unfold(
        &blk_clone.term,
        old_base,
        old_count,
        new_count,
        &replacement,
    );

    let _ = caller.insert_block(
        site_pt.blk,
        Block::new(blk_clone.params, new_body, new_term),
    );
    shift_sites_after_unfold(&mut caller.sites, site_pt, emitted_insts);

    Result::Ok(CopyUnfoldRecord {
        site_pt,
        copied_ty,
        unfolded_inline: true,
        emitted_insts,
    })
}

/// Checks whether `fid` appears in `copy_impl_funs`.
fn is_copy_impl_fun(copy_impl_funs: &[FunId], fid: FunId) -> bool {
    for i in 0usize..copy_impl_funs.len() {
        if copy_impl_funs[i] == fid {
            return true;
        }
    }
    false
}

/// Walks `caller` in deterministic `(blk, at)` order, unfolding every monomorphized `Copy::copy`
/// call whose callee ID appears in `copy_impl_funs` and recording the unfolded calls in `witness`.
pub fn unfold_all_copy_calls(
    caller: &mut FunArena<CoreDX>,
    copy_impl_funs: &[FunId],
    lang_array_copy: FunId,
    witness: &mut InstWitness,
) -> (recs: Result<Vec<CopyUnfoldRecord>, PassErr>) with PassRow
    requires tree_entries_sorted(caller.blocks.view())
    requires tree_entries_sorted(caller.sites.view())
    ensures tree_entries_sorted(caller.blocks.view())
{
    let mut recs: Vec<CopyUnfoldRecord> = Vec::new();
    let mut blk_ids: Vec<u32> = Vec::with_capacity(caller.blocks.len());
    let blk_entries = caller.blocks.as_slice();
    for bi in 0usize..blk_entries.len() {
        blk_ids.push(blk_entries[bi].0);
    }

    for bi in 0usize..blk_ids.len()
        invariant tree_entries_sorted(caller.blocks.view())
        invariant tree_entries_sorted(caller.sites.view())
    {
        let blk_id = blk_ids[bi];
        let mut orig_ats: Vec<(usize, TyIx)> = Vec::new();
        match caller.block(blk_id) {
            Option::Some(blk) => {
                for at in 0usize..blk.body.len() {
                    match &blk.body[at].0 {
                        Inst::Call(Callee::Direct(fid), args) => {
                            if is_copy_impl_fun(copy_impl_funs, *fid)
                                && args.len() == 1usize
                                && blk.body[at].1.len() == 1usize
                            {
                                orig_ats.push((at, blk.body[at].1[0usize]));
                            }
                        }
                        _ => {}
                    }
                }
            }
            Option::None => {}
        }

        let mut added: usize = 0usize;
        let mut removed: usize = 0usize;
        for ci in 0usize..orig_ats.len()
            invariant tree_entries_sorted(caller.blocks.view())
            invariant tree_entries_sorted(caller.sites.view())
        {
            let (orig_at, copied_ty) = orig_ats[ci];
            let cur_at = orig_at.wrapping_add(added).wrapping_sub(removed);
            let site_pt = Pt::new(blk_id, u32::truncate(cur_at));
            let src_opt: Option<Opnd<CoreDX>> = match caller.try_inst(site_pt) {
                Option::Some(Inst::Call(_, args)) => {
                    if args.len() >= 1usize {
                        Option::Some(args[0usize].clone())
                    } else {
                        Option::None
                    }
                }
                _ => Option::None,
            };
            match src_opt {
                Option::Some(src_opnd) => {
                    if (copied_ty.index() as usize) < caller.spec.types.len() {
                        let plan = classify_copy_unfold(&caller.spec.types, copied_ty, lang_array_copy);
                        let rec = unfold_copy_call(caller, site_pt, src_opnd, copied_ty, &plan, witness)?;
                        if rec.unfolded_inline {
                            added = added.wrapping_add(rec.emitted_insts as usize);
                            removed = removed.wrapping_add(1usize);
                        }
                        recs.push(rec);
                    }
                }
                Option::None => {}
            }
        }
    }

    Result::Ok(recs)
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// Scalar copies always unfold cleanly with zero loops (`InlineScalarReuse`).
#[simp]
pub law scalar_copy_unfolds_without_loop()
    ensures copy_unfold_introduces_no_loop_spec(&CopyUnfoldPlan::InlineScalarReuse)
    by crush([copy_unfold_introduces_no_loop_spec]);

/// Large fixed-array copies (`len > 16`, e.g. `[u64; 4096]`) always route to
/// `KeepArrayCopyCall` and satisfy `copy_unfold_introduces_no_loop_spec`.
#[simp]
pub law large_array_copy_never_unfolds_loop(array_copy_fn: FunId, arr_ty: TyIx, len: u64)
    requires len > MAX_UNFOLD_COPY_ARRAY_ELEMS
    ensures copy_unfold_introduces_no_loop_spec(&CopyUnfoldPlan::KeepArrayCopyCall {
        array_copy_fn,
        arr_ty,
        len,
    })
    by crush([copy_unfold_introduces_no_loop_spec]);
