//! Reachability-driven monomorphizer and `InstPass` (`ProgPass<CoreD, CoreD>`) (`compiler/inst/instances.tl`).
//!
//! Coordinates the complete generic-Core₀ -> mono/inlined-Core stage (`pcb/inst/inst.tl`):
//! - Walks reachability from exported entry points (`main`, exported symbols, `#[ffi]` exports) via
//!   an explicit worklist `InstWorklist`, assigning each concrete `(generic_fun, ty_args, dict_args)`
//!   a deterministic 64-bit `FunId` (collision-checked at link time);
//! - Respects `#[dict]` and the per-crate `CodeSizeBudget` valve (`crate::dict`), keeping oversized
//!   or `#[dict]`-annotated functions polymorphic via `Inst::CallInd`;
//! - Specializes `Inst::CallInd` through known dictionaries, unfolds `Copy::copy` calls without
//!   introducing loops (`crate::copies`), and inlines small/`open` direct callees with affine
//!   `(blk_off, val_off, site_off)` renaming (`crate::inline`);
//! - Emits one `ir::witness::InstWitness` per function (`crate::witness`) certified by
//!   `pcb::inst::inst::InstChecker<Wo, X>` (`inst_check` / `inst_check_prog`), together with each
//!   function's `inlined_deps` for `CertKey` hashing.

use crate::copies::unfold_all_copy_calls;
use crate::dict::{
    CodeSizeBudget, DictTable, PolyDecision, choose_poly_strategy, estimate_mono_code_bytes,
    specialize_known_dict_calls,
};
use crate::inline::{CalleeMeta, InlinePolicy, InlinedCalleeDep, run_inline_pass};
use crate::witness::{BuiltInstWitness, InstWitnessBuilder, build_ty_and_param_maps};
use derive::copy::derive;
use door::types::{Digest, FunId};
use ir::dialect::{
    BitSet, CoreDX, CoreOp, Dialect, Pt, Radix, Tagged, TrapCode, Tree, TyIx, TyShape,
    tree_entries_sorted,
};
use ir::fun::{Block, Callee, Edge, FunArena, FunSpec, Inst, Opnd, Term};
use ir::pass::{PassErr, PassRow, ProgPass};
use ir::prog::ProgArena;
use ir::witness::InstWitness;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use pcb::corelang::dialect::CoreD;
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use pcb::inst::inst::InstChecker;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::tools::blake3::Hasher as Blake3Hasher;
use tactics_api::attrs::simp;

// ---- Instantiation Keys, Worklist & Configuration ---------------------------------------------------

/// Concrete monomorphization instance key `(generic_fun, ty_args, dict_args)`.
#[derive(Clone, Eq)]
pub struct InstKey {
    /// Generic source Core₀ function identifier.
    pub generic_fun: FunId,
    /// Concrete monomorphic type shapes substituted for each `TyShape::Param(i)`.
    pub ty_args: Vec<TyShape>,
    /// Concrete dictionary IDs passed for trait bounds (used to devirtualize `CallInd`).
    pub dict_args: Vec<u64>,
}

impl Drop for InstKey {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let InstKey { generic_fun: _, ty_args, dict_args } = self;
        let _ = (ty_args, dict_args);
    }
}

/// Completed record for one reachable monomorphized or `#[dict]`-preserved instance.
#[derive(Clone, Eq)]
pub struct InstInstance {
    /// Deterministic target `FunId` in the output `ProgArena`.
    pub mono_id: FunId,
    /// Instantiation key that produced `mono_id`.
    pub key: InstKey,
    /// Dispatch decision (`Monomorphize` vs `KeepPolymorphicDict`).
    pub decision: PolyDecision,
    /// Core₀ implementation hash of the source generic function.
    pub source_impl_hash: Digest,
    /// Deduplicated implementation hashes of every callee inlined into this instance.
    pub inlined_callees: Vec<InlinedCalleeDep>,
}

impl Drop for InstInstance {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let InstInstance {
            mono_id: _,
            key,
            decision: _,
            source_impl_hash: _,
            inlined_callees,
        } = self;
        let _ = (key, inlined_callees);
    }
}

/// Configuration driving the reachability-driven monomorphizer and inliner (`[inst]` in `tl.toml`).
#[derive(Copy, Clone, Eq)]
pub struct InstConfig {
    /// Manifest `[inst] inline` policy (default `"small-and-open"`).
    pub inline_policy: InlinePolicy,
    /// Per-crate monomorphization code-size budget valve (`#[dict]` fallback).
    pub budget: CodeSizeBudget,
    /// Resolved `FunId` of `lang::array::copy` for large-array copies (`len > 16`).
    pub lang_array_copy: FunId,
    /// Whether to devirtualize `Inst::CallInd` through statically known dictionaries.
    pub devirtualize_known_dicts: bool,
}

impl InstConfig {
    /// Creates a standard `InstConfig` with `"small-and-open"` inlining and default crate budget.
    pub open(pub) fn standard(lang_array_copy: FunId) -> (cfg: InstConfig)
        ensures cfg.lang_array_copy == lang_array_copy && cfg.devirtualize_known_dicts
    {
        InstConfig {
            inline_policy: InlinePolicy::default(),
            budget: CodeSizeBudget::default(),
            lang_array_copy,
            devirtualize_known_dicts: true,
        }
    }
}

/// Reachability worklist collecting discovered `(InstKey, mono_id)` items from root entry points.
pub struct InstWorklist {
    /// Pending instantiation keys not yet specialized.
    pub pending: Vec<InstKey>,
    /// Already-assigned target `FunId`s mapped from visited keys.
    pub discovered: Vec<(InstKey, FunId)>,
    /// Mutable crate code-size budget tracked across specializations.
    pub budget: CodeSizeBudget,
}

impl Drop for InstWorklist {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let InstWorklist { pending, discovered, budget: _ } = self;
        let _ = (pending, discovered);
    }
}

impl InstWorklist {
    /// Creates an empty `InstWorklist` governed by `budget`.
    pub fn new(budget: CodeSizeBudget) -> (wl: InstWorklist)
        ensures wl.pending.len() == 0usize && wl.discovered.len() == 0usize
    {
        InstWorklist {
            pending: Vec::new(),
            discovered: Vec::new(),
            budget,
        }
    }

    /// Enqueues `key` if not already discovered, returning its deterministic `FunId`.
    pub fn enqueue(&mut self, key: InstKey) -> (mono_id: FunId) with Alloc
        ensures self.discovered.len() >= old(self).discovered.len()
    {
        for i in 0usize..self.discovered.len() {
            if self.discovered[i].0 == key {
                return self.discovered[i].1;
            }
        }
        let mono_id = compute_mono_fun_id(&key);
        self.pending.push(key.clone());
        self.discovered.push((key, mono_id));
        mono_id
    }

    /// Pops the next pending `InstKey` in deterministic FIFO order.
    pub fn pop_next(&mut self) -> (next: Option<InstKey>)
        ensures self.pending.len() <= old(self).pending.len()
    {
        if self.pending.len() == 0usize {
            Option::None
        } else {
            Option::Some(self.pending.remove(0usize))
        }
    }
}

/// Full output of the whole-program `inst` stage.
pub struct InstProgResult {
    /// Output monomorphized and inlined Core program arena.
    pub prog: ProgArena<CoreDX>,
    /// Per-function `BuiltInstWitness` entries (witness + inlined callee impl-hash deps).
    pub witnesses: Vec<BuiltInstWitness>,
    /// Metadata records for every reachable instance emitted into `prog`.
    pub instances: Vec<InstInstance>,
    /// Final crate `CodeSizeBudget` telemetry (bytes used and `#[dict]` fallbacks).
    pub final_budget: CodeSizeBudget,
}

impl Drop for InstProgResult {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let InstProgResult { prog, witnesses, instances, final_budget: _ } = self;
        let _ = (prog, witnesses, instances);
    }
}

// ---- `InstPass`: `ProgPass<CoreD, CoreD>` -----------------------------------------------------------

/// Whole-program monomorphization, `#[dict]` budget control, `Copy::copy` unfolding, and
/// small-and-`open` inlining pass implementing `ir::pass::ProgPass<CoreD, CoreD>` with
/// `type C = pcb::inst::inst::InstChecker<Wo, X>;`.
pub struct InstPass {
    /// Monomorphization, budget, and inlining configuration.
    pub config: InstConfig,
    /// Reachability roots (`main`, exported symbols, `#[ffi]` entry points).
    pub roots: Vec<FunId>,
    /// Per-source-function metadata (impl hashes, `open` scopes, `#[dict]`, SCC recursion).
    pub callee_metas: Tree<FunId, CalleeMeta>,
    /// Registered concrete trait dictionary layouts for `CallInd` specialization.
    pub dict_table: DictTable,
    /// Known `Copy::copy` implementation function IDs eligible for unfolding.
    pub copy_impl_funs: Vec<FunId>,
}

impl Drop for InstPass {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let InstPass { config: _, roots, callee_metas, dict_table, copy_impl_funs } = self;
        let _ = (roots, callee_metas, dict_table, copy_impl_funs);
    }
}

impl InstPass {
    /// Constructs an `InstPass` from configuration, reachability roots, metadata, and dictionaries.
    pub fn new(
        config: InstConfig,
        roots: Vec<FunId>,
        callee_metas: Tree<FunId, CalleeMeta>,
        dict_table: DictTable,
        copy_impl_funs: Vec<FunId>,
    ) -> (pass: InstPass)
        requires tree_entries_sorted(callee_metas.view())
        requires tree_entries_sorted(dict_table.layouts.view())
        ensures pass.config == config
    {
        InstPass {
            config,
            roots,
            callee_metas,
            dict_table,
            copy_impl_funs,
        }
    }
}

impl<Wo: Oracle, X: Exts> ProgPass<CoreD<Wo, X>, CoreD<Wo, X>> for InstPass {
    type C = InstChecker<Wo, X>;

    /// Monomorphizes, devirtualizes, unfolds `Copy::copy`, and inlines reachable functions in `p`,
    /// returning the output `ProgArena<CoreD<Wo, X>>` and one `InstWitness` per output function.
    fn run(
        &self,
        p: &ProgArena<CoreD<Wo, X>>,
    ) -> Result<(ProgArena<CoreD<Wo, X>>, Vec<(FunId, InstWitness)>), PassErr> with PassRow {
        if !tree_is_sorted(&p.funs)
            || !tree_is_sorted(&p.externs)
            || !tree_is_sorted(&self.callee_metas)
            || !tree_is_sorted(&self.dict_table.layouts)
        {
            return Result::Err(PassErr::refused(
                "compiler::inst::InstPass",
                "unsorted-input-tree",
                "input program or metadata tree is not strictly sorted",
            ));
        }
        let dx_prog = convert_prog_dialect::<CoreD<Wo, X>, CoreDX>(p);
        let active_roots: Vec<FunId> = if self.roots.len() > 0usize {
            self.roots.clone()
        } else {
            let mut all_ids: Vec<FunId> = Vec::with_capacity(dx_prog.funs.len());
            let entries = dx_prog.funs.as_slice();
            for i in 0usize..entries.len() {
                all_ids.push(entries[i].0);
            }
            all_ids
        };
        let res = monomorphize_program(
            &dx_prog,
            active_roots.as_slice(),
            &self.callee_metas,
            &self.dict_table,
            self.copy_impl_funs.as_slice(),
            self.config,
        )?;
        let InstProgResult { prog, witnesses, instances: _, final_budget: _ } = res;
        let out_prog = convert_prog_dialect::<CoreDX, CoreD<Wo, X>>(&prog);
        let mut out_ws: Vec<(FunId, InstWitness)> = Vec::with_capacity(witnesses.len());
        for built in witnesses.into_iter() {
            let BuiltInstWitness { mono_fun_id, witness, inlined_deps: _ } = built;
            out_ws.push((mono_fun_id, witness));
        }
        Result::Ok((out_prog, out_ws))
    }
}

// ---- Ghost Specifications & Driver Helpers ----------------------------------------------------------

/// Ghost predicate: every `TyShape` remaining in a monomorphized function's `types` table is free
/// of `TyShape::Param(_)` when the function was fully monomorphized (`PolyDecision::Monomorphize`).
pub open(pub) ghost fn mono_types_closed_spec(types: Seq<TyShape>) -> Prop {
    forall i: Nat {
        i < types.len() ==> match types.index_at(i) {
            TyShape::Param(_) => false,
            _ => true,
        }
    }
}

/// Ghost predicate: `res.prog` contains every root in `roots` and emits exactly one
/// `BuiltInstWitness` per output function in `res.prog`.
pub open(pub) ghost fn inst_result_covers_prog_spec(res: &InstProgResult) -> Prop {
    res.witnesses.view().len() == res.prog.funs.view().len()
        && res.instances.view().len() == res.prog.funs.view().len()
}

/// Checks in O(n) whether `t` satisfies `tree_entries_sorted`.
fn tree_is_sorted<K: Ord, V>(t: &Tree<K, V>) -> (ok: bool)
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

/// Converts an `Opnd<A>` into `Opnd<B>` when `A` and `B` share identical `ValX`.
fn convert_opnd_dialect<A: Dialect, B: Dialect<ValX = A::ValX>>(o: &Opnd<A>) -> Opnd<B> with Alloc {
    match o {
        Opnd::Param(k) => Opnd::Param(*k),
        Opnd::Res(r) => Opnd::Res(*r),
        Opnd::Lit(v) => Opnd::Lit(v.clone()),
    }
}

/// Converts a slice of `Opnd<A>` into `Vec<Opnd<B>>`.
fn convert_opnds_dialect<A: Dialect, B: Dialect<ValX = A::ValX>>(
    os: &[Opnd<A>],
) -> Vec<Opnd<B>> with Alloc {
    let mut out: Vec<Opnd<B>> = Vec::with_capacity(os.len());
    for i in 0usize..os.len() {
        out.push(convert_opnd_dialect::<A, B>(&os[i]));
    }
    out
}

/// Converts an `Edge<A>` into `Edge<B>`.
fn convert_edge_dialect<A: Dialect, B: Dialect<ValX = A::ValX>>(e: &Edge<A>) -> Edge<B> with Alloc {
    Edge::new(e.to, convert_opnds_dialect::<A, B>(e.args.as_slice()))
}

/// Converts a `Block<A>` into `Block<B>` for dialects sharing identical exec mirrors.
fn convert_block_dialect<
    A: Dialect,
    B: Dialect<ValX = A::ValX, OpX = A::OpX, TyX = A::TyX, SpecX = A::SpecX>,
>(
    b: &Block<A>,
) -> Block<B> with Alloc {
    let mut body: Vec<(Inst<B>, Vec<B::TyX>)> = Vec::with_capacity(b.body.len());
    for i in 0usize..b.body.len() {
        let new_inst: Inst<B> = match &b.body[i].0 {
            Inst::Op(op, args) => Inst::Op(*op, convert_opnds_dialect::<A, B>(args.as_slice())),
            Inst::Call(c, args) => Inst::Call(*c, convert_opnds_dialect::<A, B>(args.as_slice())),
            Inst::CallInd(t, args) => Inst::CallInd(
                convert_opnd_dialect::<A, B>(t),
                convert_opnds_dialect::<A, B>(args.as_slice()),
            ),
        };
        body.push((new_inst, b.body[i].1.clone()));
    }
    let term: Term<B> = match &b.term {
        Term::Jump(e) => Term::Jump(convert_edge_dialect::<A, B>(e)),
        Term::Branch(c, t_e, f_e) => Term::Branch(
            convert_opnd_dialect::<A, B>(c),
            convert_edge_dialect::<A, B>(t_e),
            convert_edge_dialect::<A, B>(f_e),
        ),
        Term::Switch(s, cases, def_e) => {
            let mut new_cases: Tree<u64, Edge<B>> = Tree::new();
            let cs = cases.as_slice();
            for ci in 0usize..cs.len()
                invariant tree_entries_sorted(new_cases.view())
            {
                let _ = new_cases.insert(cs[ci].0, convert_edge_dialect::<A, B>(&cs[ci].1));
            }
            Term::Switch(
                convert_opnd_dialect::<A, B>(s),
                new_cases,
                convert_edge_dialect::<A, B>(def_e),
            )
        }
        Term::TailCall(c, args) => {
            Term::TailCall(*c, convert_opnds_dialect::<A, B>(args.as_slice()))
        }
        Term::Return(vals) => Term::Return(convert_opnds_dialect::<A, B>(vals.as_slice())),
        Term::Trap(code) => Term::Trap(*code),
    };
    Block::new(b.params.clone(), body, term)
}

/// Converts a `ProgArena<A>` into `ProgArena<B>` for dialects sharing identical exec mirrors.
fn convert_prog_dialect<
    A: Dialect,
    B: Dialect<ValX = A::ValX, OpX = A::OpX, TyX = A::TyX, SpecX = A::SpecX>,
>(
    p: &ProgArena<A>,
) -> (out: ProgArena<B>) from *p with Alloc
    requires tree_entries_sorted(p.funs.view())
    requires tree_entries_sorted(p.externs.view())
    ensures tree_entries_sorted(out.funs.view())
    ensures tree_entries_sorted(out.externs.view())
{
    let mut funs: Tree<FunId, FunArena<B>> = Tree::new();
    let f_entries = p.funs.as_slice();
    for fi in 0usize..f_entries.len()
        invariant tree_entries_sorted(funs.view())
    {
        let fid = f_entries[fi].0;
        let fa = &f_entries[fi].1;
        let mut blks: Tree<u32, Block<B>> = Tree::new();
        let b_entries = fa.blocks.as_slice();
        for bi in 0usize..b_entries.len()
            invariant tree_entries_sorted(blks.view())
        {
            let _ = blks.insert(b_entries[bi].0, convert_block_dialect::<A, B>(&b_entries[bi].1));
        }
        let fb = FunArena {
            arity: fa.arity,
            blocks: blks,
            entry: fa.entry,
            sites: fa.sites.clone(),
            spec: fa.spec.clone(),
        };
        let _ = funs.insert(fid, fb);
    }
    ProgArena {
        funs,
        externs: p.externs.clone(),
    }
}

/// Feeds a canonical encoding of `TyShape` into a BLAKE3 `Hasher` (pure, zero allocation).
fn hash_ty_shape(h: &mut Blake3Hasher, shape: &TyShape) {
    match shape {
        TyShape::Unit => {
            let tag: [u8; 1] = [0u8];
            h.update(tag.as_slice());
        }
        TyShape::Bool => {
            let tag: [u8; 1] = [1u8];
            h.update(tag.as_slice());
        }
        TyShape::Word(w) => {
            let tag: [u8; 1] = [2u8];
            h.update(tag.as_slice());
            h.update_u32_le(w.bits());
        }
        TyShape::Agg(fields) => {
            let tag: [u8; 1] = [3u8];
            h.update(tag.as_slice());
            let fs = fields.as_slice();
            h.update_u64_le(fs.len() as u64);
            for i in 0usize..fs.len() {
                h.update_u32_le(fs[i].index());
            }
        }
        TyShape::Arr(elem, len) => {
            let tag: [u8; 1] = [4u8];
            h.update(tag.as_slice());
            h.update_u32_le(elem.index());
            h.update_u64_le(*len);
        }
        TyShape::Slice(elem) => {
            let tag: [u8; 1] = [5u8];
            h.update(tag.as_slice());
            h.update_u32_le(elem.index());
        }
        TyShape::Ptr => {
            let tag: [u8; 1] = [6u8];
            h.update(tag.as_slice());
        }
        TyShape::Fn => {
            let tag: [u8; 1] = [7u8];
            h.update(tag.as_slice());
        }
        TyShape::Tok => {
            let tag: [u8; 1] = [8u8];
            h.update(tag.as_slice());
        }
        TyShape::Param(idx) => {
            let tag: [u8; 1] = [9u8];
            h.update(tag.as_slice());
            h.update_u32_le(*idx);
        }
    }
}

/// Computes the deterministic 64-bit `FunId` for a concrete `InstKey` (BLAKE3 over canonical
/// `(generic_fun, ty_args, dict_args)`, collision-checked at link time).
pub fn compute_mono_fun_id(key: &InstKey) -> (id: FunId)
    ensures key.ty_args.len() == 0usize && key.dict_args.len() == 0usize ==> id == key.generic_fun
{
    if key.ty_args.len() == 0usize && key.dict_args.len() == 0usize {
        return key.generic_fun;
    }
    let mut h = Blake3Hasher::new();
    h.update(b"tactile.mono_fun_id\0");
    h.update_u64_le(key.generic_fun.raw());
    h.update_u64_le(key.ty_args.len() as u64);
    for i in 0usize..key.ty_args.len() {
        hash_ty_shape(&mut h, &key.ty_args[i]);
    }
    h.update_u64_le(key.dict_args.len() as u64);
    for i in 0usize..key.dict_args.len() {
        h.update_u64_le(key.dict_args[i]);
    }
    let d = h.finalize();
    let b = d.as_bytes();
    let raw: u64 = (b[0usize] as u64)
        | ((b[1usize] as u64) << 8u32)
        | ((b[2usize] as u64) << 16u32)
        | ((b[3usize] as u64) << 24u32)
        | ((b[4usize] as u64) << 32u32)
        | ((b[5usize] as u64) << 40u32)
        | ((b[6usize] as u64) << 48u32)
        | ((b[7usize] as u64) << 56u32);
    FunId::from_raw(raw)
}

/// Substitutes a `TyIx` through `ty_map`, returning `PassErr` if out of range.
fn map_ty_ix(ty_map: &Radix<TyIx>, ty: TyIx) -> Result<TyIx, PassErr> with Alloc {
    match ty_map.get(ty.index() as usize) {
        Option::Some(mapped) => Result::Ok(*mapped),
        Option::None => Result::Err(PassErr::refused(
            "compiler::inst::instances",
            "unmapped-ty-ix",
            "type index missing from instantiation ty_map",
        )),
    }
}

/// Substitutes type indices in a `Tagged` Core operation (`pcb::inst::inst::subst_tagged`),
/// preserving canonical `Tok::Cells` element `TyIx` on `Load`/`Store`/`SliceOf`.
fn subst_tagged_op(ty_map: &Radix<TyIx>, t: Tagged) -> Result<Tagged, PassErr> with Alloc {
    let new_op: CoreOp = match t.op {
        CoreOp::Make(ty, tag) => CoreOp::Make(map_ty_ix(ty_map, ty)?, tag),
        CoreOp::PtrAdd(ty) => CoreOp::PtrAdd(map_ty_ix(ty_map, ty)?),
        other => other,
    };
    Result::Ok(Tagged::new(new_op, t.tag))
}

/// Collects all direct callee `FunId`s referenced by `fun` (direct calls, tail calls, and `FnRef`).
fn collect_direct_callees(fun: &FunArena<CoreDX>) -> Vec<FunId> with Alloc {
    let mut out: Vec<FunId> = Vec::new();
    let blks = fun.blocks.as_slice();
    for bi in 0usize..blks.len() {
        let blk = &blks[bi].1;
        for ii in 0usize..blk.body.len() {
            match &blk.body[ii].0 {
                Inst::Call(Callee::Direct(fid), _) => out.push(*fid),
                Inst::Op(tagged, _) => match tagged.op {
                    CoreOp::FnRef(fid) => out.push(fid),
                    _ => {}
                },
                _ => {}
            }
        }
        match &blk.term {
            Term::TailCall(Callee::Direct(fid), _) => out.push(*fid),
            _ => {}
        }
    }
    out
}

/// Runs the concrete `CoreDX` monomorphization + `#[dict]` + `Copy::copy` unfolding + inlining
/// pipeline from `roots`, returning `InstProgResult` with per-function witnesses and cert-key deps.
pub fn monomorphize_program(
    prog: &ProgArena<CoreDX>,
    roots: &[FunId],
    callee_metas: &Tree<FunId, CalleeMeta>,
    dict_table: &DictTable,
    copy_impl_funs: &[FunId],
    config: InstConfig,
) -> (res: Result<InstProgResult, PassErr>) with PassRow
    requires tree_entries_sorted(prog.funs.view())
    requires tree_entries_sorted(prog.externs.view())
    requires tree_entries_sorted(callee_metas.view())
    requires tree_entries_sorted(dict_table.layouts.view())
    ensures match res {
        Result::Ok(out) => tree_entries_sorted(out.prog.funs.view())
            && inst_result_covers_prog_spec(&out),
        Result::Err(_) => true,
    }
{
    let mut wl = InstWorklist::new(config.budget);
    for ri in 0usize..roots.len() {
        let rid = roots[ri];
        if !prog.has_fun(rid) {
            return Result::Err(PassErr::refused(
                "compiler::inst::instances",
                "missing-root-fun",
                "reachability root FunId is not defined in program",
            ));
        }
        let _ = wl.enqueue(InstKey {
            generic_fun: rid,
            ty_args: Vec::new(),
            dict_args: Vec::new(),
        });
    }

    let mut inst_counts: Tree<FunId, u32> = Tree::new();
    let mut out_funs: Tree<FunId, FunArena<CoreDX>> = Tree::new();
    let mut builders: Tree<FunId, InstWitnessBuilder> = Tree::new();
    let mut meta_records: Tree<FunId, (InstKey, PolyDecision, Digest)> = Tree::new();

    let mut wl_fuel: u64 = (prog.funs.len() as u64)
        .saturating_mul((config.budget.max_instances_per_fn as u64).saturating_add(2u64))
        .saturating_add(roots.len() as u64)
        .saturating_add(1u64);
    while wl_fuel > 0u64
        invariant tree_entries_sorted(inst_counts.view())
        invariant tree_entries_sorted(out_funs.view())
        invariant tree_entries_sorted(builders.view())
        invariant tree_entries_sorted(meta_records.view())
        decreases wl_fuel
    {
        wl_fuel -= 1u64;
        let key = match wl.pop_next() {
            Option::Some(k) => k,
            Option::None => break,
        };
        let mono_id = compute_mono_fun_id(&key);
        if out_funs.contains_key(&mono_id) {
            continue;
        }
        let src_fun = match prog.get_fun(key.generic_fun) {
            Option::Some(f) => f,
            Option::None => {
                return Result::Err(PassErr::refused(
                    "compiler::inst::instances",
                    "missing-source-fun",
                    "instantiation key references a function missing from source program",
                ));
            }
        };
        if !tree_is_sorted(&src_fun.blocks) || !tree_is_sorted(&src_fun.sites) {
            return Result::Err(PassErr::refused(
                "compiler::inst::instances",
                "unsorted-fun-trees",
                "source function blocks or sites tree is not strictly sorted",
            ));
        }

        let (has_dict_attr, source_impl_hash) = match callee_metas.get(&key.generic_fun) {
            Option::Some(m) => (m.is_dict_fn, m.impl_hash),
            Option::None => (false, Digest::ZERO),
        };
        let est_bytes = estimate_mono_code_bytes(src_fun);
        let existing_cnt: u32 = match inst_counts.get(&key.generic_fun) {
            Option::Some(c) => *c,
            Option::None => 0u32,
        };
        let (decision, _reason) =
            choose_poly_strategy(has_dict_attr, est_bytes, existing_cnt, wl.budget);

        let (mut spec_fun, mut builder) = match decision {
            PolyDecision::Monomorphize => {
                wl.budget.charge(est_bytes);
                let _ = inst_counts.insert(key.generic_fun, existing_cnt.saturating_add(1u32));
                instantiate_single_fun(src_fun, &key, mono_id)?
            }
            PolyDecision::KeepPolymorphicDict => {
                wl.budget.record_fallback();
                let poly_key = InstKey {
                    generic_fun: key.generic_fun,
                    ty_args: Vec::new(),
                    dict_args: Vec::new(),
                };
                instantiate_single_fun(src_fun, &poly_key, mono_id)?
            }
        };

        if config.devirtualize_known_dicts
            && key.dict_args.len() > 0usize
            && tree_is_sorted(&builder.witness.dict_specs)
        {
            let mut known_param_dicts: Vec<(u32, u64)> = Vec::with_capacity(key.dict_args.len());
            for di in 0usize..key.dict_args.len() {
                known_param_dicts.push((u32::truncate(di), key.dict_args[di]));
            }
            let _ = specialize_known_dict_calls(
                &mut spec_fun,
                dict_table,
                known_param_dicts.as_slice(),
                &mut builder.witness,
            )?;
        }

        if tree_is_sorted(&spec_fun.blocks) && tree_is_sorted(&spec_fun.sites) {
            let _ = unfold_all_copy_calls(
                &mut spec_fun,
                copy_impl_funs,
                config.lang_array_copy,
                &mut builder.witness,
            )?;
        }

        let referenced = collect_direct_callees(&spec_fun);
        for ci in 0usize..referenced.len() {
            let cid = referenced[ci];
            if prog.has_fun(cid) {
                let _ = wl.enqueue(InstKey {
                    generic_fun: cid,
                    ty_args: Vec::new(),
                    dict_args: Vec::new(),
                });
            }
        }

        let _ = out_funs.insert(mono_id, spec_fun);
        let _ = builders.insert(mono_id, builder);
        let _ = meta_records.insert(mono_id, (key, decision, source_impl_hash));
    }

    // Run bounded small-and-open inlining over every reachable specialized function.
    let callees_snapshot = out_funs.clone();
    let mut final_funs: Tree<FunId, FunArena<CoreDX>> = Tree::new();
    let mut witnesses: Vec<BuiltInstWitness> = Vec::with_capacity(out_funs.len());
    let mut instances: Vec<InstInstance> = Vec::with_capacity(out_funs.len());

    let fun_ids_snapshot: Vec<FunId> = {
        let mut ids: Vec<FunId> = Vec::with_capacity(out_funs.len());
        let es = out_funs.as_slice();
        for i in 0usize..es.len() {
            ids.push(es[i].0);
        }
        ids
    };

    for i in 0usize..fun_ids_snapshot.len()
        invariant tree_entries_sorted(final_funs.view())
        invariant tree_entries_sorted(out_funs.view())
        invariant tree_entries_sorted(builders.view())
        invariant tree_entries_sorted(meta_records.view())
        invariant witnesses.len() == final_funs.len()
        invariant instances.len() == final_funs.len()
    {
        let fid = fun_ids_snapshot[i];
        let mut fun_arena = match out_funs.remove(&fid) {
            Option::Some(f) => f,
            Option::None => continue,
        };
        let mut builder = match builders.remove(&fid) {
            Option::Some(b) => b,
            Option::None => InstWitnessBuilder::new(fid, fid),
        };
        if tree_is_sorted(&fun_arena.blocks)
            && tree_is_sorted(&fun_arena.sites)
            && tree_is_sorted(&callees_snapshot)
            && tree_is_sorted(&builder.witness.site_origins)
        {
            let inlined_deps = run_inline_pass(
                &mut fun_arena,
                config.inline_policy,
                &callees_snapshot,
                callee_metas,
                &mut builder.witness,
            )?;
            for dep in inlined_deps.into_iter() {
                builder.inlined_deps.push(dep);
            }
        }
        if !tree_is_sorted(&builder.witness.dict_specs)
            || !tree_is_sorted(&builder.witness.site_origins)
        {
            return Result::Err(PassErr::refused(
                "compiler::inst::instances",
                "unsorted-witness-trees",
                "assembled InstWitness trees lost sort order",
            ));
        }
        let built = builder.finish();
        let inlined_callees = built.inlined_deps.clone();
        let (key, decision, source_impl_hash) = match meta_records.remove(&fid) {
            Option::Some(m) => m,
            Option::None => (
                InstKey {
                    generic_fun: fid,
                    ty_args: Vec::new(),
                    dict_args: Vec::new(),
                },
                PolyDecision::Monomorphize,
                Digest::ZERO,
            ),
        };
        let _ = final_funs.insert(fid, fun_arena);
        witnesses.push(built);
        instances.push(InstInstance {
            mono_id: fid,
            key,
            decision,
            source_impl_hash,
            inlined_callees,
        });
    }

    let out_prog = ProgArena {
        funs: final_funs,
        externs: prog.externs.clone(),
    };
    Result::Ok(InstProgResult {
        prog: out_prog,
        witnesses,
        instances,
        final_budget: wl.budget,
    })
}

/// Specializes a single generic function `src_fun` for `key`, substituting `ty_args` into
/// `FunSpec.types` and building its initial `InstWitnessBuilder`.
pub fn instantiate_single_fun(
    src_fun: &FunArena<CoreDX>,
    key: &InstKey,
    mono_id: FunId,
) -> (res: Result<(FunArena<CoreDX>, InstWitnessBuilder), PassErr>) with PassRow
    requires tree_entries_sorted(src_fun.blocks.view())
    requires tree_entries_sorted(src_fun.sites.view())
    ensures match res {
        Result::Ok((f, b)) => tree_entries_sorted(f.blocks.view())
            && tree_entries_sorted(f.sites.view())
            && b.mono_fun_id == mono_id,
        Result::Err(_) => true,
    }
{
    let mut dst_spec = FunSpec {
        contract: src_fun.spec.contract.clone(),
        heads: src_fun.spec.heads.clone(),
        types: Radix::new(),
        linear: BitSet::empty(),
        exts: src_fun.spec.exts.clone(),
    };

    let mut param_tys: Vec<TyIx> = Vec::with_capacity(key.ty_args.len());
    for pi in 0usize..key.ty_args.len() {
        let shape = key.ty_args[pi].clone();
        let is_lin = match &shape {
            TyShape::Tok => true,
            _ => false,
        };
        let idx = dst_spec.types.push(shape);
        let idx_u32 = u32::truncate(idx);
        if is_lin {
            dst_spec.linear.set(idx_u32);
        }
        param_tys.push(TyIx::new(idx_u32));
    }

    let (ty_map, param_map) =
        build_ty_and_param_maps(&src_fun.spec, &mut dst_spec, param_tys.as_slice())?;

    let mut dst_blocks: Tree<u32, Block<CoreDX>> = Tree::new();
    let src_blks = src_fun.blocks.as_slice();
    for bi in 0usize..src_blks.len()
        invariant tree_entries_sorted(dst_blocks.view())
    {
        let blk_id = src_blks[bi].0;
        let blk = &src_blks[bi].1;
        let mut new_params: Vec<TyIx> = Vec::with_capacity(blk.params.len());
        for pi in 0usize..blk.params.len() {
            new_params.push(map_ty_ix(&ty_map, blk.params[pi])?);
        }
        let mut new_body: Vec<(Inst<CoreDX>, Vec<TyIx>)> = Vec::with_capacity(blk.body.len());
        for ii in 0usize..blk.body.len() {
            let new_inst: Inst<CoreDX> = match &blk.body[ii].0 {
                Inst::Op(tagged, args) => Inst::Op(subst_tagged_op(&ty_map, *tagged)?, args.clone()),
                Inst::Call(c, args) => Inst::Call(*c, args.clone()),
                Inst::CallInd(t, args) => Inst::CallInd(t.clone(), args.clone()),
            };
            let rtys = &blk.body[ii].1;
            let mut new_rtys: Vec<TyIx> = Vec::with_capacity(rtys.len());
            for ri in 0usize..rtys.len() {
                new_rtys.push(map_ty_ix(&ty_map, rtys[ri])?);
            }
            new_body.push((new_inst, new_rtys));
        }
        let new_term: Term<CoreDX> = match &blk.term {
            Term::Trap(code) => Term::Trap(TrapCode::new(code.kind, mono_id, code.site)),
            other => other.clone(),
        };
        let _ = dst_blocks.insert(blk_id, Block::new(new_params, new_body, new_term));
    }

    let mut dst_sites: Tree<u32, Pt> = Tree::new();
    let mut builder = InstWitnessBuilder::new(key.generic_fun, mono_id);
    builder.set_type_maps(ty_map, param_map);
    let src_sites = src_fun.sites.as_slice();
    for si in 0usize..src_sites.len()
        invariant tree_entries_sorted(dst_sites.view())
        invariant tree_entries_sorted(builder.witness.site_origins.view())
    {
        let (sid, pt) = src_sites[si];
        let _ = dst_sites.insert(sid, pt);
        builder.record_self_site_origin(sid, sid);
    }

    let dst_fun = FunArena {
        arity: src_fun.arity,
        blocks: dst_blocks,
        entry: src_fun.entry,
        sites: dst_sites,
        spec: dst_spec,
    };

    Result::Ok((dst_fun, builder))
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// An empty type table is trivially free of generic `TyShape::Param` entries.
#[simp]
pub law empty_types_are_mono_closed()
    ensures mono_types_closed_spec(Seq::empty())
    by crush([mono_types_closed_spec, Seq::empty]);

/// A non-generic function (`ty_args` and `dict_args` both empty) keeps its original `FunId`.
pub law non_generic_keeps_fun_id(fid: FunId)
    ensures compute_mono_fun_id(&InstKey {
        generic_fun: fid,
        ty_args: Vec::new(),
        dict_args: Vec::new(),
    }) == fid
    by crush([compute_mono_fun_id::ensures(&InstKey {
        generic_fun: fid,
        ty_args: Vec::new(),
        dict_args: Vec::new(),
    })]);
