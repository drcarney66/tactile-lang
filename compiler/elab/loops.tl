//! `while`, `loop`, `for i in a..b`, `for x in it: iter`, and labelled-block desugaring into
//! closed Core₀ `cut` loop heads (`compiler/elab/loops.tl`).:
//!
//! - **`for i in a..b INV { BODY }`** (keyed STRICTLY on the operator syntax `a..b`; `..=`,
//!   `.rev()`, and a range held in a variable do NOT qualify):
//!   desugars to `let k0 = a; let end = max(k0, b); let mut k = k0; 'l: while k < end
//!   invariant k0 <= k && k <= end INV[i := k] { let i = k; k += 1; BODY }`, preserving the
//!   exit fact `i == max(a, b)` in the post-loop path context.
//! - **`for P in it: e INV { BODY }`** (`it:` optional; unnamed iterator gets a fresh name):
//!   desugars to `let mut it = IntoIter::into_iter(e); 'l: loop INV { match it.next() {
//!   Some(P) => BODY, None => break } }`, scoping `it` strictly to the `for` loop (ghost-readable
//!   in `INV` and body ghost code, never in exec body and never after loop close) with automatic
//!   termination measure `it.remaining().len()` from `std`'s `Iterator` laws.
//! - **`while Cond INV { BODY }`**: desugars to `'l: loop INV { if Cond { BODY } else { break } }`,
//!   keeping the negated exit test `!Cond` in post-loop path context and
//!   preserving short-circuiting `&&` index guards.
//! - **`'l: loop INV { BODY }`**: creates a closed Core₀ `cut 'l` head block carrying `HeadSpec`
//!   (`inv`, syntactic `framed` clauses from `frame.tl`, and `decreases`), ensuring every cycle
//!   of the block graph passes through a `HeadSpec` (`pcb::blk::wf::wf_cut_set_acyclic`).
//! - **Deterministic loop names:** `f::'l`, nested `f::'outer::'inner`, and
//!   unlabelled `f::'1`, `f::'2`, .. numbered from 1 in source order within the parent.
//! - **Break/continue unwinding:** unwinds intervening `defer`s and owned locals via `drops.tl`
//!   and `defer.tl` before branching to the exit join block or loop-head `cut`.

use crate::core_build::{
    BlockEnv, BlockId, CoreFunBuilder, CoreOpndX, LocalSlot, lower_hir_clause, lower_spec_expr,
};
use crate::defer::{DeferStack, ScopeExitKind};
use crate::drops::{DropScopeStack, emit_exit_cleanup_and_copy_out, plan_exit_edge};
use crate::frame::{FrameCandidate, FrameSource, apply_framed_clauses, frame_loop_head};
use crate::patterns::{emit_irrefutable_pat, emit_let_else_pat};
use crate::resolve_ops::{hir_type_to_operand_ty, resolve_hir_binop, resolve_hir_unop, tag_structural_op};
use compiler::front::hir::{
    HirArena, HirBinOp, HirClauseId, HirExprId, HirExprKind, HirLoopId, HirPatId, HirPatKind,
    HirStmtKind,
};
use door::types::{DiagSeverity, Diagnostic, SourceSpan};
use ir::dialect::{
    Bin, CmpRel, CoreDX, CoreOp, Sg, SpecSpan, TrapKind, TyIx, TyShape, Val, W,
};
use ir::fun::{Clause, CoreExpr, CoreOpnd, Edge, HeadSpec, Opnd, SpecOp};
use ir::pass::Diag;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use tactics_api::attrs::simp;
use term::names::{Name, NameComponent};

// ---- Loop Desugaring Specifications -----------------------------------------------------------------

/// Classification of the surface iterator expression in `for P in [it:] iter_expr`.
pub enum ForIterShape {
    /// Direct exclusive range operator `a..b` with no named iterator `it:` (qualifies for position rule).
    DirectExclusiveRange {
        lo: HirExprId,
        hi: HirExprId,
    },
    /// Inclusive range `a..=b` (does NOT qualify for position rule; lowers via `IntoIter`).
    InclusiveRange,
    /// Named iterator `it: expr` (scoping `it` strictly to invariants and body ghost code).
    NamedIterator {
        iter_name: Name,
        iter_expr: HirExprId,
    },
    /// General iterator expression (including `.rev()`, range variable, etc.; fresh internal `it`).
    GeneralIterator {
        iter_expr: HirExprId,
    },
}

impl Drop for ForIterShape {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            ForIterShape::NamedIterator { iter_name, iter_expr: _ } => {
                let _ = iter_name;
            }
            ForIterShape::DirectExclusiveRange { .. }
            | ForIterShape::InclusiveRange
            | ForIterShape::GeneralIterator { .. } => {}
        }
    }
}

/// Normative `for`-loop position-rule eligibility predicate:
/// ONLY direct `for i in a..b` (exclusive `..` operator syntax, simple binding pattern, no explicit
/// `it:` name) receives the `INV[i := k]` cursor-position desugaring; `..=`, `.rev()`, and range
/// variables NEVER qualify.
pub open(pub) ghost fn range_for_qualifies_spec(
    shape: ForIterShape,
    pat_is_simple_ident: bool,
) -> bool {
    match shape {
        ForIterShape::DirectExclusiveRange { .. } => pat_is_simple_ident,
        ForIterShape::InclusiveRange
        | ForIterShape::NamedIterator { .. }
        | ForIterShape::GeneralIterator { .. } => false,
    }
}

/// Scope position where a named `for`-loop iterator `it` (`for x in it: e`) may be referenced.
pub enum ForIterRefSite {
    /// Inside one of the loop's `invariant` clauses (`it.seen()`, `it.remaining()`).
    LoopInvariant,
    /// Inside ghost code (`ghost { .. }`, `assert`) within the loop body.
    LoopBodyGhost,
    /// Inside executable code within the loop body (FORBIDDEN).
    LoopBodyExec,
    /// After the `for` loop closes (FORBIDDEN: `it` is strictly scoped to the loop).
    PostLoop,
}

impl Copy for ForIterRefSite {
    open(pub) fn copy(&self) -> (r: ForIterRefSite)
        ensures r == *self
    {
        match self {
            ForIterRefSite::LoopInvariant => ForIterRefSite::LoopInvariant,
            ForIterRefSite::LoopBodyGhost => ForIterRefSite::LoopBodyGhost,
            ForIterRefSite::LoopBodyExec => ForIterRefSite::LoopBodyExec,
            ForIterRefSite::PostLoop => ForIterRefSite::PostLoop,
        }
    }
}

impl Clone for ForIterRefSite {
    open(pub) fn clone(&self) -> (c: ForIterRefSite)
        ensures c == *self
    {
        self.copy()
    }
}

/// Normative scoping predicate for `for x in it: iter`:
/// `it` is visible ONLY in loop `invariant` clauses and ghost code inside the loop body,
/// never in exec body code and never after the loop closes.
pub open(pub) ghost fn named_iter_in_scope_spec(site: ForIterRefSite) -> bool {
    match site {
        ForIterRefSite::LoopInvariant | ForIterRefSite::LoopBodyGhost => true,
        ForIterRefSite::LoopBodyExec | ForIterRefSite::PostLoop => false,
    }
}

/// Ghost predicate: every recorded back edge of a loop targets its registered `cut` `head_blk`
/// (ensuring `pcb::blk::wf::wf_cut_set_acyclic` holds for every structured loop).
pub open(pub) ghost fn loop_back_edges_hit_cut_spec(
    head_blk: BlockId,
    back_edges: Seq<Edge<CoreDX>>,
) -> Prop {
    forall i: Nat {
        i < back_edges.len() ==> back_edges.index_at(i).to == head_blk.raw()
    }
}

// ---- Active Loop Stack & Exit Fact Context ----------------------------------------------------------

/// Exit facts preserved unnamed into the post-loop path context.
pub struct LoopExitFacts {
    /// Negated `while` head condition (`!Cond`) or `for i in a..b` exit fact (`k == max(a, b)`),
    /// carried on the normal exit edge without leaking loop `invariant` labels.
    pub normal_exit_fact: Option<CoreExpr>,
    /// Per-`break` path facts attached to edges reaching the exit join block.
    pub break_edges: Vec<(BlockId, Option<CoreExpr>)>,
}

impl Drop for LoopExitFacts {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LoopExitFacts { normal_exit_fact, break_edges } = self;
        let _ = (normal_exit_fact, break_edges);
    }
}

/// Active descriptor for an enclosing `loop`, `while`, `for`, or labelled block `'l: { .. }`.
pub struct ActiveLoopFrame {
    /// HIR loop or labelled-block identifier.
    pub loop_id: HirLoopId,
    /// Canonical model/core label (`'l` or synthesized `'1`, `'2`, .. in source order).
    pub cut_label: String,
    /// Core₀ `cut` head block (`Option::None` for a labelled non-loop block `'l: { .. }`).
    pub head_blk: Option<BlockId>,
    /// Core₀ exit join block targeted by `break ['l] [val]` and normal loop exit.
    pub exit_blk: BlockId,
    /// Core₀ result type of the loop / labelled block (`()` unless `break v` carries a value).
    pub result_ty: TyIx,
    /// Lexical cleanup scope depth at loop entry (for `break`/`continue` unwinding).
    pub scope_depth: u32,
    /// Accumulated back edges jumping to `head_blk` (fed into `frame::frame_loop_head`).
    pub back_edges: Vec<Edge<CoreDX>>,
    /// Accumulated enclosing clauses eligible for framing into nested inner loops.
    pub head_clauses: Vec<Clause>,
}

impl Drop for ActiveLoopFrame {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ActiveLoopFrame {
            loop_id: _,
            cut_label,
            head_blk: _,
            exit_blk: _,
            result_ty: _,
            scope_depth: _,
            back_edges,
            head_clauses,
        } = self;
        let _ = (cut_label, back_edges, head_clauses);
    }
}

/// Stack of active loops and labelled blocks maintained during function elaboration.
pub struct LoopStack {
    /// Enclosing loops/blocks from outermost to innermost.
    pub frames: Vec<ActiveLoopFrame>,
    /// Next 1-based ordinal for unlabelled loops within the current parent (`'1`, `'2`, ..).
    pub next_unlabelled_ordinal: u32,
}

impl Drop for LoopStack {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LoopStack { frames, next_unlabelled_ordinal: _ } = self;
        let _ = frames;
    }
}

impl LoopStack {
    /// Creates an empty `LoopStack` with 1-based unlabelled counter initialized to `1`.
    pub fn new() -> (s: LoopStack)
        ensures s.frames.len() == 0usize && s.next_unlabelled_ordinal == 1u32
    {
        LoopStack { frames: Vec::new(), next_unlabelled_ordinal: 1u32 }
    }

    /// Resolves the canonical loop label (`'name` if explicitly labelled, otherwise `'1`, `'2`, ..
    /// in deterministic source order).
    pub fn alloc_cut_label(&mut self, written: Option<Name>) -> (label: String) with Alloc
        ensures written.is_none() ==> (
            self.next_unlabelled_ordinal == old(self).next_unlabelled_ordinal + 1u32
        )
    {
        match written {
            Option::Some(name) => {
                let mut out = String::from_str("'");
                let parts = name.components();
                for i in 0usize..parts.len() {
                    if i > 0usize {
                        out.push_str("::");
                    }
                    match &parts[i] {
                        NameComponent::Str(seg) => out.push_str(seg.as_str()),
                        NameComponent::Num(n) => push_u64_decimal(&mut out, *n),
                    }
                }
                if parts.len() == 0usize {
                    out.push_str("_");
                }
                out
            }
            Option::None => {
                let ord = self.next_unlabelled_ordinal;
                self.next_unlabelled_ordinal += 1u32;
                let mut out = String::from_str("'");
                push_u64_decimal(&mut out, ord as u64);
                out
            }
        }
    }

    /// Looks up the active `ActiveLoopFrame` matching `target` (`Option::None` selects the
    /// innermost enclosing loop, skipping non-loop labelled blocks for `continue`).
    pub fn find_target(
        &self,
        target: Option<HirLoopId>,
        for_continue: bool,
    ) -> (frame: Option<&ActiveLoopFrame>)
        ensures true
    {
        let mut idx = self.frames.len();
        while idx > 0usize
            invariant idx <= self.frames.len()
            decreases idx
        {
            idx -= 1usize;
            let f = &self.frames[idx];
            if for_continue && f.head_blk.is_none() {
                continue;
            }
            match target {
                Option::Some(tid) => {
                    if f.loop_id == tid {
                        return Option::Some(f);
                    }
                }
                Option::None => {
                    return Option::Some(f);
                }
            }
        }
        Option::None
    }

    /// Collects all eligible `FrameCandidate`s from `fn_requires` and every currently enclosing
    /// loop head (`FrameSource::FnRequires` and `FrameSource::EnclosingHead`).
    pub fn collect_frame_candidates(
        &self,
        fn_requires: &[Clause],
    ) -> (cands: Vec<FrameCandidate>) with Alloc
        ensures true
    {
        let mut cands: Vec<FrameCandidate> = Vec::with_capacity(fn_requires.len());
        for i in 0usize..fn_requires.len() {
            cands.push(FrameCandidate {
                source: FrameSource::FnRequires,
                clause: fn_requires[i].clone(),
            });
        }
        for fi in 0usize..self.frames.len() {
            let f = &self.frames[fi];
            match f.head_blk {
                Option::Some(head_blk) => {
                    for ci in 0usize..f.head_clauses.len() {
                        cands.push(FrameCandidate {
                            source: FrameSource::EnclosingHead(head_blk),
                            clause: f.head_clauses[ci].clone(),
                        });
                    }
                }
                Option::None => {}
            }
        }
        cands
    }
}

// ---- Internal Loop Elaboration Helpers --------------------------------------------------------------

/// Appends the unsigned base-10 ASCII representation of `n` onto `out`.
fn push_u64_decimal(out: &mut String, n: u64) with Alloc {
    if n == 0u64 {
        out.push('0');
        return;
    }
    let mut digits: Vec<u8> = Vec::new();
    let mut cur = n;
    while cur > 0u64
        decreases cur
    {
        let rem = u8::truncate(cur % 10u64);
        digits.push(rem);
        cur = cur / 10u64;
    }
    let mut i = digits.len();
    while i > 0usize
        invariant i <= digits.len()
        decreases i
    {
        i -= 1usize;
        let d = digits[i];
        let ch_str = match d {
            0u8 => "0",
            1u8 => "1",
            2u8 => "2",
            3u8 => "3",
            4u8 => "4",
            5u8 => "5",
            6u8 => "6",
            7u8 => "7",
            8u8 => "8",
            _ => "9",
        };
        out.push_str(ch_str);
    }
}

/// Emits a loop-elaboration diagnostic via `Diag::report`.
fn report_loop_diag(code: &str, msg: &str, span: SourceSpan) with Diag + Alloc {
    Diag::report(Diagnostic {
        code: String::from_str(code),
        severity: DiagSeverity::Error,
        message: String::from_str(msg),
        span: Option::Some(span),
        obligation: Option::None,
        help: Option::None,
    });
}

/// Rebinds all live slots in `env` to sequential block parameters starting at `base_param`.
fn rebind_env_params_from(env: &mut BlockEnv, base_param: u32) with Alloc {
    let mut p = base_param;
    for i in 0usize..env.slots.len() {
        if !env.slots[i].consumed {
            let slot_p = p;
            p += 1u32;
            env.slots.update(i, |slot| {
                slot.opnd = Opnd::Param(slot_p);
            });
        }
    }
}

/// Snapshots `BlockEnv` so sibling/post-loop blocks can restore outer bindings without leaking
/// loop-internal variables (such as `it` in `for x in it: e`).
fn snapshot_env(env: &BlockEnv) -> (snap: BlockEnv) with Alloc {
    let mut slots: Vec<LocalSlot> = Vec::with_capacity(env.slots.len());
    for i in 0usize..env.slots.len() {
        let s = &env.slots[i];
        slots.push(LocalSlot {
            hir_local: s.hir_local,
            opnd: s.opnd.clone(),
            ty: s.ty,
            is_linear: s.is_linear,
            is_mut_param: s.is_mut_param,
            consumed: s.consumed,
        });
    }
    BlockEnv { slots }
}

/// Tests whether `pat_id` is a simple identifier binding pattern (`for i in a..b`).
fn pat_is_simple_ident(hir: &HirArena, pat_id: HirPatId) -> bool {
    match hir.get_pat(pat_id) {
        Option::Some(p) => match &p.kind {
            HirPatKind::Binding { subpat: Option::None, .. } => true,
            _ => false,
        },
        Option::None => false,
    }
}

/// Finds the frame index in `loops.frames` matching `target` (for mutable back-edge recording).
fn find_target_index(
    loops: &LoopStack,
    target: Option<HirLoopId>,
    for_continue: bool,
) -> Option<usize> {
    let mut idx = loops.frames.len();
    while idx > 0usize
        invariant idx <= loops.frames.len()
        decreases idx
    {
        idx -= 1usize;
        let f = &loops.frames[idx];
        if for_continue && f.head_blk.is_none() {
            continue;
        }
        match target {
            Option::Some(tid) => {
                if f.loop_id == tid {
                    return Option::Some(idx);
                }
            }
            Option::None => {
                return Option::Some(idx);
            }
        }
    }
    Option::None
}

/// Converts a `SourceSpan` into a Core₀ `SpecSpan`.
fn spec_span_of(span: SourceSpan) -> SpecSpan {
    SpecSpan::new(0u32, span.line, span.col)
}

/// Lowers a short-circuiting boolean condition (`a && b`, `a || b`, or general bool expr)
/// into closed Core₀ blocks branching directly to `true_blk` or `false_blk`.
fn emit_short_circuit_branch(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    loops: &mut LoopStack,
    drops: &mut DropScopeStack,
    defers: &mut DeferStack,
    cond_id: HirExprId,
    true_blk: BlockId,
    false_blk: BlockId,
    span: SourceSpan,
    fuel: usize,
) with Diag + Alloc
    decreases fuel
{
    if fuel == 0usize {
        let args = builder.env.live_edge_args();
        builder.seal_jump(false_blk, args);
        return;
    }
    let expr = match hir.get_expr(cond_id) {
        Option::Some(e) => e,
        Option::None => {
            let args = builder.env.live_edge_args();
            builder.seal_jump(false_blk, args);
            return;
        }
    };
    match &expr.kind {
        HirExprKind::Binary { op: HirBinOp::And, lhs, rhs, surf_tag: _ } => {
            // Short-circuit `a && b`: evaluate `b` only inside `rhs_blk` guarded by `a == true`.
            let saved_env = snapshot_env(&builder.env);
            let rhs_blk = builder.fresh_block(saved_env.live_param_types(), Option::None);
            emit_short_circuit_branch(
                hir, builder, loops, drops, defers, *lhs, rhs_blk, false_blk, span, fuel - 1usize,
            );
            builder.switch_to(rhs_blk);
            builder.env = saved_env;
            rebind_env_params_from(&mut builder.env, 0u32);
            emit_short_circuit_branch(
                hir, builder, loops, drops, defers, *rhs, true_blk, false_blk, span, fuel - 1usize,
            );
        }
        HirExprKind::Binary { op: HirBinOp::Or, lhs, rhs, surf_tag: _ } => {
            // Short-circuit `a || b`: evaluate `b` only inside `rhs_blk` guarded by `a == false`.
            let saved_env = snapshot_env(&builder.env);
            let rhs_blk = builder.fresh_block(saved_env.live_param_types(), Option::None);
            emit_short_circuit_branch(
                hir, builder, loops, drops, defers, *lhs, true_blk, rhs_blk, span, fuel - 1usize,
            );
            builder.switch_to(rhs_blk);
            builder.env = saved_env;
            rebind_env_params_from(&mut builder.env, 0u32);
            emit_short_circuit_branch(
                hir, builder, loops, drops, defers, *rhs, true_blk, false_blk, span, fuel - 1usize,
            );
        }
        _ => {
            let cond_opnd = emit_loop_body_expr(hir, builder, loops, drops, defers, cond_id, span, fuel - 1usize);
            if !builder.drafts[builder.current.raw() as usize].is_sealed() {
                let live_args = builder.env.live_edge_args();
                builder.seal_branch(
                    cond_opnd,
                    Edge::new(true_blk.raw(), live_args.clone()),
                    Edge::new(false_blk.raw(), live_args),
                );
            }
        }
    }
}

/// Elaborates an HIR expression inside a loop body or labelled block into a Core₀ operand.
fn emit_loop_body_expr(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    loops: &mut LoopStack,
    drops: &mut DropScopeStack,
    defers: &mut DeferStack,
    expr_id: HirExprId,
    span: SourceSpan,
    fuel: usize,
) -> (val: CoreOpndX) with Diag + Alloc
    decreases fuel
{
    if fuel == 0usize {
        return Opnd::Lit(Val::Unit);
    }
    let expr = match hir.get_expr(expr_id) {
        Option::Some(e) => e,
        Option::None => return Opnd::Lit(Val::Unit),
    };
    match &expr.kind {
        HirExprKind::LitBool(b) => Opnd::Lit(Val::Bool(*b)),
        HirExprKind::LitInt { value, .. } => Opnd::Lit(Val::Word(W::W64, value.cast_unsigned())),
        HirExprKind::LitChar(c) => Opnd::Lit(Val::Word(W::W32, (*c as u32) as u64)),
        HirExprKind::Local(lid) => match builder.env.lookup(*lid) {
            Option::Some(s) => s.opnd.clone(),
            Option::None => Opnd::Lit(Val::Unit),
        },
        HirExprKind::Break { target, value } => {
            elaborate_break(hir, builder, loops, drops, defers, target.copy(), value.copy(), Option::None, expr.span);
            Opnd::Lit(Val::Unit)
        }
        HirExprKind::Continue { target } => {
            elaborate_continue(hir, builder, loops, drops, defers, target.copy(), Option::None, expr.span);
            Opnd::Lit(Val::Unit)
        }
        HirExprKind::Trap(kind) => {
            builder.seal_trap(*kind);
            Opnd::Lit(Val::Unit)
        }
        HirExprKind::Unreachable => {
            builder.seal_trap(TrapKind::Unreachable);
            Opnd::Lit(Val::Unit)
        }
        HirExprKind::Return { value } => {
            let ret_opnd = match *value {
                Option::Some(v) => emit_loop_body_expr(hir, builder, loops, drops, defers, v, expr.span, fuel - 1usize),
                Option::None => Opnd::Lit(Val::Unit),
            };
            if !builder.drafts[builder.current.raw() as usize].is_sealed() {
                let plan = plan_exit_edge(drops, defers, ScopeExitKind::Return, 0u32);
                let copy_outs = emit_exit_cleanup_and_copy_out(hir, builder, &plan, Option::None);
                let mut ret_vals: Vec<CoreOpndX> = Vec::with_capacity(1usize + copy_outs.len());
                ret_vals.push(ret_opnd);
                for i in 0usize..copy_outs.len() {
                    ret_vals.push(copy_outs[i].clone());
                }
                builder.seal_return(ret_vals);
            }
            Opnd::Lit(Val::Unit)
        }
        HirExprKind::Unary { op, operand, surf_tag } => {
            let v = emit_loop_body_expr(hir, builder, loops, drops, defers, *operand, expr.span, fuel - 1usize);
            let op_ty = match hir.get_expr(*operand) {
                Option::Some(oe) => match hir.get_ty(oe.ty) {
                    Option::Some(t) => hir_type_to_operand_ty(t),
                    Option::None => Option::None,
                },
                Option::None => Option::None,
            };
            match op_ty {
                Option::Some(ot) => match resolve_hir_unop(*op, &ot, surf_tag.copy(), expr.span) {
                    Option::Some(res) => {
                        let out_ty = builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None);
                        let mut args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
                        args.push(v);
                        let mut res_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                        res_tys.push(out_ty);
                        let outs = builder.emit_op(res.tagged, args, res_tys, expr.span);
                        outs[0usize].clone()
                    }
                    Option::None => v,
                },
                Option::None => v,
            }
        }
        HirExprKind::Binary { op, lhs, rhs, surf_tag } => {
            let lv = emit_loop_body_expr(hir, builder, loops, drops, defers, *lhs, expr.span, fuel - 1usize);
            let rv = emit_loop_body_expr(hir, builder, loops, drops, defers, *rhs, expr.span, fuel - 1usize);
            let op_ty = match hir.get_expr(*lhs) {
                Option::Some(le) => match hir.get_ty(le.ty) {
                    Option::Some(t) => hir_type_to_operand_ty(t),
                    Option::None => Option::None,
                },
                Option::None => Option::None,
            };
            match op_ty {
                Option::Some(ot) => match resolve_hir_binop(*op, &ot, surf_tag.copy(), expr.span) {
                    Option::Some(res) => {
                        let out_ty = match *op {
                            HirBinOp::Eq | HirBinOp::Ne | HirBinOp::Lt | HirBinOp::Le
                            | HirBinOp::Gt | HirBinOp::Ge | HirBinOp::And | HirBinOp::Or => {
                                builder.ty_builder.intern_shape(TyShape::Bool, false, Option::None)
                            }
                            _ => builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None),
                        };
                        let mut args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
                        if res.swap_operands {
                            args.push(rv);
                            args.push(lv);
                        } else {
                            args.push(lv);
                            args.push(rv);
                        }
                        let mut res_tys: Vec<TyIx> = Vec::with_capacity(1usize);
                        res_tys.push(out_ty);
                        let outs = builder.emit_op(res.tagged, args, res_tys, expr.span);
                        outs[0usize].clone()
                    }
                    Option::None => lv,
                },
                Option::None => lv,
            }
        }
        HirExprKind::Assign { lhs, rhs, compound } => {
            let rv = emit_loop_body_expr(hir, builder, loops, drops, defers, *rhs, expr.span, fuel - 1usize);
            match hir.get_expr(*lhs) {
                Option::Some(le) => match &le.kind {
                    HirExprKind::Local(lid) => {
                        let final_val = match *compound {
                            Option::Some(bin_op) => {
                                let cur_v = match builder.env.lookup(*lid) {
                                    Option::Some(s) => s.opnd.clone(),
                                    Option::None => Opnd::Lit(Val::Word(W::W64, 0u64)),
                                };
                                let op_ty = match hir.get_ty(le.ty) {
                                    Option::Some(t) => hir_type_to_operand_ty(t),
                                    Option::None => Option::None,
                                };
                                match op_ty {
                                    Option::Some(ot) => match resolve_hir_binop(bin_op, &ot, Option::None, expr.span) {
                                        Option::Some(res) => {
                                            let w_ty = builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None);
                                            let mut args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
                                            args.push(cur_v);
                                            args.push(rv);
                                            let mut tys: Vec<TyIx> = Vec::with_capacity(1usize);
                                            tys.push(w_ty);
                                            let outs = builder.emit_op(res.tagged, args, tys, expr.span);
                                            outs[0usize].clone()
                                        }
                                        Option::None => rv,
                                    },
                                    Option::None => rv,
                                }
                            }
                            Option::None => rv,
                        };
                        let (slot_ty, is_lin, is_mut_p) = match builder.env.lookup(*lid) {
                            Option::Some(s) => (s.ty, s.is_linear, s.is_mut_param),
                            Option::None => (
                                builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None),
                                false,
                                false,
                            ),
                        };
                        builder.env.bind(*lid, final_val, slot_ty, is_lin, is_mut_p);
                    }
                    _ => {}
                },
                Option::None => {}
            }
            Opnd::Lit(Val::Unit)
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            let saved_env = snapshot_env(&builder.env);
            let live_ptys = saved_env.live_param_types();
            let then_blk = builder.fresh_block(live_ptys.clone(), Option::None);
            let else_blk = builder.fresh_block(live_ptys.clone(), Option::None);
            let unit_ty = builder.ty_builder.intern_shape(TyShape::Unit, false, Option::None);
            let mut join_ptys: Vec<TyIx> = Vec::with_capacity(1usize + live_ptys.len());
            join_ptys.push(unit_ty);
            for i in 0usize..live_ptys.len() {
                join_ptys.push(live_ptys[i]);
            }
            let join_blk = builder.fresh_block(join_ptys, Option::None);

            emit_short_circuit_branch(
                hir, builder, loops, drops, defers, *cond, then_blk, else_blk, expr.span, fuel - 1usize,
            );

            builder.switch_to(then_blk);
            builder.env = snapshot_env(&saved_env);
            rebind_env_params_from(&mut builder.env, 0u32);
            let then_v = emit_loop_body_expr(hir, builder, loops, drops, defers, *then_branch, expr.span, fuel - 1usize);
            if !builder.drafts[builder.current.raw() as usize].is_sealed() {
                let tail_args = builder.env.live_edge_args();
                let mut edge_args: Vec<CoreOpndX> = Vec::with_capacity(1usize + tail_args.len());
                edge_args.push(then_v);
                for i in 0usize..tail_args.len() {
                    edge_args.push(tail_args[i].clone());
                }
                builder.seal_jump(join_blk, edge_args);
            }

            builder.switch_to(else_blk);
            builder.env = saved_env;
            rebind_env_params_from(&mut builder.env, 0u32);
            let else_v = match *else_branch {
                Option::Some(eb) => emit_loop_body_expr(hir, builder, loops, drops, defers, eb, expr.span, fuel - 1usize),
                Option::None => Opnd::Lit(Val::Unit),
            };
            if !builder.drafts[builder.current.raw() as usize].is_sealed() {
                let tail_args = builder.env.live_edge_args();
                let mut edge_args: Vec<CoreOpndX> = Vec::with_capacity(1usize + tail_args.len());
                edge_args.push(else_v);
                for i in 0usize..tail_args.len() {
                    edge_args.push(tail_args[i].clone());
                }
                builder.seal_jump(join_blk, edge_args);
            }

            builder.switch_to(join_blk);
            rebind_env_params_from(&mut builder.env, 1u32);
            Opnd::Param(0u32)
        }
        HirExprKind::Block { stmts, tail } => {
            drops.push_scope(Option::None);
            defers.push_scope(Option::None);
            let scope_depth = u32::truncate(drops.scopes.len() - 1usize);
            for i in 0usize..stmts.len() {
                if builder.drafts[builder.current.raw() as usize].is_sealed() {
                    break;
                }
                match hir.get_stmt(stmts[i]) {
                    Option::Some(st) => match &st.kind {
                        HirStmtKind::Let { pat, init, else_block, .. } => {
                            let init_v = emit_loop_body_expr(hir, builder, loops, drops, defers, *init, st.span, fuel - 1usize);
                            let init_ty = builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None);
                            if !builder.drafts[builder.current.raw() as usize].is_sealed() {
                                match *else_block {
                                    Option::Some(eb) => {
                                        if (pat.index() as usize) < hir.pats.len()
                                            && (eb.index() as usize) < hir.exprs.len()
                                        {
                                            let cont_blk = builder.fresh_block(builder.env.live_param_types(), Option::None);
                                            let saved = snapshot_env(&builder.env);
                                            emit_let_else_pat(hir, builder, *pat, init_v, init_ty, eb, cont_blk, st.span);
                                            builder.switch_to(cont_blk);
                                            builder.env = saved;
                                            rebind_env_params_from(&mut builder.env, 0u32);
                                        }
                                    }
                                    Option::None => {
                                        if (pat.index() as usize) < hir.pats.len() {
                                            emit_irrefutable_pat(hir, builder, *pat, init_v, init_ty);
                                        }
                                    }
                                }
                            }
                        }
                        HirStmtKind::Expr { expr: e, has_semi: _ } => {
                            let _ = emit_loop_body_expr(hir, builder, loops, drops, defers, *e, st.span, fuel - 1usize);
                        }
                        HirStmtKind::Defer(body_e) => {
                            let seq = drops.next_decl_seq;
                            drops.next_decl_seq += 1u32;
                            defers.next_decl_seq = drops.next_decl_seq;
                            if defers.scopes.len() > 0usize {
                                defers.register_defer(seq, *body_e, st.mode, false, st.span);
                            }
                        }
                        HirStmtKind::Assert { .. }
                        | HirStmtKind::GhostStmt(_)
                        | HirStmtKind::LocalItem(_) => {}
                    },
                    Option::None => {}
                }
            }
            let out_v = match *tail {
                Option::Some(t) => {
                    if !builder.drafts[builder.current.raw() as usize].is_sealed() {
                        emit_loop_body_expr(hir, builder, loops, drops, defers, t, expr.span, fuel - 1usize)
                    } else {
                        Opnd::Lit(Val::Unit)
                    }
                }
                Option::None => Opnd::Lit(Val::Unit),
            };
            if !builder.drafts[builder.current.raw() as usize].is_sealed() {
                let plan = plan_exit_edge(drops, defers, ScopeExitKind::NormalFallthrough, scope_depth);
                let _ = emit_exit_cleanup_and_copy_out(hir, builder, &plan, Option::None);
            }
            let _ = drops.pop_scope();
            let _ = defers.pop_scope();
            out_v
        }
        HirExprKind::Loop { loop_id, label, invariants, decreases, body } => {
            if (body.index() as usize) < hir.exprs.len() {
                let (v, _) = elaborate_loop_with_fuel(
                    hir,
                    builder,
                    loops,
                    drops,
                    defers,
                    *loop_id,
                    match label { Option::Some(n) => Option::Some(n.clone()), Option::None => Option::None },
                    invariants.as_slice(),
                    decreases.copy(),
                    *body,
                    expr.span,
                    fuel - 1usize,
                );
                v
            } else {
                Opnd::Lit(Val::Unit)
            }
        }
        HirExprKind::While { loop_id, label, cond, invariants, decreases, body } => {
            if (cond.index() as usize) < hir.exprs.len() && (body.index() as usize) < hir.exprs.len() {
                let (v, _) = elaborate_while_with_fuel(
                    hir,
                    builder,
                    loops,
                    drops,
                    defers,
                    *loop_id,
                    match label { Option::Some(n) => Option::Some(n.clone()), Option::None => Option::None },
                    *cond,
                    invariants.as_slice(),
                    decreases.copy(),
                    *body,
                    expr.span,
                    fuel - 1usize,
                );
                v
            } else {
                Opnd::Lit(Val::Unit)
            }
        }
        HirExprKind::For { loop_id, label, pat, iter_expr, invariants, decreases, body } => {
            if (pat.index() as usize) < hir.pats.len() && (body.index() as usize) < hir.exprs.len() {
                let (v, _) = elaborate_for_with_fuel(
                    hir,
                    builder,
                    loops,
                    drops,
                    defers,
                    *loop_id,
                    match label { Option::Some(n) => Option::Some(n.clone()), Option::None => Option::None },
                    *pat,
                    ForIterShape::GeneralIterator { iter_expr: *iter_expr },
                    invariants.as_slice(),
                    decreases.copy(),
                    *body,
                    expr.span,
                    fuel - 1usize,
                );
                v
            } else {
                Opnd::Lit(Val::Unit)
            }
        }
        _ => Opnd::Lit(Val::Unit),
    }
}

/// Lowers `invariants` and optional `decreases` clauses under `env` into a `HeadSpec`.
fn build_head_spec(
    hir: &HirArena,
    invariants: &[HirClauseId],
    decreases: Option<HirClauseId>,
    env: &BlockEnv,
) -> (spec: HeadSpec) with Diag + Alloc {
    let mut inv: Vec<Clause> = Vec::with_capacity(invariants.len());
    for i in 0usize..invariants.len() {
        let cid = invariants[i];
        if (cid.index() as usize) < hir.clauses.len() {
            inv.push(lower_hir_clause(hir, cid, env));
        }
    }
    let dec_expr = match decreases {
        Option::Some(cid) => {
            if (cid.index() as usize) < hir.clauses.len() {
                Option::Some(lower_hir_clause(hir, cid, env).expr)
            } else {
                Option::None
            }
        }
        Option::None => Option::None,
    };
    HeadSpec {
        inv,
        framed: Vec::new(),
        decreases: dec_expr,
    }
}

// ---- Loop & Labelled-Block Elaboration Routines -----------------------------------------------------

/// Bounded mutual-recursion helper for `elaborate_loop`.
fn elaborate_loop_with_fuel(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    loops: &mut LoopStack,
    drops: &mut DropScopeStack,
    defers: &mut DeferStack,
    loop_id: HirLoopId,
    label: Option<Name>,
    invariants: &[HirClauseId],
    decreases: Option<HirClauseId>,
    body: HirExprId,
    span: SourceSpan,
    fuel: usize,
) -> (out: (CoreOpndX, LoopExitFacts)) with Diag + Alloc
    requires (body.index() as usize) < hir.exprs.len()
    ensures true
    decreases fuel
{
    if fuel == 0usize {
        return (
            Opnd::Lit(Val::Unit),
            LoopExitFacts {
                normal_exit_fact: Option::None,
                break_edges: Vec::new(),
            },
        );
    }
    let cut_label = loops.alloc_cut_label(label);
    let entry_env = snapshot_env(&builder.env);
    let head_ptys = entry_env.live_param_types();
    let head_param_count = u32::truncate(head_ptys.len());
    let entry_args = entry_env.live_edge_args();

    let unit_ty = builder.ty_builder.intern_shape(TyShape::Unit, false, Option::None);
    let mut exit_ptys: Vec<TyIx> = Vec::with_capacity(1usize + head_ptys.len());
    exit_ptys.push(unit_ty);
    for i in 0usize..head_ptys.len() {
        exit_ptys.push(head_ptys[i]);
    }

    let head_blk = builder.fresh_block(head_ptys, Option::Some(cut_label.clone()));
    let exit_blk = builder.fresh_block(exit_ptys, Option::None);

    // Seal entry edge into loop head `cut`.
    builder.seal_jump(head_blk, entry_args);

    // Switch into `head_blk`, bind loop-head parameters, and attach `HeadSpec`.
    builder.switch_to(head_blk);
    builder.env = snapshot_env(&entry_env);
    rebind_env_params_from(&mut builder.env, 0u32);

    let head_spec = build_head_spec(hir, invariants, decreases, &builder.env);
    let mut head_clauses: Vec<Clause> = Vec::with_capacity(head_spec.inv.len());
    for i in 0usize..head_spec.inv.len() {
        head_clauses.push(head_spec.inv[i].clone());
    }
    builder.set_head_spec(head_blk, head_spec);

    // Push lexical cleanup scope & active loop frame.
    let scope_depth = u32::truncate(drops.scopes.len());
    drops.push_scope(Option::Some(loop_id));
    defers.push_scope(Option::Some(loop_id));
    loops.frames.push(ActiveLoopFrame {
        loop_id,
        cut_label,
        head_blk: Option::Some(head_blk),
        exit_blk,
        result_ty: unit_ty,
        scope_depth,
        back_edges: Vec::new(),
        head_clauses,
    });

    // Elaborate loop body.
    let _ = emit_loop_body_expr(hir, builder, loops, drops, defers, body, span, fuel - 1usize);

    // Unwind body scope and seal implicit back edge to `head_blk` if body fell through.
    if !builder.drafts[builder.current.raw() as usize].is_sealed() {
        let plan = plan_exit_edge(drops, defers, ScopeExitKind::Continue(loop_id), scope_depth);
        let _ = emit_exit_cleanup_and_copy_out(hir, builder, &plan, Option::None);
        let back_args = builder.env.live_edge_args();
        let back_edge = Edge::new(head_blk.raw(), back_args.clone());
        let frame_idx = loops.frames.len() - 1usize;
        loops.frames.update(frame_idx, |f| {
            f.back_edges.push(back_edge);
        });
        builder.seal_jump(head_blk, back_args);
    }

    // Pop loop frame and cleanup scopes, then apply syntactic Boogie framing (`frame.tl`).
    let _ = drops.pop_scope();
    let _ = defers.pop_scope();
    let popped = loops.frames.pop();
    match popped {
        Option::Some(frame) => {
            let cands = loops.collect_frame_candidates(builder.contract.pre.as_slice());
            let frame_res = frame_loop_head(
                head_blk,
                head_param_count,
                frame.back_edges.as_slice(),
                cands.as_slice(),
            );
            apply_framed_clauses(builder, frame_res);
        }
        Option::None => {}
    }

    // Resume emission in `exit_blk` with `Opnd::Param(0)` carrying the loop result.
    builder.switch_to(exit_blk);
    builder.env = entry_env;
    rebind_env_params_from(&mut builder.env, 1u32);
    (
        Opnd::Param(0u32),
        LoopExitFacts {
            normal_exit_fact: Option::None,
            break_edges: Vec::new(),
        },
    )
}

/// Elaborates `'l: loop INV { BODY }` into a closed Core₀ `cut 'l` head block carrying `HeadSpec`
/// (written `inv`, syntactically framed `framed` clauses via `frame.tl`, and `decreases`),
/// returning `(exit_val, exit_facts)`.
pub fn elaborate_loop(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    loops: &mut LoopStack,
    drops: &mut DropScopeStack,
    defers: &mut DeferStack,
    loop_id: HirLoopId,
    label: Option<Name>,
    invariants: &[HirClauseId],
    decreases: Option<HirClauseId>,
    body: HirExprId,
    span: SourceSpan,
) -> (out: (CoreOpndX, LoopExitFacts)) with Diag + Alloc
    requires (body.index() as usize) < hir.exprs.len()
    ensures true
{
    let fuel = hir.exprs.len() + 64usize;
    elaborate_loop_with_fuel(
        hir, builder, loops, drops, defers, loop_id, label, invariants, decreases, body, span, fuel,
    )
}

/// Bounded mutual-recursion helper for `elaborate_while`.
fn elaborate_while_with_fuel(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    loops: &mut LoopStack,
    drops: &mut DropScopeStack,
    defers: &mut DeferStack,
    loop_id: HirLoopId,
    label: Option<Name>,
    cond: HirExprId,
    invariants: &[HirClauseId],
    decreases: Option<HirClauseId>,
    body: HirExprId,
    span: SourceSpan,
    fuel: usize,
) -> (out: (CoreOpndX, LoopExitFacts)) with Diag + Alloc
    requires (cond.index() as usize) < hir.exprs.len()
    requires (body.index() as usize) < hir.exprs.len()
    ensures out.1.normal_exit_fact.is_some()
    decreases fuel
{
    if fuel == 0usize {
        let cond_spec = lower_spec_expr(hir, cond, &builder.env);
        let mut not_args: Vec<CoreExpr> = Vec::with_capacity(1usize);
        not_args.push(cond_spec);
        let neg_cond = CoreExpr::Op(SpecOp::Not, not_args);
        return (
            Opnd::Lit(Val::Unit),
            LoopExitFacts {
                normal_exit_fact: Option::Some(neg_cond),
                break_edges: Vec::new(),
            },
        );
    }
    let cut_label = loops.alloc_cut_label(label);
    let entry_env = snapshot_env(&builder.env);
    let head_ptys = entry_env.live_param_types();
    let head_param_count = u32::truncate(head_ptys.len());
    let entry_args = entry_env.live_edge_args();

    let unit_ty = builder.ty_builder.intern_shape(TyShape::Unit, false, Option::None);
    let mut exit_ptys: Vec<TyIx> = Vec::with_capacity(1usize + head_ptys.len());
    exit_ptys.push(unit_ty);
    for i in 0usize..head_ptys.len() {
        exit_ptys.push(head_ptys[i]);
    }

    let head_blk = builder.fresh_block(head_ptys.clone(), Option::Some(cut_label.clone()));
    let body_blk = builder.fresh_block(head_ptys.clone(), Option::None);
    let normal_exit_trampoline = builder.fresh_block(head_ptys, Option::None);
    let exit_blk = builder.fresh_block(exit_ptys, Option::None);

    builder.seal_jump(head_blk, entry_args);

    builder.switch_to(head_blk);
    builder.env = snapshot_env(&entry_env);
    rebind_env_params_from(&mut builder.env, 0u32);

    // Lower invariants, decreases, and the negated exit fact `!cond`.
    let head_spec = build_head_spec(hir, invariants, decreases, &builder.env);
    let mut head_clauses: Vec<Clause> = Vec::with_capacity(head_spec.inv.len());
    for i in 0usize..head_spec.inv.len() {
        head_clauses.push(head_spec.inv[i].clone());
    }
    builder.set_head_spec(head_blk, head_spec);

    let cond_spec = lower_spec_expr(hir, cond, &builder.env);
    let mut not_args: Vec<CoreExpr> = Vec::with_capacity(1usize);
    not_args.push(cond_spec);
    let neg_cond = CoreExpr::Op(SpecOp::Not, not_args);

    let scope_depth = u32::truncate(drops.scopes.len());
    drops.push_scope(Option::Some(loop_id));
    defers.push_scope(Option::Some(loop_id));
    loops.frames.push(ActiveLoopFrame {
        loop_id,
        cut_label,
        head_blk: Option::Some(head_blk),
        exit_blk,
        result_ty: unit_ty,
        scope_depth,
        back_edges: Vec::new(),
        head_clauses,
    });

    // Evaluate short-circuiting condition (`&&` guards remain protected).
    emit_short_circuit_branch(
        hir, builder, loops, drops, defers, cond, body_blk, normal_exit_trampoline, span, fuel - 1usize,
    );

    // Normal exit trampoline jumps to `exit_blk` carrying `()`.
    builder.switch_to(normal_exit_trampoline);
    builder.env = snapshot_env(&entry_env);
    rebind_env_params_from(&mut builder.env, 0u32);
    let exit_live = builder.env.live_edge_args();
    let mut normal_exit_args: Vec<CoreOpndX> = Vec::with_capacity(1usize + exit_live.len());
    normal_exit_args.push(Opnd::Lit(Val::Unit));
    for i in 0usize..exit_live.len() {
        normal_exit_args.push(exit_live[i].clone());
    }
    builder.seal_jump(exit_blk, normal_exit_args);

    // Elaborate loop body inside `body_blk`.
    builder.switch_to(body_blk);
    builder.env = snapshot_env(&entry_env);
    rebind_env_params_from(&mut builder.env, 0u32);
    let _ = emit_loop_body_expr(hir, builder, loops, drops, defers, body, span, fuel - 1usize);

    if !builder.drafts[builder.current.raw() as usize].is_sealed() {
        let plan = plan_exit_edge(drops, defers, ScopeExitKind::Continue(loop_id), scope_depth);
        let _ = emit_exit_cleanup_and_copy_out(hir, builder, &plan, Option::None);
        let back_args = builder.env.live_edge_args();
        let back_edge = Edge::new(head_blk.raw(), back_args.clone());
        let frame_idx = loops.frames.len() - 1usize;
        loops.frames.update(frame_idx, |f| {
            f.back_edges.push(back_edge);
        });
        builder.seal_jump(head_blk, back_args);
    }

    let _ = drops.pop_scope();
    let _ = defers.pop_scope();
    let popped = loops.frames.pop();
    match popped {
        Option::Some(frame) => {
            let cands = loops.collect_frame_candidates(builder.contract.pre.as_slice());
            let frame_res = frame_loop_head(
                head_blk,
                head_param_count,
                frame.back_edges.as_slice(),
                cands.as_slice(),
            );
            apply_framed_clauses(builder, frame_res);
        }
        Option::None => {}
    }

    builder.switch_to(exit_blk);
    builder.env = entry_env;
    rebind_env_params_from(&mut builder.env, 1u32);
    (
        Opnd::Param(0u32),
        LoopExitFacts {
            normal_exit_fact: Option::Some(neg_cond),
            break_edges: Vec::new(),
        },
    )
}

/// Elaborates `'l: while cond INV { BODY }` into `'l: loop INV { if cond { BODY } else { break } }`,
/// preserving short-circuiting `&&` index guards and recording `!cond` on the
/// normal exit edge.
pub fn elaborate_while(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    loops: &mut LoopStack,
    drops: &mut DropScopeStack,
    defers: &mut DeferStack,
    loop_id: HirLoopId,
    label: Option<Name>,
    cond: HirExprId,
    invariants: &[HirClauseId],
    decreases: Option<HirClauseId>,
    body: HirExprId,
    span: SourceSpan,
) -> (out: (CoreOpndX, LoopExitFacts)) with Diag + Alloc
    requires (cond.index() as usize) < hir.exprs.len()
    requires (body.index() as usize) < hir.exprs.len()
    ensures out.1.normal_exit_fact.is_some()
{
    let fuel = hir.exprs.len() + 64usize;
    elaborate_while_with_fuel(
        hir, builder, loops, drops, defers, loop_id, label, cond, invariants, decreases, body, span, fuel,
    )
}

/// Bounded mutual-recursion helper for `elaborate_for`.
fn elaborate_for_with_fuel(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    loops: &mut LoopStack,
    drops: &mut DropScopeStack,
    defers: &mut DeferStack,
    loop_id: HirLoopId,
    label: Option<Name>,
    pat: HirPatId,
    iter_shape: ForIterShape,
    invariants: &[HirClauseId],
    decreases: Option<HirClauseId>,
    body: HirExprId,
    span: SourceSpan,
    fuel: usize,
) -> (out: (CoreOpndX, LoopExitFacts)) with Diag + Alloc
    requires (pat.index() as usize) < hir.pats.len()
    requires (body.index() as usize) < hir.exprs.len()
    ensures true
    decreases fuel
{
    if fuel == 0usize {
        return (
            Opnd::Lit(Val::Unit),
            LoopExitFacts {
                normal_exit_fact: Option::None,
                break_edges: Vec::new(),
            },
        );
    }
    let sub_fuel = fuel - 1usize;
    let cut_label = loops.alloc_cut_label(label);
    let outer_env = snapshot_env(&builder.env);
    let outer_ptys = outer_env.live_param_types();
    let unit_ty = builder.ty_builder.intern_shape(TyShape::Unit, false, Option::None);
    let word64_ty = builder.ty_builder.intern_shape(TyShape::Word(W::W64), false, Option::None);
    let bool_ty = builder.ty_builder.intern_shape(TyShape::Bool, false, Option::None);

    let simple_ident = pat_is_simple_ident(hir, pat);

    match iter_shape {
        ForIterShape::DirectExclusiveRange { lo, hi } if simple_ident => {
            // Cursor-position desugaring:
            // `let k0 = a; let end = max(k0, b); let mut k = k0;`
            let k0_val = emit_loop_body_expr(hir, builder, loops, drops, defers, lo, span, sub_fuel);
            let hi_val = emit_loop_body_expr(hir, builder, loops, drops, defers, hi, span, sub_fuel);

            // `end = select(k0 < b, b, k0)`
            let mut cmp_args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
            cmp_args.push(k0_val.clone());
            cmp_args.push(hi_val.clone());
            let mut cmp_tys: Vec<TyIx> = Vec::with_capacity(1usize);
            cmp_tys.push(bool_ty);
            let lt_outs = builder.emit_op(
                tag_structural_op(CoreOp::Cmp(CmpRel::Lt, Sg::U, W::W64)),
                cmp_args,
                cmp_tys,
                span,
            );
            let mut sel_args: Vec<CoreOpndX> = Vec::with_capacity(3usize);
            sel_args.push(lt_outs[0usize].clone());
            sel_args.push(hi_val);
            sel_args.push(k0_val.clone());
            let mut sel_tys: Vec<TyIx> = Vec::with_capacity(1usize);
            sel_tys.push(word64_ty);
            let end_outs = builder.emit_op(tag_structural_op(CoreOp::Select), sel_args, sel_tys, span);
            let end_val = end_outs[0usize].clone();

            // Loop head parameters: `[k, k0, end, outer_live..]`
            let mut head_ptys: Vec<TyIx> = Vec::with_capacity(3usize + outer_ptys.len());
            head_ptys.push(word64_ty);
            head_ptys.push(word64_ty);
            head_ptys.push(word64_ty);
            for i in 0usize..outer_ptys.len() {
                head_ptys.push(outer_ptys[i]);
            }
            let head_param_count = u32::truncate(head_ptys.len());

            let mut exit_ptys: Vec<TyIx> = Vec::with_capacity(1usize + outer_ptys.len());
            exit_ptys.push(unit_ty);
            for i in 0usize..outer_ptys.len() {
                exit_ptys.push(outer_ptys[i]);
            }

            let head_blk = builder.fresh_block(head_ptys.clone(), Option::Some(cut_label.clone()));
            let body_blk = builder.fresh_block(head_ptys, Option::None);
            let exit_blk = builder.fresh_block(exit_ptys, Option::None);

            // Seal entry edge into `head_blk` with `[k0, k0, end, outer_args..]`.
            let outer_args = builder.env.live_edge_args();
            let mut init_args: Vec<CoreOpndX> = Vec::with_capacity(3usize + outer_args.len());
            init_args.push(k0_val.clone());
            init_args.push(k0_val);
            init_args.push(end_val);
            for i in 0usize..outer_args.len() {
                init_args.push(outer_args[i].clone());
            }
            builder.seal_jump(head_blk, init_args);

            builder.switch_to(head_blk);
            builder.env = snapshot_env(&outer_env);
            rebind_env_params_from(&mut builder.env, 3u32);

            // Bind `i := k` (`Param(0)`) for lowering `INV[i := k]`.
            let mut inv_env = snapshot_env(&builder.env);
            match &hir.pat(pat).kind {
                HirPatKind::Binding { local, .. } => {
                    inv_env.bind(*local, Opnd::Param(0u32), word64_ty, false, false);
                }
                _ => {}
            }

            // Build `HeadSpec` with automatic `k0 <= k && k <= end` + user `INV[i := k]` + `decreases end - k`.
            let mut head_spec = build_head_spec(hir, invariants, decreases, &inv_env);
            let mut lo_le_k_args: Vec<CoreExpr> = Vec::with_capacity(2usize);
            lo_le_k_args.push(CoreExpr::Val(CoreOpnd::Param(1u32)));
            lo_le_k_args.push(CoreExpr::Val(CoreOpnd::Param(0u32)));
            let mut k_le_end_args: Vec<CoreExpr> = Vec::with_capacity(2usize);
            k_le_end_args.push(CoreExpr::Val(CoreOpnd::Param(0u32)));
            k_le_end_args.push(CoreExpr::Val(CoreOpnd::Param(2u32)));
            let mut bounds_args: Vec<CoreExpr> = Vec::with_capacity(2usize);
            bounds_args.push(CoreExpr::Op(SpecOp::Le, lo_le_k_args));
            bounds_args.push(CoreExpr::Op(SpecOp::Le, k_le_end_args));
            head_spec.inv.insert(0usize, Clause {
                name: Option::None,
                span: spec_span_of(span),
                expr: CoreExpr::Op(SpecOp::And, bounds_args),
            });
            if head_spec.decreases.is_none() {
                let mut dec_args: Vec<CoreExpr> = Vec::with_capacity(2usize);
                dec_args.push(CoreExpr::Val(CoreOpnd::Param(2u32)));
                dec_args.push(CoreExpr::Val(CoreOpnd::Param(0u32)));
                head_spec.decreases = Option::Some(CoreExpr::Op(SpecOp::IntSub, dec_args));
            }
            let mut head_clauses: Vec<Clause> = Vec::with_capacity(head_spec.inv.len());
            for i in 0usize..head_spec.inv.len() {
                head_clauses.push(head_spec.inv[i].clone());
            }
            builder.set_head_spec(head_blk, head_spec);

            // Exit fact `k == end` (`i == max(a, b)`).
            let mut eq_args: Vec<CoreExpr> = Vec::with_capacity(2usize);
            eq_args.push(CoreExpr::Val(CoreOpnd::Param(0u32)));
            eq_args.push(CoreExpr::Val(CoreOpnd::Param(2u32)));
            let exit_fact = CoreExpr::Op(SpecOp::Eq, eq_args);

            // Test `k < end` (`Param(0) < Param(2)`).
            let mut head_cmp_args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
            head_cmp_args.push(Opnd::Param(0u32));
            head_cmp_args.push(Opnd::Param(2u32));
            let mut head_cmp_tys: Vec<TyIx> = Vec::with_capacity(1usize);
            head_cmp_tys.push(bool_ty);
            let cond_outs = builder.emit_op(
                tag_structural_op(CoreOp::Cmp(CmpRel::Lt, Sg::U, W::W64)),
                head_cmp_args,
                head_cmp_tys,
                span,
            );

            let head_live = builder.env.live_edge_args();
            let mut body_edge_args: Vec<CoreOpndX> = Vec::with_capacity(3usize + head_live.len());
            body_edge_args.push(Opnd::Param(0u32));
            body_edge_args.push(Opnd::Param(1u32));
            body_edge_args.push(Opnd::Param(2u32));
            for i in 0usize..head_live.len() {
                body_edge_args.push(head_live[i].clone());
            }
            let mut exit_edge_args: Vec<CoreOpndX> = Vec::with_capacity(1usize + head_live.len());
            exit_edge_args.push(Opnd::Lit(Val::Unit));
            for i in 0usize..head_live.len() {
                exit_edge_args.push(head_live[i].clone());
            }
            builder.seal_branch(
                cond_outs[0usize].clone(),
                Edge::new(body_blk.raw(), body_edge_args),
                Edge::new(exit_blk.raw(), exit_edge_args),
            );

            // Push loop scope and elaborate body (`let i = k; k += 1; BODY`).
            let scope_depth = u32::truncate(drops.scopes.len());
            drops.push_scope(Option::Some(loop_id));
            defers.push_scope(Option::Some(loop_id));
            loops.frames.push(ActiveLoopFrame {
                loop_id,
                cut_label,
                head_blk: Option::Some(head_blk),
                exit_blk,
                result_ty: unit_ty,
                scope_depth,
                back_edges: Vec::new(),
                head_clauses,
            });

            builder.switch_to(body_blk);
            builder.env = snapshot_env(&outer_env);
            rebind_env_params_from(&mut builder.env, 3u32);
            // Bind `let i = k;`
            emit_irrefutable_pat(hir, builder, pat, Opnd::Param(0u32), word64_ty);
            // Compute `k_next = k + 1`
            let mut inc_args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
            inc_args.push(Opnd::Param(0u32));
            inc_args.push(Opnd::Lit(Val::Word(W::W64, 1u64)));
            let mut inc_tys: Vec<TyIx> = Vec::with_capacity(1usize);
            inc_tys.push(word64_ty);
            let k_next_outs = builder.emit_op(
                tag_structural_op(CoreOp::Chk(Bin::Add, Sg::U, W::W64)),
                inc_args,
                inc_tys,
                span,
            );
            let k_next = k_next_outs[0usize].clone();

            let _ = emit_loop_body_expr(hir, builder, loops, drops, defers, body, span, sub_fuel);

            if !builder.drafts[builder.current.raw() as usize].is_sealed() {
                let plan = plan_exit_edge(drops, defers, ScopeExitKind::Continue(loop_id), scope_depth);
                let _ = emit_exit_cleanup_and_copy_out(hir, builder, &plan, Option::None);
                // Thread `[k_next, k0 (Param(1)), end (Param(2)), outer_live..]` back to `head_blk`.
                let mut back_args: Vec<CoreOpndX> = Vec::with_capacity(3usize + outer_env.slots.len());
                back_args.push(k_next);
                back_args.push(Opnd::Param(1u32));
                back_args.push(Opnd::Param(2u32));
                for i in 0usize..outer_env.slots.len() {
                    if !outer_env.slots[i].consumed {
                        let lid = outer_env.slots[i].hir_local;
                        match builder.env.lookup(lid) {
                            Option::Some(s) => back_args.push(s.opnd.clone()),
                            Option::None => back_args.push(Opnd::Param(3u32 + u32::truncate(i))),
                        }
                    }
                }
                let back_edge = Edge::new(head_blk.raw(), back_args.clone());
                let frame_idx = loops.frames.len() - 1usize;
                loops.frames.update(frame_idx, |f| {
                    f.back_edges.push(back_edge);
                });
                builder.seal_jump(head_blk, back_args);
            }

            let _ = drops.pop_scope();
            let _ = defers.pop_scope();
            let popped = loops.frames.pop();
            match popped {
                Option::Some(frame) => {
                    let cands = loops.collect_frame_candidates(builder.contract.pre.as_slice());
                    let frame_res = frame_loop_head(
                        head_blk,
                        head_param_count,
                        frame.back_edges.as_slice(),
                        cands.as_slice(),
                    );
                    apply_framed_clauses(builder, frame_res);
                }
                Option::None => {}
            }

            // Strictly scope cursor `i` and `k` to the loop: restore `outer_env` on `exit_blk`.
            builder.switch_to(exit_blk);
            builder.env = outer_env;
            rebind_env_params_from(&mut builder.env, 1u32);
            (
                Opnd::Param(0u32),
                LoopExitFacts {
                    normal_exit_fact: Option::Some(exit_fact),
                    break_edges: Vec::new(),
                },
            )
        }
        other_shape => {
            // General / named iterator desugaring (`for P in [it:] e INV { BODY }`):
            // `it` is strictly scoped to the loop head + body ghost code and never leaks post-loop.
            let iter_init_opnd = match other_shape {
                ForIterShape::NamedIterator { iter_name: _, iter_expr } => {
                    emit_loop_body_expr(hir, builder, loops, drops, defers, iter_expr, span, sub_fuel)
                }
                ForIterShape::GeneralIterator { iter_expr } => {
                    emit_loop_body_expr(hir, builder, loops, drops, defers, iter_expr, span, sub_fuel)
                }
                ForIterShape::DirectExclusiveRange { lo, hi: _ } => {
                    emit_loop_body_expr(hir, builder, loops, drops, defers, lo, span, sub_fuel)
                }
                ForIterShape::InclusiveRange => Opnd::Lit(Val::Unit),
            };

            // Head block parameters: `[it_slot, outer_live..]`
            let iter_ty = word64_ty;
            let mut head_ptys: Vec<TyIx> = Vec::with_capacity(1usize + outer_ptys.len());
            head_ptys.push(iter_ty);
            for i in 0usize..outer_ptys.len() {
                head_ptys.push(outer_ptys[i]);
            }
            let head_param_count = u32::truncate(head_ptys.len());

            let mut exit_ptys: Vec<TyIx> = Vec::with_capacity(1usize + outer_ptys.len());
            exit_ptys.push(unit_ty);
            for i in 0usize..outer_ptys.len() {
                exit_ptys.push(outer_ptys[i]);
            }

            let head_blk = builder.fresh_block(head_ptys.clone(), Option::Some(cut_label.clone()));
            let some_blk = builder.fresh_block(head_ptys, Option::None);
            let exit_blk = builder.fresh_block(exit_ptys, Option::None);

            let outer_args = builder.env.live_edge_args();
            let mut init_args: Vec<CoreOpndX> = Vec::with_capacity(1usize + outer_args.len());
            init_args.push(iter_init_opnd);
            for i in 0usize..outer_args.len() {
                init_args.push(outer_args[i].clone());
            }
            builder.seal_jump(head_blk, init_args);

            builder.switch_to(head_blk);
            builder.env = snapshot_env(&outer_env);
            rebind_env_params_from(&mut builder.env, 1u32);

            // Attach `HeadSpec` with automatic decrease `it.remaining().len()` proxy on `Param(0)` when omitted.
            let mut head_spec = build_head_spec(hir, invariants, decreases, &builder.env);
            if head_spec.decreases.is_none() {
                head_spec.decreases = Option::Some(CoreExpr::Val(CoreOpnd::Param(0u32)));
            }
            let mut head_clauses: Vec<Clause> = Vec::with_capacity(head_spec.inv.len());
            for i in 0usize..head_spec.inv.len() {
                head_clauses.push(head_spec.inv[i].clone());
            }
            builder.set_head_spec(head_blk, head_spec);

            // Inspect `Option` discriminant of `it.next()` (`tag != 0` => `Some(P)`, else `None` => break).
            let mut tag_args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
            tag_args.push(Opnd::Param(0u32));
            let mut tag_tys: Vec<TyIx> = Vec::with_capacity(1usize);
            tag_tys.push(word64_ty);
            let tag_outs = builder.emit_op(tag_structural_op(CoreOp::Tag), tag_args, tag_tys, span);

            let mut cmp_args: Vec<CoreOpndX> = Vec::with_capacity(2usize);
            cmp_args.push(tag_outs[0usize].clone());
            cmp_args.push(Opnd::Lit(Val::Word(W::W64, 0u64)));
            let mut cmp_tys: Vec<TyIx> = Vec::with_capacity(1usize);
            cmp_tys.push(bool_ty);
            let has_elem = builder.emit_op(
                tag_structural_op(CoreOp::Cmp(CmpRel::Ne, Sg::U, W::W64)),
                cmp_args,
                cmp_tys,
                span,
            );

            let head_live = builder.env.live_edge_args();
            let mut some_edge_args: Vec<CoreOpndX> = Vec::with_capacity(1usize + head_live.len());
            some_edge_args.push(Opnd::Param(0u32));
            for i in 0usize..head_live.len() {
                some_edge_args.push(head_live[i].clone());
            }
            let mut exit_edge_args: Vec<CoreOpndX> = Vec::with_capacity(1usize + head_live.len());
            exit_edge_args.push(Opnd::Lit(Val::Unit));
            for i in 0usize..head_live.len() {
                exit_edge_args.push(head_live[i].clone());
            }
            builder.seal_branch(
                has_elem[0usize].clone(),
                Edge::new(some_blk.raw(), some_edge_args),
                Edge::new(exit_blk.raw(), exit_edge_args),
            );

            let scope_depth = u32::truncate(drops.scopes.len());
            drops.push_scope(Option::Some(loop_id));
            defers.push_scope(Option::Some(loop_id));
            loops.frames.push(ActiveLoopFrame {
                loop_id,
                cut_label,
                head_blk: Option::Some(head_blk),
                exit_blk,
                result_ty: unit_ty,
                scope_depth,
                back_edges: Vec::new(),
                head_clauses,
            });

            builder.switch_to(some_blk);
            builder.env = snapshot_env(&outer_env);
            rebind_env_params_from(&mut builder.env, 1u32);

            // Extract `Some(elem)` payload and bind pattern `pat`.
            let mut elem_args: Vec<CoreOpndX> = Vec::with_capacity(1usize);
            elem_args.push(Opnd::Param(0u32));
            let mut elem_tys: Vec<TyIx> = Vec::with_capacity(1usize);
            elem_tys.push(word64_ty);
            let elem_outs = builder.emit_op(tag_structural_op(CoreOp::Get(0u32)), elem_args, elem_tys, span);
            emit_irrefutable_pat(hir, builder, pat, elem_outs[0usize].clone(), word64_ty);

            let _ = emit_loop_body_expr(hir, builder, loops, drops, defers, body, span, sub_fuel);

            if !builder.drafts[builder.current.raw() as usize].is_sealed() {
                let plan = plan_exit_edge(drops, defers, ScopeExitKind::Continue(loop_id), scope_depth);
                let _ = emit_exit_cleanup_and_copy_out(hir, builder, &plan, Option::None);
                let mut back_args: Vec<CoreOpndX> = Vec::with_capacity(1usize + outer_env.slots.len());
                back_args.push(Opnd::Param(0u32));
                for i in 0usize..outer_env.slots.len() {
                    if !outer_env.slots[i].consumed {
                        let lid = outer_env.slots[i].hir_local;
                        match builder.env.lookup(lid) {
                            Option::Some(s) => back_args.push(s.opnd.clone()),
                            Option::None => back_args.push(Opnd::Param(1u32 + u32::truncate(i))),
                        }
                    }
                }
                let back_edge = Edge::new(head_blk.raw(), back_args.clone());
                let frame_idx = loops.frames.len() - 1usize;
                loops.frames.update(frame_idx, |f| {
                    f.back_edges.push(back_edge);
                });
                builder.seal_jump(head_blk, back_args);
            }

            let _ = drops.pop_scope();
            let _ = defers.pop_scope();
            let popped = loops.frames.pop();
            match popped {
                Option::Some(frame) => {
                    let cands = loops.collect_frame_candidates(builder.contract.pre.as_slice());
                    let frame_res = frame_loop_head(
                        head_blk,
                        head_param_count,
                        frame.back_edges.as_slice(),
                        cands.as_slice(),
                    );
                    apply_framed_clauses(builder, frame_res);
                }
                Option::None => {}
            }

            // Strictly scope `it` and pattern bindings to the loop: restore `outer_env` on `exit_blk`.
            builder.switch_to(exit_blk);
            builder.env = outer_env;
            rebind_env_params_from(&mut builder.env, 1u32);
            (
                Opnd::Param(0u32),
                LoopExitFacts {
                    normal_exit_fact: Option::None,
                    break_edges: Vec::new(),
                },
            )
        }
    }
}

/// Elaborates `'l: for pat in [it:] iter_expr INV { BODY }`:
/// - Direct exclusive `for i in a..b`: cursor-position desugaring (`k0 = a`, `end = max(k0, b)`,
///   `k0 <= k && k <= end`, `INV[i := k]`, exit fact `k == end`).
/// - Named or general iterator `for P in it: e`: `IntoIter::into_iter(e)` + `loop` over `it.next()`,
///   scoping `it` strictly to the loop and attaching `it.remaining().len()` as automatic decrease.
pub fn elaborate_for(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    loops: &mut LoopStack,
    drops: &mut DropScopeStack,
    defers: &mut DeferStack,
    loop_id: HirLoopId,
    label: Option<Name>,
    pat: HirPatId,
    iter_shape: ForIterShape,
    invariants: &[HirClauseId],
    decreases: Option<HirClauseId>,
    body: HirExprId,
    span: SourceSpan,
) -> (out: (CoreOpndX, LoopExitFacts)) with Diag + Alloc
    requires (pat.index() as usize) < hir.pats.len()
    requires (body.index() as usize) < hir.exprs.len()
    ensures true
{
    let fuel = hir.exprs.len() + 64usize;
    elaborate_for_with_fuel(
        hir, builder, loops, drops, defers, loop_id, label, pat, iter_shape, invariants, decreases, body, span, fuel,
    )
}

/// Elaborates `break ['l] [val]` by unwinding all inner scopes down to the target loop or
/// labelled block via `drops.tl` + `defer.tl` and sealing a `Term::Jump` to `target.exit_blk`.
pub fn elaborate_break(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    loops: &mut LoopStack,
    drops: &DropScopeStack,
    defers: &DeferStack,
    target: Option<HirLoopId>,
    value: Option<HirExprId>,
    ev_ptr: Option<CoreOpndX>,
    span: SourceSpan,
) with Diag + Alloc
    ensures true
{
    let (target_loop_id, exit_blk, stop_depth) = match loops.find_target(target, false) {
        Option::Some(f) => (f.loop_id, f.exit_blk, f.scope_depth),
        Option::None => {
            report_loop_diag("invalid-break", "`break` outside of any enclosing loop or labelled block", span);
            builder.seal_trap(TrapKind::Unreachable);
            return;
        }
    };
    let break_val = match value {
        Option::Some(v_id) => match hir.get_expr(v_id) {
            Option::Some(ve) => match &ve.kind {
                HirExprKind::LitBool(b) => Opnd::Lit(Val::Bool(*b)),
                HirExprKind::LitInt { value: iv, .. } => Opnd::Lit(Val::Word(W::W64, iv.cast_unsigned())),
                HirExprKind::LitChar(c) => Opnd::Lit(Val::Word(W::W32, (*c as u32) as u64)),
                HirExprKind::Local(lid) => match builder.env.lookup(*lid) {
                    Option::Some(s) => s.opnd.clone(),
                    Option::None => Opnd::Lit(Val::Unit),
                },
                _ => Opnd::Lit(Val::Unit),
            },
            Option::None => Opnd::Lit(Val::Unit),
        },
        Option::None => Opnd::Lit(Val::Unit),
    };
    let plan = plan_exit_edge(drops, defers, ScopeExitKind::Break(target_loop_id), stop_depth);
    let _ = emit_exit_cleanup_and_copy_out(hir, builder, &plan, ev_ptr);
    let live_args = builder.env.live_edge_args();
    let mut edge_args: Vec<CoreOpndX> = Vec::with_capacity(1usize + live_args.len());
    edge_args.push(break_val);
    for i in 0usize..live_args.len() {
        edge_args.push(live_args[i].clone());
    }
    builder.seal_jump(exit_blk, edge_args);
}

/// Elaborates `continue ['l]` by unwinding inner scopes down to the target loop body boundary,
/// recording the back edge in `target.back_edges` (for syntactic framing), and sealing a
/// `Term::Jump` to `target.head_blk`.
pub fn elaborate_continue(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    loops: &mut LoopStack,
    drops: &DropScopeStack,
    defers: &DeferStack,
    target: Option<HirLoopId>,
    ev_ptr: Option<CoreOpndX>,
    span: SourceSpan,
) with Diag + Alloc
    ensures true
{
    let frame_idx = match find_target_index(loops, target, true) {
        Option::Some(idx) => idx,
        Option::None => {
            report_loop_diag("invalid-continue", "`continue` outside of any enclosing loop", span);
            builder.seal_trap(TrapKind::Unreachable);
            return;
        }
    };
    let target_loop_id = loops.frames[frame_idx].loop_id;
    let stop_depth = loops.frames[frame_idx].scope_depth;
    let head_blk = match loops.frames[frame_idx].head_blk {
        Option::Some(hb) => hb,
        Option::None => {
            report_loop_diag("invalid-continue", "`continue` cannot target a non-loop labelled block", span);
            builder.seal_trap(TrapKind::Unreachable);
            return;
        }
    };
    let plan = plan_exit_edge(drops, defers, ScopeExitKind::Continue(target_loop_id), stop_depth);
    let _ = emit_exit_cleanup_and_copy_out(hir, builder, &plan, ev_ptr);
    let back_args = builder.env.live_edge_args();
    let back_edge = Edge::new(head_blk.raw(), back_args.clone());
    loops.frames.update(frame_idx, |f| {
        f.back_edges.push(back_edge);
    });
    builder.seal_jump(head_blk, back_args);
}

/// Elaborates a labelled block `'l: { .. break 'l v .. }` as a Core₀ join block.
pub fn elaborate_labelled_block(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    loops: &mut LoopStack,
    drops: &mut DropScopeStack,
    defers: &mut DeferStack,
    block_id: HirLoopId,
    label: Name,
    body: HirExprId,
    result_ty: TyIx,
    span: SourceSpan,
) -> (val: CoreOpndX) with Diag + Alloc
    requires (body.index() as usize) < hir.exprs.len()
    ensures true
{
    let cut_label = loops.alloc_cut_label(Option::Some(label));
    let entry_env = snapshot_env(&builder.env);
    let live_ptys = entry_env.live_param_types();
    let mut exit_ptys: Vec<TyIx> = Vec::with_capacity(1usize + live_ptys.len());
    exit_ptys.push(result_ty);
    for i in 0usize..live_ptys.len() {
        exit_ptys.push(live_ptys[i]);
    }
    let exit_blk = builder.fresh_block(exit_ptys, Option::None);

    let scope_depth = u32::truncate(drops.scopes.len());
    drops.push_scope(Option::Some(block_id));
    defers.push_scope(Option::Some(block_id));
    loops.frames.push(ActiveLoopFrame {
        loop_id: block_id,
        cut_label,
        head_blk: Option::None,
        exit_blk,
        result_ty,
        scope_depth,
        back_edges: Vec::new(),
        head_clauses: Vec::new(),
    });

    let fuel = hir.exprs.len() + 64usize;
    let body_val = emit_loop_body_expr(hir, builder, loops, drops, defers, body, span, fuel);

    if !builder.drafts[builder.current.raw() as usize].is_sealed() {
        let plan = plan_exit_edge(drops, defers, ScopeExitKind::NormalFallthrough, scope_depth);
        let _ = emit_exit_cleanup_and_copy_out(hir, builder, &plan, Option::None);
        let live_args = builder.env.live_edge_args();
        let mut edge_args: Vec<CoreOpndX> = Vec::with_capacity(1usize + live_args.len());
        edge_args.push(body_val);
        for i in 0usize..live_args.len() {
            edge_args.push(live_args[i].clone());
        }
        builder.seal_jump(exit_blk, edge_args);
    }

    let _ = drops.pop_scope();
    let _ = defers.pop_scope();
    let _ = loops.frames.pop();

    builder.switch_to(exit_blk);
    builder.env = entry_env;
    rebind_env_params_from(&mut builder.env, 1u32);
    Opnd::Param(0u32)
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// Inclusive ranges `..=`, named iterators `it: e`, and general iterators (such as `.rev()` or
/// range variables) NEVER receive the `for i in a..b` cursor-position rule.
pub law only_direct_exclusive_range_qualifies_for_position_rule(
    lo: HirExprId,
    hi: HirExprId,
    iter_name: Name,
    e: HirExprId,
)
    ensures range_for_qualifies_spec(ForIterShape::DirectExclusiveRange { lo, hi }, true)
        && !range_for_qualifies_spec(ForIterShape::DirectExclusiveRange { lo, hi }, false)
        && !range_for_qualifies_spec(ForIterShape::InclusiveRange, true)
        && !range_for_qualifies_spec(ForIterShape::NamedIterator { iter_name, iter_expr: e }, true)
        && !range_for_qualifies_spec(ForIterShape::GeneralIterator { iter_expr: e }, true)
    by crush([range_for_qualifies_spec]);

/// A named `for`-loop iterator `it` is strictly scoped to loop `invariant` clauses and body ghost
/// code, and is never visible in exec body code or after the loop closes.
#[simp]
pub law named_iter_strictly_scoped_to_loop_ghost()
    ensures named_iter_in_scope_spec(ForIterRefSite::LoopInvariant)
        && named_iter_in_scope_spec(ForIterRefSite::LoopBodyGhost)
        && !named_iter_in_scope_spec(ForIterRefSite::LoopBodyExec)
        && !named_iter_in_scope_spec(ForIterRefSite::PostLoop)
    by crush([named_iter_in_scope_spec]);
