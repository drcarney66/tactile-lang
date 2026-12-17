//! Syntactic Boogie loop-head framing (`compiler/elab/frame.tl`).
//!
//! Implements:
//! - At each loop-head `cut` block `head_blk`, the elaborator collects candidate clauses strictly
//!   from:
//!   1. the enclosing function's `requires` clauses (`Contract.pre`), and
//!   2. every enclosing loop head's written `invariant` and already-`framed` clauses.
//! - Path conditions and earlier in-body `assert`s are NEVER framed automatically:
//!  they reach a loop body only through an explicit written `invariant`.
//! - A head parameter `Param(k)` is **unchanged** iff every back edge targeting `head_blk` passes
//!   `Opnd::Param(k)` identically in position `k` (a `&mut` parameter passed to a call or assigned
//!   in the loop produces a fresh `Opnd::Res(_)` on the back edge, so it is syntactically NOT
//!   unchanged).
//! - A candidate clause is added to `HeadSpec.framed` iff every head parameter slot it mentions
//!   is unchanged across all back edges.
//! - Framed clauses are printed as `frame <expr>` in `tlc show --core` and `// frame` `requires`
//!   in `tlc show --model`, and their trivial `P ==> P` back-edge proof obligations are omitted.

use crate::core_build::{BlockId, CoreFunBuilder, CoreOpndX, ensure_tree_sorted};
use ir::dialect::{BitSet, CoreDX, Tree};
use ir::fun::{Clause, CoreExpr, CoreOpnd, Edge, HeadSpec, Opnd};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, usize};
use lang::option::Option;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use tactics_api::attrs::simp;

// ---- Pure Syntactic Framing Specifications ----------------------------------------------------------

/// Origin of a candidate clause considered for loop-head framing.
/// Only `FnRequires` and `EnclosingHead` are eligible; `PathCondition` and `BodyAssert` are
/// explicitly excluded so what a loop head assumes stays a short, readable fixed list.
pub enum FrameSource {
    /// Precondition clause from the enclosing function's `requires` list.
    FnRequires,
    /// Written `invariant` or already-`framed` clause from an enclosing loop head.
    EnclosingHead(BlockId),
    /// Branch/guard path condition (NEVER framed automatically).
    PathCondition,
    /// Earlier inline `assert` statement (NEVER framed automatically).
    BodyAssert,
}

impl Copy for FrameSource {
    open(pub) fn copy(&self) -> (r: FrameSource)
        ensures r == *self
    {
        match self {
            FrameSource::FnRequires => FrameSource::FnRequires,
            FrameSource::EnclosingHead(b) => FrameSource::EnclosingHead(*b),
            FrameSource::PathCondition => FrameSource::PathCondition,
            FrameSource::BodyAssert => FrameSource::BodyAssert,
        }
    }
}

impl Clone for FrameSource {
    open(pub) fn clone(&self) -> (c: FrameSource)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for FrameSource {
    open(pub) fn eq(&self, other: &FrameSource) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (FrameSource::FnRequires, FrameSource::FnRequires)
            | (FrameSource::PathCondition, FrameSource::PathCondition)
            | (FrameSource::BodyAssert, FrameSource::BodyAssert) => true,
            (FrameSource::EnclosingHead(a), FrameSource::EnclosingHead(b)) => *a == *b,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([FrameSource::eq]);
}

/// Normative eligibility predicate: only `FnRequires` and `EnclosingHead` may be framed
/// (path conditions and in-body `assert`s are excluded).
pub open(pub) ghost fn frame_source_eligible_spec(src: FrameSource) -> bool {
    match src {
        FrameSource::FnRequires | FrameSource::EnclosingHead(_) => true,
        FrameSource::PathCondition | FrameSource::BodyAssert => false,
    }
}

/// Normative syntactic unchanged-parameter predicate:
/// head parameter `k` is unchanged across `back_edges` iff every back edge passes
/// `Opnd::Param(k)` in slot `k`.
pub open(pub) ghost fn param_unchanged_on_back_edges_spec(
    k: u32,
    back_edges: Seq<Edge<CoreDX>>,
) -> Prop {
    forall e: Nat {
        e < back_edges.len() ==> (
            (k as Nat) < back_edges.index_at(e).args.view().len()
                && back_edges.index_at(e).args.view().index_at(k as Nat) == ir::fun::Opnd::Param(k)
        )
    }
}

/// Ghost helper: whether every `CoreExpr` in `args` references only head parameters satisfying
/// `unchanged` (constructive `bool` recursion, zero `Classical.choice`).
pub open(pub) ghost fn core_expr_list_uses_only_unchanged_spec(
    args: Seq<CoreExpr>,
    unchanged: ghost fn(u32) -> bool,
) -> bool
    decreases args
{
    if args.len() == 0 {
        true
    } else {
        core_expr_uses_only_unchanged_spec(args.index_at(0), unchanged)
            && core_expr_list_uses_only_unchanged_spec(args.subrange(1, args.len()), unchanged)
    }
}

/// Normative syntactic clause-reference predicate: whether every `CoreOpnd::Param(k)` referenced
/// in `expr` satisfies `unchanged(k)` (with zero `CoreOpnd::Res(_)` references, since a loop-head
/// clause may name only head parameters, `Old`, and literals).
pub open(pub) ghost fn core_expr_uses_only_unchanged_spec(
    expr: CoreExpr,
    unchanged: ghost fn(u32) -> bool,
) -> bool
    decreases expr
{
    match expr {
        CoreExpr::Val(CoreOpnd::Param(k)) => unchanged(k),
        CoreExpr::Val(CoreOpnd::Res(_)) => false,
        CoreExpr::Val(CoreOpnd::Lit(_)) => true,
        CoreExpr::Old(_) | CoreExpr::Result(_) => true,
        CoreExpr::Op(_, args) | CoreExpr::Call(_, args) => {
            core_expr_list_uses_only_unchanged_spec(args.view(), unchanged)
        }
    }
}

/// Normative framing admission predicate: candidate `(src, clause)` enters `HeadSpec.framed` iff
/// `src` is eligible (`FnRequires` or `EnclosingHead`) and every head parameter referenced by
/// `clause.expr` is syntactically unchanged on every back edge.
pub open(pub) ghost fn clause_is_frameable_spec(
    src: FrameSource,
    clause: Clause,
    unchanged: ghost fn(u32) -> bool,
) -> bool {
    frame_source_eligible_spec(src)
        && core_expr_uses_only_unchanged_spec(clause.expr, unchanged)
}

// ---- Candidate Records & Framing Computation --------------------------------------------------------

/// Candidate clause fed into loop-head framing analysis.
pub struct FrameCandidate {
    /// Provenance of the clause (`FnRequires` or `EnclosingHead`).
    pub source: FrameSource,
    /// Clause already re-indexed to target loop-head parameter indices (`CoreOpnd::Param(k)`).
    pub clause: Clause,
}

impl Drop for FrameCandidate {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FrameCandidate { source: _, clause } = self;
        let _ = clause;
    }
}

/// Result of syntactic Boogie framing for one loop-head `cut` block.
pub struct FrameResult {
    /// Loop-head `cut` block ID.
    pub head_blk: BlockId,
    /// Bitset of head parameter indices `k` passed unchanged (`Opnd::Param(k)`) on every back edge.
    pub unchanged_params: BitSet,
    /// Clauses admitted into `HeadSpec.framed` (printed as `frame` in `tlc show --core`).
    pub framed_clauses: Vec<Clause>,
}

impl Drop for FrameResult {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FrameResult { head_blk: _, unchanged_params, framed_clauses } = self;
        let _ = (unchanged_params, framed_clauses);
    }
}

/// Executable mirror of `frame_source_eligible_spec`.
fn frame_source_eligible(src: FrameSource) -> (eligible: bool)
    ensures eligible == frame_source_eligible_spec(src)
{
    match src {
        FrameSource::FnRequires | FrameSource::EnclosingHead(_) => true,
        FrameSource::PathCondition | FrameSource::BodyAssert => false,
    }
}

/// Computes the packed `BitSet` of head parameters `0..param_count` that every edge in
/// `back_edges` passes identically as `Opnd::Param(k)`.
pub fn compute_unchanged_params(
    param_count: u32,
    back_edges: &[Edge<CoreDX>],
) -> (unchanged: BitSet) with Alloc
    ensures forall k: u32 {
        k < param_count ==> (
            unchanged.test(k) <==> param_unchanged_on_back_edges_spec(k, back_edges.view())
        )
    }
{
    let mut unchanged = BitSet::empty();
    let mut k: u32 = 0u32;
    while k < param_count
        invariant k <= param_count
        invariant forall j: u32 {
            j < k ==> (
                unchanged.test(j) <==> param_unchanged_on_back_edges_spec(j, back_edges.view())
            )
        }
        decreases param_count - k
    {
        let k_usize = k as usize;
        let expected: CoreOpndX = Opnd::Param(k);
        let mut all_unchanged = true;
        for e in 0usize..back_edges.len()
            invariant all_unchanged <==> forall i: Nat {
                i < (e as Nat) ==> (
                    (k as Nat) < back_edges.view().index_at(i).args.view().len()
                        && back_edges.view().index_at(i).args.view().index_at(k as Nat) == Opnd::Param(k)
                )
            }
        {
            if k_usize >= back_edges[e].args.len() || back_edges[e].args[k_usize] != expected {
                all_unchanged = false;
                break;
            }
        }
        if all_unchanged {
            unchanged.set(k);
        }
        k += 1u32;
    }
    unchanged
}

/// Tests whether `expr` mentions only `CoreOpnd::Param(k)` slots marked set in `unchanged`
/// (and no `CoreOpnd::Res` slots).
pub fn expr_only_uses_unchanged(
    expr: &CoreExpr,
    unchanged: &BitSet,
) -> (ok: bool)
    ensures ok == core_expr_uses_only_unchanged_spec(*expr, |k: u32| unchanged.test(k))
    decreases expr
{
    match expr {
        CoreExpr::Val(CoreOpnd::Param(k)) => unchanged.test(*k),
        CoreExpr::Val(CoreOpnd::Res(_)) => false,
        CoreExpr::Val(CoreOpnd::Lit(_)) => true,
        CoreExpr::Old(_) | CoreExpr::Result(_) => true,
        CoreExpr::Op(_, args) | CoreExpr::Call(_, args) => {
            for i in 0usize..args.len() {
                if !expr_only_uses_unchanged(&args[i], unchanged) {
                    return false;
                }
            }
            true
        }
    }
}

/// Filters `candidates` against `back_edges` for `head_blk`, returning the exact `FrameResult`
/// whose `framed_clauses` populate `HeadSpec.framed`.
pub fn frame_loop_head(
    head_blk: BlockId,
    param_count: u32,
    back_edges: &[Edge<CoreDX>],
    candidates: &[FrameCandidate],
) -> (res: FrameResult) with Alloc
    ensures res.head_blk == head_blk
        && res.framed_clauses.len() <= candidates.len()
{
    let unchanged_params = compute_unchanged_params(param_count, back_edges);
    let mut framed_clauses: Vec<Clause> = Vec::new();
    for i in 0usize..candidates.len()
        invariant framed_clauses.len() <= i
    {
        if frame_source_eligible(candidates[i].source)
            && expr_only_uses_unchanged(&candidates[i].clause.expr, &unchanged_params)
        {
            framed_clauses.push(candidates[i].clause.clone());
        }
    }
    FrameResult {
        head_blk,
        unchanged_params,
        framed_clauses,
    }
}

/// Attaches `res.framed_clauses` to `head_blk`'s `HeadSpec.framed` in `builder.heads`, preserving
/// all written `HeadSpec.inv` clauses and any `HeadSpec.decreases` measure.
pub fn apply_framed_clauses(
    builder: &mut CoreFunBuilder,
    res: FrameResult,
) with Alloc
    requires (res.head_blk.raw() as usize) < builder.drafts.len()
    ensures true
{
    let FrameResult { head_blk, unchanged_params: _, framed_clauses } = res;
    ensure_tree_sorted(&mut builder.heads);
    let head_key = head_blk.raw();
    let updated: HeadSpec = match builder.heads.get(&head_key) {
        Option::Some(existing) => {
            let inv = existing.inv.clone();
            let mut framed = existing.framed.clone();
            let decreases = existing.decreases.clone();
            for clause in framed_clauses.into_iter() {
                if !framed.contains(&clause) {
                    framed.push(clause);
                }
            }
            HeadSpec { inv, framed, decreases }
        }
        Option::None => HeadSpec {
            inv: Vec::new(),
            framed: framed_clauses,
            decreases: Option::None,
        },
    };
    builder.set_head_spec(head_blk, updated);
}

/// Recursively rewrites `CoreOpnd::Param(k)` inside `expr` via `outer_to_head_param`, returning
/// `Option::None` if any referenced parameter is absent or if a block-local `Res` appears.
fn remap_core_expr_to_head(
    expr: &CoreExpr,
    outer_to_head_param: &[(u32, u32)],
) -> Option<CoreExpr> with Alloc
    decreases expr
{
    match expr {
        CoreExpr::Val(CoreOpnd::Param(k)) => {
            for i in 0usize..outer_to_head_param.len() {
                let (outer_p, head_p) = outer_to_head_param[i];
                if outer_p == *k {
                    return Option::Some(CoreExpr::Val(CoreOpnd::Param(head_p)));
                }
            }
            Option::None
        }
        CoreExpr::Val(CoreOpnd::Res(_)) => Option::None,
        CoreExpr::Val(CoreOpnd::Lit(v)) => Option::Some(CoreExpr::Val(CoreOpnd::Lit(v.clone()))),
        CoreExpr::Old(k) => Option::Some(CoreExpr::Old(*k)),
        CoreExpr::Result(k) => Option::Some(CoreExpr::Result(*k)),
        CoreExpr::Op(op, args) => {
            let mut mapped_args: Vec<CoreExpr> = Vec::with_capacity(args.len());
            for i in 0usize..args.len() {
                match remap_core_expr_to_head(&args[i], outer_to_head_param) {
                    Option::Some(m) => mapped_args.push(m),
                    Option::None => return Option::None,
                }
            }
            Option::Some(CoreExpr::Op(*op, mapped_args))
        }
        CoreExpr::Call(ext, args) => {
            let mut mapped_args: Vec<CoreExpr> = Vec::with_capacity(args.len());
            for i in 0usize..args.len() {
                match remap_core_expr_to_head(&args[i], outer_to_head_param) {
                    Option::Some(m) => mapped_args.push(m),
                    Option::None => return Option::None,
                }
            }
            Option::Some(CoreExpr::Call(*ext, mapped_args))
        }
    }
}

/// Rewrites an enclosing clause (from `Contract.pre` or an outer `HeadSpec`) into a loop head's
/// parameter numbering via `outer_to_head_param`, returning `Option::None` if any referenced
/// outer parameter is not threaded into `head_blk`.
pub fn remap_clause_to_head(
    clause: &Clause,
    outer_to_head_param: &[(u32, u32)],
) -> (mapped: Option<Clause>) with Alloc
    ensures true
{
    match remap_core_expr_to_head(&clause.expr, outer_to_head_param) {
        Option::Some(expr) => Option::Some(Clause {
            name: clause.name,
            span: clause.span,
            expr,
        }),
        Option::None => Option::None,
    }
}

// ---- Framing Soundness Laws -------------------------------------------------------------------------

/// Path conditions and earlier inline `assert`s are NEVER framed automatically.
#[simp]
pub law path_cond_and_assert_never_framed(
    clause: Clause,
    unchanged: ghost fn(u32) -> bool,
)
    ensures !clause_is_frameable_spec(FrameSource::PathCondition, clause, unchanged)
        && !clause_is_frameable_spec(FrameSource::BodyAssert, clause, unchanged)
    by crush([clause_is_frameable_spec, frame_source_eligible_spec]);

/// Any clause mentioning a `CoreOpnd::Res` (block-local computed slot) is never frameable.
pub law res_operand_never_frameable(
    src: FrameSource,
    r: u32,
    span: ir::dialect::SpecSpan,
    unchanged: ghost fn(u32) -> bool,
)
    ensures !clause_is_frameable_spec(
        src,
        Clause { name: Option::None, span, expr: CoreExpr::Val(CoreOpnd::Res(r)) },
        unchanged,
    )
    by crush([clause_is_frameable_spec, core_expr_uses_only_unchanged_spec]);

/// Every `FnRequires` or `EnclosingHead` clause referencing only unchanged parameters is admitted
/// into `HeadSpec.framed`.
pub law eligible_unchanged_clause_is_frameable(
    head: BlockId,
    clause: Clause,
    unchanged: ghost fn(u32) -> bool,
)
    requires core_expr_uses_only_unchanged_spec(clause.expr, unchanged)
    ensures clause_is_frameable_spec(FrameSource::FnRequires, clause, unchanged)
        && clause_is_frameable_spec(FrameSource::EnclosingHead(head), clause, unchanged)
    by crush([clause_is_frameable_spec, frame_source_eligible_spec]);
