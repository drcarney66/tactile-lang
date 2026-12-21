//! Locally nameless / de Bruijn shifting, instantiation, and abstraction (`term/debruijn.tl`).
//!
//! Operates directly on `TermArena`'s hash-consed binary DAG using O(1) cached `loose_bvar_bound`,
//! `has_fvar`, and `has_level_param` guards plus per-operation `(TermId, u32)` memoization so shared
//! `let`-DAGs are traversed linearly instead of exponentially (`2^N` blowup avoided by construction).
//!
//! Key guarantees:
//! - **O(1) short-circuit on closed subtrees**: `shift`, `unshift`, and `instantiate` return
//!   immediately in O(1) whenever `arena.loose_bvar_bound(t) <= depth`.
//! - **O(1) short-circuit on fvar-free subtrees**: `abstract_fvars` returns immediately in O(1)
//!   whenever `!arena.has_fvar(t)`.
//! - **O(1) short-circuit on monomorphic subtrees**: `instantiate_levels` returns immediately in O(1)
//!   whenever `!arena.has_level_param(t)`.
//! - **Overflow safety**: every `BVar` index stays strictly within `0..=MAX_BVAR_INDEX` (`2^32 - 2`,
//!   matching `tcb/checker/precheck.tl`).

use crate::arena::{
    FVarId, LevelId, LevelNode, MAX_BVAR_INDEX, TermArena, TermId, TermNode,
};
use crate::hashcons::{
    canon_level_imax, canon_level_max, intern_app, intern_bvar, intern_const, intern_forall_e,
    intern_fvar, intern_lam, intern_let_e, intern_level_succ, intern_proj, intern_sort,
};
use crate::names::NameId;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::Nat;
use lang::int::{u32, usize};
use lang::option::Option;
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::hash::{Hash, Hasher};
use tactics_api::attrs::simp;

// ---- Errors & Memoization Keys ----------------------------------------------------------------------

/// Error returned by de Bruijn / level substitution routines on index overflow, underflow, or arity
/// mismatch.
pub enum DeBruijnErr {
    /// Shifting `base` by `delta` would exceed `MAX_BVAR_INDEX` (`2^32 - 2`).
    BVarOverflow {
        /// Existing de Bruijn index before shifting.
        base: u32,
        /// Requested positive shift amount.
        delta: u32,
    },
    /// Unshifting encountered a loose `BVar(idx)` inside `[cutoff, cutoff + delta)`.
    UnshiftUnderflow {
        /// Offending loose de Bruijn index.
        idx: u32,
        /// Lowering amount.
        delta: u32,
        /// Scope cutoff depth.
        cutoff: u32,
    },
    /// Universe level instantiation received `params.len() != args.len()`.
    LevelArityMismatch {
        /// Number of declared universe level parameters.
        params: usize,
        /// Number of supplied universe level arguments.
        args: usize,
    },
    /// `TermArena` reached its 32-bit `MAX_BVAR_INDEX + 1` slot ceiling while rewriting a DAG.
    ArenaCapacityExceeded,
}

impl Copy for DeBruijnErr {
    open(pub) fn copy(&self) -> (r: DeBruijnErr)
        ensures r == *self
    {
        match self {
            DeBruijnErr::BVarOverflow { base, delta } => DeBruijnErr::BVarOverflow {
                base: *base,
                delta: *delta,
            },
            DeBruijnErr::UnshiftUnderflow { idx, delta, cutoff } => DeBruijnErr::UnshiftUnderflow {
                idx: *idx,
                delta: *delta,
                cutoff: *cutoff,
            },
            DeBruijnErr::LevelArityMismatch { params, args } => DeBruijnErr::LevelArityMismatch {
                params: *params,
                args: *args,
            },
            DeBruijnErr::ArenaCapacityExceeded => DeBruijnErr::ArenaCapacityExceeded,
        }
    }
}

impl Clone for DeBruijnErr {
    open(pub) fn clone(&self) -> (c: DeBruijnErr)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for DeBruijnErr {
    open(pub) fn eq(&self, other: &DeBruijnErr) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (
                DeBruijnErr::BVarOverflow { base: b1, delta: d1 },
                DeBruijnErr::BVarOverflow { base: b2, delta: d2 },
            ) => *b1 == *b2 && *d1 == *d2,
            (
                DeBruijnErr::UnshiftUnderflow { idx: i1, delta: d1, cutoff: c1 },
                DeBruijnErr::UnshiftUnderflow { idx: i2, delta: d2, cutoff: c2 },
            ) => *i1 == *i2 && *d1 == *d2 && *c1 == *c2,
            (
                DeBruijnErr::LevelArityMismatch { params: p1, args: a1 },
                DeBruijnErr::LevelArityMismatch { params: p2, args: a2 },
            ) => *p1 == *p2 && *a1 == *a2,
            (DeBruijnErr::ArenaCapacityExceeded, DeBruijnErr::ArenaCapacityExceeded) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([DeBruijnErr::eq]);
}

/// Memoization key `(term, depth)` used inside DAG-preserving de Bruijn traversals so shared
/// subterms at the same binder depth are rewritten at most once.
pub struct DepthKey {
    /// Subterm handle in `TermArena`.
    pub term: TermId,
    /// Enclosing binder depth offset.
    pub depth: u32,
}

impl Copy for DepthKey {
    open(pub) fn copy(&self) -> (r: DepthKey)
        ensures r == *self
    {
        DepthKey { term: self.term.copy(), depth: self.depth }
    }
}

impl Clone for DepthKey {
    open(pub) fn clone(&self) -> (c: DepthKey)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for DepthKey {
    open(pub) fn eq(&self, other: &DepthKey) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.term.eq(&other.term) && self.depth == other.depth
    }
    law eq_spec(a, b) by crush([DepthKey::eq, TermId::eq_spec]);
}

impl Hash for DepthKey {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_u32(self.term.index()).write_u32(self.depth)
    }
}

// ---- O(1) Cached Bound-Variable & Free-Variable Queries ---------------------------------------------

/// O(1) check whether `t` contains any loose de Bruijn variable (`loose_bvar_bound(t) > 0`).
pub open(pub) fn has_bvar(arena: &TermArena, t: TermId) -> (b: bool)
    requires arena.has_term(t)
    ensures b <==> (arena.loose_bvar_bound(t) > 0u32)
{
    arena.has_bvar(t)
}

/// O(1) check whether `t` contains any loose de Bruijn variable with index `>= depth`.
pub open(pub) fn has_loose_bvar_ge(arena: &TermArena, t: TermId, depth: u32) -> (b: bool)
    requires arena.has_term(t)
    ensures b <==> (arena.loose_bvar_bound(t) > depth)
{
    arena.loose_bvar_bound(t) > depth
}

/// O(1) check whether `t` is locally closed (`loose_bvar_bound(t) == 0`).
pub open(pub) fn is_closed(arena: &TermArena, t: TermId) -> (b: bool)
    requires arena.has_term(t)
    ensures b <==> (arena.loose_bvar_bound(t) == 0u32)
{
    arena.loose_bvar_bound(t) == 0u32
}

/// O(1) check whether `t` contains any free variable `TermNode::FVar`.
pub open(pub) fn has_fvar(arena: &TermArena, t: TermId) -> (b: bool)
    requires arena.has_term(t)
    ensures b == arena.has_fvar(t)
{
    arena.has_fvar(t)
}

/// O(1) check whether `t` is closed and free of `FVar`s (admissible for NDJSON kernel export).
pub open(pub) fn is_export_closed(arena: &TermArena, t: TermId) -> (ok: bool)
    requires arena.has_term(t)
    ensures ok <==> (arena.loose_bvar_bound(t) == 0u32 && !arena.has_fvar(t))
{
    arena.term_meta(t).is_export_closed()
}

// ---- Pure Ghost Specifications of Bound Arithmetic --------------------------------------------------

/// Ghost specification of the loose-bvar bound of a term after shifting loose indices `>= cutoff`
/// upward by `delta`.
pub open(pub) ghost fn shifted_bound_spec(bound: Nat, delta: Nat, cutoff: Nat) -> Nat {
    if bound <= cutoff || delta == 0 {
        bound
    } else {
        bound + delta
    }
}

/// Ghost specification of shifting a single de Bruijn index `idx` by `delta` above `cutoff`.
pub open(pub) ghost fn shift_index_spec(idx: Nat, delta: Nat, cutoff: Nat) -> Nat {
    if idx < cutoff { idx } else { idx + delta }
}

/// Ghost specification of lowering a single de Bruijn index `idx` by `delta` above `cutoff`.
pub open(pub) ghost fn unshift_index_spec(idx: Nat, delta: Nat, cutoff: Nat) -> Option<Nat> {
    if idx < cutoff {
        Option::Some(idx)
    } else if idx >= cutoff + delta {
        Option::Some((idx - delta) as Nat)
    } else {
        Option::None
    }
}

// ---- DAG-Memoized Shifting, Instantiation, Abstraction & Level Substitution -------------------------

/// Shifts every loose de Bruijn index `>= cutoff` in `t` upward by `delta`.
///
/// Short-circuits in O(1) without allocating whenever `delta == 0` or `loose_bvar_bound(t) <= cutoff`.
/// Uses a `(TermId, u32)` memo table to keep traversal linear on shared DAGs.
pub fn shift(
    arena: &mut TermArena,
    t: TermId,
    delta: u32,
    cutoff: u32,
) -> (r: Result<TermId, DeBruijnErr>) with Alloc
    requires arena.has_term(t)
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.name_count() >= old(arena).name_count()
    ensures match r {
        Result::Ok(out) => arena.has_term(out)
            && ((delta == 0u32 || old(arena).loose_bvar_bound(t) <= cutoff) ==> out == t)
            && ((arena.loose_bvar_bound(out) as Nat)
                == shifted_bound_spec(old(arena).loose_bvar_bound(t) as Nat, delta as Nat, cutoff as Nat))
            && arena.has_fvar(out) == old(arena).has_fvar(t),
        Result::Err(_) => delta > 0u32 && old(arena).loose_bvar_bound(t) > cutoff,
    }
{
    if delta == 0u32 || arena.loose_bvar_bound(t) <= cutoff {
        return Result::Ok(t);
    }
    shift_memoized(arena, t, delta, cutoff)
}

/// Alias for `shift`, matching Lean 4's `Expr.liftLooseBVars` naming.
pub fn lift_loose_bvars(
    arena: &mut TermArena,
    t: TermId,
    cutoff: u32,
    delta: u32,
) -> (r: Result<TermId, DeBruijnErr>) with Alloc
    requires arena.has_term(t)
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.name_count() >= old(arena).name_count()
    ensures match r {
        Result::Ok(out) => arena.has_term(out)
            && ((delta == 0u32 || old(arena).loose_bvar_bound(t) <= cutoff) ==> out == t)
            && ((arena.loose_bvar_bound(out) as Nat)
                == shifted_bound_spec(old(arena).loose_bvar_bound(t) as Nat, delta as Nat, cutoff as Nat)),
        Result::Err(_) => delta > 0u32 && old(arena).loose_bvar_bound(t) > cutoff,
    }
{
    shift(arena, t, delta, cutoff)
}

/// Lowers every loose de Bruijn index `>= cutoff + delta` in `t` by `delta`, failing with
/// `DeBruijnErr::UnshiftUnderflow` if any loose index falls in `[cutoff, cutoff + delta)`.
///
/// Short-circuits in O(1) whenever `delta == 0` or `loose_bvar_bound(t) <= cutoff`.
pub fn unshift(
    arena: &mut TermArena,
    t: TermId,
    delta: u32,
    cutoff: u32,
) -> (r: Result<TermId, DeBruijnErr>) with Alloc
    requires arena.has_term(t)
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.name_count() >= old(arena).name_count()
    ensures match r {
        Result::Ok(out) => arena.has_term(out)
            && ((delta == 0u32 || old(arena).loose_bvar_bound(t) <= cutoff) ==> out == t)
            && arena.has_fvar(out) == old(arena).has_fvar(t),
        Result::Err(_) => delta > 0u32 && old(arena).loose_bvar_bound(t) > cutoff,
    }
{
    if delta == 0u32 || arena.loose_bvar_bound(t) <= cutoff {
        return Result::Ok(t);
    }
    unshift_memoized(arena, t, delta, cutoff)
}

/// Substitutes `subst[i]` for loose `BVar(i)` (`0 <= i < subst.len()`) in `body`, shifting
/// `subst[i]` under binders and lowering remaining loose `BVar(k >= subst.len())` by `subst.len()`.
///
/// Short-circuits in O(1) whenever `subst.is_empty()` or `body` is closed (`loose_bvar_bound == 0`),
/// and skips any internal subtree whose `loose_bvar_bound <= depth`.
pub fn instantiate(
    arena: &mut TermArena,
    body: TermId,
    subst: &[TermId],
) -> (r: Result<TermId, DeBruijnErr>) with Alloc
    requires arena.has_term(body)
    requires forall i in 0usize..subst.len() { arena.has_term(subst[i]) }
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.name_count() >= old(arena).name_count()
    ensures match r {
        Result::Ok(out) => arena.has_term(out)
            && ((subst.len() == 0usize || old(arena).loose_bvar_bound(body) == 0u32) ==> out == body),
        Result::Err(_) => subst.len() > 0usize && old(arena).loose_bvar_bound(body) > 0u32,
    }
{
    if subst.len() == 0usize || arena.loose_bvar_bound(body) == 0u32 {
        return Result::Ok(body);
    }
    instantiate_memoized(arena, body, subst, false)
}

/// Lean-convention reverse instantiation where `subst[subst.len() - 1]` replaces `BVar(0)` and
/// `subst[0]` replaces `BVar(subst.len() - 1)`.
pub fn instantiate_rev(
    arena: &mut TermArena,
    body: TermId,
    subst: &[TermId],
) -> (r: Result<TermId, DeBruijnErr>) with Alloc
    requires arena.has_term(body)
    requires forall i in 0usize..subst.len() { arena.has_term(subst[i]) }
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.name_count() >= old(arena).name_count()
    ensures match r {
        Result::Ok(out) => arena.has_term(out)
            && ((subst.len() == 0usize || old(arena).loose_bvar_bound(body) == 0u32) ==> out == body),
        Result::Err(_) => subst.len() > 0usize && old(arena).loose_bvar_bound(body) > 0u32,
    }
{
    if subst.len() == 0usize || arena.loose_bvar_bound(body) == 0u32 {
        return Result::Ok(body);
    }
    instantiate_memoized(arena, body, subst, true)
}

/// Single-argument specialization of `instantiate`: replaces loose `BVar(0)` in `body` with `arg`
/// and lowers all loose `BVar(k + 1)` to `BVar(k)`.
pub fn instantiate1(
    arena: &mut TermArena,
    body: TermId,
    arg: TermId,
) -> (r: Result<TermId, DeBruijnErr>) with Alloc
    requires arena.has_term(body) && arena.has_term(arg)
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.name_count() >= old(arena).name_count()
    ensures match r {
        Result::Ok(out) => arena.has_term(out)
            && (old(arena).loose_bvar_bound(body) == 0u32 ==> out == body),
        Result::Err(_) => old(arena).loose_bvar_bound(body) > 0u32,
    }
{
    if arena.loose_bvar_bound(body) == 0u32 {
        return Result::Ok(body);
    }
    let slice: [TermId; 1] = [arg];
    instantiate_memoized(arena, body, slice.as_slice(), false)
}

/// Abstracts free variables `fvars` in `t` into loose de Bruijn indices using Lean's telescope
/// order: `fvars[fvars.len() - 1]` becomes `BVar(0)` and `fvars[0]` becomes `BVar(fvars.len() - 1)`.
///
/// Short-circuits in O(1) without allocating whenever `fvars.is_empty()` or `!arena.has_fvar(t)`.
pub fn abstract_fvars(
    arena: &mut TermArena,
    t: TermId,
    fvars: &[FVarId],
) -> (r: Result<TermId, DeBruijnErr>) with Alloc
    requires arena.has_term(t)
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.name_count() >= old(arena).name_count()
    ensures match r {
        Result::Ok(out) => arena.has_term(out)
            && ((fvars.len() == 0usize || !old(arena).has_fvar(t)) ==> out == t),
        Result::Err(_) => fvars.len() > 0usize && old(arena).has_fvar(t),
    }
{
    if fvars.len() == 0usize || !arena.has_fvar(t) {
        return Result::Ok(t);
    }
    abstract_memoized(arena, t, fvars)
}

/// Single-variable specialization of `abstract_fvars`: replaces `FVar(fvar)` in `t` with `BVar(0)`.
pub fn abstract1(
    arena: &mut TermArena,
    t: TermId,
    fvar: FVarId,
) -> (r: Result<TermId, DeBruijnErr>) with Alloc
    requires arena.has_term(t)
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.name_count() >= old(arena).name_count()
    ensures match r {
        Result::Ok(out) => arena.has_term(out) && (!old(arena).has_fvar(t) ==> out == t),
        Result::Err(_) => old(arena).has_fvar(t),
    }
{
    if !arena.has_fvar(t) {
        return Result::Ok(t);
    }
    let slice: [FVarId; 1] = [fvar];
    abstract_memoized(arena, t, slice.as_slice())
}

/// Locally nameless binder opening: replaces `BVar(0)` in `body` with `FVar(fvar)`.
pub fn open_binder(
    arena: &mut TermArena,
    body: TermId,
    fvar: FVarId,
) -> (r: Result<TermId, DeBruijnErr>) with Alloc
    requires arena.has_term(body)
    requires arena.term_count() <= (MAX_BVAR_INDEX as usize)
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.name_count() >= old(arena).name_count()
    ensures match r {
        Result::Ok(out) => arena.has_term(out)
            && (old(arena).loose_bvar_bound(body) == 0u32 ==> out == body),
        Result::Err(_) => old(arena).loose_bvar_bound(body) > 0u32,
    }
{
    if arena.loose_bvar_bound(body) == 0u32 {
        return Result::Ok(body);
    }
    let fv_term = intern_fvar(arena, fvar);
    instantiate1(arena, body, fv_term)
}

/// Locally nameless binder closing: abstracts `FVar(fvar)` in `body` into `BVar(0)`.
pub fn close_binder(
    arena: &mut TermArena,
    body: TermId,
    fvar: FVarId,
) -> (r: Result<TermId, DeBruijnErr>) with Alloc
    requires arena.has_term(body)
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.name_count() >= old(arena).name_count()
    ensures match r {
        Result::Ok(out) => arena.has_term(out) && (!old(arena).has_fvar(body) ==> out == body),
        Result::Err(_) => old(arena).has_fvar(body),
    }
{
    abstract1(arena, body, fvar)
}

/// Substitutes universe level parameters `params[i]` with `args[i]` across all `Sort` and `Const`
/// nodes in `t`.
///
/// Short-circuits in O(1) whenever `params.is_empty()` or `!arena.has_level_param(t)`.
pub fn instantiate_levels(
    arena: &mut TermArena,
    t: TermId,
    params: &[NameId],
    args: &[LevelId],
) -> (r: Result<TermId, DeBruijnErr>) with Alloc
    requires arena.has_term(t)
    requires forall i in 0usize..params.len() { arena.has_name(params[i]) }
    requires forall i in 0usize..args.len() { arena.has_level(args[i]) }
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.name_count() >= old(arena).name_count()
    ensures match r {
        Result::Ok(out) => params.len() == args.len()
            && arena.has_term(out)
            && ((params.len() == 0usize || !old(arena).has_level_param(t)) ==> out == t)
            && arena.loose_bvar_bound(out) == old(arena).loose_bvar_bound(t)
            && arena.has_fvar(out) == old(arena).has_fvar(t),
        Result::Err(DeBruijnErr::LevelArityMismatch { params: p, args: a }) => p == params.len()
            && a == args.len()
            && params.len() != args.len(),
        Result::Err(DeBruijnErr::ArenaCapacityExceeded) => params.len() == args.len()
            && params.len() > 0usize
            && old(arena).has_level_param(t),
        Result::Err(_) => false,
    }
{
    if params.len() != args.len() {
        return Result::Err(DeBruijnErr::LevelArityMismatch {
            params: params.len(),
            args: args.len(),
        });
    }
    if params.len() == 0usize || !arena.has_level_param(t) {
        return Result::Ok(t);
    }
    instantiate_levels_memoized(arena, t, params, args)
}

// ---- Private Memoized DAG Workers -------------------------------------------------------------------

fn shift_rec(
    arena: &mut TermArena,
    t: TermId,
    delta: u32,
    cutoff: u32,
    memo: &mut HashMap<DepthKey, TermId>,
) -> (r: Result<TermId, DeBruijnErr>) with Alloc
    requires arena.has_term(t) && delta > 0u32
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.level_count() == old(arena).level_count()
    ensures arena.name_count() == old(arena).name_count()
    ensures match r {
        Result::Ok(out) => arena.has_term(out)
            && ((arena.loose_bvar_bound(out) as Nat)
                == shifted_bound_spec(old(arena).loose_bvar_bound(t) as Nat, delta as Nat, cutoff as Nat))
            && arena.has_fvar(out) == old(arena).has_fvar(t),
        Result::Err(_) => true,
    }
    decreases t.index()
{
    if arena.loose_bvar_bound(t) <= cutoff {
        return Result::Ok(t);
    }
    let key = DepthKey { term: t, depth: cutoff };
    match memo.get(&key) {
        Option::Some(cached) => return Result::Ok(cached.copy()),
        Option::None => {}
    }
    let res = match arena.term_node(t) {
        TermNode::BVar(idx) => {
            if idx < cutoff {
                t
            } else {
                if delta > MAX_BVAR_INDEX || idx > (MAX_BVAR_INDEX - delta) {
                    return Result::Err(DeBruijnErr::BVarOverflow { base: idx, delta });
                }
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                intern_bvar(arena, idx + delta)
            }
        }
        TermNode::App { fun, arg } => {
            let f2 = shift_rec(arena, fun, delta, cutoff, memo)?;
            let a2 = shift_rec(arena, arg, delta, cutoff, memo)?;
            if f2 == fun && a2 == arg {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                intern_app(arena, f2, a2)
            }
        }
        TermNode::Lam { bi, dom, body } => {
            let d2 = shift_rec(arena, dom, delta, cutoff, memo)?;
            let b2 = if cutoff == u32::MAX {
                body
            } else {
                shift_rec(arena, body, delta, cutoff + 1u32, memo)?
            };
            if d2 == dom && b2 == body {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                let disp = arena.binder_display_name(t);
                intern_lam(arena, disp, bi, d2, b2)
            }
        }
        TermNode::ForallE { bi, dom, body } => {
            let d2 = shift_rec(arena, dom, delta, cutoff, memo)?;
            let b2 = if cutoff == u32::MAX {
                body
            } else {
                shift_rec(arena, body, delta, cutoff + 1u32, memo)?
            };
            if d2 == dom && b2 == body {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                let disp = arena.binder_display_name(t);
                intern_forall_e(arena, disp, bi, d2, b2)
            }
        }
        TermNode::LetE { ty, val, body } => {
            let ty2 = shift_rec(arena, ty, delta, cutoff, memo)?;
            let val2 = shift_rec(arena, val, delta, cutoff, memo)?;
            let b2 = if cutoff == u32::MAX {
                body
            } else {
                shift_rec(arena, body, delta, cutoff + 1u32, memo)?
            };
            if ty2 == ty && val2 == val && b2 == body {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                let disp = arena.binder_display_name(t);
                intern_let_e(arena, disp, ty2, val2, b2)
            }
        }
        TermNode::Proj { struct_name, field_idx, expr } => {
            let e2 = shift_rec(arena, expr, delta, cutoff, memo)?;
            if e2 == expr {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                intern_proj(arena, struct_name, field_idx, e2)
            }
        }
        TermNode::FVar(_)
        | TermNode::Sort(_)
        | TermNode::Const { name: _, levels: _ }
        | TermNode::NatLit(_)
        | TermNode::StrLit(_) => t,
    };
    let _ = memo.insert(key, res);
    Result::Ok(res)
}

fn shift_memoized(
    arena: &mut TermArena,
    t: TermId,
    delta: u32,
    cutoff: u32,
) -> (r: Result<TermId, DeBruijnErr>) with Alloc
    requires arena.has_term(t) && delta > 0u32 && arena.loose_bvar_bound(t) > cutoff
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.name_count() >= old(arena).name_count()
    ensures match r {
        Result::Ok(out) => arena.has_term(out)
            && ((arena.loose_bvar_bound(out) as Nat)
                == shifted_bound_spec(old(arena).loose_bvar_bound(t) as Nat, delta as Nat, cutoff as Nat))
            && arena.has_fvar(out) == old(arena).has_fvar(t),
        Result::Err(_) => true,
    }
{
    let mut memo: HashMap<DepthKey, TermId> = HashMap::new();
    shift_rec(arena, t, delta, cutoff, &mut memo)
}

fn unshift_rec(
    arena: &mut TermArena,
    t: TermId,
    delta: u32,
    cutoff: u32,
    memo: &mut HashMap<DepthKey, TermId>,
) -> (r: Result<TermId, DeBruijnErr>) with Alloc
    requires arena.has_term(t) && delta > 0u32
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.level_count() == old(arena).level_count()
    ensures arena.name_count() == old(arena).name_count()
    ensures match r {
        Result::Ok(out) => arena.has_term(out) && arena.has_fvar(out) == old(arena).has_fvar(t),
        Result::Err(_) => true,
    }
    decreases t.index()
{
    if arena.loose_bvar_bound(t) <= cutoff {
        return Result::Ok(t);
    }
    let key = DepthKey { term: t, depth: cutoff };
    match memo.get(&key) {
        Option::Some(cached) => return Result::Ok(cached.copy()),
        Option::None => {}
    }
    let res = match arena.term_node(t) {
        TermNode::BVar(idx) => {
            if idx < cutoff {
                t
            } else if (idx - cutoff) < delta {
                return Result::Err(DeBruijnErr::UnshiftUnderflow { idx, delta, cutoff });
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                intern_bvar(arena, idx - delta)
            }
        }
        TermNode::App { fun, arg } => {
            let f2 = unshift_rec(arena, fun, delta, cutoff, memo)?;
            let a2 = unshift_rec(arena, arg, delta, cutoff, memo)?;
            if f2 == fun && a2 == arg {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                intern_app(arena, f2, a2)
            }
        }
        TermNode::Lam { bi, dom, body } => {
            let d2 = unshift_rec(arena, dom, delta, cutoff, memo)?;
            let b2 = if cutoff == u32::MAX {
                body
            } else {
                unshift_rec(arena, body, delta, cutoff + 1u32, memo)?
            };
            if d2 == dom && b2 == body {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                let disp = arena.binder_display_name(t);
                intern_lam(arena, disp, bi, d2, b2)
            }
        }
        TermNode::ForallE { bi, dom, body } => {
            let d2 = unshift_rec(arena, dom, delta, cutoff, memo)?;
            let b2 = if cutoff == u32::MAX {
                body
            } else {
                unshift_rec(arena, body, delta, cutoff + 1u32, memo)?
            };
            if d2 == dom && b2 == body {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                let disp = arena.binder_display_name(t);
                intern_forall_e(arena, disp, bi, d2, b2)
            }
        }
        TermNode::LetE { ty, val, body } => {
            let ty2 = unshift_rec(arena, ty, delta, cutoff, memo)?;
            let val2 = unshift_rec(arena, val, delta, cutoff, memo)?;
            let b2 = if cutoff == u32::MAX {
                body
            } else {
                unshift_rec(arena, body, delta, cutoff + 1u32, memo)?
            };
            if ty2 == ty && val2 == val && b2 == body {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                let disp = arena.binder_display_name(t);
                intern_let_e(arena, disp, ty2, val2, b2)
            }
        }
        TermNode::Proj { struct_name, field_idx, expr } => {
            let e2 = unshift_rec(arena, expr, delta, cutoff, memo)?;
            if e2 == expr {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                intern_proj(arena, struct_name, field_idx, e2)
            }
        }
        TermNode::FVar(_)
        | TermNode::Sort(_)
        | TermNode::Const { name: _, levels: _ }
        | TermNode::NatLit(_)
        | TermNode::StrLit(_) => t,
    };
    let _ = memo.insert(key, res);
    Result::Ok(res)
}

fn unshift_memoized(
    arena: &mut TermArena,
    t: TermId,
    delta: u32,
    cutoff: u32,
) -> (r: Result<TermId, DeBruijnErr>) with Alloc
    requires arena.has_term(t) && delta > 0u32 && arena.loose_bvar_bound(t) > cutoff
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.name_count() >= old(arena).name_count()
    ensures match r {
        Result::Ok(out) => arena.has_term(out) && arena.has_fvar(out) == old(arena).has_fvar(t),
        Result::Err(_) => true,
    }
{
    let mut memo: HashMap<DepthKey, TermId> = HashMap::new();
    unshift_rec(arena, t, delta, cutoff, &mut memo)
}

fn instantiate_rec(
    arena: &mut TermArena,
    t: TermId,
    subst: &[TermId],
    rev: bool,
    depth: u32,
    memo: &mut HashMap<DepthKey, TermId>,
) -> (r: Result<TermId, DeBruijnErr>) with Alloc
    requires arena.has_term(t) && subst.len() > 0usize
    requires forall i in 0usize..subst.len() { arena.has_term(subst[i]) }
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.name_count() >= old(arena).name_count()
    ensures match r {
        Result::Ok(out) => arena.has_term(out),
        Result::Err(_) => true,
    }
    decreases t.index()
{
    if arena.loose_bvar_bound(t) <= depth {
        return Result::Ok(t);
    }
    if let TermNode::BVar(idx) = arena.term_node(t) {
        if idx < depth {
            return Result::Ok(t);
        }
        let rel = (idx - depth) as usize;
        if rel < subst.len() {
            let arg = if rev {
                subst[(subst.len() - 1usize) - rel]
            } else {
                subst[rel]
            };
            return shift(arena, arg, depth, 0u32);
        }
        if arena.term_count() > (MAX_BVAR_INDEX as usize) {
            return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
        }
        let drop_n = u32::narrow(subst.len());
        return Result::Ok(intern_bvar(arena, idx - drop_n));
    }
    let key = DepthKey { term: t, depth };
    match memo.get(&key) {
        Option::Some(cached) => return Result::Ok(cached.copy()),
        Option::None => {}
    }
    let res = match arena.term_node(t) {
        TermNode::BVar(idx) => {
            if idx < depth {
                t
            } else {
                let rel = (idx - depth) as usize;
                if rel < subst.len() {
                    let arg = if rev {
                        subst[(subst.len() - 1usize) - rel]
                    } else {
                        subst[rel]
                    };
                    shift(arena, arg, depth, 0u32)?
                } else {
                    if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                        return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                    }
                    let drop_n = u32::narrow(subst.len());
                    intern_bvar(arena, idx - drop_n)
                }
            }
        }
        TermNode::App { fun, arg } => {
            let f2 = instantiate_rec(arena, fun, subst, rev, depth, memo)?;
            let a2 = instantiate_rec(arena, arg, subst, rev, depth, memo)?;
            if f2 == fun && a2 == arg {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                intern_app(arena, f2, a2)
            }
        }
        TermNode::Lam { bi, dom, body } => {
            let d2 = instantiate_rec(arena, dom, subst, rev, depth, memo)?;
            let b2 = if depth == u32::MAX {
                body
            } else {
                instantiate_rec(arena, body, subst, rev, depth + 1u32, memo)?
            };
            if d2 == dom && b2 == body {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                let disp = arena.binder_display_name(t);
                intern_lam(arena, disp, bi, d2, b2)
            }
        }
        TermNode::ForallE { bi, dom, body } => {
            let d2 = instantiate_rec(arena, dom, subst, rev, depth, memo)?;
            let b2 = if depth == u32::MAX {
                body
            } else {
                instantiate_rec(arena, body, subst, rev, depth + 1u32, memo)?
            };
            if d2 == dom && b2 == body {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                let disp = arena.binder_display_name(t);
                intern_forall_e(arena, disp, bi, d2, b2)
            }
        }
        TermNode::LetE { ty, val, body } => {
            let ty2 = instantiate_rec(arena, ty, subst, rev, depth, memo)?;
            let val2 = instantiate_rec(arena, val, subst, rev, depth, memo)?;
            let b2 = if depth == u32::MAX {
                body
            } else {
                instantiate_rec(arena, body, subst, rev, depth + 1u32, memo)?
            };
            if ty2 == ty && val2 == val && b2 == body {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                let disp = arena.binder_display_name(t);
                intern_let_e(arena, disp, ty2, val2, b2)
            }
        }
        TermNode::Proj { struct_name, field_idx, expr } => {
            let e2 = instantiate_rec(arena, expr, subst, rev, depth, memo)?;
            if e2 == expr {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                intern_proj(arena, struct_name, field_idx, e2)
            }
        }
        TermNode::FVar(_)
        | TermNode::Sort(_)
        | TermNode::Const { name: _, levels: _ }
        | TermNode::NatLit(_)
        | TermNode::StrLit(_) => t,
    };
    let _ = memo.insert(key, res);
    Result::Ok(res)
}

fn instantiate_memoized(
    arena: &mut TermArena,
    body: TermId,
    subst: &[TermId],
    rev: bool,
) -> (r: Result<TermId, DeBruijnErr>) with Alloc
    requires arena.has_term(body) && subst.len() > 0usize && arena.loose_bvar_bound(body) > 0u32
    requires forall i in 0usize..subst.len() { arena.has_term(subst[i]) }
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.name_count() >= old(arena).name_count()
    ensures match r {
        Result::Ok(out) => arena.has_term(out),
        Result::Err(_) => true,
    }
{
    let mut memo: HashMap<DepthKey, TermId> = HashMap::new();
    instantiate_rec(arena, body, subst, rev, 0u32, &mut memo)
}

fn abstract_rec(
    arena: &mut TermArena,
    t: TermId,
    fvars: &[FVarId],
    min_fv_idx: u32,
    depth: u32,
    memo: &mut HashMap<DepthKey, TermId>,
) -> (r: Result<TermId, DeBruijnErr>) with Alloc
    requires arena.has_term(t) && fvars.len() > 0usize
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.level_count() == old(arena).level_count()
    ensures arena.name_count() == old(arena).name_count()
    ensures match r {
        Result::Ok(out) => arena.has_term(out),
        Result::Err(_) => true,
    }
    decreases t.index()
{
    if !arena.has_fvar(t) || t.index() < min_fv_idx {
        return Result::Ok(t);
    }
    if let TermNode::FVar(fv) = arena.term_node(t) {
        let mut found: Option<usize> = Option::None;
        let mut k = fvars.len();
        while k > 0usize
            invariant k <= fvars.len()
            decreases k
        {
            k -= 1usize;
            if fvars[k] == fv {
                found = Option::Some((fvars.len() - 1usize) - k);
                break;
            }
        }
        return match found {
            Option::Some(off_usize) => {
                if off_usize > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::BVarOverflow {
                        base: depth,
                        delta: u32::MAX,
                    });
                }
                let off = u32::narrow(off_usize);
                if depth > MAX_BVAR_INDEX - off {
                    return Result::Err(DeBruijnErr::BVarOverflow {
                        base: depth,
                        delta: off,
                    });
                }
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                Result::Ok(intern_bvar(arena, depth + off))
            }
            Option::None => Result::Ok(t),
        };
    }
    let key = DepthKey { term: t, depth };
    match memo.get(&key) {
        Option::Some(cached) => return Result::Ok(cached.copy()),
        Option::None => {}
    }
    let res = match arena.term_node(t) {
        TermNode::FVar(fv) => {
            let mut found: Option<usize> = Option::None;
            let mut k = fvars.len();
            while k > 0usize
                invariant k <= fvars.len()
                decreases k
            {
                k -= 1usize;
                if fvars[k] == fv {
                    found = Option::Some((fvars.len() - 1usize) - k);
                    break;
                }
            }
            match found {
                Option::Some(off_usize) => {
                    if off_usize > (MAX_BVAR_INDEX as usize) {
                        return Result::Err(DeBruijnErr::BVarOverflow {
                            base: depth,
                            delta: u32::MAX,
                        });
                    }
                    let off = u32::narrow(off_usize);
                    if depth > (MAX_BVAR_INDEX - off) {
                        return Result::Err(DeBruijnErr::BVarOverflow {
                            base: depth,
                            delta: off,
                        });
                    }
                    if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                        return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                    }
                    intern_bvar(arena, depth + off)
                }
                Option::None => t,
            }
        }
        TermNode::App { fun, arg } => {
            let f2 = abstract_rec(arena, fun, fvars, min_fv_idx, depth, memo)?;
            let a2 = abstract_rec(arena, arg, fvars, min_fv_idx, depth, memo)?;
            if f2 == fun && a2 == arg {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                intern_app(arena, f2, a2)
            }
        }
        TermNode::Lam { bi, dom, body } => {
            let d2 = abstract_rec(arena, dom, fvars, min_fv_idx, depth, memo)?;
            let b2 = if !arena.has_fvar(body) || body.index() < min_fv_idx {
                body
            } else if depth == u32::MAX {
                return Result::Err(DeBruijnErr::BVarOverflow { base: depth, delta: 1u32 });
            } else {
                abstract_rec(arena, body, fvars, min_fv_idx, depth + 1u32, memo)?
            };
            if d2 == dom && b2 == body {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                let disp = arena.binder_display_name(t);
                intern_lam(arena, disp, bi, d2, b2)
            }
        }
        TermNode::ForallE { bi, dom, body } => {
            let d2 = abstract_rec(arena, dom, fvars, min_fv_idx, depth, memo)?;
            let b2 = if !arena.has_fvar(body) || body.index() < min_fv_idx {
                body
            } else if depth == u32::MAX {
                return Result::Err(DeBruijnErr::BVarOverflow { base: depth, delta: 1u32 });
            } else {
                abstract_rec(arena, body, fvars, min_fv_idx, depth + 1u32, memo)?
            };
            if d2 == dom && b2 == body {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                let disp = arena.binder_display_name(t);
                intern_forall_e(arena, disp, bi, d2, b2)
            }
        }
        TermNode::LetE { ty, val, body } => {
            let ty2 = abstract_rec(arena, ty, fvars, min_fv_idx, depth, memo)?;
            let val2 = abstract_rec(arena, val, fvars, min_fv_idx, depth, memo)?;
            let b2 = if !arena.has_fvar(body) || body.index() < min_fv_idx {
                body
            } else if depth == u32::MAX {
                return Result::Err(DeBruijnErr::BVarOverflow { base: depth, delta: 1u32 });
            } else {
                abstract_rec(arena, body, fvars, min_fv_idx, depth + 1u32, memo)?
            };
            if ty2 == ty && val2 == val && b2 == body {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                let disp = arena.binder_display_name(t);
                intern_let_e(arena, disp, ty2, val2, b2)
            }
        }
        TermNode::Proj { struct_name, field_idx, expr } => {
            let e2 = abstract_rec(arena, expr, fvars, min_fv_idx, depth, memo)?;
            if e2 == expr {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                intern_proj(arena, struct_name, field_idx, e2)
            }
        }
        TermNode::BVar(_)
        | TermNode::Sort(_)
        | TermNode::Const { name: _, levels: _ }
        | TermNode::NatLit(_)
        | TermNode::StrLit(_) => t,
    };
    let _ = memo.insert(key, res);
    Result::Ok(res)
}

fn abstract_memoized(
    arena: &mut TermArena,
    t: TermId,
    fvars: &[FVarId],
) -> (r: Result<TermId, DeBruijnErr>) with Alloc
    requires arena.has_term(t) && fvars.len() > 0usize && arena.has_fvar(t)
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.name_count() >= old(arena).name_count()
    ensures match r {
        Result::Ok(out) => arena.has_term(out),
        Result::Err(_) => true,
    }
{
    let mut min_fv_idx = u32::MAX;
    for i in 0usize..fvars.len() {
        let fid = intern_fvar(arena, fvars[i]).index();
        if fid < min_fv_idx {
            min_fv_idx = fid;
        }
    }
    if t.index() < min_fv_idx {
        return Result::Ok(t);
    }
    let mut memo: HashMap<DepthKey, TermId> = HashMap::new();
    abstract_rec(arena, t, fvars, min_fv_idx, 0u32, &mut memo)
}

fn subst_level_rec(
    arena: &mut TermArena,
    lvl: LevelId,
    params: &[NameId],
    args: &[LevelId],
    lmemo: &mut HashMap<LevelId, LevelId>,
) -> (r: Result<LevelId, DeBruijnErr>) with Alloc
    requires arena.has_level(lvl) && params.len() == args.len()
    requires forall i in 0usize..params.len() { arena.has_name(params[i]) }
    requires forall i in 0usize..args.len() { arena.has_level(args[i]) }
    ensures arena.term_count() == old(arena).term_count()
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.name_count() == old(arena).name_count()
    ensures match r {
        Result::Ok(out) => arena.has_level(out),
        Result::Err(DeBruijnErr::ArenaCapacityExceeded) => true,
        Result::Err(_) => false,
    }
    decreases lvl.index()
{
    if !arena.level_meta(lvl).has_param {
        return Result::Ok(lvl);
    }
    match lmemo.get(&lvl) {
        Option::Some(cached) => return Result::Ok(cached.copy()),
        Option::None => {}
    }
    let res = match arena.level_node(lvl) {
        LevelNode::Zero => lvl,
        LevelNode::Param(name) => {
            let mut out = lvl;
            for i in 0usize..params.len() {
                if params[i] == name {
                    out = args[i];
                    break;
                }
            }
            out
        }
        LevelNode::Succ(inner) => {
            let inner2 = subst_level_rec(arena, inner, params, args, lmemo)?;
            if inner2 == inner {
                lvl
            } else {
                if arena.level_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                intern_level_succ(arena, inner2)
            }
        }
        LevelNode::Max(a, b) => {
            let a2 = subst_level_rec(arena, a, params, args, lmemo)?;
            let b2 = subst_level_rec(arena, b, params, args, lmemo)?;
            if a2 == a && b2 == b {
                lvl
            } else {
                if arena.level_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                canon_level_max(arena, a2, b2)
            }
        }
        LevelNode::IMax(a, b) => {
            let a2 = subst_level_rec(arena, a, params, args, lmemo)?;
            let b2 = subst_level_rec(arena, b, params, args, lmemo)?;
            if a2 == a && b2 == b {
                lvl
            } else {
                if arena.level_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                canon_level_imax(arena, a2, b2)
            }
        }
    };
    let _ = lmemo.insert(lvl, res);
    Result::Ok(res)
}

fn instantiate_levels_rec(
    arena: &mut TermArena,
    t: TermId,
    params: &[NameId],
    args: &[LevelId],
    lmemo: &mut HashMap<LevelId, LevelId>,
    tmemo: &mut HashMap<TermId, TermId>,
) -> (r: Result<TermId, DeBruijnErr>) with Alloc
    requires arena.has_term(t) && params.len() == args.len()
    requires forall i in 0usize..params.len() { arena.has_name(params[i]) }
    requires forall i in 0usize..args.len() { arena.has_level(args[i]) }
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.name_count() == old(arena).name_count()
    ensures match r {
        Result::Ok(out) => arena.has_term(out)
            && arena.loose_bvar_bound(out) == old(arena).loose_bvar_bound(t)
            && arena.has_fvar(out) == old(arena).has_fvar(t),
        Result::Err(DeBruijnErr::ArenaCapacityExceeded) => true,
        Result::Err(_) => false,
    }
    decreases t.index()
{
    if !arena.has_level_param(t) {
        return Result::Ok(t);
    }
    match tmemo.get(&t) {
        Option::Some(cached) => return Result::Ok(cached.copy()),
        Option::None => {}
    }
    let res = match arena.term_node(t) {
        TermNode::Sort(lvl) => {
            let l2 = subst_level_rec(arena, lvl, params, args, lmemo)?;
            if l2 == lvl {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                intern_sort(arena, l2)
            }
        }
        TermNode::Const { name, levels } => {
            let n = levels.len as usize;
            let mut orig_lvls: Vec<LevelId> = Vec::with_capacity(n);
            orig_lvls.extend_from_slice(arena.level_slice(levels));
            let mut new_lvls: Vec<LevelId> = Vec::with_capacity(n);
            let mut changed = false;
            for i in 0usize..n
                invariant new_lvls.len() == i
            {
                let old_l = orig_lvls[i];
                let new_l = subst_level_rec(arena, old_l, params, args, lmemo)?;
                if new_l != old_l {
                    changed = true;
                }
                new_lvls.push(new_l);
            }
            if !changed {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                intern_const(arena, name, new_lvls.as_slice())
            }
        }
        TermNode::App { fun, arg } => {
            let f2 = instantiate_levels_rec(arena, fun, params, args, lmemo, tmemo)?;
            let a2 = instantiate_levels_rec(arena, arg, params, args, lmemo, tmemo)?;
            if f2 == fun && a2 == arg {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                intern_app(arena, f2, a2)
            }
        }
        TermNode::Lam { bi, dom, body } => {
            let d2 = instantiate_levels_rec(arena, dom, params, args, lmemo, tmemo)?;
            let b2 = instantiate_levels_rec(arena, body, params, args, lmemo, tmemo)?;
            if d2 == dom && b2 == body {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                let disp = arena.binder_display_name(t);
                intern_lam(arena, disp, bi, d2, b2)
            }
        }
        TermNode::ForallE { bi, dom, body } => {
            let d2 = instantiate_levels_rec(arena, dom, params, args, lmemo, tmemo)?;
            let b2 = instantiate_levels_rec(arena, body, params, args, lmemo, tmemo)?;
            if d2 == dom && b2 == body {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                let disp = arena.binder_display_name(t);
                intern_forall_e(arena, disp, bi, d2, b2)
            }
        }
        TermNode::LetE { ty, val, body } => {
            let ty2 = instantiate_levels_rec(arena, ty, params, args, lmemo, tmemo)?;
            let val2 = instantiate_levels_rec(arena, val, params, args, lmemo, tmemo)?;
            let b2 = instantiate_levels_rec(arena, body, params, args, lmemo, tmemo)?;
            if ty2 == ty && val2 == val && b2 == body {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                let disp = arena.binder_display_name(t);
                intern_let_e(arena, disp, ty2, val2, b2)
            }
        }
        TermNode::Proj { struct_name, field_idx, expr } => {
            let e2 = instantiate_levels_rec(arena, expr, params, args, lmemo, tmemo)?;
            if e2 == expr {
                t
            } else {
                if arena.term_count() > (MAX_BVAR_INDEX as usize) {
                    return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
                }
                intern_proj(arena, struct_name, field_idx, e2)
            }
        }
        TermNode::BVar(_)
        | TermNode::FVar(_)
        | TermNode::NatLit(_)
        | TermNode::StrLit(_) => t,
    };
    let _ = tmemo.insert(t, res);
    Result::Ok(res)
}

fn instantiate_levels_memoized(
    arena: &mut TermArena,
    t: TermId,
    params: &[NameId],
    args: &[LevelId],
) -> (r: Result<TermId, DeBruijnErr>) with Alloc
    requires arena.has_term(t) && params.len() == args.len() && params.len() > 0usize
    requires arena.has_level_param(t)
    requires forall i in 0usize..params.len() { arena.has_name(params[i]) }
    requires forall i in 0usize..args.len() { arena.has_level(args[i]) }
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.name_count() >= old(arena).name_count()
    ensures match r {
        Result::Ok(out) => arena.has_term(out)
            && arena.loose_bvar_bound(out) == old(arena).loose_bvar_bound(t)
            && arena.has_fvar(out) == old(arena).has_fvar(t),
        Result::Err(DeBruijnErr::ArenaCapacityExceeded) => true,
        Result::Err(_) => false,
    }
{
    let mut lmemo: HashMap<LevelId, LevelId> = HashMap::new();
    let mut tmemo: HashMap<TermId, TermId> = HashMap::new();
    instantiate_levels_rec(arena, t, params, args, &mut lmemo, &mut tmemo)
}

// ---- De Bruijn Algebraic Laws -----------------------------------------------------------------------

/// Shifting by `delta == 0` leaves every de Bruijn index unchanged.
#[simp]
pub law shift_index_zero(idx: Nat, cutoff: Nat)
    ensures shift_index_spec(idx, 0, cutoff) == idx
    by crush([shift_index_spec]);

/// Shifting then unshifting by the same `(delta, cutoff)` is the exact identity on every index.
pub law shift_unshift_index_roundtrip(idx: Nat, delta: Nat, cutoff: Nat)
    ensures unshift_index_spec(shift_index_spec(idx, delta, cutoff), delta, cutoff) == Option::Some(idx)
    by crush([shift_index_spec, unshift_index_spec]);

/// Shifting a closed term (`bound == 0`) always keeps its loose-bvar bound at `0`.
#[simp]
pub law shifted_bound_closed(delta: Nat, cutoff: Nat)
    ensures shifted_bound_spec(0, delta, cutoff) == 0
    by crush([shifted_bound_spec]);

/// Shifting by `delta == 0` preserves `loose_bvar_bound`.
#[simp]
pub law shifted_bound_zero_delta(bound: Nat, cutoff: Nat)
    ensures shifted_bound_spec(bound, 0, cutoff) == bound
    by crush([shifted_bound_spec]);
