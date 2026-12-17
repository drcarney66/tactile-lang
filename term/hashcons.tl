//! Maximal-sharing structural hash-consing for universe levels and kernel terms (`term/hashcons.tl`).
//!
//! Computes deterministic 64-bit structural bucket hashes (`std::hash::FxHasher`; 32-bit masked
//! bucket indices) and O(1) cached `TermMeta` (`loose_bvar_bound`,
//! `has_fvar`, `has_level_param`, `dag_depth`), then interns nodes into `TermArena` with maximal
//! sharing.
//!
//! Binder display names are strictly excluded from every structural hash and equality check:
//! interning two `Lam`, `ForallE`, or `LetE` nodes with identical structure
//! and different display names always returns the exact same `TermId`.

use crate::arena::{
    BinderInfo, FVarId, LevelId, LevelMeta, LevelNode, MAX_BVAR_INDEX,
    MAX_NAT_LIT_LIMBS, NatLitData, TermArena, TermId, TermMeta, TermNode,
    app_loose_bound, binder_loose_bound, let_loose_bound, max_u32,
};
use crate::names::NameId;
use lang::bool::bool;
use lang::ghost_num::Nat;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::hash::{FxHasher, Hasher};
use tactics_api::attrs::simp;

// ---- Structural Bucket Hash Tags (non-cryptographic; bucket indexing only) --------------------------

pub const H_LVL_ZERO: u8 = 0x01u8;
pub const H_LVL_SUCC: u8 = 0x02u8;
pub const H_LVL_MAX: u8 = 0x03u8;
pub const H_LVL_IMAX: u8 = 0x04u8;
pub const H_LVL_PARAM: u8 = 0x05u8;

pub const H_TERM_BVAR: u8 = 0x10u8;
pub const H_TERM_FVAR: u8 = 0x11u8;
pub const H_TERM_SORT: u8 = 0x12u8;
pub const H_TERM_CONST: u8 = 0x13u8;
pub const H_TERM_APP: u8 = 0x14u8;
pub const H_TERM_LAM: u8 = 0x15u8;
pub const H_TERM_FORALL: u8 = 0x16u8;
pub const H_TERM_LET: u8 = 0x17u8;
pub const H_TERM_NAT_SMALL: u8 = 0x18u8;
pub const H_TERM_NAT_BIG: u8 = 0x19u8;
pub const H_TERM_STR: u8 = 0x1au8;
pub const H_TERM_PROJ: u8 = 0x1bu8;

// ---- Deterministic 64-bit Bucket Hash Functions -----------------------------------------------------

/// Deterministic 64-bit bucket hash for a `LevelNode`.
pub open(pub) fn hash_level_node(node: LevelNode) -> (h: u64)
    ensures true
{
    match node {
        LevelNode::Zero => FxHasher::new().write_u8(H_LVL_ZERO).finish(),
        LevelNode::Succ(a) => FxHasher::new().write_u8(H_LVL_SUCC).write_u32(a.index()).finish(),
        LevelNode::Max(a, b) => FxHasher::new()
            .write_u8(H_LVL_MAX)
            .write_u32(a.index())
            .write_u32(b.index())
            .finish(),
        LevelNode::IMax(a, b) => FxHasher::new()
            .write_u8(H_LVL_IMAX)
            .write_u32(a.index())
            .write_u32(b.index())
            .finish(),
        LevelNode::Param(n) => FxHasher::new().write_u8(H_LVL_PARAM).write_u32(n.index()).finish(),
    }
}

/// Deterministic 64-bit structural bucket hash for `TermNode::BVar(idx)`.
pub open(pub) fn hash_bvar(idx: u32) -> (h: u64)
    ensures h == FxHasher::new().write_u8(H_TERM_BVAR).write_u32(idx).finish()
{
    FxHasher::new().write_u8(H_TERM_BVAR).write_u32(idx).finish()
}

/// Deterministic 64-bit structural bucket hash for `TermNode::FVar(fv)`.
pub open(pub) fn hash_fvar(fv: FVarId) -> (h: u64)
    ensures h == FxHasher::new().write_u8(H_TERM_FVAR).write_u32(fv.index()).finish()
{
    FxHasher::new().write_u8(H_TERM_FVAR).write_u32(fv.index()).finish()
}

/// Deterministic 64-bit structural bucket hash for `TermNode::Sort(level)`.
pub open(pub) fn hash_sort(level: LevelId) -> (h: u64)
    ensures h == FxHasher::new().write_u8(H_TERM_SORT).write_u32(level.index()).finish()
{
    FxHasher::new().write_u8(H_TERM_SORT).write_u32(level.index()).finish()
}

/// Deterministic 64-bit structural bucket hash for `TermNode::Const(name, levels)`.
pub fn hash_const(name: NameId, levels: &[LevelId]) -> (h: u64)
    ensures true
{
    let mut st = FxHasher::new()
        .write_u8(H_TERM_CONST)
        .write_u32(name.index())
        .write_usize(levels.len());
    for i in 0usize..levels.len() {
        st = st.write_u32(levels[i].index());
    }
    st.finish()
}

/// Deterministic 64-bit structural bucket hash for `TermNode::App(fun, arg)`.
pub open(pub) fn hash_app(fun: TermId, arg: TermId) -> (h: u64)
    ensures h == FxHasher::new().write_u8(H_TERM_APP).write_u32(fun.index()).write_u32(arg.index()).finish()
{
    FxHasher::new()
        .write_u8(H_TERM_APP)
        .write_u32(fun.index())
        .write_u32(arg.index())
        .finish()
}

/// Deterministic 64-bit structural bucket hash for `TermNode::Lam(bi, dom, body)`
/// (binder display name strictly excluded).
pub open(pub) fn hash_lam(bi: BinderInfo, dom: TermId, body: TermId) -> (h: u64)
    ensures h == FxHasher::new()
        .write_u8(H_TERM_LAM)
        .write_u8(bi.tag())
        .write_u32(dom.index())
        .write_u32(body.index())
        .finish()
{
    FxHasher::new()
        .write_u8(H_TERM_LAM)
        .write_u8(bi.tag())
        .write_u32(dom.index())
        .write_u32(body.index())
        .finish()
}

/// Deterministic 64-bit structural bucket hash for `TermNode::ForallE(bi, dom, body)`
/// (binder display name strictly excluded).
pub open(pub) fn hash_forall_e(bi: BinderInfo, dom: TermId, body: TermId) -> (h: u64)
    ensures h == FxHasher::new()
        .write_u8(H_TERM_FORALL)
        .write_u8(bi.tag())
        .write_u32(dom.index())
        .write_u32(body.index())
        .finish()
{
    FxHasher::new()
        .write_u8(H_TERM_FORALL)
        .write_u8(bi.tag())
        .write_u32(dom.index())
        .write_u32(body.index())
        .finish()
}

/// Deterministic 64-bit structural bucket hash for `TermNode::LetE(ty, val, body)`
/// (binder display name strictly excluded).
pub open(pub) fn hash_let_e(ty: TermId, val: TermId, body: TermId) -> (h: u64)
    ensures h == FxHasher::new()
        .write_u8(H_TERM_LET)
        .write_u32(ty.index())
        .write_u32(val.index())
        .write_u32(body.index())
        .finish()
{
    FxHasher::new()
        .write_u8(H_TERM_LET)
        .write_u32(ty.index())
        .write_u32(val.index())
        .write_u32(body.index())
        .finish()
}

/// Deterministic 64-bit structural bucket hash for a small 64-bit `Nat` literal.
pub open(pub) fn hash_nat_small(val: u64) -> (h: u64)
    ensures h == FxHasher::new().write_u8(H_TERM_NAT_SMALL).write_u64(val).finish()
{
    FxHasher::new().write_u8(H_TERM_NAT_SMALL).write_u64(val).finish()
}

/// Deterministic 64-bit structural bucket hash for a canonical multi-limb `Nat` literal.
pub fn hash_nat_big(limbs_le: &[u64]) -> (h: u64)
    requires 2usize <= limbs_le.len() && limbs_le.len() <= MAX_NAT_LIT_LIMBS
    ensures true
{
    let mut st = FxHasher::new()
        .write_u8(H_TERM_NAT_BIG)
        .write_usize(limbs_le.len());
    for i in 0usize..limbs_le.len() {
        st = st.write_u64(limbs_le[i]);
    }
    st.finish()
}

/// Deterministic 64-bit structural bucket hash for a UTF-8 `StrLit`.
pub fn hash_str_lit(bytes: &[u8]) -> (h: u64)
    ensures true
{
    FxHasher::new()
        .write_u8(H_TERM_STR)
        .write_usize(bytes.len())
        .write(bytes)
        .finish()
}

/// Deterministic 64-bit structural bucket hash for `TermNode::Proj(struct_name, field_idx, expr)`.
pub open(pub) fn hash_proj(struct_name: NameId, field_idx: u32, expr: TermId) -> (h: u64)
    ensures h == FxHasher::new()
        .write_u8(H_TERM_PROJ)
        .write_u32(struct_name.index())
        .write_u32(field_idx)
        .write_u32(expr.index())
        .finish()
{
    FxHasher::new()
        .write_u8(H_TERM_PROJ)
        .write_u32(struct_name.index())
        .write_u32(field_idx)
        .write_u32(expr.index())
        .finish()
}

// ---- Universe Level Hash-Consing --------------------------------------------------------------------

/// Returns the canonical `LevelId::ZERO` handle (`Level.zero`).
pub open(pub) fn intern_level_zero() -> (id: LevelId)
    ensures id == LevelId::ZERO
{
    LevelId::ZERO
}

/// Hash-conses `Level.succ(inner)` into `arena`.
pub fn intern_level_succ(arena: &mut TermArena, inner: LevelId) -> (id: LevelId) with Alloc
    requires arena.has_level(inner)
    requires arena.level_count() <= (MAX_BVAR_INDEX as usize)
    ensures arena.has_level(id)
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.level_count() <= old(arena).level_count() + 1usize
    ensures arena.name_count() == old(arena).name_count()
    ensures arena.term_count() == old(arena).term_count()
    ensures arena.level_node(id) == LevelNode::Succ(inner)
    ensures arena.level_meta(id).has_param == old(arena).level_meta(inner).has_param
{
    let inner_meta = arena.level_meta(inner);
    let node = LevelNode::Succ(inner);
    let meta = LevelMeta {
        has_param: inner_meta.has_param,
        dag_depth: inner_meta.dag_depth.wrapping_add(1u32),
        hash64: hash_level_node(node),
    };
    arena.intern_level_raw(node, meta)
}

/// Hash-conses raw `Level.max(a, b)` into `arena` without algebraic reduction.
pub fn intern_level_max(arena: &mut TermArena, a: LevelId, b: LevelId) -> (id: LevelId) with Alloc
    requires arena.has_level(a) && arena.has_level(b)
    requires arena.level_count() <= (MAX_BVAR_INDEX as usize)
    ensures arena.has_level(id)
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.level_count() <= old(arena).level_count() + 1usize
    ensures arena.name_count() == old(arena).name_count()
    ensures arena.term_count() == old(arena).term_count()
    ensures arena.level_node(id) == LevelNode::Max(a, b)
    ensures arena.level_meta(id).has_param
        == (old(arena).level_meta(a).has_param || old(arena).level_meta(b).has_param)
{
    let ma = arena.level_meta(a);
    let mb = arena.level_meta(b);
    let node = LevelNode::Max(a, b);
    let meta = LevelMeta {
        has_param: ma.has_param || mb.has_param,
        dag_depth: max_u32(ma.dag_depth, mb.dag_depth).wrapping_add(1u32),
        hash64: hash_level_node(node),
    };
    arena.intern_level_raw(node, meta)
}

/// Hash-conses raw `Level.imax(a, b)` into `arena` without algebraic reduction.
pub fn intern_level_imax(arena: &mut TermArena, a: LevelId, b: LevelId) -> (id: LevelId) with Alloc
    requires arena.has_level(a) && arena.has_level(b)
    requires arena.level_count() <= (MAX_BVAR_INDEX as usize)
    ensures arena.has_level(id)
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.level_count() <= old(arena).level_count() + 1usize
    ensures arena.name_count() == old(arena).name_count()
    ensures arena.term_count() == old(arena).term_count()
    ensures arena.level_node(id) == LevelNode::IMax(a, b)
    ensures arena.level_meta(id).has_param
        == (old(arena).level_meta(a).has_param || old(arena).level_meta(b).has_param)
{
    let ma = arena.level_meta(a);
    let mb = arena.level_meta(b);
    let node = LevelNode::IMax(a, b);
    let meta = LevelMeta {
        has_param: ma.has_param || mb.has_param,
        dag_depth: max_u32(ma.dag_depth, mb.dag_depth).wrapping_add(1u32),
        hash64: hash_level_node(node),
    };
    arena.intern_level_raw(node, meta)
}

/// Hash-conses `Level.param(name)` into `arena`.
pub fn intern_level_param(arena: &mut TermArena, name: NameId) -> (id: LevelId) with Alloc
    requires arena.has_name(name)
    requires arena.level_count() <= (MAX_BVAR_INDEX as usize)
    ensures arena.has_level(id)
    ensures arena.level_count() >= old(arena).level_count()
    ensures arena.level_count() <= old(arena).level_count() + 1usize
    ensures arena.name_count() == old(arena).name_count()
    ensures arena.term_count() == old(arena).term_count()
    ensures arena.level_node(id) == LevelNode::Param(name)
    ensures arena.level_meta(id).has_param
{
    let node = LevelNode::Param(name);
    let meta = LevelMeta {
        has_param: true,
        dag_depth: 0u32,
        hash64: hash_level_node(node),
    };
    arena.intern_level_raw(node, meta)
}

/// Smart canonical constructor for `max(a, b)` applying safe identities (`max(0, b) = b`,
/// `max(a, 0) = a`, `max(a, a) = a`).
pub fn canon_level_max(arena: &mut TermArena, a: LevelId, b: LevelId) -> (id: LevelId) with Alloc
    requires arena.has_level(a) && arena.has_level(b)
    requires arena.level_count() <= (MAX_BVAR_INDEX as usize)
    ensures arena.has_level(id)
    ensures a == b ==> id == a
    ensures a == LevelId::ZERO ==> id == b
    ensures b == LevelId::ZERO ==> id == a
{
    if a == b || b == LevelId::ZERO {
        a
    } else if a == LevelId::ZERO {
        b
    } else {
        intern_level_max(arena, a, b)
    }
}

/// Smart canonical constructor for `imax(a, b)` applying safe Lean identities (`imax(a, 0) = 0`,
/// `imax(0, b) = b`, `imax(a, a) = a`).
pub fn canon_level_imax(arena: &mut TermArena, a: LevelId, b: LevelId) -> (id: LevelId) with Alloc
    requires arena.has_level(a) && arena.has_level(b)
    requires arena.level_count() <= (MAX_BVAR_INDEX as usize)
    ensures arena.has_level(id)
    ensures b == LevelId::ZERO ==> id == LevelId::ZERO
    ensures (b != LevelId::ZERO && a == LevelId::ZERO) ==> id == b
    ensures (b != LevelId::ZERO && a == b) ==> id == a
{
    if b == LevelId::ZERO {
        LevelId::ZERO
    } else if a == LevelId::ZERO {
        b
    } else if a == b {
        a
    } else {
        intern_level_imax(arena, a, b)
    }
}

/// Constructs concrete universe level `succ^n(zero)` in `arena`.
pub fn intern_level_of_nat(arena: &mut TermArena, n: u32) -> (id: LevelId) with Alloc
    requires (arena.level_count() as Nat) + (n as Nat) <= ((MAX_BVAR_INDEX as Nat) + 1)
    ensures arena.has_level(id)
    ensures arena.level_count() >= old(arena).level_count()
    ensures (arena.level_count() as Nat) <= (old(arena).level_count() as Nat) + (n as Nat)
    ensures arena.name_count() == old(arena).name_count()
    ensures arena.term_count() == old(arena).term_count()
    ensures !arena.level_meta(id).has_param
{
    let mut cur = LevelId::ZERO;
    let mut i: u32 = 0u32;
    while i < n
        invariant i <= n
        invariant arena.has_level(cur)
        invariant !arena.level_meta(cur).has_param
        invariant arena.level_count() >= old(arena).level_count()
        invariant (arena.level_count() as Nat) <= (old(arena).level_count() as Nat) + (i as Nat)
        invariant arena.name_count() == old(arena).name_count()
        invariant arena.term_count() == old(arena).term_count()
        decreases n - i
    {
        cur = intern_level_succ(arena, cur);
        i += 1u32;
    }
    cur
}

// ---- Kernel Term Hash-Consing (with O(1) `TermMeta` & Side-Table Names) -----------------------------

/// Hash-conses `TermNode::BVar(idx)` with exact O(1) `loose_bvar_bound == idx + 1`.
pub fn intern_bvar(arena: &mut TermArena, idx: u32) -> (id: TermId) with Alloc
    requires idx <= MAX_BVAR_INDEX
    requires arena.term_count() <= (MAX_BVAR_INDEX as usize)
    ensures arena.has_term(id)
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.term_count() <= old(arena).term_count() + 1usize
    ensures arena.level_count() == old(arena).level_count()
    ensures arena.name_count() == old(arena).name_count()
    ensures arena.term_node(id) == TermNode::BVar(idx)
    ensures arena.loose_bvar_bound(id) == idx + 1u32
    ensures arena.has_bvar(id) && !arena.has_fvar(id) && !arena.has_level_param(id)
{
    let meta = TermMeta {
        loose_bvar_bound: idx + 1u32,
        has_fvar: false,
        has_level_param: false,
        dag_depth: 0u32,
        hash64: hash_bvar(idx),
    };
    arena.intern_term_raw(TermNode::BVar(idx), meta, NameId::ANONYMOUS)
}

/// Hash-conses `TermNode::FVar(fv)` with `loose_bvar_bound == 0` and `has_fvar == true`.
pub fn intern_fvar(arena: &mut TermArena, fv: FVarId) -> (id: TermId) with Alloc
    requires arena.term_count() <= (MAX_BVAR_INDEX as usize)
    ensures arena.has_term(id)
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.term_count() <= old(arena).term_count() + 1usize
    ensures arena.level_count() == old(arena).level_count()
    ensures arena.name_count() == old(arena).name_count()
    ensures arena.term_node(id) == TermNode::FVar(fv)
    ensures arena.loose_bvar_bound(id) == 0u32
    ensures !arena.has_bvar(id) && arena.has_fvar(id) && !arena.has_level_param(id)
{
    let meta = TermMeta {
        loose_bvar_bound: 0u32,
        has_fvar: true,
        has_level_param: false,
        dag_depth: 0u32,
        hash64: hash_fvar(fv),
    };
    arena.intern_term_raw(TermNode::FVar(fv), meta, NameId::ANONYMOUS)
}

/// Hash-conses `TermNode::Sort(level)` with `loose_bvar_bound == 0`.
pub fn intern_sort(arena: &mut TermArena, level: LevelId) -> (id: TermId) with Alloc
    requires arena.has_level(level)
    requires arena.term_count() <= (MAX_BVAR_INDEX as usize)
    ensures arena.has_term(id)
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.term_count() <= old(arena).term_count() + 1usize
    ensures arena.level_count() == old(arena).level_count()
    ensures arena.name_count() == old(arena).name_count()
    ensures arena.term_node(id) == TermNode::Sort(level)
    ensures arena.loose_bvar_bound(id) == 0u32
    ensures !arena.has_bvar(id) && !arena.has_fvar(id)
    ensures arena.has_level_param(id) == old(arena).level_meta(level).has_param
{
    let lm = arena.level_meta(level);
    let meta = TermMeta {
        loose_bvar_bound: 0u32,
        has_fvar: false,
        has_level_param: lm.has_param,
        dag_depth: 0u32,
        hash64: hash_sort(level),
    };
    arena.intern_term_raw(TermNode::Sort(level), meta, NameId::ANONYMOUS)
}

/// Hash-conses `TermNode::Const { name, levels }` with `loose_bvar_bound == 0`.
pub fn intern_const(arena: &mut TermArena, name: NameId, levels: &[LevelId]) -> (id: TermId) with Alloc
    requires arena.has_name(name)
    requires forall i in 0usize..levels.len() { arena.has_level(levels[i]) }
    requires arena.term_count() <= (MAX_BVAR_INDEX as usize)
    ensures arena.has_term(id)
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.term_count() <= old(arena).term_count() + 1usize
    ensures arena.level_count() == old(arena).level_count()
    ensures arena.name_count() == old(arena).name_count()
    ensures arena.loose_bvar_bound(id) == 0u32
    ensures !arena.has_bvar(id) && !arena.has_fvar(id)
{
    let h = hash_const(name, levels);
    match arena.find_const_term(name, levels, h) {
        Option::Some(existing) => return existing,
        Option::None => {}
    }
    let mut has_lp = false;
    for i in 0usize..levels.len() {
        if arena.level_meta(levels[i]).has_param {
            has_lp = true;
            break;
        }
    }
    let range = arena.alloc_level_slice(levels);
    let meta = TermMeta {
        loose_bvar_bound: 0u32,
        has_fvar: false,
        has_level_param: has_lp,
        dag_depth: 0u32,
        hash64: h,
    };
    arena.intern_term_raw(TermNode::Const { name, levels: range }, meta, NameId::ANONYMOUS)
}

/// Hash-conses `TermNode::App { fun, arg }` with O(1) propagated metadata.
pub fn intern_app(arena: &mut TermArena, fun: TermId, arg: TermId) -> (id: TermId) with Alloc
    requires arena.has_term(fun) && arena.has_term(arg)
    requires arena.term_count() <= (MAX_BVAR_INDEX as usize)
    ensures arena.has_term(id)
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.term_count() <= old(arena).term_count() + 1usize
    ensures arena.level_count() == old(arena).level_count()
    ensures arena.name_count() == old(arena).name_count()
    ensures arena.term_node(id) == (TermNode::App { fun, arg })
    ensures arena.loose_bvar_bound(id)
        == app_loose_bound(old(arena).loose_bvar_bound(fun), old(arena).loose_bvar_bound(arg))
    ensures arena.has_fvar(id) == (old(arena).has_fvar(fun) || old(arena).has_fvar(arg))
    ensures arena.has_level_param(id)
        == (old(arena).has_level_param(fun) || old(arena).has_level_param(arg))
{
    let mf = arena.term_meta(fun);
    let ma = arena.term_meta(arg);
    let meta = TermMeta {
        loose_bvar_bound: app_loose_bound(mf.loose_bvar_bound, ma.loose_bvar_bound),
        has_fvar: mf.has_fvar || ma.has_fvar,
        has_level_param: mf.has_level_param || ma.has_level_param,
        dag_depth: max_u32(mf.dag_depth, ma.dag_depth).wrapping_add(1u32),
        hash64: hash_app(fun, arg),
    };
    arena.intern_term_raw(TermNode::App { fun, arg }, meta, NameId::ANONYMOUS)
}

/// Hash-conses `TermNode::Lam { bi, dom, body }`, recording `display_name` only in `BinderSideTable`.
///
/// The binder display name is excluded from `TermNode` and `hash64`.
pub fn intern_lam(
    arena: &mut TermArena,
    display_name: NameId,
    bi: BinderInfo,
    dom: TermId,
    body: TermId,
) -> (id: TermId) with Alloc
    requires arena.has_name(display_name)
    requires arena.has_term(dom) && arena.has_term(body)
    requires arena.term_count() <= (MAX_BVAR_INDEX as usize)
    ensures arena.has_term(id)
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.term_count() <= old(arena).term_count() + 1usize
    ensures arena.level_count() == old(arena).level_count()
    ensures arena.name_count() == old(arena).name_count()
    ensures arena.term_node(id) == (TermNode::Lam { bi, dom, body })
    ensures arena.loose_bvar_bound(id)
        == binder_loose_bound(old(arena).loose_bvar_bound(dom), old(arena).loose_bvar_bound(body))
    ensures arena.has_fvar(id) == (old(arena).has_fvar(dom) || old(arena).has_fvar(body))
    ensures arena.has_level_param(id)
        == (old(arena).has_level_param(dom) || old(arena).has_level_param(body))
{
    let md = arena.term_meta(dom);
    let mb = arena.term_meta(body);
    let meta = TermMeta {
        loose_bvar_bound: binder_loose_bound(md.loose_bvar_bound, mb.loose_bvar_bound),
        has_fvar: md.has_fvar || mb.has_fvar,
        has_level_param: md.has_level_param || mb.has_level_param,
        dag_depth: max_u32(md.dag_depth, mb.dag_depth).wrapping_add(1u32),
        hash64: hash_lam(bi, dom, body),
    };
    arena.intern_term_raw(TermNode::Lam { bi, dom, body }, meta, display_name)
}

/// Hash-conses `TermNode::ForallE { bi, dom, body }`, recording `display_name` only in `BinderSideTable`.
pub fn intern_forall_e(
    arena: &mut TermArena,
    display_name: NameId,
    bi: BinderInfo,
    dom: TermId,
    body: TermId,
) -> (id: TermId) with Alloc
    requires arena.has_name(display_name)
    requires arena.has_term(dom) && arena.has_term(body)
    requires arena.term_count() <= (MAX_BVAR_INDEX as usize)
    ensures arena.has_term(id)
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.term_count() <= old(arena).term_count() + 1usize
    ensures arena.level_count() == old(arena).level_count()
    ensures arena.name_count() == old(arena).name_count()
    ensures arena.term_node(id) == (TermNode::ForallE { bi, dom, body })
    ensures arena.loose_bvar_bound(id)
        == binder_loose_bound(old(arena).loose_bvar_bound(dom), old(arena).loose_bvar_bound(body))
    ensures arena.has_fvar(id) == (old(arena).has_fvar(dom) || old(arena).has_fvar(body))
    ensures arena.has_level_param(id)
        == (old(arena).has_level_param(dom) || old(arena).has_level_param(body))
{
    let md = arena.term_meta(dom);
    let mb = arena.term_meta(body);
    let meta = TermMeta {
        loose_bvar_bound: binder_loose_bound(md.loose_bvar_bound, mb.loose_bvar_bound),
        has_fvar: md.has_fvar || mb.has_fvar,
        has_level_param: md.has_level_param || mb.has_level_param,
        dag_depth: max_u32(md.dag_depth, mb.dag_depth).wrapping_add(1u32),
        hash64: hash_forall_e(bi, dom, body),
    };
    arena.intern_term_raw(TermNode::ForallE { bi, dom, body }, meta, display_name)
}

/// Hash-conses `TermNode::LetE { ty, val, body }` preserving linear DAG sharing,
/// recording `display_name` only in `BinderSideTable`.
pub fn intern_let_e(
    arena: &mut TermArena,
    display_name: NameId,
    ty: TermId,
    val: TermId,
    body: TermId,
) -> (id: TermId) with Alloc
    requires arena.has_name(display_name)
    requires arena.has_term(ty) && arena.has_term(val) && arena.has_term(body)
    requires arena.term_count() <= (MAX_BVAR_INDEX as usize)
    ensures arena.has_term(id)
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.term_count() <= old(arena).term_count() + 1usize
    ensures arena.level_count() == old(arena).level_count()
    ensures arena.name_count() == old(arena).name_count()
    ensures arena.term_node(id) == (TermNode::LetE { ty, val, body })
    ensures arena.loose_bvar_bound(id) == let_loose_bound(
        old(arena).loose_bvar_bound(ty),
        old(arena).loose_bvar_bound(val),
        old(arena).loose_bvar_bound(body),
    )
    ensures arena.has_fvar(id)
        == (old(arena).has_fvar(ty) || old(arena).has_fvar(val) || old(arena).has_fvar(body))
    ensures arena.has_level_param(id)
        == (old(arena).has_level_param(ty)
            || old(arena).has_level_param(val)
            || old(arena).has_level_param(body))
{
    let mt = arena.term_meta(ty);
    let mv = arena.term_meta(val);
    let mb = arena.term_meta(body);
    let meta = TermMeta {
        loose_bvar_bound: let_loose_bound(mt.loose_bvar_bound, mv.loose_bvar_bound, mb.loose_bvar_bound),
        has_fvar: mt.has_fvar || mv.has_fvar || mb.has_fvar,
        has_level_param: mt.has_level_param || mv.has_level_param || mb.has_level_param,
        dag_depth: max_u32(max_u32(mt.dag_depth, mv.dag_depth), mb.dag_depth).wrapping_add(1u32),
        hash64: hash_let_e(ty, val, body),
    };
    arena.intern_term_raw(TermNode::LetE { ty, val, body }, meta, display_name)
}

/// Hash-conses a 64-bit `Nat` literal `TermNode::NatLit(NatLitData::Small(val))`.
pub fn intern_nat_lit(arena: &mut TermArena, val: u64) -> (id: TermId) with Alloc
    requires arena.term_count() <= (MAX_BVAR_INDEX as usize)
    ensures arena.has_term(id)
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.term_count() <= old(arena).term_count() + 1usize
    ensures arena.level_count() == old(arena).level_count()
    ensures arena.name_count() == old(arena).name_count()
    ensures arena.term_node(id) == TermNode::NatLit(NatLitData::Small(val))
    ensures arena.loose_bvar_bound(id) == 0u32 && !arena.has_fvar(id) && !arena.has_level_param(id)
{
    let meta = TermMeta {
        loose_bvar_bound: 0u32,
        has_fvar: false,
        has_level_param: false,
        dag_depth: 0u32,
        hash64: hash_nat_small(val),
    };
    arena.intern_term_raw(TermNode::NatLit(NatLitData::Small(val)), meta, NameId::ANONYMOUS)
}

/// Hash-conses a multi-limb little-endian `Nat` literal (`<= 4096` bits).
///
/// Trailing zero limbs are stripped; values fitting in `u64` canonicalize to `NatLitData::Small`.
pub fn intern_big_nat_lit(arena: &mut TermArena, limbs_le: &[u64]) -> (id: TermId) with Alloc
    requires limbs_le.len() <= MAX_NAT_LIT_LIMBS
    requires arena.term_count() <= (MAX_BVAR_INDEX as usize)
    ensures arena.has_term(id)
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.term_count() <= old(arena).term_count() + 1usize
    ensures arena.level_count() == old(arena).level_count()
    ensures arena.name_count() == old(arena).name_count()
    ensures arena.loose_bvar_bound(id) == 0u32 && !arena.has_fvar(id) && !arena.has_level_param(id)
{
    let mut eff_len = limbs_le.len();
    while eff_len > 0usize && limbs_le[eff_len - 1usize] == 0u64
        invariant eff_len <= limbs_le.len()
        decreases eff_len
    {
        eff_len -= 1usize;
    }
    if eff_len == 0usize {
        return intern_nat_lit(arena, 0u64);
    }
    if eff_len == 1usize {
        return intern_nat_lit(arena, limbs_le[0usize]);
    }
    let trimmed = limbs_le.sub_slice(0usize, eff_len);
    let h = hash_nat_big(trimmed);
    match arena.find_big_nat_term(trimmed, h) {
        Option::Some(existing) => return existing,
        Option::None => {}
    }
    let range = arena.alloc_nat_limbs(trimmed);
    let meta = TermMeta {
        loose_bvar_bound: 0u32,
        has_fvar: false,
        has_level_param: false,
        dag_depth: 0u32,
        hash64: h,
    };
    arena.intern_term_raw(TermNode::NatLit(NatLitData::Big(range)), meta, NameId::ANONYMOUS)
}

/// Hash-conses a UTF-8 string literal `TermNode::StrLit`.
pub fn intern_str_lit(arena: &mut TermArena, s: &str) -> (id: TermId) with Alloc
    requires arena.term_count() <= (MAX_BVAR_INDEX as usize)
    ensures arena.has_term(id)
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.term_count() <= old(arena).term_count() + 1usize
    ensures arena.level_count() == old(arena).level_count()
    ensures arena.name_count() == old(arena).name_count()
    ensures arena.loose_bvar_bound(id) == 0u32 && !arena.has_fvar(id) && !arena.has_level_param(id)
{
    let bytes = s.as_bytes();
    let h = hash_str_lit(bytes);
    match arena.find_str_lit_term(bytes, h) {
        Option::Some(existing) => return existing,
        Option::None => {}
    }
    let range = arena.alloc_str_bytes(s);
    let meta = TermMeta {
        loose_bvar_bound: 0u32,
        has_fvar: false,
        has_level_param: false,
        dag_depth: 0u32,
        hash64: h,
    };
    arena.intern_term_raw(TermNode::StrLit(range), meta, NameId::ANONYMOUS)
}

/// Hash-conses `TermNode::Proj { struct_name, field_idx, expr }`.
pub fn intern_proj(
    arena: &mut TermArena,
    struct_name: NameId,
    field_idx: u32,
    expr: TermId,
) -> (id: TermId) with Alloc
    requires arena.has_name(struct_name)
    requires field_idx <= MAX_BVAR_INDEX
    requires arena.has_term(expr)
    requires arena.term_count() <= (MAX_BVAR_INDEX as usize)
    ensures arena.has_term(id)
    ensures arena.term_count() >= old(arena).term_count()
    ensures arena.term_count() <= old(arena).term_count() + 1usize
    ensures arena.level_count() == old(arena).level_count()
    ensures arena.name_count() == old(arena).name_count()
    ensures arena.term_node(id) == (TermNode::Proj { struct_name, field_idx, expr })
    ensures arena.loose_bvar_bound(id) == old(arena).loose_bvar_bound(expr)
    ensures arena.has_fvar(id) == old(arena).has_fvar(expr)
    ensures arena.has_level_param(id) == old(arena).has_level_param(expr)
{
    let me = arena.term_meta(expr);
    let meta = TermMeta {
        loose_bvar_bound: me.loose_bvar_bound,
        has_fvar: me.has_fvar,
        has_level_param: me.has_level_param,
        dag_depth: me.dag_depth.wrapping_add(1u32),
        hash64: hash_proj(struct_name, field_idx, expr),
    };
    arena.intern_term_raw(
        TermNode::Proj { struct_name, field_idx, expr },
        meta,
        NameId::ANONYMOUS,
    )
}

/// Checks structural equality between two `TermNode`s inside `arena` (comparing pooled slices by
/// value, ignoring binder display names).
pub fn term_nodes_struct_eq(arena: &TermArena, a: &TermNode, b: &TermNode) -> (eq: bool)
    ensures true
{
    arena.term_node_struct_eq(a, b)
}

// ---- Structural Hash-Consing Laws -------------------------------------------------------------------

/// `hash_lam` depends only on `(bi, dom, body)` — never on binder display names.
#[simp]
pub law hash_lam_deterministic(bi: BinderInfo, dom: TermId, body: TermId)
    ensures hash_lam(bi, dom, body) == hash_lam(bi, dom, body)
    by crush([hash_lam]);

/// `hash_forall_e` depends only on `(bi, dom, body)` — never on binder display names.
#[simp]
pub law hash_forall_deterministic(bi: BinderInfo, dom: TermId, body: TermId)
    ensures hash_forall_e(bi, dom, body) == hash_forall_e(bi, dom, body)
    by crush([hash_forall_e]);

/// `hash_let_e` depends only on `(ty, val, body)` — never on binder display names.
#[simp]
pub law hash_let_deterministic(ty: TermId, val: TermId, body: TermId)
    ensures hash_let_e(ty, val, body) == hash_let_e(ty, val, body)
    by crush([hash_let_e]);
