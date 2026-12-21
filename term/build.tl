//! Kernel term builder trait `Build`, term/level destructors, and `TermArena` impl (`term/build.tl`).
//!
//! Single canonical home of `pub trait Build`, `TermView`, `LevelView`, `NatLitView`, and typed
//! destructors (re-exported by `door`).
//!
//! Covers every Lean 4 kernel construct:
//! - universe levels (`Zero`, `Succ`, `Max`, `IMax`, `Param`);
//! - structured names (`Name`, `NameId`);
//! - terms (`Sort`, `BVar`, `FVar`, `Const`, `App`, `Lam`, `ForallE`, `LetE`, `NatLit`, `StrLit`,
//!   `Proj`), keeping `let` sharing linear and storing binder display names in `BinderSideTable`.

use crate::arena::{
    BinderInfo, FVarId, LevelId, LevelNode, LevelRange, LimbRange, MAX_BVAR_INDEX,
    MAX_NAT_LIT_LIMBS, NatLitData, StrRange, TermArena, TermId, TermNode,
};
use crate::debruijn::{DeBruijnErr, shift};
use crate::hashcons::{
    intern_app, intern_big_nat_lit, intern_bvar, intern_const, intern_forall_e, intern_fvar,
    intern_lam, intern_let_e, intern_level_imax, intern_level_max, intern_level_of_nat,
    intern_level_param, intern_level_succ, intern_level_zero, intern_nat_lit, intern_proj,
    intern_sort, intern_str_lit,
};
use crate::names::{Name, NameId};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::Nat;
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use tactics_api::attrs::simp;

// ---- Read-Only Destructor Views (`LevelView`, `NatLitView`, `TermView`) -----------------------------

/// Read-only structural destructor view of a universe level node.
pub enum LevelView {
    /// Universe level `0` (`Prop`).
    Zero,
    /// Successor universe `succ(inner)`.
    Succ(LevelId),
    /// Maximum universe `max(a, b)`.
    Max(LevelId, LevelId),
    /// Impredicative maximum universe `imax(a, b)`.
    IMax(LevelId, LevelId),
    /// Named universe level parameter.
    Param(NameId),
}

impl Copy for LevelView {
    open(pub) fn copy(&self) -> (r: LevelView)
        ensures r == *self
    {
        match self {
            LevelView::Zero => LevelView::Zero,
            LevelView::Succ(a) => LevelView::Succ(a.copy()),
            LevelView::Max(a, b) => LevelView::Max(a.copy(), b.copy()),
            LevelView::IMax(a, b) => LevelView::IMax(a.copy(), b.copy()),
            LevelView::Param(n) => LevelView::Param(n.copy()),
        }
    }
}

impl Clone for LevelView {
    open(pub) fn clone(&self) -> (c: LevelView)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for LevelView {
    open(pub) fn eq(&self, other: &LevelView) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (LevelView::Zero, LevelView::Zero) => true,
            (LevelView::Succ(a), LevelView::Succ(b)) => a.eq(b),
            (LevelView::Max(a1, a2), LevelView::Max(b1, b2)) => a1.eq(b1) && a2.eq(b2),
            (LevelView::IMax(a1, a2), LevelView::IMax(b1, b2)) => a1.eq(b1) && a2.eq(b2),
            (LevelView::Param(a), LevelView::Param(b)) => a.eq(b),
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([LevelView::eq, LevelId::eq_spec, NameId::eq_spec]);
}

/// Read-only view of a natural-number literal payload (`Small(u64)` or pooled LE limbs).
pub enum NatLitView {
    /// Inline unsigned 64-bit natural number literal.
    Small(u64),
    /// Multi-limb little-endian natural number literal (`2..=64` limbs, top limb non-zero).
    Big(LimbRange),
}

impl Copy for NatLitView {
    open(pub) fn copy(&self) -> (r: NatLitView)
        ensures r == *self
    {
        match self {
            NatLitView::Small(v) => NatLitView::Small(*v),
            NatLitView::Big(r) => NatLitView::Big(r.copy()),
        }
    }
}

impl Clone for NatLitView {
    open(pub) fn clone(&self) -> (c: NatLitView)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for NatLitView {
    open(pub) fn eq(&self, other: &NatLitView) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (NatLitView::Small(a), NatLitView::Small(b)) => *a == *b,
            (NatLitView::Big(a), NatLitView::Big(b)) => a.eq(b),
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([NatLitView::eq, LimbRange::eq_spec]);
}

/// Read-only structural destructor view of a hash-consed kernel term.
pub enum TermView {
    /// Bound de Bruijn index `0 <= idx <= MAX_BVAR_INDEX`.
    BVar(u32),
    /// Local free variable handle.
    FVar(FVarId),
    /// Universe sort `Sort level`.
    Sort(LevelId),
    /// Named constant applied to universe level slice `levels`.
    Const {
        /// Interned structured constant name.
        name: NameId,
        /// Universe level argument range.
        levels: LevelRange,
    },
    /// Function application `fun arg`.
    App {
        /// Function subterm.
        fun: TermId,
        /// Argument subterm.
        arg: TermId,
    },
    /// Lambda abstraction `fun (_ : dom) => body` (query display name via `binder_display_name`).
    Lam {
        /// Binder annotation.
        bi: BinderInfo,
        /// Binder domain type.
        dom: TermId,
        /// Lambda body with `BVar(0)` bound.
        body: TermId,
    },
    /// Dependent product `forall (_ : dom), body` (query display name via `binder_display_name`).
    ForallE {
        /// Binder annotation.
        bi: BinderInfo,
        /// Binder domain type.
        dom: TermId,
        /// Codomain with `BVar(0)` bound.
        body: TermId,
    },
    /// First-class `let` binding preserving linear DAG sharing (`let _ : ty := val; body`).
    LetE {
        /// Bound value type.
        ty: TermId,
        /// Bound value expression.
        val: TermId,
        /// Body with `BVar(0)` bound to `val`.
        body: TermId,
    },
    /// Natural-number literal.
    NatLit(NatLitView),
    /// UTF-8 string literal range.
    StrLit(StrRange),
    /// Structure field projection `struct_name.field_idx expr`.
    Proj {
        /// Projected structure type name.
        struct_name: NameId,
        /// Zero-based field index.
        field_idx: u32,
        /// Projected structure expression.
        expr: TermId,
    },
}

impl Copy for TermView {
    open(pub) fn copy(&self) -> (r: TermView)
        ensures r == *self
    {
        match self {
            TermView::BVar(i) => TermView::BVar(*i),
            TermView::FVar(fv) => TermView::FVar(fv.copy()),
            TermView::Sort(l) => TermView::Sort(l.copy()),
            TermView::Const { name, levels } => TermView::Const {
                name: name.copy(),
                levels: levels.copy(),
            },
            TermView::App { fun, arg } => TermView::App {
                fun: fun.copy(),
                arg: arg.copy(),
            },
            TermView::Lam { bi, dom, body } => TermView::Lam {
                bi: bi.copy(),
                dom: dom.copy(),
                body: body.copy(),
            },
            TermView::ForallE { bi, dom, body } => TermView::ForallE {
                bi: bi.copy(),
                dom: dom.copy(),
                body: body.copy(),
            },
            TermView::LetE { ty, val, body } => TermView::LetE {
                ty: ty.copy(),
                val: val.copy(),
                body: body.copy(),
            },
            TermView::NatLit(v) => TermView::NatLit(v.copy()),
            TermView::StrLit(s) => TermView::StrLit(s.copy()),
            TermView::Proj { struct_name, field_idx, expr } => TermView::Proj {
                struct_name: struct_name.copy(),
                field_idx: *field_idx,
                expr: expr.copy(),
            },
        }
    }
}

impl Clone for TermView {
    open(pub) fn clone(&self) -> (c: TermView)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for TermView {
    open(pub) fn eq(&self, other: &TermView) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (TermView::BVar(a), TermView::BVar(b)) => *a == *b,
            (TermView::FVar(a), TermView::FVar(b)) => a.eq(b),
            (TermView::Sort(a), TermView::Sort(b)) => a.eq(b),
            (
                TermView::Const { name: n1, levels: l1 },
                TermView::Const { name: n2, levels: l2 },
            ) => n1.eq(n2) && l1.eq(l2),
            (
                TermView::App { fun: f1, arg: a1 },
                TermView::App { fun: f2, arg: a2 },
            ) => f1.eq(f2) && a1.eq(a2),
            (
                TermView::Lam { bi: b1, dom: d1, body: e1 },
                TermView::Lam { bi: b2, dom: d2, body: e2 },
            ) => b1.eq(b2) && d1.eq(d2) && e1.eq(e2),
            (
                TermView::ForallE { bi: b1, dom: d1, body: e1 },
                TermView::ForallE { bi: b2, dom: d2, body: e2 },
            ) => b1.eq(b2) && d1.eq(d2) && e1.eq(e2),
            (
                TermView::LetE { ty: t1, val: v1, body: e1 },
                TermView::LetE { ty: t2, val: v2, body: e2 },
            ) => t1.eq(t2) && v1.eq(v2) && e1.eq(e2),
            (TermView::NatLit(a), TermView::NatLit(b)) => a.eq(b),
            (TermView::StrLit(a), TermView::StrLit(b)) => a.eq(b),
            (
                TermView::Proj { struct_name: s1, field_idx: i1, expr: e1 },
                TermView::Proj { struct_name: s2, field_idx: i2, expr: e2 },
            ) => s1.eq(s2) && *i1 == *i2 && e1.eq(e2),
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([
        TermView::eq,
        FVarId::eq_spec,
        LevelId::eq_spec,
        NameId::eq_spec,
        LevelRange::eq_spec,
        TermId::eq_spec,
        BinderInfo::eq_spec,
        NatLitView::eq_spec,
        StrRange::eq_spec,
    ]);
}

// ---- `pub trait Build` (re-exported by `door`) ------------------------------------------------------

/// Kernel term constructor and destructor interface over a hash-consed term arena.
///
/// Defined once in `term/build` and re-exported by `door`. Tactics, translators, and
/// reflective quote builders construct and inspect kernel terms through `Build`.
pub trait Build {
    /// Effect row required to allocate/intern new nodes (`Alloc` on `TermArena`).
    effect E;

    // -- Ghost Validity & Capacity Predicates ---------------------------------------------------------

    /// Ghost predicate: whether `id` is a valid interned `NameId` in `self`.
    ghost fn valid_name(&self, id: NameId) -> bool;

    /// Ghost predicate: whether `id` is a valid interned `LevelId` in `self`.
    ghost fn valid_level(&self, id: LevelId) -> bool;

    /// Ghost predicate: whether `id` is a valid interned `TermId` in `self`.
    ghost fn valid_term(&self, id: TermId) -> bool;

    /// Ghost predicate: whether `range` is a valid universe-level argument slice in `self`.
    ghost fn valid_level_range(&self, range: LevelRange) -> bool;

    /// Ghost predicate: whether `range` is a valid multi-limb `Nat` literal slice in `self`.
    ghost fn valid_limb_range(&self, range: LimbRange) -> bool;

    /// Ghost predicate: whether `range` is a valid UTF-8 string literal slice in `self`.
    ghost fn valid_str_range(&self, range: StrRange) -> bool;

    /// Ghost predicate: whether `self` has remaining 32-bit slot headroom for `extra` new nodes.
    ghost fn has_capacity(&self, extra: usize) -> bool;

    /// Monotonicity of `has_capacity`: room for `hi` nodes implies room for any `lo <= hi`.
    law has_capacity_mono(b: &Self, lo: usize, hi: usize)
        requires lo <= hi && b.has_capacity(hi)
        ensures b.has_capacity(lo);

    // -- Structured Name Builders ---------------------------------------------------------------------

    /// Interns an owned structured `Name` into `self`.
    fn intern_name(&mut self, name: &Name) -> (id: NameId) with Self::E
        requires self.has_capacity(name.depth())
        ensures self.valid_name(id);

    /// Interns `Name.str(parent, seg)` into `self`.
    fn name_str(&mut self, parent: NameId, seg: &str) -> (id: NameId) with Self::E
        requires self.valid_name(parent) && self.has_capacity(1usize)
        ensures self.valid_name(id)
        ensures forall k: usize {
            (k < usize::MAX && old(self).has_capacity(k + 1usize)) ==> self.has_capacity(k)
        };

    /// Interns `Name.num(parent, n)` into `self`.
    fn name_num(&mut self, parent: NameId, n: u64) -> (id: NameId) with Self::E
        requires self.valid_name(parent) && self.has_capacity(1usize)
        ensures self.valid_name(id)
        ensures forall k: usize {
            (k < usize::MAX && old(self).has_capacity(k + 1usize)) ==> self.has_capacity(k)
        };

    // -- Universe Level Builders ----------------------------------------------------------------------

    /// Returns `Level.zero` (`Prop`'s universe level).
    fn level_zero(&mut self) -> (id: LevelId) with Self::E
        ensures self.valid_level(id) && self.level_view(id) == LevelView::Zero
        ensures forall k: usize { old(self).has_capacity(k) ==> self.has_capacity(k) };

    /// Constructs `Level.succ(inner)`.
    fn level_succ(&mut self, inner: LevelId) -> (id: LevelId) with Self::E
        requires self.valid_level(inner) && self.has_capacity(1usize)
        ensures self.valid_level(id) && self.level_view(id) == LevelView::Succ(inner)
        ensures forall k: usize {
            (k < usize::MAX && old(self).has_capacity(k + 1usize)) ==> self.has_capacity(k)
        };

    /// Constructs `Level.max(a, b)`.
    fn level_max(&mut self, a: LevelId, b: LevelId) -> (id: LevelId) with Self::E
        requires self.valid_level(a) && self.valid_level(b) && self.has_capacity(1usize)
        ensures self.valid_level(id) && self.level_view(id) == LevelView::Max(a, b)
        ensures forall k: usize {
            (k < usize::MAX && old(self).has_capacity(k + 1usize)) ==> self.has_capacity(k)
        };

    /// Constructs `Level.imax(a, b)`.
    fn level_imax(&mut self, a: LevelId, b: LevelId) -> (id: LevelId) with Self::E
        requires self.valid_level(a) && self.valid_level(b) && self.has_capacity(1usize)
        ensures self.valid_level(id) && self.level_view(id) == LevelView::IMax(a, b)
        ensures forall k: usize {
            (k < usize::MAX && old(self).has_capacity(k + 1usize)) ==> self.has_capacity(k)
        };

    /// Constructs `Level.param(name)`.
    fn level_param(&mut self, name: NameId) -> (id: LevelId) with Self::E
        requires self.valid_name(name) && self.has_capacity(1usize)
        ensures self.valid_level(id) && self.level_view(id) == LevelView::Param(name)
        ensures forall k: usize {
            (k < usize::MAX && old(self).has_capacity(k + 1usize)) ==> self.has_capacity(k)
        };

    /// Constructs concrete universe level `succ^n(zero)`.
    fn level_of_nat(&mut self, n: u32) -> (id: LevelId) with Self::E
        requires self.has_capacity(n as usize)
        ensures self.valid_level(id);

    // -- Kernel Term Builders -------------------------------------------------------------------------

    /// Constructs `Sort level`.
    fn sort(&mut self, level: LevelId) -> (id: TermId) with Self::E
        requires self.valid_level(level) && self.has_capacity(1usize)
        ensures self.valid_term(id) && self.term_view(id) == TermView::Sort(level)
        ensures forall t: TermId { old(self).valid_term(t) ==> self.valid_term(t) }
        ensures forall k: usize {
            (k < usize::MAX && old(self).has_capacity(k + 1usize)) ==> self.has_capacity(k)
        };

    /// Constructs `BVar(idx)` (`0 <= idx <= MAX_BVAR_INDEX`).
    fn bvar(&mut self, idx: u32) -> (id: TermId) with Self::E
        requires idx <= MAX_BVAR_INDEX && self.has_capacity(1usize)
        ensures self.valid_term(id) && self.term_view(id) == TermView::BVar(idx)
        ensures forall t: TermId { old(self).valid_term(t) ==> self.valid_term(t) }
        ensures forall k: usize {
            (k < usize::MAX && old(self).has_capacity(k + 1usize)) ==> self.has_capacity(k)
        };

    /// Constructs `FVar(fv)`.
    fn fvar(&mut self, fv: FVarId) -> (id: TermId) with Self::E
        requires self.has_capacity(1usize)
        ensures self.valid_term(id) && self.term_view(id) == TermView::FVar(fv)
        ensures forall t: TermId { old(self).valid_term(t) ==> self.valid_term(t) }
        ensures forall k: usize {
            (k < usize::MAX && old(self).has_capacity(k + 1usize)) ==> self.has_capacity(k)
        };

    /// Constructs `Const { name, levels }`.
    fn const_term(&mut self, name: NameId, levels: &[LevelId]) -> (id: TermId) with Self::E
        requires self.valid_name(name) && self.has_capacity(1usize)
        requires forall i in 0usize..levels.len() { self.valid_level(levels[i]) }
        ensures self.valid_term(id)
        ensures forall t: TermId { old(self).valid_term(t) ==> self.valid_term(t) }
        ensures forall k: usize {
            (k < usize::MAX && old(self).has_capacity(k + 1usize)) ==> self.has_capacity(k)
        };

    /// Constructs function application `App { fun, arg }`.
    fn app(&mut self, fun: TermId, arg: TermId) -> (id: TermId) with Self::E
        requires self.valid_term(fun) && self.valid_term(arg) && self.has_capacity(1usize)
        ensures self.valid_term(id) && self.term_view(id) == (TermView::App { fun, arg })
        ensures forall t: TermId { old(self).valid_term(t) ==> self.valid_term(t) }
        ensures forall k: usize {
            (k < usize::MAX && old(self).has_capacity(k + 1usize)) ==> self.has_capacity(k)
        };

    /// Constructs lambda abstraction `Lam { bi, dom, body }`, storing `name` in the side table only.
    fn lam(
        &mut self,
        name: NameId,
        bi: BinderInfo,
        dom: TermId,
        body: TermId,
    ) -> (id: TermId) with Self::E
        requires self.valid_name(name) && self.valid_term(dom) && self.valid_term(body)
        requires self.has_capacity(1usize)
        ensures self.valid_term(id) && self.term_view(id) == (TermView::Lam { bi, dom, body })
        ensures forall t: TermId { old(self).valid_term(t) ==> self.valid_term(t) }
        ensures forall k: usize {
            (k < usize::MAX && old(self).has_capacity(k + 1usize)) ==> self.has_capacity(k)
        };

    /// Constructs dependent product `ForallE { bi, dom, body }`, storing `name` in the side table only.
    fn forall_e(
        &mut self,
        name: NameId,
        bi: BinderInfo,
        dom: TermId,
        body: TermId,
    ) -> (id: TermId) with Self::E
        requires self.valid_name(name) && self.valid_term(dom) && self.valid_term(body)
        requires self.has_capacity(1usize)
        ensures self.valid_term(id) && self.term_view(id) == (TermView::ForallE { bi, dom, body })
        ensures forall t: TermId { old(self).valid_term(t) ==> self.valid_term(t) }
        ensures forall k: usize {
            (k < usize::MAX && old(self).has_capacity(k + 1usize)) ==> self.has_capacity(k)
        };

    /// Constructs first-class `let` binding `LetE { ty, val, body }`, storing `name` in the side table only.
    fn let_e(
        &mut self,
        name: NameId,
        ty: TermId,
        val: TermId,
        body: TermId,
    ) -> (id: TermId) with Self::E
        requires self.valid_name(name)
        requires self.valid_term(ty) && self.valid_term(val) && self.valid_term(body)
        requires self.has_capacity(1usize)
        ensures self.valid_term(id) && self.term_view(id) == (TermView::LetE { ty, val, body })
        ensures forall t: TermId { old(self).valid_term(t) ==> self.valid_term(t) }
        ensures forall k: usize {
            (k < usize::MAX && old(self).has_capacity(k + 1usize)) ==> self.has_capacity(k)
        };

    /// Constructs inline 64-bit `Nat` literal `NatLit(Small(val))`.
    fn nat_lit(&mut self, val: u64) -> (id: TermId) with Self::E
        requires self.has_capacity(1usize)
        ensures self.valid_term(id) && self.term_view(id) == TermView::NatLit(NatLitView::Small(val))
        ensures forall t: TermId { old(self).valid_term(t) ==> self.valid_term(t) }
        ensures forall k: usize {
            (k < usize::MAX && old(self).has_capacity(k + 1usize)) ==> self.has_capacity(k)
        };

    /// Constructs multi-limb little-endian `Nat` literal (`<= 4096` bits).
    fn big_nat_lit(&mut self, limbs_le: &[u64]) -> (id: TermId) with Self::E
        requires limbs_le.len() <= MAX_NAT_LIT_LIMBS && self.has_capacity(1usize)
        ensures self.valid_term(id)
        ensures forall t: TermId { old(self).valid_term(t) ==> self.valid_term(t) }
        ensures forall k: usize {
            (k < usize::MAX && old(self).has_capacity(k + 1usize)) ==> self.has_capacity(k)
        };

    /// Constructs UTF-8 string literal `StrLit`.
    fn str_lit(&mut self, s: &str) -> (id: TermId) with Self::E
        requires self.has_capacity(1usize)
        ensures self.valid_term(id)
        ensures forall t: TermId { old(self).valid_term(t) ==> self.valid_term(t) }
        ensures forall k: usize {
            (k < usize::MAX && old(self).has_capacity(k + 1usize)) ==> self.has_capacity(k)
        };

    /// Constructs structure field projection `Proj { struct_name, field_idx, expr }`.
    fn proj(
        &mut self,
        struct_name: NameId,
        field_idx: u32,
        expr: TermId,
    ) -> (id: TermId) with Self::E
        requires self.valid_name(struct_name) && field_idx <= MAX_BVAR_INDEX
        requires self.valid_term(expr) && self.has_capacity(1usize)
        ensures self.valid_term(id)
        ensures self.term_view(id) == (TermView::Proj { struct_name, field_idx, expr })
        ensures forall t: TermId { old(self).valid_term(t) ==> self.valid_term(t) }
        ensures forall k: usize {
            (k < usize::MAX && old(self).has_capacity(k + 1usize)) ==> self.has_capacity(k)
        };

    // -- Read-Only Destructors & O(1) Metadata Queries ------------------------------------------------

    /// Structural destructor view of universe level `id`.
    fn level_view(&self, id: LevelId) -> LevelView
        requires self.valid_level(id);

    /// Structural destructor view of term `id`.
    fn term_view(&self, id: TermId) -> TermView
        requires self.valid_term(id);

    /// Borrows the universe-level argument slice referenced by `TermView::Const`.
    fn level_slice(&self, range: LevelRange) -> &[LevelId]
        requires self.valid_level_range(range);

    /// Borrows the little-endian 64-bit limbs referenced by `NatLitView::Big`.
    fn nat_limbs(&self, range: LimbRange) -> &[u64]
        requires self.valid_limb_range(range);

    /// Borrows the validated UTF-8 bytes referenced by `TermView::StrLit`.
    fn str_bytes(&self, range: StrRange) -> &[u8]
        requires self.valid_str_range(range);

    /// Returns the binder display name from the side table (`NameId::ANONYMOUS` if unnamed).
    fn binder_display_name(&self, id: TermId) -> NameId
        requires self.valid_term(id);

    /// O(1) strict upper bound on loose de Bruijn indices in `id` (`0` iff closed).
    fn loose_bvar_bound(&self, id: TermId) -> u32
        requires self.valid_term(id);

    /// O(1) predicate: whether `id` contains any `TermView::FVar`.
    fn has_fvar(&self, id: TermId) -> bool
        requires self.valid_term(id);

    /// O(1) predicate: whether `id` mentions any universe level parameter.
    fn has_level_param(&self, id: TermId) -> bool
        requires self.valid_term(id);

    // -- Default Convenience Builders & Typed Single-Constructor Destructors --------------------------

    /// Constructs `Prop = Sort 0`.
    fn prop(&mut self) -> (id: TermId) with Self::E
        requires self.has_capacity(1usize)
        ensures self.valid_term(id)
    {
        let u0 = self.level_zero();
        self.sort(u0)
    }

    /// Constructs `Type 0 = Sort 1`.
    fn type0(&mut self) -> (id: TermId) with Self::E
        requires self.has_capacity(3usize)
        ensures self.valid_term(id)
    {
        let u0 = self.level_zero();
        let u1 = self.level_succ(u0);
        self.sort(u1)
    }

    /// Applies `head` left-associatively to every argument in `args`.
    fn app_many(&mut self, head: TermId, args: &[TermId]) -> (id: TermId) with Self::E
        requires self.valid_term(head) && self.has_capacity(args.len())
        requires forall i in 0usize..args.len() { self.valid_term(args[i]) }
        ensures self.valid_term(id)
    {
        let mut cur = head;
        for i in 0usize..args.len()
            invariant self.valid_term(cur)
            invariant self.has_capacity(args.len() - i)
            invariant forall j in i..args.len() { self.valid_term(args[j]) }
        {
            cur = self.app(cur, args[i]);
        }
        cur
    }

    /// O(1) predicate: whether `id` contains any loose de Bruijn index.
    fn has_bvar(&self, id: TermId) -> (b: bool)
        requires self.valid_term(id)
        ensures b <==> (self.loose_bvar_bound(id) > 0u32)
    {
        self.loose_bvar_bound(id) > 0u32
    }

    /// Destructures `TermView::Sort(level)`.
    fn as_sort(&self, id: TermId) -> (r: Option<LevelId>)
        requires self.valid_term(id)
        ensures match (self.term_view(id), r) {
            (TermView::Sort(l), Option::Some(out)) => out == l,
            (TermView::Sort(_), Option::None) => false,
            (_, Option::None) => true,
            (_, Option::Some(_)) => false,
        }
    {
        match self.term_view(id) {
            TermView::Sort(l) => Option::Some(l),
            _ => Option::None,
        }
    }

    /// Destructures `TermView::BVar(idx)`.
    fn as_bvar(&self, id: TermId) -> (r: Option<u32>)
        requires self.valid_term(id)
        ensures match (self.term_view(id), r) {
            (TermView::BVar(i), Option::Some(out)) => out == i,
            (TermView::BVar(_), Option::None) => false,
            (_, Option::None) => true,
            (_, Option::Some(_)) => false,
        }
    {
        match self.term_view(id) {
            TermView::BVar(i) => Option::Some(i),
            _ => Option::None,
        }
    }

    /// Destructures `TermView::FVar(fv)`.
    fn as_fvar(&self, id: TermId) -> (r: Option<FVarId>)
        requires self.valid_term(id)
        ensures match (self.term_view(id), r) {
            (TermView::FVar(fv), Option::Some(out)) => out == fv,
            (TermView::FVar(_), Option::None) => false,
            (_, Option::None) => true,
            (_, Option::Some(_)) => false,
        }
    {
        match self.term_view(id) {
            TermView::FVar(fv) => Option::Some(fv),
            _ => Option::None,
        }
    }

    /// Destructures `TermView::Const { name, levels }`.
    fn as_const(&self, id: TermId) -> (r: Option<(NameId, LevelRange)>)
        requires self.valid_term(id)
        ensures match (self.term_view(id), r) {
            (TermView::Const { name, levels }, Option::Some((n, ls))) => n == name && ls == levels,
            (TermView::Const { name: _, levels: _ }, Option::None) => false,
            (_, Option::None) => true,
            (_, Option::Some(_)) => false,
        }
    {
        match self.term_view(id) {
            TermView::Const { name, levels } => Option::Some((name, levels)),
            _ => Option::None,
        }
    }

    /// Destructures `TermView::App { fun, arg }`.
    fn as_app(&self, id: TermId) -> (r: Option<(TermId, TermId)>)
        requires self.valid_term(id)
        ensures match (self.term_view(id), r) {
            (TermView::App { fun, arg }, Option::Some((f, a))) => f == fun && a == arg,
            (TermView::App { fun: _, arg: _ }, Option::None) => false,
            (_, Option::None) => true,
            (_, Option::Some(_)) => false,
        }
    {
        match self.term_view(id) {
            TermView::App { fun, arg } => Option::Some((fun, arg)),
            _ => Option::None,
        }
    }

    /// Destructures `TermView::Lam { bi, dom, body }`.
    fn as_lam(&self, id: TermId) -> (r: Option<(BinderInfo, TermId, TermId)>)
        requires self.valid_term(id)
        ensures match (self.term_view(id), r) {
            (TermView::Lam { bi, dom, body }, Option::Some((b, d, e))) => b == bi && d == dom && e == body,
            (TermView::Lam { bi: _, dom: _, body: _ }, Option::None) => false,
            (_, Option::None) => true,
            (_, Option::Some(_)) => false,
        }
    {
        match self.term_view(id) {
            TermView::Lam { bi, dom, body } => Option::Some((bi, dom, body)),
            _ => Option::None,
        }
    }

    /// Destructures `TermView::ForallE { bi, dom, body }`.
    fn as_forall(&self, id: TermId) -> (r: Option<(BinderInfo, TermId, TermId)>)
        requires self.valid_term(id)
        ensures match (self.term_view(id), r) {
            (TermView::ForallE { bi, dom, body }, Option::Some((b, d, e))) => b == bi && d == dom && e == body,
            (TermView::ForallE { bi: _, dom: _, body: _ }, Option::None) => false,
            (_, Option::None) => true,
            (_, Option::Some(_)) => false,
        }
    {
        match self.term_view(id) {
            TermView::ForallE { bi, dom, body } => Option::Some((bi, dom, body)),
            _ => Option::None,
        }
    }

    /// Destructures `TermView::LetE { ty, val, body }`.
    fn as_let(&self, id: TermId) -> (r: Option<(TermId, TermId, TermId)>)
        requires self.valid_term(id)
        ensures match (self.term_view(id), r) {
            (TermView::LetE { ty, val, body }, Option::Some((t, v, b))) => t == ty && v == val && b == body,
            (TermView::LetE { ty: _, val: _, body: _ }, Option::None) => false,
            (_, Option::None) => true,
            (_, Option::Some(_)) => false,
        }
    {
        match self.term_view(id) {
            TermView::LetE { ty, val, body } => Option::Some((ty, val, body)),
            _ => Option::None,
        }
    }

    /// Destructures `TermView::NatLit(v)`.
    fn as_nat_lit(&self, id: TermId) -> (r: Option<NatLitView>)
        requires self.valid_term(id)
        ensures match (self.term_view(id), r) {
            (TermView::NatLit(v), Option::Some(out)) => out == v,
            (TermView::NatLit(_), Option::None) => false,
            (_, Option::None) => true,
            (_, Option::Some(_)) => false,
        }
    {
        match self.term_view(id) {
            TermView::NatLit(v) => Option::Some(v),
            _ => Option::None,
        }
    }

    /// Destructures `TermView::StrLit(s)`.
    fn as_str_lit(&self, id: TermId) -> (r: Option<StrRange>)
        requires self.valid_term(id)
        ensures match (self.term_view(id), r) {
            (TermView::StrLit(s), Option::Some(out)) => out == s,
            (TermView::StrLit(_), Option::None) => false,
            (_, Option::None) => true,
            (_, Option::Some(_)) => false,
        }
    {
        match self.term_view(id) {
            TermView::StrLit(s) => Option::Some(s),
            _ => Option::None,
        }
    }

    /// Destructures `TermView::Proj { struct_name, field_idx, expr }`.
    fn as_proj(&self, id: TermId) -> (r: Option<(NameId, u32, TermId)>)
        requires self.valid_term(id)
        ensures match (self.term_view(id), r) {
            (TermView::Proj { struct_name, field_idx, expr }, Option::Some((s, i, e))) => {
                s == struct_name && i == field_idx && e == expr
            }
            (TermView::Proj { struct_name: _, field_idx: _, expr: _ }, Option::None) => false,
            (_, Option::None) => true,
            (_, Option::Some(_)) => false,
        }
    {
        match self.term_view(id) {
            TermView::Proj { struct_name, field_idx, expr } => Option::Some((struct_name, field_idx, expr)),
            _ => Option::None,
        }
    }
}

// ---- `impl Build for TermArena` ---------------------------------------------------------------------

impl Build for TermArena {
    effect E = Alloc;

    open(pub) ghost fn valid_name(&self, id: NameId) -> bool {
        self.has_name(id)
    }

    open(pub) ghost fn valid_level(&self, id: LevelId) -> bool {
        self.has_level(id)
    }

    open(pub) ghost fn valid_term(&self, id: TermId) -> bool {
        self.has_term(id)
    }

    ghost fn valid_level_range(&self, range: LevelRange) -> bool {
        TermArena::valid_level_range(self, range)
    }

    ghost fn valid_limb_range(&self, range: LimbRange) -> bool {
        TermArena::valid_limb_range(self, range)
    }

    ghost fn valid_str_range(&self, range: StrRange) -> bool {
        TermArena::valid_str_range(self, range)
    }

    open(pub) ghost fn has_capacity(&self, extra: usize) -> bool {
        ((self.name_count() as Nat) + (extra as Nat) <= ((MAX_BVAR_INDEX as Nat) + 1))
            && ((self.level_count() as Nat) + (extra as Nat) <= ((MAX_BVAR_INDEX as Nat) + 1))
            && ((self.term_count() as Nat) + (extra as Nat) <= ((MAX_BVAR_INDEX as Nat) + 1))
    }

    law has_capacity_mono(b, lo, hi) by crush([Self::has_capacity]);

    fn intern_name(&mut self, name: &Name) -> (id: NameId) with Alloc {
        TermArena::intern_name(self, name)
    }

    fn name_str(&mut self, parent: NameId, seg: &str) -> (id: NameId) with Alloc {
        TermArena::intern_name_str(self, parent, seg)
    }

    fn name_num(&mut self, parent: NameId, n: u64) -> (id: NameId) with Alloc {
        TermArena::intern_name_num(self, parent, n)
    }

    fn level_zero(&mut self) -> (id: LevelId) with Alloc {
        intern_level_zero()
    }

    fn level_succ(&mut self, inner: LevelId) -> (id: LevelId) with Alloc {
        intern_level_succ(self, inner)
    }

    fn level_max(&mut self, a: LevelId, b: LevelId) -> (id: LevelId) with Alloc {
        intern_level_max(self, a, b)
    }

    fn level_imax(&mut self, a: LevelId, b: LevelId) -> (id: LevelId) with Alloc {
        intern_level_imax(self, a, b)
    }

    fn level_param(&mut self, name: NameId) -> (id: LevelId) with Alloc {
        intern_level_param(self, name)
    }

    fn level_of_nat(&mut self, n: u32) -> (id: LevelId) with Alloc {
        intern_level_of_nat(self, n)
    }

    fn sort(&mut self, level: LevelId) -> (id: TermId) with Alloc {
        intern_sort(self, level)
    }

    fn bvar(&mut self, idx: u32) -> (id: TermId) with Alloc {
        intern_bvar(self, idx)
    }

    fn fvar(&mut self, fv: FVarId) -> (id: TermId) with Alloc {
        intern_fvar(self, fv)
    }

    fn const_term(&mut self, name: NameId, levels: &[LevelId]) -> (id: TermId) with Alloc {
        intern_const(self, name, levels)
    }

    fn app(&mut self, fun: TermId, arg: TermId) -> (id: TermId) with Alloc {
        intern_app(self, fun, arg)
    }

    fn lam(
        &mut self,
        name: NameId,
        bi: BinderInfo,
        dom: TermId,
        body: TermId,
    ) -> (id: TermId) with Alloc {
        intern_lam(self, name, bi, dom, body)
    }

    fn forall_e(
        &mut self,
        name: NameId,
        bi: BinderInfo,
        dom: TermId,
        body: TermId,
    ) -> (id: TermId) with Alloc {
        intern_forall_e(self, name, bi, dom, body)
    }

    fn let_e(
        &mut self,
        name: NameId,
        ty: TermId,
        val: TermId,
        body: TermId,
    ) -> (id: TermId) with Alloc {
        intern_let_e(self, name, ty, val, body)
    }

    fn nat_lit(&mut self, val: u64) -> (id: TermId) with Alloc {
        intern_nat_lit(self, val)
    }

    fn big_nat_lit(&mut self, limbs_le: &[u64]) -> (id: TermId) with Alloc {
        intern_big_nat_lit(self, limbs_le)
    }

    fn str_lit(&mut self, s: &str) -> (id: TermId) with Alloc {
        intern_str_lit(self, s)
    }

    fn proj(
        &mut self,
        struct_name: NameId,
        field_idx: u32,
        expr: TermId,
    ) -> (id: TermId) with Alloc {
        intern_proj(self, struct_name, field_idx, expr)
    }

    fn level_view(&self, id: LevelId) -> LevelView {
        match self.level_node(id) {
            LevelNode::Zero => LevelView::Zero,
            LevelNode::Succ(a) => LevelView::Succ(a),
            LevelNode::Max(a, b) => LevelView::Max(a, b),
            LevelNode::IMax(a, b) => LevelView::IMax(a, b),
            LevelNode::Param(n) => LevelView::Param(n),
        }
    }

    fn term_view(&self, id: TermId) -> TermView {
        match self.term_node(id) {
            TermNode::BVar(i) => TermView::BVar(i),
            TermNode::FVar(fv) => TermView::FVar(fv),
            TermNode::Sort(l) => TermView::Sort(l),
            TermNode::Const { name, levels } => TermView::Const { name, levels },
            TermNode::App { fun, arg } => TermView::App { fun, arg },
            TermNode::Lam { bi, dom, body } => TermView::Lam { bi, dom, body },
            TermNode::ForallE { bi, dom, body } => TermView::ForallE { bi, dom, body },
            TermNode::LetE { ty, val, body } => TermView::LetE { ty, val, body },
            TermNode::NatLit(NatLitData::Small(v)) => TermView::NatLit(NatLitView::Small(v)),
            TermNode::NatLit(NatLitData::Big(r)) => TermView::NatLit(NatLitView::Big(r)),
            TermNode::StrLit(s) => TermView::StrLit(s),
            TermNode::Proj { struct_name, field_idx, expr } => TermView::Proj {
                struct_name,
                field_idx,
                expr,
            },
        }
    }

    fn level_slice(&self, range: LevelRange) -> &[LevelId] {
        TermArena::level_slice(self, range)
    }

    fn nat_limbs(&self, range: LimbRange) -> &[u64] {
        TermArena::nat_limbs(self, range)
    }

    fn str_bytes(&self, range: StrRange) -> &[u8] {
        TermArena::str_lit_bytes(self, range)
    }

    fn binder_display_name(&self, id: TermId) -> NameId {
        TermArena::binder_display_name(self, id)
    }

    fn loose_bvar_bound(&self, id: TermId) -> u32 {
        TermArena::loose_bvar_bound(self, id)
    }

    fn has_fvar(&self, id: TermId) -> bool {
        TermArena::has_fvar(self, id)
    }

    fn has_level_param(&self, id: TermId) -> bool {
        TermArena::has_level_param(self, id)
    }

    fn has_bvar(&self, id: TermId) -> (b: bool)
        ensures b <==> (self.loose_bvar_bound(id) > 0u32)
    {
        TermArena::has_bvar(self, id)
    }
}

// ---- Non-Dependent Arrow & Telescope Destructors ----------------------------------------------------

/// Constructs a non-dependent function type `dom -> cod` in `arena`, shifting loose de Bruijn
/// indices in `cod` by `+1` under the anonymous binder.
pub fn mk_arrow(
    arena: &mut TermArena,
    dom: TermId,
    cod: TermId,
) -> (r: Result<TermId, DeBruijnErr>) with Alloc
    requires arena.has_term(dom) && arena.has_term(cod)
    requires arena.term_count() <= (MAX_BVAR_INDEX as usize)
    ensures match r {
        Result::Ok(out) => arena.has_term(out),
        Result::Err(_) => true,
    }
{
    let lifted = shift(arena, cod, 1u32, 0u32)?;
    if arena.term_count() > (MAX_BVAR_INDEX as usize) {
        return Result::Err(DeBruijnErr::ArenaCapacityExceeded);
    }
    Result::Ok(intern_forall_e(arena, NameId::ANONYMOUS, BinderInfo::Default, dom, lifted))
}

/// Unfolds a nested application spine `(((head a0) a1) .. an)` into `(head, [a0, a1, .., an])`.
pub fn unfold_apps<B: Build>(b: &B, id: TermId) -> (out: (TermId, Vec<TermId>)) with Alloc + div
    requires b.valid_term(id)
    ensures b.valid_term(out.0)
    ensures b.as_app(out.0).is_none()
{
    let mut args: Vec<TermId> = Vec::new();
    let mut cur = id;
    while let Option::Some((fun, arg)) = b.as_app(cur)
        invariant b.valid_term(cur)
    {
        args.push(arg);
        cur = fun;
    }
    let mut lo: usize = 0usize;
    let mut hi: usize = args.len();
    while lo + 1usize < hi
        invariant lo <= hi && hi <= args.len()
        decreases hi - lo
    {
        hi -= 1usize;
        args.swap(lo, hi);
        lo += 1usize;
    }
    (cur, args)
}

/// Returns the non-application head of an application spine `(((head a0) ..) an)` without allocating.
pub fn app_head<B: Build>(b: &B, id: TermId) -> (head: TermId) with div
    requires b.valid_term(id)
    ensures b.valid_term(head) && b.as_app(head).is_none()
{
    let mut cur = id;
    while let Option::Some((fun, _)) = b.as_app(cur) {
        cur = fun;
    }
    cur
}

/// Counts the number of top-level arguments in an application spine without allocating.
pub fn app_arity<B: Build>(b: &B, id: TermId) -> (n: usize) with div
    requires b.valid_term(id)
    ensures true
{
    let mut cur = id;
    let mut count: usize = 0usize;
    while let Option::Some((fun, _)) = b.as_app(cur) {
        cur = fun;
        count = count.wrapping_add(1usize);
    }
    count
}

/// Unfolds a leading telescope of `ForallE` binders into `(binders, body)`.
pub fn unfold_foralls<B: Build>(
    b: &B,
    id: TermId,
) -> (out: (Vec<(BinderInfo, TermId)>, TermId)) with Alloc + div
    requires b.valid_term(id)
    ensures b.valid_term(out.1) && b.as_forall(out.1).is_none()
{
    let mut binders: Vec<(BinderInfo, TermId)> = Vec::new();
    let mut cur = id;
    while let Option::Some((bi, dom, body)) = b.as_forall(cur)
        invariant b.valid_term(cur)
    {
        binders.push((bi, dom));
        cur = body;
    }
    (binders, cur)
}

/// Unfolds a leading telescope of `Lam` binders into `(binders, body)`.
pub fn unfold_lams<B: Build>(
    b: &B,
    id: TermId,
) -> (out: (Vec<(BinderInfo, TermId)>, TermId)) with Alloc + div
    requires b.valid_term(id)
    ensures b.valid_term(out.1) && b.as_lam(out.1).is_none()
{
    let mut binders: Vec<(BinderInfo, TermId)> = Vec::new();
    let mut cur = id;
    while let Option::Some((bi, dom, body)) = b.as_lam(cur)
        invariant b.valid_term(cur)
    {
        binders.push((bi, dom));
        cur = body;
    }
    (binders, cur)
}

// ---- Destructor Round-Trip Laws ---------------------------------------------------------------------

/// `as_sort` recovers `level` iff `term_view(id) == TermView::Sort(level)`.
#[simp]
pub law as_sort_iff<B: Build>(b: &B, id: TermId, level: LevelId)
    requires b.valid_term(id)
    ensures (b.as_sort(id) == Option::Some(level)) <==> (b.term_view(id) == TermView::Sort(level))
    by crush([B::as_sort]);

/// `as_bvar` recovers `idx` iff `term_view(id) == TermView::BVar(idx)`.
#[simp]
pub law as_bvar_iff<B: Build>(b: &B, id: TermId, idx: u32)
    requires b.valid_term(id)
    ensures (b.as_bvar(id) == Option::Some(idx)) <==> (b.term_view(id) == TermView::BVar(idx))
    by crush([B::as_bvar]);

/// `as_app` recovers `(fun, arg)` iff `term_view(id) == TermView::App { fun, arg }`.
#[simp]
pub law as_app_iff<B: Build>(b: &B, id: TermId, fun: TermId, arg: TermId)
    requires b.valid_term(id)
    ensures (b.as_app(id) == Option::Some((fun, arg)))
        <==> (b.term_view(id) == TermView::App { fun, arg })
    by crush([B::as_app]);

/// `as_lam` recovers `(bi, dom, body)` iff `term_view(id) == TermView::Lam { bi, dom, body }`.
#[simp]
pub law as_lam_iff<B: Build>(b: &B, id: TermId, bi: BinderInfo, dom: TermId, body: TermId)
    requires b.valid_term(id)
    ensures (b.as_lam(id) == Option::Some((bi, dom, body)))
        <==> (b.term_view(id) == TermView::Lam { bi, dom, body })
    by crush([B::as_lam]);

/// `as_forall` recovers `(bi, dom, body)` iff `term_view(id) == TermView::ForallE { bi, dom, body }`.
#[simp]
pub law as_forall_iff<B: Build>(b: &B, id: TermId, bi: BinderInfo, dom: TermId, body: TermId)
    requires b.valid_term(id)
    ensures (b.as_forall(id) == Option::Some((bi, dom, body)))
        <==> (b.term_view(id) == TermView::ForallE { bi, dom, body })
    by crush([B::as_forall]);

/// `as_let` recovers `(ty, val, body)` iff `term_view(id) == TermView::LetE { ty, val, body }`.
#[simp]
pub law as_let_iff<B: Build>(b: &B, id: TermId, ty: TermId, val: TermId, body: TermId)
    requires b.valid_term(id)
    ensures (b.as_let(id) == Option::Some((ty, val, body)))
        <==> (b.term_view(id) == TermView::LetE { ty, val, body })
    by crush([B::as_let]);
