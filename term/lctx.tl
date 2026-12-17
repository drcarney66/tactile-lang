//! Local hypothesis and universe-level context `LocalCtx` (`term/lctx.tl`).
//!
//! Single canonical home of `LocalCtx { decls: Vec<LocalDecl>, levels: Vec<Name> }` and `LocalDecl`,
//! re-exported by `door`. Tracks both ordinary local hypotheses
//! (`val == Option::None`) and local `let`-bindings (`val == Option::Some(v)`) alongside in-scope
//! universe level parameter names.

use crate::arena::{BinderInfo, FVarId, TermArena, TermId};
use crate::debruijn::abstract_fvars;
use crate::merkle::{ConstKeyTable, MerkleCache, MerkleErr, hash_term_id};
use crate::names::{MAX_NAME_ID, Name, NameId};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::tools::blake3::{Digest, Hasher as Blake3Hasher};
use tactics_api::attrs::simp;

pub use crate::arena::FVarId as LocalFVarId;

// ---- Domain Tag for LocalCtx Merkle Hashing ---------------------------------------------------------

/// Domain-separation tag for canonical `LocalCtx` Merkle digests.
pub const TAG_LOCAL_CTX: u8 = 0x51u8;

// ---- `LocalDecl` ------------------------------------------------------------------------------------

/// One local declaration (hypothesis or local `let`-binding) inside a `LocalCtx`.
pub struct LocalDecl {
    /// Unique free-variable identifier of this local binding.
    pub fvar: FVarId,
    /// Human-readable display/hypothesis name (excluded from alpha-normal Merkle hashes).
    pub name: Name,
    /// Type term of this hypothesis in the worker's `TermArena`.
    pub ty: TermId,
    /// Optional defining value for local `let`-bindings (`Option::None` for ordinary hypotheses).
    pub val: Option<TermId>,
    /// Lean binder annotation (`Default`, `Implicit`, `StrictImplicit`, `InstImplicit`).
    pub bi: BinderInfo,
}

impl LocalDecl {
    /// Creates an ordinary local hypothesis `(fvar, name : ty)` with binder annotation `bi`.
    pub fn hyp(fvar: FVarId, name: Name, ty: TermId, bi: BinderInfo) -> (d: LocalDecl)
        ensures d.fvar == fvar && d.ty == ty && d.val.is_none() && d.bi == bi
    {
        LocalDecl {
            fvar,
            name,
            ty,
            val: Option::None,
            bi,
        }
    }

    /// Creates a local `let`-binding `(fvar, name : ty := val)`.
    pub fn let_decl(fvar: FVarId, name: Name, ty: TermId, val: TermId) -> (d: LocalDecl)
        ensures d.fvar == fvar && d.ty == ty && d.val == Option::Some(val)
        ensures d.bi == BinderInfo::Default
    {
        LocalDecl {
            fvar,
            name,
            ty,
            val: Option::Some(val),
            bi: BinderInfo::Default,
        }
    }

    /// Whether this local declaration is a `let`-binding carrying a defining value.
    pub open(pub) fn is_let(&self) -> (b: bool)
        ensures b <==> self.val.is_some()
    {
        self.val.is_some()
    }
}

impl Clone for LocalDecl {
    effect E = Alloc;

    fn clone(&self) -> (c: LocalDecl) with Alloc
        ensures c.fvar == self.fvar
            && c.name.view() == self.name.view()
            && c.ty == self.ty
            && c.val == self.val
            && c.bi == self.bi
    {
        LocalDecl {
            fvar: self.fvar.copy(),
            name: self.name.clone(),
            ty: self.ty.copy(),
            val: match self.val {
                Option::Some(v) => Option::Some(v.copy()),
                Option::None => Option::None,
            },
            bi: self.bi.copy(),
        }
    }
}

impl Eq for LocalDecl {
    open fn eq(&self, other: &LocalDecl) -> (b: bool)
        ensures b <==> (self.fvar == other.fvar
            && self.name.view() == other.name.view()
            && self.ty == other.ty
            && self.val == other.val
            && self.bi == other.bi)
    {
        let val_eq = match (self.val, other.val) {
            (Option::Some(a), Option::Some(b)) => a.eq(&b),
            (Option::None, Option::None) => true,
            _ => false,
        };
        self.fvar.eq(&other.fvar)
            && self.name.eq(&other.name)
            && self.ty.eq(&other.ty)
            && val_eq
            && self.bi.eq(&other.bi)
    }
    law eq_spec(a, b) by crush([LocalDecl::eq, FVarId::eq_spec, Name::eq_spec, TermId::eq_spec, BinderInfo::eq_spec]);
}

// ---- `LocalCtx` -------------------------------------------------------------------------------------

/// Local context of a `Goal`: ordered local declarations and in-scope universe level parameters
/// (`LocalCtx { decls: Vec<LocalDecl>, levels: Vec<Name> }`).
///
/// Defined once here and re-exported by `door`.
pub struct LocalCtx {
    /// Local hypotheses and `let`-bindings in telescope order (outermost first).
    pub decls: Vec<LocalDecl>,
    /// In-scope universe level parameter names in canonical declaration order.
    pub levels: Vec<Name>,
}

/// Ghost predicate asserting that all `FVarId`s in `decls` are pairwise distinct.
pub open(pub) ghost fn fvars_unique(decls: Seq<LocalDecl>) -> Prop {
    forall i: Nat, j: Nat {
        (i < j && j < decls.len()) ==> decls.index_at(i).fvar != decls.index_at(j).fvar
    }
}

/// Ghost predicate asserting that all universe level parameter names in `levels` are pairwise distinct.
pub open(pub) ghost fn levels_unique(levels: Seq<Name>) -> Prop {
    forall i: Nat, j: Nat {
        (i < j && j < levels.len()) ==> levels.index_at(i).view() != levels.index_at(j).view()
    }
}

/// Ghost predicate asserting that every `TermId` referenced in `ctx.decls` is a valid handle in `arena`
/// and that `fvars` and `levels` are pairwise unique.
pub open(pub) ghost fn lctx_valid_in(ctx: &LocalCtx, arena: &TermArena) -> Prop {
    fvars_unique(ctx.decls.view())
        && levels_unique(ctx.levels.view())
        && forall i: Nat {
            i < ctx.decls.view().len() ==> {
                let d = ctx.decls.view().index_at(i);
                arena.has_term(d.ty)
                    && match d.val {
                        Option::Some(v) => arena.has_term(v),
                        Option::None => true,
                    }
            }
        }
}

impl Default for LocalCtx {
    fn default() -> (c: LocalCtx)
        ensures c.is_empty() && c.level_count() == 0usize
    {
        LocalCtx::new()
    }
}

impl Clone for LocalCtx {
    effect E = Alloc;

    fn clone(&self) -> (c: LocalCtx) with Alloc
        ensures c.decls.view() == self.decls.view() && c.levels.view() == self.levels.view()
    {
        LocalCtx {
            decls: self.decls.clone(),
            levels: self.levels.clone(),
        }
    }
}

impl LocalCtx {
    /// Creates an empty `LocalCtx` with no hypotheses and no universe level parameters (zero alloc).
    pub fn new() -> (c: LocalCtx)
        ensures c.len() == 0usize && c.level_count() == 0usize
    {
        LocalCtx {
            decls: Vec::new(),
            levels: Vec::new(),
        }
    }

    /// Creates a `LocalCtx` initialized with universe level parameters `levels` and no hypotheses.
    pub fn with_levels(levels: Vec<Name>) -> (c: LocalCtx)
        ensures c.len() == 0usize && c.levels.view() == levels.view()
    {
        LocalCtx {
            decls: Vec::new(),
            levels,
        }
    }

    /// Number of local declarations in `self`.
    pub fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.decls.view().len()
    {
        self.decls.len()
    }

    /// Whether `self` contains zero local declarations.
    pub open(pub) fn is_empty(&self) -> (b: bool)
        ensures b <==> (self.len() == 0usize)
    {
        self.len() == 0usize
    }

    /// Number of universe level parameters in `self`.
    pub fn level_count(&self) -> (n: usize)
        ensures (n as Nat) == self.levels.view().len()
    {
        self.levels.len()
    }

    /// Appends a local declaration `decl` to the end of `self`'s telescope.
    pub fn push_decl(&mut self, decl: LocalDecl) with Alloc
        requires !self.contains_fvar(decl.fvar)
        ensures self.len() == old(self).len() + 1usize
        ensures self.contains_fvar(decl.fvar)
    {
        self.decls.push(decl);
    }

    /// Appends an ordinary local hypothesis `(fvar, name : ty)` with binder info `bi`.
    pub fn push_hyp(
        &mut self,
        fvar: FVarId,
        name: Name,
        ty: TermId,
        bi: BinderInfo,
    ) with Alloc
        requires !self.contains_fvar(fvar)
        ensures self.len() == old(self).len() + 1usize
        ensures self.contains_fvar(fvar)
    {
        let decl = LocalDecl::hyp(fvar, name, ty, bi);
        self.push_decl(decl);
    }

    /// Appends a local `let`-binding `(fvar, name : ty := val)`.
    pub fn push_let(
        &mut self,
        fvar: FVarId,
        name: Name,
        ty: TermId,
        val: TermId,
    ) with Alloc
        requires !self.contains_fvar(fvar)
        ensures self.len() == old(self).len() + 1usize
        ensures self.contains_fvar(fvar)
    {
        let decl = LocalDecl::let_decl(fvar, name, ty, val);
        self.push_decl(decl);
    }

    /// Removes and returns the innermost local declaration, or `Option::None` if empty.
    pub fn pop(&mut self) -> (r: Option<LocalDecl>)
        ensures match r {
            Option::Some(_) => old(self).len() > 0usize && self.len() + 1usize == old(self).len(),
            Option::None => old(self).len() == 0usize && self.len() == 0usize,
        }
    {
        self.decls.pop()
    }

    /// Truncates local declarations back to prefix length `new_len`, dropping newer bindings.
    pub fn truncate(&mut self, new_len: usize) with Alloc
        requires new_len <= self.len()
        ensures self.len() == new_len
        ensures self.level_count() == old(self).level_count()
    {
        self.decls.truncate(new_len);
    }

    /// Appends a universe level parameter `level` to `self.levels`.
    pub fn push_level(&mut self, level: Name) with Alloc
        requires !self.has_level(&level)
        ensures self.level_count() == old(self).level_count() + 1usize
        ensures self.has_level(&level)
    {
        self.levels.push(level);
    }

    /// Looks up the local declaration for `fvar`, returning `Option::None` if absent.
    pub fn find_fvar(&self, fvar: FVarId) -> (r: Option<&LocalDecl>)
        ensures match r {
            Option::Some(d) => d.fvar == fvar,
            Option::None => forall i in 0usize..self.len() { self.decls.view().index_at(i as Nat).fvar != fvar },
        }
    {
        for i in 0usize..self.decls.len() {
            if self.decls[i].fvar == fvar {
                return Option::Some(&self.decls[i]);
            }
        }
        Option::None
    }

    /// Looks up the innermost local declaration carrying display name `name` (shadowing-aware).
    pub fn find_by_name(&self, name: &Name) -> (r: Option<&LocalDecl>)
        ensures match r {
            Option::Some(d) => d.name.view() == name.view(),
            Option::None => true,
        }
    {
        let mut i = self.decls.len();
        while i > 0usize
            invariant i <= self.decls.len()
            decreases i
        {
            i -= 1usize;
            if self.decls[i].name.eq(name) {
                return Option::Some(&self.decls[i]);
            }
        }
        Option::None
    }

    /// Returns `true` iff `fvar` is declared in `self`.
    pub fn contains_fvar(&self, fvar: FVarId) -> (found: bool)
        ensures found <==> self.find_fvar(fvar).is_some()
    {
        self.find_fvar(fvar).is_some()
    }

    /// Returns `true` iff universe level parameter `level` is in `self.levels`.
    pub fn has_level(&self, level: &Name) -> (found: bool)
        ensures found <==> self.level_index(level).is_some()
    {
        self.level_index(level).is_some()
    }

    /// Returns the canonical zero-based ordinal of universe level parameter `level`, if present.
    pub fn level_index(&self, level: &Name) -> (idx: Option<u32>)
        ensures match idx {
            Option::Some(k) => (k as usize) < self.level_count()
                && self.levels.view().index_at(k as Nat).view() == level.view(),
            Option::None => true,
        }
    {
        for i in 0usize..self.levels.len() {
            if self.levels[i].eq(level) {
                if i <= (u32::MAX as usize) {
                    return Option::Some(u32::narrow(i));
                }
                return Option::None;
            }
        }
        Option::None
    }

    /// Collects all `FVarId`s in telescope order (ready for `debruijn::abstract_fvars`).
    pub fn fvar_ids(&self) -> (ids: Vec<FVarId>) with Alloc
        ensures ids.len() == self.len()
        ensures forall i in 0usize..self.len() {
            ids.view().index_at(i as Nat) == self.decls.view().index_at(i as Nat).fvar
        }
    {
        let mut ids = Vec::<FVarId>::with_capacity(self.decls.len());
        for i in 0usize..self.decls.len()
            invariant ids.len() == i
            invariant forall j in 0usize..i {
                ids.view().index_at(j as Nat) == self.decls.view().index_at(j as Nat).fvar
            }
        {
            ids.push(self.decls[i].fvar.copy());
        }
        ids
    }

    /// Returns a cloned context extended with one additional local declaration (convenience for `Goal::sub`).
    pub fn extend_with(&self, decl: LocalDecl) -> (out: LocalCtx) with Alloc
        requires !self.contains_fvar(decl.fvar)
        ensures out.len() == self.len() + 1usize
        ensures out.level_count() == self.level_count()
    {
        let mut out = self.clone();
        out.push_decl(decl);
        out
    }

    /// Computes a canonical alpha-normal BLAKE3 Merkle digest of `self` (hashing `levels.len()`,
    /// each declaration's `BinderInfo`, type digest, and optional value digest, excluding display names).
    pub fn merkle_digest(
        &self,
        arena: &mut TermArena,
        bindings: &ConstKeyTable,
    ) -> (r: Result<Digest, MerkleErr>) with Alloc
        requires lctx_valid_in(self, arena)
        ensures true
    {
        let mut level_param_ids = Vec::<NameId>::with_capacity(self.levels.len());
        for i in 0usize..self.levels.len()
            invariant level_param_ids.len() == i
            invariant forall j in 0usize..i { arena.has_name(level_param_ids[j]) }
        {
            let depth = self.levels[i].depth();
            let cap_limit = (MAX_NAME_ID as usize) + 1usize;
            if depth <= cap_limit && arena.name_count() <= (cap_limit - depth) {
                let nid = arena.intern_name(&self.levels[i]);
                level_param_ids.push(nid);
            } else {
                level_param_ids.push(NameId::ANONYMOUS);
            }
        }
        let mut h = Blake3Hasher::new();
        let tag: [u8; 1] = [TAG_LOCAL_CTX];
        h.update(tag.as_slice());
        h.update_u32_le(u32::truncate(self.levels.len()));
        h.update_u32_le(u32::truncate(self.decls.len()));
        let mut prev_fvars = Vec::<FVarId>::with_capacity(self.decls.len());
        let mut cache = MerkleCache::new();
        let lp = level_param_ids.as_slice();
        for i in 0usize..self.decls.len()
            invariant prev_fvars.len() == i
        {
            let d = &self.decls[i];
            let ty_norm = match abstract_fvars(arena, d.ty, prev_fvars.as_slice()) {
                Result::Ok(t) => t,
                Result::Err(_) => return Result::Err(MerkleErr::UnexpectedFVar { term: d.ty }),
            };
            let ty_d = hash_term_id(arena, ty_norm, lp, bindings, false, &mut cache)?;
            let bi_tag: [u8; 1] = [d.bi.copy().tag()];
            h.update(bi_tag.as_slice());
            h.update(ty_d.as_bytes().as_slice());
            match d.val {
                Option::None => {
                    let has_val: [u8; 1] = [0u8];
                    h.update(has_val.as_slice());
                }
                Option::Some(v) => {
                    let val_norm = match abstract_fvars(arena, v, prev_fvars.as_slice()) {
                        Result::Ok(t) => t,
                        Result::Err(_) => return Result::Err(MerkleErr::UnexpectedFVar { term: v }),
                    };
                    let val_d = hash_term_id(arena, val_norm, lp, bindings, false, &mut cache)?;
                    let has_val: [u8; 1] = [1u8];
                    h.update(has_val.as_slice());
                    h.update(val_d.as_bytes().as_slice());
                }
            }
            prev_fvars.push(d.fvar.copy());
        }
        Result::Ok(h.finalize())
    }
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// The empty `LocalCtx` has pairwise-unique `FVarId`s and universe level names.
#[simp]
pub law empty_lctx_unique()
    ensures fvars_unique(Seq::empty()) && levels_unique(Seq::empty())
    by crush([fvars_unique, levels_unique]);

/// An empty `LocalCtx` is valid in every `TermArena`.
pub law empty_lctx_valid(arena: &TermArena)
    ensures lctx_valid_in(&LocalCtx::new(), arena)
    by crush([LocalCtx::new::body, lctx_valid_in, fvars_unique, levels_unique]);
