//! Core function type-table indices and structural slot shapes (`pcb/corelang/types.tl`).
//!
//! Ghost-only definitions bound 1-to-1 to `pcb/lean/Blk.lean` (`Pcb.TyIx`, `Pcb.TyShape`).
//! Each Core function stores its reachable slot types in a dense, components-first topological
//! `Radix<TyShape>` paired with a packed `Nat` linearity bitset (`FunSpec.linear`), so slot-type
//! lookup is one O(log_16 N) radix read and linearity is one O(1) bit test.

use crate::corelang::val::W;
use crate::radix::Radix;
use lang::ghost_num::Nat;
use lang::option::Option;

/// Dense topological index into `FunSpec.types` (`abbrev TyIx := Nat` in `pcb/lean/Blk.lean`).
pub ghost type TyIx = Nat;

/// Structural slot type shapes in a Core function's literal `Radix<TyShape>` table (`Pcb.TyShape`).
#[kernel("Pcb.TyShape")]
pub ghost enum TyShape {
    /// Zero-sized unit type `()`.
    Unit,
    /// Boolean scalar `bool`.
    Bool,
    /// Fixed-width signless machine word (`W8`, `W16`, `W32`, `W64`).
    Word(W),
    /// By-value aggregate (struct, enum, tuple, closure, dictionary) storing component `TyIx`s in a 16-way `Radix` (`< self`).
    Agg(Radix<TyIx>),
    /// Fixed-length array `[Elem; N]` (`elem < self`, non-linear element).
    Arr(TyIx, Nat),
    /// Frozen shared slice `&[Elem]` (`elem < self`, non-linear element).
    Slice(TyIx),
    /// Raw pointer `*const T` / `*mut T` (64-bit address; dereferenced only via `Tok`).
    Ptr,
    /// First-class function value (`fn` item or dictionary vtable entry).
    Fn,
    /// Linear memory permission token (`PointsTo`, `PointsToArray`, `PointsToBytes`).
    Tok,
    /// Generic type parameter `Param(i)` in polymorphic Core_0 (linear unless `Copy` / `!bits_test(linear, ty)`).
    Param(Nat),
}

impl TyShape {
    /// Extracts the machine word width when `self` is `TyShape::Word(w)`.
    pub open(pub) fn word_width(self) -> (w: Option<W>)
        ensures match self { TyShape::Word(k) => w == Option::Some(k), _ => w == Option::None }
    {
        match self {
            TyShape::Word(k) => Option::Some(k),
            _ => Option::None,
        }
    }

    /// Whether `self` is a primitive non-token scalar (`Unit`, `Bool`, `Word(_)`, `Ptr`, `Fn`).
    pub open(pub) fn is_primitive_non_linear(self) -> (b: bool)
        ensures (self == TyShape::Tok) ==> !b
    {
        match self {
            TyShape::Unit | TyShape::Bool | TyShape::Word(_) | TyShape::Ptr | TyShape::Fn => true,
            _ => false,
        }
    }

    /// Whether `self` is directly `TyShape::Tok`.
    pub open(pub) fn is_tok(self) -> (b: bool)
        ensures b <==> (self == TyShape::Tok)
    {
        match self {
            TyShape::Tok => true,
            _ => false,
        }
    }

    /// Whether `self` is an indexable sequence shape (`TyShape::Arr(..)` or `TyShape::Slice(..)`).
    pub open(pub) fn elem_ty(self) -> (elem: Option<TyIx>)
        ensures match self {
            TyShape::Arr(e, _) => elem == Option::Some(e),
            TyShape::Slice(e) => elem == Option::Some(e),
            _ => elem == Option::None,
        }
    {
        match self {
            TyShape::Arr(e, _) => Option::Some(e),
            TyShape::Slice(e) => Option::Some(e),
            _ => Option::None,
        }
    }
}
