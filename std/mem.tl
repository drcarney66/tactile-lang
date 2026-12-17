//! Value manipulation, type layout queries, explicit drop, and `std`'s built-in inert attributes (`std/mem.tl`).
//!
//! Provides:
//! - `size_of`, `size_of_val`, `align_of`, `align_of_val`, and `needs_drop` over the verified
//!   layout table;
//! - `swap`, `replace`, and `take` (`T: ?Discard`), callable in both exec code and ghost code on
//!   linear ghost places;
//! - `drop<T>(x: T) with T::Drop` (re-exporting `lang::drop::Drop`);
//! - `std`'s built-in library attributes `#[test]`, `#[doc]`, `#[inline]`, `#[cold]`, `#[must_use]`,
//!   plus re-export of `lang::reflect`'s `#[lang("repr")]` `Repr` / `ReprArg` / `align` / `packed`
//!   (zero duplicate `#[lang(..)]` keys).

use crate::default::Default;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::Int;
use lang::int::{isize, u8, u64, usize};
use lang::marker::{Discard, Sized};
use lang::option::Option;
use lang::reflect::{AttrErr, Attribute, DeclInfo, FnDecl, PathKind, Shape};
use lang::result::Result;
use lang::str::str;
use tactics_api::attrs::simp;

pub use lang::drop::Drop;
pub use lang::reflect::{Repr, ReprArg, align, packed};

// ---- Layout queries ---------------------------------------------------------------------------------

/// Ghost validity predicate for type alignment values: non-zero power of two within `isize::MAX`.
pub open(pub) ghost fn is_valid_align(a: usize) -> bool {
    a >= 1usize && (a as Int) <= (isize::MAX as Int) && ((a & (a - 1usize)) == 0usize)
}

/// Kernel layout size query over the verified `LayoutTable`.
#[kernel("Layout.sizeOf")]
pub ghost fn kernel_size_of<T>() -> (n: usize)
    ensures (n as Int) <= (isize::MAX as Int);

/// Cross-crate transparent specification for `mem::size_of`.
pub open(pub) ghost fn size_of_def<T>() -> (n: usize)
    ensures (n as Int) <= (isize::MAX as Int)
{
    kernel_size_of::<T>()
}

/// Kernel layout alignment query over the verified `LayoutTable`.
#[kernel("Layout.alignOf")]
pub ghost fn kernel_align_of<T>() -> (a: usize)
    ensures is_valid_align(a)
    ensures (kernel_size_of::<T>() as Int) % (a as Int) == 0;

/// Cross-crate transparent specification for `mem::align_of`.
pub open(pub) ghost fn align_of_def<T>() -> (a: usize)
    ensures is_valid_align(a)
    ensures (size_of_def::<T>() as Int) % (a as Int) == 0
{
    kernel_align_of::<T>()
}

/// Kernel drop-glue query over type metadata (`false` for every `Copy` type).
#[kernel("Layout.needsDrop")]
pub ghost fn kernel_needs_drop<T>() -> bool;

/// Cross-crate transparent specification for `mem::needs_drop`.
pub open(pub) ghost fn needs_drop_def<T>() -> bool {
    kernel_needs_drop::<T>()
}

/// Kernel specification for Core `Take` + `SetField` in-place swap (`T: ?Discard`).
#[kernel("Mem.swap")]
pub ghost fn kernel_mem_swap<T: ?Discard>(a: T, b: T) -> (T, T) {
    (b, a)
}

/// Cross-crate transparent specification for `mem::swap`.
pub open(pub) ghost fn mem_swap_def<T: ?Discard>(a: T, b: T) -> (T, T) {
    kernel_mem_swap::<T>(a, b)
}

/// Kernel specification for Core `Take` + `SetField` in-place replace (`T: ?Discard`).
#[kernel("Mem.replace")]
pub ghost fn kernel_mem_replace<T: ?Discard>(dest: T, src: T) -> (T, T) {
    (src, dest)
}

/// Cross-crate transparent specification for `mem::replace`.
pub open(pub) ghost fn mem_replace_def<T: ?Discard>(dest: T, src: T) -> (T, T) {
    kernel_mem_replace::<T>(dest, src)
}

/// Dynamic layout query trait covering all `Sized` types, slices `[T]`, and `str`.
pub trait ValLayout {
    /// Byte size of the value referenced by `self`.
    fn val_size(&self) -> (n: usize)
        ensures (n as Int) <= (isize::MAX as Int);

    /// Minimum alignment in bytes of the value referenced by `self`.
    fn val_align(&self) -> (a: usize)
        ensures is_valid_align(a);
}

impl<T> ValLayout for T {
    open(pub) fn val_size(&self) -> (n: usize)
        ensures n == size_of::<T>() && (n as Int) <= (isize::MAX as Int)
    {
        size_of::<T>()
    }

    open(pub) fn val_align(&self) -> (a: usize)
        ensures a == align_of::<T>() && is_valid_align(a)
    {
        align_of::<T>()
    }
}

impl<T> ValLayout for [T] {
    open(pub) fn val_size(&self) -> (n: usize)
        ensures (n as Int) == (self.len() as Int) * (size_of::<T>() as Int)
        ensures (n as Int) <= (isize::MAX as Int)
    {
        self.len() * size_of::<T>()
    }

    open(pub) fn val_align(&self) -> (a: usize)
        ensures a == align_of::<T>() && is_valid_align(a)
    {
        align_of::<T>()
    }
}

impl ValLayout for str {
    open(pub) fn val_size(&self) -> (n: usize)
        ensures n == self.len() && (n as Int) <= (isize::MAX as Int)
    {
        self.len()
    }

    open(pub) fn val_align(&self) -> (a: usize)
        ensures a == 1usize && is_valid_align(a)
    {
        1usize
    }
}

/// Compile-time byte size of a `Sized` type `T` from the verified `LayoutTable`.
///
/// The returned size is always a multiple of `align_of::<T>()` and never exceeds `isize::MAX`.
#[ext_op(size_of_def)]
pub fn size_of<T>() -> (n: usize)
    ensures n == size_of_def::<T>() && (n as Int) <= (isize::MAX as Int);

/// Byte size of the value referenced by `val` (`val` may be unsized, such as `[T]` or `str`).
pub open(pub) fn size_of_val<T: ?Sized + ValLayout>(val: &T) -> (n: usize)
    ensures (n as Int) <= (isize::MAX as Int)
{
    val.val_size()
}

/// Compile-time minimum alignment in bytes of a `Sized` type `T`.
///
/// Always a non-zero power of two at most `isize::MAX`.
#[ext_op(align_of_def)]
pub fn align_of<T>() -> (a: usize)
    ensures a == align_of_def::<T>() && is_valid_align(a)
    ensures (size_of::<T>() as Int) % (a as Int) == 0;

/// Minimum alignment in bytes of the value referenced by `val` (`val` may be unsized).
pub open(pub) fn align_of_val<T: ?Sized + ValLayout>(val: &T) -> (a: usize)
    ensures is_valid_align(a)
{
    val.val_align()
}

/// Whether values of type `T` have non-trivial drop glue (`false` for every `Copy` type).
#[ext_op(needs_drop_def)]
pub fn needs_drop<T>() -> (b: bool)
    ensures b == needs_drop_def::<T>();

// ---- Value swapping, replacement, taking, and explicit drop -----------------------------------------

/// Exchanges the values at `a` and `b` in place (`T: ?Discard`, callable on exec and ghost places).
///
/// Lowers to Core `Take` plus `SetField` with zero allocation.
/// Disjoint fields `mem::swap(&mut s.x, &mut s.y)` are accepted directly;
/// for two indices of one slice or `Vec`, use `slice::swap` / `Vec::swap`.
#[ext_op(mem_swap_def)]
pub fn swap<T: ?Discard>(a: &mut T, b: &mut T)
    ensures (*a, *b) == mem_swap_def::<T>(*old(a), *old(b))
    ensures *a == *old(b) && *b == *old(a);

/// Moves `src` into `*dest` and returns the previous value (`T: ?Discard`, exec and ghost places).
///
/// Allows replacing a linear ghost field such as `PointsToArray<T>` in place without dropping or
/// duplicating the linear token (the syntax rules: `let ghost old_cells = mem::replace(&mut self.cells, cells);`).
#[ext_op(mem_replace_def)]
pub fn replace<T: ?Discard>(dest: &mut T, src: T) -> (prev: T)
    ensures (*dest, prev) == mem_replace_def::<T>(*old(dest), src)
    ensures prev == *old(dest) && *dest == src;

/// Replaces `*dest` with `T::default()` and returns the previous value (exec and ghost places).
pub fn take<T: Default>(dest: &mut T) -> (prev: T)
    ensures prev == *old(dest) && *dest == T::default()
{
    replace(dest, T::default())
}

/// Disposes `x` immediately by value, performing `T`'s lang-provided drop effect row `T::Drop`.
///
/// Equivalent to `x` leaving scope at this point, anchored explicitly so any drop obligation or
/// struct-invariant repack is attributed to the `drop(x)` call.
pub open(pub) fn drop<T>(x: T) with T::Drop
    ensures true
{
    lang::drop::drop(x);
}

// ---- std built-in inert library attributes ----------------------------------------------------------

/// Marks a parameterless function as an executable test case (`#[test]`).
#[attribute(test)]
pub struct Test;

impl Copy for Test {
    open(pub) fn copy(&self) -> (r: Test) ensures r == *self { Test }
}

impl Eq for Test {
    open(pub) fn eq(&self, _other: &Test) -> (b: bool) ensures b { true }
    law eq_spec(a, b) by crush([Test::eq]);
}

impl Attribute for Test {
    type On = FnDecl;

    /// Validates that `#[test]` decorates a function declaration.
    fn check(&self, d: &FnDecl) -> Result<(), AttrErr> with div + trap {
        if d.info().path().kind() != PathKind::Fn {
            return Result::Err(AttrErr::at_path(
                d.info().path(),
                "`#[test]` may only be attached to a `fn` item",
            ));
        }
        Result::Ok(())
    }
}

/// Attaches structured documentation metadata to any declaration (`#[doc("..")]`).
#[attribute(doc)]
pub struct Doc(pub &str);

impl Copy for Doc {
    open(pub) fn copy(&self) -> (r: Doc) from *self ensures r == *self { Doc(self.0) }
}

impl Eq for Doc {
    open(pub) fn eq(&self, other: &Doc) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([Doc::eq]);
}

impl Attribute for Doc {
    type On = DeclInfo;

    /// Accepts `#[doc(..)]` on any reflected declaration.
    fn check(&self, _d: &DeclInfo) -> Result<(), AttrErr> with div + trap {
        Result::Ok(())
    }
}

/// Inlining directive argument for `#[inline(..)]`.
pub enum InlineHint {
    /// Suggest inlining when within the monomorphizer's size budget.
    Default,
    /// Strongly prefer inlining at every call site.
    Always,
    /// Prevent automatic inlining across call sites.
    Never,
}

impl Copy for InlineHint {
    open(pub) fn copy(&self) -> (r: InlineHint)
        ensures r == *self
    {
        match self {
            InlineHint::Default => InlineHint::Default,
            InlineHint::Always => InlineHint::Always,
            InlineHint::Never => InlineHint::Never,
        }
    }
}

impl Eq for InlineHint {
    open(pub) fn eq(&self, other: &InlineHint) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (InlineHint::Default, InlineHint::Default) => true,
            (InlineHint::Always, InlineHint::Always) => true,
            (InlineHint::Never, InlineHint::Never) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([InlineHint::eq]);
}

/// Canonical `always` argument constant for `#[inline(always)]`.
pub const ALWAYS: InlineHint = InlineHint::Always;

/// Canonical `never` argument constant for `#[inline(never)]`.
pub const NEVER: InlineHint = InlineHint::Never;

/// Advises the `inst` inliner on a function declaration (`#[inline]`, `#[inline(always)]`,
/// `#[inline(never)]`).
#[attribute(inline)]
pub struct Inline(pub InlineHint);

impl Copy for Inline {
    open(pub) fn copy(&self) -> (r: Inline) ensures r == *self { Inline(self.0.copy()) }
}

impl Eq for Inline {
    open(pub) fn eq(&self, other: &Inline) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([Inline::eq, InlineHint::eq_spec(a.0, b.0)]);
}

impl Attribute for Inline {
    type On = FnDecl;

    /// Validates that `#[inline(..)]` decorates a function declaration.
    fn check(&self, d: &FnDecl) -> Result<(), AttrErr> with div + trap {
        if d.info().path().kind() != PathKind::Fn {
            return Result::Err(AttrErr::at_path(
                d.info().path(),
                "`#[inline]` may only be attached to a `fn` item",
            ));
        }
        Result::Ok(())
    }
}

/// Marks a function as unlikely to execute so lowering places it off the hot path (`#[cold]`).
#[attribute(cold)]
pub struct Cold;

impl Copy for Cold {
    open(pub) fn copy(&self) -> (r: Cold) ensures r == *self { Cold }
}

impl Eq for Cold {
    open(pub) fn eq(&self, _other: &Cold) -> (b: bool) ensures b { true }
    law eq_spec(a, b) by crush([Cold::eq]);
}

impl Attribute for Cold {
    type On = FnDecl;

    /// Validates that `#[cold]` decorates a function declaration.
    fn check(&self, d: &FnDecl) -> Result<(), AttrErr> with div + trap {
        if d.info().path().kind() != PathKind::Fn {
            return Result::Err(AttrErr::at_path(
                d.info().path(),
                "`#[cold]` may only be attached to a `fn` item",
            ));
        }
        Result::Ok(())
    }
}

/// Warns when a return value of the decorated function or type is discarded unused (`#[must_use]`,
/// `#[must_use("reason")]`).
#[attribute(must_use)]
pub struct MustUse(pub Option<&str>);

impl Copy for MustUse {
    open(pub) fn copy(&self) -> (r: MustUse) from *self ensures r == *self { MustUse(self.0.copy()) }
}

impl Eq for MustUse {
    open(pub) fn eq(&self, other: &MustUse) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([MustUse::eq]);
}

impl Attribute for MustUse {
    type On = DeclInfo;

    /// Validates that `#[must_use]` decorates a function, struct, enum, trait, or type alias.
    fn check(&self, d: &DeclInfo) -> Result<(), AttrErr> with div + trap {
        let ok = match d.shape() {
            Shape::Fn(_) | Shape::Struct(_) | Shape::Enum(_) | Shape::Trait(_) | Shape::TypeAlias(_) => true,
            _ => false,
        };
        if !ok {
            return Result::Err(AttrErr::at_path(
                d.path(),
                "`#[must_use]` may only be attached to a `fn`, `struct`, `enum`, `trait`, or `type`",
            ));
        }
        Result::Ok(())
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// Every type's alignment is at least `1` byte.
#[simp]
pub law align_of_pos<T>()
    ensures align_of::<T>() >= 1usize
    by crush([align_of::<T>::ensures(), is_valid_align]);

/// Every type's size does not exceed `isize::MAX`.
#[simp]
pub law size_of_le_isize_max<T>()
    ensures (size_of::<T>() as Int) <= (isize::MAX as Int)
    by crush([size_of::<T>::ensures()]);

/// Every type's size is an exact multiple of its alignment (`wf_layout`).
pub law size_of_multiple_of_align<T>()
    ensures (size_of::<T>() as Int) % (align_of::<T>() as Int) == 0
    by crush([align_of::<T>::ensures()]);

/// Unit `()` occupies zero bytes.
#[kernel("Layout.sizeOf_unit")]
#[simp]
pub law size_of_unit()
    ensures size_of::<()>() == 0usize;

/// `u8` occupies `1` byte with `1`-byte alignment.
#[kernel("Layout.layout_u8")]
pub law layout_u8()
    ensures size_of::<u8>() == 1usize
    ensures align_of::<u8>() == 1usize;

/// `u64` occupies `8` bytes.
#[kernel("Layout.sizeOf_u64")]
#[simp]
pub law size_of_u64()
    ensures size_of::<u64>() == 8usize;

/// `size_of_val` agrees with `size_of` on every `Sized` value.
#[simp]
pub law size_of_val_sized<T>(x: &T)
    ensures size_of_val(x) == size_of::<T>()
    by crush([size_of_val, <T as ValLayout>::val_size]);

/// `align_of_val` agrees with `align_of` on every `Sized` value.
#[simp]
pub law align_of_val_sized<T>(x: &T)
    ensures align_of_val(x) == align_of::<T>()
    by crush([align_of_val, <T as ValLayout>::val_align]);

/// Every `Copy` type has trivial drop glue (`!needs_drop::<T>()`).
#[kernel("Layout.needsDrop_copy")]
#[simp]
pub law needs_drop_copy<T: Copy>()
    ensures !needs_drop::<T>();

/// Dropping a `Copy` value performs no effects and returns `()`.
#[simp]
pub law drop_copy_noop<T: Copy>(x: T)
    ensures drop(x) == ()
    by simp([drop, lang::drop::drop]);
