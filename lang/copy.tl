//! Explicit value duplication trait (`lang/copy.tl`).
//!
//! In Core₀, aggregate updates (`SetField`, `Update`) consume their aggregate operand so lowering
//! can mutate in place without hidden copies.
//! Whenever an aggregate is duplicated and then updated, elaboration emits an explicit `Copy::copy`
//! call, which `inst` inlines like any ordinary call.

use crate::marker::Discard;

/// Values that duplicate implicitly in exec code without moving the source.
///
/// Every `Copy` type is non-linear (`Discard`) and has an empty drop effect row (`T::Drop = ()`).
/// `#[derive(Copy)]` generates the field-by-field or variant-by-variant `Copy::copy` body, while
/// `[T; N]` copies in place up to the small-array cap and calls `array::copy` above it.
#[lang("copy")]
pub trait Copy: Discard {
    /// Produces an independent value copy of `*self` (borrowing only `*self`'s carried loans, never `self`).
    fn copy(&self) -> Self from *self;
}
