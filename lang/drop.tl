//! By-value destruction trait and lang-provided `T::Drop` helper (`lang/drop.tl`).
//!
//! Unlike Rust's `drop(&mut self)`, `Drop::drop(self)` takes `self` by value so linear permission
//! tokens stored in ghost fields can be moved out and returned to their allocator.

/// Custom destructor run when an owned value leaves scope on any non-trap exit edge (`ctl` abort
/// exits included, in reverse declaration order alongside `defer` blocks).
///
/// Every type `T` also exposes a lang-provided associated drop effect `T::Drop` (ranging over rows
/// without `div` and `trap`): empty `()` for `Copy` and trivial-drop types,
/// composed structurally across fields and variants for aggregates, and `<T as Drop>::E` joined
/// with remaining fields' drop rows when `T: Drop`.
#[lang("drop")]
pub trait Drop {
    /// Effect row performed by `drop(self)`; defaults to the empty row `()` when omitted in an `impl`.
    effect E;

    /// Consumes `self` by value, releasing owned resources; remaining fields drop after the body runs.
    fn drop(self) with Self::E;
}

/// Disposes `x` immediately by value, performing `T`'s lang-provided drop effect row `T::Drop`.
/// Runs `T`'s drop glue once and returns `()`.
pub open(pub) fn drop<T>(_x: T) with T::Drop
    ensures true
{}
