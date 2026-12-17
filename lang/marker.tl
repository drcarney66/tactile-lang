//! Foundational compile-time marker traits (`lang/marker.tl`).
//!
//! `Sized` and `Discard` are the two implicit bounds on every generic type parameter in Tactile.
//! Zero external crate imports beyond L1 `lang`.

/// Types with a statically known size at compile time.
///
/// Every generic type parameter and every non-`ghost` associated `type` carries an implicit `Sized`
/// bound, relaxed with `?Sized` (for example on `Index::Output` and `Deref::Target`). A trait's
/// `Self` and `ghost type`s carry no implicit `Sized`. `[T]` and `str` are the only `!Sized` types:
/// in exec code they appear only behind `&`, `&mut`, `*const`, or `*mut`, and in ghost
/// positions they denote their value sequences (`Seq<T>` and `Seq<u8>`).
#[lang("sized")]
pub trait Sized {}

/// Non-linear types whose values may go out of scope implicitly.
///
/// Every generic type parameter carries an implicit `Discard` bound, relaxed with `?Discard` to
/// accept `linear` types (`PointsTo<T>`, `PointsToArray<T>`, `PointsToBytes`, or structs/enums
/// declared `linear`). `Discard` is distinct from the lang-provided associated drop effect `T::Drop`:
/// an owned container such as `Vec<T>` implements `Discard` (its `Drop` impl consumes its linear
/// token), while its drop row `Vec<T>::Drop` is `Alloc + T::Drop`. In ghost positions, `Discard`
/// values duplicate freely without requiring `Copy`.
#[lang("discard")]
pub trait Discard {}
