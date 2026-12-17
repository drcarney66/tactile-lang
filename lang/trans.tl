//! Calculational proof relation composition (`Trans`) and law-reference re-exports (`lang/trans.tl`).
//! `calc` chains compose adjacent relation steps via `Trans` (`#[lang("trans")]`).

use crate::cmp::{Ord, le_lt_trans, le_trans, lt_le_trans, lt_trans};
use crate::ordering::Ordering;
use crate::proof::Prop;

pub use crate::reflect::{LawRef, law_ref};

/// Binary ghost relation between `A` and `B` usable as a `calc` step.
pub ghost trait Relation<A, B> {
    open(pub) fn holds(a: A, b: B) -> Prop;
}

/// Heterogeneous transitivity composing `Self` (`A -> B`) with `Rhs` (`B -> C`) into `Self::Out` (`A -> C`).
#[lang("trans")]
pub ghost trait Trans<A, B, C, Rhs: Relation<B, C>>: Relation<A, B> {
    type Out: Relation<A, C>;
    law trans(a: A, b: B, c: C)
        requires ab: Self::holds(a, b)
        requires bc: Rhs::holds(b, c)
        ensures <Self::Out as Relation<A, C>>::holds(a, c);
}

/// Kernel equality step `a == b`.
pub ghost struct RelEq;
/// Kernel disequality step `a != b`.
pub ghost struct RelNe;
/// Strict order step `a < b` on `T: Ord`.
pub ghost struct RelLt;
/// Non-strict order step `a <= b` on `T: Ord`.
pub ghost struct RelLe;
/// Strict reverse-order step `a > b` on `T: Ord`.
pub ghost struct RelGt;
/// Non-strict reverse-order step `a >= b` on `T: Ord`.
pub ghost struct RelGe;
/// Logical implication step `a ==> b` on `Prop`.
pub ghost struct RelImp;
/// Logical equivalence step `a <==> b` on `Prop`.
pub ghost struct RelIff;

impl<T> Relation<T, T> for RelEq { open(pub) fn holds(a: T, b: T) -> Prop { a == b } }
impl<T> Relation<T, T> for RelNe { open(pub) fn holds(a: T, b: T) -> Prop { a != b } }
impl<T: Ord> Relation<T, T> for RelLt { open(pub) fn holds(a: T, b: T) -> Prop { a < b } }
impl<T: Ord> Relation<T, T> for RelLe { open(pub) fn holds(a: T, b: T) -> Prop { a <= b } }
impl<T: Ord> Relation<T, T> for RelGt { open(pub) fn holds(a: T, b: T) -> Prop { a > b } }
impl<T: Ord> Relation<T, T> for RelGe { open(pub) fn holds(a: T, b: T) -> Prop { a >= b } }
impl Relation<Prop, Prop> for RelImp { open(pub) fn holds(a: Prop, b: Prop) -> Prop { a ==> b } }
impl Relation<Prop, Prop> for RelIff { open(pub) fn holds(a: Prop, b: Prop) -> Prop { a <==> b } }

impl<A, B, R: Relation<A, B>> Trans<A, A, B, R> for RelEq {
    type Out = R;
    law trans(a, b, c) by crush([RelEq::holds]);
}
impl<T> Trans<T, T, T, RelEq> for RelNe {
    type Out = RelNe;
    law trans(a, b, c) by crush([RelNe::holds, RelEq::holds]);
}
impl<T: Ord> Trans<T, T, T, RelEq> for RelLt {
    type Out = RelLt;
    law trans(a, b, c) by crush([RelLt::holds, RelEq::holds]);
}
impl<T: Ord> Trans<T, T, T, RelLt> for RelLt {
    type Out = RelLt;
    law trans(a, b, c) { lt_trans(a, b, c) by crush([RelLt::holds]); by crush([RelLt::holds]) }
}
impl<T: Ord> Trans<T, T, T, RelLe> for RelLt {
    type Out = RelLt;
    law trans(a, b, c) { lt_le_trans(a, b, c) by crush([RelLt::holds, RelLe::holds]); by crush([RelLt::holds]) }
}
impl<T: Ord> Trans<T, T, T, RelEq> for RelLe {
    type Out = RelLe;
    law trans(a, b, c) by crush([RelLe::holds, RelEq::holds]);
}
impl<T: Ord> Trans<T, T, T, RelLt> for RelLe {
    type Out = RelLt;
    law trans(a, b, c) { le_lt_trans(a, b, c) by crush([RelLe::holds, RelLt::holds]); by crush([RelLt::holds]) }
}
impl<T: Ord> Trans<T, T, T, RelLe> for RelLe {
    type Out = RelLe;
    law trans(a, b, c) { le_trans(a, b, c) by crush([RelLe::holds]); by crush([RelLe::holds]) }
}
impl<T: Ord> Trans<T, T, T, RelEq> for RelGt {
    type Out = RelGt;
    law trans(a, b, c) by crush([RelGt::holds, RelEq::holds]);
}
impl<T: Ord> Trans<T, T, T, RelGt> for RelGt {
    type Out = RelGt;
    law trans(a, b, c) {
        lt_trans(c, b, a) by crush([RelGt::holds, T::cmp_antisym(a, b), T::cmp_antisym(b, c), Ordering::reverse]);
        by crush([RelGt::holds, T::cmp_antisym(a, c), Ordering::reverse])
    }
}
impl<T: Ord> Trans<T, T, T, RelGe> for RelGt {
    type Out = RelGt;
    law trans(a, b, c) {
        le_lt_trans(c, b, a) by crush([RelGt::holds, RelGe::holds, T::cmp_antisym(a, b), T::cmp_antisym(b, c), Ordering::reverse]);
        by crush([RelGt::holds, T::cmp_antisym(a, c), Ordering::reverse])
    }
}
impl<T: Ord> Trans<T, T, T, RelEq> for RelGe {
    type Out = RelGe;
    law trans(a, b, c) by crush([RelGe::holds, RelEq::holds]);
}
impl<T: Ord> Trans<T, T, T, RelGt> for RelGe {
    type Out = RelGt;
    law trans(a, b, c) {
        lt_le_trans(c, b, a) by crush([RelGe::holds, RelGt::holds, T::cmp_antisym(a, b), T::cmp_antisym(b, c), Ordering::reverse]);
        by crush([RelGt::holds, T::cmp_antisym(a, c), Ordering::reverse])
    }
}
impl<T: Ord> Trans<T, T, T, RelGe> for RelGe {
    type Out = RelGe;
    law trans(a, b, c) {
        le_trans(c, b, a) by crush([RelGe::holds, T::cmp_antisym(a, b), T::cmp_antisym(b, c), Ordering::reverse]);
        by crush([RelGe::holds, T::cmp_antisym(a, c), Ordering::reverse])
    }
}
impl Trans<Prop, Prop, Prop, RelEq> for RelImp {
    type Out = RelImp;
    law trans(a, b, c) by crush([RelImp::holds, RelEq::holds]);
}
impl Trans<Prop, Prop, Prop, RelImp> for RelImp {
    type Out = RelImp;
    law trans(a, b, c) by crush([RelImp::holds]);
}
impl Trans<Prop, Prop, Prop, RelIff> for RelImp {
    type Out = RelImp;
    law trans(a, b, c) by crush([RelImp::holds, RelIff::holds]);
}
impl Trans<Prop, Prop, Prop, RelEq> for RelIff {
    type Out = RelIff;
    law trans(a, b, c) by crush([RelIff::holds, RelEq::holds]);
}
impl Trans<Prop, Prop, Prop, RelImp> for RelIff {
    type Out = RelImp;
    law trans(a, b, c) by crush([RelIff::holds, RelImp::holds]);
}
impl Trans<Prop, Prop, Prop, RelIff> for RelIff {
    type Out = RelIff;
    law trans(a, b, c) by crush([RelIff::holds]);
}
