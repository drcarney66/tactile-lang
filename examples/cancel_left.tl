//! Group left-cancellation proof via an equational `calc` chain.
//!
//! Demonstrates:
//! - supertrait hierarchy `pub trait Group: Monoid` carrying algebraic laws;
//! - equational `calc` proof starting with the base term terminated by `;`, using both applied
//!   laws (`G::unit_l(b)`), bare polymorphic law paths (`G::assoc`), and named `requires`
//!   hypotheses (`by same`);
//! - a concrete wrapping-integer group `WrapInt` and derived right-inverse law `inv_r`.

use derive::copy::derive;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::int::{u8, u64};

/// Associative binary operation with two-sided identity over a `Copy + Eq` type.
pub trait Monoid: Copy + Eq {
    /// Identity element for `Self::op`.
    fn unit() -> Self;

    /// Associative binary operation.
    fn op(a: Self, b: Self) -> Self;

    /// Associativity law.
    law assoc(a: Self, b: Self, c: Self)
        ensures Self::op(Self::op(a, b), c) == Self::op(a, Self::op(b, c));

    /// Left identity law.
    law unit_l(a: Self)
        ensures Self::op(Self::unit(), a) == a;

    /// Right identity law.
    law unit_r(a: Self)
        ensures Self::op(a, Self::unit()) == a;
}

/// Monoid equipped with left inverses.
pub trait Group: Monoid {
    /// Inverse of `a` under `Self::op`.
    fn inv(a: Self) -> Self;

    /// Left inverse law.
    law inv_l(a: Self)
        ensures Self::op(Self::inv(a), a) == Self::unit();
}

/// Left cancellation in any `Group`: `a * b == a * c` implies `b == c`.
pub law cancel_left<G: Group>(a: G, b: G, c: G)
    requires same: G::op(a, b) == G::op(a, c)
    ensures b == c
{
    calc {
        b;
        == G::op(G::unit(), b) by G::unit_l(b);
        == G::op(G::op(G::inv(a), a), b) by G::inv_l(a);
        == G::op(G::inv(a), G::op(a, b)) by G::assoc;
        == G::op(G::inv(a), G::op(a, c)) by same;
        == G::op(G::op(G::inv(a), a), c) by G::assoc;
        == G::op(G::unit(), c) by G::inv_l(a);
        == c by G::unit_l(c);
    }
}

/// Right inverse follows from `inv_l`, `assoc`, `unit_l`, `unit_r`, and `cancel_left`.
pub law inv_r<G: Group>(a: G)
    ensures G::op(a, G::inv(a)) == G::unit()
{
    assert eq_left: G::op(G::inv(a), G::op(a, G::inv(a))) == G::op(G::inv(a), G::unit()) by calc {
        G::op(G::inv(a), G::op(a, G::inv(a)));
        == G::op(G::op(G::inv(a), a), G::inv(a)) by G::assoc;
        == G::op(G::unit(), G::inv(a)) by G::inv_l(a);
        == G::inv(a) by G::unit_l(G::inv(a));
        == G::op(G::inv(a), G::unit()) by G::unit_r(G::inv(a));
    };
    cancel_left(G::inv(a), G::op(a, G::inv(a)), G::unit())
}

/// Additive group of wrapping 64-bit unsigned integers modulo `2^64`.
#[derive(Copy, Eq)]
pub struct WrapInt(pub u64);

impl Monoid for WrapInt {
    open fn unit() -> WrapInt {
        WrapInt(0u64)
    }

    open fn op(a: WrapInt, b: WrapInt) -> WrapInt {
        WrapInt(a.0.wrapping_add(b.0))
    }

    law assoc(a, b, c) by bv([WrapInt::op]);
    law unit_l(a) by simp([WrapInt::op, WrapInt::unit]);
    law unit_r(a) by simp([WrapInt::op, WrapInt::unit]);
}

impl Group for WrapInt {
    open fn inv(a: WrapInt) -> WrapInt {
        WrapInt(0u64.wrapping_sub(a.0))
    }

    law inv_l(a) by bv([WrapInt::op, WrapInt::inv, WrapInt::unit]);
}

/// Exercises `WrapInt`'s group operations and inverse laws.
pub fn main() -> u8 {
    let x = WrapInt(7u64);
    let ix = WrapInt::inv(x);
    if WrapInt::op(ix, x) == WrapInt::unit() && WrapInt::op(x, ix) == WrapInt::unit() {
        0u8
    } else {
        1u8
    }
}

/// Confirms `main` exits with `0u8`.
pub law main_ok()
    ensures main() == 0u8
    by eval([main::body]);
