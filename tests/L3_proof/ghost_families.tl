//! L3_proof: indexed families of propositions (`ghost enum F(..) -> Prop`). Each rule is a
//! constructor, `induction h using F` is the recursor of the family's mutual block, with recursive
//! calls as its hypotheses and a motive arm for another member.
#![oracle(pass)]
#![run(0)]

use lang::ghost_num::{Nat, Prop};
use lang::int::u8;

pub ghost enum Even(n: Nat) -> Prop {
    zero() ensures Even(0),
    step(n: Nat) requires Even(n) ensures Even(n + 2),
}

pub law two()
    ensures Even(2)
{
    Even::zero();
    Even::step(0);
}

pub law even_not_one(n: Nat)
    requires h: Even(n)
    ensures n != 1
{
    induction h using Even {
        zero() => {}
        step(m, hm) => {}
    }
}

/// The first index is a parameter: every rule passes it on unchanged.
pub ghost enum Reach(a: Nat, b: Nat) -> Prop {
    refl(a: Nat) ensures Reach(a, a),
    next(a: Nat, b: Nat) requires Reach(a, b) ensures Reach(a, b + 1),
}

pub law reach_le(a: Nat, b: Nat)
    requires h: Reach(a, b)
    ensures a <= b
{
    induction h using Reach {
        refl(x) => {}
        next(x, y) => {
            reach_le(x, y);
        }
    }
}

/// `h1` depends on the induction's index, so the recursive call takes it again.
pub law reach_trans(a: Nat, b: Nat, c: Nat)
    requires h1: Reach(a, b)
    requires h2: Reach(b, c)
    ensures Reach(a, c)
{
    induction h2 using Reach {
        refl(x) => {}
        next(x, y) => {
            reach_trans(a, x, y);
            Reach::next(a, y);
        }
    }
}

pub ghost enum IsEven(n: Nat) -> Prop {
    zero() ensures IsEven(0),
    succ(n: Nat) requires IsOdd(n) ensures IsEven(n + 1),
}

pub ghost enum IsOdd(n: Nat) -> Prop {
    succ(n: Nat) requires IsEven(n) ensures IsOdd(n + 1),
}

pub law odd_one()
    ensures IsOdd(1)
{
    IsEven::zero();
    IsOdd::succ(0);
}

pub law mutual_not_one(n: Nat)
    requires h: IsEven(n)
    ensures n != 1
{
    induction h using IsEven {
        zero() => {}
        succ(m) => {}
        IsOdd(x) => x != 0
    }
}

/// A premise may use the family right of a quantifier.
pub ghost enum Below(n: Nat) -> Prop {
    mk(n: Nat) requires forall m: Nat { m < n ==> Below(m) } ensures Below(n),
}

pub law below_induction(n: Nat)
    requires h: Below(n)
    ensures n + 0 == n
{
    induction h using Below {
        mk(m, hm) => {}
    }
}

pub law below_zero()
    ensures Below(0)
{
    Below::mk(0);
}

/// One rule whose binders are all indices: the recursor eliminates into any universe.
pub ghost enum Same(a: Nat, b: Nat) -> Prop {
    refl(a: Nat) ensures Same(a, a),
}

pub law same_eq(a: Nat, b: Nat)
    requires h: Same(a, b)
    ensures a == b
{
    induction h using Same {
        refl(x) => {}
    }
}

pub ghost enum Never(n: Nat) -> Prop {}

pub law never(n: Nat)
    requires h: Never(n)
    ensures false
{
    induction h using Never {}
}

pub fn main() -> u8 {
    0u8
}
