//! L3_proof: the machine integers inside a compound value are in range wherever a proof binds one:
//! quantifiers, law parameters, family rules and runtime contracts.
#![oracle(pass)]
#![run(0)]

use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u16, u32};
use lang::option::Option;
use lang::seq::Seq;

pub struct B { pub v: u8 }

pub struct W<T> { pub w: T }

pub enum E { A(u8), Z }

pub law tuple_fits() ensures forall p: (u8, u16) { p.0 < 256 && p.1 < 65536 } {}

pub law field_fits() ensures forall b: B { b.v < 256 } {}

pub law generic_field_fits() ensures forall w: W<u8> { w.w < 256 } {}

pub law param_fits(p: (u8, u8)) ensures p.0 < 256 {}

pub open(pub) ghost fn total(p: (u8, u8)) -> (r: Nat) ensures r <= 510 { p.0 as Nat + p.1 as Nat }

pub law total_fits(p: (u8, u8)) ensures total(p) <= 510 {}

pub ghost fn twice(x: u8) -> Nat { x as Nat + x as Nat }

pub law twice_le(a: u8) ensures twice(a) <= 510 {}

/// A proof step takes each binder past the range of the one before.
pub law steps_fit() ensures forall p: (u8, u8), q: (u8, u8) { twice(p.1) <= 510 && twice(q.0) <= 510 } {
    assert forall p: (u8, u8), q: (u8, u8) { twice(p.1) <= 510 && twice(q.0) <= 510 }
    by forall p: (u8, u8), q: (u8, u8) {
        twice_le(p.1);
        twice_le(q.0);
        true
    };
}

pub ghost enum Lt(p: (u8, u8)) -> Prop {
    mk(p: (u8, u8)) requires p.0 < p.1 ensures Lt(p),
}

pub law lt_bound(p: (u8, u8)) requires h: Lt(p) ensures p.0 < 255 {
    induction h using Lt { mk(q, lt) => {} }
}

pub ghost enum Held() -> Prop {
    mk(b: B, o: Option<u8>, e: E, s: Seq<u8>) requires b.v == 3 ensures Held(),
}

pub law held() ensures Held() {
    Held::mk(B { v: 3 }, Option::Some(4), E::A(5), Seq::empty().push(6));
}

pub ghost enum Deep() -> Prop {
    mk(g: [[u8; 1usize]; 1usize], t: (u8, (u8, [u8; 1usize]))) ensures Deep(),
}

/// The ranges of a nested witness are proved where the rule is applied.
pub law deep() ensures Deep() {
    Deep::mk([[201]], (1, (2, [3])));
}

pub fn keep(x: (u8, u8)) -> (r: (u8, u8))
    requires Lt(x)
    ensures Lt(r)
    ensures forall p: (u8, u8) { p.0 < 256 }
{
    x
}

pub fn main() -> u8 {
    0u8
}
