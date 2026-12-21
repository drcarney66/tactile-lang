#![oracle(unproved("proof failed for law `g`"))]
//! `let l = r; val(l)` recurses on `r`: the induction hypothesis is that of the value passed, not
//! of the field that had the name. `val` of this tree is 2.
use lang::ghost_num::Nat;
use lang::int::{u8, u64};

pub ghost enum E { Leaf(Nat), Node(E, E) }

pub open(pub) ghost fn val(e: E) -> Nat {
    match e {
        Leaf(n) => n,
        Node(l, r) => { let l = r; val(l) }
    }
}

pub fn g() -> (r: u64)
    ensures r as Nat == val(E::Node(E::Leaf(1), E::Leaf(2)))
{
    1u64
}

pub fn main() -> u8 { u8::truncate(g()) }
