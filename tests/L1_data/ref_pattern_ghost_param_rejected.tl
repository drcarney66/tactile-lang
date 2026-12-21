//! A reference pattern on a ghost parameter took the token out of a shared reference: the caller
//! consumed it again.
#![oracle(check_err("move-out-of-ref"))]

use lang::int::u8;

linear ghost struct Tok { n: Nat }
ghost fn eat(t: Tok) { let Tok { n } = t; }

fn spend(ghost &t: &Tok) {
    ghost { eat(t); }
}

fn f(ghost t: Tok) {
    spend(ghost &t);
    spend(ghost &t);
    ghost { eat(t); }
}

pub fn main() -> u8 { 0u8 }
