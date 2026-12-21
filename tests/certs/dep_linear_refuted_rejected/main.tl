//! `if let` on a dependency's `linear enum` dropped the variant it did not match, whose payload
//! this crate had not listed.
//! alone: check_err row-outgrows-boundary
#![oracle(check_err("linear-discard"))]

use lang::int::{u32, u8};
use dep::m::{E, eat, mk_b};

pub fn drops_b() {
    let e = mk_b();
    if let E::A(t) = e {
        let _ = eat(t);
    }
}

fn main() -> u8 { 0u8 }
