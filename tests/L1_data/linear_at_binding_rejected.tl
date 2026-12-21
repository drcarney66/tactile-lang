//! `w @ Two { a, .. }` made two owners of one linear value: the `Tok` was consumed through `a`
//! and again through `w`.
#![oracle(check_err("binding-alias"))]

use lang::int::{u32, u8};

linear struct Tok { n: u32 }

linear struct Two { a: Tok, k: u32 }

fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

fn eat2(t: Two) -> u32 { let Two { a, k } = t; eat(a).wrapping_add(k) }

pub fn twice() -> u32 {
    let w @ Two { a, k } = Two { a: Tok { n: 1u32 }, k: 0u32 };
    eat(a).wrapping_add(eat2(w))
}

fn main() -> u8 { 0u8 }
