//! A method of a value whose type is settled only later was taken to borrow it shared, so a
//! linear token was redeemed twice.
#![oracle(check_err("unknown-receiver"))]

use lang::int::{u8, u32};
use std::default::Default;

linear struct Tok {
    n: u32,
}

impl Tok {
    fn redeem(self) -> u32 {
        let Tok { n } = self;
        n
    }
}

impl Default for Tok {
    fn default() -> Tok {
        Tok { n: 7u32 }
    }
}

pub fn main() -> u8 {
    let x = Default::default();
    let a = x.redeem();
    let b = x.redeem();
    let t: Tok = x;
    let Tok { n } = t;
    if a == b && n == 7u32 { 0u8 } else { 1u8 }
}
