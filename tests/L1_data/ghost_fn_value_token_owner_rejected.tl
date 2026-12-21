//! An executable function made a `ghost fn` value takes its argument when ghost code calls it.
#![oracle(check_err("ghost-linear-copy"))]

use lang::int::{u32, u8};
use lang::drop::Drop;

linear struct Tok { n: u32 }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }
struct H { ghost t: Tok }
impl Drop for H { fn drop(self) { let H { ghost t } = self; ghost eat(t); } }

fn drop_it(x: H) { x.drop(); }
pub fn dup(h: H) -> H {
    ghost {
        let o: Option<ghost fn(H) -> ()> = Option::Some(drop_it);
        match o { Option::Some(f) => f(h), Option::None => {} }
    }
    h
}

fn main() -> u8 { 0u8 }
