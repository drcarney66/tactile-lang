//! A generic `ghost fn` consumed its `?Discard` parameter, which a caller instantiated with a
//! token owner it only copies.
#![oracle(check_err("ghost-linear-copy"))]

use lang::int::{u32, u8, usize};
use lang::drop::Drop;

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }
struct H { ghost t: Tok }
fn take_ghost(ghost h: H) {}
impl Drop for H { fn drop(self) { let H { ghost t } = self; ghost eat(t); } }
trait Use: ?Discard { fn use_it(self); }
impl Use for H { fn use_it(self) { let H { ghost t } = self; ghost eat(t); } }
ghost fn g<T: Use + ?Discard>(x: T) { x.use_it() }
pub fn dup(h: H) -> H { ghost g(h); h }
fn main() -> u8 { 0u8 }
