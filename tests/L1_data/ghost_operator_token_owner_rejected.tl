//! An operator in ghost code takes its operands by value.
#![oracle(check_err("ghost-linear-copy"))]

use lang::int::{u32, u8};
use lang::drop::Drop;

linear struct Tok { n: u32 }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }
struct H { ghost t: Tok }
impl Drop for H { fn drop(self) { let H { ghost t } = self; ghost eat(t); } }

impl std::ops::Add for H { type Output = H; fn add(self, rhs: H) -> H { rhs.drop(); self } }
pub fn dup(h: H, k: H) -> (H, H) { ghost { let z = h + k; } (h, k) }

fn main() -> u8 { 0u8 }
