//! Ghost code copies a token owner, so a by-value `drop` there consumes the token twice.
#![oracle(check_err("ghost-linear-copy"))]

use lang::int::{u32, u8};
use lang::drop::Drop;

linear struct Tok { n: u32 }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }
struct H { ghost t: Tok }
impl Drop for H { fn drop(self) { let H { ghost t } = self; ghost eat(t); } }

pub fn dup(h: H) -> H { ghost { h.drop(); } h }
pub fn via_ref(r: &H) { ghost { r.drop(); } }

fn main() -> u8 { 0u8 }
