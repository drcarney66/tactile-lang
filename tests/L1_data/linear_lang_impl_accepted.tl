//! A linear type implements lang traits whose methods have no default. A file checked alone loads
//! no declaration of them.
#![oracle(faithful)]

use lang::int::{u32, u8};
use lang::deref::Deref;
use lang::drop::Drop;

linear struct Tok { n: u32 }

impl Drop for Tok {
    fn drop(self) { let Tok { n: _ } = self; }
}

impl Deref for Tok {
    type Target = u32;
    fn deref(&self) -> &u32 { &self.n }
}

impl Clone for Tok {
    fn clone(&self) -> Tok { Tok { n: self.n } }
}

pub fn run() -> u8 {
    let t = Tok { n: 1u32 };
    let u = t.clone();
    t.drop();
    u.drop();
    0u8
}

fn main() -> u8 { run() }
