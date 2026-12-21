//! Fields by name and by index through references, nesting and generics must keep working.
#![oracle(pass)]
#![run(16)]

use lang::copy::Copy;
use lang::int::u32;

pub struct P(u32, u32);

pub struct S<T> { pub v: T }

impl<T: Copy> S<T> {
    pub fn get(&self) -> T { self.v }
}

pub fn main() -> (r: u32) {
    let p = P(1u32, 2u32);
    let q = &p;
    let t = ((3u32, 4u32), 5u32);
    let r = &t;
    let s = S { v: 6u32 };
    q.1.wrapping_add((r.0).1).wrapping_add(t.0.0).wrapping_add(s.v).wrapping_add(p.0)
}
