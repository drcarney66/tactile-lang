//! `&mut` borrows elaboration writes back: named places, fields, aliases, call arguments and
//! method receivers, including indexed places passed to a call.
#![oracle(pass)]
#![run(0)]

pub struct C { pub v: u64, pub w: u64 }
pub struct D { pub c: C }

impl C {
    pub fn set(&mut self) { self.v = 7u64; }
}

fn set(s: &mut u64) { *s = 7u64; }
fn forward(p: &mut u64) { set(p); }
fn reborrow(x: &mut u64) {
    let s = &mut *x;
    *s = 7u64;
}

fn main() -> u8 {
    let mut x = 1u64;
    {
        let s = &mut x;
        *s = 7u64;
    }
    if x != 7u64 { return 1u8; }
    let mut c = C { v: 1u64, w: 0u64 };
    {
        let s = &mut c;
        s.v = 7u64;
    }
    if c.v != 7u64 { return 2u8; }
    let mut d = D { c: C { v: 1u64, w: 0u64 } };
    set(&mut d.c.v);
    if d.c.v != 7u64 { return 3u8; }
    let mut a = [C { v: 1u64, w: 0u64 }, C { v: 2u64, w: 0u64 }];
    set(&mut a[1usize].v);
    if a[1usize].v != 7u64 { return 4u8; }
    a[0usize].set();
    if a[0usize].v != 7u64 { return 5u8; }
    let mut y = 1u64;
    forward(&mut y);
    if y != 7u64 { return 6u8; }
    let mut z = 1u64;
    reborrow(&mut z);
    if z != 7u64 { return 7u8; }
    0u8
}
