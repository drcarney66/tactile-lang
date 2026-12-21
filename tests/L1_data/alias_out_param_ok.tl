//! A `&mut` struct that holds a reference stays usable while its source is only read.
#![oracle(pass)]

use lang::int::u32;

pub struct C { pub n: u32, pub m: u32 }
pub struct Cursor { pub src: &u32, pub pos: u32 }

fn advance(cur: &mut Cursor)
    ensures cur.pos == 1u32
{
    cur.pos = 1u32;
}

pub fn f(c: &mut C) -> (out: u32)
    ensures out == 1u32
{
    let mut cur = Cursor { src: &c.n, pos: 0u32 };
    advance(&mut cur);
    c.m = 5u32;
    let _ = *cur.src;
    cur.pos
}
