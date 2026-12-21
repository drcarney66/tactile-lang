//! expect: 0
//! A `&mut` bound or passed as a `&` is a shared reference: it reads the value it borrows, and
//! re-pointing it writes nothing into that value. A `&` local made from `&mut` once stayed a
//! mutable alias, so each re-pointing below wrote into the borrowed place.
use lang::int::{u8, u64, usize};

pub struct P { pub x: u64, pub y: u64 }

impl P {
    fn sum(&self) -> u64 { self.x * 10u64 + self.y }
}

type R<'a> = &'a u64;

const B: u64 = 7u64;
const Q: P = P { x: 8u64, y: 9u64 };

fn get(x: &u64) -> u64 { *x }

fn repointed(mut x: &u64) -> u64 {
    x = &B;
    *x
}

fn scalar() -> u64 {
    let mut a = 3u64;
    let b = 4u64;
    let mut s: &u64 = &mut a;
    let was = *s;
    s = &b;
    was * 100u64 + *s * 10u64 + a
}

fn field() -> u64 {
    let mut p = P { x: 1u64, y: 2u64 };
    let mut s: &u64 = &mut p.x;
    s = &B;
    *s * 100u64 + p.sum()
}

fn record() -> u64 {
    let mut mine = P { x: 1u64, y: 2u64 };
    let mut view: &P = &mut mine;
    let was = view.sum();
    view = &Q;
    was * 10000u64 + view.sum() * 100u64 + mine.sum()
}

fn slice() -> u64 {
    let mut a: [u64; 2] = [3u64, 5u64];
    let b: [u64; 3] = [1u64, 2u64, 4u64];
    let mut s: &[u64] = &mut a;
    let was = s[1usize];
    s = &b;
    was * 1000u64 + s[2usize] * 100u64 + a[1usize] * 10u64 + (a.len() as u64)
}

fn branch(c: bool) -> u64 {
    let mut a = 3u64;
    let b = 4u64;
    let mut s: &u64 = &mut a;
    if c {
        s = &b;
    }
    *s * 10u64 + a
}

fn looped() -> u64 with div {
    let mut a = 3u64;
    let b = 4u64;
    let mut s: &u64 = &mut a;
    let mut sum = 0u64;
    let mut i = 0u64;
    while i < 3u64 {
        sum = sum * 10u64 + *s;
        s = &b;
        i += 1u64;
    }
    sum * 10u64 + a
}

fn reborrowed(p: &mut u64) -> u64 {
    let mut s: &u64 = &mut *p;
    let was = *s;
    s = &B;
    was * 10u64 + *s
}

fn named_type() -> u64 {
    let mut a = 3u64;
    let mut s: R<'_> = &mut a;
    s = &B;
    *s * 10u64 + a
}

fn arguments() -> u64 {
    let mut a = 3u64;
    let x = get(&mut a);
    let y = repointed(&mut a);
    x * 100u64 + y * 10u64 + a
}

pub fn main() -> u8 with div {
    if scalar() != 343u64 {
        return 1u8;
    }
    if field() != 712u64 {
        return 2u8;
    }
    if record() != 128912u64 {
        return 3u8;
    }
    if slice() != 5452u64 {
        return 4u8;
    }
    if branch(true) != 43u64 || branch(false) != 33u64 {
        return 5u8;
    }
    if looped() != 3443u64 {
        return 6u8;
    }
    let mut n = 2u64;
    if reborrowed(&mut n) != 27u64 || n != 2u64 {
        return 7u8;
    }
    if named_type() != 73u64 {
        return 8u8;
    }
    if arguments() != 373u64 {
        return 9u8;
    }
    0u8
}
