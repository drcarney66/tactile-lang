//! `&[T; N]` is used as `&[T]` where the value itself is stored as a slice, also when the
//! slice type is inside what is being built, and a `mut` slice local holds a slice whatever it
//! was bound to. Several of these once reported `verdict=pass` and crashed or answered wrong.
#![oracle(pass)]
#![run(0)]

use lang::int::{u8, u64, usize};
use lang::option::Option;

pub struct Wrap<T> {
    pub t: T,
}

pub struct Field<'a> {
    pub f: Option<&'a [u64]>,
    pub k: u64,
}

const NESTED: &[&[u64]] = &[&[1u64], &[2u64, 3u64]];

/// The elements of a two or three element slice as digits.
fn code(s: &[u64]) -> u64 {
    if s.len() == 2usize {
        s[0usize].wrapping_mul(10u64).wrapping_add(s[1usize])
    } else if s.len() == 3usize {
        s[0usize].wrapping_mul(100u64).wrapping_add(s[1usize].wrapping_mul(10u64)).wrapping_add(s[2usize])
    } else {
        1000u64
    }
}

fn some_code(o: Option<&[u64]>) -> u64 {
    match o {
        Option::Some(s) => code(s),
        Option::None => 200u64,
    }
}

fn variants() -> u64 {
    let a: [u64; 2] = [3u64, 7u64];
    let nested: Option<Option<&[u64]>> = Option::Some(Option::Some(&a));
    let n = match nested {
        Option::Some(o) => some_code(o),
        Option::None => 0u64,
    };
    let paired: Option<(&[u64], u64)> = Option::Some((&a, 1u64));
    let p = match paired {
        Option::Some(t) => code(t.0),
        Option::None => 0u64,
    };
    let mut w = Field { f: Option::None, k: 0u64 };
    w.f = Option::Some(&a);
    if some_code(Option::Some(&a)) != 37u64 || n != 37u64 || p != 37u64 {
        return 1u64;
    }
    some_code(w.f)
}

fn literals() -> u64 {
    let a: [u64; 2] = [3u64, 7u64];
    let b: [u64; 3] = [1u64, 2u64, 3u64];
    let owned: [&[u64]; 2] = [&a, &b];
    let borrowed: &[&[u64]] = &[&a, &b];
    let repeated: &[&[u64]] = &[&a; 3];
    let wrapped: Wrap<[&[u64]; 2]> = Wrap { t: [&b, &a] };
    if code(owned[0usize]) != 37u64 || code(owned[1usize]) != 123u64 {
        return 1u64;
    }
    if borrowed.len() != 2usize || code(borrowed[1usize]) != 123u64 {
        return 2u64;
    }
    if repeated.len() != 3usize || code(repeated[2usize]) != 37u64 {
        return 3u64;
    }
    if code(wrapped.t[0usize]) != 123u64 || code(wrapped.t[1usize]) != 37u64 {
        return 4u64;
    }
    if NESTED.len() != 2usize || NESTED[1usize].len() != 2usize {
        return 5u64;
    }
    0u64
}

/// Each local is bound to an array and then holds a slice of another length.
fn locals(c: bool) -> u64 {
    let a: [u64; 2] = [3u64, 7u64];
    let b: [u64; 3] = [1u64, 2u64, 3u64];
    let mut s: &[u64] = &b;
    if c {
        s = &a;
    }
    let whole: &[u64] = &a;
    let mut t: &[u64] = &b;
    if c {
        t = whole;
    }
    let (mut u, k): (&[u64], u64) = (&b, 1u64);
    if c {
        u = &a[0usize..2usize];
    }
    let v = match whole {
        mut x => {
            if c {
                x = &b;
            }
            code(x)
        }
    };
    if c {
        if code(s) != 37u64 || code(t) != 37u64 || code(u) != 37u64 || v != 123u64 || k != 1u64 {
            return 1u64;
        }
    } else {
        if code(s) != 123u64 || code(t) != 123u64 || code(u) != 123u64 || v != 37u64 {
            return 2u64;
        }
    }
    0u64
}

fn total() -> u64 with div {
    let b: [u64; 3] = [1u64, 2u64, 3u64];
    let mut s: &[u64] = &b;
    let mut sum = 0u64;
    while s.len() > 0usize {
        sum = sum.wrapping_add(s[0usize]);
        s = &s[1usize..];
    }
    sum
}

pub fn main() -> u8 with div {
    if variants() != 37u64 {
        return 1u8;
    }
    if literals() != 0u64 {
        return 2u8;
    }
    if locals(true) != 0u64 {
        return 3u8;
    }
    if locals(false) != 0u64 {
        return 4u8;
    }
    if total() != 6u64 {
        return 5u8;
    }
    0u8
}
