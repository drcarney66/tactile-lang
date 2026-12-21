//! `linear` values consumed once on every path: branches, `match` arms, early `return`, `continue`,
//! `defer`, payloads and reassignment after the old value is gone.
#![oracle(faithful)]

use lang::bool::bool;
use lang::int::{u32, u8};
use lang::option::Option;

linear struct Tok { n: u32 }

fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

fn branches(c: bool, x: u32) -> u32 {
    let t = mk();
    let u = mk();
    let a = if c { eat(t) } else { eat(t) };
    let b = match x {
        0u32 => eat(u),
        _ => {
            let Tok { n } = u;
            n
        }
    };
    a.wrapping_add(b)
}

fn early(c: bool) -> u32 {
    let t = mk();
    if c {
        return eat(t);
    }
    eat(t)
}

fn looped(c: bool) -> u32 {
    let mut i = 0u32;
    while i < 3u32
        decreases 3u32 - i
    {
        let t = mk();
        i = i + 1u32;
        if c {
            let n = eat(t);
            continue;
        }
        let m = eat(t);
    }
    i
}

fn deferred(c: bool) -> u32 {
    let t = mk();
    defer { let n = eat(t); }
    if c {
        return 1u32;
    }
    0u32
}

fn payload(o: Option<Tok>) -> u32 {
    match o {
        Option::Some(t) => eat(t),
        Option::None => 0u32,
    }
}

fn reassigned() -> u32 {
    let mut t = mk();
    let n = eat(t);
    t = mk();
    n.wrapping_add(eat(t))
}

fn main() -> u8 {
    let n = branches(true, 1u32)
        .wrapping_add(early(true))
        .wrapping_add(looped(false))
        .wrapping_add(deferred(true))
        .wrapping_add(payload(Option::None))
        .wrapping_add(reassigned());
    0u8
}
