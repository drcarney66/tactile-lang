//! L2_poly: contracted closures (`|x: T| -> (r: R) requires .. ensures .. { .. }`), flat
//! `f.requires(..)` / `f.ensures(..)` higher-order contracts, parenthesized `(Fn(..) with E) + Copy`
//! bounds, and non-escaping second-class `&mut`-capturing closures.
#![oracle(pass)]
#![run(26)]

use lang::copy::Copy;
use lang::fnops::{Fn, FnMut, FnOnce};
use lang::ghost_num::Int;
use lang::int::{u8, u64, usize};

/// Invokes a contracted `Fn` closure `f` once on `x`, propagating `E + F::Drop`.
pub fn apply_checked<effect E, F: Fn(u64) -> u64 with E>(x: u64, f: F) -> (r: u64) with E + F::Drop
    requires f.requires(x)
    ensures f.ensures(x, r)
    exits f.exits(x)
{
    f(x)
}

/// Invokes a `Copy` closure `f` twice in sequence; demonstrates parenthesizing a row-ending bound
/// before `+ Copy` (`F: (Fn(T) -> T with E) + Copy`).
pub fn apply_twice_copy<T: Copy, effect E, F: (Fn(T) -> T with E) + Copy>(x: T, f: F) -> (r: T) with E
    requires f.requires(x)
    requires forall y: T { f.ensures(x, y) ==> f.requires(y) }
    ensures exists y: T { f.ensures(x, y) && f.ensures(y, r) }
{
    let mid: T = f(x);
    f(mid)
}

/// Invokes a contracted `FnOnce(&mut u64) -> u64` closure on `slot`, flattening entry, copy-out,
/// and return value into `f.ensures(*old(slot), *slot, r)`.
pub fn mutate_in_place<effect E, F: FnOnce(&mut u64) -> u64 with E>(
    slot: &mut u64,
    f: F,
) -> (r: u64) with E + F::Drop
    requires f.requires(*slot)
    ensures f.ensures(*old(slot), *slot, r)
    exits f.exits(*old(slot), *slot)
{
    f(slot)
}

/// Non-escaping `FnMut` visitor over `&[u64]`, accepting second-class `&mut`-capturing closures.
pub fn visit_slice<effect E, F: FnMut(u64) -> () with E>(xs: &[u64], mut f: F) with E + F::Drop
    requires forall i in 0usize..xs.len() { f.requires(xs[i]) }
    ensures forall i in 0usize..xs.len() { f.ensures(xs[i], ()) }
    exits exists i in 0usize..xs.len() { f.exits(xs[i]) }
{
    for i in 0usize..xs.len()
        invariant forall j in 0usize..i { f.ensures(xs[j], ()) }
    {
        f(xs[i]);
    }
}

/// Exercises contracted closures, `Fn`/`FnOnce`/`FnMut` bounds, and second-class `&mut` capture,
/// computing and returning `26u8`.
pub fn main() -> u8 {
    let add_two = |x: u64| -> (r: u64)
        requires x <= 100u64
        ensures (r as Int) == (x as Int) + 2
    {
        x + 2u64
    };
    let a: u64 = apply_checked(4u64, add_two);
    let b: u64 = apply_twice_copy(
        3u64,
        |x: u64| -> (r: u64)
            requires x <= 100u64
            ensures (r as Int) == (x as Int) + 2
        {
            x + 2u64
        },
    );

    let mut cell: u64 = 5u64;
    let prev: u64 = mutate_in_place(
        &mut cell,
        |p: &mut u64| -> (old_v: u64)
            requires *p <= 100u64
            ensures old_v == *old(p) && (*p as Int) == (*old(p) as Int) + 3
        {
            let v: u64 = *p;
            *p = v + 3u64;
            v
        },
    );

    let nums: [u64; 3usize] = [1u64, 2u64, 2u64];
    let mut acc: u64 = 0u64;
    // Second-class closure capturing `&mut acc` instantiates non-escaping `F` in `visit_slice`.
    visit_slice(nums.as_slice(), |v: u64| {
        if v <= 10u64 && acc <= 100u64 {
            acc += v;
        }
    });

    // a = 6, b = 7, prev = 5, cell = 8, acc = 5 -> a + b + cell + acc = 26.
    if a == 6u64 && b == 7u64 && prev == 5u64 && cell == 8u64 && acc == 5u64 {
        u8::narrow(a + b + cell + acc)
    } else {
        1u8
    }
}

/// Agreement theorem tying `main`'s proof model to `#![run(26)]`.
pub law main_returns_run()
    ensures main() == 26u8
    by eval([main::body, apply_checked::body, apply_twice_copy::body, mutate_in_place::body, visit_slice::body]);
