//! L5_reify: value `const` (`lit == f()` kernel-checked comptime evaluation) and item-comptime
//! `#[derive(..)]` + `comptime` item expansion.

#![oracle(pass)]
#![run(0)]

use derive::copy::derive;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::ghost_num::Nat;
use lang::int::{u8, u32, u64, usize};
use lang::ordering::Ordering;
use lang::reflect::{Items, MetaErr, Path};
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::clone::Clone;
use std::default::Default;
use std::effect::Steps;
use std::hash::{Hash, hash_one};

// ---- Value Comptime (`const` with `lit == f()` kernel check) ----------------------------------------

/// Ghost Fibonacci specification.
pub open(pub) ghost fn fib_spec(n: Nat) -> Nat
    decreases n
{
    if n == 0 {
        0
    } else if n == 1 {
        1
    } else {
        fib_spec(n - 1) + fib_spec(n - 2)
    }
}

/// Exponential upper bound: `fib_spec(n) <= 2^n` for every `n: Nat` (in particular,
/// `fib_spec(n) <= 2^21 = 2_097_152 <= u32::MAX` for every `n <= 21`).
pub law fib_spec_le_pow2(n: Nat)
    ensures fib_spec(n) <= (2 as Nat).pow(n)
    decreases n
{
    if n <= 1 {
        by simp([fib_spec])
    } else {
        fib_spec_le_pow2(n - 1);
        fib_spec_le_pow2(n - 2);
        by crush([fib_spec, Nat::pow])
    }
}

/// Pure bounded Fibonacci function evaluated at compile time into `FIB_10` (`lit == fib_ct(10)`).
pub open(pub) fn fib_ct(n: u32) -> (r: u32)
    requires n <= 20u32
    ensures (r as Nat) == fib_spec(n as Nat)
{
    let mut a: u32 = 0u32;
    let mut b: u32 = 1u32;
    let mut i: u32 = 0u32;
    while i < n
        invariant i <= n
        invariant (a as Nat) == fib_spec(i as Nat) && (b as Nat) == fib_spec((i as Nat) + 1)
        decreases n - i
    {
        ghost fib_spec_le_pow2((i as Nat) + 2);
        let next = a + b;
        a = b;
        b = next;
        i += 1u32;
    }
    a
}

/// Pure table builder evaluated at compile time into `POW2_TABLE`.
pub open(pub) fn build_pow2_table() -> (tbl: [u32; 8usize])
    ensures forall i in 0usize..8usize { tbl[i] == (1u32 << i) }
{
    let mut tbl: [u32; 8usize] = [0u32; 8usize];
    for i in 0usize..8usize
        invariant forall j in 0usize..i { tbl[j] == (1u32 << j) }
    {
        tbl[i] = 1u32 << u32::narrow(i);
    }
    tbl
}

/// Value-comptime constant checked by `55u32 == fib_ct(10u32)` in the kernel.
pub const FIB_10: u32 = fib_ct(10u32);

/// Value-comptime lookup table checked by `lit == build_pow2_table()` in the kernel.
pub const POW2_TABLE: [u32; 8usize] = build_pow2_table();

// ---- Item Comptime: `#[derive(..)]` & `comptime` Expansion --

/// Structural record deriving `Copy`, `Clone`, `Eq`, `Ord`, `Hash`, and `Default` in userland.
#[derive(Copy, Clone, Eq, Ord, Hash, Default)]
pub struct Point {
    pub x: u32,
    pub y: u32,
}

/// Unit-variant enum deriving `Copy`, `Clone`, `Eq`, and `Ord` in userland.
#[derive(Copy, Clone, Eq, Ord)]
pub enum Dir {
    North,
    East,
    South,
    West,
}

/// Item-comptime expander stamping a pair of constants and a reflexivity law for `ty` in one
/// hygiene scope.
pub fn stamp_offset_consts(ty: Path) -> (r: Result<Items, MetaErr>)
    with Steps + Alloc + div + trap
{
    Steps::tick(1u64);
    Result::Ok(quote {
        pub const STAMP_BASE: u32 = 100u32;
        pub const STAMP_NEXT: u32 = 101u32;

        pub law stamped_type_eq_refl(v: $ty)
            ensures v == v
            by simp;
    })
}

comptime stamp_offset_consts(Point);

// ---- Laws Over Value Comptime & Derived Implementations ---------------------------------------------

pub law comptime_consts_match()
    ensures FIB_10 == 55u32 && POW2_TABLE[7usize] == 128u32
    by eval([FIB_10, POW2_TABLE, fib_ct::body, build_pow2_table::body]);

pub law derived_point_default_is_origin()
    ensures Point::default() == (Point { x: 0u32, y: 0u32 })
    by crush([Point::default]);

pub law derived_point_ord_lex()
    ensures (Point { x: 1u32, y: 9u32 }).cmp(&(Point { x: 2u32, y: 0u32 })) == Ordering::Less
    by crush([Point::cmp]);

pub law derived_dir_ord_tag()
    ensures Dir::North.cmp(&Dir::West) == Ordering::Less
    by crush([Dir::cmp]);

pub law comptime_stamped_consts()
    ensures STAMP_BASE == 100u32 && STAMP_NEXT == 101u32
    by simp([STAMP_BASE, STAMP_NEXT]);

/// Exercises value-comptime constants, derived traits on `Point`/`Dir`, and `comptime`-stamped items.
pub fn main() -> u8 {
    let origin = Point::default();
    let p1 = Point { x: 1u32, y: 9u32 };
    let p2 = p1.clone();
    let p3 = Point { x: 2u32, y: 0u32 };

    let consts_ok = FIB_10 == 55u32
        && POW2_TABLE[0usize] == 1u32
        && POW2_TABLE[7usize] == 128u32
        && STAMP_BASE == 100u32
        && STAMP_NEXT == 101u32;
    let derive_ok = origin.x == 0u32
        && origin.y == 0u32
        && p1 == p2
        && p1.cmp(&p3) == Ordering::Less
        && hash_one(&p1) == hash_one(&p2)
        && Dir::North < Dir::East
        && Dir::South < Dir::West;

    if consts_ok && derive_ok {
        0u8
    } else {
        1u8
    }
}

pub law main_returns_run()
    ensures main() == 0u8
    by eval([main::body]);
