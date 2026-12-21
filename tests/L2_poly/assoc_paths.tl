//! Associated types by the shorthand, equality bounds, calls through parameters and `Self`,
//! bounds' trait arguments, methods of later `impl`s and drops of parameters' values.
#![oracle(faithful)]
#![run(0)]

use lang::int::{u8, u32, u64};
use lang::bool::bool;

pub trait Src {
    type Item;
    fn first(&self) -> Self::Item;
}

pub struct S {
    pub n: u64,
}

impl Src for S {
    type Item = u64;
    fn first(&self) -> u64 { self.n }
}

fn take<T: Src>(t: &T) -> T::Item {
    t.first()
}

fn take_u64<T: Src<Item = u64>>(t: &T) -> u64 {
    t.first()
}

pub trait Make {
    fn make(x: u64) -> Self;
    fn twice(x: u64) -> Self {
        Self::make(x)
    }
}

pub struct Wrap {
    pub v: u64,
}

impl Make for Wrap {
    fn make(x: u64) -> Wrap { Wrap { v: x } }
}

fn build<T: Make>(x: u64) -> T {
    T::make(x)
}

pub trait Get<A> {
    fn get(&self) -> A;
}

impl Get<u32> for S {
    fn get(&self) -> u32 { 2u32 }
}

fn got<T: Get<u32>>(t: &T) -> u32 {
    let v: u32 = t.get();
    v
}

fn late() -> u64 {
    let x: u64 = Later::id(5u64);
    x
}

pub struct Later {}

impl Later {
    fn id(x: u64) -> u64 { x }
}

fn moved<T>(x: T) with T::Drop {
    let y = x;
}

pub fn main() -> u8 {
    let s = S { n: 7u64 };
    let w: Wrap = build::<Wrap>(3u64);
    moved(1u32);
    if take(&s) == 7u64 && take_u64(&s) == 7u64 && w.v == 3u64 && got(&s) == 2u32 && late() == 5u64 {
        0u8
    } else {
        1u8
    }
}
