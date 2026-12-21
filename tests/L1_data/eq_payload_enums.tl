//! `==` on enums with payloads compares the variant and every field of it, nested enums included,
//! and nothing else. The back end may refuse a unit, but what it emits must run to 0.
#![oracle(faithful)]
#![run(0)]

use lang::cmp::{Eq, Ord};
use lang::int::{u8, u64};
use lang::option::Option;
use lang::result::Result;

enum Msg {
    Quit,
    Move(u64, u64),
    Write(u64),
    Color { r: u8, g: u8, b: u8 },
}

#[derive(Eq, Ord)]
enum Rank {
    Low,
    Mid(u64, u64),
    High,
}

fn check_msg(a: u64, b: u64) -> u8 {
    if Msg::Move(1u64, a) == Msg::Move(1u64, b) { return 1u8; }
    if Msg::Move(1u64, a) != Msg::Move(1u64, a) { return 2u8; }
    if Msg::Move(a, a) == Msg::Write(a) { return 3u8; }
    if Msg::Write(a) == Msg::Write(b) { return 4u8; }
    let c = Msg::Color { r: 1u8, g: 2u8, b: 3u8 };
    let d = Msg::Color { r: 1u8, g: 2u8, b: 4u8 };
    if c == d { return 5u8; }
    if !(c != d) { return 6u8; }
    let e = Msg::Color { r: 1u8, g: 2u8, b: 3u8 };
    if c != e { return 7u8; }
    if Msg::Quit != Msg::Quit { return 8u8; }
    if Msg::Quit == Msg::Write(0u64) { return 9u8; }
    0u8
}

fn some_some(x: u64) -> Option<Option<u64>> {
    Option::Some(Option::Some(x))
}

fn check_nested(a: u64, b: u64) -> u8 {
    if some_some(a) == some_some(b) { return 1u8; }
    if some_some(a) != some_some(a) { return 2u8; }
    let n: Option<Option<u64>> = Option::Some(Option::None);
    let m: Option<Option<u64>> = Option::None;
    if n == m { return 3u8; }
    let ok: Result<u64, u64> = Result::Ok(a);
    let err: Result<u64, u64> = Result::Err(a);
    if ok == err { return 4u8; }
    let p: Option<(u64, u64)> = Option::Some((1u64, a));
    let q: Option<(u64, u64)> = Option::Some((1u64, b));
    if p == q { return 5u8; }
    if !(p != q) { return 6u8; }
    0u8
}

fn outcome(x: u64) -> Result<(), Msg> {
    if x > 10u64 { return Result::Err(Msg::Write(x)); }
    Result::Ok(())
}

fn check_constructed(a: u64) -> u8 {
    // The constructor's own argument does not fix the error type; the other operand does.
    if outcome(a) != Result::Ok(()) { return 1u8; }
    if Result::Ok(()) != outcome(a) { return 2u8; }
    if outcome(30u64) == Result::Ok(()) { return 3u8; }
    if outcome(30u64) != Result::Err(Msg::Write(30u64)) { return 4u8; }
    if outcome(30u64) == Result::Err(Msg::Write(31u64)) { return 5u8; }
    if some_some(a) != Option::Some(Option::Some(a)) { return 6u8; }
    0u8
}

fn check_rank(a: u64, b: u64) -> u8 {
    if !(Rank::Low < Rank::Mid(0u64, 0u64)) { return 1u8; }
    if !(Rank::Mid(1u64, a) < Rank::Mid(1u64, b)) { return 2u8; }
    if Rank::Mid(1u64, a) == Rank::Mid(1u64, b) { return 3u8; }
    if !(Rank::High > Rank::Mid(a, b)) { return 4u8; }
    if Rank::Mid(b, 0u64) <= Rank::Mid(a, 9u64) { return 5u8; }
    0u8
}

pub fn main() -> u8 {
    let m = check_msg(2u64, 3u64);
    if m != 0u8 { return m; }
    let n = check_nested(2u64, 3u64);
    if n != 0u8 { return 20u8.wrapping_add(n); }
    let r = check_rank(2u64, 3u64);
    if r != 0u8 { return 40u8.wrapping_add(r); }
    let c = check_constructed(2u64);
    if c != 0u8 { return 60u8.wrapping_add(c); }
    0u8
}
