//! Every contextual keyword stays an ordinary name: as a local, and as a function called at the
//! start of a statement. Nothing may be read as a clause, item or `defer`/`comptime` form.
#![oracle(pass)]
#![run(0)]

use lang::int::u64;

fn requires(x: u64) -> u64 { x + 1u64 }
fn defer(x: u64) -> u64 { x + 2u64 }
fn open(x: u64) -> u64 { x + 3u64 }
fn comptime(x: u64) -> u64 { x + 4u64 }

fn calls() -> u64 {
    requires(0u64);
    defer(0u64);
    open(0u64);
    comptime(0u64);
    requires(0u64) + defer(0u64) + open(0u64) + comptime(0u64)
}

pub fn main() -> u64 {
    let mut requires = 1u64;
    let ensures = 2u64;
    let ok_if = 3u64;
    let exits = 4u64;
    let mut decreases = 5u64;
    let invariant = 6u64;
    let returns = 7u64;
    let with = 8u64;
    let from = 9u64;
    let mut open = 10u64;
    let linear = 11u64;
    let ctl = 12u64;
    let asm = 13u64;
    let mut comptime = 14u64;
    let mut quote = 15u64;
    let induction = 16u64;
    let using = 17u64;
    let mut defer = 18u64;
    let expr = 19u64;
    let arm = 20u64;
    let pat = 21u64;
    requires += 0u64;
    open = open + 0u64;
    comptime = comptime + 0u64;
    quote = quote + 0u64;
    defer = defer + 0u64;
    for _i in 0u64..5u64 {
        decreases -= 1u64;
    }
    if quote > 0u64 {
        quote += 0u64;
    }
    let sum = requires + ensures + ok_if + exits + decreases + invariant + returns + with + from
        + open + linear + ctl + asm + comptime + quote + induction + using + defer + expr + arm + pat;
    // 226 from the names (`decreases` ends at 0) and 10 from `calls`.
    sum + calls() - 236u64
}
