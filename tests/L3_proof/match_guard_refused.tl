//! Elaboration does not test a guard, so a `match` with one is never verified. On the machine
//! `pick(5)` is 1, so the contract is false.
#![oracle(rejected)]

pub fn pick(x: u64) -> (r: u64)
    ensures x == 1u64 || r == 2u64
{
    match x {
        n if n > 100u64 => 2u64,
        _ => 1u64,
    }
}
