//! A range pattern has no elaborated form; read as `_` it would take every value.
#![oracle(rejected)]

pub fn pick(x: u64) -> (r: u64)
    ensures x == 1u64 || r == 7u64
{
    match x {
        0u64..=5u64 => 7u64,
        _ => 8u64,
    }
}
