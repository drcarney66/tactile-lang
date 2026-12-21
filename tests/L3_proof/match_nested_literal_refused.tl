//! Elaboration tests only the outer pattern of an arm, so a literal inside one is refused.
#![oracle(rejected)]

use lang::option::Option;

pub fn pick(o: Option<u64>) -> (r: u64)
    ensures r != 1u64
{
    match o {
        Option::Some(3u64) => 1u64,
        Option::Some(x) => 2u64,
        Option::None => 3u64,
    }
}
