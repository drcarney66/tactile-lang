//! A `for` loop over `v.iter()` runs once per element.
#![oracle(refuted("walk.ensures"))]

use lang::int::u64;

fn walk(v: &[u64]) -> (r: u64)
    ensures r == 0u64
{
    let mut r = 0u64;
    for x in v.iter() {
        r = 7u64;
    }
    r
}
