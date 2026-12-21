//! A map applied to the elements of a sequence checks each against its key type.
#![oracle(unproved("value may not fit its machine integer type"))]

use lang::int::{u64, u8};
use lang::option::Option;
use lang::seq::Seq;

pub law bad(xs: Seq<u64>)
    requires xs == Seq::singleton(1000u64)
    ensures { let f: Map<u8, u8> = |k: u8| Option::Some(k); let r: Seq<Option<u8>> = xs.map(f); r.index_at(0) == Option::Some(1000) }
    by crush([]);

pub fn main() -> u8 { 0u8 }
