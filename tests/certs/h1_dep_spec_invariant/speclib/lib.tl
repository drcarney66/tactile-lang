//! A `#[kernel]` spec declared in a dependency crate, and a ghost wrapper over it.

use lang::int::{u32, u64, usize};

#[kernel("SumSpec.sumPrefix")]
pub ghost fn spec_sum_prefix(xs: &[u32], i: usize) -> u64;

pub ghost fn empty_prefix(xs: &[u32]) -> u64 { spec_sum_prefix(xs, 0usize) }
