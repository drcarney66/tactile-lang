//! Bodies nothing verifies are no obstacle when they can owe nothing.
#![oracle(pass)]

use lang::int::{u8, u64};

trait T {
    fn flag(&self) -> bool { true }
    fn same(&self, a: u64, b: u64) -> bool { if a == b { true } else { a < b } }
}
mod m {
    pub ghost fn zero(x: u64) -> bool { x == 0u64 }
}
fn f(x: u64) -> u64 {
    fn g(y: u64) -> u64 { y }
    x
}
pub fn main() -> u8 { 0u8 }
