//! The C back end makes the system call in place of the body the verifier reads, so `#[syscall]`
//! on a function with a body is refused.
#![oracle(check_err("misplaced-attribute"))]

use lang::int::{u64, u8};

#[syscall("close")]
fn f(fd: u64) -> (r: u64)
    ensures r == 0u64
{
    0u64
}

pub fn main() -> (code: u8)
    ensures code == 0u8
{
    let r = f(999u64);
    if r == 0u64 { 0u8 } else { 1u8 }
}
