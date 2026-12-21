//! A call into a crate the check of the file does not load: what it may do is not known.
#![oracle(unproved("the effects of a called function are not known here"))]

use lang::int::u64;
use tcb::spec::abi::syscall::is_syscall_err;

pub fn f(x: u64) -> bool {
    is_syscall_err(x)
}

fn main() -> u8 { 0u8 }
