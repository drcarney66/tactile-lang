//! A destructor runs where a value is dropped: `close` drops its parameter, so it acts on the
//! world, which its `with ()` denies.
#![oracle(check_err("row-outgrows-boundary"))]

use lang::int::{i32, u64};
use lang::world::World;

#[syscall("exit_group")]
fn exit_group(status: i32) -> ! with World
    ensures false;

struct Guard {
    left: u64,
}

impl Drop for Guard {
    effect E = World;

    fn drop(self) with World {
        let Guard { left } = self;
        if left == 0u64 { exit_group(3i32); }
    }
}

fn close(g: Guard) -> u64 with () { 0u64 }

pub fn f() -> u64 with World { close(Guard { left: 0u64 }) }

fn main() -> u8 { 0u8 }
