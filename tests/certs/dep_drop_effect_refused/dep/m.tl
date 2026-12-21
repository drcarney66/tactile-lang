use lang::int::{i32, u64};
use lang::world::World;

#[syscall("exit_group")]
fn exit_group(status: i32) -> ! with World
    ensures false;

/// Ends the process when dropped empty.
pub struct Guard {
    pub left: u64,
}

impl Drop for Guard {
    effect E = World;

    fn drop(self) with World {
        let Guard { left } = self;
        if left == 0u64 { exit_group(3i32); }
    }
}

pub struct Holder {
    pub guard: Guard,
}

pub fn hold() -> Holder { Holder { guard: Guard { left: 0u64 } } }
