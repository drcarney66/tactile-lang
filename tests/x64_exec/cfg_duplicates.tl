//! expect: 42
//! Both back ends compile the program `cfg` keeps, not the last definition of each name.

use lang::int::{u8, u64};

fn limit() -> u64 {
    10u64
}

#[cfg(test)]
fn limit() -> u64 {
    1000u64
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn word() -> u64 {
    20u64
}

#[cfg(not(any(target_os = "linux", test)))]
fn word() -> u64 {
    1u64
}

#[cfg(target_os = "linux")]
const OFFSET: u64 = 7u64;

#[cfg(target_os = "macos")]
const OFFSET: u64 = 100u64;

mod inner {
    use lang::int::u64;

    pub fn pick() -> u64 {
        3u64
    }

    #[cfg(target_arch = "aarch64")]
    pub fn pick() -> u64 {
        99u64
    }
}

use inner::pick;

pub fn main() -> (code: u8) {
    u8::truncate(limit() + word() + OFFSET + pick() + 2u64)
}
