//! Front-end negative oracle: an import must name an item of `lang` or `std`; a call through one
//! that names nothing would reach whatever C symbol has that name.
#![oracle(check_err("unknown-name"))]

use lang::int::u32;
use lang::trap::exit;

pub fn main() -> (r: u32) {
    exit(3u32);
    0u32
}
