//! A type named like a trait keeps the effects of its own function.
#![oracle(check_err("row-outgrows-boundary"))]

use std::fmt::Display;

pub struct Shadow;
pub mod m {
    pub struct Display;
    impl Display {
        pub fn fmt() with World {
            let _n = std::os::env::argc();
        }
    }
}

pub fn g() {
    m::Display::fmt()
}

fn main() -> u8 { 0u8 }
