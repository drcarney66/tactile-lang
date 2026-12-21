//! `T::act()` on a type parameter does what the trait's `act` declares.
#![oracle(check_err("row-outgrows-boundary"))]

pub trait Acts {
    fn act() with World;
}

pub fn g<T: Acts>() {
    T::act()
}

fn main() -> u8 { 0u8 }
