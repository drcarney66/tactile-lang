//! An `impl` method may not declare an effect that the trait's method does not: a call through the
//! trait brings only the trait's row.
#![oracle(check_err("row-outgrows-boundary"))]

pub trait Acts {
    fn act();
}

pub struct S { v: u8 }

impl Acts for S {
    fn act() with World {
        std::os::exit::abort_process()
    }
}

pub fn g<T: Acts>() {
    T::act()
}

pub fn h() {
    g::<S>()
}

fn main() -> u8 { 0u8 }
