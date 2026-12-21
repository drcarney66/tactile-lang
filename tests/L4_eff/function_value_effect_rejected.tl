//! A function named as a value may be called anywhere: its effects are those of where it is named.
#![oracle(check_err("row-outgrows-boundary"))]

pub fn f() {
    let g = std::os::exit::abort_process;
    g()
}

fn main() -> u8 { 0u8 }
