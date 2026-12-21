//! A function that calls its closure outside a `handle` leaves the closure's effects to its caller.
#![oracle(check_err("row-outgrows-boundary"))]

pub effect Log {
    fn note(x: u64);
}

pub fn quietly<F: FnOnce() with Log>(body: F) {
    handle body() with {
        Log::note(x) => { resume }
    }
}

pub fn leaky<F: FnOnce() with Log>(body: F) {
    body()
}

pub fn silent() {
    quietly(|| Log::note(1u64))
}

pub fn f() {
    leaky(|| Log::note(1u64))
}

fn main() -> u8 { 0u8 }
