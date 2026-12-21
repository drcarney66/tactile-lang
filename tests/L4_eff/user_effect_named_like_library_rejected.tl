//! A user effect named `World` is not `lang`'s: the `exit` here does `lang`'s `World`.
#![oracle(rejected)]

effect World {
    fn ping() -> u64;
}

pub fn go() -> u8 with World { std::os::exit::exit(3u8) }

pub fn main() -> u8 with World { go() }
