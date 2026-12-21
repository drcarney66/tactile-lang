//! Primitives meet `lang`'s `Eq` by what they are, not a program's own trait of that name.
#![oracle(check_err("trait-bound-unsatisfied"))]

pub trait Eq {
    fn tag(&self) -> u8;
}

fn f<T: Eq>(x: &T) -> u8 { x.tag() }

pub fn main() -> u8 {
    let a = 3u32;
    f(&a)
}
