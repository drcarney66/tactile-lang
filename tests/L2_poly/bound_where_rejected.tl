//! A `where` bound on an associated type is met at each call, as a parameter's bound is.
#![oracle(check_err("trait-bound-unsatisfied"))]

pub trait Source {
    type Item;
}
pub trait Tag {}
pub struct K {}
pub struct One {}
impl Source for One {
    type Item = K;
}

fn tagged<S: Source>(s: &S) -> u8 where S::Item: Tag { 0u8 }

pub fn main() -> u8 {
    tagged(&One {})
}
