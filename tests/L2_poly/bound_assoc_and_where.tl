//! A projection meets what its trait declares and what the caller's `where` clause says.
#![oracle(pass)]

pub trait Tag {}
impl Tag for u32 {}
pub trait Source {
    type Item: Copy;
}
pub struct One {}
impl Source for One {
    type Item = u32;
}

fn need_copy<T: Copy>(x: &T) -> u8 { 0u8 }
fn need_tag<T: Tag>(x: &T) -> u8 { 0u8 }
fn copies<S: Source>(s: &S, x: &S::Item) -> u8 { need_copy(x) }
fn tags<S: Source>(s: &S, x: &S::Item) -> u8 where S::Item: Tag { need_tag(x) }

pub fn main() -> u8 {
    let a = 3u32;
    let _ = copies(&One {}, &a);
    tags(&One {}, &a)
}
