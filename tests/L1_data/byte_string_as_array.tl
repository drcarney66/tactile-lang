//! A byte string literal is elaborated as an array, so where a reference to an array is expected
//! it is typed as one, also inside what is being built, and as a slice elsewhere.
#![oracle(pass)]

use lang::int::{u8, u64, usize};
use lang::option::Option;

pub struct Tag<'a> {
    pub t: &'a [u8; 3],
}

fn last(x: &[u8; 3]) -> u8 { x[2usize] }

fn tagged() -> &'static [u8; 3] { b"abc" }

pub fn arrays(c: bool, a: &[u8; 3]) -> u64 {
    let x: &[u8; 3] = b"def";
    let t = Tag { t: b"ghi" };
    let o: Option<&[u8; 3]> = Option::Some(b"jkl");
    let pair: [&[u8; 2]; 2] = [b"mn", b"op"];
    let tup: (&[u8; 3], u64) = (b"qrs", 1u64);
    let owned: [u8; 3] = *b"tuv";
    let picked: &[u8; 3] = if c { a } else { b"wxy" };
    let s: &[u8] = b"zz";
    if last(x) != b'f' || last(t.t) != b'i' || last(tagged()) != b'c' || last(b"123") != b'3' {
        return 1u64;
    }
    match o {
        Option::Some(y) => if y[0usize] != b'j' {
            return 2u64;
        },
        Option::None => return 3u64,
    }
    if pair[1usize][0usize] != b'o' || tup.0[0usize] != b'q' || owned[2usize] != b'v' {
        return 4u64;
    }
    if picked[0usize] == 0u8 || s.len() != 2usize {
        return 5u64;
    }
    0u64
}
