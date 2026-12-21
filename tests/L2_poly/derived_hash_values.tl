//! A derived `Hash` folds the value, field by field: values that compare equal hash alike, whatever
//! their addresses, padding or another variant's leftover bytes. The back end may refuse a unit,
//! but what it emits must run to 0.
#![oracle(faithful)]
#![run(0)]

use std::hash::{FxHasher, Hash, Hasher};
use std::alloc::hashmap::HashMap;
use lang::cmp::Eq;
use lang::int::{u8, u64};
use lang::option::Option;

#[derive(Eq, Hash)]
struct Slot<'a> {
    id: u8,
    name: &'a [u8],
}

#[derive(Eq, Hash)]
enum Tag {
    One(u64),
    Zero,
}

/// No bytes, so only its impl can tell `Marked` from `Plain`.
struct Mark;

impl Eq for Mark {
    fn eq(&self, other: &Mark) -> bool { true }
}

impl Hash for Mark {
    fn hash<H: Hasher>(&self, state: H) -> H { state.write_u64(99u64) }
}

#[derive(Eq, Hash)]
struct Marked {
    m: Mark,
    v: u64,
}

#[derive(Eq, Hash)]
struct Plain {
    v: u64,
}

fn digest<K: Hash>(k: &K) -> u64 {
    k.hash(FxHasher::new()).finish()
}

pub fn main() -> u8 with Alloc {
    let a: [u8; 3] = [1u8, 2u8, 3u8];
    let b: [u8; 3] = [1u8, 2u8, 3u8];
    let x = Slot { id: 7u8, name: &a };
    let y = Slot { id: 7u8, name: &b };
    if x != y { return 1u8; }
    if digest(&x) != digest(&y) { return 2u8; }
    let mut t = Tag::One(77u64);
    t = Tag::Zero;
    if digest(&t) != digest(&Tag::Zero) { return 3u8; }
    let mut m: HashMap<Tag, u64> = HashMap::new();
    let _ = m.insert(Tag::Zero, 5u64);
    let _ = m.insert(Tag::One(9u64), 6u64);
    match m.get(&t) {
        Option::Some(v) => if *v != 5u64 { return 4u8; },
        Option::None => return 5u8,
    }
    match m.get(&Tag::One(9u64)) {
        Option::Some(v) => if *v != 6u64 { return 6u8; },
        Option::None => return 7u8,
    }
    if digest(&Marked { m: Mark, v: 5u64 }) == digest(&Plain { v: 5u64 }) { return 8u8; }
    0u8
}
