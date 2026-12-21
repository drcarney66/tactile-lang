//! Enums whose smaller variant holds a slice, also nested, in tuples, structs, arrays and generic
//! instances: the slice's referent keeps its frame slot while the value is live.
//! expect: 0
use lang::copy::Copy;
use lang::int::{u8, u64, usize};
use lang::option::Option;
use lang::result::Result;

pub struct Huge { pub a: u64, pub b: u64, pub c: u64, pub d: u64, pub e: u64, pub f: u64 }
pub struct Wr<'a> { pub s: &'a [u64], pub k: u64 }
impl Copy for Huge {}
impl Copy for Wr {}
impl Copy for E {}
pub enum E<'a> { A(Huge), B(Wr<'a>) }
pub enum Deep<'a> { Flat(Huge), In(E<'a>) }
pub enum Pair<'a> { Large(Huge), Two((u64, Wr<'a>)) }
pub enum G<T> { Large(Huge), Held(T) }
pub struct Holder<'a> { pub e: E<'a>, pub k: u64 }
pub enum Own<'a> { Bytes([u64; 4]), Ref(u64, &'a [u64]) }

fn head(s: &[u64]) -> u64 { if s.len() > 0usize { s[0usize] } else { 0u64 } }

fn of_e(e: E) -> u64 {
    match e {
        E::B(w) => head(w.s),
        E::A(h) => h.a,
    }
}

fn wrap(y: &[u64]) -> E { E::B(Wr { s: y, k: 0u64 }) }

fn via_enum(x: u64) -> u64 {
    let arr: [u64; 2usize] = [x, x];
    let r: E = wrap(&arr);
    let other: [u64; 2usize] = [99u64, 99u64];
    of_e(r).wrapping_mul(1000u64).wrapping_add(other[1usize])
}

fn parse(input: &[u64]) -> Result<Huge, Wr> { Result::Err(Wr { s: input, k: 1u64 }) }

fn of_result(r: Result<Huge, Wr>) -> u64 {
    match r {
        Result::Ok(h) => h.a,
        Result::Err(w) => head(w.s),
    }
}

fn via_result(x: u64) -> u64 {
    let input: [u64; 3usize] = [x, x, x];
    let r: Result<Huge, Wr> = parse(&input);
    let scratch: [u64; 3usize] = [7u64, 7u64, 7u64];
    let got = of_result(r);
    got.wrapping_mul(1000u64).wrapping_add(scratch[2usize])
}

fn deep(y: &[u64]) -> Deep { Deep::In(E::B(Wr { s: y, k: 0u64 })) }

fn of_deep(r: Deep) -> u64 {
    match r {
        Deep::In(e) => of_e(e),
        Deep::Flat(h) => h.a,
    }
}

fn via_nested(x: u64) -> u64 {
    let arr: [u64; 4usize] = [x, x, x, x];
    let r: Deep = deep(&arr);
    let other: [u64; 4usize] = [98u64, 98u64, 98u64, 98u64];
    let got = of_deep(r);
    got.wrapping_mul(1000u64).wrapping_add(other[3usize])
}

fn pair(y: &[u64]) -> Pair { Pair::Two((3u64, Wr { s: y, k: 0u64 })) }

fn of_pair(r: Pair) -> u64 {
    match r {
        Pair::Two(t) => { let (n, w) = t; head(w.s).wrapping_add(n) }
        Pair::Large(h) => h.a,
    }
}

fn via_tuple(x: u64) -> u64 {
    let arr: [u64; 3usize] = [x, x, x];
    let r: Pair = pair(&arr);
    let other: [u64; 3usize] = [97u64, 97u64, 97u64];
    let got = of_pair(r);
    got.wrapping_mul(1000u64).wrapping_add(other[2usize])
}

fn held(y: &[u64]) -> G<Wr> { G::Held(Wr { s: y, k: 0u64 }) }

fn of_held(r: G<Wr>) -> u64 {
    match r {
        G::Held(w) => head(w.s),
        G::Large(h) => h.a,
    }
}

fn via_generic(x: u64) -> u64 {
    let arr: [u64; 2usize] = [x, x];
    let r: G<Wr> = held(&arr);
    let other: [u64; 2usize] = [96u64, 96u64];
    let got = of_held(r);
    got.wrapping_mul(1000u64).wrapping_add(other[1usize])
}

fn of_option(r: Option<E>) -> u64 {
    match r {
        Option::Some(e) => of_e(e),
        Option::None => 0u64,
    }
}

fn via_option(x: u64) -> u64 {
    let arr: [u64; 2usize] = [x, x];
    let r: Option<E> = Option::Some(wrap(&arr));
    let other: [u64; 2usize] = [95u64, 95u64];
    let got = of_option(r);
    got.wrapping_mul(1000u64).wrapping_add(other[1usize])
}

fn hold(y: &[u64]) -> Holder { Holder { e: wrap(y), k: 4u64 } }

fn via_struct(x: u64) -> u64 {
    let arr: [u64; 2usize] = [x, x];
    let h: Holder = hold(&arr);
    let other: [u64; 2usize] = [94u64, 94u64];
    let got = of_e(h.e).wrapping_add(h.k);
    got.wrapping_mul(1000u64).wrapping_add(other[1usize])
}

fn via_array(x: u64) -> u64 {
    let arr: [u64; 2usize] = [x, x];
    let es: [E; 2usize] = [wrap(&arr), E::A(Huge { a: 1u64, b: 0u64, c: 0u64, d: 0u64, e: 0u64, f: 0u64 })];
    let other: [u64; 2usize] = [93u64, 93u64];
    let got = of_e(es[0usize]).wrapping_add(of_e(es[1usize]));
    got.wrapping_mul(1000u64).wrapping_add(other[1usize])
}

// The array of `Bytes` is stored by value, so returning it returns no pointer into the frame.
fn own(x: u64) -> Own {
    let a: [u64; 4usize] = [x, x, x, x];
    Own::Bytes(a)
}

fn via_owned(x: u64) -> u64 {
    let other: [u64; 4usize] = [92u64, 92u64, 92u64, 92u64];
    let got = match own(x) {
        Own::Bytes(_) => x.wrapping_add(1u64),
        Own::Ref(n, s) => head(s).wrapping_add(n),
    };
    got.wrapping_mul(1000u64).wrapping_add(other[3usize])
}

pub fn main() -> u8 {
    if via_enum(5u64) != 5099u64 { return 1u8; }
    if via_result(5u64) != 5007u64 { return 2u8; }
    if via_nested(6u64) != 6098u64 { return 3u8; }
    if via_tuple(7u64) != 10097u64 { return 4u8; }
    if via_generic(8u64) != 8096u64 { return 5u8; }
    if via_option(9u64) != 9095u64 { return 6u8; }
    if via_struct(2u64) != 6094u64 { return 7u8; }
    if via_array(3u64) != 4093u64 { return 8u8; }
    if via_owned(4u64) != 5092u64 { return 9u8; }
    0u8
}
