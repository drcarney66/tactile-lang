//! A `ghost` field owns its value as any field does: a struct holding a linear one must be
//! `linear` (or have an `impl Drop`), or the value is dropped and `impl Copy` duplicates it.
#![oracle(check_err("linear-field"))]

use lang::int::{u8, u64};

linear ghost struct Tok { v: u64 }

struct G { ghost t: Tok, n: u64 }

fn lose(ghost t: Tok) -> u64 {
    let g = G { ghost t: t, n: 1u64 };
    g.n
}

pub fn main() -> u8 { 0u8 }
