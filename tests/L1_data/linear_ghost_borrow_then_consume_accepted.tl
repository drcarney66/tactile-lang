//! Ghost code may borrow an executable linear value and consumes linear ghost tokens;
//! executable code then consumes the value itself.
#![oracle(pass)]

use lang::int::{u8, u64};

linear ghost struct Tok { n: Nat }

linear struct Handle { fd: u64 }

ghost fn peek(h: &Handle) -> u64 { h.fd }

fn close(h: Handle, ghost tok: Tok) -> (r: u64)
    ensures r == h.fd
{
    let ghost before = peek(&h);
    let Handle { fd } = h;
    ghost { let Tok { n } = tok; }
    fd
}

pub fn main() -> u8 { 0u8 }
