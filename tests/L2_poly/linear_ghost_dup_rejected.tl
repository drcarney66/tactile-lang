//! A ghost function consumes each linear value once, as executable code does.
#![oracle(check_err("exec-move-before-ghost"))]

linear struct Tok { n: u32 }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }
ghost fn twice(ghost t: Tok) {
    let a = eat(t);
    let b = eat(t);
}
pub fn main() -> u8 { 0u8 }
