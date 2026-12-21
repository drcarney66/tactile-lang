//! A linear ghost value declared outside a loop cannot be consumed on every iteration.
#![oracle(check_err("use-after-move"))]

linear ghost type Tok;
ghost fn eat(t: Tok) decreases 0u64 { eat(t) }

fn take(ghost t: Tok) {
    ghost { eat(t); }
}
fn f(ghost t: Tok) {
    let mut i = 0u64;
    while i < 3u64
        decreases 3u64 - i
    {
        take(ghost t);
        i += 1u64;
    }
}
pub fn main() -> u8 { 0u8 }
