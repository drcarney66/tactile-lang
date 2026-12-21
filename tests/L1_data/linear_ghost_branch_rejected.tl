//! A linear ghost value consumed in a branch is gone on that path, so consuming it again after
//! the branch is refused.
#![oracle(check_err("use-after-move"))]

linear ghost type Tok;
ghost fn eat(t: Tok) decreases 0u64 { eat(t) }

fn f(c: bool, ghost t: Tok) {
    if c {
        ghost { eat(t); }
    }
    ghost { eat(t); }
}
pub fn main() -> u8 { 0u8 }
