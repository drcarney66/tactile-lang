//! A `linear ghost type` value is consumed exactly once: ghost code that uses it twice is refused.
#![oracle(check_err("use-after-move"))]

linear ghost type Tok;
impl Tok {
    ghost fn sink(self) decreases 0u64 { self.sink() }
}

fn f(ghost t: Tok) {
    ghost {
        t.sink();
        t.sink();
    }
}
pub fn main() -> u8 { 0u8 }
