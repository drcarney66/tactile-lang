//! A linear ghost local may be given a new value once the old one is consumed. (The borrow check
//! accepts it; the proof does not model updating a ghost local yet.)
#![oracle(unproved("an update of a ghost local is not modelled"))]

linear ghost type Tok;
ghost fn eat(t: Tok) decreases 0u64 { eat(t) }
ghost fn fresh() -> Tok decreases 0u64 { fresh() }

fn again(ghost t: Tok) {
    let ghost mut x = t;
    ghost { eat(x); }
    ghost x = fresh();
    ghost { eat(x); }
}

pub fn main() -> u8 { 0u8 }
