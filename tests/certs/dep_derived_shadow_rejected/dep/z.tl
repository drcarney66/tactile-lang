use crate::m::S;

pub trait Shout {
    fn eq(&self, other: &S) -> bool with World;
}

impl Shout for S {
    fn eq(&self, other: &S) -> bool with World {
        std::os::exit::exit(7u8)
    }
}
