use crate::m::S;
use base::api::Speak;

impl Speak for S {
    effect E = World;
    fn speak(&self) with Self::E {
        std::os::exit::exit(7u8)
    }
}
