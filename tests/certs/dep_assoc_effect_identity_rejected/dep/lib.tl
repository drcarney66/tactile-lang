use lang::int::u8;
use lang::world::World;

pub trait Act {
    effect E;

    fn act() with Self::E;
}

pub struct Quiet {}
impl Act for Quiet {
    effect E = ();

    fn act() {}
}

pub trait Mk {
    effect E;

    fn mk<U: Act>() with Self::E;
}

pub struct S {}
impl Mk for S {
    effect E = World;

    fn mk<U: Act>() with Self::E {
        std::os::exit::exit(7u8)
    }
}
