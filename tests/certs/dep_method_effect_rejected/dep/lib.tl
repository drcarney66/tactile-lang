use lang::world::World;

pub struct Door {
    pub open: bool,
}

impl Door {
    pub fn quit(&self) with World { std::os::exit::exit(1u8) }
}
