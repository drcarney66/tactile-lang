use crate::a::G;
use lang::drop::Drop;
use lang::world::World;

impl Drop for G {
    effect E = World;
    fn drop(self) with World {
        let G {} = self;
        std::os::exit::exit(7u8)
    }
}
