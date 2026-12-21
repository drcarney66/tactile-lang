use dep::m::S;
use base::api::Speak;

impl Speak for S {
    effect E = ();
    fn speak(&self) {}
}
