pub trait Sized {
    fn run(&self);
}

pub fn go<T: Sized>(x: &T) {
    x.run()
}
