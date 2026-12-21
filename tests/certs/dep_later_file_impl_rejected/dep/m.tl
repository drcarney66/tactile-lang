use base::api::Runner;

#[derive(Clone)]
pub struct S {}

pub fn quiet() {
    let r = Runner {};
    let s = S {};
    r.run(&s);
}
