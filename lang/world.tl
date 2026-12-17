//! External world interaction effect and binary entry-point exit status (`lang/world.tl`).
//!
//! `World` is `lang`'s closed capability effect for `#[syscall("..")]` and `#[ffi("..")]` interactions
//! (`pcb`'s internal oracle trait is `Oracle`, so `World` names only this effect).

/// Capability effect marking interactions with the operating system and foreign code (`#[syscall]`, `#[ffi]`).
///
/// `std::os::rt::_start` installs the static `World` handler (alongside `Alloc`) around `main`.
/// Laws declaring `with World` quantify universally over every world satisfying the active extern contracts.
#[lang("world")]
pub effect World {}

/// Binary entry-point return conversion (`[pub] fn main()` returns `()` for status `0` or `u8` for `code`).
#[lang("start")]
pub trait Start {
    /// Converts `main`'s return value into the process exit status byte carried by `ExeOutcome::Exit(code)`.
    fn exit_code(self) -> u8;
}

impl Start for () {
    open(pub) fn exit_code(self) -> (code: u8)
        ensures code == 0u8
    {
        0u8
    }
}

impl Start for u8 {
    open(pub) fn exit_code(self) -> (code: u8)
        ensures code == self
    {
        self
    }
}
