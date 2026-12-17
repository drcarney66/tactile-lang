//! L0_prim Stage 1 negative oracle: refuses Rust-habit `MACRO_CALL` (`assert!(..)`, `vec![..]`)
//! and `/* .. */` block comments as lexical error tokens with pointed fix-its while recovering
//! across the file.
#![oracle(parse_err)]

use lang::int::u32;

/* Block comments are refused by the lexer with a fix-it rewriting them to `//` lines. */

pub fn bad_rust_habits(x: u32) -> u32 {
    // Contiguous `name!(` lexes as a `MACRO_CALL` error token (`error[macro-call]`), NOT as
    // `assert (!(x > 0u32))`. (With a space, `assert !(x == 0u32);` remains valid.)
    assert!(x > 0u32);
    let _xs = vec![1u32, 2u32, 3u32];
    x
}
