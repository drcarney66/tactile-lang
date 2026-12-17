//! bring-up byte buffers, binary readers, formatting, and stdio helpers
//! (`seeds/bringup/std/io.tl`).
//!
//! Written strictly in the bring-up subset:
//! - zero `#[derive]`, zero `comptime`, zero effect rows;
//! - provides `ByteBuf`, `ByteReader`, decimal/hex integer formatting, and stdio wrappers
//!   used by `compiler/front`, `compiler/obj`, `compiler/link`, and the CLI driver.

use crate::core::{
    Copy, Eq, Option, Result, View, read_u16_le, read_u32_le, read_u64_le, trunc_u64_to_u8,
};
use crate::os::{
    read_stdin_exact, read_stdin_line, write_stderr, write_stdout,
};
use crate::vec::{
    Vec, vec_u8_pad_align, vec_u8_push_u16_le, vec_u8_push_u32_le, vec_u8_push_u64_le,
    vec_u8_push_zeros,
};

// ---- I/O Error Enumeration --------------------------------------------------------------------------

/// Minimal I/O error classification.
pub enum IoErr {
    /// Unexpected end of input buffer or stream.
    Eof,
    /// Host stream write failed or wrote fewer bytes than requested.
    WriteFailed,
    /// Host stream read failed.
    ReadFailed,
}

impl Copy for IoErr {}

impl Eq for IoErr {
    fn eq(&self, other: &IoErr) -> bool {
        match (*self, *other) {
            (IoErr::Eof, IoErr::Eof) => true,
            (IoErr::WriteFailed, IoErr::WriteFailed) => true,
            (IoErr::ReadFailed, IoErr::ReadFailed) => true,
            _ => false,
        }
    }
}

// ---- Growable Byte & Text Builder (`ByteBuf`) -------------------------------------------------------

/// Growable binary and UTF-8 text output buffer for diagnostics, IR dumps, and object files.
pub struct ByteBuf {
    buf: Vec<u8>,
}

impl ByteBuf {
    /// Creates an empty `ByteBuf`.
    pub fn new() -> ByteBuf {
        ByteBuf { buf: Vec::new() }
    }

    /// Creates an empty `ByteBuf` with preallocated byte capacity `cap`.
    pub fn with_capacity(cap: usize) -> ByteBuf {
        ByteBuf { buf: Vec::with_capacity(cap) }
    }

    /// Current byte length.
    pub fn len(&self) -> usize {
        self.buf.len()
    }

    /// Returns `true` iff `self.len() == 0usize`.
    pub fn is_empty(&self) -> bool {
        self.buf.is_empty()
    }

    /// Clears all buffered bytes while keeping capacity.
    pub fn clear(&mut self) {
        self.buf.clear();
    }

    /// Appends a single byte.
    pub fn push_u8(&mut self, b: u8) {
        self.buf.push(b);
    }

    /// Appends an ASCII newline (`'\n'`).
    pub fn push_nl(&mut self) {
        self.buf.push(10u8);
    }

    /// Appends a little-endian `u16`.
    pub fn push_u16_le(&mut self, v: u16) {
        vec_u8_push_u16_le(&mut self.buf, v);
    }

    /// Appends a little-endian `u32`.
    pub fn push_u32_le(&mut self, v: u32) {
        vec_u8_push_u32_le(&mut self.buf, v);
    }

    /// Appends a little-endian `u64`.
    pub fn push_u64_le(&mut self, v: u64) {
        vec_u8_push_u64_le(&mut self.buf, v);
    }

    /// Appends every byte in `bytes`.
    pub fn push_view(&mut self, bytes: View<u8>) {
        self.buf.extend_view(bytes, 0u8);
    }

    /// Appends `count` zero bytes.
    pub fn push_zeros(&mut self, count: usize) {
        vec_u8_push_zeros(&mut self.buf, count);
    }

    /// Pads with zero bytes up to the next multiple of `align` (`align > 0`).
    pub fn align_to(&mut self, align: usize)
        requires align > 0usize
    {
        vec_u8_pad_align(&mut self.buf, align);
    }

    /// Formats `v: u64` in unsigned ASCII decimal without leading zeros.
    pub fn push_dec_u64(&mut self, v: u64) {
        if v == 0u64 {
            self.buf.push(48u8);
            return;
        }
        let mut digits: Vec<u8> = Vec::with_capacity(20usize);
        let mut cur: u64 = v;
        while cur > 0u64
            decreases cur
        {
            let rem: u8 = trunc_u64_to_u8(cur % 10u64);
            digits.push(48u8 + rem);
            cur = cur / 10u64;
        }
        let mut n: usize = digits.len();
        while n > 0usize
            decreases n
        {
            n = n - 1usize;
            self.buf.push(digits.get_or(n, 48u8));
        }
    }

    /// Formats `v: i64` in signed ASCII decimal.
    pub fn push_dec_i64(&mut self, v: i64) {
        if v < 0i64 {
            self.buf.push(45u8);
            let mag: u64 = if v == -9223372036854775807i64 - 1i64 {
                9223372036854775808u64
            } else {
                (0i64 - v) as u64
            };
            self.push_dec_u64(mag);
        } else {
            self.push_dec_u64(v as u64);
        }
    }

    /// Formats one 4-bit nibble (`0..16`) as lowercase ASCII hex.
    fn hex_digit(nibble: u8) -> u8 {
        if nibble < 10u8 { 48u8 + nibble } else { 87u8 + nibble }
    }

    /// Formats `v: u32` as 8 lowercase hexadecimal digits (without `0x` prefix).
    pub fn push_hex_u32(&mut self, v: u32) {
        let mut shift: u32 = 28u32;
        let mut rem: u32 = 8u32;
        while rem > 0u32
            decreases rem
        {
            let nib: u8 = trunc_u64_to_u8(((v >> shift) & 0xfu32) as u64);
            self.buf.push(ByteBuf::hex_digit(nib));
            if shift >= 4u32 {
                shift = shift - 4u32;
            }
            rem = rem - 1u32;
        }
    }

    /// Formats `v: u64` as 16 lowercase hexadecimal digits (without `0x` prefix).
    pub fn push_hex_u64(&mut self, v: u64) {
        let mut shift: u32 = 60u32;
        let mut rem: u32 = 16u32;
        while rem > 0u32
            decreases rem
        {
            let nib: u8 = trunc_u64_to_u8((v >> shift) & 0xfu64);
            self.buf.push(ByteBuf::hex_digit(nib));
            if shift >= 4u32 {
                shift = shift - 4u32;
            }
            rem = rem - 1u32;
        }
    }

    /// Borrows the buffered bytes as a `View<u8>`.
    pub fn as_view(&self) -> View<u8> {
        self.buf.as_view()
    }

    /// Consumes `self`, returning the backing `Vec<u8>`.
    pub fn into_vec(self) -> Vec<u8> {
        self.buf
    }
}

// ---- Cursor-Based Binary & Source Reader (`ByteReader`) ---------------------------------------------

/// Zero-copy sequential reader over a `View<u8>` buffer.
pub struct ByteReader {
    src: View<u8>,
    pos: usize,
}

impl Copy for ByteReader {}

impl ByteReader {
    /// Creates a reader positioned at byte offset `0` of `src`.
    pub fn new(src: View<u8>) -> ByteReader {
        ByteReader { src: src, pos: 0usize }
    }

    /// Current byte offset within `src`.
    pub fn pos(&self) -> usize {
        self.pos
    }

    /// Unread bytes remaining in `src`.
    pub fn remaining(&self) -> usize {
        let n: usize = self.src.len();
        if self.pos <= n { n - self.pos } else { 0usize }
    }

    /// Returns `true` iff no unread bytes remain.
    pub fn is_eof(&self) -> bool {
        self.pos >= self.src.len()
    }

    /// Peeks the next unread byte without advancing.
    pub fn peek_u8(&self) -> Option<u8> {
        if self.pos < self.src.len() {
            Option::Some(self.src.get_or(self.pos, 0u8))
        } else {
            Option::None
        }
    }

    /// Reads one byte and advances `pos` by `1`.
    pub fn read_u8(&mut self) -> Result<u8, IoErr> {
        if self.pos >= self.src.len() {
            return Result::Err(IoErr::Eof);
        }
        let b: u8 = self.src.get_or(self.pos, 0u8);
        self.pos = self.pos + 1usize;
        Result::Ok(b)
    }

    /// Reads a little-endian `u16` and advances `pos` by `2`.
    pub fn read_u16_le(&mut self) -> Result<u16, IoErr> {
        if self.remaining() < 2usize {
            return Result::Err(IoErr::Eof);
        }
        let v: u16 = read_u16_le(self.src, self.pos);
        self.pos = self.pos + 2usize;
        Result::Ok(v)
    }

    /// Reads a little-endian `u32` and advances `pos` by `4`.
    pub fn read_u32_le(&mut self) -> Result<u32, IoErr> {
        if self.remaining() < 4usize {
            return Result::Err(IoErr::Eof);
        }
        let v: u32 = read_u32_le(self.src, self.pos);
        self.pos = self.pos + 4usize;
        Result::Ok(v)
    }

    /// Reads a little-endian `u64` and advances `pos` by `8`.
    pub fn read_u64_le(&mut self) -> Result<u64, IoErr> {
        if self.remaining() < 8usize {
            return Result::Err(IoErr::Eof);
        }
        let v: u64 = read_u64_le(self.src, self.pos);
        self.pos = self.pos + 8usize;
        Result::Ok(v)
    }

    /// Reads a sub-view of exactly `count` bytes and advances `pos` by `count`.
    pub fn read_bytes(&mut self, count: usize) -> Result<View<u8>, IoErr> {
        if self.remaining() < count {
            return Result::Err(IoErr::Eof);
        }
        let lo: usize = self.pos;
        let hi: usize = lo + count;
        self.pos = hi;
        Result::Ok(self.src.subview(lo, hi))
    }

    /// Skips `count` unread bytes if available.
    pub fn skip(&mut self, count: usize) -> Result<(), IoErr> {
        if self.remaining() < count {
            return Result::Err(IoErr::Eof);
        }
        self.pos = self.pos + count;
        Result::Ok(())
    }
}

// ---- Standard Stream Helpers ------------------------------------------------------------------------

/// Writes `data` to standard output.
pub fn stdout_write(data: View<u8>) -> Result<(), IoErr> {
    if write_stdout(data) { Result::Ok(()) } else { Result::Err(IoErr::WriteFailed) }
}

/// Writes `data` to standard error.
pub fn stderr_write(data: View<u8>) -> Result<(), IoErr> {
    if write_stderr(data) { Result::Ok(()) } else { Result::Err(IoErr::WriteFailed) }
}

/// Writes `data` followed by `'\n'` to standard output.
pub fn stdout_writeln(data: View<u8>) -> Result<(), IoErr> {
    let mut b: ByteBuf = ByteBuf::with_capacity(data.len() + 1usize);
    b.push_view(data);
    b.push_nl();
    stdout_write(b.as_view())
}

/// Writes `data` followed by `'\n'` to standard error.
pub fn stderr_writeln(data: View<u8>) -> Result<(), IoErr> {
    let mut b: ByteBuf = ByteBuf::with_capacity(data.len() + 1usize);
    b.push_view(data);
    b.push_nl();
    stderr_write(b.as_view())
}

/// Reads one line from standard input into an owned `Vec<u8>`.
pub fn stdin_read_line() -> Result<Vec<u8>, IoErr> {
    match read_stdin_line() {
        Option::Some(line) => Result::Ok(line),
        Option::None => Result::Err(IoErr::Eof),
    }
}

/// Reads exactly `count` bytes from standard input into an owned `Vec<u8>`.
pub fn stdin_read_exact(count: usize) -> Result<Vec<u8>, IoErr> {
    match read_stdin_exact(count) {
        Option::Some(bytes) => Result::Ok(bytes),
        Option::None => Result::Err(IoErr::ReadFailed),
    }
}
