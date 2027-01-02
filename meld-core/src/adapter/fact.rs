//! FACT-style adapter generation
//!
//! This module implements adapter generation in the style of wasmtime's FACT
//! (Fused Adapter Compiler of Trampolines). It generates adapter functions
//! that handle:
//!
//! - Cross-memory data copying
//! - String transcoding (UTF-8 ↔ UTF-16 ↔ Latin-1)
//! - List/array copying
//! - Resource handle transfer
//!
//! ## FACT Overview
//!
//! FACT in wasmtime generates adapter modules that sit between components.
//! For static fusion, we generate similar adapters but inline them directly
//! into the fused module rather than keeping them as separate adapter modules.

use super::{
    AdapterClass, AdapterConfig, AdapterFunction, AdapterGenerator, AdapterOptions, StringEncoding,
};
use crate::Result;
use crate::merger::MergedModule;
use crate::parser::CanonStringEncoding;
use crate::resolver::{AdapterSite, DependencyGraph};
use wasm_encoder::{Function, Instruction};

/// Convert a canonical string encoding from the parser to the adapter's encoding enum
/// Parse a wit-bindgen-style `(import_module, import_field)` pair to extract
/// the interface name and (when present) the resource name.
///
/// `import_module` may carry the wit-bindgen `[export]` prefix when the
/// import refers to the importer's own export resource — strip it.
/// `import_field` looks like `[resource-rep]X`, `[resource-new]X`, or
/// `[resource-drop]X` for resource helpers; otherwise no resource name
/// is returned.
pub(crate) fn parse_resource_import(
    import_module: &str,
    import_field: &str,
) -> (String, Option<String>) {
    let iface = import_module
        .strip_prefix("[export]")
        .unwrap_or(import_module)
        .to_string();
    let rn = import_field
        .strip_prefix("[resource-rep]")
        .or_else(|| import_field.strip_prefix("[resource-new]"))
        .or_else(|| import_field.strip_prefix("[resource-drop]"))
        .map(|s| s.to_string());
    (iface, rn)
}

fn canon_to_string_encoding(enc: CanonStringEncoding) -> StringEncoding {
    match enc {
        CanonStringEncoding::Utf8 => StringEncoding::Utf8,
        CanonStringEncoding::Utf16 => StringEncoding::Utf16,
        // CompactUTF16 is latin1+utf16 — modelled as `Latin1`, which in meld
        // means the canonical-ABI `latin1+utf16` encoding (the length operand
        // is tag-bit encoded; see [`UTF16_TAG`]). It is NOT a pure-Latin-1
        // encoding: a tag-set string carries UTF-16 payload.
        CanonStringEncoding::CompactUtf16 => StringEncoding::Latin1,
    }
}

/// The canonical-ABI `latin1+utf16` length-operand tag bit (`1 << 31`).
///
/// A `latin1+utf16` string's length operand is *tagged*:
/// - tag **clear** → the payload is Latin-1 (1 byte per char); the byte length
///   equals the operand.
/// - tag **set** → the payload is UTF-16; the *code-unit count* is
///   `operand & !UTF16_TAG`, and the byte length is that count × 2.
///
/// meld models `latin1+utf16` as [`StringEncoding::Latin1`]; the transcoders
/// that have `Latin1` as a source must branch on this bit, and those that
/// produce `Latin1` set it when they fall back to UTF-16.
pub(crate) const UTF16_TAG: i32 = 1 << 31;

/// Return the required alignment for a cabi_realloc call for the given string encoding
fn alignment_for_encoding(encoding: StringEncoding) -> i32 {
    match encoding {
        StringEncoding::Utf8 => 1,
        // latin1+utf16: the destination buffer may hold UTF-16 code units, so
        // the canonical ABI requires 2-byte alignment for the string pointer
        // (the realloc backing the tag-set fallback writes i16s).
        StringEncoding::Latin1 | StringEncoding::Utf16 => 2,
    }
}

/// Build a lookup from `(module, field)` → merged function index for resource imports.
///
/// Emit a safe `cabi_realloc` call `realloc(0, 0, align, size)`. The result is
/// stored in `result_local`; the emitted code traps via `unreachable` only if
/// that result is NULL (0) AND the requested size is nonzero.
///
/// `size` emits the new-size expression onto the stack. It is emitted twice
/// (once as the realloc argument, once for the check), so it must be pure and
/// must not read `result_local`.
///
/// This is the fix for LS-A-7 leg (b): an unchecked realloc return lets the
/// transcode/copy loop write into callee memory offset 0 on OOM. The trap on a
/// NULL result for a nonzero request is a deliberate stricter-than-spec choice
/// (the Canonical ABI only checks alignment and bounds). A 0-byte request
/// answered with 0 is valid per the Canonical ABI and must not trap (#621).
pub(crate) fn emit_checked_realloc(
    body: &mut Function,
    realloc_func: u32,
    result_local: u32,
    align: i32,
    size: impl Fn(&mut Function),
) {
    body.instruction(&Instruction::I32Const(0)); // old_ptr
    body.instruction(&Instruction::I32Const(0)); // old_size
    body.instruction(&Instruction::I32Const(align));
    size(body);
    body.instruction(&Instruction::Call(realloc_func));
    body.instruction(&Instruction::LocalSet(result_local));
    body.instruction(&Instruction::LocalGet(result_local));
    body.instruction(&Instruction::I32Eqz);
    size(body);
    body.instruction(&Instruction::I32Const(0));
    body.instruction(&Instruction::I32Ne);
    body.instruction(&Instruction::I32And);
    body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::Unreachable);
    body.instruction(&Instruction::End);
    // The Canonical ABI traps when realloc's result is not aligned to the
    // alignment it was asked for ("unaligned pointer"; component-model
    // test/values/realloc.wast and alignment.wast). The check uses the same
    // `align` constant passed to realloc above, so a realloc that honours
    // its request never trips it.
    if align > 1 {
        debug_assert!(
            (align as u32).is_power_of_two(),
            "realloc alignment {align} is not a power of two"
        );
        body.instruction(&Instruction::LocalGet(result_local));
        body.instruction(&Instruction::I32Const(align - 1));
        body.instruction(&Instruction::I32And);
        body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::Unreachable);
        body.instruction(&Instruction::End);
    }
}

/// Emit a Canonical ABI alignment check: trap (`unreachable`) unless the i32
/// pointer in `ptr_local` is a multiple of `align` ("unaligned pointer").
/// No-op for `align <= 1`.
pub(crate) fn emit_align_check(body: &mut Function, ptr_local: u32, align: u32) {
    if align <= 1 {
        return;
    }
    debug_assert!(
        align.is_power_of_two(),
        "alignment {align} is not a power of two"
    );
    body.instruction(&Instruction::LocalGet(ptr_local));
    body.instruction(&Instruction::I32Const((align - 1) as i32));
    body.instruction(&Instruction::I32And);
    body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::Unreachable);
    body.instruction(&Instruction::End);
}

/// #663: the error for an async adapter that cannot find the callee's
/// task.return shim, so it has no source for the call's result.
fn no_task_return_shim(site: &AdapterSite, func_name: &str) -> crate::Error {
    crate::Error::AdapterGeneration(format!(
        "#663: the call to '{}' ({}) reaches an async-lifted export, but meld found no \
         task.return shim for '{func_name}' in component {}, so it has no way to read the \
         result. Refusing rather than returning zeros.",
        site.export_name, site.import_module, site.to_component
    ))
}

/// Emit an overflow guard: traps via `unreachable` if `len_local * k` would
/// wrap in 32-bit unsigned arithmetic. Caller supplies the local holding the
/// untrusted length and the constant multiplier `k`. No-op when `k <= 1`.
///
/// This is the fix for LS-A-7 leg (a): `i32.mul` is modulo 2^32, so a large
/// caller-chosen `len` can wrap to a small allocation size while the copy
/// loop still writes the full `len * k` bytes, producing an OOB write into
/// callee memory.
pub(crate) fn emit_overflow_guard(body: &mut Function, len_local: u32, k: u32) {
    if k <= 1 {
        return;
    }
    body.instruction(&Instruction::LocalGet(len_local));
    body.instruction(&Instruction::I32Const((u32::MAX / k) as i32));
    body.instruction(&Instruction::I32GtU);
    body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::Unreachable);
    body.instruction(&Instruction::End);
}

/// Push the byte length of a copied string/list buffer onto the stack.
///
/// For a `latin1+utf16` string (the `Latin1` encoding, `byte_mult == 1`) the
/// `(ptr, len)` length operand is **tagged** (see [`UTF16_TAG`]): tag set ⇒ the
/// payload is UTF-16, so the byte length is `(len & !UTF16_TAG) * 2`; tag clear
/// ⇒ Latin-1, byte length `len`. A same-encoding cross-memory copy
/// ([`generate_memory_copy_adapter`]) must use this tag-aware byte count for
/// both the `cabi_realloc` size and the `memory.copy` length — copying the raw
/// tagged operand would copy `count | 0x8000_0000` bytes (~2 GiB OOB read).
/// The length operand FORWARDED to the callee stays tagged; only the internal
/// byte count is masked here.
///
/// For every other buffer (`byte_mult != 1`, or a non-Latin1 encoding) the
/// length is an untagged element count, byte length `len * byte_mult`. A plain
/// `list<u8>` (also `byte_mult == 1`) is unaffected: a legitimate byte count is
/// `< 2^31` (the [`emit_overflow_guard`] bound), so the tag bit is clear and
/// the tag-aware path returns `len` unchanged.
fn emit_copy_byte_count(
    func: &mut Function,
    len_local: u32,
    byte_mult: u32,
    is_compact_utf16: bool,
) {
    if is_compact_utf16 {
        // bytes = (len & UTF16_TAG) ? (len & !UTF16_TAG) * 2 : len
        func.instruction(&Instruction::LocalGet(len_local));
        func.instruction(&Instruction::I32Const(UTF16_TAG));
        func.instruction(&Instruction::I32And);
        func.instruction(&Instruction::If(wasm_encoder::BlockType::Result(
            wasm_encoder::ValType::I32,
        )));
        func.instruction(&Instruction::LocalGet(len_local));
        func.instruction(&Instruction::I32Const(!UTF16_TAG));
        func.instruction(&Instruction::I32And);
        func.instruction(&Instruction::I32Const(2));
        func.instruction(&Instruction::I32Mul);
        func.instruction(&Instruction::Else);
        func.instruction(&Instruction::LocalGet(len_local));
        func.instruction(&Instruction::End);
    } else {
        func.instruction(&Instruction::LocalGet(len_local));
        if byte_mult > 1 {
            func.instruction(&Instruction::I32Const(byte_mult as i32));
            func.instruction(&Instruction::I32Mul);
        }
    }
}

/// Emit the hardened UTF-8 → code-point decoder for one code point.
///
/// Reads the lead byte at `mem8[ptr_local + src_idx_local]`, decodes a full
/// UTF-8 sequence into `cp_local`, and advances `src_idx_local` past the bytes
/// consumed. `len_local` bounds the buffer. Malformed input (truncation,
/// invalid continuation, overlong, surrogate, out-of-range, lone continuation)
/// traps (`unreachable`), as the Canonical ABI's `load_string_from_range`
/// does on `UnicodeError` (#598 / SR-134). `byte_local` and `cont_local`
/// are scratch. `ptr_local` is the local holding the source base pointer
/// (param 0 for the standard caller-string layout).
///
/// Extracted from `emit_utf8_to_utf16_transcode` (#253) so the UTF-8 → Latin-1
/// scan/write phases share the exact same validated decoder rather than a
/// re-derived copy that could drift.
#[allow(clippy::too_many_arguments)]
fn emit_utf8_decode_codepoint(
    func: &mut Function,
    src_mem8: wasm_encoder::MemArg,
    ptr_local: u32,
    src_idx_local: u32,
    len_local: u32,
    byte_local: u32,
    cp_local: u32,
    cont_local: u32,
) {
    // Read lead byte from source memory.
    func.instruction(&Instruction::LocalGet(ptr_local));
    func.instruction(&Instruction::LocalGet(src_idx_local));
    func.instruction(&Instruction::I32Add);
    func.instruction(&Instruction::I32Load8U(src_mem8));
    func.instruction(&Instruction::LocalSet(byte_local));

    // Emit: trap on invalid UTF-8.
    let emit_invalid_trap = |func: &mut Function| {
        // Invalid encoding traps, as `load_string_from_range` does (#598 / SR-134).
        func.instruction(&Instruction::Unreachable);
    };
    // Push mem8[ptr + src_idx + off] onto the stack (a continuation byte).
    let push_byte_at = |func: &mut Function, off: i32| {
        func.instruction(&Instruction::LocalGet(ptr_local));
        func.instruction(&Instruction::LocalGet(src_idx_local));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::I32Const(off));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::I32Load8U(src_mem8));
    };
    // Push: (cont_local & 0xC0) != 0x80  (true => NOT a continuation byte).
    let push_not_continuation = |func: &mut Function| {
        func.instruction(&Instruction::LocalGet(cont_local));
        func.instruction(&Instruction::I32Const(0xC0));
        func.instruction(&Instruction::I32And);
        func.instruction(&Instruction::I32Const(0x80));
        func.instruction(&Instruction::I32Ne);
    };

    // if byte < 0x80: 1-byte ASCII
    func.instruction(&Instruction::LocalGet(byte_local));
    func.instruction(&Instruction::I32Const(0x80));
    func.instruction(&Instruction::I32LtU);
    func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
    {
        func.instruction(&Instruction::LocalGet(byte_local));
        func.instruction(&Instruction::LocalSet(cp_local));
        func.instruction(&Instruction::LocalGet(src_idx_local));
        func.instruction(&Instruction::I32Const(1));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::LocalSet(src_idx_local));
    }
    func.instruction(&Instruction::Else);
    {
        // if byte < 0xC2: invalid lead → trap.
        func.instruction(&Instruction::LocalGet(byte_local));
        func.instruction(&Instruction::I32Const(0xC2));
        func.instruction(&Instruction::I32LtU);
        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        {
            emit_invalid_trap(func);
        }
        func.instruction(&Instruction::Else);
        {
            // if byte < 0xE0: 2-byte sequence (lead 0xC2–0xDF).
            func.instruction(&Instruction::LocalGet(byte_local));
            func.instruction(&Instruction::I32Const(0xE0));
            func.instruction(&Instruction::I32LtU);
            func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
            {
                // Truncation guard.
                func.instruction(&Instruction::LocalGet(src_idx_local));
                func.instruction(&Instruction::I32Const(1));
                func.instruction(&Instruction::I32Add);
                func.instruction(&Instruction::LocalGet(len_local));
                func.instruction(&Instruction::I32GeU);
                func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                {
                    emit_invalid_trap(func);
                }
                func.instruction(&Instruction::Else);
                {
                    push_byte_at(func, 1);
                    func.instruction(&Instruction::LocalSet(cont_local));
                    push_not_continuation(func);
                    func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                    {
                        emit_invalid_trap(func);
                    }
                    func.instruction(&Instruction::Else);
                    {
                        // cp = (byte & 0x1F) << 6 | (b1 & 0x3F)
                        func.instruction(&Instruction::LocalGet(byte_local));
                        func.instruction(&Instruction::I32Const(0x1F));
                        func.instruction(&Instruction::I32And);
                        func.instruction(&Instruction::I32Const(6));
                        func.instruction(&Instruction::I32Shl);
                        func.instruction(&Instruction::LocalGet(cont_local));
                        func.instruction(&Instruction::I32Const(0x3F));
                        func.instruction(&Instruction::I32And);
                        func.instruction(&Instruction::I32Or);
                        func.instruction(&Instruction::LocalSet(cp_local));
                        func.instruction(&Instruction::LocalGet(src_idx_local));
                        func.instruction(&Instruction::I32Const(2));
                        func.instruction(&Instruction::I32Add);
                        func.instruction(&Instruction::LocalSet(src_idx_local));
                    }
                    func.instruction(&Instruction::End);
                }
                func.instruction(&Instruction::End);
            }
            func.instruction(&Instruction::Else);
            {
                // if byte < 0xF0: 3-byte sequence (lead 0xE0–0xEF).
                func.instruction(&Instruction::LocalGet(byte_local));
                func.instruction(&Instruction::I32Const(0xF0));
                func.instruction(&Instruction::I32LtU);
                func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                {
                    func.instruction(&Instruction::LocalGet(src_idx_local));
                    func.instruction(&Instruction::I32Const(2));
                    func.instruction(&Instruction::I32Add);
                    func.instruction(&Instruction::LocalGet(len_local));
                    func.instruction(&Instruction::I32GeU);
                    func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                    {
                        emit_invalid_trap(func);
                    }
                    func.instruction(&Instruction::Else);
                    {
                        push_byte_at(func, 1);
                        func.instruction(&Instruction::LocalSet(cont_local));
                        push_not_continuation(func);
                        push_byte_at(func, 2);
                        func.instruction(&Instruction::LocalSet(cont_local));
                        push_not_continuation(func);
                        func.instruction(&Instruction::I32Or);
                        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                        {
                            emit_invalid_trap(func);
                        }
                        func.instruction(&Instruction::Else);
                        {
                            func.instruction(&Instruction::LocalGet(byte_local));
                            func.instruction(&Instruction::I32Const(0x0F));
                            func.instruction(&Instruction::I32And);
                            func.instruction(&Instruction::I32Const(12));
                            func.instruction(&Instruction::I32Shl);
                            push_byte_at(func, 1);
                            func.instruction(&Instruction::I32Const(0x3F));
                            func.instruction(&Instruction::I32And);
                            func.instruction(&Instruction::I32Const(6));
                            func.instruction(&Instruction::I32Shl);
                            func.instruction(&Instruction::I32Or);
                            push_byte_at(func, 2);
                            func.instruction(&Instruction::I32Const(0x3F));
                            func.instruction(&Instruction::I32And);
                            func.instruction(&Instruction::I32Or);
                            func.instruction(&Instruction::LocalSet(cp_local));
                            // reject overlong (< 0x800) and surrogate.
                            func.instruction(&Instruction::LocalGet(cp_local));
                            func.instruction(&Instruction::I32Const(0x800));
                            func.instruction(&Instruction::I32LtU);
                            func.instruction(&Instruction::LocalGet(cp_local));
                            func.instruction(&Instruction::I32Const(0xD800));
                            func.instruction(&Instruction::I32GeU);
                            func.instruction(&Instruction::LocalGet(cp_local));
                            func.instruction(&Instruction::I32Const(0xE000));
                            func.instruction(&Instruction::I32LtU);
                            func.instruction(&Instruction::I32And);
                            func.instruction(&Instruction::I32Or);
                            func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                            {
                                emit_invalid_trap(func);
                            }
                            func.instruction(&Instruction::Else);
                            {
                                func.instruction(&Instruction::LocalGet(src_idx_local));
                                func.instruction(&Instruction::I32Const(3));
                                func.instruction(&Instruction::I32Add);
                                func.instruction(&Instruction::LocalSet(src_idx_local));
                            }
                            func.instruction(&Instruction::End);
                        }
                        func.instruction(&Instruction::End);
                    }
                    func.instruction(&Instruction::End);
                }
                func.instruction(&Instruction::Else);
                {
                    // 4-byte sequence (byte >= 0xF0).
                    func.instruction(&Instruction::LocalGet(byte_local));
                    func.instruction(&Instruction::I32Const(0xF5));
                    func.instruction(&Instruction::I32GeU);
                    func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                    {
                        emit_invalid_trap(func);
                    }
                    func.instruction(&Instruction::Else);
                    {
                        func.instruction(&Instruction::LocalGet(src_idx_local));
                        func.instruction(&Instruction::I32Const(3));
                        func.instruction(&Instruction::I32Add);
                        func.instruction(&Instruction::LocalGet(len_local));
                        func.instruction(&Instruction::I32GeU);
                        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                        {
                            emit_invalid_trap(func);
                        }
                        func.instruction(&Instruction::Else);
                        {
                            push_byte_at(func, 1);
                            func.instruction(&Instruction::LocalSet(cont_local));
                            push_not_continuation(func);
                            push_byte_at(func, 2);
                            func.instruction(&Instruction::LocalSet(cont_local));
                            push_not_continuation(func);
                            func.instruction(&Instruction::I32Or);
                            push_byte_at(func, 3);
                            func.instruction(&Instruction::LocalSet(cont_local));
                            push_not_continuation(func);
                            func.instruction(&Instruction::I32Or);
                            func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                            {
                                emit_invalid_trap(func);
                            }
                            func.instruction(&Instruction::Else);
                            {
                                func.instruction(&Instruction::LocalGet(byte_local));
                                func.instruction(&Instruction::I32Const(0x07));
                                func.instruction(&Instruction::I32And);
                                func.instruction(&Instruction::I32Const(18));
                                func.instruction(&Instruction::I32Shl);
                                push_byte_at(func, 1);
                                func.instruction(&Instruction::I32Const(0x3F));
                                func.instruction(&Instruction::I32And);
                                func.instruction(&Instruction::I32Const(12));
                                func.instruction(&Instruction::I32Shl);
                                func.instruction(&Instruction::I32Or);
                                push_byte_at(func, 2);
                                func.instruction(&Instruction::I32Const(0x3F));
                                func.instruction(&Instruction::I32And);
                                func.instruction(&Instruction::I32Const(6));
                                func.instruction(&Instruction::I32Shl);
                                func.instruction(&Instruction::I32Or);
                                push_byte_at(func, 3);
                                func.instruction(&Instruction::I32Const(0x3F));
                                func.instruction(&Instruction::I32And);
                                func.instruction(&Instruction::I32Or);
                                func.instruction(&Instruction::LocalSet(cp_local));
                                // reject overlong (< 0x10000) and oor (> 0x10FFFF).
                                func.instruction(&Instruction::LocalGet(cp_local));
                                func.instruction(&Instruction::I32Const(0x10000));
                                func.instruction(&Instruction::I32LtU);
                                func.instruction(&Instruction::LocalGet(cp_local));
                                func.instruction(&Instruction::I32Const(0x10FFFF));
                                func.instruction(&Instruction::I32GtU);
                                func.instruction(&Instruction::I32Or);
                                func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                                {
                                    emit_invalid_trap(func);
                                }
                                func.instruction(&Instruction::Else);
                                {
                                    func.instruction(&Instruction::LocalGet(src_idx_local));
                                    func.instruction(&Instruction::I32Const(4));
                                    func.instruction(&Instruction::I32Add);
                                    func.instruction(&Instruction::LocalSet(src_idx_local));
                                }
                                func.instruction(&Instruction::End);
                            }
                            func.instruction(&Instruction::End);
                        }
                        func.instruction(&Instruction::End);
                    }
                    func.instruction(&Instruction::End);
                }
                func.instruction(&Instruction::End); // end 3-byte vs 4-byte
            }
            func.instruction(&Instruction::End); // end 2-byte vs 3+byte
        }
        func.instruction(&Instruction::End); // end invalid-lead vs valid-multibyte
    }
    func.instruction(&Instruction::End); // end 1-byte vs 2+byte
}

/// Emit the UTF-16 → code-point decoder for one code point.
///
/// Reads the code unit at `mem16[ptr_local + src_idx_local*2]`, decodes a full
/// scalar value into `cp_local`, and advances `src_idx_local` (by 1 for a BMP
/// scalar, by 2 for a valid surrogate pair).
/// `len_local` bounds the buffer (code-unit count). Lone surrogates (high at
/// EOF, high not followed by low, or lone low) trap per the
/// Canonical ABI's `load_string_from_range` (#598 / SR-134), mirroring `emit_utf16_to_utf8_transcode`. `cu2_local` is
/// scratch. Extracted for #253 so the UTF-16 → Latin-1 scan/write phases share
/// one validated decoder.
#[allow(clippy::too_many_arguments)]
fn emit_utf16_decode_codepoint(
    func: &mut Function,
    src_mem16: wasm_encoder::MemArg,
    ptr_local: u32,
    src_idx_local: u32,
    len_local: u32,
    cu_local: u32,
    cp_local: u32,
    cu2_local: u32,
) {
    // cu = mem16[ptr + src_idx*2]
    func.instruction(&Instruction::LocalGet(ptr_local));
    func.instruction(&Instruction::LocalGet(src_idx_local));
    func.instruction(&Instruction::I32Const(1));
    func.instruction(&Instruction::I32Shl);
    func.instruction(&Instruction::I32Add);
    func.instruction(&Instruction::I32Load16U(src_mem16));
    func.instruction(&Instruction::LocalSet(cu_local));

    // if cu is a high surrogate (0xD800..0xDC00)
    func.instruction(&Instruction::LocalGet(cu_local));
    func.instruction(&Instruction::I32Const(0xD800_u32 as i32));
    func.instruction(&Instruction::I32GeU);
    func.instruction(&Instruction::LocalGet(cu_local));
    func.instruction(&Instruction::I32Const(0xDC00_u32 as i32));
    func.instruction(&Instruction::I32LtU);
    func.instruction(&Instruction::I32And);
    func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
    {
        // High surrogate. If it's the last unit → trap.
        func.instruction(&Instruction::LocalGet(src_idx_local));
        func.instruction(&Instruction::I32Const(1));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::LocalGet(len_local));
        func.instruction(&Instruction::I32GeU);
        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        {
            // Invalid encoding traps, as `load_string_from_range` does (#598 / SR-134).
            func.instruction(&Instruction::Unreachable);
        }
        func.instruction(&Instruction::Else);
        {
            // cu2 = mem16[ptr + (src_idx+1)*2]
            func.instruction(&Instruction::LocalGet(ptr_local));
            func.instruction(&Instruction::LocalGet(src_idx_local));
            func.instruction(&Instruction::I32Const(1));
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::I32Const(1));
            func.instruction(&Instruction::I32Shl);
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::I32Load16U(src_mem16));
            func.instruction(&Instruction::LocalSet(cu2_local));
            // is cu2 a low surrogate?
            func.instruction(&Instruction::LocalGet(cu2_local));
            func.instruction(&Instruction::I32Const(0xDC00_u32 as i32));
            func.instruction(&Instruction::I32GeU);
            func.instruction(&Instruction::LocalGet(cu2_local));
            func.instruction(&Instruction::I32Const(0xE000_u32 as i32));
            func.instruction(&Instruction::I32LtU);
            func.instruction(&Instruction::I32And);
            func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
            {
                // cp = 0x10000 + ((cu-0xD800)<<10) + (cu2-0xDC00); consume 2.
                func.instruction(&Instruction::I32Const(0x10000));
                func.instruction(&Instruction::LocalGet(cu_local));
                func.instruction(&Instruction::I32Const(0xD800_u32 as i32));
                func.instruction(&Instruction::I32Sub);
                func.instruction(&Instruction::I32Const(10));
                func.instruction(&Instruction::I32Shl);
                func.instruction(&Instruction::I32Add);
                func.instruction(&Instruction::LocalGet(cu2_local));
                func.instruction(&Instruction::I32Const(0xDC00_u32 as i32));
                func.instruction(&Instruction::I32Sub);
                func.instruction(&Instruction::I32Add);
                func.instruction(&Instruction::LocalSet(cp_local));
                func.instruction(&Instruction::LocalGet(src_idx_local));
                func.instruction(&Instruction::I32Const(2));
                func.instruction(&Instruction::I32Add);
                func.instruction(&Instruction::LocalSet(src_idx_local));
            }
            func.instruction(&Instruction::Else);
            {
                // Invalid encoding traps, as `load_string_from_range` does (#598 / SR-134).
                func.instruction(&Instruction::Unreachable);
            }
            func.instruction(&Instruction::End);
        }
        func.instruction(&Instruction::End);
    }
    func.instruction(&Instruction::Else);
    {
        // Not a high surrogate. Lone low surrogate → trap, else cp = cu.
        func.instruction(&Instruction::LocalGet(cu_local));
        func.instruction(&Instruction::I32Const(0xDC00_u32 as i32));
        func.instruction(&Instruction::I32GeU);
        func.instruction(&Instruction::LocalGet(cu_local));
        func.instruction(&Instruction::I32Const(0xE000_u32 as i32));
        func.instruction(&Instruction::I32LtU);
        func.instruction(&Instruction::I32And);
        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        {
            // Invalid encoding traps, as `load_string_from_range` does (#598 / SR-134).
            func.instruction(&Instruction::Unreachable);
        }
        func.instruction(&Instruction::Else);
        {
            func.instruction(&Instruction::LocalGet(cu_local));
            func.instruction(&Instruction::LocalSet(cp_local));
        }
        func.instruction(&Instruction::End);
        func.instruction(&Instruction::LocalGet(src_idx_local));
        func.instruction(&Instruction::I32Const(1));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::LocalSet(src_idx_local));
    }
    func.instruction(&Instruction::End);
}

/// Emit the code-point → UTF-16 encoder for one code point.
///
/// Writes `cp_local` to `mem16[out_ptr_local + dst_idx_local*2]` as one BMP
/// code unit, or as a surrogate pair for cp >= 0x10000, advancing
/// `dst_idx_local` by 1 or 2 code units. Mirrors the encoder in
/// `emit_utf8_to_utf16_transcode`. Extracted for #253.
fn emit_utf16_encode_codepoint(
    func: &mut Function,
    dst_mem16: wasm_encoder::MemArg,
    out_ptr_local: u32,
    dst_idx_local: u32,
    cp_local: u32,
) {
    func.instruction(&Instruction::LocalGet(cp_local));
    func.instruction(&Instruction::I32Const(0x10000));
    func.instruction(&Instruction::I32LtU);
    func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
    {
        // BMP: one code unit.
        func.instruction(&Instruction::LocalGet(out_ptr_local));
        func.instruction(&Instruction::LocalGet(dst_idx_local));
        func.instruction(&Instruction::I32Const(1));
        func.instruction(&Instruction::I32Shl);
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::LocalGet(cp_local));
        func.instruction(&Instruction::I32Store16(dst_mem16));
        func.instruction(&Instruction::LocalGet(dst_idx_local));
        func.instruction(&Instruction::I32Const(1));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::LocalSet(dst_idx_local));
    }
    func.instruction(&Instruction::Else);
    {
        // Supplementary: surrogate pair.
        // high = 0xD800 + ((cp - 0x10000) >> 10)
        func.instruction(&Instruction::LocalGet(out_ptr_local));
        func.instruction(&Instruction::LocalGet(dst_idx_local));
        func.instruction(&Instruction::I32Const(1));
        func.instruction(&Instruction::I32Shl);
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::I32Const(0xD800));
        func.instruction(&Instruction::LocalGet(cp_local));
        func.instruction(&Instruction::I32Const(0x10000));
        func.instruction(&Instruction::I32Sub);
        func.instruction(&Instruction::I32Const(10));
        func.instruction(&Instruction::I32ShrU);
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::I32Store16(dst_mem16));
        // low = 0xDC00 + ((cp - 0x10000) & 0x3FF)
        func.instruction(&Instruction::LocalGet(out_ptr_local));
        func.instruction(&Instruction::LocalGet(dst_idx_local));
        func.instruction(&Instruction::I32Const(1));
        func.instruction(&Instruction::I32Shl);
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::I32Const(2));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::I32Const(0xDC00));
        func.instruction(&Instruction::LocalGet(cp_local));
        func.instruction(&Instruction::I32Const(0x10000));
        func.instruction(&Instruction::I32Sub);
        func.instruction(&Instruction::I32Const(0x3FF));
        func.instruction(&Instruction::I32And);
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::I32Store16(dst_mem16));
        func.instruction(&Instruction::LocalGet(dst_idx_local));
        func.instruction(&Instruction::I32Const(2));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::LocalSet(dst_idx_local));
    }
    func.instruction(&Instruction::End);
}

/// Emit the code-point → UTF-8 encoder for one code point.
///
/// Writes `cp_local` to `mem8[out_ptr_local + dst_idx_local]` as 1–4 UTF-8
/// bytes (cp<0x80 → 1; <0x800 → 2; <0x10000 → 3; else → 4), advancing
/// `dst_idx_local` by the number of bytes written. Extracted verbatim from the
/// sync [`FactStyleGenerator::emit_utf16_to_utf8_transcode`] encode tail (#272
/// inc 2) so the sync transcoder and the async param transcoder
/// ([`emit_utf16_to_utf8_transcode_param`]) share ONE validated encoder and
/// cannot drift. Uses no scratch beyond `cp_local` / `dst_idx_local`.
fn emit_utf8_encode_codepoint(
    func: &mut Function,
    dst_mem8: wasm_encoder::MemArg,
    out_ptr_local: u32,
    dst_idx_local: u32,
    cp_local: u32,
) {
    // if code_point < 0x80: 1-byte
    func.instruction(&Instruction::LocalGet(cp_local));
    func.instruction(&Instruction::I32Const(0x80));
    func.instruction(&Instruction::I32LtU);
    func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
    {
        // out[dst_idx] = code_point
        func.instruction(&Instruction::LocalGet(out_ptr_local));
        func.instruction(&Instruction::LocalGet(dst_idx_local));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::LocalGet(cp_local));
        func.instruction(&Instruction::I32Store8(dst_mem8));
        // dst_idx += 1
        func.instruction(&Instruction::LocalGet(dst_idx_local));
        func.instruction(&Instruction::I32Const(1));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::LocalSet(dst_idx_local));
    }
    func.instruction(&Instruction::Else);
    {
        // if code_point < 0x800: 2-byte
        func.instruction(&Instruction::LocalGet(cp_local));
        func.instruction(&Instruction::I32Const(0x800));
        func.instruction(&Instruction::I32LtU);
        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        {
            // out[dst_idx] = 0xC0 | (cp >> 6)
            func.instruction(&Instruction::LocalGet(out_ptr_local));
            func.instruction(&Instruction::LocalGet(dst_idx_local));
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::I32Const(0xC0));
            func.instruction(&Instruction::LocalGet(cp_local));
            func.instruction(&Instruction::I32Const(6));
            func.instruction(&Instruction::I32ShrU);
            func.instruction(&Instruction::I32Or);
            func.instruction(&Instruction::I32Store8(dst_mem8));
            // out[dst_idx+1] = 0x80 | (cp & 0x3F)
            func.instruction(&Instruction::LocalGet(out_ptr_local));
            func.instruction(&Instruction::LocalGet(dst_idx_local));
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::I32Const(1));
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::I32Const(0x80));
            func.instruction(&Instruction::LocalGet(cp_local));
            func.instruction(&Instruction::I32Const(0x3F));
            func.instruction(&Instruction::I32And);
            func.instruction(&Instruction::I32Or);
            func.instruction(&Instruction::I32Store8(dst_mem8));
            // dst_idx += 2
            func.instruction(&Instruction::LocalGet(dst_idx_local));
            func.instruction(&Instruction::I32Const(2));
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::LocalSet(dst_idx_local));
        }
        func.instruction(&Instruction::Else);
        {
            // if code_point < 0x10000: 3-byte
            func.instruction(&Instruction::LocalGet(cp_local));
            func.instruction(&Instruction::I32Const(0x10000));
            func.instruction(&Instruction::I32LtU);
            func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
            {
                // out[dst_idx] = 0xE0 | (cp >> 12)
                func.instruction(&Instruction::LocalGet(out_ptr_local));
                func.instruction(&Instruction::LocalGet(dst_idx_local));
                func.instruction(&Instruction::I32Add);
                func.instruction(&Instruction::I32Const(0xE0_u32 as i32));
                func.instruction(&Instruction::LocalGet(cp_local));
                func.instruction(&Instruction::I32Const(12));
                func.instruction(&Instruction::I32ShrU);
                func.instruction(&Instruction::I32Or);
                func.instruction(&Instruction::I32Store8(dst_mem8));
                // out[dst_idx+1] = 0x80 | ((cp >> 6) & 0x3F)
                func.instruction(&Instruction::LocalGet(out_ptr_local));
                func.instruction(&Instruction::LocalGet(dst_idx_local));
                func.instruction(&Instruction::I32Add);
                func.instruction(&Instruction::I32Const(1));
                func.instruction(&Instruction::I32Add);
                func.instruction(&Instruction::I32Const(0x80));
                func.instruction(&Instruction::LocalGet(cp_local));
                func.instruction(&Instruction::I32Const(6));
                func.instruction(&Instruction::I32ShrU);
                func.instruction(&Instruction::I32Const(0x3F));
                func.instruction(&Instruction::I32And);
                func.instruction(&Instruction::I32Or);
                func.instruction(&Instruction::I32Store8(dst_mem8));
                // out[dst_idx+2] = 0x80 | (cp & 0x3F)
                func.instruction(&Instruction::LocalGet(out_ptr_local));
                func.instruction(&Instruction::LocalGet(dst_idx_local));
                func.instruction(&Instruction::I32Add);
                func.instruction(&Instruction::I32Const(2));
                func.instruction(&Instruction::I32Add);
                func.instruction(&Instruction::I32Const(0x80));
                func.instruction(&Instruction::LocalGet(cp_local));
                func.instruction(&Instruction::I32Const(0x3F));
                func.instruction(&Instruction::I32And);
                func.instruction(&Instruction::I32Or);
                func.instruction(&Instruction::I32Store8(dst_mem8));
                // dst_idx += 3
                func.instruction(&Instruction::LocalGet(dst_idx_local));
                func.instruction(&Instruction::I32Const(3));
                func.instruction(&Instruction::I32Add);
                func.instruction(&Instruction::LocalSet(dst_idx_local));
            }
            func.instruction(&Instruction::Else);
            {
                // 4-byte: code_point >= 0x10000
                // out[dst_idx] = 0xF0 | (cp >> 18)
                func.instruction(&Instruction::LocalGet(out_ptr_local));
                func.instruction(&Instruction::LocalGet(dst_idx_local));
                func.instruction(&Instruction::I32Add);
                func.instruction(&Instruction::I32Const(0xF0_u32 as i32));
                func.instruction(&Instruction::LocalGet(cp_local));
                func.instruction(&Instruction::I32Const(18));
                func.instruction(&Instruction::I32ShrU);
                func.instruction(&Instruction::I32Or);
                func.instruction(&Instruction::I32Store8(dst_mem8));
                // out[dst_idx+1] = 0x80 | ((cp >> 12) & 0x3F)
                func.instruction(&Instruction::LocalGet(out_ptr_local));
                func.instruction(&Instruction::LocalGet(dst_idx_local));
                func.instruction(&Instruction::I32Add);
                func.instruction(&Instruction::I32Const(1));
                func.instruction(&Instruction::I32Add);
                func.instruction(&Instruction::I32Const(0x80));
                func.instruction(&Instruction::LocalGet(cp_local));
                func.instruction(&Instruction::I32Const(12));
                func.instruction(&Instruction::I32ShrU);
                func.instruction(&Instruction::I32Const(0x3F));
                func.instruction(&Instruction::I32And);
                func.instruction(&Instruction::I32Or);
                func.instruction(&Instruction::I32Store8(dst_mem8));
                // out[dst_idx+2] = 0x80 | ((cp >> 6) & 0x3F)
                func.instruction(&Instruction::LocalGet(out_ptr_local));
                func.instruction(&Instruction::LocalGet(dst_idx_local));
                func.instruction(&Instruction::I32Add);
                func.instruction(&Instruction::I32Const(2));
                func.instruction(&Instruction::I32Add);
                func.instruction(&Instruction::I32Const(0x80));
                func.instruction(&Instruction::LocalGet(cp_local));
                func.instruction(&Instruction::I32Const(6));
                func.instruction(&Instruction::I32ShrU);
                func.instruction(&Instruction::I32Const(0x3F));
                func.instruction(&Instruction::I32And);
                func.instruction(&Instruction::I32Or);
                func.instruction(&Instruction::I32Store8(dst_mem8));
                // out[dst_idx+3] = 0x80 | (cp & 0x3F)
                func.instruction(&Instruction::LocalGet(out_ptr_local));
                func.instruction(&Instruction::LocalGet(dst_idx_local));
                func.instruction(&Instruction::I32Add);
                func.instruction(&Instruction::I32Const(3));
                func.instruction(&Instruction::I32Add);
                func.instruction(&Instruction::I32Const(0x80));
                func.instruction(&Instruction::LocalGet(cp_local));
                func.instruction(&Instruction::I32Const(0x3F));
                func.instruction(&Instruction::I32And);
                func.instruction(&Instruction::I32Or);
                func.instruction(&Instruction::I32Store8(dst_mem8));
                // dst_idx += 4
                func.instruction(&Instruction::LocalGet(dst_idx_local));
                func.instruction(&Instruction::I32Const(4));
                func.instruction(&Instruction::I32Add);
                func.instruction(&Instruction::LocalSet(dst_idx_local));
            }
            func.instruction(&Instruction::End); // end 3-byte vs 4-byte
        }
        func.instruction(&Instruction::End); // end 2-byte vs 3+byte
    }
    func.instruction(&Instruction::End); // end 1-byte vs 2+byte
}

/// Emit a UTF-8 → UTF-16 transcode of a single top-level `(ptr, len)` string
/// param on the async-lift cross-memory copy path (#272 inc 1).
///
/// Unlike the sync [`FactStyleGenerator::emit_utf8_to_utf16_transcode`], this
/// helper is FULLY parameterised by local indices and MemArgs (no hidden
/// local-0/1 / param-shape assumptions) and emits NO `Call` — it is composed
/// from the shared, validated [`emit_utf8_decode_codepoint`] +
/// [`emit_utf16_encode_codepoint`] codepoint helpers so it cannot drift from
/// the sync decoder/encoder.
///
/// Contract:
/// * `ptr_local` / `len_local` hold the CALLER-memory source pointer and the
///   source byte length. On return, `ptr_local` is rewritten to the freshly
///   reallocated CALLEE-memory output pointer and `len_local` is rewritten to
///   the output UTF-16 **code-unit count** (NOT a byte count) — the operand a
///   UTF-16 lifting callee reads. Failing to rewrite `len_local` would
///   silently mis-size the callee's view of the string.
/// * `out_ptr_local` receives the realloc result (the callee output buffer).
/// * `src_idx_local`, `dst_idx_local`, `cp_local`, `byte_local`,
///   `cont_local` are dedicated scratch i32 locals the caller must reserve;
///   they must not alias `ptr_local`/`len_local` or each other.
///
/// Sizing (mirrors the sync emitter's LS-A-7 guards): each UTF-8 byte yields
/// at most one UTF-16 code unit, so the worst case is `len` code units =
/// `2 * len` bytes. `2 * len` is computed with an i32-overflow guard before
/// the multiply (trap if `len > u32::MAX/2`), and the realloc return is
/// null-checked, both via the shared helpers.
#[allow(clippy::too_many_arguments)]
fn emit_utf8_to_utf16_transcode_param(
    body: &mut Function,
    realloc_func: u32,
    src_mem8: wasm_encoder::MemArg,
    dst_mem16: wasm_encoder::MemArg,
    ptr_local: u32,
    len_local: u32,
    out_ptr_local: u32,
    src_idx_local: u32,
    dst_idx_local: u32,
    cp_local: u32,
    byte_local: u32,
    cont_local: u32,
) {
    // Allocate output buffer = 2 * len bytes (each UTF-8 byte → ≤ 1 UTF-16
    // code unit = 2 bytes). LS-A-7 leg (a): guard the *2 against i32 wrap;
    // leg (b): emit_checked_realloc traps on a null return.
    emit_overflow_guard(body, len_local, 2);
    emit_checked_realloc(body, realloc_func, out_ptr_local, 2, |b| {
        b.instruction(&Instruction::LocalGet(len_local));
        b.instruction(&Instruction::I32Const(2));
        b.instruction(&Instruction::I32Mul);
    });

    // src_idx = 0; dst_idx = 0 (dst_idx is the running output code-unit count).
    body.instruction(&Instruction::I32Const(0));
    body.instruction(&Instruction::LocalSet(src_idx_local));
    body.instruction(&Instruction::I32Const(0));
    body.instruction(&Instruction::LocalSet(dst_idx_local));

    // Transcode loop.
    body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
    // if src_idx >= len: break.
    body.instruction(&Instruction::LocalGet(src_idx_local));
    body.instruction(&Instruction::LocalGet(len_local));
    body.instruction(&Instruction::I32GeU);
    body.instruction(&Instruction::BrIf(1));
    // cp = decode_utf8(src); src_idx advances.
    emit_utf8_decode_codepoint(
        body,
        src_mem8,
        ptr_local,
        src_idx_local,
        len_local,
        byte_local,
        cp_local,
        cont_local,
    );
    // encode_utf16(cp) → dst; dst_idx advances by 1 or 2 code units.
    emit_utf16_encode_codepoint(body, dst_mem16, out_ptr_local, dst_idx_local, cp_local);
    body.instruction(&Instruction::Br(0));
    body.instruction(&Instruction::End); // loop
    body.instruction(&Instruction::End); // block

    // Rewrite the forwarded (ptr, len): ptr → callee output buffer, len →
    // output UTF-16 code-unit count.
    body.instruction(&Instruction::LocalGet(out_ptr_local));
    body.instruction(&Instruction::LocalSet(ptr_local));
    body.instruction(&Instruction::LocalGet(dst_idx_local));
    body.instruction(&Instruction::LocalSet(len_local));
}

/// Emit a UTF-16 → UTF-8 transcode of a single top-level `(ptr, len)` string
/// param on the async-lift cross-memory copy path (#272 inc 2).
///
/// The exact mirror of [`emit_utf8_to_utf16_transcode_param`] in the REVERSE
/// direction. Fully parameterised by local indices / MemArgs (no hidden
/// local-0/1 assumptions) and emits NO `Call` — composed from the shared,
/// validated [`emit_utf16_decode_codepoint`] (source side) +
/// [`emit_utf8_encode_codepoint`] (destination side, the same encoder the sync
/// [`FactStyleGenerator::emit_utf16_to_utf8_transcode`] now uses) so it cannot
/// drift from the sync decoder/encoder.
///
/// Contract:
/// * `ptr_local` / `len_local` hold the CALLER-memory source pointer and the
///   source length, which for a UTF-16 source is a **code-unit count** (NOT a
///   byte count). On return, `ptr_local` is rewritten to the freshly
///   reallocated CALLEE-memory output pointer and `len_local` is rewritten to
///   the output UTF-8 **byte count** — the operand a UTF-8 lifting callee
///   reads. Failing to rewrite `len_local` would silently mis-size the callee's
///   view of the string.
/// * `out_ptr_local` receives the realloc result (the callee output buffer).
/// * `src_idx_local`, `dst_idx_local`, `cp_local`, `cu_local`, `cu2_local`
///   are dedicated scratch i32 locals the caller must reserve; they must not
///   alias `ptr_local`/`len_local` or each other. (Same count — 5 — as the
///   inc-1 forward transcoder, so the async-adapter scratch budgets are
///   unchanged.)
///
/// Sizing (mirrors the sync emitter's LS-A-7 guards): the worst case is 3 UTF-8
/// bytes per UTF-16 code unit — a BMP non-ASCII unit (U+0800..U+FFFF) encodes
/// to 3 bytes, while a supplementary scalar uses a surrogate PAIR (2 units) for
/// 4 bytes = 2 bytes/unit < 3 — so the output is at most `3 * len` bytes.
/// `3 * len` is computed with an i32-overflow guard before the multiply (trap
/// if `len > u32::MAX/3`), and the realloc return is null-checked, both via the
/// shared helpers — the same `(*3, guard)` sizing the sync emitter uses.
#[allow(clippy::too_many_arguments)]
fn emit_utf16_to_utf8_transcode_param(
    body: &mut Function,
    realloc_func: u32,
    realloc_align: i32,
    src_mem16: wasm_encoder::MemArg,
    dst_mem8: wasm_encoder::MemArg,
    ptr_local: u32,
    len_local: u32,
    out_ptr_local: u32,
    src_idx_local: u32,
    dst_idx_local: u32,
    cp_local: u32,
    cu_local: u32,
    cu2_local: u32,
) {
    // Allocate output buffer = 3 * len bytes (each UTF-16 code unit → ≤ 3 UTF-8
    // bytes; a surrogate pair is 2 units → 4 bytes = 2 bytes/unit). LS-A-7 leg
    // (a): guard the *3 against i32 wrap; leg (b): emit_checked_realloc traps on
    // a null return.
    emit_overflow_guard(body, len_local, 3);
    emit_checked_realloc(body, realloc_func, out_ptr_local, realloc_align, |b| {
        b.instruction(&Instruction::LocalGet(len_local));
        b.instruction(&Instruction::I32Const(3));
        b.instruction(&Instruction::I32Mul);
    });

    // src_idx = 0 (code units); dst_idx = 0 (the running output BYTE count).
    body.instruction(&Instruction::I32Const(0));
    body.instruction(&Instruction::LocalSet(src_idx_local));
    body.instruction(&Instruction::I32Const(0));
    body.instruction(&Instruction::LocalSet(dst_idx_local));

    // Transcode loop.
    body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
    // if src_idx >= len: break.
    body.instruction(&Instruction::LocalGet(src_idx_local));
    body.instruction(&Instruction::LocalGet(len_local));
    body.instruction(&Instruction::I32GeU);
    body.instruction(&Instruction::BrIf(1));
    // cp = decode_utf16(src); src_idx advances by 1 or 2 code units (lone
    // surrogates trap).
    emit_utf16_decode_codepoint(
        body,
        src_mem16,
        ptr_local,
        src_idx_local,
        len_local,
        cu_local,
        cp_local,
        cu2_local,
    );
    // encode_utf8(cp) → dst; dst_idx advances by 1..4 bytes.
    emit_utf8_encode_codepoint(body, dst_mem8, out_ptr_local, dst_idx_local, cp_local);
    body.instruction(&Instruction::Br(0));
    body.instruction(&Instruction::End); // loop
    body.instruction(&Instruction::End); // block

    // Rewrite the forwarded (ptr, len): ptr → callee output buffer, len →
    // output UTF-8 byte count.
    body.instruction(&Instruction::LocalGet(out_ptr_local));
    body.instruction(&Instruction::LocalSet(ptr_local));
    body.instruction(&Instruction::LocalGet(dst_idx_local));
    body.instruction(&Instruction::LocalSet(len_local));
}

/// Emit a `latin1+utf16` (CompactUTF16) → UTF-16 transcode of a single
/// top-level `(ptr, len)` string param on the async-lift cross-memory copy path
/// (#272 inc 4a).
///
/// The CALLER encoding is `latin1+utf16` — meld's [`StringEncoding::Latin1`] —
/// whose length operand is **tag-encoded** (see [`UTF16_TAG`]). This helper
/// mirrors the SYNC [`FactStyleGenerator::emit_latin1_to_utf16_transcode`] but
/// is FULLY parameterised by local indices / MemArgs (no hidden local-0/1
/// assumptions) and emits NO `Call`, so it composes into the async param-copy
/// step exactly like the inc-1/2 transcoders.
///
/// Runtime tag dispatch on `len_local`:
/// * tag **CLEAR** → the source is pure Latin-1: `count` (= `len`) bytes, each
///   0x00–0xFF zero-extended to one UTF-16 code unit (1:1, total). Output =
///   `count` code units.
/// * tag **SET** → the source is already UTF-16: `count` (= `len & !UTF16_TAG`)
///   code units, copied VERBATIM (2 bytes per unit, surrogate pairs preserved
///   byte-for-byte). Output = `count` code units.
///
/// Contract:
/// * `ptr_local` / `len_local` hold the CALLER-memory source pointer and the
///   TAGGED source length. On return, `ptr_local` is rewritten to the freshly
///   reallocated CALLEE-memory output pointer and `len_local` is rewritten to
///   the output UTF-16 **code-unit count** (UNTAGGED — a UTF-16 lifting callee
///   reads a plain code-unit count).
/// * `out_ptr_local` receives the realloc result.
/// * `tag_local`, `idx_local`, `count_local`, `unit_local` are dedicated
///   scratch i32 locals the caller must reserve; they must not alias
///   `ptr_local`/`len_local`/`out_ptr_local` or each other. 5 scratch locals
///   total (incl. `out_ptr_local`) — same count as the inc-1/2 forward
///   transcoders, so the async budgets are unchanged for THIS direction.
///
/// Sizing: BOTH interpretations produce at most `count` UTF-16 code units =
/// `2 * count` bytes (Latin-1 is 1 byte → 1 unit; verbatim UTF-16 is 1 unit →
/// 1 unit). After masking, `count == len_local`, so the worst-case output is
/// `2 * count` bytes — the larger-interpretation-safe size the sync emitter
/// uses. The `*2` is guarded against i32 wrap (LS-A-7 leg a) and the realloc
/// return is null-checked (leg b), both via the shared helpers.
#[allow(clippy::too_many_arguments)]
fn emit_latin1_to_utf16_transcode_param(
    body: &mut Function,
    realloc_func: u32,
    src_mem8: wasm_encoder::MemArg,
    src_mem16: wasm_encoder::MemArg,
    dst_mem16: wasm_encoder::MemArg,
    ptr_local: u32,
    len_local: u32,
    out_ptr_local: u32,
    tag_local: u32,
    idx_local: u32,
    count_local: u32,
    unit_local: u32,
) {
    // Decode the tag, then mask len_local to the untagged code/byte count.
    // tag := (len & UTF16_TAG) != 0 ; len := len & !UTF16_TAG.
    body.instruction(&Instruction::LocalGet(len_local));
    body.instruction(&Instruction::I32Const(UTF16_TAG));
    body.instruction(&Instruction::I32And);
    body.instruction(&Instruction::LocalSet(tag_local));
    body.instruction(&Instruction::LocalGet(len_local));
    body.instruction(&Instruction::I32Const(!UTF16_TAG));
    body.instruction(&Instruction::I32And);
    body.instruction(&Instruction::LocalSet(len_local));

    // count := len (the masked code/byte count, used by both arms).
    body.instruction(&Instruction::LocalGet(len_local));
    body.instruction(&Instruction::LocalSet(count_local));

    // Allocate output buffer = 2 * count bytes (worst case for both
    // interpretations: Latin-1 1 byte → 1 unit, verbatim UTF-16 1 unit → 1
    // unit). LS-A-7 leg (a): guard the *2 against i32 wrap; leg (b):
    // emit_checked_realloc traps on a null return.
    emit_overflow_guard(body, count_local, 2);
    emit_checked_realloc(body, realloc_func, out_ptr_local, 2, |b| {
        b.instruction(&Instruction::LocalGet(count_local));
        b.instruction(&Instruction::I32Const(2));
        b.instruction(&Instruction::I32Mul);
    });

    // idx = 0 (code-unit index, identical for src and dst in both arms).
    body.instruction(&Instruction::I32Const(0));
    body.instruction(&Instruction::LocalSet(idx_local));

    body.instruction(&Instruction::LocalGet(tag_local));
    body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
    {
        // Tag SET: source is already UTF-16 → verbatim code-unit copy.
        body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::LocalGet(idx_local));
        body.instruction(&Instruction::LocalGet(count_local));
        body.instruction(&Instruction::I32GeU);
        body.instruction(&Instruction::BrIf(1));
        // unit = mem16[src_ptr + idx*2]
        body.instruction(&Instruction::LocalGet(ptr_local));
        body.instruction(&Instruction::LocalGet(idx_local));
        body.instruction(&Instruction::I32Const(1));
        body.instruction(&Instruction::I32Shl);
        body.instruction(&Instruction::I32Add);
        body.instruction(&Instruction::I32Load16U(src_mem16));
        body.instruction(&Instruction::LocalSet(unit_local));
        // mem16[out_ptr + idx*2] = unit
        body.instruction(&Instruction::LocalGet(out_ptr_local));
        body.instruction(&Instruction::LocalGet(idx_local));
        body.instruction(&Instruction::I32Const(1));
        body.instruction(&Instruction::I32Shl);
        body.instruction(&Instruction::I32Add);
        body.instruction(&Instruction::LocalGet(unit_local));
        body.instruction(&Instruction::I32Store16(dst_mem16));
        body.instruction(&Instruction::LocalGet(idx_local));
        body.instruction(&Instruction::I32Const(1));
        body.instruction(&Instruction::I32Add);
        body.instruction(&Instruction::LocalSet(idx_local));
        body.instruction(&Instruction::Br(0));
        body.instruction(&Instruction::End); // loop
        body.instruction(&Instruction::End); // block
    }
    body.instruction(&Instruction::Else);
    {
        // Tag CLEAR: pure Latin-1 → zero-extend each byte to one UTF-16 unit.
        body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::LocalGet(idx_local));
        body.instruction(&Instruction::LocalGet(count_local));
        body.instruction(&Instruction::I32GeU);
        body.instruction(&Instruction::BrIf(1));
        // unit = mem8[src_ptr + idx] (a u8 load is already the zero-extended
        // UTF-16 code unit).
        body.instruction(&Instruction::LocalGet(ptr_local));
        body.instruction(&Instruction::LocalGet(idx_local));
        body.instruction(&Instruction::I32Add);
        body.instruction(&Instruction::I32Load8U(src_mem8));
        body.instruction(&Instruction::LocalSet(unit_local));
        // mem16[out_ptr + idx*2] = unit
        body.instruction(&Instruction::LocalGet(out_ptr_local));
        body.instruction(&Instruction::LocalGet(idx_local));
        body.instruction(&Instruction::I32Const(1));
        body.instruction(&Instruction::I32Shl);
        body.instruction(&Instruction::I32Add);
        body.instruction(&Instruction::LocalGet(unit_local));
        body.instruction(&Instruction::I32Store16(dst_mem16));
        body.instruction(&Instruction::LocalGet(idx_local));
        body.instruction(&Instruction::I32Const(1));
        body.instruction(&Instruction::I32Add);
        body.instruction(&Instruction::LocalSet(idx_local));
        body.instruction(&Instruction::Br(0));
        body.instruction(&Instruction::End); // loop
        body.instruction(&Instruction::End); // block
    }
    body.instruction(&Instruction::End); // if/else

    // Rewrite the forwarded (ptr, len): ptr → callee output buffer, len →
    // output UTF-16 code-unit count (== count in both arms).
    body.instruction(&Instruction::LocalGet(out_ptr_local));
    body.instruction(&Instruction::LocalSet(ptr_local));
    body.instruction(&Instruction::LocalGet(count_local));
    body.instruction(&Instruction::LocalSet(len_local));
}

/// Emit a `latin1+utf16` (CompactUTF16) → UTF-8 transcode of a single top-level
/// `(ptr, len)` string param on the async-lift cross-memory copy path
/// (#272 inc 4a).
///
/// The CALLER encoding is `latin1+utf16` ([`StringEncoding::Latin1`]); its
/// length operand is **tag-encoded** (see [`UTF16_TAG`]). This helper mirrors
/// the SYNC [`FactStyleGenerator::emit_latin1_to_utf8_transcode`] but is fully
/// parameterised and emits NO `Call`. It is composed from the shared, validated
/// [`emit_utf16_decode_codepoint`] + [`emit_utf8_encode_codepoint`] helpers on
/// the tag-set arm so it cannot drift from the sync decoder/encoder.
///
/// Runtime tag dispatch on `len_local`:
/// * tag **CLEAR** → pure Latin-1: each byte 0x00–0x7F → 1 UTF-8 byte,
///   0x80–0xFF → 2 UTF-8 bytes (≤ 2 bytes per source byte).
/// * tag **SET** → UTF-16 source: full UTF-16 → UTF-8 transcode (surrogate
///   pairs, lone surrogates trap) via the shared decode+encode
///   helpers (≤ 3 UTF-8 bytes per code unit; a surrogate pair is 2 units → 4
///   bytes = 2 bytes/unit).
///
/// Contract:
/// * `ptr_local` / `len_local` hold the CALLER-memory source pointer and the
///   TAGGED source length. On return, `ptr_local` is rewritten to the freshly
///   reallocated CALLEE-memory output pointer and `len_local` is rewritten to
///   the output UTF-8 **byte count** — the operand a UTF-8 lifting callee reads.
/// * `out_ptr_local` receives the realloc result.
/// * `tag_local`, `src_idx_local`, `dst_idx_local`, `cp_local`, `cu_local`,
///   `cu2_local` are dedicated scratch i32 locals the caller must reserve; they
///   must not alias `ptr_local`/`len_local`/`out_ptr_local` or each other. 7
///   scratch locals total (incl. `out_ptr_local`) — the tag-set arm's shared
///   UTF-16 decoder needs `cu`/`cu2` on top of the byte/cp scratch, so this
///   direction uses MORE scratch than the inc-1/2 forward transcoders (the
///   async budgets are grown to fit it — see the callers).
///
/// Sizing: the worst case across both interpretations is `3 * count` bytes —
/// the tag-set UTF-16 arm's 3-bytes-per-unit bound dominates the tag-clear
/// Latin-1 arm's 2-bytes-per-byte bound (`count == len & !UTF16_TAG` after
/// masking). The `*3` is guarded against i32 wrap (LS-A-7 leg a) and the
/// realloc return is null-checked (leg b), both via the shared helpers — the
/// same `(*3, guard)` sizing the sync UTF-16 → UTF-8 path uses.
#[allow(clippy::too_many_arguments)]
fn emit_latin1_to_utf8_transcode_param(
    body: &mut Function,
    realloc_func: u32,
    realloc_align: i32,
    src_mem8: wasm_encoder::MemArg,
    src_mem16: wasm_encoder::MemArg,
    dst_mem8: wasm_encoder::MemArg,
    ptr_local: u32,
    len_local: u32,
    out_ptr_local: u32,
    tag_local: u32,
    src_idx_local: u32,
    dst_idx_local: u32,
    cp_local: u32,
    cu_local: u32,
    cu2_local: u32,
) {
    // Decode the tag, then mask len_local to the untagged code/byte count.
    body.instruction(&Instruction::LocalGet(len_local));
    body.instruction(&Instruction::I32Const(UTF16_TAG));
    body.instruction(&Instruction::I32And);
    body.instruction(&Instruction::LocalSet(tag_local));
    body.instruction(&Instruction::LocalGet(len_local));
    body.instruction(&Instruction::I32Const(!UTF16_TAG));
    body.instruction(&Instruction::I32And);
    body.instruction(&Instruction::LocalSet(len_local));

    // Allocate output buffer = 3 * count bytes (tag-set UTF-16 worst case of 3
    // bytes/unit dominates the tag-clear Latin-1 2 bytes/byte). LS-A-7 leg (a):
    // guard the *3 against i32 wrap; leg (b): emit_checked_realloc traps on a
    // null return.
    emit_overflow_guard(body, len_local, 3);
    emit_checked_realloc(body, realloc_func, out_ptr_local, realloc_align, |b| {
        b.instruction(&Instruction::LocalGet(len_local));
        b.instruction(&Instruction::I32Const(3));
        b.instruction(&Instruction::I32Mul);
    });

    // src_idx = 0; dst_idx = 0 (the running output BYTE count).
    body.instruction(&Instruction::I32Const(0));
    body.instruction(&Instruction::LocalSet(src_idx_local));
    body.instruction(&Instruction::I32Const(0));
    body.instruction(&Instruction::LocalSet(dst_idx_local));

    body.instruction(&Instruction::LocalGet(tag_local));
    body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
    {
        // Tag SET: source is UTF-16 → decode code points, encode UTF-8.
        body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::LocalGet(src_idx_local));
        body.instruction(&Instruction::LocalGet(len_local));
        body.instruction(&Instruction::I32GeU);
        body.instruction(&Instruction::BrIf(1));
        // cp = decode_utf16(src); src_idx advances by 1 or 2 units (lone
        // surrogates trap).
        emit_utf16_decode_codepoint(
            body,
            src_mem16,
            ptr_local,
            src_idx_local,
            len_local,
            cu_local,
            cp_local,
            cu2_local,
        );
        // encode_utf8(cp) → dst; dst_idx advances by 1..4 bytes.
        emit_utf8_encode_codepoint(body, dst_mem8, out_ptr_local, dst_idx_local, cp_local);
        body.instruction(&Instruction::Br(0));
        body.instruction(&Instruction::End); // loop
        body.instruction(&Instruction::End); // block
    }
    body.instruction(&Instruction::Else);
    {
        // Tag CLEAR: pure Latin-1 → each byte ≤ 0xFF as 1–2 UTF-8 bytes. A
        // Latin-1 byte 0x00–0xFF is itself a code point U+0000–U+00FF, so we
        // feed it through the shared UTF-8 encoder (cp < 0x80 → 1 byte,
        // 0x80–0xFF → 2 bytes — exactly the sync Latin-1 → UTF-8 arm).
        body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::LocalGet(src_idx_local));
        body.instruction(&Instruction::LocalGet(len_local));
        body.instruction(&Instruction::I32GeU);
        body.instruction(&Instruction::BrIf(1));
        // cp = mem8[src_ptr + src_idx] (zero-extended Latin-1 code point).
        body.instruction(&Instruction::LocalGet(ptr_local));
        body.instruction(&Instruction::LocalGet(src_idx_local));
        body.instruction(&Instruction::I32Add);
        body.instruction(&Instruction::I32Load8U(src_mem8));
        body.instruction(&Instruction::LocalSet(cp_local));
        // encode_utf8(cp) → dst (1 or 2 bytes for U+0000–U+00FF).
        emit_utf8_encode_codepoint(body, dst_mem8, out_ptr_local, dst_idx_local, cp_local);
        // src_idx += 1
        body.instruction(&Instruction::LocalGet(src_idx_local));
        body.instruction(&Instruction::I32Const(1));
        body.instruction(&Instruction::I32Add);
        body.instruction(&Instruction::LocalSet(src_idx_local));
        body.instruction(&Instruction::Br(0));
        body.instruction(&Instruction::End); // loop
        body.instruction(&Instruction::End); // block
    }
    body.instruction(&Instruction::End); // if/else

    // Rewrite the forwarded (ptr, len): ptr → callee output buffer, len →
    // output UTF-8 byte count.
    body.instruction(&Instruction::LocalGet(out_ptr_local));
    body.instruction(&Instruction::LocalSet(ptr_local));
    body.instruction(&Instruction::LocalGet(dst_idx_local));
    body.instruction(&Instruction::LocalSet(len_local));
}

/// Emit a UTF-8 → `latin1+utf16` (CompactUTF16) transcode of a single top-level
/// `(ptr, len)` string param on the async-lift cross-memory copy path
/// (#272 inc 4b).
///
/// The CALLEE encoding is `latin1+utf16` — meld's [`StringEncoding::Latin1`] —
/// a **two-phase / tag-PRODUCING** encoder: it must decide a representation for
/// the WHOLE string before writing it, then emit a length operand carrying the
/// [`UTF16_TAG`] bit to tell the callee which representation was chosen. This
/// helper mirrors the SYNC
/// [`FactStyleGenerator::emit_utf8_to_latin1_transcode`] but is FULLY
/// parameterised by local indices / MemArgs (no hidden local-0/1 assumptions)
/// and emits NO `Call`, so it composes into the async param-copy step exactly
/// like the inc-1/2/4a transcoders. It is composed from the shared, validated
/// [`emit_utf8_decode_codepoint`] (source) + [`emit_utf16_encode_codepoint`]
/// (UTF-16-arm output) helpers so it cannot drift from the sync decoder/encoder.
///
/// Two phases over the UTF-8 source:
/// * **Phase A (scan):** decode every code point; if ANY code point is
///   `> 0xFF`, the string cannot be Latin-1, so set `needs_utf16`.
/// * **Phase B (write):**
///   * `needs_utf16` SET → re-decode and UTF-16-encode each code point
///     (surrogate pair for `> 0xFFFF`); output length = code-unit count with
///     [`UTF16_TAG`] **set**.
///   * `needs_utf16` CLEAR → write each code point (all `≤ 0xFF`) as one Latin-1
///     byte; output length = byte/char count, tag **clear**.
///
/// Contract:
/// * `ptr_local` / `len_local` hold the CALLER-memory source pointer and the
///   source UTF-8 **byte length**. On return, `ptr_local` is rewritten to the
///   freshly reallocated CALLEE-memory output pointer and `len_local` is
///   rewritten to the **tagged** output length: a Latin-1 byte count (tag clear)
///   or a UTF-16 code-unit count `| UTF16_TAG` (tag set) — exactly the operand a
///   `latin1+utf16` lifting callee reads.
/// * `out_ptr_local` receives the realloc result (the callee output buffer).
/// * `flag_local`, `src_idx_local`, `dst_idx_local`, `byte_local`, `cp_local`,
///   `cont_local` are dedicated scratch i32 locals the caller must reserve; they
///   must not alias `ptr_local`/`len_local`/`out_ptr_local` or each other. 6
///   scratch locals at the transcode base (`flag` is live only during the scan,
///   `dst_idx` only during the write, but kept as DISTINCT locals here so the
///   parameterised contract has no hidden reuse). This is the same scratch
///   COUNT inc-4a's `Latin1 → UTF-8` loop used, so the async budgets already
///   fit (see the callers).
///
/// Sizing: BOTH representations are bounded by `2 * len` bytes. The Latin-1 arm
/// writes one byte per char ≤ `len` bytes; the UTF-16 arm writes ≤ 1 code unit
/// per source code point — a UTF-8 ASCII byte is 1 cp → 1 unit (2 bytes), and a
/// 4-byte UTF-8 supplementary char is 1 cp → a surrogate PAIR (2 units = 4
/// bytes) = 1 byte-per-source-byte, so `2 * len` bounds the worst case. This is
/// the single worst-case alloc the sync emitter uses. The `*2` is guarded
/// against i32 wrap (LS-A-7 leg a) and the realloc return is null-checked (leg
/// b), both via the shared helpers.
#[allow(clippy::too_many_arguments)]
fn emit_utf8_to_latin1_transcode_param(
    body: &mut Function,
    realloc_func: u32,
    realloc_align: i32,
    src_mem8: wasm_encoder::MemArg,
    dst_mem8: wasm_encoder::MemArg,
    dst_mem16: wasm_encoder::MemArg,
    ptr_local: u32,
    len_local: u32,
    out_ptr_local: u32,
    flag_local: u32,
    src_idx_local: u32,
    dst_idx_local: u32,
    byte_local: u32,
    cp_local: u32,
    cont_local: u32,
) {
    // Allocate output buffer = 2 * len bytes (the UTF-16-verbatim worst case,
    // which also bounds the 1-byte-per-char Latin-1 arm). LS-A-7 leg (a): guard
    // the *2 against i32 wrap; leg (b): emit_checked_realloc traps on null.
    emit_overflow_guard(body, len_local, 2);
    emit_checked_realloc(body, realloc_func, out_ptr_local, realloc_align, |b| {
        b.instruction(&Instruction::LocalGet(len_local));
        b.instruction(&Instruction::I32Const(2));
        b.instruction(&Instruction::I32Mul);
    });

    // --- Phase A: scan to decide latin1-vs-utf16. ---
    body.instruction(&Instruction::I32Const(0));
    body.instruction(&Instruction::LocalSet(flag_local)); // needs_utf16 = 0
    body.instruction(&Instruction::I32Const(0));
    body.instruction(&Instruction::LocalSet(src_idx_local));

    body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::LocalGet(src_idx_local));
    body.instruction(&Instruction::LocalGet(len_local));
    body.instruction(&Instruction::I32GeU);
    body.instruction(&Instruction::BrIf(1));
    emit_utf8_decode_codepoint(
        body,
        src_mem8,
        ptr_local,
        src_idx_local,
        len_local,
        byte_local,
        cp_local,
        cont_local,
    );
    // if cp > 0xFF: needs_utf16 = 1
    body.instruction(&Instruction::LocalGet(cp_local));
    body.instruction(&Instruction::I32Const(0xFF));
    body.instruction(&Instruction::I32GtU);
    body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::I32Const(1));
    body.instruction(&Instruction::LocalSet(flag_local));
    body.instruction(&Instruction::End);
    body.instruction(&Instruction::Br(0));
    body.instruction(&Instruction::End); // loop
    body.instruction(&Instruction::End); // block

    // --- Phase B: write, branching on the flag. ---
    body.instruction(&Instruction::LocalGet(flag_local));
    body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
    {
        // UTF-16 representation (tag set): re-decode + UTF-16-encode.
        body.instruction(&Instruction::I32Const(0));
        body.instruction(&Instruction::LocalSet(src_idx_local));
        body.instruction(&Instruction::I32Const(0));
        body.instruction(&Instruction::LocalSet(dst_idx_local));

        body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::LocalGet(src_idx_local));
        body.instruction(&Instruction::LocalGet(len_local));
        body.instruction(&Instruction::I32GeU);
        body.instruction(&Instruction::BrIf(1));
        emit_utf8_decode_codepoint(
            body,
            src_mem8,
            ptr_local,
            src_idx_local,
            len_local,
            byte_local,
            cp_local,
            cont_local,
        );
        emit_utf16_encode_codepoint(body, dst_mem16, out_ptr_local, dst_idx_local, cp_local);
        body.instruction(&Instruction::Br(0));
        body.instruction(&Instruction::End); // loop
        body.instruction(&Instruction::End); // block

        // ptr → out_ptr; len → code_units | UTF16_TAG (tag set).
        body.instruction(&Instruction::LocalGet(out_ptr_local));
        body.instruction(&Instruction::LocalSet(ptr_local));
        body.instruction(&Instruction::LocalGet(dst_idx_local));
        body.instruction(&Instruction::I32Const(UTF16_TAG));
        body.instruction(&Instruction::I32Or);
        body.instruction(&Instruction::LocalSet(len_local));
    }
    body.instruction(&Instruction::Else);
    {
        // Latin-1 representation (tag clear): every cp ≤ 0xFF → one byte.
        body.instruction(&Instruction::I32Const(0));
        body.instruction(&Instruction::LocalSet(src_idx_local));
        body.instruction(&Instruction::I32Const(0));
        body.instruction(&Instruction::LocalSet(dst_idx_local));

        body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::LocalGet(src_idx_local));
        body.instruction(&Instruction::LocalGet(len_local));
        body.instruction(&Instruction::I32GeU);
        body.instruction(&Instruction::BrIf(1));
        emit_utf8_decode_codepoint(
            body,
            src_mem8,
            ptr_local,
            src_idx_local,
            len_local,
            byte_local,
            cp_local,
            cont_local,
        );
        // out[dst_idx] = cp (one Latin-1 byte); dst_idx += 1.
        body.instruction(&Instruction::LocalGet(out_ptr_local));
        body.instruction(&Instruction::LocalGet(dst_idx_local));
        body.instruction(&Instruction::I32Add);
        body.instruction(&Instruction::LocalGet(cp_local));
        body.instruction(&Instruction::I32Store8(dst_mem8));
        body.instruction(&Instruction::LocalGet(dst_idx_local));
        body.instruction(&Instruction::I32Const(1));
        body.instruction(&Instruction::I32Add);
        body.instruction(&Instruction::LocalSet(dst_idx_local));
        body.instruction(&Instruction::Br(0));
        body.instruction(&Instruction::End); // loop
        body.instruction(&Instruction::End); // block

        // ptr → out_ptr; len → char/byte count (tag clear).
        body.instruction(&Instruction::LocalGet(out_ptr_local));
        body.instruction(&Instruction::LocalSet(ptr_local));
        body.instruction(&Instruction::LocalGet(dst_idx_local));
        body.instruction(&Instruction::LocalSet(len_local));
    }
    body.instruction(&Instruction::End); // if/else
}

/// #582: may this WIT type carry a string anywhere inside it? An unresolved
/// type reference counts as yes, so an unknown shape is refused rather than
/// guessed at.
fn wit_may_contain_string(t: &crate::parser::ComponentValType) -> bool {
    use crate::parser::ComponentValType as T;
    match t {
        T::String | T::Type(_) => true,
        T::List(e) | T::FixedSizeList(e, _) | T::Option(e) => wit_may_contain_string(e),
        T::Record(fields) => fields.iter().any(|(_, t)| wit_may_contain_string(t)),
        T::Tuple(ts) => ts.iter().any(wit_may_contain_string),
        T::Variant(cases) => cases
            .iter()
            .any(|(_, t)| t.as_ref().is_some_and(wit_may_contain_string)),
        T::Result { ok, err } => {
            ok.as_deref().is_some_and(wit_may_contain_string)
                || err.as_deref().is_some_and(wit_may_contain_string)
        }
        _ => false,
    }
}

/// #622: the call moves pointer data (a string or list, at the top level, in a
/// variant payload, or in the params area) in either direction, so the callee
/// must receive a buffer from its own realloc.
fn carries_pointer_data(site: &AdapterSite) -> bool {
    let r = &site.requirements;
    !r.param_copy_layouts.is_empty()
        || !r.result_copy_layouts.is_empty()
        || !r.conditional_pointer_pairs.is_empty()
        || !r.conditional_result_pointer_pairs.is_empty()
        || !r.conditional_result_flat_pairs.is_empty()
        || !r.params_area_pointer_pair_offsets.is_empty()
}

/// #582: a cross-memory call with `latin1+utf16` on BOTH sides that carries a
/// string. Same encoding, but not a byte copy (see
/// [`emit_compact_utf16_to_compact_utf16_copy_param`]).
fn is_compact_utf16_both_sides_with_strings(site: &AdapterSite) -> bool {
    use crate::parser::CanonStringEncoding::CompactUtf16;
    let r = &site.requirements;
    // #601: a copy within one memory (#622) deflates as well.
    (site.crosses_memory || carries_pointer_data(site))
        && r.caller_encoding == Some(CompactUtf16)
        && r.callee_encoding == Some(CompactUtf16)
        && r.param_wit_types
            .iter()
            .chain(r.result_wit_types.iter())
            .any(wit_may_contain_string)
}

/// #582: copy a top-level `latin1+utf16` string into a `latin1+utf16`
/// destination across memories, as the Canonical ABI's `store_string` does.
///
/// Same encoding on both sides is not a byte copy. A source tagged utf16
/// (`len & UTF16_TAG`) whose code points all fit in latin1 must arrive
/// deflated to latin1, tag clear (`store_probably_utf16_to_latin1_or_utf16`).
/// Otherwise it stays utf16, tag set. An untagged (latin1) source is copied
/// verbatim. meld used to raw-copy both. The output validated, and a callee
/// that relies on the deflation read the wrong representation.
///
/// Tagged: mask the length to a code-unit count, then run the existing
/// utf16 -> latin1+utf16 loop ([`emit_utf16_to_latin1_transcode_param`]),
/// which makes exactly that latin1-or-utf16 decision and rewrites
/// `len_local` to the tagged output length. Untagged: realloc `len` bytes in
/// the destination and `memory.copy`. In both arms `ptr_local` and
/// `out_ptr_local` end up at the destination copy. Scratch: the 6 locals
/// from `scratch_base`, as the dest-latin1 loops use.
#[allow(clippy::too_many_arguments)]
fn emit_compact_utf16_to_compact_utf16_copy_param(
    body: &mut Function,
    realloc_func: u32,
    src_memory: u32,
    dst_memory: u32,
    ptr_local: u32,
    len_local: u32,
    out_ptr_local: u32,
    scratch_base: u32,
) {
    let mem = |memory: u32, align: u32| wasm_encoder::MemArg {
        offset: 0,
        align,
        target: wasm_encoder::MemArgTarget::Memory(memory),
        ordering: None,
    };
    body.instruction(&Instruction::LocalGet(len_local));
    body.instruction(&Instruction::I32Const(UTF16_TAG));
    body.instruction(&Instruction::I32And);
    body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
    {
        body.instruction(&Instruction::LocalGet(len_local));
        body.instruction(&Instruction::I32Const(!UTF16_TAG));
        body.instruction(&Instruction::I32And);
        body.instruction(&Instruction::LocalSet(len_local));
        emit_utf16_to_latin1_transcode_param(
            body,
            realloc_func,
            2,
            mem(src_memory, 1),
            mem(dst_memory, 0),
            mem(dst_memory, 1),
            ptr_local,
            len_local,
            out_ptr_local,
            scratch_base,
            scratch_base + 1,
            scratch_base + 2,
            scratch_base + 3,
            scratch_base + 4,
            scratch_base + 5,
        );
    }
    body.instruction(&Instruction::Else);
    {
        emit_checked_realloc(body, realloc_func, out_ptr_local, 2, |b| {
            b.instruction(&Instruction::LocalGet(len_local));
        });
        body.instruction(&Instruction::LocalGet(out_ptr_local));
        body.instruction(&Instruction::LocalGet(ptr_local));
        body.instruction(&Instruction::LocalGet(len_local));
        body.instruction(&Instruction::MemoryCopy {
            src_mem: src_memory,
            dst_mem: dst_memory,
        });
        body.instruction(&Instruction::LocalGet(out_ptr_local));
        body.instruction(&Instruction::LocalSet(ptr_local));
    }
    body.instruction(&Instruction::End);
}

/// Emit a UTF-16 → `latin1+utf16` (CompactUTF16) transcode of a single
/// top-level `(ptr, len)` string param on the async-lift cross-memory copy path
/// (#272 inc 4b).
///
/// The exact mirror of [`emit_utf8_to_latin1_transcode_param`] for a UTF-16
/// SOURCE; mirrors the SYNC
/// [`FactStyleGenerator::emit_utf16_to_latin1_transcode`]. Two-phase,
/// tag-PRODUCING, fully parameterised, emits NO `Call`. Composed from the
/// shared [`emit_utf16_decode_codepoint`] (source) + [`emit_utf16_encode_codepoint`]
/// (UTF-16-arm output) helpers.
///
/// The source length operand (`len_local`) is a UTF-16 **code-unit count**.
/// Phase A decodes the code units (surrogate pairs combined, lone surrogates
/// trap) to decide latin1-vs-utf16; phase B re-decodes and
/// writes the chosen representation. The UTF-16 arm re-decodes and re-encodes
/// (rather than verbatim-copying) so a lone surrogate traps
/// consistently with phase A, exactly like the sync emitter.
///
/// Contract / output length: identical to [`emit_utf8_to_latin1_transcode_param`]
/// — `len_local` is rewritten to the tagged output length (Latin-1 char count,
/// tag clear; or UTF-16 code-unit count `| UTF16_TAG`, tag set).
/// * `flag_local`, `src_idx_local`, `dst_idx_local`, `cu_local`, `cp_local`,
///   `cu2_local` are dedicated scratch i32 locals (6 at the transcode base —
///   the same count as `Latin1 → UTF-8`), none aliasing the in/out locals or
///   each other.
///
/// Sizing: `2 * code_units` bytes — the UTF-16-verbatim worst case (each input
/// code unit → at most one output code unit; the Latin-1 arm writes ≤ 1 byte
/// per code point ≤ 1 byte per code unit). Single worst-case alloc, `*2`
/// overflow-guarded (LS-A-7 leg a), realloc null-checked (leg b).
#[allow(clippy::too_many_arguments)]
fn emit_utf16_to_latin1_transcode_param(
    body: &mut Function,
    realloc_func: u32,
    realloc_align: i32,
    src_mem16: wasm_encoder::MemArg,
    dst_mem8: wasm_encoder::MemArg,
    dst_mem16: wasm_encoder::MemArg,
    ptr_local: u32,
    len_local: u32,
    out_ptr_local: u32,
    flag_local: u32,
    src_idx_local: u32,
    dst_idx_local: u32,
    cu_local: u32,
    cp_local: u32,
    cu2_local: u32,
) {
    // Allocate output buffer = 2 * code_units bytes (UTF-16-verbatim worst
    // case). LS-A-7 leg (a): guard *2; leg (b): null-check the realloc.
    emit_overflow_guard(body, len_local, 2);
    emit_checked_realloc(body, realloc_func, out_ptr_local, realloc_align, |b| {
        b.instruction(&Instruction::LocalGet(len_local));
        b.instruction(&Instruction::I32Const(2));
        b.instruction(&Instruction::I32Mul);
    });

    // --- Phase A: scan to decide latin1-vs-utf16. ---
    body.instruction(&Instruction::I32Const(0));
    body.instruction(&Instruction::LocalSet(flag_local)); // needs_utf16 = 0
    body.instruction(&Instruction::I32Const(0));
    body.instruction(&Instruction::LocalSet(src_idx_local));

    body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::LocalGet(src_idx_local));
    body.instruction(&Instruction::LocalGet(len_local));
    body.instruction(&Instruction::I32GeU);
    body.instruction(&Instruction::BrIf(1));
    emit_utf16_decode_codepoint(
        body,
        src_mem16,
        ptr_local,
        src_idx_local,
        len_local,
        cu_local,
        cp_local,
        cu2_local,
    );
    body.instruction(&Instruction::LocalGet(cp_local));
    body.instruction(&Instruction::I32Const(0xFF));
    body.instruction(&Instruction::I32GtU);
    body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::I32Const(1));
    body.instruction(&Instruction::LocalSet(flag_local));
    body.instruction(&Instruction::End);
    body.instruction(&Instruction::Br(0));
    body.instruction(&Instruction::End); // loop
    body.instruction(&Instruction::End); // block

    // --- Phase B: write, branching on the flag. ---
    body.instruction(&Instruction::LocalGet(flag_local));
    body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
    {
        // UTF-16 representation (tag set): re-decode + UTF-16-encode so lone
        // surrogates trap consistently with phase A.
        body.instruction(&Instruction::I32Const(0));
        body.instruction(&Instruction::LocalSet(src_idx_local));
        body.instruction(&Instruction::I32Const(0));
        body.instruction(&Instruction::LocalSet(dst_idx_local));

        body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::LocalGet(src_idx_local));
        body.instruction(&Instruction::LocalGet(len_local));
        body.instruction(&Instruction::I32GeU);
        body.instruction(&Instruction::BrIf(1));
        emit_utf16_decode_codepoint(
            body,
            src_mem16,
            ptr_local,
            src_idx_local,
            len_local,
            cu_local,
            cp_local,
            cu2_local,
        );
        emit_utf16_encode_codepoint(body, dst_mem16, out_ptr_local, dst_idx_local, cp_local);
        body.instruction(&Instruction::Br(0));
        body.instruction(&Instruction::End); // loop
        body.instruction(&Instruction::End); // block

        // ptr → out_ptr; len → code_units | UTF16_TAG (tag set).
        body.instruction(&Instruction::LocalGet(out_ptr_local));
        body.instruction(&Instruction::LocalSet(ptr_local));
        body.instruction(&Instruction::LocalGet(dst_idx_local));
        body.instruction(&Instruction::I32Const(UTF16_TAG));
        body.instruction(&Instruction::I32Or);
        body.instruction(&Instruction::LocalSet(len_local));
    }
    body.instruction(&Instruction::Else);
    {
        // Latin-1 representation (tag clear): every cp ≤ 0xFF → one byte.
        body.instruction(&Instruction::I32Const(0));
        body.instruction(&Instruction::LocalSet(src_idx_local));
        body.instruction(&Instruction::I32Const(0));
        body.instruction(&Instruction::LocalSet(dst_idx_local));

        body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::LocalGet(src_idx_local));
        body.instruction(&Instruction::LocalGet(len_local));
        body.instruction(&Instruction::I32GeU);
        body.instruction(&Instruction::BrIf(1));
        emit_utf16_decode_codepoint(
            body,
            src_mem16,
            ptr_local,
            src_idx_local,
            len_local,
            cu_local,
            cp_local,
            cu2_local,
        );
        // out[dst_idx] = cp (one Latin-1 byte); dst_idx += 1.
        body.instruction(&Instruction::LocalGet(out_ptr_local));
        body.instruction(&Instruction::LocalGet(dst_idx_local));
        body.instruction(&Instruction::I32Add);
        body.instruction(&Instruction::LocalGet(cp_local));
        body.instruction(&Instruction::I32Store8(dst_mem8));
        body.instruction(&Instruction::LocalGet(dst_idx_local));
        body.instruction(&Instruction::I32Const(1));
        body.instruction(&Instruction::I32Add);
        body.instruction(&Instruction::LocalSet(dst_idx_local));
        body.instruction(&Instruction::Br(0));
        body.instruction(&Instruction::End); // loop
        body.instruction(&Instruction::End); // block

        // ptr → out_ptr; len → char/code-point count (tag clear).
        body.instruction(&Instruction::LocalGet(out_ptr_local));
        body.instruction(&Instruction::LocalSet(ptr_local));
        body.instruction(&Instruction::LocalGet(dst_idx_local));
        body.instruction(&Instruction::LocalSet(len_local));
    }
    body.instruction(&Instruction::End); // if/else
}

/// Build a self-contained two-memory wasm module that exercises the EXACT
/// async-path UTF-8 → UTF-16 param transcode emitter
/// ([`emit_utf8_to_utf16_transcode_param`]) under a real engine, for the
/// #272 inc-1 runtime-differential oracle.
///
/// The async fuse+run harness cannot express a string-param async-lift callee
/// runnable under bare wasmtime (async-lift execution is deferred to a real
/// async runtime / kiln; the wat crate does not even parse `canon lift async`
/// — see `p3_async_lowering.rs`). This builder instead drives the production
/// transcode emitter directly: it places the caller's UTF-8 bytes in memory 0
/// ("caller memory"), transcodes them into a freshly bump-allocated buffer in
/// memory 1 ("callee memory"), and sums the resulting UTF-16 code units the
/// way a UTF-16-lifting callee would read them. A raw byte-copy (the pre-inc-1
/// behaviour) cannot produce the correct code-unit sum, so the oracle proves
/// transcoding rather than copying.
///
/// Module shape (exercises the real emitter, MemArgs distinct per memory):
/// * memory 0 (caller): the UTF-8 source bytes, written by the host before the
///   call.
/// * memory 1 (callee): the bump-allocated UTF-16 output.
/// * func 0 `cabi_realloc(old,oldsz,align,newsz) -> i32`: a 2-byte-aligned bump
///   allocator over a mutable global cursor in memory 1.
/// * func 1 `transcode_and_sum(src_ptr, src_len) -> i32` (exported): copies the
///   args into the `(ptr, len)` locals, runs the transcode (which reallocs in
///   memory 1 and rewrites the locals to `(out_ptr, code_unit_count)`), then
///   sums `mem1.u16[out_ptr + 2*i]` for `i in 0..code_unit_count`.
///
/// Exposed `#[doc(hidden)] pub` purely so the `async_cross_encoding` runtime
/// test (a separate integration crate, where `wasmtime` is available) can
/// instantiate it; it is not part of the supported API.
#[doc(hidden)]
pub fn build_utf8_to_utf16_transcode_test_module() -> Vec<u8> {
    use wasm_encoder::{
        CodeSection, ConstExpr, ExportKind, ExportSection, FunctionSection, GlobalSection,
        GlobalType, MemArg, MemorySection, MemoryType, Module, TypeSection, ValType,
    };

    let mut types = TypeSection::new();
    // type 0: cabi_realloc (i32,i32,i32,i32) -> i32
    types.ty().function(
        [ValType::I32, ValType::I32, ValType::I32, ValType::I32],
        [ValType::I32],
    );
    // type 1: transcode_and_sum (i32 src_ptr, i32 src_len) -> i32
    types
        .ty()
        .function([ValType::I32, ValType::I32], [ValType::I32]);

    let mut functions = FunctionSection::new();
    functions.function(0); // func 0: cabi_realloc
    functions.function(1); // func 1: transcode_and_sum

    // memory 0 = caller (UTF-8 src), memory 1 = callee (UTF-16 out).
    let mut memory = MemorySection::new();
    for _ in 0..2 {
        memory.memory(MemoryType {
            minimum: 1,
            maximum: None,
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
    }

    // global 0: bump cursor for the memory-1 allocator (start at 16).
    let mut globals = GlobalSection::new();
    globals.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const(16),
    );

    let mut exports = ExportSection::new();
    exports.export("transcode_and_sum", ExportKind::Func, 1);
    exports.export("caller_memory", ExportKind::Memory, 0);
    exports.export("callee_memory", ExportKind::Memory, 1);

    let mut code = CodeSection::new();

    // func 0: cabi_realloc — bump allocator over global 0, aligned to `align`.
    // params: 0=old_ptr, 1=old_size, 2=align, 3=new_size. local 4 = result.
    {
        let mut f = Function::new([(1, ValType::I32)]);
        // ptr = (cursor + align - 1) & ~(align - 1)
        f.instruction(&Instruction::GlobalGet(0));
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::I32Const(-1));
        f.instruction(&Instruction::I32Xor);
        f.instruction(&Instruction::I32And);
        f.instruction(&Instruction::LocalSet(4));
        // cursor = ptr + new_size
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::LocalGet(3));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::GlobalSet(0));
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::End);
        code.function(&f);
    }

    // func 1: transcode_and_sum(src_ptr, src_len) -> i32
    // Locals: 0=ptr (in/out), 1=len (in/out), then the transcode scratch:
    //   2=out_ptr, 3=src_idx, 4=dst_idx/out_count, 5=cp, 6=byte, 7=cont,
    // plus 8=sum, 9=i for the summing loop.
    {
        let src_mem8 = MemArg {
            offset: 0,
            align: 0,
            target: wasm_encoder::MemArgTarget::Memory(0),
            ordering: None,
        };
        let dst_mem16 = MemArg {
            offset: 0,
            align: 1,
            target: wasm_encoder::MemArgTarget::Memory(1),
            ordering: None,
        };
        let mut f = Function::new([(8, ValType::I32)]);
        emit_utf8_to_utf16_transcode_param(
            &mut f, 0, // realloc func
            src_mem8, dst_mem16, 0, // ptr_local (src_ptr param, rewritten to out_ptr)
            1, // len_local (src_len param, rewritten to code-unit count)
            2, // out_ptr_local
            3, // src_idx
            4, // dst_idx / out code-unit count
            5, // cp
            6, // byte
            7, // cont
        );
        // sum = 0; i = 0
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::LocalSet(8));
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::LocalSet(9));
        f.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        f.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
        // if i >= len (now the code-unit count): break
        f.instruction(&Instruction::LocalGet(9));
        f.instruction(&Instruction::LocalGet(1));
        f.instruction(&Instruction::I32GeU);
        f.instruction(&Instruction::BrIf(1));
        // sum += mem1.u16[ptr + i*2]
        f.instruction(&Instruction::LocalGet(0));
        f.instruction(&Instruction::LocalGet(9));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Shl);
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::I32Load16U(dst_mem16));
        f.instruction(&Instruction::LocalGet(8));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::LocalSet(8));
        // i += 1
        f.instruction(&Instruction::LocalGet(9));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::LocalSet(9));
        f.instruction(&Instruction::Br(0));
        f.instruction(&Instruction::End); // loop
        f.instruction(&Instruction::End); // block
        f.instruction(&Instruction::LocalGet(8));
        f.instruction(&Instruction::End);
        code.function(&f);
    }

    let mut module = Module::new();
    module
        .section(&types)
        .section(&functions)
        .section(&memory)
        .section(&globals)
        .section(&exports)
        .section(&code);
    module.finish()
}

/// Build a self-contained two-memory wasm module that exercises the EXACT
/// async-path UTF-16 → UTF-8 param transcode emitter
/// ([`emit_utf16_to_utf8_transcode_param`]) under a real engine, for the
/// #272 inc-2 runtime-differential oracle. The mirror of
/// [`build_utf8_to_utf16_transcode_test_module`] in the reverse direction.
///
/// Module shape (exercises the real emitter, MemArgs distinct per memory):
/// * memory 0 (caller): the UTF-16 source code units (little-endian), written
///   by the host before the call.
/// * memory 1 (callee): the bump-allocated UTF-8 output.
/// * func 0 `cabi_realloc(old,oldsz,align,newsz) -> i32`: a 1-byte-aligned bump
///   allocator over a mutable global cursor in memory 1.
/// * func 1 `transcode_and_sum(src_ptr, src_units) -> i32` (exported): copies
///   the args into the `(ptr, len)` locals, runs the transcode (which reallocs
///   in memory 1 and rewrites the locals to `(out_ptr, byte_count)`), then sums
///   `mem1.u8[out_ptr + i]` for `i in 0..byte_count`. A raw byte-copy (the
///   pre-inc-2 behaviour) cannot produce the correct UTF-8 byte sum, so the
///   oracle proves transcoding rather than copying.
///
/// Exposed `#[doc(hidden)] pub` purely so the `async_cross_encoding` runtime
/// test can instantiate it; it is not part of the supported API.
#[doc(hidden)]
pub fn build_utf16_to_utf8_transcode_test_module() -> Vec<u8> {
    use wasm_encoder::{
        CodeSection, ConstExpr, ExportKind, ExportSection, FunctionSection, GlobalSection,
        GlobalType, MemArg, MemorySection, MemoryType, Module, TypeSection, ValType,
    };

    let mut types = TypeSection::new();
    // type 0: cabi_realloc (i32,i32,i32,i32) -> i32
    types.ty().function(
        [ValType::I32, ValType::I32, ValType::I32, ValType::I32],
        [ValType::I32],
    );
    // type 1: transcode_and_sum (i32 src_ptr, i32 src_units) -> i32
    types
        .ty()
        .function([ValType::I32, ValType::I32], [ValType::I32]);

    let mut functions = FunctionSection::new();
    functions.function(0); // func 0: cabi_realloc
    functions.function(1); // func 1: transcode_and_sum

    // memory 0 = caller (UTF-16 src), memory 1 = callee (UTF-8 out).
    let mut memory = MemorySection::new();
    for _ in 0..2 {
        memory.memory(MemoryType {
            minimum: 1,
            maximum: None,
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
    }

    // global 0: bump cursor for the memory-1 allocator (start at 16).
    let mut globals = GlobalSection::new();
    globals.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const(16),
    );

    let mut exports = ExportSection::new();
    exports.export("transcode_and_sum", ExportKind::Func, 1);
    exports.export("caller_memory", ExportKind::Memory, 0);
    exports.export("callee_memory", ExportKind::Memory, 1);

    let mut code = CodeSection::new();

    // func 0: cabi_realloc — bump allocator over global 0, aligned to `align`.
    // params: 0=old_ptr, 1=old_size, 2=align, 3=new_size. local 4 = result.
    {
        let mut f = Function::new([(1, ValType::I32)]);
        // ptr = (cursor + align - 1) & ~(align - 1)
        f.instruction(&Instruction::GlobalGet(0));
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::I32Const(-1));
        f.instruction(&Instruction::I32Xor);
        f.instruction(&Instruction::I32And);
        f.instruction(&Instruction::LocalSet(4));
        // cursor = ptr + new_size
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::LocalGet(3));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::GlobalSet(0));
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::End);
        code.function(&f);
    }

    // func 1: transcode_and_sum(src_ptr, src_units) -> i32
    // Locals: 0=ptr (in/out), 1=len (in/out), then the transcode scratch:
    //   2=out_ptr, 3=src_idx, 4=dst_idx/out_bytes, 5=cp, 6=cu, 7=cu2,
    // plus 8=sum, 9=i for the summing loop.
    {
        let src_mem16 = MemArg {
            offset: 0,
            align: 1,
            target: wasm_encoder::MemArgTarget::Memory(0),
            ordering: None,
        };
        let dst_mem8 = MemArg {
            offset: 0,
            align: 0,
            target: wasm_encoder::MemArgTarget::Memory(1),
            ordering: None,
        };
        let mut f = Function::new([(8, ValType::I32)]);
        emit_utf16_to_utf8_transcode_param(
            &mut f, 0, // realloc func
            1, // realloc align (utf-8: 1)
            src_mem16, dst_mem8, 0, // ptr_local (src_ptr param, rewritten to out_ptr)
            1, // len_local (src code-unit count, rewritten to byte count)
            2, // out_ptr_local
            3, // src_idx
            4, // dst_idx / out byte count
            5, // cp
            6, // cu
            7, // cu2
        );
        // sum = 0; i = 0
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::LocalSet(8));
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::LocalSet(9));
        f.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        f.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
        // if i >= len (now the byte count): break
        f.instruction(&Instruction::LocalGet(9));
        f.instruction(&Instruction::LocalGet(1));
        f.instruction(&Instruction::I32GeU);
        f.instruction(&Instruction::BrIf(1));
        // sum += mem1.u8[ptr + i]
        f.instruction(&Instruction::LocalGet(0));
        f.instruction(&Instruction::LocalGet(9));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::I32Load8U(dst_mem8));
        f.instruction(&Instruction::LocalGet(8));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::LocalSet(8));
        // i += 1
        f.instruction(&Instruction::LocalGet(9));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::LocalSet(9));
        f.instruction(&Instruction::Br(0));
        f.instruction(&Instruction::End); // loop
        f.instruction(&Instruction::End); // block
        f.instruction(&Instruction::LocalGet(8));
        f.instruction(&Instruction::End);
        code.function(&f);
    }

    let mut module = Module::new();
    module
        .section(&types)
        .section(&functions)
        .section(&memory)
        .section(&globals)
        .section(&exports)
        .section(&code);
    module.finish()
}

/// Build a self-contained two-memory wasm module that exercises the EXACT
/// async-path `latin1+utf16` (CompactUTF16) → UTF-16 param transcode emitter
/// ([`emit_latin1_to_utf16_transcode_param`]) under a real engine, for the
/// #272 inc-4a runtime-differential oracle.
///
/// Mirrors [`build_utf8_to_utf16_transcode_test_module`]: the host writes the
/// CALLER bytes (Latin-1 bytes for a tag-clear string, or UTF-16 LE bytes for a
/// tag-set string) into memory 0, the exported `transcode_and_sum(src_ptr,
/// tagged_len)` runs the production transcode into a `cabi_realloc`'d UTF-16
/// buffer in memory 1, then sums the resulting code units. The host passes the
/// length with [`UTF16_TAG`] already set/clear to select the source
/// interpretation, exactly as a `latin1+utf16` caller's lowered length operand
/// carries the tag.
///
/// `#[doc(hidden)] pub` purely so the `async_cross_encoding` runtime test can
/// instantiate it; not a supported API.
#[doc(hidden)]
pub fn build_latin1_to_utf16_transcode_test_module() -> Vec<u8> {
    use wasm_encoder::{
        CodeSection, ConstExpr, ExportKind, ExportSection, FunctionSection, GlobalSection,
        GlobalType, MemArg, MemorySection, MemoryType, Module, TypeSection, ValType,
    };

    let mut types = TypeSection::new();
    types.ty().function(
        [ValType::I32, ValType::I32, ValType::I32, ValType::I32],
        [ValType::I32],
    );
    types
        .ty()
        .function([ValType::I32, ValType::I32], [ValType::I32]);

    let mut functions = FunctionSection::new();
    functions.function(0); // func 0: cabi_realloc
    functions.function(1); // func 1: transcode_and_sum

    let mut memory = MemorySection::new();
    for _ in 0..2 {
        memory.memory(MemoryType {
            minimum: 1,
            maximum: None,
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
    }

    let mut globals = GlobalSection::new();
    globals.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const(16),
    );

    let mut exports = ExportSection::new();
    exports.export("transcode_and_sum", ExportKind::Func, 1);
    exports.export("caller_memory", ExportKind::Memory, 0);
    exports.export("callee_memory", ExportKind::Memory, 1);

    let mut code = CodeSection::new();

    // func 0: cabi_realloc — bump allocator over global 0, aligned to `align`.
    {
        let mut f = Function::new([(1, ValType::I32)]);
        f.instruction(&Instruction::GlobalGet(0));
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::I32Const(-1));
        f.instruction(&Instruction::I32Xor);
        f.instruction(&Instruction::I32And);
        f.instruction(&Instruction::LocalSet(4));
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::LocalGet(3));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::GlobalSet(0));
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::End);
        code.function(&f);
    }

    // func 1: transcode_and_sum(src_ptr, tagged_len) -> i32
    // Locals: 0=ptr (in/out), 1=len (in/out, tagged on entry), then the
    // transcode scratch: 2=out_ptr, 3=tag, 4=idx, 5=count, 6=unit,
    // plus 7=sum, 8=i for the summing loop.
    {
        let src_mem8 = MemArg {
            offset: 0,
            align: 0,
            target: wasm_encoder::MemArgTarget::Memory(0),
            ordering: None,
        };
        let src_mem16 = MemArg {
            offset: 0,
            align: 1,
            target: wasm_encoder::MemArgTarget::Memory(0),
            ordering: None,
        };
        let dst_mem16 = MemArg {
            offset: 0,
            align: 1,
            target: wasm_encoder::MemArgTarget::Memory(1),
            ordering: None,
        };
        let mut f = Function::new([(7, ValType::I32)]);
        emit_latin1_to_utf16_transcode_param(
            &mut f, 0, // realloc func
            src_mem8, src_mem16, dst_mem16, 0, // ptr_local
            1, // len_local (tagged on entry, rewritten to code-unit count)
            2, // out_ptr_local
            3, // tag
            4, // idx
            5, // count
            6, // unit
        );
        // sum = 0; i = 0
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::LocalSet(7));
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::LocalSet(8));
        f.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        f.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
        // if i >= len (now the code-unit count): break
        f.instruction(&Instruction::LocalGet(8));
        f.instruction(&Instruction::LocalGet(1));
        f.instruction(&Instruction::I32GeU);
        f.instruction(&Instruction::BrIf(1));
        // sum += mem1.u16[ptr + i*2]
        f.instruction(&Instruction::LocalGet(0));
        f.instruction(&Instruction::LocalGet(8));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Shl);
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::I32Load16U(dst_mem16));
        f.instruction(&Instruction::LocalGet(7));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::LocalSet(7));
        // i += 1
        f.instruction(&Instruction::LocalGet(8));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::LocalSet(8));
        f.instruction(&Instruction::Br(0));
        f.instruction(&Instruction::End); // loop
        f.instruction(&Instruction::End); // block
        f.instruction(&Instruction::LocalGet(7));
        f.instruction(&Instruction::End);
        code.function(&f);
    }

    let mut module = Module::new();
    module
        .section(&types)
        .section(&functions)
        .section(&memory)
        .section(&globals)
        .section(&exports)
        .section(&code);
    module.finish()
}

/// Build a self-contained two-memory wasm module that exercises the EXACT
/// async-path `latin1+utf16` (CompactUTF16) → UTF-8 param transcode emitter
/// ([`emit_latin1_to_utf8_transcode_param`]) under a real engine, for the
/// #272 inc-4a runtime-differential oracle.
///
/// Mirrors [`build_utf16_to_utf8_transcode_test_module`]: the host writes the
/// CALLER bytes (Latin-1 bytes for tag-clear, or UTF-16 LE bytes for tag-set)
/// into memory 0, the exported `transcode_and_sum(src_ptr, tagged_len)` runs
/// the production transcode into a `cabi_realloc`'d UTF-8 buffer in memory 1,
/// then sums the resulting UTF-8 bytes. The host passes the tagged length to
/// select the source interpretation.
///
/// `#[doc(hidden)] pub` purely so the `async_cross_encoding` runtime test can
/// instantiate it; not a supported API.
#[doc(hidden)]
pub fn build_latin1_to_utf8_transcode_test_module() -> Vec<u8> {
    use wasm_encoder::{
        CodeSection, ConstExpr, ExportKind, ExportSection, FunctionSection, GlobalSection,
        GlobalType, MemArg, MemorySection, MemoryType, Module, TypeSection, ValType,
    };

    let mut types = TypeSection::new();
    types.ty().function(
        [ValType::I32, ValType::I32, ValType::I32, ValType::I32],
        [ValType::I32],
    );
    types
        .ty()
        .function([ValType::I32, ValType::I32], [ValType::I32]);

    let mut functions = FunctionSection::new();
    functions.function(0); // func 0: cabi_realloc
    functions.function(1); // func 1: transcode_and_sum

    let mut memory = MemorySection::new();
    for _ in 0..2 {
        memory.memory(MemoryType {
            minimum: 1,
            maximum: None,
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
    }

    let mut globals = GlobalSection::new();
    globals.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const(16),
    );

    let mut exports = ExportSection::new();
    exports.export("transcode_and_sum", ExportKind::Func, 1);
    exports.export("caller_memory", ExportKind::Memory, 0);
    exports.export("callee_memory", ExportKind::Memory, 1);

    let mut code = CodeSection::new();

    // func 0: cabi_realloc — bump allocator over global 0, aligned to `align`.
    {
        let mut f = Function::new([(1, ValType::I32)]);
        f.instruction(&Instruction::GlobalGet(0));
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::I32Const(-1));
        f.instruction(&Instruction::I32Xor);
        f.instruction(&Instruction::I32And);
        f.instruction(&Instruction::LocalSet(4));
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::LocalGet(3));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::GlobalSet(0));
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::End);
        code.function(&f);
    }

    // func 1: transcode_and_sum(src_ptr, tagged_len) -> i32
    // Locals: 0=ptr (in/out), 1=len (in/out, tagged on entry), then the
    // transcode scratch: 2=out_ptr, 3=tag, 4=src_idx, 5=dst_idx/out_bytes,
    // 6=cp, 7=cu, 8=cu2, plus 9=sum, 10=i for the summing loop.
    {
        let src_mem8 = MemArg {
            offset: 0,
            align: 0,
            target: wasm_encoder::MemArgTarget::Memory(0),
            ordering: None,
        };
        let src_mem16 = MemArg {
            offset: 0,
            align: 1,
            target: wasm_encoder::MemArgTarget::Memory(0),
            ordering: None,
        };
        let dst_mem8 = MemArg {
            offset: 0,
            align: 0,
            target: wasm_encoder::MemArgTarget::Memory(1),
            ordering: None,
        };
        let mut f = Function::new([(9, ValType::I32)]);
        emit_latin1_to_utf8_transcode_param(
            &mut f, 0, // realloc func
            1, // realloc align (utf-8: 1)
            src_mem8, src_mem16, dst_mem8, 0, // ptr_local
            1, // len_local (tagged on entry, rewritten to byte count)
            2, // out_ptr_local
            3, // tag
            4, // src_idx
            5, // dst_idx / out byte count
            6, // cp
            7, // cu
            8, // cu2
        );
        // sum = 0; i = 0
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::LocalSet(9));
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::LocalSet(10));
        f.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        f.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
        // if i >= len (now the byte count): break
        f.instruction(&Instruction::LocalGet(10));
        f.instruction(&Instruction::LocalGet(1));
        f.instruction(&Instruction::I32GeU);
        f.instruction(&Instruction::BrIf(1));
        // sum += mem1.u8[ptr + i]
        f.instruction(&Instruction::LocalGet(0));
        f.instruction(&Instruction::LocalGet(10));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::I32Load8U(dst_mem8));
        f.instruction(&Instruction::LocalGet(9));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::LocalSet(9));
        // i += 1
        f.instruction(&Instruction::LocalGet(10));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::LocalSet(10));
        f.instruction(&Instruction::Br(0));
        f.instruction(&Instruction::End); // loop
        f.instruction(&Instruction::End); // block
        f.instruction(&Instruction::LocalGet(9));
        f.instruction(&Instruction::End);
        code.function(&f);
    }

    let mut module = Module::new();
    module
        .section(&types)
        .section(&functions)
        .section(&memory)
        .section(&globals)
        .section(&exports)
        .section(&code);
    module.finish()
}

/// Build a self-contained two-memory wasm module that exercises the EXACT
/// async-path UTF-8 → `latin1+utf16` (CompactUTF16) param transcode emitter
/// ([`emit_utf8_to_latin1_transcode_param`]) under a real engine, for the
/// #272 inc-4b runtime-differential oracle (the DEST-latin1 / tag-PRODUCING
/// direction).
///
/// Unlike the inc-1/2/4a oracles whose output is a plain (untagged) buffer, the
/// DEST-latin1 output is itself a `latin1+utf16` buffer whose length carries the
/// [`UTF16_TAG`]. So this module exports the TAGGED output length directly
/// (`transcode(src_ptr, src_byte_len) -> tagged_len`) and stashes the output
/// pointer in global 1, letting the host inspect BOTH the tag bit and the raw
/// output bytes in callee memory 1. The host writes UTF-8 source bytes into
/// memory 0 and passes the UNTAGGED byte length (a UTF-8 source length is never
/// tagged). A raw copy could not produce the correct tagged length + Latin-1 /
/// UTF-16 output bytes, so a pass proves two-phase transcoding.
///
/// `#[doc(hidden)] pub` purely so the `async_cross_encoding` runtime test can
/// instantiate it; not a supported API.
#[doc(hidden)]
pub fn build_utf8_to_latin1_transcode_test_module() -> Vec<u8> {
    build_x_to_latin1_transcode_test_module(false)
}

/// Build a self-contained two-memory wasm module that exercises the EXACT
/// async-path UTF-16 → `latin1+utf16` (CompactUTF16) param transcode emitter
/// ([`emit_utf16_to_latin1_transcode_param`]) under a real engine, for the
/// #272 inc-4b runtime-differential oracle. The UTF-16-source mirror of
/// [`build_utf8_to_latin1_transcode_test_module`]; the host writes UTF-16 LE
/// source code units into memory 0 and passes the UNTAGGED code-unit count.
///
/// `#[doc(hidden)] pub` purely so the `async_cross_encoding` runtime test can
/// instantiate it; not a supported API.
#[doc(hidden)]
pub fn build_utf16_to_latin1_transcode_test_module() -> Vec<u8> {
    build_x_to_latin1_transcode_test_module(true)
}

/// Shared builder for the two inc-4b DEST-latin1 oracle modules. `utf16_source`
/// selects the UTF-16-source emitter (vs the UTF-8-source one); both produce a
/// `latin1+utf16` output buffer in memory 1, return the TAGGED output length,
/// and stash the output pointer in global 1.
fn build_x_to_latin1_transcode_test_module(utf16_source: bool) -> Vec<u8> {
    use wasm_encoder::{
        CodeSection, ConstExpr, ExportKind, ExportSection, FunctionSection, GlobalSection,
        GlobalType, MemArg, MemorySection, MemoryType, Module, TypeSection, ValType,
    };

    let mut types = TypeSection::new();
    // type 0: cabi_realloc (i32,i32,i32,i32) -> i32
    types.ty().function(
        [ValType::I32, ValType::I32, ValType::I32, ValType::I32],
        [ValType::I32],
    );
    // type 1: transcode (i32 src_ptr, i32 src_count) -> i32 tagged_len
    types
        .ty()
        .function([ValType::I32, ValType::I32], [ValType::I32]);

    let mut functions = FunctionSection::new();
    functions.function(0); // func 0: cabi_realloc
    functions.function(1); // func 1: transcode

    let mut memory = MemorySection::new();
    for _ in 0..2 {
        memory.memory(MemoryType {
            minimum: 1,
            maximum: None,
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
    }

    // global 0: bump cursor for the memory-1 allocator (start at 16).
    // global 1: out_ptr the host reads back to inspect the output buffer.
    let mut globals = GlobalSection::new();
    globals.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const(16),
    );
    globals.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const(0),
    );

    let mut exports = ExportSection::new();
    exports.export("transcode", ExportKind::Func, 1);
    exports.export("caller_memory", ExportKind::Memory, 0);
    exports.export("callee_memory", ExportKind::Memory, 1);
    exports.export("out_ptr", ExportKind::Global, 1);

    let mut code = CodeSection::new();

    // func 0: cabi_realloc — bump allocator over global 0, aligned to `align`.
    {
        let mut f = Function::new([(1, ValType::I32)]);
        f.instruction(&Instruction::GlobalGet(0));
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::I32Const(-1));
        f.instruction(&Instruction::I32Xor);
        f.instruction(&Instruction::I32And);
        f.instruction(&Instruction::LocalSet(4));
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::LocalGet(3));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::GlobalSet(0));
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::End);
        code.function(&f);
    }

    // func 1: transcode(src_ptr, src_count) -> tagged_len
    // Locals: 0=ptr (in/out), 1=len (in/out — untagged src count on entry,
    // tagged output length on return), then the transcode scratch:
    //   2=out_ptr, 3=flag, 4=src_idx, 5=dst_idx, 6=a, 7=b, 8=c.
    // (a/b/c map to byte/cp/cont for the UTF-8 source, or cu/cp/cu2 for the
    // UTF-16 source — both two-phase loops use 6 scratch at base 3.)
    {
        let src_mem8 = MemArg {
            offset: 0,
            align: 0,
            target: wasm_encoder::MemArgTarget::Memory(0),
            ordering: None,
        };
        let src_mem16 = MemArg {
            offset: 0,
            align: 1,
            target: wasm_encoder::MemArgTarget::Memory(0),
            ordering: None,
        };
        let dst_mem8 = MemArg {
            offset: 0,
            align: 0,
            target: wasm_encoder::MemArgTarget::Memory(1),
            ordering: None,
        };
        let dst_mem16 = MemArg {
            offset: 0,
            align: 1,
            target: wasm_encoder::MemArgTarget::Memory(1),
            ordering: None,
        };
        let mut f = Function::new([(7, ValType::I32)]);
        if utf16_source {
            emit_utf16_to_latin1_transcode_param(
                &mut f, 0, // realloc func
                2, // realloc align (latin1+utf16: 2)
                src_mem16, dst_mem8, dst_mem16, 0, // ptr_local
                1, // len_local (untagged code-unit count → tagged output length)
                2, // out_ptr_local
                3, // flag
                4, // src_idx
                5, // dst_idx
                6, // cu
                7, // cp
                8, // cu2
            );
        } else {
            emit_utf8_to_latin1_transcode_param(
                &mut f, 0, // realloc func
                2, // realloc align (latin1+utf16: 2)
                src_mem8, dst_mem8, dst_mem16, 0, // ptr_local
                1, // len_local (untagged byte count → tagged output length)
                2, // out_ptr_local
                3, // flag
                4, // src_idx
                5, // dst_idx
                6, // byte
                7, // cp
                8, // cont
            );
        }
        // out_ptr global = ptr (rewritten to the callee output buffer); return
        // the tagged output length the emitter wrote to local 1.
        f.instruction(&Instruction::LocalGet(0));
        f.instruction(&Instruction::GlobalSet(1));
        f.instruction(&Instruction::LocalGet(1));
        f.instruction(&Instruction::End);
        code.function(&f);
    }

    let mut module = Module::new();
    module
        .section(&types)
        .section(&functions)
        .section(&memory)
        .section(&globals)
        .section(&exports)
        .section(&code);
    module.finish()
}

/// Build a self-contained two-memory wasm module that exercises the EXACT
/// async-path NESTED-result inner copy emitter
/// ([`emit_patch_nested_indirections`]) for a `list<string>` RESULT crossing
/// memory in the callee=Utf8 → caller=Utf16 direction, for the #272 inc-5a
/// runtime-differential oracle.
///
/// This is the RESULT direction (callee PRODUCES, caller READS): SRC = callee
/// memory 1 (where the async-lift callee wrote the UTF-8 inner strings + the
/// outer list of `(ptr, len)` records), DST = caller memory 0 (where the caller
/// reads UTF-16). The host pre-writes BOTH memories to simulate the post-outer-
/// bulk-copy state:
/// * callee memory 1: inner UTF-8 strings, and the outer list of 8-byte
///   `(inner_ptr, inner_len)` records pointing at them.
/// * caller memory 0: a verbatim copy of the outer records (the stale callee
///   ptrs + byte-lengths the outer `memory.copy` produced).
///
/// The exported `patch_and_sum(outer_caller, outer_callee, count) -> i32` runs
/// the production [`emit_patch_nested_indirections`] (UTF-8 → UTF-16), which for
/// EACH record transcodes the inner string into a freshly `cabi_realloc`'d
/// caller-memory buffer, rewrites the caller-side inner `(ptr, len)` header to
/// `(out_ptr, out_code_unit_count)`, then SUMS the UTF-16 code units of every
/// inner string by re-reading the PATCHED `(ptr, len)` headers from caller
/// memory. A raw byte-copy (the pre-inc-5a behaviour) would leave UTF-8 bytes
/// the summing loop reads as 16-bit units (a different sum) AND leave the inner
/// len as the UTF-8 byte count — so a passing assertion proves real transcoding
/// AND the NEW header-len rewrite, not a copy.
///
/// `#[doc(hidden)] pub` purely so the `async_cross_encoding` runtime test can
/// instantiate it; not a supported API.
#[doc(hidden)]
pub fn build_nested_list_string_utf8_to_utf16_result_test_module() -> Vec<u8> {
    use crate::parser::ComponentValType;
    // Element type of the outer `list<string>` is `string` (is_string == true).
    build_nested_list_result_test_module(ComponentValType::String, true)
}

/// Build the negative-side oracle: the SAME nested-result emitter, but for a
/// `list<list<u8>>` RESULT in the callee=Utf8 → caller=Utf16 direction. A nested
/// `list<u8>` (`is_string == false` from [`collect_indirections`]) is arbitrary
/// binary; it MUST be RAW-COPIED, never transcoded — transcoding it as UTF-8
/// would silently corrupt it (the inc-5a blocker). This module proves the inner
/// `list<u8>` bytes are copied VERBATIM (and its len header is unchanged) by
/// summing the inner bytes via the PATCHED `(ptr, len)` header; a (wrong)
/// transcode of a multi-byte UTF-8 sequence would change both the byte content
/// and the length.
///
/// `#[doc(hidden)] pub` purely so the `async_cross_encoding` runtime test can
/// instantiate it; not a supported API.
#[doc(hidden)]
pub fn build_nested_list_u8_result_not_transcoded_test_module() -> Vec<u8> {
    use crate::parser::{ComponentValType, PrimitiveValType};
    // Element type of the outer `list<list<u8>>` is `list<u8>` (is_string ==
    // false) — must be raw-copied, NOT transcoded.
    build_nested_list_result_test_module(
        ComponentValType::List(Box::new(ComponentValType::Primitive(PrimitiveValType::U8))),
        false,
    )
}

/// Build a two-memory wasm module that exercises the production
/// [`emit_patch_nested_indirections`] emitter for a `list<string>` RESULT in an
/// ARBITRARY result direction (`callee_enc → caller_enc`), for the #272 inc-5b
/// runtime-differential oracle covering the five non-utf8→utf16 directions.
///
/// Unlike the inc-5a `patch_and_sum` builder, this one does NOT sum in wasm
/// (the dest-latin1 tag and the per-direction read width make a wasm sum
/// awkward). It only runs the patcher, then exports `caller_memory` so the host
/// reads back the PATCHED outer `(ptr, len)` records and the transcoded inner
/// buffers and asserts directly in Rust. The exported `patch(outer_caller,
/// outer_callee, count)` runs the production emitter (SRC = callee memory 1,
/// DST = caller memory 0) for the given direction; for dest-latin1 directions
/// the inner len header is rewritten to the TAGGED output length, which the
/// host inspects.
///
/// `#[doc(hidden)] pub` purely so the `async_cross_encoding` runtime test can
/// instantiate it; not a supported API.
#[doc(hidden)]
pub fn build_nested_list_string_result_test_module(
    caller_enc: crate::parser::CanonStringEncoding,
    callee_enc: crate::parser::CanonStringEncoding,
) -> Vec<u8> {
    use crate::parser::ComponentValType;
    use wasm_encoder::{
        CodeSection, ConstExpr, ExportKind, ExportSection, FunctionSection, GlobalSection,
        GlobalType, MemorySection, MemoryType, Module, TypeSection, ValType,
    };

    let callee_compact_utf16 =
        matches!(callee_enc, crate::parser::CanonStringEncoding::CompactUtf16);

    let mut types = TypeSection::new();
    // type 0: cabi_realloc (i32,i32,i32,i32) -> i32
    types.ty().function(
        [ValType::I32, ValType::I32, ValType::I32, ValType::I32],
        [ValType::I32],
    );
    // type 1: patch (i32 outer_caller, i32 outer_callee, i32 count) -> ()
    types
        .ty()
        .function([ValType::I32, ValType::I32, ValType::I32], []);

    let mut functions = FunctionSection::new();
    functions.function(0); // func 0: cabi_realloc (allocates in CALLER memory 0)
    functions.function(1); // func 1: patch

    let mut memory = MemorySection::new();
    for _ in 0..2 {
        memory.memory(MemoryType {
            minimum: 1,
            maximum: None,
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
    }

    let mut globals = GlobalSection::new();
    globals.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const(1024),
    );

    let mut exports = ExportSection::new();
    exports.export("patch", ExportKind::Func, 1);
    exports.export("caller_memory", ExportKind::Memory, 0);
    exports.export("callee_memory", ExportKind::Memory, 1);

    let mut code = CodeSection::new();

    // func 0: cabi_realloc — bump allocator over global 0 in CALLER memory 0
    // (identical to the inc-5a builder's allocator).
    {
        let mut f = Function::new([(1, ValType::I32)]);
        f.instruction(&Instruction::GlobalGet(0));
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::I32Const(-1));
        f.instruction(&Instruction::I32Xor);
        f.instruction(&Instruction::I32And);
        f.instruction(&Instruction::LocalSet(4));
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::LocalGet(3));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::GlobalSet(0));
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::End);
        code.function(&f);
    }

    // func 1: patch(outer_caller, outer_callee, count) -> ()
    //
    // Locals beyond the 3 params: l_first_scratch = 3 ⇒ nested loop 3..=8;
    // l_transcode_base = 9 ⇒ up to 9..=14 (the latin1 dirs use 6 transcode
    // scratch) — DISJOINT (3..=8 vs 9..=14), exactly as the async adapters
    // guarantee. Declare 12 i32 locals (indices 3..=14).
    {
        let elem_ty = ComponentValType::String;
        let mut f = Function::new([(12, ValType::I32)]);
        emit_patch_nested_indirections(
            &mut f,
            &elem_ty,
            0, // l_dst_ptr  (caller outer list)
            1, // l_callee_src (callee outer list)
            2, // l_src_len (count)
            8, // elem_size (one (ptr, len) record)
            3, // l_first_scratch
            0, // realloc_func (allocates in caller memory 0)
            0, // caller_memory
            1, // callee_memory
            callee_compact_utf16,
            Some(caller_enc),
            Some(callee_enc),
            9, // l_transcode_base
        );
        f.instruction(&Instruction::End);
        code.function(&f);
    }

    let mut module = Module::new();
    module
        .section(&types)
        .section(&functions)
        .section(&memory)
        .section(&globals)
        .section(&exports)
        .section(&code);
    module.finish()
}

/// #286 5d — DEPTH-2 nested-result oracle module: drives the production
/// `emit_patch_nested_indirections` over `elem_ty = list<string>` (so the outer
/// result is `list<list<string>>`), exercising the codegen-time recursion.
///
/// Identical to [`build_nested_list_string_result_test_module`] except:
/// `elem_ty = List(String)` (one nesting level deeper), and the local layout is
/// sized for depth-2 — `l_first_scratch = 3` (depth-0 block 3..=8), the depth-1
/// recursion block is 9..=14, and `l_transcode_base = 15` (shared transcode
/// scratch 15..=20, past BOTH loop blocks). 18 i32 locals (indices 3..=20).
/// Exported `patch(outer_caller, outer_callee, count)`; the host lays out the
/// two-level `list<list<string>>` in callee memory and reads back the doubly
/// relocated + transcoded result from caller memory.
pub fn build_nested_list_list_string_result_test_module(
    caller_enc: crate::parser::CanonStringEncoding,
    callee_enc: crate::parser::CanonStringEncoding,
) -> Vec<u8> {
    use crate::parser::ComponentValType;
    use wasm_encoder::{
        CodeSection, ConstExpr, ExportKind, ExportSection, FunctionSection, GlobalSection,
        GlobalType, MemorySection, MemoryType, Module, TypeSection, ValType,
    };

    let callee_compact_utf16 =
        matches!(callee_enc, crate::parser::CanonStringEncoding::CompactUtf16);

    let mut types = TypeSection::new();
    types.ty().function(
        [ValType::I32, ValType::I32, ValType::I32, ValType::I32],
        [ValType::I32],
    );
    types
        .ty()
        .function([ValType::I32, ValType::I32, ValType::I32], []);

    let mut functions = FunctionSection::new();
    functions.function(0);
    functions.function(1);

    let mut memory = MemorySection::new();
    for _ in 0..2 {
        memory.memory(MemoryType {
            minimum: 1,
            maximum: None,
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
    }

    let mut globals = GlobalSection::new();
    globals.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const(2048),
    );

    let mut exports = ExportSection::new();
    exports.export("patch", ExportKind::Func, 1);
    exports.export("caller_memory", ExportKind::Memory, 0);
    exports.export("callee_memory", ExportKind::Memory, 1);

    let mut code = CodeSection::new();

    // func 0: cabi_realloc — bump allocator over global 0 in CALLER memory 0.
    {
        let mut f = Function::new([(1, ValType::I32)]);
        f.instruction(&Instruction::GlobalGet(0));
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::I32Const(-1));
        f.instruction(&Instruction::I32Xor);
        f.instruction(&Instruction::I32And);
        f.instruction(&Instruction::LocalSet(4));
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::LocalGet(3));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::GlobalSet(0));
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::End);
        code.function(&f);
    }

    // func 1: patch(outer_caller, outer_callee, count) -> () for list<list<string>>.
    {
        let elem_ty = ComponentValType::List(Box::new(ComponentValType::String));
        let mut f = Function::new([(18, ValType::I32)]);
        emit_patch_nested_indirections(
            &mut f,
            &elem_ty,
            0, // l_dst_ptr  (caller outer list)
            1, // l_callee_src (callee outer list)
            2, // l_src_len (outer count)
            8, // elem_size (outer element = inner list (ptr, len))
            3, // l_first_scratch (depth-0 block 3..=8; depth-1 recursion 9..=14)
            0, // realloc_func (allocates in caller memory 0)
            0, // caller_memory
            1, // callee_memory
            callee_compact_utf16,
            Some(caller_enc),
            Some(callee_enc),
            15, // l_transcode_base (shared scratch 15..=20, past both loop blocks)
        );
        f.instruction(&Instruction::End);
        code.function(&f);
    }

    let mut module = Module::new();
    module
        .section(&types)
        .section(&functions)
        .section(&memory)
        .section(&globals)
        .section(&exports)
        .section(&code);
    module.finish()
}

/// Shared builder for the two inc-5a nested-result oracle modules.
///
/// `elem_ty` is the OUTER list's element type (`string` or `list<u8>`).
/// `sum_as_u16` selects the summing read width: u16 code units (for the
/// transcoded string case) vs u8 bytes (for the raw-copied `list<u8>` case).
/// Both run the SAME production [`emit_patch_nested_indirections`]; the
/// string-ness gate inside it decides transcode-vs-raw-copy from `elem_ty`.
fn build_nested_list_result_test_module(
    elem_ty: crate::parser::ComponentValType,
    sum_as_u16: bool,
) -> Vec<u8> {
    use wasm_encoder::{
        BlockType, CodeSection, ConstExpr, ExportKind, ExportSection, FunctionSection,
        GlobalSection, GlobalType, MemArg, MemorySection, MemoryType, Module, TypeSection, ValType,
    };

    let mut types = TypeSection::new();
    // type 0: cabi_realloc (i32,i32,i32,i32) -> i32
    types.ty().function(
        [ValType::I32, ValType::I32, ValType::I32, ValType::I32],
        [ValType::I32],
    );
    // type 1: patch_and_sum (i32 outer_caller, i32 outer_callee, i32 count) -> i32
    types
        .ty()
        .function([ValType::I32, ValType::I32, ValType::I32], [ValType::I32]);

    let mut functions = FunctionSection::new();
    functions.function(0); // func 0: cabi_realloc (allocates in CALLER memory 0)
    functions.function(1); // func 1: patch_and_sum

    // memory 0 = caller (UTF-16 / raw-copy DST + realloc arena),
    // memory 1 = callee (UTF-8 inner strings + outer records SRC).
    let mut memory = MemorySection::new();
    for _ in 0..2 {
        memory.memory(MemoryType {
            minimum: 1,
            maximum: None,
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
    }

    // global 0: bump cursor for the CALLER-memory-0 allocator (start high, above
    // the host-written outer records, so realloc never overwrites them).
    let mut globals = GlobalSection::new();
    globals.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const(1024),
    );

    let mut exports = ExportSection::new();
    exports.export("patch_and_sum", ExportKind::Func, 1);
    exports.export("caller_memory", ExportKind::Memory, 0);
    exports.export("callee_memory", ExportKind::Memory, 1);

    let mut code = CodeSection::new();

    // func 0: cabi_realloc — bump allocator over global 0 in CALLER memory 0.
    {
        let mut f = Function::new([(1, ValType::I32)]);
        f.instruction(&Instruction::GlobalGet(0));
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::I32Const(-1));
        f.instruction(&Instruction::I32Xor);
        f.instruction(&Instruction::I32And);
        f.instruction(&Instruction::LocalSet(4));
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::LocalGet(3));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::GlobalSet(0));
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::End);
        code.function(&f);
    }

    // func 1: patch_and_sum(outer_caller, outer_callee, count) -> i32
    //
    // Params: 0=outer_caller (DST outer list, caller mem 0),
    //         1=outer_callee (SRC outer list, callee mem 1),
    //         2=count (element count).
    // Locals beyond params (declared block below):
    //   3..=15 : the 13-local scratch `emit_patch_nested_indirections` consumes
    //            (l_first_scratch = 3 ⇒ nested loop 3..=8; transcode_base = 9 ⇒
    //            9..=13; 14/15 spare) — DISJOINT regions exactly as the async
    //            adapters guarantee (here: 3..=8 nested vs 9..=13 transcode).
    //   16 = sum, 17 = i, 18 = rec (caller record ptr), 19 = inner_ptr,
    //   20 = inner_len, 21 = j.
    {
        // Inner (ptr, len) headers are read back from CALLER memory 0.
        let rec_mem = MemArg {
            offset: 0,
            align: 2,
            target: wasm_encoder::MemArgTarget::Memory(0),
            ordering: None,
        };
        let rec_len_mem = MemArg {
            offset: 4,
            align: 2,
            target: wasm_encoder::MemArgTarget::Memory(0),
            ordering: None,
        };
        // The summed inner buffer lives in caller memory 0 (transcoded UTF-16,
        // or the raw-copied `list<u8>` bytes).
        let inner_u16 = MemArg {
            offset: 0,
            align: 1,
            target: wasm_encoder::MemArgTarget::Memory(0),
            ordering: None,
        };
        let inner_u8 = MemArg {
            offset: 0,
            align: 0,
            target: wasm_encoder::MemArgTarget::Memory(0),
            ordering: None,
        };

        let l_first_scratch = 3u32;
        let l_transcode_base = 9u32;
        let l_sum = 16u32;
        let l_i = 17u32;
        let l_rec = 18u32;
        let l_inner_ptr = 19u32;
        let l_inner_len = 20u32;
        let l_j = 21u32;

        let mut f = Function::new([(19, ValType::I32)]);

        // Run the production nested-indirection patcher: l_dst_ptr = param 0
        // (caller outer list), l_callee_src = param 1 (callee outer list),
        // l_src_len = param 2 (count), elem_size = 8 (one (ptr,len) record),
        // caller_memory = 0, callee_memory = 1, UTF-8 → UTF-16 direction.
        emit_patch_nested_indirections(
            &mut f,
            &elem_ty,
            0, // l_dst_ptr  (caller outer list)
            1, // l_callee_src (callee outer list)
            2, // l_src_len (count)
            8, // elem_size (one (ptr, len) record)
            l_first_scratch,
            0,     // realloc_func (allocates in caller memory 0)
            0,     // caller_memory
            1,     // callee_memory
            false, // callee_compact_utf16
            Some(crate::parser::CanonStringEncoding::Utf16), // caller_encoding
            Some(crate::parser::CanonStringEncoding::Utf8), // callee_encoding
            l_transcode_base,
        );

        // sum = 0; i = 0
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::LocalSet(l_sum));
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::LocalSet(l_i));

        // outer loop over records
        f.instruction(&Instruction::Block(BlockType::Empty));
        f.instruction(&Instruction::Loop(BlockType::Empty));
        f.instruction(&Instruction::LocalGet(l_i));
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32GeU);
        f.instruction(&Instruction::BrIf(1));

        // rec = outer_caller + i * 8
        f.instruction(&Instruction::LocalGet(0));
        f.instruction(&Instruction::LocalGet(l_i));
        f.instruction(&Instruction::I32Const(8));
        f.instruction(&Instruction::I32Mul);
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::LocalSet(l_rec));

        // inner_ptr = caller_mem0.load(rec + 0); inner_len = caller_mem0.load(rec + 4)
        f.instruction(&Instruction::LocalGet(l_rec));
        f.instruction(&Instruction::I32Load(rec_mem));
        f.instruction(&Instruction::LocalSet(l_inner_ptr));
        f.instruction(&Instruction::LocalGet(l_rec));
        f.instruction(&Instruction::I32Load(rec_len_mem));
        f.instruction(&Instruction::LocalSet(l_inner_len));

        // inner loop: j in 0..inner_len, sum the inner units (u16 or u8)
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::LocalSet(l_j));
        f.instruction(&Instruction::Block(BlockType::Empty));
        f.instruction(&Instruction::Loop(BlockType::Empty));
        f.instruction(&Instruction::LocalGet(l_j));
        f.instruction(&Instruction::LocalGet(l_inner_len));
        f.instruction(&Instruction::I32GeU);
        f.instruction(&Instruction::BrIf(1));

        // addr = inner_ptr + j*(2 if u16 else 1)
        f.instruction(&Instruction::LocalGet(l_inner_ptr));
        f.instruction(&Instruction::LocalGet(l_j));
        if sum_as_u16 {
            f.instruction(&Instruction::I32Const(1));
            f.instruction(&Instruction::I32Shl);
        }
        f.instruction(&Instruction::I32Add);
        if sum_as_u16 {
            f.instruction(&Instruction::I32Load16U(inner_u16));
        } else {
            f.instruction(&Instruction::I32Load8U(inner_u8));
        }
        f.instruction(&Instruction::LocalGet(l_sum));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::LocalSet(l_sum));

        // j += 1
        f.instruction(&Instruction::LocalGet(l_j));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::LocalSet(l_j));
        f.instruction(&Instruction::Br(0));
        f.instruction(&Instruction::End); // inner loop
        f.instruction(&Instruction::End); // inner block

        // i += 1
        f.instruction(&Instruction::LocalGet(l_i));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::LocalSet(l_i));
        f.instruction(&Instruction::Br(0));
        f.instruction(&Instruction::End); // outer loop
        f.instruction(&Instruction::End); // outer block

        f.instruction(&Instruction::LocalGet(l_sum));
        f.instruction(&Instruction::End);
        code.function(&f);
    }

    let mut module = Module::new();
    module
        .section(&types)
        .section(&functions)
        .section(&memory)
        .section(&globals)
        .section(&exports)
        .section(&code);
    module.finish()
}

/// Build a self-contained two-memory wasm module that exercises the EXACT
/// async-path NESTED-PARAM inner copy emitter ([`emit_param_nested_indirections`])
/// for a `list<string>` PARAM crossing memory in the caller=Utf8 → callee=Utf16
/// direction, for the #272 inc-5c-a runtime-differential oracle.
///
/// This is the PARAM direction (caller PROVIDES, callee READS): SRC = caller
/// memory 0 (where the caller wrote the UTF-8 inner strings), DST = callee
/// memory 1 (where the callee reads UTF-16, and where the deep-copy/transcode
/// arena lives). The host pre-writes the post-outer-bulk-copy state:
/// * caller memory 0: the inner UTF-8 (or `list<u8>`) source buffers.
/// * callee memory 1: the SHALLOW outer copy of the 8-byte `(inner_ptr,
///   inner_len)` records — `inner_ptr` STILL points into CALLER memory 0 (the
///   bulk copy was shallow; gap #281).
///
/// The exported `patch_and_sum(outer_callee, count) -> i32` runs the production
/// [`emit_param_nested_indirections`] (caller=Utf8 → callee=Utf16), which for
/// EACH record transcodes (string) or deep-copies (`list<u8>`) the inner buffer
/// into a freshly `cabi_realloc`'d CALLEE-memory buffer, rewrites the
/// callee-side inner `(ptr, len)` header, then SUMS the inner units of every
/// inner buffer by re-reading the PATCHED `(ptr, len)` headers from CALLEE
/// memory. For the string case a passing UTF-16 sum proves real transcode +
/// header-len rewrite + re-point into callee memory; for the `list<u8>` case a
/// matching byte-sum proves verbatim deep-copy + re-point (the #281 close), NOT
/// a transcode.
///
/// `#[doc(hidden)] pub` purely so the `async_cross_encoding` runtime test can
/// instantiate it; not a supported API.
#[doc(hidden)]
pub fn build_nested_list_string_utf8_to_utf16_param_test_module() -> Vec<u8> {
    use crate::parser::ComponentValType;
    // Element type of the outer `list<string>` is `string` (is_string == true) —
    // transcoded UTF-8 → UTF-16; the summing reads u16 code units.
    build_nested_list_param_test_module(ComponentValType::String, true)
}

/// Build the #272 inc-5c-a PARAM negative oracle: the SAME nested-param emitter,
/// but for a `list<list<u8>>` PARAM in the caller=Utf8 → callee=Utf16 direction.
/// A nested `list<u8>` (`is_string == false`) is arbitrary binary; it MUST be
/// DEEP-COPIED VERBATIM into callee memory and re-pointed (closing #281), NEVER
/// transcoded. The module sums the inner BYTES via the PATCHED header; a
/// verbatim copy preserves both the bytes and the length.
///
/// `#[doc(hidden)] pub` purely so the `async_cross_encoding` runtime test can
/// instantiate it; not a supported API.
#[doc(hidden)]
pub fn build_nested_list_u8_param_deep_copied_test_module() -> Vec<u8> {
    use crate::parser::{ComponentValType, PrimitiveValType};
    // Element type of the outer `list<list<u8>>` is `list<u8>` (is_string ==
    // false) — deep-copied verbatim, NOT transcoded; the summing reads u8 bytes.
    build_nested_list_param_test_module(
        ComponentValType::List(Box::new(ComponentValType::Primitive(PrimitiveValType::U8))),
        false,
    )
}

/// Build a self-contained two-memory wasm module that exercises the production
/// nested-PARAM emitter ([`emit_param_nested_indirections`]) for a
/// `list<string>` PARAM in an ARBITRARY param direction (`caller_enc →
/// callee_enc`), for the #272 inc-5c-b runtime-differential oracle covering the
/// five non-utf8→utf16 directions — the PARAM mirror of
/// [`build_nested_list_string_result_test_module`].
///
/// PARAM direction (caller PROVIDES, callee READS): SRC = CALLER memory 0 (where
/// the host wrote the inner SOURCE strings), DST = CALLEE memory 1 (where the
/// transcoded buffers + the patched records live, and where `cabi_realloc`
/// allocates). The outer `(ptr, len)` record array lives ONLY in CALLEE memory 1
/// (the post-outer-bulk-copy duplicate); its inner ptrs still point into CALLER
/// memory 0 (the shallow bulk copy — gap #281).
///
/// It does NOT sum in wasm (the dest-latin1 tag + per-direction read width make
/// a wasm sum awkward — same choice as the inc-5b result oracle). It runs the
/// patcher, then exports `callee_memory` so the host reads back the PATCHED inner
/// `(ptr, len)` records + transcoded inner buffers (both in CALLEE memory) and
/// asserts directly in Rust. For dest-latin1 directions the inner len header is
/// rewritten to the TAGGED output length.
///
/// `#[doc(hidden)] pub` purely so the `async_cross_encoding` runtime test can
/// instantiate it; not a supported API.
#[doc(hidden)]
pub fn build_nested_list_string_param_test_module(
    caller_enc: crate::parser::CanonStringEncoding,
    callee_enc: crate::parser::CanonStringEncoding,
) -> Vec<u8> {
    use crate::parser::ComponentValType;
    use wasm_encoder::{
        CodeSection, ConstExpr, ExportKind, ExportSection, FunctionSection, GlobalSection,
        GlobalType, MemorySection, MemoryType, Module, TypeSection, ValType,
    };

    let mut types = TypeSection::new();
    // type 0: cabi_realloc (i32,i32,i32,i32) -> i32
    types.ty().function(
        [ValType::I32, ValType::I32, ValType::I32, ValType::I32],
        [ValType::I32],
    );
    // type 1: patch (i32 outer_callee, i32 count) -> ()
    types.ty().function([ValType::I32, ValType::I32], []);

    let mut functions = FunctionSection::new();
    functions.function(0); // func 0: cabi_realloc (allocates in CALLEE memory 1)
    functions.function(1); // func 1: patch

    // memory 0 = caller (inner-string SRC), memory 1 = callee (DST + realloc arena).
    let mut memory = MemorySection::new();
    for _ in 0..2 {
        memory.memory(MemoryType {
            minimum: 1,
            maximum: None,
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
    }

    // global 0: bump cursor for the CALLEE-memory-1 allocator (start high, above
    // the host-written outer records, so realloc never overwrites them).
    let mut globals = GlobalSection::new();
    globals.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const(1024),
    );

    let mut exports = ExportSection::new();
    exports.export("patch", ExportKind::Func, 1);
    exports.export("caller_memory", ExportKind::Memory, 0);
    exports.export("callee_memory", ExportKind::Memory, 1);

    let mut code = CodeSection::new();

    // func 0: cabi_realloc — bump allocator over global 0 (memory-agnostic; the
    // production emitter's MemArgs put the writes in CALLEE memory 1).
    {
        let mut f = Function::new([(1, ValType::I32)]);
        f.instruction(&Instruction::GlobalGet(0));
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::I32Const(-1));
        f.instruction(&Instruction::I32Xor);
        f.instruction(&Instruction::I32And);
        f.instruction(&Instruction::LocalSet(4));
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::LocalGet(3));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::GlobalSet(0));
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::End);
        code.function(&f);
    }

    // func 1: patch(outer_callee, count) -> ()
    //
    // Params: 0=outer_callee (the SHALLOW outer record array in CALLEE mem 1),
    //         1=count. Locals beyond the 2 params: l_first_scratch = 2 ⇒ nested
    // walk 2..=6; l_transcode_base = 7 ⇒ up to 7..=12 (the latin1 dirs use 6
    // transcode scratch) — DISJOINT (2..=6 vs 7..=12), exactly as the async
    // adapters guarantee. Declare 11 i32 locals (indices 2..=12).
    {
        let elem_ty = ComponentValType::String;
        let mut f = Function::new([(11, ValType::I32)]);
        emit_param_nested_indirections(
            &mut f,
            &elem_ty,
            0, // l_array_ptr (callee outer list)
            1, // l_len (count)
            8, // elem_size (one (ptr, len) record)
            2, // l_first_scratch
            0, // realloc_func (allocates in callee memory 1)
            0, // caller_memory
            1, // callee_memory
            Some(caller_enc),
            Some(callee_enc),
            7, // l_transcode_base
        );
        f.instruction(&Instruction::End);
        code.function(&f);
    }

    let mut module = Module::new();
    module
        .section(&types)
        .section(&functions)
        .section(&memory)
        .section(&globals)
        .section(&exports)
        .section(&code);
    module.finish()
}

/// #286 5d — DEPTH-2 nested-PARAM oracle module: drives the production
/// `emit_param_nested_indirections` over `elem_ty = list<string>` (so the outer
/// param is `list<list<string>>`), exercising the codegen-time PARAM recursion.
///
/// Identical to [`build_nested_list_string_param_test_module`] except
/// `elem_ty = List(String)` and the depth-2 local layout: `l_first_scratch = 2`
/// (depth-0 block 2..=6), depth-1 recursion block 7..=11 (the param walk uses 5
/// locals/depth), `l_transcode_base = 12` (shared scratch 12..=17, past both
/// loop blocks) — 16 i32 locals (indices 2..=17). Exported `patch(outer_callee,
/// count)`; the host lays out the two-level `list<list<string>>` (inner data in
/// CALLER memory, shallow outer array in CALLEE memory) and reads back the doubly
/// relocated + transcoded result from CALLEE memory.
pub fn build_nested_list_list_string_param_test_module(
    caller_enc: crate::parser::CanonStringEncoding,
    callee_enc: crate::parser::CanonStringEncoding,
) -> Vec<u8> {
    use crate::parser::ComponentValType;
    use wasm_encoder::{
        CodeSection, ConstExpr, ExportKind, ExportSection, FunctionSection, GlobalSection,
        GlobalType, MemorySection, MemoryType, Module, TypeSection, ValType,
    };

    let mut types = TypeSection::new();
    types.ty().function(
        [ValType::I32, ValType::I32, ValType::I32, ValType::I32],
        [ValType::I32],
    );
    types.ty().function([ValType::I32, ValType::I32], []);

    let mut functions = FunctionSection::new();
    functions.function(0);
    functions.function(1);

    let mut memory = MemorySection::new();
    for _ in 0..2 {
        memory.memory(MemoryType {
            minimum: 1,
            maximum: None,
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
    }

    let mut globals = GlobalSection::new();
    globals.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const(2048),
    );

    let mut exports = ExportSection::new();
    exports.export("patch", ExportKind::Func, 1);
    exports.export("caller_memory", ExportKind::Memory, 0);
    exports.export("callee_memory", ExportKind::Memory, 1);

    let mut code = CodeSection::new();

    // func 0: cabi_realloc — bump allocator over global 0 (writes land in CALLEE
    // memory 1 via the production emitter's MemArgs).
    {
        let mut f = Function::new([(1, ValType::I32)]);
        f.instruction(&Instruction::GlobalGet(0));
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::I32Const(-1));
        f.instruction(&Instruction::I32Xor);
        f.instruction(&Instruction::I32And);
        f.instruction(&Instruction::LocalSet(4));
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::LocalGet(3));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::GlobalSet(0));
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::End);
        code.function(&f);
    }

    // func 1: patch(outer_callee, count) -> () for list<list<string>>.
    {
        let elem_ty = ComponentValType::List(Box::new(ComponentValType::String));
        let mut f = Function::new([(16, ValType::I32)]);
        emit_param_nested_indirections(
            &mut f,
            &elem_ty,
            0, // l_array_ptr (callee outer list)
            1, // l_len (outer count)
            8, // elem_size (outer element = inner list (ptr, len))
            2, // l_first_scratch (depth-0 block 2..=6; depth-1 recursion 7..=11)
            0, // realloc_func (allocates in callee memory 1)
            0, // caller_memory
            1, // callee_memory
            Some(caller_enc),
            Some(callee_enc),
            12, // l_transcode_base (shared scratch 12..=17, past both loop blocks)
        );
        f.instruction(&Instruction::End);
        code.function(&f);
    }

    let mut module = Module::new();
    module
        .section(&types)
        .section(&functions)
        .section(&memory)
        .section(&globals)
        .section(&exports)
        .section(&code);
    module.finish()
}

/// Shared builder for the two inc-5c-a nested-PARAM oracle modules — the
/// param-direction mirror of [`build_nested_list_result_test_module`].
///
/// `elem_ty` is the OUTER list's element type (`string` or `list<u8>`).
/// `sum_as_u16` selects the summing read width: u16 code units (transcoded
/// string case) vs u8 bytes (deep-copied `list<u8>` case). Both run the SAME
/// production [`emit_param_nested_indirections`]; the string-ness gate inside it
/// decides transcode-vs-deep-copy from `elem_ty`.
fn build_nested_list_param_test_module(
    elem_ty: crate::parser::ComponentValType,
    sum_as_u16: bool,
) -> Vec<u8> {
    use wasm_encoder::{
        BlockType, CodeSection, ConstExpr, ExportKind, ExportSection, FunctionSection,
        GlobalSection, GlobalType, MemArg, MemorySection, MemoryType, Module, TypeSection, ValType,
    };

    let mut types = TypeSection::new();
    // type 0: cabi_realloc (i32,i32,i32,i32) -> i32
    types.ty().function(
        [ValType::I32, ValType::I32, ValType::I32, ValType::I32],
        [ValType::I32],
    );
    // type 1: patch_and_sum (i32 outer_callee, i32 count) -> i32
    types
        .ty()
        .function([ValType::I32, ValType::I32], [ValType::I32]);

    let mut functions = FunctionSection::new();
    functions.function(0); // func 0: cabi_realloc (allocates in CALLEE memory 1)
    functions.function(1); // func 1: patch_and_sum

    // memory 0 = caller (UTF-8 inner strings SRC), memory 1 = callee (UTF-16 /
    // deep-copy DST + realloc arena).
    let mut memory = MemorySection::new();
    for _ in 0..2 {
        memory.memory(MemoryType {
            minimum: 1,
            maximum: None,
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
    }

    // global 0: bump cursor for the CALLEE-memory-1 allocator (start high, above
    // the host-written outer records, so realloc never overwrites them).
    let mut globals = GlobalSection::new();
    globals.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const(1024),
    );

    let mut exports = ExportSection::new();
    exports.export("patch_and_sum", ExportKind::Func, 1);
    exports.export("caller_memory", ExportKind::Memory, 0);
    exports.export("callee_memory", ExportKind::Memory, 1);

    let mut code = CodeSection::new();

    // func 0: cabi_realloc — bump allocator over global 0 in CALLEE memory 1.
    // (The allocator only bumps a cursor; it writes nothing, so it is
    // memory-agnostic — the actual writes go to memory 1 via the production
    // emitter's MemArgs.)
    {
        let mut f = Function::new([(1, ValType::I32)]);
        f.instruction(&Instruction::GlobalGet(0));
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::LocalGet(2));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Sub);
        f.instruction(&Instruction::I32Const(-1));
        f.instruction(&Instruction::I32Xor);
        f.instruction(&Instruction::I32And);
        f.instruction(&Instruction::LocalSet(4));
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::LocalGet(3));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::GlobalSet(0));
        f.instruction(&Instruction::LocalGet(4));
        f.instruction(&Instruction::End);
        code.function(&f);
    }

    // func 1: patch_and_sum(outer_callee, count) -> i32
    //
    // Params: 0=outer_callee (the SHALLOW-copied outer record array, CALLEE
    //         mem 1), 1=count (element count).
    // Locals beyond params (declared block below):
    //   2..=6  : the 5-local scratch `emit_param_nested_indirections` consumes
    //            (l_first_scratch = 2 ⇒ nested walk 2..=6).
    //   7..=11 : transcode_base = 7 ⇒ 7..=11 (5 scratch) — DISJOINT from the
    //            nested-walk region exactly as the async adapters guarantee.
    //   12 = sum, 13 = i, 14 = rec (callee record ptr), 15 = inner_ptr,
    //   16 = inner_len, 17 = j.
    {
        // Inner (ptr, len) headers are read back from CALLEE memory 1 (the
        // re-pointed records the emitter wrote).
        let rec_mem = MemArg {
            offset: 0,
            align: 2,
            target: wasm_encoder::MemArgTarget::Memory(1),
            ordering: None,
        };
        let rec_len_mem = MemArg {
            offset: 4,
            align: 2,
            target: wasm_encoder::MemArgTarget::Memory(1),
            ordering: None,
        };
        // The summed inner buffer lives in callee memory 1 (transcoded UTF-16,
        // or the deep-copied `list<u8>` bytes).
        let inner_u16 = MemArg {
            offset: 0,
            align: 1,
            target: wasm_encoder::MemArgTarget::Memory(1),
            ordering: None,
        };
        let inner_u8 = MemArg {
            offset: 0,
            align: 0,
            target: wasm_encoder::MemArgTarget::Memory(1),
            ordering: None,
        };

        let l_first_scratch = 2u32;
        let l_transcode_base = 7u32;
        let l_sum = 12u32;
        let l_i = 13u32;
        let l_rec = 14u32;
        let l_inner_ptr = 15u32;
        let l_inner_len = 16u32;
        let l_j = 17u32;

        let mut f = Function::new([(16, ValType::I32)]);

        // Run the production nested-param patcher: l_array_ptr = param 0 (callee
        // outer list), l_len = param 1 (count), elem_size = 8 (one (ptr,len)
        // record), caller_memory = 0, callee_memory = 1, UTF-8 → UTF-16.
        emit_param_nested_indirections(
            &mut f,
            &elem_ty,
            0, // l_array_ptr (callee outer list)
            1, // l_len (count)
            8, // elem_size (one (ptr, len) record)
            l_first_scratch,
            0, // realloc_func (allocates in callee memory 1)
            0, // caller_memory
            1, // callee_memory
            Some(crate::parser::CanonStringEncoding::Utf8), // caller_encoding
            Some(crate::parser::CanonStringEncoding::Utf16), // callee_encoding
            l_transcode_base,
        );

        // sum = 0; i = 0
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::LocalSet(l_sum));
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::LocalSet(l_i));

        // outer loop over records (in callee memory 1)
        f.instruction(&Instruction::Block(BlockType::Empty));
        f.instruction(&Instruction::Loop(BlockType::Empty));
        f.instruction(&Instruction::LocalGet(l_i));
        f.instruction(&Instruction::LocalGet(1));
        f.instruction(&Instruction::I32GeU);
        f.instruction(&Instruction::BrIf(1));

        // rec = outer_callee + i * 8
        f.instruction(&Instruction::LocalGet(0));
        f.instruction(&Instruction::LocalGet(l_i));
        f.instruction(&Instruction::I32Const(8));
        f.instruction(&Instruction::I32Mul);
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::LocalSet(l_rec));

        // inner_ptr = callee_mem1.load(rec + 0); inner_len = callee_mem1.load(rec + 4)
        f.instruction(&Instruction::LocalGet(l_rec));
        f.instruction(&Instruction::I32Load(rec_mem));
        f.instruction(&Instruction::LocalSet(l_inner_ptr));
        f.instruction(&Instruction::LocalGet(l_rec));
        f.instruction(&Instruction::I32Load(rec_len_mem));
        f.instruction(&Instruction::LocalSet(l_inner_len));

        // inner loop: j in 0..inner_len, sum the inner units (u16 or u8)
        f.instruction(&Instruction::I32Const(0));
        f.instruction(&Instruction::LocalSet(l_j));
        f.instruction(&Instruction::Block(BlockType::Empty));
        f.instruction(&Instruction::Loop(BlockType::Empty));
        f.instruction(&Instruction::LocalGet(l_j));
        f.instruction(&Instruction::LocalGet(l_inner_len));
        f.instruction(&Instruction::I32GeU);
        f.instruction(&Instruction::BrIf(1));

        // addr = inner_ptr + j*(2 if u16 else 1)
        f.instruction(&Instruction::LocalGet(l_inner_ptr));
        f.instruction(&Instruction::LocalGet(l_j));
        if sum_as_u16 {
            f.instruction(&Instruction::I32Const(1));
            f.instruction(&Instruction::I32Shl);
        }
        f.instruction(&Instruction::I32Add);
        if sum_as_u16 {
            f.instruction(&Instruction::I32Load16U(inner_u16));
        } else {
            f.instruction(&Instruction::I32Load8U(inner_u8));
        }
        f.instruction(&Instruction::LocalGet(l_sum));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::LocalSet(l_sum));

        // j += 1
        f.instruction(&Instruction::LocalGet(l_j));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::LocalSet(l_j));
        f.instruction(&Instruction::Br(0));
        f.instruction(&Instruction::End); // inner loop
        f.instruction(&Instruction::End); // inner block

        // i += 1
        f.instruction(&Instruction::LocalGet(l_i));
        f.instruction(&Instruction::I32Const(1));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::LocalSet(l_i));
        f.instruction(&Instruction::Br(0));
        f.instruction(&Instruction::End); // outer loop
        f.instruction(&Instruction::End); // outer block

        f.instruction(&Instruction::LocalGet(l_sum));
        f.instruction(&Instruction::End);
        code.function(&f);
    }

    let mut module = Module::new();
    module
        .section(&types)
        .section(&functions)
        .section(&memory)
        .section(&globals)
        .section(&exports)
        .section(&code);
    module.finish()
}

/// #517: push flat local `local` as an i32. A discriminant, pointer or length
/// inside a variant payload shares its flat slot with the other cases, and the
/// Canonical ABI's join makes the slot i64 when another case puts an i64 or
/// f64 there. `lift_flat_variant` reads such a slot with `i32.wrap_i64`.
/// `local_types` are the types of the function's first locals (its params); a
/// local past their end is an i32 scratch local.
pub(crate) fn emit_flat_i32_get(
    body: &mut Function,
    local: u32,
    local_types: &[wasm_encoder::ValType],
) {
    body.instruction(&Instruction::LocalGet(local));
    if flat_local_is_i64(local, local_types) {
        body.instruction(&Instruction::I32WrapI64);
    }
}

fn flat_local_is_i64(local: u32, local_types: &[wasm_encoder::ValType]) -> bool {
    matches!(
        local_types.get(local as usize),
        Some(wasm_encoder::ValType::I64)
    )
}

/// Emit a chain of `(disc == value)` checks for a [`ConditionalPointerPair`]'s
/// guards on the **flat-local** path — every guard in `cond.outer_guards`
/// followed by the pair's innermost discriminant. All checks are ANDed; the
/// resulting i32 (0/1) is left on the wasm stack so the caller can immediately
/// emit `If`. `flat_base` is added to every guard's `position` (use 0 for
/// param paths, `result_save_base` for the flat-result path).
///
/// Without this AND-chain, a `ConditionalPointerPair` inside a nested
/// option/result/variant payload would fire whenever the *inner* discriminant
/// slot happens to read as the inner value — *even in arms where the payload
/// type is something else entirely* — yielding an arbitrary cross-memory copy
/// with attacker-controlled `(ptr, len)` (LS-P-10).
///
/// `local_types` are the types of the function's first locals (its params);
/// see [`emit_flat_i32_get`]. Pass `&[]` when every slot is known to be i32.
pub(crate) fn emit_conditional_guard_chain_flat(
    body: &mut Function,
    cond: &crate::resolver::ConditionalPointerPair,
    flat_base: u32,
    local_types: &[wasm_encoder::ValType],
) {
    let mut emitted_any = false;
    for guard in &cond.outer_guards {
        emit_flat_i32_get(body, flat_base + guard.position, local_types);
        body.instruction(&Instruction::I32Const(guard.value as i32));
        body.instruction(&Instruction::I32Eq);
        if emitted_any {
            body.instruction(&Instruction::I32And);
        }
        emitted_any = true;
    }
    // Innermost (current-level) guard.
    emit_flat_i32_get(body, flat_base + cond.discriminant_position, local_types);
    body.instruction(&Instruction::I32Const(cond.discriminant_value as i32));
    body.instruction(&Instruction::I32Eq);
    if emitted_any {
        body.instruction(&Instruction::I32And);
    }
}

/// Emit a chain of `(disc == value)` checks for a [`ConditionalPointerPair`]'s
/// guards on the **byte-offset** path — every guard in `cond.outer_guards`
/// followed by the innermost discriminant, all ANDed. `base_ptr_local` holds
/// the pointer to the buffer (callee result area, etc.); each guard's
/// `byte_size` selects the load width (`I32Load8U` / `I32Load16U` /
/// `I32Load`). See [`emit_conditional_guard_chain_flat`] for the LS-P-10
/// rationale.
pub(crate) fn emit_conditional_guard_chain_byte(
    body: &mut Function,
    cond: &crate::resolver::ConditionalPointerPair,
    base_ptr_local: u32,
    memory_index: u32,
) {
    fn emit_disc_load(
        body: &mut Function,
        base_ptr_local: u32,
        byte_size: u32,
        offset: u32,
        memory_index: u32,
    ) {
        body.instruction(&Instruction::LocalGet(base_ptr_local));
        match byte_size {
            1 => body.instruction(&Instruction::I32Load8U(wasm_encoder::MemArg {
                offset: offset as u64,
                align: 0,
                target: wasm_encoder::MemArgTarget::Memory(memory_index),
                ordering: None,
            })),
            2 => body.instruction(&Instruction::I32Load16U(wasm_encoder::MemArg {
                offset: offset as u64,
                align: 1,
                target: wasm_encoder::MemArgTarget::Memory(memory_index),
                ordering: None,
            })),
            _ => body.instruction(&Instruction::I32Load(wasm_encoder::MemArg {
                offset: offset as u64,
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(memory_index),
                ordering: None,
            })),
        };
    }
    let mut emitted_any = false;
    for guard in &cond.outer_guards {
        emit_disc_load(
            body,
            base_ptr_local,
            guard.byte_size,
            guard.position,
            memory_index,
        );
        body.instruction(&Instruction::I32Const(guard.value as i32));
        body.instruction(&Instruction::I32Eq);
        if emitted_any {
            body.instruction(&Instruction::I32And);
        }
        emitted_any = true;
    }
    emit_disc_load(
        body,
        base_ptr_local,
        cond.discriminant_byte_size,
        cond.discriminant_position,
        memory_index,
    );
    body.instruction(&Instruction::I32Const(cond.discriminant_value as i32));
    body.instruction(&Instruction::I32Eq);
    if emitted_any {
        body.instruction(&Instruction::I32And);
    }
}

/// Compute Canonical ABI (size, alignment) in bytes for a component value type.
///
/// Per Component Model Canonical ABI spec, every type has a fixed lowered
/// memory layout. List/string lower to a (ptr, len) pair (8 bytes, align 4).
/// Records pad each field to its alignment, then pad the whole record to
/// its max field alignment. We use this to compute typed byte counts when
/// copying lists across component memories.
///
/// Assumes `Type(idx)` references have already been resolved (see
/// `component_wrap::resolve_component_val_type`). Unresolved Type/handle
/// references fall back to a 4-byte handle-sized layout.
pub(crate) fn cabi_size_align(ty: &crate::parser::ComponentValType) -> (u32, u32) {
    use crate::parser::{ComponentValType as CVT, PrimitiveValType as P};
    fn align_up(n: u32, a: u32) -> u32 {
        (n + a - 1) & !(a - 1)
    }
    match ty {
        CVT::Primitive(p) => match p {
            P::Bool | P::S8 | P::U8 => (1, 1),
            P::S16 | P::U16 => (2, 2),
            P::S32 | P::U32 | P::F32 | P::Char => (4, 4),
            P::S64 | P::U64 | P::F64 => (8, 8),
        },
        CVT::String => (8, 4),
        CVT::List(_) => (8, 4),
        CVT::FixedSizeList(elem, n) => {
            let (es, ea) = cabi_size_align(elem);
            (es * n, ea)
        }
        CVT::Record(fields) => {
            let mut size = 0u32;
            let mut align = 1u32;
            for (_, fty) in fields {
                let (fs, fa) = cabi_size_align(fty);
                size = align_up(size, fa);
                size += fs;
                align = align.max(fa);
            }
            (align_up(size, align), align)
        }
        CVT::Tuple(elems) => {
            let mut size = 0u32;
            let mut align = 1u32;
            for ety in elems {
                let (es, ea) = cabi_size_align(ety);
                size = align_up(size, ea);
                size += es;
                align = align.max(ea);
            }
            (align_up(size, align), align)
        }
        CVT::Option(inner) => {
            let (is, ia) = cabi_size_align(inner);
            let align = ia.max(1);
            let body = align_up(1, align) + is;
            (align_up(body, align), align)
        }
        CVT::Result { ok, err } => {
            let (os, oa) = ok.as_ref().map(|t| cabi_size_align(t)).unwrap_or((0, 1));
            let (es, ea) = err.as_ref().map(|t| cabi_size_align(t)).unwrap_or((0, 1));
            let align = oa.max(ea).max(1);
            let body = align_up(1, align) + os.max(es);
            (align_up(body, align), align)
        }
        CVT::Variant(cases) => {
            let mut max_size = 0u32;
            let mut align = 1u32;
            for (_, case_ty) in cases {
                if let Some(ct) = case_ty {
                    let (cs, ca) = cabi_size_align(ct);
                    max_size = max_size.max(cs);
                    align = align.max(ca);
                }
            }
            let body = align_up(1, align) + max_size;
            (align_up(body, align), align)
        }
        CVT::Flags(names) => {
            // flags<N>: ceil(N/8) bytes padded to power-of-2 storage
            // class; align ∈ {1, 2, 4} per LS-A-20.
            let n = names.len() as u32;
            if n <= 8 {
                (1, 1)
            } else if n <= 16 {
                (2, 2)
            } else {
                (4u32.saturating_mul(n.div_ceil(32)), 4)
            }
        }
        CVT::Own(_) | CVT::Borrow(_) | CVT::Type(_) => (4, 4),
    }
}

/// Walk each element of a copied list and recursively patch up nested
/// (ptr, len) pairs that still point into callee memory. Allocates fresh
/// caller-side buffers, copies bytes across, and writes back the new ptr.
///
/// For frequencies-style `list<{ string, u32 }>` this scans each 12-byte
/// record, copies the string at offset 0 into caller memory, and overwrites
/// the (ptr, len) header. Nested lists/records recurse. Other field types
/// are left as-is (already byte-copied).
#[allow(clippy::too_many_arguments)]
fn emit_patch_nested_indirections(
    body: &mut Function,
    elem_ty: &crate::parser::ComponentValType,
    l_dst_ptr: u32,
    l_callee_src: u32,
    l_src_len: u32,
    elem_size: u32,
    l_first_scratch: u32,
    realloc_func: u32,
    caller_memory: u32,
    callee_memory: u32,
    // True when the *callee* string encoding (this is a result-side,
    // callee → caller copy) is `latin1+utf16` (CompactUtf16). A byte-granular
    // inner buffer (`sub_elem_size == 1`) is then a tag-encoded string whose
    // byte count must be masked/doubled. The inner (ptr, len) header keeps its
    // original (tagged) length — this function rewrites only the pointer.
    callee_compact_utf16: bool,
    // #272 inc 5a/5b: the result-side string encodings (callee PRODUCES, caller
    // READS). When `Some`/`Some` AND the inner buffer is a `string`
    // (`is_string == true` from `collect_indirections`), the inner string is
    // TRANSCODED into caller memory instead of raw-copied, and its (possibly
    // tagged) OUTPUT length is written to the inner len header. inc 5b completes
    // ALL SIX result directions (callee_enc → caller_enc) — utf8↔utf16, the two
    // latin1-SOURCE (CompactUtf16 → utf16/utf8) and the two dest-latin1
    // (utf8/utf16 → CompactUtf16) directions — selecting the matching transcode
    // loop fn exactly as the flat top-level result writeback
    // (`emit_ptr_pair_result_writeback`, inc 3/4c) does. A nested `list<u8>`
    // (`is_string == false`) and a same-encoding/None direction keep the
    // existing raw-copy + original len. This is the RESULT direction
    // (callee → caller), so SRC = callee memory, DST = caller memory — the
    // OPPOSITE memory direction from the flat-param transcode.
    caller_encoding: Option<crate::parser::CanonStringEncoding>,
    callee_encoding: Option<crate::parser::CanonStringEncoding>,
    // Base index of a disjoint scratch block of i32 locals dedicated to the
    // inner transcode loop (the utf8↔utf16 loops use 5; the latin1-SOURCE and
    // dest-latin1 loops use 6 — `[l_transcode_base, l_transcode_base + 5]`),
    // plus `l_new_ptr` re-used as the out-ptr sink. The caller MUST guarantee
    // `[l_transcode_base, l_transcode_base + 5]` does NOT overlap
    // `[l_first_scratch, l_first_scratch + 5]` (the nested-loop locals, which
    // stay live across the whole loop body) — the two regions are SIMULTANEOUSLY
    // LIVE because the transcode runs INSIDE the per-element loop. The async
    // callback / stackful emitters pass `l_p2 + 16` / `l_scratch + 12`, which
    // sit past the `l_*_scratch + 5` nested region and match the same
    // `transcode_base` the flat result writeback already reserves for the
    // 6-scratch latin1 loops.
    l_transcode_base: u32,
) {
    let indirections = collect_indirections(elem_ty, 0);
    if indirections.is_empty() {
        return;
    }

    // #272 inc 5a/5b: an inner STRING (not a `list<u8>`) crossing memory is
    // transcoded for the result direction `callee_enc → caller_enc` rather than
    // raw-copied. The six directions mirror the flat top-level result writeback
    // (`emit_ptr_pair_result_writeback`): SRC = callee memory, DST = caller
    // memory; each selects the matching loop fn. Computed once per call; the
    // per-indirection slot below additionally gates on the indirection's own
    // `is_string` (a nested `list<u8>` keeps the raw-copy in EVERY direction).
    use crate::parser::CanonStringEncoding as Enc;
    let callee_is_latin1 = matches!(callee_encoding, Some(Enc::CompactUtf16));
    let caller_is_latin1 = matches!(caller_encoding, Some(Enc::CompactUtf16));
    let inner_transcode_utf8_to_utf16 =
        matches!(callee_encoding, Some(Enc::Utf8)) && matches!(caller_encoding, Some(Enc::Utf16));
    let inner_transcode_utf16_to_utf8 =
        matches!(callee_encoding, Some(Enc::Utf16)) && matches!(caller_encoding, Some(Enc::Utf8));
    let inner_transcode_latin1_to_utf16 =
        callee_is_latin1 && matches!(caller_encoding, Some(Enc::Utf16));
    let inner_transcode_latin1_to_utf8 =
        callee_is_latin1 && matches!(caller_encoding, Some(Enc::Utf8));
    let inner_transcode_utf8_to_latin1 =
        caller_is_latin1 && matches!(callee_encoding, Some(Enc::Utf8));
    let inner_transcode_utf16_to_latin1 =
        caller_is_latin1 && matches!(callee_encoding, Some(Enc::Utf16));
    let inner_transcode_dir = inner_transcode_utf8_to_utf16
        || inner_transcode_utf16_to_utf8
        || inner_transcode_latin1_to_utf16
        || inner_transcode_latin1_to_utf8
        || inner_transcode_utf8_to_latin1
        || inner_transcode_utf16_to_latin1;

    // Locals (caller has reserved scratch starting at l_first_scratch):
    //   l_i        = element index counter
    //   l_rec_dst  = caller-side pointer to current record
    //   l_rec_src  = callee-side pointer to current record (read source)
    //   l_old_ptr  = original src ptr (callee address)
    //   l_buf_len  = byte count to copy
    //   l_new_ptr  = freshly allocated caller buffer
    let l_i = l_first_scratch;
    let l_rec_dst = l_first_scratch + 1;
    let l_old_ptr = l_first_scratch + 2;
    let l_buf_len = l_first_scratch + 3;
    let l_new_ptr = l_first_scratch + 4;
    let l_rec_src = l_first_scratch + 5;

    // i = 0
    body.instruction(&Instruction::I32Const(0));
    body.instruction(&Instruction::LocalSet(l_i));

    body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));

    // if i >= len break
    body.instruction(&Instruction::LocalGet(l_i));
    body.instruction(&Instruction::LocalGet(l_src_len));
    body.instruction(&Instruction::I32GeU);
    body.instruction(&Instruction::BrIf(1));

    // rec_dst = l_dst_ptr + i * elem_size
    body.instruction(&Instruction::LocalGet(l_dst_ptr));
    body.instruction(&Instruction::LocalGet(l_i));
    if elem_size != 1 {
        body.instruction(&Instruction::I32Const(elem_size as i32));
        body.instruction(&Instruction::I32Mul);
    }
    body.instruction(&Instruction::I32Add);
    body.instruction(&Instruction::LocalSet(l_rec_dst));

    // rec_src = l_callee_src + i * elem_size (in callee memory)
    body.instruction(&Instruction::LocalGet(l_callee_src));
    body.instruction(&Instruction::LocalGet(l_i));
    if elem_size != 1 {
        body.instruction(&Instruction::I32Const(elem_size as i32));
        body.instruction(&Instruction::I32Mul);
    }
    body.instruction(&Instruction::I32Add);
    body.instruction(&Instruction::LocalSet(l_rec_src));

    for ind in &indirections {
        // #286 5d-pre: field-access over the type-carrying descriptor. `offset`
        // / `sub_elem_size` stay references so the `*offset`/`*sub_elem_size`
        // body reads are unchanged; `is_string` is the former leaf flag.
        let offset = &ind.offset;
        let sub_elem_size = &ind.sub_elem_size;
        let is_string = ind.is_string();
        let dst_mem_arg_ptr = wasm_encoder::MemArg {
            offset: *offset as u64,
            align: 2,
            target: wasm_encoder::MemArgTarget::Memory(caller_memory),
            ordering: None,
        };
        let dst_mem_arg_len = wasm_encoder::MemArg {
            offset: (*offset + 4) as u64,
            align: 2,
            target: wasm_encoder::MemArgTarget::Memory(caller_memory),
            ordering: None,
        };
        let src_mem_arg_ptr = wasm_encoder::MemArg {
            offset: *offset as u64,
            align: 2,
            target: wasm_encoder::MemArgTarget::Memory(callee_memory),
            ordering: None,
        };
        let src_mem_arg_len = wasm_encoder::MemArg {
            offset: (*offset + 4) as u64,
            align: 2,
            target: wasm_encoder::MemArgTarget::Memory(callee_memory),
            ordering: None,
        };

        // Read original (ptr, len) DIRECTLY from callee memory at rec_src.
        body.instruction(&Instruction::LocalGet(l_rec_src));
        body.instruction(&Instruction::I32Load(src_mem_arg_ptr));
        body.instruction(&Instruction::LocalSet(l_old_ptr));

        body.instruction(&Instruction::LocalGet(l_rec_src));
        body.instruction(&Instruction::I32Load(src_mem_arg_len));
        body.instruction(&Instruction::LocalSet(l_buf_len));

        // #272 inc 5a/5b: an inner STRING (`is_string`) in a transcodable RESULT
        // direction is TRANSCODED into caller memory rather than raw-copied. A
        // nested `list<u8>` (`is_string == false`) — which also lowers to
        // `sub_elem_size == 1` but is arbitrary binary — explicitly does NOT
        // take this branch; it keeps the raw-copy below so its bytes are never
        // mis-transcoded.
        let transcode_inner = is_string && inner_transcode_dir;

        if transcode_inner {
            // RESULT direction (callee PRODUCES, caller READS): SRC = callee
            // memory (where the callee wrote the inner string), DST = caller
            // memory (where the caller reads it) — the REVERSE memory direction
            // of the flat-param transcode. `l_old_ptr`/`l_buf_len` are the in/out
            // (ptr, len) every loop fn rewrites: `l_old_ptr` → caller out-ptr,
            // `l_buf_len` → the (possibly UTF16_TAG-tagged for dest-latin1)
            // OUTPUT length. Each loop reallocs internally in CALLER memory
            // (per-direction worst case: utf8→utf16 2*len; utf16→utf8 3*len;
            // latin1→utf16 2*count; latin1→utf8 3*count; utf8/utf16→latin1
            // 2*len) and null-/overflow-guards it. `l_new_ptr` is the out-ptr
            // sink; the loop scratch is `l_transcode_base ..` (5 for utf8↔utf16,
            // 6 for the latin1 directions). The direction dispatch mirrors the
            // flat top-level `emit_ptr_pair_result_writeback` (inc 3/4c).
            let src_mem8 = wasm_encoder::MemArg {
                offset: 0,
                align: 0,
                target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                ordering: None,
            };
            let src_mem16 = wasm_encoder::MemArg {
                offset: 0,
                align: 1,
                target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                ordering: None,
            };
            let dst_mem8 = wasm_encoder::MemArg {
                offset: 0,
                align: 0,
                target: wasm_encoder::MemArgTarget::Memory(caller_memory),
                ordering: None,
            };
            let dst_mem16 = wasm_encoder::MemArg {
                offset: 0,
                align: 1,
                target: wasm_encoder::MemArgTarget::Memory(caller_memory),
                ordering: None,
            };

            if inner_transcode_utf8_to_utf16 {
                // callee Utf8 → caller Utf16. 5 scratch. 2*len, align 2.
                emit_utf8_to_utf16_transcode_param(
                    body,
                    realloc_func,
                    src_mem8,
                    dst_mem16,
                    l_old_ptr,
                    l_buf_len,
                    l_new_ptr,
                    l_transcode_base,     // src_idx
                    l_transcode_base + 1, // dst_idx / out code-unit count
                    l_transcode_base + 2, // cp
                    l_transcode_base + 3, // byte
                    l_transcode_base + 4, // cont
                );
            } else if inner_transcode_utf16_to_utf8 {
                // callee Utf16 → caller Utf8. 5 scratch. 3*len, align 1.
                emit_utf16_to_utf8_transcode_param(
                    body,
                    realloc_func,
                    1, // realloc align (utf-8 caller, byte-granular)
                    src_mem16,
                    dst_mem8,
                    l_old_ptr,
                    l_buf_len,
                    l_new_ptr,
                    l_transcode_base,     // src_idx (code units)
                    l_transcode_base + 1, // dst_idx / out byte count
                    l_transcode_base + 2, // cp
                    l_transcode_base + 3, // cu
                    l_transcode_base + 4, // cu2
                );
            } else if inner_transcode_latin1_to_utf16 {
                // callee CompactUtf16 → caller Utf16. 6 scratch. 2*count,
                // align 2. `l_buf_len` holds the TAGGED source length; the loop
                // masks it and rewrites to the untagged output code-unit count.
                emit_latin1_to_utf16_transcode_param(
                    body,
                    realloc_func,
                    src_mem8,
                    src_mem16,
                    dst_mem16,
                    l_old_ptr,
                    l_buf_len,
                    l_new_ptr,
                    l_transcode_base,     // tag
                    l_transcode_base + 1, // idx
                    l_transcode_base + 2, // count
                    l_transcode_base + 3, // unit
                );
            } else if inner_transcode_latin1_to_utf8 {
                // callee CompactUtf16 → caller Utf8. 6 scratch. 3*count,
                // align 1. Rewrites `l_buf_len` to the output UTF-8 byte count.
                emit_latin1_to_utf8_transcode_param(
                    body,
                    realloc_func,
                    1, // realloc align (utf-8 caller, byte-granular)
                    src_mem8,
                    src_mem16,
                    dst_mem8,
                    l_old_ptr,
                    l_buf_len,
                    l_new_ptr,
                    l_transcode_base,     // tag
                    l_transcode_base + 1, // src_idx
                    l_transcode_base + 2, // dst_idx / out byte count
                    l_transcode_base + 3, // cp
                    l_transcode_base + 4, // cu
                    l_transcode_base + 5, // cu2
                );
            } else if inner_transcode_utf8_to_latin1 {
                // callee Utf8 → caller CompactUtf16 (two-phase, tag-PRODUCING).
                // 6 scratch. 2*len, align 2. Rewrites `l_buf_len` to the TAGGED
                // output length (Latin-1 byte count tag-clear, or UTF-16
                // code-unit count | UTF16_TAG tag-set) — exactly as the flat
                // dest-latin1 result path (inc 4c) does; the inner header len is
                // then stored tagged below.
                emit_utf8_to_latin1_transcode_param(
                    body,
                    realloc_func,
                    2, // realloc align (latin1+utf16 caller, utf16-worst-case)
                    src_mem8,
                    dst_mem8,
                    dst_mem16,
                    l_old_ptr,
                    l_buf_len,
                    l_new_ptr,
                    l_transcode_base,     // flag (needs_utf16)
                    l_transcode_base + 1, // src_idx
                    l_transcode_base + 2, // dst_idx
                    l_transcode_base + 3, // byte
                    l_transcode_base + 4, // cp
                    l_transcode_base + 5, // cont
                );
            } else {
                // inner_transcode_utf16_to_latin1: callee Utf16 → caller
                // CompactUtf16 (two-phase, tag-PRODUCING). 6 scratch. 2*len,
                // align 2. Rewrites `l_buf_len` to the TAGGED output length.
                emit_utf16_to_latin1_transcode_param(
                    body,
                    realloc_func,
                    2, // realloc align (latin1+utf16 caller, utf16-worst-case)
                    src_mem16,
                    dst_mem8,
                    dst_mem16,
                    l_old_ptr,
                    l_buf_len,
                    l_new_ptr,
                    l_transcode_base,     // flag (needs_utf16)
                    l_transcode_base + 1, // src_idx
                    l_transcode_base + 2, // dst_idx
                    l_transcode_base + 3, // cu
                    l_transcode_base + 4, // cp
                    l_transcode_base + 5, // cu2
                );
            }

            // Store the transcoded out-ptr AND the NEW (possibly tagged) OUTPUT
            // length into the caller-memory inner (ptr, len) header. The len
            // store overwrites the STALE length the outer bulk `memory.copy`
            // left (it counted the callee's source units) — it MUST be the
            // post-transcode `l_buf_len` so the caller reads the correct
            // (tagged, for dest-latin1) length.
            body.instruction(&Instruction::LocalGet(l_rec_dst));
            body.instruction(&Instruction::LocalGet(l_old_ptr));
            body.instruction(&Instruction::I32Store(dst_mem_arg_ptr));
            body.instruction(&Instruction::LocalGet(l_rec_dst));
            body.instruction(&Instruction::LocalGet(l_buf_len));
            body.instruction(&Instruction::I32Store(dst_mem_arg_len));

            continue;
        }

        // #286 5d: a nested pointer-bearing LIST (e.g. `list<list<string>>`) —
        // the inner element ITSELF carries indirections (its own strings), so
        // raw-copying the inner array verbatim would leave those inner `(ptr,
        // len)` pairs dangling into callee memory and un-transcoded. Instead we
        // copy the inner array into caller memory, store the relocated header,
        // and RECURSE one nesting level down to patch each inner element.
        //
        // Recursion is at CODEGEN time (statically-nested wasm loops, depth
        // known from the WIT type): each depth `d` gets a disjoint 6-local loop
        // block at `l_first_scratch + 6*d`, while the transcode scratch
        // (`l_transcode_base..`) is SHARED — only the single deepest string leaf
        // transcodes at any instant (a level either recurses OR transcodes,
        // never both), so `l_new_ptr` at each depth is its own local and never
        // collides with the leaf sink. The caller sizes `l_transcode_base` past
        // the deepest loop block (≥ `l_first_scratch + 6*max_depth`).
        //
        // Allow-set ≡ transcode-set: recurse ONLY when the inner subtree is
        // ALL strings (`list<list<string>>`, not `list<list<u8>>`) AND the
        // direction is one the leaf transcodes; otherwise fall through to the
        // verbatim raw-copy (a nested `list<u8>` stays binary, fail-safe).
        if let IndirectionKind::List { elem } = &ind.kind {
            let sub = collect_indirections(elem, 0);
            if inner_transcode_dir && !sub.is_empty() && sub.iter().all(|s| s.is_string()) {
                let (_, inner_align) = cabi_size_align(elem);
                // `l_old_ptr` = inner array base (callee), `l_buf_len` = inner
                // ELEMENT count (a nested list len is the element count, never
                // tag-encoded). Guard `count * sub_elem_size` against 2^32 wrap.
                emit_overflow_guard(body, l_buf_len, *sub_elem_size);

                // Skip the whole inner patch if (old_ptr, count*sub_elem_size)
                // doesn't fit callee memory — fail-safe (matches the raw-copy).
                body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
                body.instruction(&Instruction::LocalGet(l_old_ptr));
                body.instruction(&Instruction::LocalGet(l_buf_len));
                if *sub_elem_size != 1 {
                    body.instruction(&Instruction::I32Const(*sub_elem_size as i32));
                    body.instruction(&Instruction::I32Mul);
                }
                body.instruction(&Instruction::I32Add);
                body.instruction(&Instruction::MemorySize(callee_memory));
                body.instruction(&Instruction::I32Const(16));
                body.instruction(&Instruction::I32Shl);
                body.instruction(&Instruction::I32GtU);
                body.instruction(&Instruction::BrIf(0));

                // new_ptr = realloc(0, 0, inner_align, count*sub_elem_size) in
                // caller memory; bulk-copy the inner array callee→caller.
                emit_checked_realloc(body, realloc_func, l_new_ptr, inner_align as i32, |b| {
                    b.instruction(&Instruction::LocalGet(l_buf_len));
                    if *sub_elem_size != 1 {
                        b.instruction(&Instruction::I32Const(*sub_elem_size as i32));
                        b.instruction(&Instruction::I32Mul);
                    }
                });

                body.instruction(&Instruction::LocalGet(l_new_ptr));
                body.instruction(&Instruction::LocalGet(l_old_ptr));
                body.instruction(&Instruction::LocalGet(l_buf_len));
                if *sub_elem_size != 1 {
                    body.instruction(&Instruction::I32Const(*sub_elem_size as i32));
                    body.instruction(&Instruction::I32Mul);
                }
                body.instruction(&Instruction::MemoryCopy {
                    dst_mem: caller_memory,
                    src_mem: callee_memory,
                });

                // Store the relocated inner-array pointer + (unchanged) element
                // count into the caller-memory header.
                body.instruction(&Instruction::LocalGet(l_rec_dst));
                body.instruction(&Instruction::LocalGet(l_new_ptr));
                body.instruction(&Instruction::I32Store(dst_mem_arg_ptr));
                body.instruction(&Instruction::LocalGet(l_rec_dst));
                body.instruction(&Instruction::LocalGet(l_buf_len));
                body.instruction(&Instruction::I32Store(dst_mem_arg_len));

                // RECURSE one level down: patch the inner array's elements,
                // reading source headers from the callee original (`l_old_ptr`)
                // and writing patched headers into the caller copy
                // (`l_new_ptr`). Disjoint loop block at `l_first_scratch + 6`;
                // `l_transcode_base` shared. `l_old_ptr`/`l_new_ptr`/`l_buf_len`
                // (this depth) are read-only during the call (its block is +6).
                emit_patch_nested_indirections(
                    body,
                    elem,
                    l_new_ptr,
                    l_old_ptr,
                    l_buf_len,
                    *sub_elem_size,
                    l_first_scratch + 6,
                    realloc_func,
                    caller_memory,
                    callee_memory,
                    callee_compact_utf16,
                    caller_encoding,
                    callee_encoding,
                    l_transcode_base,
                );

                body.instruction(&Instruction::End); // end bounds block
                continue;
            }
        }

        // LS-P-14: trap if `len * sub_elem_size` would wrap mod 2^32. Without
        // this guard a callee-supplied `len` near `u32::MAX / sub_elem_size`
        // wraps `buf_len` to a small value; the bounds check below uses
        // `old_ptr + buf_len > mem_bytes` (also `i32.add`-based and wrapping)
        // and is bypassed; the adapter then under-allocates the caller
        // buffer and under-copies the inner list contents while the caller-
        // side bulk-copy of the outer (ptr, len) keeps the original large
        // `len` — silent truncation and semantic drift between the fused
        // and composed executions.
        let inner_compact_utf16 = callee_compact_utf16 && *sub_elem_size == 1;
        emit_overflow_guard(body, l_buf_len, *sub_elem_size);
        if inner_compact_utf16 {
            // #253: byte count is tag-aware — (len & TAG) ? (len & !TAG)*2 : len.
            emit_copy_byte_count(body, l_buf_len, 1, true);
            body.instruction(&Instruction::LocalSet(l_buf_len));
        } else if *sub_elem_size != 1 {
            body.instruction(&Instruction::LocalGet(l_buf_len));
            body.instruction(&Instruction::I32Const(*sub_elem_size as i32));
            body.instruction(&Instruction::I32Mul);
            body.instruction(&Instruction::LocalSet(l_buf_len));
        }

        // Skip patch if (old_ptr, buf_len) doesn't fit in callee mem — guards
        // against garbage values triggering an unrecoverable trap.
        body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::LocalGet(l_old_ptr));
        body.instruction(&Instruction::LocalGet(l_buf_len));
        body.instruction(&Instruction::I32Add);
        body.instruction(&Instruction::MemorySize(callee_memory));
        body.instruction(&Instruction::I32Const(16));
        body.instruction(&Instruction::I32Shl);
        body.instruction(&Instruction::I32GtU);
        body.instruction(&Instruction::BrIf(0));

        // new_ptr = realloc(0, 0, align, buf_len) in caller memory.
        // align 2 for a compact-utf16 inner string (the buffer may hold a
        // UTF-16 payload), else 1 — matching the other tag-aware copy sites.
        emit_checked_realloc(
            body,
            realloc_func,
            l_new_ptr,
            if inner_compact_utf16 { 2 } else { 1 },
            |b| {
                b.instruction(&Instruction::LocalGet(l_buf_len));
            },
        );

        // memory.copy new_ptr <- old_ptr (callee → caller)
        body.instruction(&Instruction::LocalGet(l_new_ptr));
        body.instruction(&Instruction::LocalGet(l_old_ptr));
        body.instruction(&Instruction::LocalGet(l_buf_len));
        body.instruction(&Instruction::MemoryCopy {
            dst_mem: caller_memory,
            src_mem: callee_memory,
        });

        // caller_mem.store(rec_dst + offset, new_ptr). The len header is left as
        // the bulk-copied original (raw-copied buffers preserve their length).
        body.instruction(&Instruction::LocalGet(l_rec_dst));
        body.instruction(&Instruction::LocalGet(l_new_ptr));
        body.instruction(&Instruction::I32Store(dst_mem_arg_ptr));

        body.instruction(&Instruction::End);
    }

    // i++
    body.instruction(&Instruction::LocalGet(l_i));
    body.instruction(&Instruction::I32Const(1));
    body.instruction(&Instruction::I32Add);
    body.instruction(&Instruction::LocalSet(l_i));
    body.instruction(&Instruction::Br(0));

    body.instruction(&Instruction::End); // end loop
    body.instruction(&Instruction::End); // end block
}

/// #272 inc 5c-a: the PARAM-side mirror of [`emit_patch_nested_indirections`].
///
/// After the OUTER bulk `memory.copy` of a pointer-bearing aggregate PARAM
/// (e.g. `list<string>`) into callee memory at `l_array_ptr`, the inner string
/// `(ptr, len)` headers in that copied array still point into CALLER memory (the
/// bulk copy is SHALLOW — gap #281). This walks each element's inner
/// indirections and, for each:
///
/// * `is_string` AND a transcodable direction: REALLOC in callee memory +
///   TRANSCODE the inner buffer (SRC = CALLER mem where the inner ptr points,
///   DST = CALLEE mem) via the matching `emit_*_transcode_param` loop fn, then
///   store the new callee ptr + the (possibly UTF16_TAG-tagged, for the
///   dest-latin1 directions) OUTPUT length into the inner header (in callee
///   memory).
/// * otherwise (a `list<u8>` `is_string == false`, OR a same-encoding string):
///   DEEP-COPY the inner buffer VERBATIM (realloc callee + `memory.copy`
///   caller → callee) and store the new callee ptr, keeping the original len.
///   This CLOSES #281 for this shape — the inner buffer now lives in callee
///   memory, re-pointed, instead of dangling into caller memory.
///
/// CRITICAL — DIRECTION: params are caller → callee, so SRC = CALLER memory,
/// DST = CALLEE memory — the OPPOSITE of the result side. The record array is in
/// CALLEE memory (the copied array), so BOTH the inner-header read and write are
/// in callee memory (one record pointer, not two).
///
/// Scope (inc 5c-a + 5c-b): ALL SIX param directions (`caller_enc → callee_enc`)
/// are now wired for an inner `string` — utf8↔utf16, the two latin1-SOURCE
/// (CompactUtf16 → utf16/utf8) and the two dest-latin1 (utf8/utf16 →
/// CompactUtf16) directions — selecting the matching transcode loop fn exactly
/// as the flat top-level param copy (`emit_param_copy_step`) does, completing the
/// param side as inc 5b completed the result side. A nested `list<u8>`
/// (`is_string == false`) and a same-encoding/None direction are ALWAYS
/// deep-copied (never transcoded) so arbitrary binary is never corrupted. Deeper
/// list nesting (`list<list<string>>`) stays fail-loud (`collect_indirections`
/// does not recurse list elements), gated by the guard.
///
/// Locals: `l_first_scratch ..= l_first_scratch + 4` (5: i, rec, old_ptr,
/// buf_len, new_ptr) for the per-element walk, plus the disjoint
/// `l_transcode_base ..= l_transcode_base + 5` block (5 for utf8↔utf16, 6 for the
/// latin1 directions) for the inner transcode loop. The two regions are
/// SIMULTANEOUSLY LIVE (the transcode runs INSIDE the per-element loop), so the
/// caller MUST keep them disjoint.
#[allow(clippy::too_many_arguments)]
fn emit_param_nested_indirections(
    body: &mut Function,
    elem_ty: &crate::parser::ComponentValType,
    l_array_ptr: u32,
    l_len: u32,
    elem_size: u32,
    l_first_scratch: u32,
    realloc_func: u32,
    caller_memory: u32,
    callee_memory: u32,
    caller_encoding: Option<crate::parser::CanonStringEncoding>,
    callee_encoding: Option<crate::parser::CanonStringEncoding>,
    l_transcode_base: u32,
) {
    let indirections = collect_indirections(elem_ty, 0);
    if indirections.is_empty() {
        return;
    }

    use crate::parser::CanonStringEncoding as Enc;
    // #272 inc 5c-a/5c-b: an inner STRING (not a `list<u8>`) crossing memory is
    // TRANSCODED for the PARAM direction `caller_enc → callee_enc` rather than
    // deep-copied. inc 5c-b completes ALL SIX param directions (mirroring how
    // inc 5b completed the result side): utf8↔utf16, the two latin1-SOURCE
    // (CompactUtf16 → utf16/utf8) and the two dest-latin1 (utf8/utf16 →
    // CompactUtf16) directions, each selecting the matching transcode loop fn
    // exactly as the flat top-level param copy (`emit_param_copy_step`, inc
    // 1/2/4a/4b) does. SRC = CALLER memory, DST = CALLEE memory (param
    // direction). A nested `list<u8>` (`is_string == false`) and a
    // same-encoding/None direction keep the verbatim deep-copy + original len.
    let caller_is_latin1 = matches!(caller_encoding, Some(Enc::CompactUtf16));
    let callee_is_latin1 = matches!(callee_encoding, Some(Enc::CompactUtf16));
    let inner_transcode_utf8_to_utf16 =
        matches!(caller_encoding, Some(Enc::Utf8)) && matches!(callee_encoding, Some(Enc::Utf16));
    let inner_transcode_utf16_to_utf8 =
        matches!(caller_encoding, Some(Enc::Utf16)) && matches!(callee_encoding, Some(Enc::Utf8));
    let inner_transcode_latin1_to_utf16 =
        caller_is_latin1 && matches!(callee_encoding, Some(Enc::Utf16));
    let inner_transcode_latin1_to_utf8 =
        caller_is_latin1 && matches!(callee_encoding, Some(Enc::Utf8));
    let inner_transcode_utf8_to_latin1 =
        matches!(caller_encoding, Some(Enc::Utf8)) && callee_is_latin1;
    let inner_transcode_utf16_to_latin1 =
        matches!(caller_encoding, Some(Enc::Utf16)) && callee_is_latin1;
    let inner_transcode_dir = inner_transcode_utf8_to_utf16
        || inner_transcode_utf16_to_utf8
        || inner_transcode_latin1_to_utf16
        || inner_transcode_latin1_to_utf8
        || inner_transcode_utf8_to_latin1
        || inner_transcode_utf16_to_latin1;

    // #272 inc 5c-b (completeness gap, #281): when an inner STRING is NOT
    // transcoded (a SAME-ENCODING direction, where caller_enc == callee_enc) it
    // falls through to the verbatim deep-copy below. The stored inner `len` is a
    // CODE-UNIT (or, for CompactUtf16, a tagged) count — NOT a byte count — so
    // the deep-copy's byte count MUST account for the encoding width, exactly as
    // the RESULT-side `emit_patch_nested_indirections` does via
    // `emit_copy_byte_count(.., callee_compact_utf16)`. Without this a
    // same-encoding UTF-16 inner string copies `len*1` bytes (half the buffer,
    // bleeding adjacent data) and a CompactUtf16 inner string's tagged `len`
    // inflates the bounds guard so the re-point is skipped (dangling pointer).
    // For the deep-copy path caller_enc == callee_enc; derive the width from
    // either side. A nested `list<u8>`/`list<uN>` (`is_string == false`) keeps
    // `sub_elem_size` and is unaffected.
    let same_encoding_inner_utf16 =
        matches!(caller_encoding, Some(Enc::Utf16)) && matches!(callee_encoding, Some(Enc::Utf16));
    let same_encoding_inner_compact_utf16 = caller_is_latin1 && callee_is_latin1;

    // Locals for the per-element walk (all live across the loop body):
    //   l_i       = element index counter
    //   l_rec     = callee-side pointer to the current record (read + write)
    //   l_old_ptr = inner ptr read from the copied record (points into CALLER)
    //   l_buf_len = inner byte length read from the copied record
    //   l_new_ptr = freshly allocated CALLEE buffer
    let l_i = l_first_scratch;
    let l_rec = l_first_scratch + 1;
    let l_old_ptr = l_first_scratch + 2;
    let l_buf_len = l_first_scratch + 3;
    let l_new_ptr = l_first_scratch + 4;

    // i = 0
    body.instruction(&Instruction::I32Const(0));
    body.instruction(&Instruction::LocalSet(l_i));

    body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));

    // if i >= len break
    body.instruction(&Instruction::LocalGet(l_i));
    body.instruction(&Instruction::LocalGet(l_len));
    body.instruction(&Instruction::I32GeU);
    body.instruction(&Instruction::BrIf(1));

    // rec = l_array_ptr + i * elem_size (in CALLEE memory — the copied array)
    body.instruction(&Instruction::LocalGet(l_array_ptr));
    body.instruction(&Instruction::LocalGet(l_i));
    if elem_size != 1 {
        body.instruction(&Instruction::I32Const(elem_size as i32));
        body.instruction(&Instruction::I32Mul);
    }
    body.instruction(&Instruction::I32Add);
    body.instruction(&Instruction::LocalSet(l_rec));

    for ind in &indirections {
        // #286 5d-pre: field-access over the type-carrying descriptor (see the
        // result-side mirror). `offset`/`sub_elem_size` stay references.
        let offset = &ind.offset;
        let sub_elem_size = &ind.sub_elem_size;
        let is_string = ind.is_string();
        // Both the inner-header read and write are in CALLEE memory (the
        // record array was bulk-copied there); the inner BUFFER itself is read
        // from CALLER memory (the shallow ptr) and written to CALLEE memory.
        let rec_mem_arg_ptr = wasm_encoder::MemArg {
            offset: *offset as u64,
            align: 2,
            target: wasm_encoder::MemArgTarget::Memory(callee_memory),
            ordering: None,
        };
        let rec_mem_arg_len = wasm_encoder::MemArg {
            offset: (*offset + 4) as u64,
            align: 2,
            target: wasm_encoder::MemArgTarget::Memory(callee_memory),
            ordering: None,
        };

        // Read the (ptr, len) the SHALLOW outer copy left in the callee record;
        // the ptr still points into CALLER memory.
        body.instruction(&Instruction::LocalGet(l_rec));
        body.instruction(&Instruction::I32Load(rec_mem_arg_ptr));
        body.instruction(&Instruction::LocalSet(l_old_ptr));
        body.instruction(&Instruction::LocalGet(l_rec));
        body.instruction(&Instruction::I32Load(rec_mem_arg_len));
        body.instruction(&Instruction::LocalSet(l_buf_len));

        // #272 inc 5c-a/5c-b: an inner STRING (`is_string`) in a transcodable
        // PARAM direction is TRANSCODED into callee memory rather than
        // deep-copied. A nested `list<u8>` (`is_string == false`) — which also
        // lowers to `sub_elem_size == 1` but is arbitrary binary — explicitly
        // does NOT take this branch; it keeps the verbatim deep-copy below so
        // its bytes are never mis-transcoded.
        let transcode_inner = is_string && inner_transcode_dir;

        if transcode_inner {
            // PARAM direction (caller PROVIDES, callee READS): SRC = CALLER
            // memory (where the caller wrote the inner string), DST = CALLEE
            // memory — the OPPOSITE memory direction of the result-side patch.
            // `l_old_ptr`/`l_buf_len` are the in/out (ptr, len) every loop fn
            // rewrites: `l_old_ptr` → callee out-ptr, `l_buf_len` → the
            // (possibly UTF16_TAG-tagged for dest-latin1) OUTPUT length. Each
            // loop reallocs internally in CALLEE memory (per-direction worst
            // case: utf8→utf16 2*len; utf16→utf8 3*len; latin1→utf16 2*count;
            // latin1→utf8 3*count; utf8/utf16→latin1 2*len) and
            // null-/overflow-guards it. `l_new_ptr` is the out-ptr sink; the
            // loop scratch is `l_transcode_base ..` (5 for utf8↔utf16, 6 for the
            // latin1 directions). The direction dispatch mirrors the flat
            // top-level `emit_param_copy_step` (inc 1/2/4a/4b).
            let src_mem8 = wasm_encoder::MemArg {
                offset: 0,
                align: 0,
                target: wasm_encoder::MemArgTarget::Memory(caller_memory),
                ordering: None,
            };
            let src_mem16 = wasm_encoder::MemArg {
                offset: 0,
                align: 1,
                target: wasm_encoder::MemArgTarget::Memory(caller_memory),
                ordering: None,
            };
            let dst_mem8 = wasm_encoder::MemArg {
                offset: 0,
                align: 0,
                target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                ordering: None,
            };
            let dst_mem16 = wasm_encoder::MemArg {
                offset: 0,
                align: 1,
                target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                ordering: None,
            };

            if inner_transcode_utf8_to_utf16 {
                // caller Utf8 → callee Utf16. 5 scratch. 2*len, align 2.
                emit_utf8_to_utf16_transcode_param(
                    body,
                    realloc_func,
                    src_mem8,
                    dst_mem16,
                    l_old_ptr,
                    l_buf_len,
                    l_new_ptr,
                    l_transcode_base,     // src_idx
                    l_transcode_base + 1, // dst_idx / out code-unit count
                    l_transcode_base + 2, // cp
                    l_transcode_base + 3, // byte
                    l_transcode_base + 4, // cont
                );
            } else if inner_transcode_utf16_to_utf8 {
                // caller Utf16 → callee Utf8. 5 scratch. 3*len, align 1.
                emit_utf16_to_utf8_transcode_param(
                    body,
                    realloc_func,
                    1, // realloc align (utf-8 callee, byte-granular)
                    src_mem16,
                    dst_mem8,
                    l_old_ptr,
                    l_buf_len,
                    l_new_ptr,
                    l_transcode_base,     // src_idx (code units)
                    l_transcode_base + 1, // dst_idx / out byte count
                    l_transcode_base + 2, // cp
                    l_transcode_base + 3, // cu
                    l_transcode_base + 4, // cu2
                );
            } else if inner_transcode_latin1_to_utf16 {
                // caller CompactUtf16 → callee Utf16. 6 scratch. 2*count,
                // align 2. `l_buf_len` holds the TAGGED source length; the loop
                // masks it and rewrites to the untagged output code-unit count.
                emit_latin1_to_utf16_transcode_param(
                    body,
                    realloc_func,
                    src_mem8,
                    src_mem16,
                    dst_mem16,
                    l_old_ptr,
                    l_buf_len,
                    l_new_ptr,
                    l_transcode_base,     // tag
                    l_transcode_base + 1, // idx
                    l_transcode_base + 2, // count
                    l_transcode_base + 3, // unit
                );
            } else if inner_transcode_latin1_to_utf8 {
                // caller CompactUtf16 → callee Utf8. 6 scratch. 3*count,
                // align 1. Rewrites `l_buf_len` to the output UTF-8 byte count.
                emit_latin1_to_utf8_transcode_param(
                    body,
                    realloc_func,
                    1, // realloc align (utf-8 callee, byte-granular)
                    src_mem8,
                    src_mem16,
                    dst_mem8,
                    l_old_ptr,
                    l_buf_len,
                    l_new_ptr,
                    l_transcode_base,     // tag
                    l_transcode_base + 1, // src_idx
                    l_transcode_base + 2, // dst_idx / out byte count
                    l_transcode_base + 3, // cp
                    l_transcode_base + 4, // cu
                    l_transcode_base + 5, // cu2
                );
            } else if inner_transcode_utf8_to_latin1 {
                // caller Utf8 → callee CompactUtf16 (two-phase, tag-PRODUCING).
                // 6 scratch. 2*len, align 2. Rewrites `l_buf_len` to the TAGGED
                // output length (Latin-1 byte count tag-clear, or UTF-16
                // code-unit count | UTF16_TAG tag-set) — exactly as the flat
                // dest-latin1 param path (inc 4b) does; the inner header len is
                // then stored tagged below.
                emit_utf8_to_latin1_transcode_param(
                    body,
                    realloc_func,
                    2, // realloc align (latin1+utf16 callee, utf16-worst-case)
                    src_mem8,
                    dst_mem8,
                    dst_mem16,
                    l_old_ptr,
                    l_buf_len,
                    l_new_ptr,
                    l_transcode_base,     // flag (needs_utf16)
                    l_transcode_base + 1, // src_idx
                    l_transcode_base + 2, // dst_idx
                    l_transcode_base + 3, // byte
                    l_transcode_base + 4, // cp
                    l_transcode_base + 5, // cont
                );
            } else {
                // inner_transcode_utf16_to_latin1: caller Utf16 → callee
                // CompactUtf16 (two-phase, tag-PRODUCING). 6 scratch. 2*len,
                // align 2. Rewrites `l_buf_len` to the TAGGED output length.
                emit_utf16_to_latin1_transcode_param(
                    body,
                    realloc_func,
                    2, // realloc align (latin1+utf16 callee, utf16-worst-case)
                    src_mem16,
                    dst_mem8,
                    dst_mem16,
                    l_old_ptr,
                    l_buf_len,
                    l_new_ptr,
                    l_transcode_base,     // flag (needs_utf16)
                    l_transcode_base + 1, // src_idx
                    l_transcode_base + 2, // dst_idx
                    l_transcode_base + 3, // cu
                    l_transcode_base + 4, // cp
                    l_transcode_base + 5, // cu2
                );
            }

            // Store the transcoded out-ptr AND the NEW (possibly tagged) OUTPUT
            // length into the callee-memory inner (ptr, len) header. The len
            // store overwrites the STALE caller length the outer bulk copy left
            // — it MUST be the post-transcode `l_buf_len` so the callee reads
            // the correct (tagged, for dest-latin1) length.
            body.instruction(&Instruction::LocalGet(l_rec));
            body.instruction(&Instruction::LocalGet(l_old_ptr));
            body.instruction(&Instruction::I32Store(rec_mem_arg_ptr));
            body.instruction(&Instruction::LocalGet(l_rec));
            body.instruction(&Instruction::LocalGet(l_buf_len));
            body.instruction(&Instruction::I32Store(rec_mem_arg_len));

            continue;
        }

        // #286 5d: a nested pointer-bearing LIST PARAM (e.g. `list<list<string>>`)
        // — the inner element ITSELF carries indirections (its own strings), so a
        // verbatim deep-copy would leave those inner `(ptr, len)` pairs dangling
        // into CALLER memory and un-transcoded. Instead we deep-copy the inner
        // array into CALLEE memory, store the relocated header, and RECURSE one
        // nesting level down to patch each inner element IN-PLACE (transcode each
        // string caller→callee). The param-side mirror of the result-side
        // recursion in `emit_patch_nested_indirections`.
        //
        // Codegen-time recursion: each depth `d` gets a disjoint 5-local block at
        // `l_first_scratch + 5*d`; the transcode scratch (`l_transcode_base..`) is
        // SHARED — only the single deepest string leaf transcodes at any instant.
        // The caller sizes `l_transcode_base >= l_first_scratch + 5*max_depth`.
        //
        // Allow-set ≡ transcode-set: recurse ONLY when the inner subtree is all
        // strings AND the direction is transcodable; a nested `list<u8>` or
        // non-transcode direction falls through to the verbatim deep-copy below.
        if let IndirectionKind::List { elem } = &ind.kind {
            let sub = collect_indirections(elem, 0);
            if inner_transcode_dir && !sub.is_empty() && sub.iter().all(|s| s.is_string()) {
                let (_, inner_align) = cabi_size_align(elem);
                // `l_old_ptr` = inner array base (CALLER), `l_buf_len` = inner
                // ELEMENT count (a nested list len is the element count, never
                // tag-encoded). Guard `count * sub_elem_size` against 2^32 wrap.
                emit_overflow_guard(body, l_buf_len, *sub_elem_size);

                // Skip the inner patch if (old_ptr, count*sub_elem_size) doesn't
                // fit CALLER memory (the source) — fail-safe (matches deep-copy).
                body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
                body.instruction(&Instruction::LocalGet(l_old_ptr));
                body.instruction(&Instruction::LocalGet(l_buf_len));
                if *sub_elem_size != 1 {
                    body.instruction(&Instruction::I32Const(*sub_elem_size as i32));
                    body.instruction(&Instruction::I32Mul);
                }
                body.instruction(&Instruction::I32Add);
                body.instruction(&Instruction::MemorySize(caller_memory));
                body.instruction(&Instruction::I32Const(16));
                body.instruction(&Instruction::I32Shl);
                body.instruction(&Instruction::I32GtU);
                body.instruction(&Instruction::BrIf(0));

                // new_ptr = realloc(0, 0, inner_align, count*sub_elem_size) in
                // CALLEE memory; bulk-copy the inner array caller→callee.
                emit_checked_realloc(body, realloc_func, l_new_ptr, inner_align as i32, |b| {
                    b.instruction(&Instruction::LocalGet(l_buf_len));
                    if *sub_elem_size != 1 {
                        b.instruction(&Instruction::I32Const(*sub_elem_size as i32));
                        b.instruction(&Instruction::I32Mul);
                    }
                });

                body.instruction(&Instruction::LocalGet(l_new_ptr));
                body.instruction(&Instruction::LocalGet(l_old_ptr));
                body.instruction(&Instruction::LocalGet(l_buf_len));
                if *sub_elem_size != 1 {
                    body.instruction(&Instruction::I32Const(*sub_elem_size as i32));
                    body.instruction(&Instruction::I32Mul);
                }
                body.instruction(&Instruction::MemoryCopy {
                    dst_mem: callee_memory,
                    src_mem: caller_memory,
                });

                // Store the relocated (callee) inner-array pointer + (unchanged)
                // element count into the callee-memory header.
                body.instruction(&Instruction::LocalGet(l_rec));
                body.instruction(&Instruction::LocalGet(l_new_ptr));
                body.instruction(&Instruction::I32Store(rec_mem_arg_ptr));
                body.instruction(&Instruction::LocalGet(l_rec));
                body.instruction(&Instruction::LocalGet(l_buf_len));
                body.instruction(&Instruction::I32Store(rec_mem_arg_len));

                // RECURSE one level down: patch the inner array IN-PLACE (its
                // headers still point into CALLER memory after the bulk copy;
                // the recursion reads them, transcodes caller→callee, and writes
                // back callee pointers). Disjoint loop block at `l_first_scratch +
                // 5`; `l_transcode_base` shared. `l_old_ptr`/`l_new_ptr`/`l_buf_len`
                // (this depth) are read-only during the call (its block is +5).
                emit_param_nested_indirections(
                    body,
                    elem,
                    l_new_ptr,
                    l_buf_len,
                    *sub_elem_size,
                    l_first_scratch + 5,
                    realloc_func,
                    caller_memory,
                    callee_memory,
                    caller_encoding,
                    callee_encoding,
                    l_transcode_base,
                );

                body.instruction(&Instruction::End); // end bounds block
                continue;
            }
        }

        // DEEP-COPY verbatim (a `list<u8>` is_string == false, OR a
        // same-encoding string): realloc a CALLEE buffer + memory.copy
        // caller → callee, re-point. This CLOSES #281 — the inner buffer now
        // lives in callee memory, no longer dangling into caller memory. Keep
        // the original len.
        //
        // #272 inc 5c-b (#281 completeness): the inner `len` header is NOT
        // necessarily a byte count. For a SAME-ENCODING inner STRING it is a
        // CODE-UNIT count (UTF-16 → *2 bytes) or a tagged count (CompactUtf16 →
        // tag-aware mask/double). Mirror the RESULT-side
        // `emit_patch_nested_indirections` deep-copy byte-count + align exactly:
        //   * CompactUtf16 same-encoding string → `emit_copy_byte_count(.., true)`
        //     (also un-inflates the bounds guard the raw tagged len would trip),
        //     realloc align 2.
        //   * Utf16 same-encoding string → `len * 2`, realloc align 2.
        //   * Utf8 same-encoding string → `len * 1` (unchanged).
        //   * a nested `list<u8>`/`list<uN>` (`is_string == false`) →
        //     `len * sub_elem_size` (unchanged verbatim deep-copy).
        let inner_compact_utf16 = is_string && same_encoding_inner_compact_utf16;
        let inner_utf16 = is_string && same_encoding_inner_utf16;
        // LS-P-14: trap if the byte count would wrap mod 2^32. For a UTF-16
        // string the multiplier is 2; for the tag-aware CompactUtf16 path the
        // mask/double cannot exceed the original `len` so the *1 guard suffices.
        let overflow_mult = if inner_utf16 { 2 } else { *sub_elem_size };
        emit_overflow_guard(body, l_buf_len, overflow_mult);
        if inner_compact_utf16 {
            // bytes = (len & TAG) ? (len & !TAG)*2 : len.
            emit_copy_byte_count(body, l_buf_len, 1, true);
            body.instruction(&Instruction::LocalSet(l_buf_len));
        } else if inner_utf16 {
            body.instruction(&Instruction::LocalGet(l_buf_len));
            body.instruction(&Instruction::I32Const(2));
            body.instruction(&Instruction::I32Mul);
            body.instruction(&Instruction::LocalSet(l_buf_len));
        } else if *sub_elem_size != 1 {
            body.instruction(&Instruction::LocalGet(l_buf_len));
            body.instruction(&Instruction::I32Const(*sub_elem_size as i32));
            body.instruction(&Instruction::I32Mul);
            body.instruction(&Instruction::LocalSet(l_buf_len));
        }

        // Skip patch if (old_ptr, buf_len) doesn't fit in CALLER mem (the source
        // here) — guards garbage values triggering an unrecoverable trap.
        body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::LocalGet(l_old_ptr));
        body.instruction(&Instruction::LocalGet(l_buf_len));
        body.instruction(&Instruction::I32Add);
        body.instruction(&Instruction::MemorySize(caller_memory));
        body.instruction(&Instruction::I32Const(16));
        body.instruction(&Instruction::I32Shl);
        body.instruction(&Instruction::I32GtU);
        body.instruction(&Instruction::BrIf(0));

        // new_ptr = realloc(0, 0, align, buf_len) in CALLEE memory. align 2 for a
        // UTF-16 / CompactUtf16 inner string (the buffer may hold a UTF-16
        // payload), else 1 — matching the result-side deep-copy align choice.
        emit_checked_realloc(
            body,
            realloc_func,
            l_new_ptr,
            if inner_compact_utf16 || inner_utf16 {
                2
            } else {
                1
            },
            |b| {
                b.instruction(&Instruction::LocalGet(l_buf_len));
            },
        );

        // memory.copy new_ptr <- old_ptr (caller → callee)
        body.instruction(&Instruction::LocalGet(l_new_ptr));
        body.instruction(&Instruction::LocalGet(l_old_ptr));
        body.instruction(&Instruction::LocalGet(l_buf_len));
        body.instruction(&Instruction::MemoryCopy {
            dst_mem: callee_memory,
            src_mem: caller_memory,
        });

        // callee_mem.store(rec + offset, new_ptr). Len header left as the
        // bulk-copied original (verbatim deep-copy preserves the length).
        body.instruction(&Instruction::LocalGet(l_rec));
        body.instruction(&Instruction::LocalGet(l_new_ptr));
        body.instruction(&Instruction::I32Store(rec_mem_arg_ptr));

        body.instruction(&Instruction::End);
    }

    // i++
    body.instruction(&Instruction::LocalGet(l_i));
    body.instruction(&Instruction::I32Const(1));
    body.instruction(&Instruction::I32Add);
    body.instruction(&Instruction::LocalSet(l_i));
    body.instruction(&Instruction::Br(0));

    body.instruction(&Instruction::End); // end loop
    body.instruction(&Instruction::End); // end block
}

/// What the pointed-to buffer of an [`Indirection`] is. This is the #272 inc-5a
/// string-ness signal in type-carrying form (#286 5d-pre): a nested `string`
/// and a nested `list<u8>` BOTH lower to `Bulk{1}` (byte-granular,
/// indistinguishable in the lowered `CopyLayout`), so the emitter MUST consult
/// this before transcoding an inner buffer — transcoding an arbitrary-binary
/// `list<u8>` as if it were UTF-8 would silently corrupt it. Only
/// [`IndirectionKind::String`] buffers may be transcoded; a
/// [`IndirectionKind::List`] is raw-copied verbatim.
#[derive(Debug, Clone)]
pub(crate) enum IndirectionKind {
    /// A `string`: byte-granular and transcode-eligible.
    String,
    /// A nested `list<elem>`: pointer-bearing, NOT transcodable as bytes. The
    /// `elem` type is carried so a future depth-N recursion (#286 5d) can
    /// descend into it; in 5d-pre the leaf is still raw-copied verbatim exactly
    /// as the old `is_string == false` leaf was — behaviour is unchanged.
    ///
    /// `elem` is the 5d recursion seam: no production code path reads it yet
    /// (5d-pre is a behaviour-preserving descriptor redesign), but the 5d-pre
    /// unit test pins it for `list<list<string>>` vs `list<list<u8>>`. The
    /// `allow` is removed when 5d wires in the recursive copy.
    #[allow(dead_code)]
    List {
        elem: Box<crate::parser::ComponentValType>,
    },
}

/// One (ptr, len) indirection within an element that needs cross-memory copying
/// (currently strings and nested lists). `offset` is the byte offset of the
/// (ptr, len) pair within the element; `sub_elem_size` is the size in bytes of
/// one sub-element of the pointed-to buffer (1 for `string`/`list<u8>`, the
/// element stride for other lists).
///
/// Replaces the former `(offset, sub_elem_size, is_string)` tuple (#286 5d-pre):
/// the `kind` now CARRIES the element WIT type for a nested list, where the flat
/// tuple discarded it — the prerequisite for depth-N recursion (5d). The WIT
/// type is RECOVERABLE here, where it is still in hand, but NOT in the lowered
/// `CopyLayout` descriptor.
#[derive(Debug, Clone)]
pub(crate) struct Indirection {
    pub offset: u32,
    pub sub_elem_size: u32,
    pub kind: IndirectionKind,
}

impl Indirection {
    /// `true` iff this indirection points at a transcode-eligible `string`
    /// (the former `is_string` flag). A nested `list<_>` returns `false` and is
    /// raw-copied verbatim in every direction.
    pub(crate) fn is_string(&self) -> bool {
        matches!(self.kind, IndirectionKind::String)
    }
}

/// #286 5d: the per-indirection recurse/transcode decision, shared by BOTH the
/// result and param emitters/guards so each guard's allow-set is EXACTLY what
/// the emitter transcodes or recurses into (allow-set ≡ transcode-set). The
/// decision is DIRECTION-AGNOSTIC — it inspects only the type structure, which
/// is identical for `emit_patch_nested_indirections` (result) and
/// `emit_param_nested_indirections` (param). A leaf is depth-bounded transcodable
/// iff it is a `string` (transcoded directly) OR a nested `list<elem>` whose
/// immediate inner indirections are all strings (the depth-2 `list<list<string>>`
/// case the emitter recurses one level for). Returns `false` for a nested
/// `list<u8>` (raw-copied binary) and for deeper-than-2 nesting (whose inner
/// subtree is a `list`, not all strings) — both remain fail-loud, matching the
/// emitter's recursion guard and the async-adapter local budget (sized for
/// depth-2 on both sides).
pub(crate) fn indirection_transcodable_depth2(ind: &Indirection) -> bool {
    match &ind.kind {
        IndirectionKind::String => true,
        IndirectionKind::List { elem } => {
            let sub = collect_indirections(elem, 0);
            !sub.is_empty() && sub.iter().all(|s| s.is_string())
        }
    }
}

/// For a given element type, find every field offset that holds a (ptr, len)
/// pair that needs cross-memory copying. See [`Indirection`].
pub(crate) fn collect_indirections(
    ty: &crate::parser::ComponentValType,
    base_offset: u32,
) -> Vec<Indirection> {
    use crate::parser::ComponentValType as CVT;
    fn align_up(n: u32, a: u32) -> u32 {
        (n + a - 1) & !(a - 1)
    }
    let mut out = Vec::new();
    match ty {
        CVT::String => out.push(Indirection {
            offset: base_offset,
            sub_elem_size: 1,
            kind: IndirectionKind::String,
        }),
        CVT::List(elem) => {
            let (es, _) = cabi_size_align(elem);
            out.push(Indirection {
                offset: base_offset,
                sub_elem_size: es,
                kind: IndirectionKind::List { elem: elem.clone() },
            });
        }
        CVT::Record(fields) => {
            let mut off = 0u32;
            for (_, fty) in fields {
                let (fs, fa) = cabi_size_align(fty);
                off = align_up(off, fa);
                out.extend(collect_indirections(fty, base_offset + off));
                off += fs;
            }
        }
        CVT::Tuple(elems) => {
            let mut off = 0u32;
            for ety in elems {
                let (es, ea) = cabi_size_align(ety);
                off = align_up(off, ea);
                out.extend(collect_indirections(ety, base_offset + off));
                off += es;
            }
        }
        // Option/Result/Variant: indirections inside payloads are skipped
        // for now — supporting them needs reading the discriminant before
        // walking the body. Keep behaviour conservative until a test case
        // exercises the path.
        _ => {}
    }
    out
}

/// Scans the merged module's imports to find `[resource-rep]` and `[resource-new]`
/// function imports and records their merged function indices.
type ResourceImportMap = std::collections::HashMap<(String, String), u32>;

pub(crate) fn build_resource_import_maps(
    merged: &MergedModule,
) -> (ResourceImportMap, ResourceImportMap) {
    use wasm_encoder::EntityType;
    let mut rep_map = std::collections::HashMap::new();
    let mut new_map = std::collections::HashMap::new();
    let mut func_idx = 0u32;
    for imp in &merged.imports {
        if matches!(imp.entity_type, EntityType::Function(_)) {
            if imp.name.starts_with("[resource-rep]") {
                rep_map.insert((imp.module.clone(), imp.name.clone()), func_idx);
            } else if imp.name.starts_with("[resource-new]") {
                new_map.insert((imp.module.clone(), imp.name.clone()), func_idx);
            }
            func_idx += 1;
        }
    }
    (rep_map, new_map)
}

/// Emit Phase 0: convert borrow resource handles for each `ResourceBorrowTransfer`.
fn emit_resource_borrow_phase0(func: &mut Function, transfers: &[super::ResourceBorrowTransfer]) {
    for t in transfers {
        func.instruction(&Instruction::LocalGet(t.param_idx));
        func.instruction(&Instruction::Call(t.rep_func));
        if let Some(new_func) = t.new_func {
            // 3-component chain: rep → new handle in callee's table
            func.instruction(&Instruction::Call(new_func));
        }
        func.instruction(&Instruction::LocalSet(t.param_idx));
    }
}

/// Emit Phase R-rep: extract representations from own<T> result handles.
///
/// Calls `resource.rep(handle)` for each own result, storing the rep in
/// scratch locals starting at `scratch_base`. The original handle locals
/// are NOT modified — post_return still needs them to drop the callee's handles.
fn emit_resource_rep_results(
    func: &mut Function,
    transfers: &[super::ResourceOwnResultTransfer],
    result_base: u32,
    scratch_base: u32,
) {
    for (i, t) in transfers.iter().enumerate() {
        let local_idx = result_base + t.position;
        func.instruction(&Instruction::LocalGet(local_idx));
        func.instruction(&Instruction::Call(t.rep_func));
        func.instruction(&Instruction::LocalSet(scratch_base + i as u32));
    }
}

/// Emit Phase R-new: mint fresh handles from extracted representations.
///
/// Calls `resource.new(rep)` for each own result, reading from scratch locals
/// and storing the new handle back into the result locals.
fn emit_resource_new_results(
    func: &mut Function,
    transfers: &[super::ResourceOwnResultTransfer],
    result_base: u32,
    scratch_base: u32,
) {
    for (i, t) in transfers.iter().enumerate() {
        let local_idx = result_base + t.position;
        func.instruction(&Instruction::LocalGet(scratch_base + i as u32));
        func.instruction(&Instruction::Call(t.new_func));
        func.instruction(&Instruction::LocalSet(local_idx));
    }
}

/// #586/#599/#619: put the Canonical ABI's flat-param lifts in front of an
/// adapter body.
///
/// A lifted `char` must be a Unicode scalar value; anything in
/// 0xD800..=0xDFFF or above 0x10FFFF traps ("invalid `char` bit pattern").
/// `bool`, `u8`, `u16`, `s8`, `s16` and `flags` are normalised in place as
/// `lift_flat` does (`!= 0`, mask, sign-extend, mask to the declared labels),
/// so the callee never sees bits the caller's i32 carried beyond the type.
/// `lifts` are flat param indices, which are the adapter's own param
/// locals: every adapter class receives the caller's flat params unchanged
/// (the params-ptr convention, where they are not, yields no positions).
///
/// Spliced in after the body's local declarations, so it applies to every
/// adapter class without touching each generator, and runs before any copy,
/// transcode or call.
fn prepend_flat_param_lifts(
    body: Function,
    param_count: u32,
    lifts: &[(u32, crate::parser::FlatParamLift)],
    caller_memory: u32,
    caller_encoding: StringEncoding,
) -> Result<Function> {
    if lifts.is_empty() {
        return Ok(body);
    }
    let raw = body.into_raw_body();
    let fb = wasmparser::FunctionBody::new(wasmparser::BinaryReader::new(&raw, 0));
    let mut locals = Vec::new();
    let mut reader = fb
        .get_locals_reader()
        .map_err(|e| crate::Error::AdapterGeneration(format!("#586: adapter body locals: {e}")))?;
    for _ in 0..reader.get_count() {
        let (count, ty) = reader.read().map_err(|e| {
            crate::Error::AdapterGeneration(format!("#586: adapter body locals: {e}"))
        })?;
        let ty = match ty {
            wasmparser::ValType::I32 => wasm_encoder::ValType::I32,
            wasmparser::ValType::I64 => wasm_encoder::ValType::I64,
            wasmparser::ValType::F32 => wasm_encoder::ValType::F32,
            wasmparser::ValType::F64 => wasm_encoder::ValType::F64,
            other => {
                return Err(crate::Error::AdapterGeneration(format!(
                    "#586: unexpected adapter local type {other:?}"
                )));
            }
        };
        locals.push((count, ty));
    }
    let ops_start = reader.original_position() as usize;
    let str_scratch = param_count + locals.iter().map(|(n, _)| *n).sum::<u32>();
    if lifts
        .iter()
        .any(|(_, l)| matches!(l, crate::parser::FlatParamLift::String))
    {
        locals.push((5, wasm_encoder::ValType::I32));
    }
    let mut out = Function::new(locals);
    for &(p, lift) in lifts {
        use crate::parser::FlatParamLift as L;
        match lift {
            L::Char => {
                // trap if (x >= 0x110000) | ((x & 0xFFFFF800) == 0xD800)
                out.instruction(&Instruction::LocalGet(p));
                out.instruction(&Instruction::I32Const(0x11_0000));
                out.instruction(&Instruction::I32GeU);
                out.instruction(&Instruction::LocalGet(p));
                out.instruction(&Instruction::I32Const(0xFFFF_F800_u32 as i32));
                out.instruction(&Instruction::I32And);
                out.instruction(&Instruction::I32Const(0xD800));
                out.instruction(&Instruction::I32Eq);
                out.instruction(&Instruction::I32Or);
                out.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                out.instruction(&Instruction::Unreachable);
                out.instruction(&Instruction::End);
                continue;
            }
            L::List { align, size } => {
                emit_ptr_len_check(&mut out, p, align, caller_memory, |f| {
                    f.instruction(&Instruction::LocalGet(p + 1));
                    f.instruction(&Instruction::I64ExtendI32U);
                    f.instruction(&Instruction::I64Const(size as i64));
                    f.instruction(&Instruction::I64Mul);
                });
                continue;
            }
            L::String => {
                let align = match caller_encoding {
                    StringEncoding::Utf8 => 1,
                    StringEncoding::Utf16 | StringEncoding::Latin1 => 2,
                };
                emit_ptr_len_check(
                    &mut out,
                    p,
                    align,
                    caller_memory,
                    |f| match caller_encoding {
                        StringEncoding::Utf8 => {
                            f.instruction(&Instruction::LocalGet(p + 1));
                            f.instruction(&Instruction::I64ExtendI32U);
                        }
                        StringEncoding::Utf16 => {
                            f.instruction(&Instruction::LocalGet(p + 1));
                            f.instruction(&Instruction::I64ExtendI32U);
                            f.instruction(&Instruction::I64Const(2));
                            f.instruction(&Instruction::I64Mul);
                        }
                        StringEncoding::Latin1 => {
                            // latin1+utf16: the high bit tags utf16 (2 bytes per
                            // unit); otherwise one byte per unit.
                            f.instruction(&Instruction::LocalGet(p + 1));
                            f.instruction(&Instruction::I32Const(0x7FFF_FFFF));
                            f.instruction(&Instruction::I32And);
                            f.instruction(&Instruction::I64ExtendI32U);
                            f.instruction(&Instruction::LocalGet(p + 1));
                            f.instruction(&Instruction::I32Const(31));
                            f.instruction(&Instruction::I32ShrU);
                            f.instruction(&Instruction::I64ExtendI32U);
                            f.instruction(&Instruction::I64Shl);
                        }
                    },
                );
                emit_string_validate(
                    &mut out,
                    caller_memory,
                    caller_encoding,
                    p,
                    p + 1,
                    str_scratch,
                );
                continue;
            }
            L::Discriminant(n) => {
                // trap if x >=u n
                out.instruction(&Instruction::LocalGet(p));
                out.instruction(&Instruction::I32Const(n as i32));
                out.instruction(&Instruction::I32GeU);
                out.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                out.instruction(&Instruction::Unreachable);
                out.instruction(&Instruction::End);
                continue;
            }
            L::Bool => {
                out.instruction(&Instruction::LocalGet(p));
                out.instruction(&Instruction::I32Const(0));
                out.instruction(&Instruction::I32Ne);
            }
            L::U8 | L::U16 | L::FlagsMask(_) => {
                let mask = match lift {
                    L::U8 => 0xFF,
                    L::U16 => 0xFFFF,
                    L::FlagsMask(m) => m,
                    _ => unreachable!(),
                };
                out.instruction(&Instruction::LocalGet(p));
                out.instruction(&Instruction::I32Const(mask as i32));
                out.instruction(&Instruction::I32And);
            }
            L::S8 => {
                out.instruction(&Instruction::LocalGet(p));
                out.instruction(&Instruction::I32Extend8S);
            }
            L::S16 => {
                out.instruction(&Instruction::LocalGet(p));
                out.instruction(&Instruction::I32Extend16S);
            }
        }
        out.instruction(&Instruction::LocalSet(p));
    }
    out.raw(raw[ops_start..].iter().copied());
    Ok(out)
}

/// #599: `lift`'s pointer checks on a `(ptr, len)` in param slots `p` and
/// `p + 1`: trap unless `ptr` is a multiple of `align` and `ptr + bytes` (in
/// u64, so it cannot wrap) is within `memory`. `bytes` pushes the byte count
/// as an i64.
fn emit_ptr_len_check(
    f: &mut Function,
    p: u32,
    align: u32,
    memory: u32,
    bytes: impl Fn(&mut Function),
) {
    if align > 1 {
        f.instruction(&Instruction::LocalGet(p));
        f.instruction(&Instruction::I32Const(align as i32 - 1));
        f.instruction(&Instruction::I32And);
        f.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        f.instruction(&Instruction::Unreachable);
        f.instruction(&Instruction::End);
    }
    emit_end_probe(f, memory, |f| {
        f.instruction(&Instruction::LocalGet(p));
        f.instruction(&Instruction::I64ExtendI32U);
        bytes(f);
        f.instruction(&Instruction::I64Add);
    });
}

/// Trap unless `end` (an i64 pushed by `push_end`) is at most the size of
/// `memory`: trap if it does not fit in u32, else, when `end > 0`, load the
/// byte at `end - 1`, which traps if out of bounds. Probing instead of
/// comparing with `memory.size` keeps the check right for any page size
/// (`--memory-page-size 1` refuses `memory.size`).
fn emit_end_probe(f: &mut Function, memory: u32, push_end: impl Fn(&mut Function)) {
    push_end(f);
    f.instruction(&Instruction::I64Const(0xFFFF_FFFF));
    f.instruction(&Instruction::I64GtU);
    f.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
    f.instruction(&Instruction::Unreachable);
    f.instruction(&Instruction::End);
    push_end(f);
    f.instruction(&Instruction::I64Eqz);
    f.instruction(&Instruction::I32Eqz);
    f.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
    push_end(f);
    f.instruction(&Instruction::I64Const(1));
    f.instruction(&Instruction::I64Sub);
    f.instruction(&Instruction::I32WrapI64);
    f.instruction(&Instruction::I32Load8U(wasm_encoder::MemArg {
        offset: 0,
        align: 0,
        target: wasm_encoder::MemArgTarget::Memory(memory),
        ordering: None,
    }));
    f.instruction(&Instruction::Drop);
    f.instruction(&Instruction::End);
}

/// SR-134: decode the string at `ptr_local`/`len_local` in `memory` and
/// discard it, so invalid input traps as `load_string_from_range` does
/// (`except UnicodeError: trap()`). A same-encoding copy or a shared-memory
/// pass-through moves the bytes unchanged and would otherwise accept them.
/// Uses five scratch i32 locals from `scratch`. Latin-1 is always valid, so a
/// latin1+utf16 string is decoded only when its tag selects UTF-16.
fn emit_string_validate(
    f: &mut Function,
    memory: u32,
    enc: StringEncoding,
    ptr_local: u32,
    len_local: u32,
    scratch: u32,
) {
    let (idx, count, a, b, c) = (scratch, scratch + 1, scratch + 2, scratch + 3, scratch + 4);
    let tagged = enc == StringEncoding::Latin1;
    f.instruction(&Instruction::LocalGet(len_local));
    if tagged {
        f.instruction(&Instruction::I32Const(UTF16_TAG));
        f.instruction(&Instruction::I32And);
        f.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        f.instruction(&Instruction::LocalGet(len_local));
        f.instruction(&Instruction::I32Const(!UTF16_TAG));
        f.instruction(&Instruction::I32And);
    }
    f.instruction(&Instruction::LocalSet(count));
    f.instruction(&Instruction::I32Const(0));
    f.instruction(&Instruction::LocalSet(idx));
    f.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
    f.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
    f.instruction(&Instruction::LocalGet(idx));
    f.instruction(&Instruction::LocalGet(count));
    f.instruction(&Instruction::I32GeU);
    f.instruction(&Instruction::BrIf(1));
    let arg = |align: u32| wasm_encoder::MemArg {
        offset: 0,
        align,
        target: wasm_encoder::MemArgTarget::Memory(memory),
        ordering: None,
    };
    if enc == StringEncoding::Utf8 {
        emit_utf8_decode_codepoint(f, arg(0), ptr_local, idx, count, a, b, c);
    } else {
        emit_utf16_decode_codepoint(f, arg(1), ptr_local, idx, count, a, b, c);
    }
    f.instruction(&Instruction::Br(0));
    f.instruction(&Instruction::End);
    f.instruction(&Instruction::End);
    if tagged {
        f.instruction(&Instruction::End);
    }
}

/// #599: the Canonical ABI's `lift_flat` on the callee's single flat result,
/// the i32 on top of the stack right after `call target`. The same lifts as
/// [`prepend_flat_param_lifts`] applies to params: `bool` becomes `x != 0`,
/// `u8`/`u16` and `flags` are masked, `s8`/`s16` sign-extended, and a `char`
/// outside the Unicode scalar values or a case index at or above the case
/// count traps. `tmp` is a free i32 local; the value is left on the stack.
fn emit_flat_result_lifts(out: &mut Function, lifts: &[crate::parser::FlatParamLift], tmp: u32) {
    use crate::parser::FlatParamLift as L;
    if lifts.is_empty() {
        return;
    }
    out.instruction(&Instruction::LocalSet(tmp));
    for &lift in lifts {
        let trap_if = |out: &mut Function| {
            out.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
            out.instruction(&Instruction::Unreachable);
            out.instruction(&Instruction::End);
        };
        match lift {
            L::Char => {
                out.instruction(&Instruction::LocalGet(tmp));
                out.instruction(&Instruction::I32Const(0x11_0000));
                out.instruction(&Instruction::I32GeU);
                out.instruction(&Instruction::LocalGet(tmp));
                out.instruction(&Instruction::I32Const(0xFFFF_F800_u32 as i32));
                out.instruction(&Instruction::I32And);
                out.instruction(&Instruction::I32Const(0xD800));
                out.instruction(&Instruction::I32Eq);
                out.instruction(&Instruction::I32Or);
                trap_if(out);
            }
            L::Discriminant(n) => {
                out.instruction(&Instruction::LocalGet(tmp));
                out.instruction(&Instruction::I32Const(n as i32));
                out.instruction(&Instruction::I32GeU);
                trap_if(out);
            }
            L::Bool => {
                out.instruction(&Instruction::LocalGet(tmp));
                out.instruction(&Instruction::I32Const(0));
                out.instruction(&Instruction::I32Ne);
                out.instruction(&Instruction::LocalSet(tmp));
            }
            L::U8 | L::U16 | L::FlagsMask(_) => {
                let mask = match lift {
                    L::U8 => 0xFF,
                    L::U16 => 0xFFFF,
                    L::FlagsMask(m) => m,
                    _ => unreachable!(),
                };
                out.instruction(&Instruction::LocalGet(tmp));
                out.instruction(&Instruction::I32Const(mask as i32));
                out.instruction(&Instruction::I32And);
                out.instruction(&Instruction::LocalSet(tmp));
            }
            L::S8 | L::S16 => {
                out.instruction(&Instruction::LocalGet(tmp));
                out.instruction(&if lift == L::S8 {
                    Instruction::I32Extend8S
                } else {
                    Instruction::I32Extend16S
                });
                out.instruction(&Instruction::LocalSet(tmp));
            }
            // A list or string flattens to two values, never one.
            L::List { .. } | L::String => {}
        }
    }
    out.instruction(&Instruction::LocalGet(tmp));
}

/// #599: around every `call target` in an adapter body, check the values the
/// callee receives and returns in memory, as the Canonical ABI's lift and
/// load do: a `char` must be a Unicode scalar value, a case index must be
/// below the case count (with the selected case's payload checked in turn),
/// and each element of a list is checked the same way.
///
/// Before the call, the callee's args are spilled to fresh locals, the
/// [`crate::parser::ParamCheck`]s run against them (the params area, or flat
/// list params), and the args are pushed back. After the call, the returned
/// return-area pointer is teed into a fresh local and the result checks run
/// on it. Both read callee memory: in multi-memory the adapter has already
/// copied the values there, and under `--memory shared` it is the one memory.
/// Every synchronous adapter class gets the checks without touching each
/// generator. Trap-only: nothing is written.
///
/// Fails closed: a body that never calls `target` while checks are owed is an
/// error, not a silently unchecked adapter.
#[allow(clippy::too_many_arguments)]
fn splice_call_checks(
    body: Function,
    adapter_param_count: u32,
    callee_params: &[wasm_encoder::ValType],
    target: u32,
    param_checks: &[crate::parser::ParamCheck],
    result_checks: &[crate::parser::MemCheck],
    result_lifts: &[crate::parser::FlatParamLift],
    callee_memory: u32,
    crosses_memory: bool,
    param_encoding: StringEncoding,
    result_encoding: StringEncoding,
) -> Result<Function> {
    use crate::parser::ParamCheck;
    if param_checks.is_empty() && result_checks.is_empty() && result_lifts.is_empty() {
        return Ok(body);
    }
    let err = |e: String| crate::Error::AdapterGeneration(format!("#599: adapter body: {e}"));
    // #599 step 4 (owner decisions 2026-11-19): normalising a bool or flags
    // value in memory is a write. Under multi-memory it lands on the
    // callee-side copy (params) or the callee's return area before the
    // adapter copies it out (results). Under --memory shared those bytes are
    // the caller's, so the adapter does not write: it traps on a bool byte
    // above 1 or a flags word with undeclared bits instead. That is stricter
    // than the spec (which would lift them); every well-formed producer
    // writes 0/1 and declared bits only.
    let raw = body.into_raw_body();
    let fb = wasmparser::FunctionBody::new(wasmparser::BinaryReader::new(&raw, 0));
    let mut locals = Vec::new();
    let mut declared = 0u32;
    let mut reader = fb.get_locals_reader().map_err(|e| err(e.to_string()))?;
    for _ in 0..reader.get_count() {
        let (count, ty) = reader.read().map_err(|e| err(e.to_string()))?;
        let ty = match ty {
            wasmparser::ValType::I32 => wasm_encoder::ValType::I32,
            wasmparser::ValType::I64 => wasm_encoder::ValType::I64,
            wasmparser::ValType::F32 => wasm_encoder::ValType::F32,
            wasmparser::ValType::F64 => wasm_encoder::ValType::F64,
            other => return Err(err(format!("unexpected local type {other:?}"))),
        };
        declared += count;
        locals.push((count, ty));
    }
    // New locals: area, scratch, two per list nesting level, then one per
    // callee arg (only when param checks are owed).
    let depth = param_checks
        .iter()
        .map(|c| match c {
            ParamCheck::Area(m) => mem_check_depth(m),
            ParamCheck::FlatList { elem, .. } => 1 + mem_check_depth(elem),
        })
        .chain(std::iter::once(mem_check_depth(result_checks)))
        .max()
        .unwrap_or(0);
    let first = adapter_param_count + declared;
    let ctx = CheckLocals {
        scratch: first + 1,
        loops: first + 2,
        memory: callee_memory,
        normalise: crosses_memory,
        string_encoding: result_encoding,
        strs: first + 2 + 2 * depth,
    };
    // Params are lifted by the caller's lower, so strings in them decode in
    // the caller's encoding.
    let pctx = CheckLocals {
        string_encoding: param_encoding,
        ..ctx
    };
    let area = first;
    // 7 locals after the loop counters for `MemCheck::Str` validation.
    let args_base = first + 2 + 2 * depth + 7;
    locals.push((2 + 2 * depth + 7, wasm_encoder::ValType::I32));
    if !param_checks.is_empty() {
        for ty in callee_params {
            locals.push((1, *ty));
        }
    }
    let mut ops = fb.get_operators_reader().map_err(|e| err(e.to_string()))?;
    let mut out = Function::new(locals);
    let mut last = ops.original_position() as usize;
    let mut spliced = 0usize;
    while !ops.eof() {
        let start = ops.original_position() as usize;
        let op = ops.read().map_err(|e| err(e.to_string()))?;
        let end = ops.original_position() as usize;
        if !matches!(op, wasmparser::Operator::Call { function_index } if function_index == target)
        {
            continue;
        }
        out.raw(raw[last..start].iter().copied());
        if !param_checks.is_empty() {
            let n = callee_params.len() as u32;
            for i in (0..n).rev() {
                out.instruction(&Instruction::LocalSet(args_base + i));
            }
            for c in param_checks {
                match c {
                    ParamCheck::Area(m) => {
                        if n != 1 {
                            return Err(err(format!(
                                "params-area checks need a single params pointer, the callee takes {n}"
                            )));
                        }
                        emit_mem_checks(&mut out, m, args_base, &pctx, 0);
                    }
                    ParamCheck::FlatList {
                        ptr_slot,
                        elem_size,
                        elem,
                    } => {
                        if ptr_slot + 1 >= n {
                            return Err(err(format!(
                                "list param at flat slot {ptr_slot} is past the callee's {n} params"
                            )));
                        }
                        emit_list_loop(
                            &mut out,
                            |f| {
                                f.instruction(&Instruction::LocalGet(args_base + ptr_slot));
                            },
                            |f| {
                                f.instruction(&Instruction::LocalGet(args_base + ptr_slot + 1));
                            },
                            *elem_size,
                            elem,
                            &pctx,
                            0,
                        );
                    }
                }
            }
            for i in 0..n {
                out.instruction(&Instruction::LocalGet(args_base + i));
            }
        }
        out.raw(raw[start..end].iter().copied());
        if !result_checks.is_empty() {
            out.instruction(&Instruction::LocalTee(area));
            emit_mem_checks(&mut out, result_checks, area, &ctx, 0);
        }
        emit_flat_result_lifts(&mut out, result_lifts, area);
        last = end;
        spliced += 1;
    }
    out.raw(raw[last..].iter().copied());
    if spliced == 0 {
        return Err(err(format!(
            "value checks are owed but the body never calls the target (function {target})"
        )));
    }
    Ok(out)
}

/// Locals the check emitter uses: one scratch, and a (cursor, end) pair per
/// list nesting level starting at `loops`.
#[derive(Clone, Copy)]
struct CheckLocals {
    scratch: u32,
    loops: u32,
    memory: u32,
    /// Write normalised bool/flags values (multi-memory); otherwise trap on
    /// a value that would need normalising (--memory shared).
    normalise: bool,
    /// The lifting side's string encoding, for [`crate::parser::MemCheck::Str`].
    string_encoding: StringEncoding,
    /// Seven scratch locals for [`crate::parser::MemCheck::Str`]: the
    /// pointer, the length, and [`emit_string_validate`]'s five.
    strs: u32,
}

fn mem_check_depth(checks: &[crate::parser::MemCheck]) -> u32 {
    use crate::parser::MemCheck;
    checks
        .iter()
        .map(|c| match c {
            MemCheck::Char { .. } | MemCheck::Bool { .. } | MemCheck::FlagsMask { .. } => 0,
            MemCheck::Case { payloads, .. } => payloads
                .iter()
                .map(|(_, p)| mem_check_depth(p))
                .max()
                .unwrap_or(0),
            MemCheck::List { elem, .. } => 1 + mem_check_depth(elem),
            MemCheck::Ptr { .. } | MemCheck::Str { .. } => 0,
        })
        .max()
        .unwrap_or(0)
}

/// Loop over `len` elements of `elem_size` bytes starting at `ptr`, running
/// `elem` on each with the element's address as the base.
#[allow(clippy::too_many_arguments)]
fn emit_list_loop(
    f: &mut Function,
    ptr: impl Fn(&mut Function),
    len: impl Fn(&mut Function),
    elem_size: u32,
    elem: &[crate::parser::MemCheck],
    ctx: &CheckLocals,
    level: u32,
) {
    let cur = ctx.loops + 2 * level;
    let end = cur + 1;
    ptr(f);
    f.instruction(&Instruction::LocalTee(cur));
    len(f);
    f.instruction(&Instruction::I32Const(elem_size as i32));
    f.instruction(&Instruction::I32Mul);
    f.instruction(&Instruction::I32Add);
    f.instruction(&Instruction::LocalSet(end));
    f.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
    f.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
    f.instruction(&Instruction::LocalGet(cur));
    f.instruction(&Instruction::LocalGet(end));
    f.instruction(&Instruction::I32Eq);
    f.instruction(&Instruction::BrIf(1));
    emit_mem_checks(f, elem, cur, ctx, level + 1);
    f.instruction(&Instruction::LocalGet(cur));
    f.instruction(&Instruction::I32Const(elem_size as i32));
    f.instruction(&Instruction::I32Add);
    f.instruction(&Instruction::LocalSet(cur));
    f.instruction(&Instruction::Br(0));
    f.instruction(&Instruction::End);
    f.instruction(&Instruction::End);
}

fn emit_mem_checks(
    f: &mut Function,
    checks: &[crate::parser::MemCheck],
    base: u32,
    ctx: &CheckLocals,
    level: u32,
) {
    use crate::parser::MemCheck;
    let memory = ctx.memory;
    let scratch = ctx.scratch;
    let arg = |offset: u32| wasm_encoder::MemArg {
        offset: offset as u64,
        align: 0,
        target: wasm_encoder::MemArgTarget::Memory(memory),
        ordering: None,
    };
    let load = |f: &mut Function, offset: u32, size: u32| {
        f.instruction(&Instruction::LocalGet(base));
        match size {
            1 => f.instruction(&Instruction::I32Load8U(arg(offset))),
            2 => f.instruction(&Instruction::I32Load16U(arg(offset))),
            _ => f.instruction(&Instruction::I32Load(arg(offset))),
        };
    };
    for c in checks {
        match c {
            MemCheck::Char { offset } => {
                // trap if (x >= 0x110000) | ((x & 0xFFFFF800) == 0xD800)
                load(f, *offset, 4);
                f.instruction(&Instruction::LocalTee(scratch));
                f.instruction(&Instruction::I32Const(0x11_0000));
                f.instruction(&Instruction::I32GeU);
                f.instruction(&Instruction::LocalGet(scratch));
                f.instruction(&Instruction::I32Const(0xFFFF_F800_u32 as i32));
                f.instruction(&Instruction::I32And);
                f.instruction(&Instruction::I32Const(0xD800));
                f.instruction(&Instruction::I32Eq);
                f.instruction(&Instruction::I32Or);
                f.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                f.instruction(&Instruction::Unreachable);
                f.instruction(&Instruction::End);
            }
            MemCheck::Bool { offset } if !ctx.normalise => {
                // trap if load8_u(base + offset) > 1
                load(f, *offset, 1);
                f.instruction(&Instruction::I32Const(1));
                f.instruction(&Instruction::I32GtU);
                f.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                f.instruction(&Instruction::Unreachable);
                f.instruction(&Instruction::End);
            }
            MemCheck::FlagsMask { offset, size, mask } if !ctx.normalise => {
                // trap if the word carries a bit outside the declared labels
                load(f, *offset, *size);
                f.instruction(&Instruction::I32Const(!*mask as i32));
                f.instruction(&Instruction::I32And);
                f.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                f.instruction(&Instruction::Unreachable);
                f.instruction(&Instruction::End);
            }
            MemCheck::Bool { offset } => {
                // store8(base + offset, load8_u(base + offset) != 0)
                f.instruction(&Instruction::LocalGet(base));
                load(f, *offset, 1);
                f.instruction(&Instruction::I32Const(0));
                f.instruction(&Instruction::I32Ne);
                f.instruction(&Instruction::I32Store8(arg(*offset)));
            }
            MemCheck::FlagsMask { offset, size, mask } => {
                f.instruction(&Instruction::LocalGet(base));
                load(f, *offset, *size);
                f.instruction(&Instruction::I32Const(*mask as i32));
                f.instruction(&Instruction::I32And);
                match size {
                    1 => f.instruction(&Instruction::I32Store8(arg(*offset))),
                    2 => f.instruction(&Instruction::I32Store16(arg(*offset))),
                    _ => f.instruction(&Instruction::I32Store(arg(*offset))),
                };
            }
            MemCheck::Case {
                offset,
                size,
                count,
                payloads,
            } => {
                load(f, *offset, *size);
                f.instruction(&Instruction::I32Const(*count as i32));
                f.instruction(&Instruction::I32GeU);
                f.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                f.instruction(&Instruction::Unreachable);
                f.instruction(&Instruction::End);
                for (case, inner) in payloads {
                    load(f, *offset, *size);
                    f.instruction(&Instruction::I32Const(*case as i32));
                    f.instruction(&Instruction::I32Eq);
                    f.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                    emit_mem_checks(f, inner, base, ctx, level);
                    f.instruction(&Instruction::End);
                }
            }
            MemCheck::List {
                offset,
                elem_size,
                elem,
            } => {
                let o = *offset;
                emit_list_loop(
                    f,
                    |f| {
                        f.instruction(&Instruction::LocalGet(base));
                        f.instruction(&Instruction::I32Load(arg(o)));
                    },
                    |f| {
                        f.instruction(&Instruction::LocalGet(base));
                        f.instruction(&Instruction::I32Load(arg(o + 4)));
                    },
                    *elem_size,
                    elem,
                    ctx,
                    level,
                );
            }
            MemCheck::Ptr {
                offset,
                align,
                elem_size,
            } => {
                let (o, size) = (*offset, *elem_size);
                emit_area_ptr_check(f, base, o, *align, memory, |f| {
                    f.instruction(&Instruction::LocalGet(base));
                    f.instruction(&Instruction::I32Load(arg(o + 4)));
                    f.instruction(&Instruction::I64ExtendI32U);
                    f.instruction(&Instruction::I64Const(size as i64));
                    f.instruction(&Instruction::I64Mul);
                });
            }
            MemCheck::Str { offset } => {
                let o = *offset;
                let enc = ctx.string_encoding;
                let align = if enc == StringEncoding::Utf8 { 1 } else { 2 };
                emit_area_ptr_check(f, base, o, align, memory, |f| {
                    f.instruction(&Instruction::LocalGet(base));
                    f.instruction(&Instruction::I32Load(arg(o + 4)));
                    match enc {
                        StringEncoding::Utf8 => {
                            f.instruction(&Instruction::I64ExtendI32U);
                        }
                        StringEncoding::Utf16 => {
                            f.instruction(&Instruction::I64ExtendI32U);
                            f.instruction(&Instruction::I64Const(2));
                            f.instruction(&Instruction::I64Mul);
                        }
                        StringEncoding::Latin1 => {
                            // latin1+utf16: the tag bit selects 2 bytes per unit.
                            f.instruction(&Instruction::I32Const(0x7FFF_FFFF));
                            f.instruction(&Instruction::I32And);
                            f.instruction(&Instruction::I64ExtendI32U);
                            f.instruction(&Instruction::LocalGet(base));
                            f.instruction(&Instruction::I32Load(arg(o + 4)));
                            f.instruction(&Instruction::I32Const(31));
                            f.instruction(&Instruction::I32ShrU);
                            f.instruction(&Instruction::I64ExtendI32U);
                            f.instruction(&Instruction::I64Shl);
                        }
                    }
                });
                f.instruction(&Instruction::LocalGet(base));
                f.instruction(&Instruction::I32Load(arg(o)));
                f.instruction(&Instruction::LocalSet(ctx.strs));
                f.instruction(&Instruction::LocalGet(base));
                f.instruction(&Instruction::I32Load(arg(o + 4)));
                f.instruction(&Instruction::LocalSet(ctx.strs + 1));
                emit_string_validate(f, memory, enc, ctx.strs, ctx.strs + 1, ctx.strs + 2);
            }
        }
    }
}

/// #599 / SR-134: the `trap_if`s `load_list_from_range` and
/// `load_string_from_range` apply to a `(ptr, len)` stored at `base + offset`:
/// `ptr` must be a multiple of `align`, and `ptr + bytes` (u64, so it cannot
/// wrap) must be within `memory` (see [`emit_end_probe`]). `bytes` pushes the byte count as an i64.
fn emit_area_ptr_check(
    f: &mut Function,
    base: u32,
    offset: u32,
    align: u32,
    memory: u32,
    bytes: impl Fn(&mut Function),
) {
    let arg = wasm_encoder::MemArg {
        offset: offset as u64,
        align: 0,
        target: wasm_encoder::MemArgTarget::Memory(memory),
        ordering: None,
    };
    if align > 1 {
        f.instruction(&Instruction::LocalGet(base));
        f.instruction(&Instruction::I32Load(arg));
        f.instruction(&Instruction::I32Const(align as i32 - 1));
        f.instruction(&Instruction::I32And);
        f.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        f.instruction(&Instruction::Unreachable);
        f.instruction(&Instruction::End);
    }
    emit_end_probe(f, memory, |f| {
        f.instruction(&Instruction::LocalGet(base));
        f.instruction(&Instruction::I32Load(arg));
        f.instruction(&Instruction::I64ExtendI32U);
        bytes(f);
        f.instruction(&Instruction::I64Add);
    });
}

/// FACT-style adapter generator
pub struct FactStyleGenerator {
    #[allow(dead_code)]
    config: AdapterConfig,
}

impl FactStyleGenerator {
    /// Create a new generator with the given configuration
    pub fn new(config: AdapterConfig) -> Self {
        Self { config }
    }

    /// Generate an adapter for a specific call site
    fn generate_adapter(
        &self,
        site: &AdapterSite,
        merged: &MergedModule,
        _adapter_idx: usize,
        resource_rep_imports: &std::collections::HashMap<(String, String), u32>,
        resource_new_imports: &std::collections::HashMap<(String, String), u32>,
    ) -> Result<AdapterFunction> {
        let name = format!(
            "$adapter_{}_{}_to_{}_{}",
            site.from_component, site.from_module, site.to_component, site.to_module
        );

        // Determine adapter options based on call site
        let mut options =
            self.analyze_call_site(site, merged, resource_rep_imports, resource_new_imports);
        // #622: a pointer-carrying call within one memory still copies.
        options.copy_within_memory = !site.crosses_memory && carries_pointer_data(site);

        // Resolve how this boundary is lowered (ADR-7 path-H inc 2): the class
        // and the #304 inline-eligibility are decided together in the
        // call-lowering seam — see `adapter::call_lowering` for why the two
        // couple. `Async` never reaches here (async sites are dispatched in
        // `generate` before `generate_adapter`).
        let plan = crate::adapter::call_lowering::resolve_call_lowering_plan(
            crate::adapter::call_lowering::BoundaryFacts {
                // #622 (owner decision 2026-11-20): under `--memory shared` a
                // call that passes or returns a string or list is planned as a
                // copy within the one memory. The callee's realloc is called and
                // the data copied, as unfused and under multi, instead of the
                // callee receiving the caller's buffer.
                crosses_memory: site.crosses_memory || carries_pointer_data(site),
                // #620: differing `string-encoding` options matter only when a
                // string can cross. A char-only call between a utf8 and a utf16
                // component went to the string transcoder, which reads params 0
                // and 1 as a (ptr, len) pair, and failed validation.
                needs_transcoding: options.needs_transcoding()
                    && !site.requirements.carries_no_string,
                inline_adapters: self.config.inline_adapters,
                has_resource_rep_calls: !options.resource_rep_calls.is_empty(),
                has_resource_new_calls: !options.resource_new_calls.is_empty(),
                has_post_return: options.callee_post_return.is_some(),
                // #390: the caller may be typed differently from the callee even
                // within one memory. When it is, the Direct body is a bridge —
                // not an identity forward — and must not be inlined away.
                signatures_match: self.signatures_match(site, merged),
                has_value_checks: !site.requirements.flat_param_lifts.is_empty()
                    || !site.requirements.result_memory_checks.is_empty()
                    || !site.requirements.flat_result_lifts.is_empty()
                    || !site.requirements.param_value_checks.is_empty(),
            },
        )?;
        let class = plan.class;

        // #582: latin1+utf16 on both sides with a string is planned as a
        // same-encoding copy, which skips the deflation the Canonical ABI
        // requires. The one shape with an emitter for it is a single string
        // result through the retptr (the composed transcoding adapter, whose
        // copy step and writeback now deflate). Every other shape is refused,
        // because it would validate and hand the callee the wrong
        // representation.
        if class == AdapterClass::MemoryCopy && is_compact_utf16_both_sides_with_strings(site) {
            let target_func = self.resolve_target_function(site, merged)?;
            let callee_type_idx = merged
                .defined_func(target_func)
                .map(|f| f.type_idx)
                .unwrap_or(0);
            let routable = matches!(
                site.requirements.result_wit_types.as_slice(),
                [crate::parser::ComponentValType::String]
            ) && site.requirements.param_wit_types.iter().all(|t| {
                matches!(t, crate::parser::ComponentValType::String) || !wit_may_contain_string(t)
            });
            let caller_type_idx = self.retptr_caller_type(site, merged, callee_type_idx);
            // The flat memory-copy path deflates top-level string PARAMS
            // (its param loop). It is enough when no result carries a string,
            // no param string is nested, and params are not spilled to a
            // params area (a different emitter).
            let flat_ok = caller_type_idx.is_none()
                && site.requirements.params_area_byte_size.is_none()
                && !site
                    .requirements
                    .result_wit_types
                    .iter()
                    .any(wit_may_contain_string)
                && site.requirements.param_wit_types.iter().all(|t| {
                    matches!(t, crate::parser::ComponentValType::String)
                        || !wit_may_contain_string(t)
                })
                && site.requirements.param_wit_types.len()
                    >= site.requirements.pointer_pair_positions.len();
            let (type_idx, body) = match (routable, caller_type_idx) {
                _ if flat_ok => {
                    self.generate_memory_copy_adapter(site, merged, &options, resource_rep_imports)?
                }
                (true, Some(caller_type_idx)) => self.generate_transcoding_retptr_adapter(
                    site,
                    merged,
                    &options,
                    target_func,
                    callee_type_idx,
                    caller_type_idx,
                )?,
                _ => {
                    return Err(crate::Error::AdapterGeneration(format!(
                        "#582: the call to '{}' ({}) passes strings between two latin1+utf16 \
                         components in different memories. The Canonical ABI deflates a \
                         utf16-tagged string that fits latin1, and meld implements that only \
                         for a single string result through the retptr. Refusing rather than \
                         copying the bytes unchanged, which would give the callee the wrong \
                         representation.",
                        site.export_name, site.import_module
                    )));
                }
            };
            // #594: this path returns before the common splice below, so it
            // applies the #586 `char` check itself (found by auto-Mythos).
            let body = prepend_flat_param_lifts(
                body,
                merged
                    .types
                    .get(type_idx as usize)
                    .map_or(0, |t| t.params.len() as u32),
                &site.requirements.flat_param_lifts,
                options.caller_memory,
                options.caller_string_encoding,
            )?;
            let body = splice_call_checks(
                body,
                merged
                    .types
                    .get(type_idx as usize)
                    .map_or(0, |t| t.params.len() as u32),
                &merged
                    .defined_func(target_func)
                    .and_then(|f| merged.types.get(f.type_idx as usize))
                    .map(|t| t.params.clone())
                    .unwrap_or_default(),
                target_func,
                &site.requirements.param_value_checks,
                &site.requirements.result_memory_checks,
                &site.requirements.flat_result_lifts,
                options.callee_memory,
                options.caller_memory != options.callee_memory,
                options.caller_string_encoding,
                options.callee_string_encoding,
            )?;
            return Ok(AdapterFunction {
                name,
                type_idx,
                body,
                source_component: site.from_component,
                source_module: site.from_module,
                target_component: site.to_component,
                target_module: site.to_module,
                target_function: target_func,
                class: if flat_ok {
                    AdapterClass::MemoryCopy
                } else {
                    AdapterClass::Transcode
                },
                inline_target: None,
            });
        }

        // Generate the adapter function body for the resolved class.
        let (type_idx, body) = match class {
            AdapterClass::Transcode => self.generate_transcoding_adapter(site, merged, &options)?,
            AdapterClass::MemoryCopy => {
                self.generate_memory_copy_adapter(site, merged, &options, resource_rep_imports)?
            }
            AdapterClass::Direct => self.generate_direct_adapter(site, merged, &options)?,
            AdapterClass::Async => unreachable!(
                "async sites are dispatched before generate_adapter (see the \
                 is_async_lift branch in FactStyleGenerator::generate)"
            ),
        };
        let body = prepend_flat_param_lifts(
            body,
            merged
                .types
                .get(type_idx as usize)
                .map_or(0, |t| t.params.len() as u32),
            &site.requirements.flat_param_lifts,
            options.caller_memory,
            options.caller_string_encoding,
        )?;

        let target_function = self.resolve_target_function(site, merged)?;
        let body = splice_call_checks(
            body,
            merged
                .types
                .get(type_idx as usize)
                .map_or(0, |t| t.params.len() as u32),
            &merged
                .defined_func(target_function)
                .and_then(|f| merged.types.get(f.type_idx as usize))
                .map(|t| t.params.clone())
                .unwrap_or_default(),
            target_function,
            &site.requirements.param_value_checks,
            &site.requirements.result_memory_checks,
            &site.requirements.flat_result_lifts,
            options.callee_memory,
            options.caller_memory != options.callee_memory,
            // The param checks run on what the callee receives. A transcoding
            // adapter has already decoded (and validated) each string in the
            // caller's encoding and written it in the callee's, so a string
            // inside a list element is checked in the callee's encoding.
            // Checking the transcoded bytes in the caller's trapped on every
            // non-ASCII string (#600, r1-list_string_utf8-latin1utf16_05).
            if class == AdapterClass::Transcode {
                options.callee_string_encoding
            } else {
                options.caller_string_encoding
            },
            options.callee_string_encoding,
        )?;

        // #304: wire the caller straight to the target when the seam judged this
        // a pure identity trampoline. `inline_eligible` carries the full guard
        // (Direct + no resource conversions + no post-return); see
        // `adapter::call_lowering`, whose guard MUST stay a superset of
        // `generate_direct_adapter`'s complex-branch trigger ("#304 INVARIANT").
        let inline_target = if plan.inline_eligible {
            Some(target_function)
        } else {
            None
        };

        Ok(AdapterFunction {
            name,
            type_idx,
            body,
            source_component: site.from_component,
            source_module: site.from_module,
            target_component: site.to_component,
            target_module: site.to_module,
            target_function,
            class,
            inline_target,
        })
    }

    /// Analyze a call site to determine adapter options
    fn analyze_call_site(
        &self,
        site: &AdapterSite,
        merged: &MergedModule,
        resource_rep_imports: &std::collections::HashMap<(String, String), u32>,
        resource_new_imports: &std::collections::HashMap<(String, String), u32>,
    ) -> AdapterOptions {
        let mut options = AdapterOptions::default();

        // Determine memory indices
        // In shared memory mode, all components use memory 0
        // In multi-memory mode, each component gets its own memory
        // #515: memory and realloc come from the SAME canonical option set
        // (`canon lower` for the caller, `canon lift` for the callee) when it
        // traces; otherwise from the per-module maps, as a pair. Never a traced
        // realloc with an untraced memory (allocate in one, copy into another).
        let traced = |comp: usize, a: Option<crate::resolver::ResolvedAlloc>| {
            let a = a?;
            let mem = *merged
                .memory_index_map
                .get(&(comp, a.memory.0, a.memory.1))?;
            let re = match a.realloc {
                None => None,
                Some((m, l)) => Some(*merged.function_index_map.get(&(comp, m, l))?),
            };
            Some((mem, re))
        };
        let module_pair = |comp: usize, module: usize| {
            (
                merged.memory_index_map.get(&(comp, module, 0)).copied(),
                merged.realloc_map.get(&(comp, module)).copied(),
            )
        };
        // A memory-only traced set (the side that does not allocate) keeps its
        // traced memory; its realloc comes from the module's map only when the
        // module's memory IS that memory, so the pair stays coherent.
        let side = |comp: usize,
                    module: usize,
                    alloc: Option<crate::resolver::ResolvedAlloc>,
                    fallback: Option<crate::resolver::ResolvedAlloc>|
         -> (u32, Option<u32>, bool) {
            let (mod_mem, mod_re) = module_pair(comp, module);
            if let Some((mem, re)) = traced(comp, alloc) {
                let re = re.or(if Some(mem) == mod_mem { mod_re } else { None });
                return (mem, re, false);
            }
            // Heuristic unanimous pair (untraced sites): may replace the
            // module's realloc only when it names the memory the module uses.
            if let Some((fmem, fre)) = traced(comp, fallback)
                && Some(fmem) == mod_mem
                && fre.is_some()
            {
                return (fmem, fre, false);
            }
            (mod_mem.unwrap_or(0), mod_re, mod_mem.is_none())
        };
        let (cm, cr, cu) = side(
            site.from_component,
            site.from_module,
            site.requirements.caller_alloc,
            site.requirements.caller_alloc_fallback,
        );
        let (em, er, eu) = side(
            site.to_component,
            site.to_module,
            site.requirements.callee_alloc,
            None,
        );
        options.caller_memory = cm;
        options.caller_realloc = cr;
        options.callee_memory = em;
        options.callee_realloc = er;
        options.memory_unresolved = cu || eu;

        // Use canonical options from the resolver if available, fall back to UTF-8
        options.caller_string_encoding = site
            .requirements
            .caller_encoding
            .map(canon_to_string_encoding)
            .unwrap_or(StringEncoding::Utf8);
        options.callee_string_encoding = site
            .requirements
            .callee_encoding
            .map(canon_to_string_encoding)
            .unwrap_or(StringEncoding::Utf8);

        // Detect whether the target function returns a (ptr, len) pair.
        // Look up the target function's type in the merged module and check
        // if the result signature is exactly [I32, I32].
        if let Some(&merged_func_idx) = merged.function_index_map.get(&(
            site.to_component,
            site.to_module,
            site.export_func_idx,
        )) && let Some(func) = merged.defined_func(merged_func_idx)
            && let Some(func_type) = merged.types.get(func.type_idx as usize)
            && func_type.results.len() == 2
            && func_type.results[0] == wasm_encoder::ValType::I32
            && func_type.results[1] == wasm_encoder::ValType::I32
        {
            options.returns_pointer_pair = true;
        }

        // Populate post-return from canonical data (remap to merged index).
        // callee_post_return is pre-decomposed to (module_idx, module_local_func_idx)
        // by the resolver, so we can look up directly in function_index_map.
        if let Some((pr_mod_idx, pr_local_idx)) = site.requirements.callee_post_return
            && let Some(&merged_pr_idx) =
                merged
                    .function_index_map
                    .get(&(site.to_component, pr_mod_idx, pr_local_idx))
        {
            options.callee_post_return = Some(merged_pr_idx);
        }

        // Resolve resource BORROW params → [resource-rep] merged function indices.
        //
        // Per the canonical ABI spec, `borrow<T>` params where T is defined by
        // the callee receive the representation (raw pointer), not the handle.
        // The adapter must call resource.rep(handle) → rep for these.
        //
        // `own<T>` params receive the handle directly — the callee's core
        // function calls from_handle/resource.rep internally, so the adapter
        // must NOT convert them (that would cause double conversion).
        //
        for op in &site.requirements.resource_params {
            if op.is_owned {
                continue; // own<T>: callee handles conversion internally
            }

            if op.callee_defines_resource {
                // Callee defines the resource — convert handle→rep.
                // Skip if upstream adapter already converted (avoids double resource.rep).
                if !op.caller_already_converted {
                    // If the caller has a handle table for THIS specific
                    // resource, use ht_rep to extract rep from the memory-
                    // pointer handle. Otherwise use canonical resource.rep.
                    let (iface, rn_opt) =
                        parse_resource_import(&op.import_module, &op.import_field);
                    let rep_func = rn_opt
                        .as_deref()
                        .and_then(|rn| {
                            merged
                                .handle_tables
                                .get(&(site.from_component, iface.to_string(), rn.to_string()))
                                .map(|ht| ht.rep_func)
                        })
                        .or_else(|| {
                            resource_rep_imports
                                .get(&(op.import_module.clone(), op.import_field.clone()))
                                .copied()
                        });
                    // Option A Phase 3: when the callee ALSO has its own ht
                    // for the same resource (post-Phase-1 per-component-ht),
                    // bridge by also calling callee.ht_new(rep) so the
                    // value lands in callee's namespace. Without this the
                    // caller's memory-pointer handle would be deref'd by
                    // callee in CALLEE's memory at that offset → garbage
                    // (the resource_with_lists symptom). Match callee's ht
                    // by resource_name only (caller iface may differ from
                    // callee iface via `use` aliasing).
                    // Only bridge when ALL of:
                    //   - caller and callee are different components
                    //   - caller has its OWN ht for the resource (the
                    //     caller's rep_func came from the ht lookup, not
                    //     the canonical [resource-rep] fallback)
                    //   - callee has its own ht too
                    // Without ALL three, the bridge double-translates or
                    // converts canonical handles to memory pointers,
                    // either of which corrupts the value.
                    let caller_has_ht = rn_opt.as_deref().is_some_and(|rn| {
                        merged
                            .handle_tables
                            .iter()
                            .any(|((c, _, r), _)| *c == site.from_component && r == rn)
                    });
                    // For `[method]/[static]/[constructor]` exported by a
                    // component that LOCALLY defines the resource, the
                    // wit-bindgen cabi expects arg0 to be the REP (memory
                    // pointer to `_ThingRep<T>`). Adding callee.new would
                    // mint a fresh slot in callee's ht; the slot's address
                    // gets passed as arg0; the deref reads 4 bytes at the
                    // slot (the just-stored rep) but Option's discriminant
                    // is the LOW BYTE of that rep — 0 for typical aligned
                    // box pointers → Option::unwrap on None.
                    //
                    // For top-level functions or when the callee just uses
                    // the resource (not locally defines it), the cabi
                    // treats arg0 as a HANDLE — keep callee.new so the
                    // value lands in callee's namespace.
                    let is_method_like = site.import_name.starts_with("[method]")
                        || site.import_name.starts_with("[static]")
                        || site.import_name.starts_with("[constructor]");
                    let callee_new_func = if site.from_component != site.to_component
                        && caller_has_ht
                        && !is_method_like
                    {
                        rn_opt.as_deref().and_then(|rn| {
                            merged
                                .handle_tables
                                .iter()
                                .find(|((c, _, r), _)| *c == site.to_component && r == rn)
                                .map(|(_, ht)| ht.new_func)
                        })
                    } else {
                        None
                    };
                    if let Some(rep_func) = rep_func {
                        if let Some(new_func) = callee_new_func {
                            log::info!(
                                "borrow bridge: rn={:?} from={} to={} caller_rep={} callee_new={}",
                                rn_opt,
                                site.from_component,
                                site.to_component,
                                rep_func,
                                new_func,
                            );
                        }
                        options
                            .resource_rep_calls
                            .push(super::ResourceBorrowTransfer {
                                param_idx: op.flat_idx,
                                rep_func,
                                new_func: callee_new_func,
                            });
                    }
                }
            } else {
                // 3-component case: callee doesn't define the resource.
                // Use caller's [resource-rep] + callee's [resource-new].
                let resource_name = op
                    .import_field
                    .strip_prefix("[resource-rep]")
                    .unwrap_or(&op.import_field);

                // Primary: per-component map from MergedModule
                let caller_rep_func = merged
                    .resource_rep_by_component
                    .get(&(site.from_component, resource_name.to_string()))
                    .copied()
                    .or_else(|| {
                        // Fallback: find any [resource-rep] for this resource name
                        // that isn't the callee's (different component index).
                        merged
                            .resource_rep_by_component
                            .iter()
                            .find(|((comp, rn), _)| {
                                rn == resource_name && *comp != site.to_component
                            })
                            .map(|(_, &idx)| idx)
                    })
                    .or_else(|| {
                        // Last resort: flat map with different module heuristic
                        resource_rep_imports
                            .iter()
                            .find(|((module, field), _)| {
                                field.ends_with(resource_name)
                                    && field.starts_with("[resource-rep]")
                                    && *module != op.import_module
                            })
                            .map(|(_, &idx)| idx)
                    });

                // For re-exporter callees with handle tables, use ht_new
                // which returns memory-pointer handles that wit-bindgen expects.
                // Look up by (to_component, iface, resource_name) so multi-resource
                // re-exporters route per-resource, not per-component.
                let (callee_iface, _) = parse_resource_import(&op.import_module, &op.import_field);
                let callee_new_func = merged
                    .handle_tables
                    .get(&(
                        site.to_component,
                        callee_iface.to_string(),
                        resource_name.to_string(),
                    ))
                    .map(|ht| ht.new_func)
                    .or_else(|| {
                        merged
                            .resource_new_by_component
                            .get(&(site.to_component, resource_name.to_string()))
                            .copied()
                    })
                    .or_else(|| {
                        let new_field = op.import_field.replace("[resource-rep]", "[resource-new]");
                        resource_new_imports
                            .get(&(op.import_module.clone(), new_field))
                            .copied()
                    });

                // Distinguish two sub-cases of the 3-component branch:
                //
                // (a) Callee's exported function is a `[method]/[static]/
                //     [constructor]` on a resource the callee LOCALLY
                //     DEFINES via its own ht. wit-bindgen's `_export_*_cabi`
                //     wraps the rep in `_ThingRep<T>` and the cabi expects
                //     arg0 to be the REP (memory pointer). Emit
                //     `caller.rep` ONLY — callee.new would mint a new
                //     slot whose address gets passed as the rep, and the
                //     deref reads adjacent fresh memory → Option=None.
                //     This is the resource_with_lists `[method]thing.foo`
                //     case where the re-exporter classification masks the
                //     fact that the cabi still uses _ThingRep wrapping.
                //
                // (b) Top-level functions (no `[method]/[static]/
                //     [constructor]` prefix) taking borrow<T> on a
                //     `use`d resource. wit-bindgen's cabi calls
                //     `Float::from_handle(arg0 as u32)` and treats arg0 as
                //     a HANDLE. Emit `caller.rep + callee.new` so the
                //     value lands in callee's namespace as a fresh slot
                //     index the callee can pass back across downstream
                //     adapters. This is the resource_floats `add` case.
                //
                // Discriminator: function name prefix. Methods/statics/
                // constructors → case (a); top-level → case (b). Combined
                // with a sanity check that the callee has SOME ht for the
                // resource_name (so the rep-only path has somewhere
                // sensible to derive the rep from).
                let is_method_like = site.import_name.starts_with("[method]")
                    || site.import_name.starts_with("[static]")
                    || site.import_name.starts_with("[constructor]");
                let callee_has_any_ht = merged
                    .handle_tables
                    .iter()
                    .any(|((c, _, r), _)| *c == site.to_component && r == resource_name);
                let new_func_for_emit = if is_method_like && callee_has_any_ht {
                    None
                } else {
                    callee_new_func
                };
                if let Some(rep_func) = caller_rep_func {
                    options
                        .resource_rep_calls
                        .push(super::ResourceBorrowTransfer {
                            param_idx: op.flat_idx,
                            rep_func,
                            new_func: new_func_for_emit,
                        });
                } else {
                    log::warn!(
                        "3-component borrow: no caller [resource-rep] for '{}' \
                         (from_comp={}, to_comp={})",
                        resource_name,
                        site.from_component,
                        site.to_component,
                    );
                }
            }
        }

        // Resolve own<T> results that need [resource-rep] + [resource-new].
        //
        // Three cases:
        // 1. callee_defines_resource=false (3-component): caller and callee
        //    have separate tables, bridge via callee.rep + caller.new.
        // 2. callee_defines_resource=true AND both caller+callee have their
        //    own ht (post-Option-A-Phase-1): bridge via callee.ht_rep +
        //    caller.ht_new so the handle ends up in caller's namespace
        //    (memory-pointer in caller's memory). Without this bridge,
        //    caller stores callee's memory-pointer handle but later passes
        //    it back to callee for method calls — works for callee but
        //    breaks for any caller-side _resource_rep call (cross-memory
        //    deref of leaf-allocated rep in intermediate's memory →
        //    Option::unwrap on garbage).
        // 3. callee_defines_resource=true AND no caller ht: pass through
        //    (the wrapper's canon lift handles conversion).
        for op in &site.requirements.resource_results {
            if !op.is_owned {
                continue;
            }
            if op.callee_defines_resource {
                // Case 2 vs 3: only emit a bridge when BOTH sides have ht
                // for the same (iface, rn). Match by resource_name across
                // both sides (caller's iface may differ from callee's via
                // `use` aliasing).
                let resource_name = op
                    .import_field
                    .strip_prefix("[resource-new]")
                    .or_else(|| op.import_field.strip_prefix("[resource-rep]"))
                    .unwrap_or(&op.import_field);
                let callee_ht = merged
                    .handle_tables
                    .iter()
                    .find(|((c, _, r), _)| *c == site.to_component && r == resource_name)
                    .map(|(_, ht)| (ht.rep_func, ht.new_func));
                let caller_ht = merged
                    .handle_tables
                    .iter()
                    .find(|((c, _, r), _)| *c == site.from_component && r == resource_name)
                    .map(|(_, ht)| (ht.rep_func, ht.new_func));
                if let (Some((rep_func, _)), Some((_, new_func))) = (callee_ht, caller_ht) {
                    log::info!(
                        "own<T> bridge: resource '{}' from comp {} (callee) → comp {} (caller); rep={} new={}",
                        resource_name,
                        site.to_component,
                        site.from_component,
                        rep_func,
                        new_func,
                    );
                    options
                        .resource_new_calls
                        .push(super::ResourceOwnResultTransfer {
                            position: op.flat_idx,
                            byte_offset: op.byte_offset,
                            rep_func,
                            new_func,
                        });
                }
                continue;
            }
            let resource_name = op
                .import_field
                .strip_prefix("[resource-new]")
                .unwrap_or(&op.import_field);

            // Caller's [resource-new] (rep → caller handle)
            let new_func = merged
                .resource_new_by_component
                .get(&(site.from_component, resource_name.to_string()))
                .copied()
                .or_else(|| {
                    resource_new_imports
                        .get(&(op.import_module.clone(), op.import_field.clone()))
                        .copied()
                });

            // Callee's [resource-rep] (callee handle → rep).
            // For re-exporter callees with handle tables, use ht_rep —
            // per-resource lookup so multi-resource re-exporters work.
            let (callee_iface_r, _) = parse_resource_import(&op.import_module, &op.import_field);
            let rep_field = format!("[resource-rep]{}", resource_name);
            let rep_func = merged
                .handle_tables
                .get(&(
                    site.to_component,
                    callee_iface_r.to_string(),
                    resource_name.to_string(),
                ))
                .map(|ht| ht.rep_func)
                .or_else(|| {
                    merged
                        .resource_rep_by_component
                        .get(&(site.to_component, resource_name.to_string()))
                        .copied()
                })
                .or_else(|| {
                    resource_rep_imports
                        .get(&(op.import_module.clone(), rep_field.clone()))
                        .copied()
                });

            if let (Some(rep_func), Some(new_func)) = (rep_func, new_func) {
                options
                    .resource_new_calls
                    .push(super::ResourceOwnResultTransfer {
                        position: op.flat_idx,
                        byte_offset: op.byte_offset,
                        rep_func,
                        new_func,
                    });
            } else if let Some(new_func) = new_func {
                log::warn!(
                    "own<T> result transfer: no callee [resource-rep] for '{}' \
                     (from={}, to={}), falling back to new-only",
                    resource_name,
                    site.from_component,
                    site.to_component,
                );
                // Fallback: use new_func as both rep and new (may be wrong but
                // avoids a hard failure for fixtures that don't need rep)
                options
                    .resource_new_calls
                    .push(super::ResourceOwnResultTransfer {
                        position: op.flat_idx,
                        byte_offset: op.byte_offset,
                        rep_func: new_func,
                        new_func,
                    });
            }
        }

        // Resolve inner resource handles from param copy layouts.
        // When list elements contain borrow<T>, the adapter must convert
        // each handle after bulk-copying the list data to callee memory.
        // Each inner resource carries its own pre-resolved (module, field)
        // for the matching [resource-rep] import (filled in by the
        // resolver via the callee's resource_type_to_import map). Using
        // that lookup ensures the right rep_func per resource type even
        // when the callee imports multiple resources — the previous
        // `.values().next()` heuristic picked an arbitrary first match
        // and silently routed handle A through resource B's rep_func.
        for layout in &site.requirements.param_copy_layouts {
            if let crate::resolver::CopyLayout::Elements {
                inner_resources, ..
            } = layout
            {
                for inner in inner_resources {
                    if inner.is_owned {
                        continue; // own<T> in lists — callee handles internally
                    }
                    let rep_func = inner
                        .rep_import
                        .as_ref()
                        .and_then(|key| resource_rep_imports.get(key).copied());
                    if let Some(rep_func) = rep_func {
                        options
                            .inner_resource_fixups
                            .push(super::InnerResourceFixup {
                                byte_offset: inner.byte_offset,
                                rep_func,
                                guards: inner.guards.clone(),
                            });
                    } else {
                        log::warn!(
                            "inner-list borrow at offset {} (resource_type_id={}): \
                             no [resource-rep] import resolved — skipping fixup. \
                             from={} to={} import_name={:?}",
                            inner.byte_offset,
                            inner.resource_type_id,
                            site.from_component,
                            site.to_component,
                            site.import_name,
                        );
                    }
                }
            }
        }

        // Resolve resource handles inside the params-ptr buffer.
        // For borrow<T> where callee defines T, the adapter must convert
        // handle → rep at the byte offset within the buffer.
        for op in &site.requirements.params_area_resource_positions {
            if op.is_owned {
                continue; // own<T>: callee calls resource.rep internally
            }

            if op.callee_defines_resource {
                // 2-component: use callee's [resource-rep]
                if let Some(&rep_func) =
                    resource_rep_imports.get(&(op.import_module.clone(), op.import_field.clone()))
                {
                    options
                        .params_area_borrow_fixups
                        .push(super::ParamsAreaResourceFixup {
                            byte_offset: op.byte_offset,
                            rep_func,
                            is_owned: false,
                        });
                }
            }
            // 3-component chains for params-area borrows could be added here
        }

        options
    }

    /// Generate a simple direct call adapter (no memory crossing)
    /// The merged type index of the caller's **lowered import** — the type the
    /// caller's `call` instruction is validated against.
    ///
    /// This is not interchangeable with the callee's lifted export type. The
    /// canonical ABI puts the two sides on different conventions whenever a
    /// value exceeds a flattening limit (#390), so any adapter the caller calls
    /// must be typed from HERE, not from the callee.
    fn caller_import_type_idx(&self, site: &AdapterSite, merged: &MergedModule) -> Option<u32> {
        site.import_func_type_idx.and_then(|local_ti| {
            merged
                .type_index_map
                .get(&(site.from_component, site.from_module, local_ti))
                .copied()
        })
    }

    /// Do the caller's lowered import and the callee's lifted export have the
    /// identical core signature? Feeds the #304 inline guard via
    /// [`call_lowering::BoundaryFacts::signatures_match`] (#390).
    ///
    /// Unknown caller type ⇒ `true`: the pre-#390 assumption, kept so sites the
    /// resolver could not type (`import_func_type_idx: None`) behave exactly as
    /// before rather than newly hard-failing.
    fn signatures_match(&self, site: &AdapterSite, merged: &MergedModule) -> bool {
        let Ok(target_func) = self.resolve_target_function(site, merged) else {
            return true;
        };
        let callee_ti = merged
            .defined_func(target_func)
            .map(|f| f.type_idx)
            .unwrap_or(0);
        match self.caller_import_type_idx(site, merged) {
            Some(caller_ti) if caller_ti == callee_ti => true,
            // Distinct type indices can still be structurally identical (the
            // merged type section is not deduplicated across inputs); compare
            // the signatures, not the indices.
            Some(caller_ti) => {
                match (
                    merged.types.get(caller_ti as usize),
                    merged.types.get(callee_ti as usize),
                ) {
                    (Some(a), Some(b)) => a.params == b.params && a.results == b.results,
                    _ => true,
                }
            }
            None => true,
        }
    }

    fn generate_direct_adapter(
        &self,
        site: &AdapterSite,
        merged: &MergedModule,
        options: &AdapterOptions,
    ) -> Result<(u32, Function)> {
        let target_func = self.resolve_target_function(site, merged)?;

        // Find the target function's type (convert wasm index to array position)
        let type_idx = merged
            .defined_func(target_func)
            .map(|f| f.type_idx)
            .unwrap_or(0);

        // #390: same memory does NOT imply the same signature. When the caller's
        // lowered import differs from the callee's lifted export, forwarding the
        // params verbatim emits a body that does not match the type the caller
        // calls — a module that fails `wasm-tools validate`. Bridge instead.
        if !self.signatures_match(site, merged) {
            return self.generate_same_memory_bridge(site, merged, options, target_func, type_idx);
        }

        let func_type = merged.types.get(type_idx as usize);
        let param_count = func_type.map(|t| t.params.len()).unwrap_or(0);
        let result_count = func_type.map(|t| t.results.len()).unwrap_or(0);
        let result_types: Vec<wasm_encoder::ValType> =
            func_type.map(|t| t.results.clone()).unwrap_or_default();

        let has_post_return = options.callee_post_return.is_some();
        let has_resource_ops = !options.resource_rep_calls.is_empty();
        let has_result_resource_ops = !options.resource_new_calls.is_empty();
        let needs_result_locals = (has_post_return || has_result_resource_ops) && result_count > 0;
        let scratch_count = options.resource_new_calls.len();

        if has_resource_ops || has_result_resource_ops || (has_post_return && result_count > 0) {
            let mut locals: Vec<(u32, wasm_encoder::ValType)> = Vec::new();
            let result_base = param_count as u32;
            if needs_result_locals {
                locals.extend(result_types.iter().map(|t| (1u32, *t)));
            }
            // Scratch locals for intermediate rep values (one i32 per own<T> result)
            let scratch_base = result_base + result_count as u32;
            if scratch_count > 0 {
                locals.extend(std::iter::repeat_n(
                    (1u32, wasm_encoder::ValType::I32),
                    scratch_count,
                ));
            }
            let mut func = Function::new(locals);

            // Phase 0: Convert borrow resource handles
            emit_resource_borrow_phase0(&mut func, &options.resource_rep_calls);

            for i in 0..param_count {
                func.instruction(&Instruction::LocalGet(i as u32));
            }
            func.instruction(&Instruction::Call(target_func));

            if needs_result_locals {
                // Save results to locals (pop in reverse order)
                for i in (0..result_count).rev() {
                    func.instruction(&Instruction::LocalSet(result_base + i as u32));
                }

                // Phase R-rep: extract representations while handles are still alive
                emit_resource_rep_results(
                    &mut func,
                    &options.resource_new_calls,
                    result_base,
                    scratch_base,
                );

                // Call post-return with original handles (drops callee's handles)
                if has_post_return {
                    for i in 0..result_count {
                        func.instruction(&Instruction::LocalGet(result_base + i as u32));
                    }
                    func.instruction(&Instruction::Call(options.callee_post_return.unwrap()));
                }

                // Phase R-new: mint fresh handles from reps
                emit_resource_new_results(
                    &mut func,
                    &options.resource_new_calls,
                    result_base,
                    scratch_base,
                );

                // Push saved results back onto stack
                for i in 0..result_count {
                    func.instruction(&Instruction::LocalGet(result_base + i as u32));
                }
            } else if has_post_return {
                func.instruction(&Instruction::Call(options.callee_post_return.unwrap()));
            }

            func.instruction(&Instruction::End);
            Ok((type_idx, func))
        } else {
            // Simple trampoline (no post-return or no results).
            //
            // #304 INVARIANT: when `callee_post_return.is_none()` (and no
            // resource ops — guaranteed here by the enclosing `if`), this body
            // is a *pure identity forward* — exactly `local.get 0..N; call
            // target; end`. `generate_adapter`'s inline guard relies on that to
            // wire the caller straight to the target and drop this thunk. If you
            // add ANY instruction below for the post-return-free case (a trap, a
            // result fixup, anything), you MUST extend that guard
            // (`callee_post_return.is_none()` etc.) or the inlined path will
            // silently diverge from the thunk. Keep the two in lockstep.
            let mut func = Function::new([]);

            for i in 0..param_count {
                func.instruction(&Instruction::LocalGet(i as u32));
            }
            func.instruction(&Instruction::Call(target_func));

            if has_post_return {
                func.instruction(&Instruction::Call(options.callee_post_return.unwrap()));
            }

            func.instruction(&Instruction::End);
            Ok((type_idx, func))
        }
    }

    /// #390 — bridge a **same-memory** boundary whose caller and callee disagree
    /// on the calling convention.
    ///
    /// `--memory shared` makes every boundary `Direct`, and the `Direct` path
    /// used to assume "same memory" meant "same signature". It does not. The
    /// canonical ABI switches a side to an indirect convention whenever a value
    /// exceeds a flattening limit, so a record travelling through linear memory
    /// leaves the two sides typed differently:
    ///
    /// ```text
    ///   caller (lowered): (params..., retptr: i32) -> ()
    ///   callee (lifted):  (params...)              -> i32   ; return-area ptr
    /// ```
    ///
    /// Forwarding the params verbatim (the pre-#390 body) emits a function whose
    /// body does not match the type the caller calls — the fused module then
    /// fails `wasm-tools validate` with a stack/type-discipline error, and meld
    /// exits 0. This emits the missing bridge instead, typed as the CALLER:
    /// call the callee, then copy its return area to the caller's `retptr`.
    ///
    /// The copy is a plain `memory.copy` because both sides are in ONE memory —
    /// no `cabi_realloc`, no pointer fixup. That is what makes this a different
    /// (and much smaller) emitter than [`Self::generate_retptr_adapter`], which
    /// exists for the cross-memory case and cannot be reused here.
    ///
    /// Anything this cannot bridge **hard-fails**. A same-memory flat copy is
    /// only sound when the return area is self-contained: an indirection inside
    /// the results, or a `post-return` that would free what they point at,
    /// needs a deep copy this does not do. Loud beats silent (#360/#361).
    fn generate_same_memory_bridge(
        &self,
        site: &AdapterSite,
        merged: &MergedModule,
        options: &AdapterOptions,
        target_func: u32,
        callee_type_idx: u32,
    ) -> Result<(u32, Function)> {
        let caller_type_idx = self.caller_import_type_idx(site, merged).ok_or_else(|| {
            crate::Error::AdapterGeneration(format!(
                "#390: same-memory boundary '{}' has no resolvable caller import type",
                site.import_name
            ))
        })?;
        let unbridgeable = |why: &str| {
            crate::Error::AdapterGeneration(format!(
                "#390: cannot fuse the same-memory call to '{}' ({}): {}. The caller's lowered \
                 import and the callee's lifted export use different calling conventions, and \
                 meld only bridges the self-contained return-area case within one memory. \
                 Fuse with `--memory multi` (the cross-memory adapter handles this shape) or \
                 file the signature pair on meld#390.",
                site.export_name, site.import_module, why
            ))
        };

        let caller_t = merged
            .types
            .get(caller_type_idx as usize)
            .ok_or_else(|| unbridgeable("caller type index out of range"))?;
        let callee_t = merged
            .types
            .get(callee_type_idx as usize)
            .ok_or_else(|| unbridgeable("callee type index out of range"))?;

        // The one mismatch the canonical ABI can produce on a same-memory,
        // same-encoding boundary: the caller carries a trailing return-area
        // pointer the callee returns instead. Params are flattened identically
        // on both sides, so they must agree pairwise.
        let callee_params = callee_t.params.len();
        let is_retptr_shape = caller_t.params.len() == callee_params + 1
            && caller_t.params[..callee_params] == callee_t.params[..]
            && caller_t.params.last() == Some(&wasm_encoder::ValType::I32)
            && caller_t.results.is_empty()
            && callee_t.results.as_slice() == [wasm_encoder::ValType::I32];
        if !is_retptr_shape {
            return Err(unbridgeable(&format!(
                "unsupported signature pair caller {:?}->{:?} vs callee {:?}->{:?}",
                caller_t.params, caller_t.results, callee_t.params, callee_t.results
            )));
        }

        // A flat return-area copy silently loses anything the results only point
        // at, and `post-return` would free it out from under the caller.
        if options.callee_post_return.is_some() {
            return Err(unbridgeable(
                "the callee declares a post-return, which would free the return area's \
                 indirections after a flat copy",
            ));
        }
        // A borrowed handle among the params becomes the rep before the call, as
        // in `generate_direct_adapter`. A handle in the results would have to be
        // converted inside the return area, which this does not do.
        if !options.resource_new_calls.is_empty() {
            return Err(unbridgeable(
                "the results carry resource handle conversions",
            ));
        }
        if !site.requirements.result_pointer_pair_offsets.is_empty()
            || !site
                .requirements
                .conditional_result_pointer_pairs
                .is_empty()
        {
            return Err(unbridgeable(
                "the results carry (ptr, len) indirections, which need a deep copy",
            ));
        }
        let area_size = site.requirements.return_area_byte_size.ok_or_else(|| {
            unbridgeable("the callee's return-area size is unknown to the resolver")
        })?;

        // (dst, src, len) is `memory.copy`'s operand order, so pushing the
        // caller's retptr FIRST lets the callee's returned pointer land as `src`
        // straight off the call — no scratch local.
        let retptr_local = callee_params as u32;
        let mut func = Function::new([]);
        emit_resource_borrow_phase0(&mut func, &options.resource_rep_calls);
        func.instruction(&Instruction::LocalGet(retptr_local));
        for i in 0..callee_params {
            func.instruction(&Instruction::LocalGet(i as u32));
        }
        func.instruction(&Instruction::Call(target_func));
        func.instruction(&Instruction::I32Const(area_size as i32));
        func.instruction(&Instruction::MemoryCopy {
            dst_mem: options.caller_memory,
            src_mem: options.callee_memory,
        });
        func.instruction(&Instruction::End);

        Ok((caller_type_idx, func))
    }

    /// The canonical ABI uses the retptr convention when flat results exceed
    /// `MAX_FLAT_RESULTS`: the lowered caller takes a trailing `retptr: i32` and
    /// returns nothing; the lifted callee returns the return-area pointer. The
    /// retptr adapter ALWAYS copies that return area across memories (bulk, or
    /// slot by slot when it holds pointers), so this one predicate both selects
    /// the emitter and tells the #515 gate a memory is needed.
    fn is_retptr_call(
        caller_param_count: usize,
        callee_param_count: usize,
        caller_result_count: usize,
        callee_result_count: usize,
        callee_first_result: Option<&wasm_encoder::ValType>,
    ) -> bool {
        caller_param_count > callee_param_count
            && caller_result_count == 0
            && callee_result_count == 1
            && callee_first_result == Some(&wasm_encoder::ValType::I32)
    }

    /// #515: a cross-memory call whose data must be COPIED needs an allocator on
    /// the receiving side, and meld must be able to name it. The emitters used to
    /// gate each copy on `realloc.is_some()` and silently skip it when none was
    /// found: the adapter validated, fusion exited 0, and the receiver read its own
    /// memory at the other side's pointer. Refuse instead.
    ///
    /// `copies_return_area` is true when the adapter being generated emits the
    /// retptr return-area `memory.copy` (callee memory -> caller memory). That
    /// copy needs the CALLER'S MEMORY but no realloc, so it counts as a copy for
    /// the unresolved-memory refusal even when the result holds no pointers
    /// (`tuple<u32, u32>`); the caller passes the SAME predicate
    /// ([`Self::is_retptr_call`]) that selects the retptr emitter.
    fn require_reallocs_for_copy(
        site: &AdapterSite,
        options: &AdapterOptions,
        copies_return_area: bool,
    ) -> Result<()> {
        let r = &site.requirements;
        let copies_result = options.returns_pointer_pair
            || !r.result_pointer_pair_offsets.is_empty()
            || !r.conditional_result_flat_pairs.is_empty()
            || !r.conditional_result_pointer_pairs.is_empty();
        // The >16-flat-param buffer (`params_area_byte_size`) is a parameter copy
        // too: it is allocated in the callee with the callee's realloc.
        let copies_params = !r.pointer_pair_positions.is_empty()
            || !r.conditional_pointer_pairs.is_empty()
            || r.params_area_byte_size.is_some();
        if !(copies_result || copies_params || copies_return_area) {
            // Scalar-only: nothing is copied, so an unknown memory is harmless
            // (a plain forward is correct, as on the base).
            return Ok(());
        }
        // A crossing site whose memory lookup MISSED defaulted to memory 0 and
        // looks same-memory; deciding "same memory" from those defaults would
        // skip every copy. `crosses_memory` is the resolver's per-site verdict
        // (domains differ / both components have memory), so trust it over the
        // defaults and refuse when the actual memories are unknown -- but only
        // once a copy is actually required.
        if site.crosses_memory && options.memory_unresolved {
            return Err(crate::Error::AdapterGeneration(format!(
                "#515: the call to '{}' ({}) crosses memories but meld could not resolve \
                 the caller's or callee's memory (the calling module has no memory and its \
                 `canon lower` could not be traced); refusing rather than treating it as a \
                 same-memory call and skipping every copy.",
                site.export_name, site.import_module
            )));
        }
        if options.caller_memory == options.callee_memory && !options.copy_within_memory {
            return Ok(());
        }
        if copies_result && options.caller_realloc.is_none() {
            return Err(crate::Error::AdapterGeneration(format!(
                "#515: the cross-memory call to '{}' ({}) returns data that must be copied into \
                 the caller's memory, but no caller `realloc` could be resolved (the `canon \
                 lower` names none, or it could not be traced to a function). meld will not \
                 skip the copy: the caller would read its own memory at the callee's pointer.",
                site.export_name, site.import_module
            )));
        }
        if copies_params && options.callee_realloc.is_none() {
            return Err(crate::Error::AdapterGeneration(format!(
                "#515: the cross-memory call to '{}' ({}) passes data that must be copied into \
                 the callee's memory, but no callee `realloc` could be resolved (the `canon \
                 lift` names none, or it could not be traced to a function). meld will not \
                 skip the copy: the callee would read its own memory at the caller's pointer.",
                site.export_name, site.import_module
            )));
        }
        Ok(())
    }

    /// Generate an adapter that copies data between memories
    ///
    /// When caller and callee use different memories, pointer arguments must
    /// be remapped: allocate in callee's memory via `cabi_realloc`, copy the
    /// data with `memory.copy $callee $caller`, then call the target with the
    /// new pointer.  Handles the common `(ptr, len)` pair pattern.
    ///
    /// When the caller uses the retptr calling convention (extra i32 param,
    /// void return) and the callee returns a return-area pointer (i32), the
    /// adapter reads flat results from the callee's return area, copies
    /// pointed-to data across memories, and writes fixed-up results at the
    /// caller's retptr.
    ///
    /// When the target function returns a `(ptr, len)` pair (detected via
    /// `AdapterOptions::returns_pointer_pair`), the adapter also copies the
    /// returned data from callee's memory back to caller's memory using
    /// `caller_realloc` and `memory.copy` in the reverse direction.
    fn generate_memory_copy_adapter(
        &self,
        site: &AdapterSite,
        merged: &MergedModule,
        options: &AdapterOptions,
        resource_rep_imports: &std::collections::HashMap<(String, String), u32>,
    ) -> Result<(u32, Function)> {
        let target_func = self.resolve_target_function(site, merged)?;

        // --- Determine callee's type (what we call) ---
        let callee_type_idx = merged
            .defined_func(target_func)
            .map(|f| f.type_idx)
            .unwrap_or(0);
        let callee_type = merged.types.get(callee_type_idx as usize);
        let callee_param_count = callee_type.map(|t| t.params.len()).unwrap_or(0);
        let callee_result_count = callee_type.map(|t| t.results.len()).unwrap_or(0);
        let callee_result_types: Vec<wasm_encoder::ValType> =
            callee_type.map(|t| t.results.clone()).unwrap_or_default();

        // --- Determine caller's type (what the adapter declares) ---
        // Use the caller's import type if available; otherwise fall back to callee's type.
        let caller_type_idx = site
            .import_func_type_idx
            .and_then(|local_ti| {
                merged
                    .type_index_map
                    .get(&(site.from_component, site.from_module, local_ti))
                    .copied()
            })
            .unwrap_or(callee_type_idx);
        let caller_type = merged.types.get(caller_type_idx as usize);
        let caller_param_count = caller_type
            .map(|t| t.params.len())
            .unwrap_or(callee_param_count);
        let caller_result_count = caller_type
            .map(|t| t.results.len())
            .unwrap_or(callee_result_count);

        // --- Detect retptr calling convention ---
        // The canonical ABI uses retptr when flat results > MAX_FLAT_RESULTS:
        //   caller (lowered): params..., retptr:i32 → void
        //   callee (lifted):  params...            → i32 (return area ptr)
        let uses_retptr = Self::is_retptr_call(
            caller_param_count,
            callee_param_count,
            caller_result_count,
            callee_result_count,
            callee_result_types.first(),
        );
        // #515: the gate and the retptr emitter must agree on what copies.
        Self::require_reallocs_for_copy(site, options, uses_retptr)?;

        if uses_retptr {
            return self.generate_retptr_adapter(
                site,
                merged,
                options,
                target_func,
                caller_type_idx,
                caller_param_count,
                callee_param_count,
                resource_rep_imports,
            );
        }

        // --- Detect params-ptr calling convention ---
        // The canonical ABI uses params-ptr when flat params > MAX_FLAT_PARAMS (16):
        //   caller (lowered): (params_ptr: i32) → result...
        //   callee (lifted):  (params_ptr: i32) → result...
        // Both sides use a single i32 pointer to a buffer in linear memory.
        // When memories differ, the adapter must copy the buffer across.
        let uses_params_ptr = site.requirements.params_area_byte_size.is_some();

        if uses_params_ptr
            && (options.caller_memory != options.callee_memory || options.copy_within_memory)
        {
            log::debug!(
                "params-ptr adapter: generating for import={} (buffer={}B, {} ptr pairs, {} borrow fixups)",
                site.import_name,
                site.requirements.params_area_byte_size.unwrap_or(0),
                site.requirements.params_area_pointer_pair_offsets.len(),
                site.requirements
                    .params_area_resource_positions
                    .iter()
                    .filter(|p| !p.is_owned && p.callee_defines_resource)
                    .count(),
            );
            return self.generate_params_ptr_adapter(
                site,
                options,
                target_func,
                caller_type_idx,
                resource_rep_imports,
            );
        }

        // --- Non-retptr path: use callee's type so body is valid ---
        // wire_adapter_indices generates a widening wrapper if caller expects
        // wider result types (P3 async i64 vs i32).
        let adapter_type_idx = callee_type_idx;
        let param_count = callee_param_count;
        let result_count = callee_result_count;
        let result_types = callee_result_types;

        // If memories are the same and nothing is copied (#622), just do a
        // direct call (with post-return if needed).
        if options.caller_memory == options.callee_memory && !options.copy_within_memory {
            let has_post_return = options.callee_post_return.is_some();
            let has_resource_ops = !options.resource_rep_calls.is_empty();

            if has_resource_ops || (has_post_return && result_count > 0) {
                let mut locals: Vec<(u32, wasm_encoder::ValType)> = Vec::new();
                let result_base = param_count as u32;
                if has_post_return && result_count > 0 {
                    locals.extend(result_types.iter().map(|t| (1u32, *t)));
                }
                let mut func = Function::new(locals);

                // Phase 0: Convert borrow resource handles
                emit_resource_borrow_phase0(&mut func, &options.resource_rep_calls);

                for i in 0..param_count {
                    func.instruction(&Instruction::LocalGet(i as u32));
                }
                func.instruction(&Instruction::Call(target_func));

                if has_post_return && result_count > 0 {
                    for i in (0..result_count).rev() {
                        func.instruction(&Instruction::LocalSet(result_base + i as u32));
                    }
                    for i in 0..result_count {
                        func.instruction(&Instruction::LocalGet(result_base + i as u32));
                    }
                    func.instruction(&Instruction::Call(options.callee_post_return.unwrap()));
                    for i in 0..result_count {
                        func.instruction(&Instruction::LocalGet(result_base + i as u32));
                    }
                } else if has_post_return {
                    func.instruction(&Instruction::Call(options.callee_post_return.unwrap()));
                }

                func.instruction(&Instruction::End);
                return Ok((adapter_type_idx, func));
            } else {
                let mut func = Function::new([]);
                for i in 0..param_count {
                    func.instruction(&Instruction::LocalGet(i as u32));
                }
                func.instruction(&Instruction::Call(target_func));

                if has_post_return {
                    func.instruction(&Instruction::Call(options.callee_post_return.unwrap()));
                }

                func.instruction(&Instruction::End);
                return Ok((adapter_type_idx, func));
            }
        }

        // Only treat first two params as (ptr, len) when callee has realloc AND
        // there are pointer pairs to copy — without realloc we cannot allocate
        // in the callee's memory.
        let has_param_pointer_pairs = !site.requirements.pointer_pair_positions.is_empty();
        let has_conditional_pairs = !site.requirements.conditional_pointer_pairs.is_empty();
        let needs_outbound_copy =
            has_param_pointer_pairs && param_count >= 2 && options.callee_realloc.is_some();
        let needs_conditional_copy = has_conditional_pairs && options.callee_realloc.is_some();
        let needs_result_copy = options.returns_pointer_pair;
        let has_conditional_result_pairs =
            !site.requirements.conditional_result_flat_pairs.is_empty();
        let needs_conditional_result_copy =
            !needs_result_copy && has_conditional_result_pairs && options.caller_realloc.is_some();

        // Post-return with scalar results needs scratch locals to save/restore
        let needs_post_return_save =
            !needs_result_copy && options.callee_post_return.is_some() && result_count > 0;

        let has_result_resource_ops = !options.resource_new_calls.is_empty();

        // We need result-save locals for post-return, conditional result copy,
        // or resource result conversion.
        let needs_result_save =
            (needs_post_return_save || needs_conditional_result_copy || has_result_resource_ops)
                && result_count > 0;

        let has_resource_ops = !options.resource_rep_calls.is_empty();

        let has_inner_resource_fixups = !options.inner_resource_fixups.is_empty();

        // If no copying, no post-return save, and no resource ops needed, direct call
        if !needs_outbound_copy
            && !needs_conditional_copy
            && !needs_result_copy
            && !needs_conditional_result_copy
            && !needs_post_return_save
            && !has_resource_ops
            && !has_inner_resource_fixups
            && !has_result_resource_ops
        {
            let mut func = Function::new([]);
            for i in 0..param_count {
                func.instruction(&Instruction::LocalGet(i as u32));
            }
            func.instruction(&Instruction::Call(target_func));
            func.instruction(&Instruction::End);
            return Ok((adapter_type_idx, func));
        }

        // Compute fixup depth for non-retptr path (each level needs 4 scratch locals)
        let nonretptr_fixup_depth = if needs_outbound_copy {
            Self::max_fixup_depth(&site.requirements.param_copy_layouts)
        } else {
            0
        };
        let inner_fixup_locals: u32 = 4 * nonretptr_fixup_depth;
        let inner_resource_locals: u32 = if has_inner_resource_fixups { 1 } else { 0 }; // loop counter
        let num_param_pairs = site.requirements.pointer_pair_positions.len() as u32;
        let copy_scratch_count: u32 = if needs_outbound_copy && needs_result_copy {
            num_param_pairs.max(1) + 3 + inner_fixup_locals + inner_resource_locals
        } else if needs_result_copy {
            3 // callee_ret_ptr + callee_ret_len + caller_new_ptr
        } else if needs_outbound_copy {
            let num_pairs = site.requirements.pointer_pair_positions.len() as u32;
            num_pairs.max(1) + inner_fixup_locals + inner_resource_locals
        } else if needs_conditional_copy || needs_conditional_result_copy {
            1 // dest_ptr for conditional copy (param or result side)
        } else if has_inner_resource_fixups {
            1 + inner_resource_locals // dest_ptr + resource loop counter
        } else {
            0 // post-return-only path (no copy needed)
        };
        // #512: the conditional param copy gets its OWN scratch block, at the
        // END of the copy scratch so no index above shifts: one dest_ptr plus
        // 4 locals per nesting level of inner (ptr, len) fixup. It used to
        // borrow `dest_ptr_local` and declare no fixup locals at all, so the
        // inner strings of an `option<list<string>>` were never deep-copied.
        let cond_param_fixup_depth = if needs_conditional_copy {
            Self::max_cond_fixup_depth(&site.requirements.conditional_pointer_pairs)
        } else {
            0
        };
        let cond_param_scratch_base = param_count as u32 + copy_scratch_count;
        // #517: two more, last in the block, shadow the (ptr, len) of a pair
        // whose flat slots are i64 (a variant payload joined with a u64).
        let cond_param_shadow_base = cond_param_scratch_base + 1 + 4 * cond_param_fixup_depth;
        let flat_local_types: Vec<wasm_encoder::ValType> =
            callee_type.map(|t| t.params.clone()).unwrap_or_default();
        let copy_scratch_count = if needs_conditional_copy {
            copy_scratch_count + 1 + 4 * cond_param_fixup_depth + 2
        } else {
            copy_scratch_count
        };

        // Build local declarations: copy scratch (i32) + result save (typed)
        let mut local_decls: Vec<(u32, wasm_encoder::ValType)> = Vec::new();
        if copy_scratch_count > 0 {
            local_decls.push((copy_scratch_count, wasm_encoder::ValType::I32));
        }
        let result_save_base = param_count as u32 + copy_scratch_count;
        if needs_result_save {
            for ty in &result_types {
                local_decls.push((1, *ty));
            }
        }
        // Scratch locals for Phase R-rep intermediate rep values (one i32 per own<T> result)
        let own_result_scratch_count = options.resource_new_calls.len();
        let own_result_scratch_base = result_save_base + result_count as u32;
        if own_result_scratch_count > 0 {
            local_decls.push((own_result_scratch_count as u32, wasm_encoder::ValType::I32));
        }
        // #582: 6 scratch locals, last, for the latin1+utf16 deflating copy of
        // a string param (`emit_compact_utf16_to_compact_utf16_copy_param`).
        let deflate_params = is_compact_utf16_both_sides_with_strings(site);
        // From the locals actually declared so far, not from the other bases:
        // `own_result_scratch_base` counts the result-save slots even when
        // `needs_result_save` is false and none were declared.
        let deflate_scratch_base =
            param_count as u32 + local_decls.iter().map(|(n, _)| *n).sum::<u32>();
        if deflate_params {
            local_decls.push((6, wasm_encoder::ValType::I32));
        }

        let mut func = Function::new(local_decls);

        // Phase 0: Convert borrow resource handles
        emit_resource_borrow_phase0(&mut func, &options.resource_rep_calls);

        // Assign scratch local indices (after params)
        let base = param_count as u32;
        // For outbound copy:
        let dest_ptr_local = base; // only used when needs_outbound_copy
        // For result copy:
        let result_locals_base = if needs_outbound_copy { base + 1 } else { base };
        let callee_ret_ptr_local = result_locals_base;
        let callee_ret_len_local = result_locals_base + 1;
        let caller_new_ptr_local = result_locals_base + 2;

        // --- Phase 1: Outbound argument copy (caller → callee) ---
        if needs_outbound_copy {
            // Requires callee's cabi_realloc to allocate destination buffer.
            let callee_realloc = match options.callee_realloc {
                Some(idx) => idx,
                None => {
                    log::warn!("Cross-memory copy: no callee realloc, falling back to direct call");
                    let mut func = Function::new([]);
                    for i in 0..param_count {
                        func.instruction(&Instruction::LocalGet(i as u32));
                    }
                    func.instruction(&Instruction::Call(target_func));
                    func.instruction(&Instruction::End);
                    return Ok((adapter_type_idx, func));
                }
            };

            // Copy ALL pointer pairs from caller to callee memory.
            let param_ptr_positions = &site.requirements.pointer_pair_positions;
            let param_layouts = &site.requirements.param_copy_layouts;
            for (pair_idx, &ptr_pos) in param_ptr_positions.iter().enumerate() {
                let len_pos = ptr_pos + 1;
                let dest_local = dest_ptr_local + pair_idx as u32;
                let byte_mult = param_layouts
                    .get(pair_idx)
                    .map(|cl| {
                        cl.unit_bytes(options.caller_string_encoding == StringEncoding::Utf16)
                    })
                    .unwrap_or(1);

                // A param-side buffer carries a latin1+utf16 (CompactUTF16,
                // modelled as Latin1) string when the *caller* encoding is
                // Latin1 and the data is byte-granular (byte_mult == 1). Its
                // length operand is tag-encoded (UTF16_TAG): the byte count
                // must be masked/doubled (`emit_copy_byte_count`) for the
                // realloc size and the memory.copy length, while the length
                // FORWARDED to the callee stays tagged. A plain list<u8>
                // (also byte_mult == 1) is unaffected: its count is < 2^31,
                // so the tag bit is clear and the tag-aware path returns `len`.
                let is_compact_utf16 =
                    options.caller_string_encoding == StringEncoding::Latin1 && byte_mult == 1;
                let realloc_align = if is_compact_utf16
                    || (options.caller_string_encoding == StringEncoding::Utf16 && byte_mult == 2)
                {
                    2
                } else {
                    1
                };
                // A non-string list asks for its element alignment (Canonical ABI).
                let realloc_align = param_layouts
                    .get(pair_idx)
                    .and_then(|cl| cl.list_element_align())
                    .unwrap_or(realloc_align);

                // #582: a latin1+utf16 string into a latin1+utf16 callee is
                // deflated when tagged utf16 and latin1-representable. The
                // helper leaves the copy in `dest_local` and the (possibly
                // re-tagged) length in `len_pos`, which is what is forwarded.
                if deflate_params
                    && byte_mult == 1
                    && matches!(
                        site.requirements.param_wit_types.get(pair_idx),
                        Some(crate::parser::ComponentValType::String)
                    )
                {
                    emit_compact_utf16_to_compact_utf16_copy_param(
                        &mut func,
                        callee_realloc,
                        options.caller_memory,
                        options.callee_memory,
                        ptr_pos,
                        len_pos,
                        dest_local,
                        deflate_scratch_base,
                    );
                    continue;
                }

                // Allocate: dest = cabi_realloc(0, 0, align, <byte count>)
                emit_overflow_guard(&mut func, len_pos, byte_mult);
                emit_checked_realloc(&mut func, callee_realloc, dest_local, realloc_align, |b| {
                    emit_copy_byte_count(b, len_pos, byte_mult, is_compact_utf16);
                });

                // Copy: memory.copy callee_mem caller_mem (dest, src, <byte count>)
                func.instruction(&Instruction::LocalGet(dest_local));
                func.instruction(&Instruction::LocalGet(ptr_pos));
                emit_copy_byte_count(&mut func, len_pos, byte_mult, is_compact_utf16);
                func.instruction(&Instruction::MemoryCopy {
                    src_mem: options.caller_memory,
                    dst_mem: options.callee_memory,
                });

                // Fix up inner pointers if element type contains owned data
                if let Some(crate::resolver::CopyLayout::Elements {
                    element_size,
                    inner_pointers,
                    ..
                }) = param_layouts.get(pair_idx)
                    && !inner_pointers.is_empty()
                {
                    let fixup_base = dest_ptr_local + num_param_pairs.max(1);
                    Self::emit_inner_pointer_fixup(
                        &mut func,
                        inner_pointers,
                        *element_size,
                        ptr_pos,    // src_base (caller's original ptr)
                        dest_local, // dst_base (callee's copy)
                        len_pos,    // count
                        options.caller_memory,
                        options.callee_memory,
                        callee_realloc,
                        fixup_base,
                        // Param-side: governed by the caller's string encoding.
                        options.caller_string_encoding,
                    );
                }
            } // end for each pointer pair

            // 2c. Fix up inner resource handles if element type contains borrow<T>
            if !options.inner_resource_fixups.is_empty()
                && let Some(crate::resolver::CopyLayout::Elements { element_size, .. }) =
                    site.requirements.param_copy_layouts.first()
            {
                let element_size = *element_size;
                let loop_idx = dest_ptr_local + num_param_pairs.max(1) + inner_fixup_locals;
                func.instruction(&Instruction::I32Const(0));
                func.instruction(&Instruction::LocalSet(loop_idx));
                // block $exit { loop $cont {
                func.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
                func.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
                // if loop_idx >= len: break
                func.instruction(&Instruction::LocalGet(loop_idx));
                func.instruction(&Instruction::LocalGet(1)); // len
                func.instruction(&Instruction::I32GeU);
                func.instruction(&Instruction::BrIf(1));
                for fixup in &options.inner_resource_fixups {
                    let byte_offset = fixup.byte_offset;
                    let rep_func = fixup.rep_func;
                    // UCA-A-16: AND-evaluate this fixup's per-element
                    // discriminant guards before the borrow→rep conversion.
                    // Empty guards → unconditional (Record/Tuple path). Mirrors
                    // `emit_inner_pointer_fixup`: load each guard's disc byte
                    // from the per-element base at the right width, compare,
                    // AND-chain, and wrap the conversion in an `If`.
                    let guarded = Self::emit_inner_resource_guard_chain(
                        &mut func,
                        &fixup.guards,
                        dest_ptr_local,
                        loop_idx,
                        element_size,
                        options.callee_memory,
                    );
                    // addr = dest_ptr + loop_idx * element_size + byte_offset
                    // i32.store needs [addr, value] on stack.
                    // Emit: addr, addr, i32.load → handle, call rep → rep, i32.store
                    // First push addr for the store:
                    func.instruction(&Instruction::LocalGet(dest_ptr_local));
                    func.instruction(&Instruction::LocalGet(loop_idx));
                    func.instruction(&Instruction::I32Const(element_size as i32));
                    func.instruction(&Instruction::I32Mul);
                    func.instruction(&Instruction::I32Add);
                    // Stack: [addr_for_store]
                    // Now load handle from same addr using offset
                    func.instruction(&Instruction::LocalGet(dest_ptr_local));
                    func.instruction(&Instruction::LocalGet(loop_idx));
                    func.instruction(&Instruction::I32Const(element_size as i32));
                    func.instruction(&Instruction::I32Mul);
                    func.instruction(&Instruction::I32Add);
                    func.instruction(&Instruction::I32Load(wasm_encoder::MemArg {
                        offset: byte_offset as u64,
                        align: 2,
                        target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
                        ordering: None,
                    }));
                    // Stack: [addr_for_store, handle]
                    func.instruction(&Instruction::Call(rep_func));
                    // Stack: [addr_for_store, rep]
                    func.instruction(&Instruction::I32Store(wasm_encoder::MemArg {
                        offset: byte_offset as u64,
                        align: 2,
                        target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
                        ordering: None,
                    }));
                    if guarded {
                        func.instruction(&Instruction::End); // end UCA-A-16 guard If
                    }
                }
                // loop_idx++
                func.instruction(&Instruction::LocalGet(loop_idx));
                func.instruction(&Instruction::I32Const(1));
                func.instruction(&Instruction::I32Add);
                func.instruction(&Instruction::LocalSet(loop_idx));
                func.instruction(&Instruction::Br(0));
                func.instruction(&Instruction::End); // loop
                func.instruction(&Instruction::End); // block
            }

            // 2d. Conditional (option/result/variant) pointer pairs. These used
            // to be copied only in the `else if needs_conditional_copy` arm
            // below, so as soon as a call ALSO had an unconditional pointer
            // param (`f(a: string, x: option<string>)`) the conditional ones
            // reached the callee as raw caller-memory addresses: a silently
            // wrong value, or an out-of-bounds trap. Their positions are
            // disjoint from `param_ptr_positions`, so the in-place update is
            // picked up by the `LocalGet(i)` arm of step 3.
            if needs_conditional_copy {
                Self::emit_flat_conditional_param_copies(
                    &mut func,
                    site,
                    options,
                    callee_realloc,
                    cond_param_scratch_base,
                    cond_param_scratch_base + 1,
                    cond_param_shadow_base,
                    &flat_local_types,
                );
            }

            // 3. Call target with remapped pointer pairs
            for i in 0..param_count as u32 {
                if let Some(pair_idx) = param_ptr_positions.iter().position(|&pos| pos == i) {
                    // Replace pointer with allocated copy in callee memory
                    func.instruction(&Instruction::LocalGet(dest_ptr_local + pair_idx as u32));
                } else {
                    func.instruction(&Instruction::LocalGet(i));
                }
            }
            func.instruction(&Instruction::Call(target_func));
        } else if needs_conditional_copy {
            // Conditional copy for option/result/variant params.
            // For each conditional pointer pair, check the discriminant and
            // copy the pointed-to data if the variant is active.
            let callee_realloc = options.callee_realloc.unwrap();

            Self::emit_flat_conditional_param_copies(
                &mut func,
                site,
                options,
                callee_realloc,
                cond_param_scratch_base,
                cond_param_scratch_base + 1,
                cond_param_shadow_base,
                &flat_local_types,
            );

            // Pass all args through (with modified ptr values)
            for i in 0..param_count {
                func.instruction(&Instruction::LocalGet(i as u32));
            }
            func.instruction(&Instruction::Call(target_func));
        } else {
            // No outbound copy — pass args through directly
            for i in 0..param_count {
                func.instruction(&Instruction::LocalGet(i as u32));
            }
            func.instruction(&Instruction::Call(target_func));
        }

        // --- Phase 2: Result copy (callee → caller) ---
        if needs_result_copy {
            let caller_realloc = match options.caller_realloc {
                Some(idx) => idx,
                None => {
                    log::warn!("Result copy: no caller realloc, returning callee pointers as-is");
                    func.instruction(&Instruction::End);
                    return Ok((adapter_type_idx, func));
                }
            };

            // After the call, stack has: [callee_ret_ptr, callee_ret_len]
            // Save them to locals (pop in reverse order: len first, then ptr)
            func.instruction(&Instruction::LocalSet(callee_ret_len_local));
            func.instruction(&Instruction::LocalSet(callee_ret_ptr_local));

            // The returned (ptr, len) pair was produced BY THE CALLEE in the
            // callee's string encoding, so its tag-encoding is governed by
            // `callee_string_encoding`. byte_mult is 1 here (bulk string /
            // list<u8> return). A latin1+utf16 return has its length tagged
            // with UTF16_TAG; copying the raw operand would copy
            // `count | 0x8000_0000` bytes (~2 GiB OOB). The length pushed back
            // to the caller stays tagged; only the byte count is masked.
            let result_is_compact_utf16 = options.callee_string_encoding == StringEncoding::Latin1;
            let result_realloc_align = if result_is_compact_utf16 { 2 } else { 1 };

            // Allocate in caller's memory:
            //   caller_new_ptr = cabi_realloc(0, 0, align, <byte count>)
            emit_checked_realloc(
                &mut func,
                caller_realloc,
                caller_new_ptr_local,
                result_realloc_align,
                |b| emit_copy_byte_count(b, callee_ret_len_local, 1, result_is_compact_utf16),
            );

            // Copy data from callee's memory to caller's memory:
            //   memory.copy $caller_mem $callee_mem (caller_new_ptr, callee_ret_ptr, <byte count>)
            func.instruction(&Instruction::LocalGet(caller_new_ptr_local)); // dst
            func.instruction(&Instruction::LocalGet(callee_ret_ptr_local)); // src
            emit_copy_byte_count(&mut func, callee_ret_len_local, 1, result_is_compact_utf16);
            func.instruction(&Instruction::MemoryCopy {
                src_mem: options.callee_memory,
                dst_mem: options.caller_memory,
            });

            // Call post-return if specified (callee cleanup with original return values)
            if let Some(post_return_func) = options.callee_post_return {
                func.instruction(&Instruction::LocalGet(callee_ret_ptr_local));
                func.instruction(&Instruction::LocalGet(callee_ret_len_local));
                func.instruction(&Instruction::Call(post_return_func));
            }

            // Push results: (caller_new_ptr, callee_ret_len)
            func.instruction(&Instruction::LocalGet(caller_new_ptr_local));
            func.instruction(&Instruction::LocalGet(callee_ret_len_local));
        }

        // Post-return and/or conditional result copy
        if !needs_result_copy
            && (needs_conditional_result_copy
                || options.callee_post_return.is_some()
                || has_result_resource_ops)
        {
            if result_count > 0 && needs_result_save {
                // Save return values to scratch locals (pop in reverse order)
                for i in (0..result_count).rev() {
                    func.instruction(&Instruction::LocalSet(result_save_base + i as u32));
                }

                // Phase R-rep: extract representations while handles are still alive
                emit_resource_rep_results(
                    &mut func,
                    &options.resource_new_calls,
                    result_save_base,
                    own_result_scratch_base,
                );
            }

            // Call post-return with callee's original handles (drops them)
            if let Some(post_return_func) = options.callee_post_return {
                if result_count > 0 && needs_result_save {
                    for i in 0..result_count {
                        func.instruction(&Instruction::LocalGet(result_save_base + i as u32));
                    }
                }
                func.instruction(&Instruction::Call(post_return_func));
            }

            // Phase R-new: mint fresh handles from reps (after post_return dropped originals)
            if result_count > 0 && needs_result_save && has_result_resource_ops {
                emit_resource_new_results(
                    &mut func,
                    &options.resource_new_calls,
                    result_save_base,
                    own_result_scratch_base,
                );
            }

            // Conditional result copy: fix up pointer pairs in callee results
            if needs_conditional_result_copy && result_count > 0 {
                let caller_realloc = options.caller_realloc.unwrap();
                for cond in &site.requirements.conditional_result_flat_pairs {
                    let ptr_local = result_save_base + cond.ptr_position;
                    let len_local = result_save_base + cond.ptr_position + 1;
                    let byte_mult = cond
                        .copy_layout
                        .unit_bytes(options.callee_string_encoding == StringEncoding::Utf16);
                    // Result-side (callee → caller) string: tag-encoding is
                    // governed by `callee_string_encoding` (the callee produced
                    // it). See the unconditional result-copy above.
                    let is_compact_utf16 =
                        options.callee_string_encoding == StringEncoding::Latin1 && byte_mult == 1;
                    let realloc_align = if is_compact_utf16
                        || (options.callee_string_encoding == StringEncoding::Utf16
                            && byte_mult == 2)
                    {
                        2
                    } else {
                        1
                    };
                    // A non-string list asks for its element alignment (Canonical ABI).
                    let realloc_align = cond
                        .copy_layout
                        .list_element_align()
                        .unwrap_or(realloc_align);

                    // if (all guards in chain hold) { allocate in caller,
                    // copy, replace ptr } — outer-guard ANDing per LS-P-10.
                    emit_conditional_guard_chain_flat(&mut func, cond, result_save_base, &[]);
                    func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));

                    // Allocate in caller memory
                    emit_overflow_guard(&mut func, len_local, byte_mult);
                    emit_checked_realloc(
                        &mut func,
                        caller_realloc,
                        dest_ptr_local,
                        realloc_align,
                        |b| {
                            emit_copy_byte_count(b, len_local, byte_mult, is_compact_utf16);
                        },
                    );

                    // Copy from callee memory to caller memory
                    func.instruction(&Instruction::LocalGet(dest_ptr_local));
                    func.instruction(&Instruction::LocalGet(ptr_local));
                    emit_copy_byte_count(&mut func, len_local, byte_mult, is_compact_utf16);
                    func.instruction(&Instruction::MemoryCopy {
                        src_mem: options.callee_memory,
                        dst_mem: options.caller_memory,
                    });

                    // Replace ptr with caller's copy
                    func.instruction(&Instruction::LocalGet(dest_ptr_local));
                    func.instruction(&Instruction::LocalSet(ptr_local));

                    func.instruction(&Instruction::End); // end if
                }
            }

            // Push (modified) return values back onto the stack
            if result_count > 0 && needs_result_save {
                for i in 0..result_count {
                    func.instruction(&Instruction::LocalGet(result_save_base + i as u32));
                }
            }
        }

        func.instruction(&Instruction::End);

        Ok((adapter_type_idx, func))
    }

    /// Number of i32 scratch locals [`Self::emit_params_area_copy`] requires.
    ///
    /// Layout of the scratch block (starting at the caller-chosen `scratch_base`):
    ///   +0                : callee_ptr        (allocated buffer in callee memory)
    ///   +1 ..+1+N         : dest_ptr per (ptr,len) pair
    ///   +1+N              : loop_counter       (only if a pair has inner resources)
    ///   next              : pair_len scratch   (only if there is ≥1 pair)
    ///   rest              : see [`Self::params_area_conditional_scratch_count`]
    fn params_area_copy_scratch_count(site: &AdapterSite) -> u32 {
        let ptr_pair_offsets = &site.requirements.params_area_pointer_pair_offsets;
        let copy_layouts = &site.requirements.params_area_copy_layouts;
        let num_ptr_pairs = ptr_pair_offsets.len() as u32;
        let has_inner_resources = copy_layouts.iter().any(|cl| {
            matches!(cl,
                crate::resolver::CopyLayout::Elements { inner_resources, .. }
                if !inner_resources.is_empty()
            )
        });
        let loop_counter_count = if has_inner_resources { 1u32 } else { 0 };
        let pair_len_scratch_count = if num_ptr_pairs > 0 { 1u32 } else { 0 };
        1 + num_ptr_pairs
            + loop_counter_count
            + pair_len_scratch_count
            + Self::params_area_conditional_scratch_count(site)
    }

    /// The last part of that block, for the conditional pairs: source pointer,
    /// length, destination pointer, then 4 locals per nesting level.
    fn params_area_conditional_scratch_count(site: &AdapterSite) -> u32 {
        let conds = &site.requirements.params_area_conditional_pairs;
        if conds.is_empty() {
            0
        } else {
            3 + 4 * Self::max_cond_fixup_depth(conds)
        }
    }

    /// Emit Phases 1–3.5 of the params-area cross-memory copy: allocate a buffer
    /// of `params_area_byte_size`/`params_area_max_align` in the callee's memory,
    /// bulk-copy the caller's params buffer into it, then walk every
    /// `params_area_pointer_pair_offsets` / `params_area_copy_layouts` entry
    /// (encoding-aware string/list copy + inner-resource fixups) and every
    /// `params_area_borrow_fixups` entry (borrow handle → rep). Returns the local
    /// index holding the pointer to the freshly-allocated callee buffer.
    ///
    /// `params_ptr_local` is the local holding the caller's params buffer pointer.
    /// `scratch_base` is the first index of a contiguous i32 scratch block of size
    /// [`Self::params_area_copy_scratch_count`] that the caller has reserved.
    ///
    /// Shared by [`Self::generate_params_ptr_adapter`] (pure params-ptr) and
    /// [`Self::generate_retptr_adapter`] (combined params-ptr + retptr, #371).
    fn emit_params_area_copy(
        &self,
        func: &mut Function,
        site: &AdapterSite,
        options: &AdapterOptions,
        resource_rep_imports: &std::collections::HashMap<(String, String), u32>,
        params_ptr_local: u32,
        scratch_base: u32,
    ) -> Result<u32> {
        let params_area_size = site.requirements.params_area_byte_size.unwrap_or(0);
        let params_area_align = site.requirements.params_area_max_align.max(1);
        // The caller's params pointer must be aligned to the params tuple
        // (Canonical ABI "unaligned pointer"; component-model alignment.wast).
        emit_align_check(func, params_ptr_local, params_area_align);
        let ptr_pair_offsets = &site.requirements.params_area_pointer_pair_offsets;
        let copy_layouts = &site.requirements.params_area_copy_layouts;

        // #515: never substitute function 0 for a missing allocator.
        let callee_realloc = options.callee_realloc.ok_or_else(|| {
            crate::Error::AdapterGeneration(format!(
                "#515: the params-area copy for '{}' ({}) needs a callee `realloc` to allocate \
                 the buffer in the callee's memory, but none could be resolved",
                site.export_name, site.import_module
            ))
        })?;

        let has_inner_resources = copy_layouts.iter().any(|cl| {
            matches!(cl,
                crate::resolver::CopyLayout::Elements { inner_resources, .. }
                if !inner_resources.is_empty()
            )
        });

        // #371 / SR-58 fail-loud (surfaced by the Mythos delta-pass): Phase 3
        // relocates a pointer pair's payload and its `inner_resources`, but NOT
        // its `inner_pointers` — the per-element nested pointer pairs of a
        // `list<string>` / `list<list<_>>` / `list<record{string}>` inside the
        // params buffer. Those nested pointers would stay pointing into CALLER
        // memory after the bulk copy, so the callee would dereference dangling
        // addresses (silent cross-memory corruption). This gap pre-dates #371
        // (it exists in the pure params-ptr path too — this helper is shared),
        // but rather than leave it silent, refuse to emit. Loud-not-silent
        // (SR-56/SR-59 philosophy); tracked for real inner_pointers handling.
        if let Some(bad) = copy_layouts.iter().find(|cl| {
            matches!(cl,
                crate::resolver::CopyLayout::Elements { inner_pointers, .. }
                if !inner_pointers.is_empty()
            )
        }) {
            return Err(crate::Error::AdapterGeneration(format!(
                "params-area copy for import '{}': a pointer pair carries nested inner pointers \
                 ({bad:?}) — list<string>/list<list<_>>/list<record{{string}}> inside a \
                 >16-flat-param buffer is not yet bridged across memories; refusing to emit code \
                 that would leave the nested pointers dangling in caller memory",
                site.import_name,
            )));
        }

        let num_ptr_pairs = ptr_pair_offsets.len() as u32;
        let loop_counter_count = if has_inner_resources { 1u32 } else { 0 };

        // Scratch layout (see params_area_copy_scratch_count):
        let callee_ptr_local: u32 = scratch_base;
        let pair_dest_base: u32 = scratch_base + 1;
        // Scratch local holding the length of the current (ptr, len) pair,
        // used by emit_overflow_guard. Only referenced when there is at
        // least one pointer pair.
        let pair_len_local: u32 = pair_dest_base + num_ptr_pairs + loop_counter_count;

        // --- Phase 1: Allocate buffer in callee's memory ---
        // callee_ptr = cabi_realloc(0, 0, align, size)
        emit_checked_realloc(
            func,
            callee_realloc,
            callee_ptr_local,
            params_area_align as i32,
            |b| {
                b.instruction(&Instruction::I32Const(params_area_size as i32));
            },
        );

        // --- Phase 2: Bulk copy the entire params buffer ---
        // memory.copy $callee_mem $caller_mem (callee_ptr, params_ptr, size)
        func.instruction(&Instruction::LocalGet(callee_ptr_local)); // dst
        func.instruction(&Instruction::LocalGet(params_ptr_local)); // src
        func.instruction(&Instruction::I32Const(params_area_size as i32)); // size
        func.instruction(&Instruction::MemoryCopy {
            src_mem: options.caller_memory,
            dst_mem: options.callee_memory,
        });

        // --- Phase 3: Fix up pointer pairs inside the buffer ---
        // For each (ptr, len) pair in the params buffer:
        //   1. Read ptr and len from callee's copy of the buffer
        //   2. Compute byte_size from len and the copy layout's byte_multiplier
        //   3. Allocate in callee's memory: new_ptr = cabi_realloc(0, 0, 1, byte_size)
        //   4. Copy data from caller's memory at old_ptr to callee's memory at new_ptr
        //   5. Write new_ptr back into callee's buffer at the same offset
        for (pair_idx, &byte_offset) in ptr_pair_offsets.iter().enumerate() {
            let dest_local = pair_dest_base + pair_idx as u32;
            let byte_mult = copy_layouts
                .get(pair_idx)
                .map(|cl| cl.unit_bytes(options.caller_string_encoding == StringEncoding::Utf16))
                .unwrap_or(1);

            // Read old_ptr from callee's buffer: i32.load callee_mem (callee_ptr + byte_offset)
            // Read old_len from callee's buffer: i32.load callee_mem (callee_ptr + byte_offset + 4)

            // Stash len into a scratch local so the overflow guard + realloc
            // can both reference it without re-loading from memory.
            func.instruction(&Instruction::LocalGet(callee_ptr_local));
            func.instruction(&Instruction::I32Load(wasm_encoder::MemArg {
                offset: (byte_offset + 4) as u64,
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
                ordering: None,
            }));
            func.instruction(&Instruction::LocalSet(pair_len_local));

            // The params buffer was lowered by the caller, so a latin1+utf16
            // string inside it has its length tagged per the *caller* encoding.
            // byte_mult == 1 selects the byte-granular (string / list<u8>)
            // case; a plain list<u8> stays unaffected (count < 2^31 ⇒ tag clear).
            let is_compact_utf16 =
                options.caller_string_encoding == StringEncoding::Latin1 && byte_mult == 1;
            let realloc_align = if is_compact_utf16
                || (options.caller_string_encoding == StringEncoding::Utf16 && byte_mult == 2)
            {
                2
            } else {
                1
            };
            // A non-string list asks for its element alignment (Canonical ABI).
            let realloc_align = copy_layouts
                .get(pair_idx)
                .and_then(|cl| cl.list_element_align())
                .unwrap_or(realloc_align);

            // Allocate: new_ptr = cabi_realloc(0, 0, align, <byte count>)
            emit_overflow_guard(func, pair_len_local, byte_mult);
            emit_checked_realloc(func, callee_realloc, dest_local, realloc_align, |b| {
                emit_copy_byte_count(b, pair_len_local, byte_mult, is_compact_utf16);
            });

            // Copy data: memory.copy callee caller (new_ptr, old_ptr, <byte count>)
            func.instruction(&Instruction::LocalGet(dest_local)); // dst (in callee mem)
            // Load old_ptr from callee's buffer (this was copied from caller's buffer,
            // so it points into caller's memory)
            func.instruction(&Instruction::LocalGet(callee_ptr_local));
            func.instruction(&Instruction::I32Load(wasm_encoder::MemArg {
                offset: byte_offset as u64,
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
                ordering: None,
            })); // src (in caller mem)
            // Byte count from the stashed (still-tagged) length operand.
            emit_copy_byte_count(func, pair_len_local, byte_mult, is_compact_utf16);
            func.instruction(&Instruction::MemoryCopy {
                src_mem: options.caller_memory,
                dst_mem: options.callee_memory,
            });

            // Write new_ptr back into callee's buffer at byte_offset
            func.instruction(&Instruction::LocalGet(callee_ptr_local));
            func.instruction(&Instruction::LocalGet(dest_local));
            func.instruction(&Instruction::I32Store(wasm_encoder::MemArg {
                offset: byte_offset as u64,
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
                ordering: None,
            }));

            // Fix up inner resource handles in list elements.
            // After bulk copy, borrow handles in the list data still reference
            // the caller's resource table. Convert each borrow handle → rep.
            if let Some(crate::resolver::CopyLayout::Elements {
                element_size,
                inner_resources,
                ..
            }) = copy_layouts.get(pair_idx)
                && !inner_resources.is_empty()
            {
                let element_size = *element_size;
                let loop_local = pair_dest_base + num_ptr_pairs;

                // Initialize loop counter to 0
                func.instruction(&Instruction::I32Const(0));
                func.instruction(&Instruction::LocalSet(loop_local));

                // block $exit { loop $cont {
                func.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
                func.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));

                // if loop_counter >= len: break
                func.instruction(&Instruction::LocalGet(loop_local));
                // Load len from callee's buffer
                func.instruction(&Instruction::LocalGet(callee_ptr_local));
                func.instruction(&Instruction::I32Load(wasm_encoder::MemArg {
                    offset: (byte_offset + 4) as u64,
                    align: 2,
                    target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
                    ordering: None,
                }));
                func.instruction(&Instruction::I32GeU);
                func.instruction(&Instruction::BrIf(1)); // break to $exit

                for inner in inner_resources {
                    if inner.is_owned {
                        continue; // own<T>: callee handles internally
                    }
                    // Use the per-element pre-resolved [resource-rep]
                    // (filled at site-requirements time via the callee's
                    // resource_type_to_import map). The previous code
                    // picked an arbitrary first-fixup which silently
                    // routed handle A through resource B's rep_func when
                    // the callee imported >1 resource.
                    let res_byte_offset = inner.byte_offset;
                    let rep_func_opt = inner
                        .rep_import
                        .as_ref()
                        .and_then(|key| resource_rep_imports.get(key).copied());
                    if let Some(rep_func) = rep_func_opt {
                        // addr = dest_ptr + loop_counter * element_size + res_byte_offset
                        // Push addr for store
                        func.instruction(&Instruction::LocalGet(dest_local));
                        func.instruction(&Instruction::LocalGet(loop_local));
                        func.instruction(&Instruction::I32Const(element_size as i32));
                        func.instruction(&Instruction::I32Mul);
                        func.instruction(&Instruction::I32Add);
                        // Load handle from same addr + offset
                        func.instruction(&Instruction::LocalGet(dest_local));
                        func.instruction(&Instruction::LocalGet(loop_local));
                        func.instruction(&Instruction::I32Const(element_size as i32));
                        func.instruction(&Instruction::I32Mul);
                        func.instruction(&Instruction::I32Add);
                        func.instruction(&Instruction::I32Load(wasm_encoder::MemArg {
                            offset: res_byte_offset as u64,
                            align: 2,
                            target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
                            ordering: None,
                        }));
                        // Call [resource-rep](handle) → rep
                        func.instruction(&Instruction::Call(rep_func));
                        // Store rep back
                        func.instruction(&Instruction::I32Store(wasm_encoder::MemArg {
                            offset: res_byte_offset as u64,
                            align: 2,
                            target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
                            ordering: None,
                        }));
                    }
                }

                // loop_counter++
                func.instruction(&Instruction::LocalGet(loop_local));
                func.instruction(&Instruction::I32Const(1));
                func.instruction(&Instruction::I32Add);
                func.instruction(&Instruction::LocalSet(loop_local));
                func.instruction(&Instruction::Br(0)); // continue to $cont
                func.instruction(&Instruction::End); // end loop
                func.instruction(&Instruction::End); // end block
            }
        }

        // --- Phase 3b (SR-178): the pairs in the payload of an option, result
        // or variant. Copied only when the discriminants select that payload;
        // otherwise these bytes are another payload's, or nothing's.
        let cond_ptr_local = scratch_base + Self::params_area_copy_scratch_count(site)
            - Self::params_area_conditional_scratch_count(site);
        let cond_len_local = cond_ptr_local + 1;
        let cond_dest_local = cond_ptr_local + 2;
        for cond in &site.requirements.params_area_conditional_pairs {
            let at = |offset: u32| wasm_encoder::MemArg {
                offset: offset as u64,
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
                ordering: None,
            };
            let utf16 = options.caller_string_encoding == StringEncoding::Utf16;
            let byte_mult = cond.copy_layout.unit_bytes(utf16);
            let is_compact_utf16 =
                options.caller_string_encoding == StringEncoding::Latin1 && byte_mult == 1;
            let string_align = if is_compact_utf16 || (utf16 && byte_mult == 2) {
                2
            } else {
                1
            };
            let align = cond
                .copy_layout
                .list_element_align()
                .unwrap_or(string_align);

            emit_conditional_guard_chain_byte(func, cond, callee_ptr_local, options.callee_memory);
            func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
            for (offset, local) in [(0, cond_ptr_local), (4, cond_len_local)] {
                func.instruction(&Instruction::LocalGet(callee_ptr_local));
                func.instruction(&Instruction::I32Load(at(cond.ptr_position + offset)));
                func.instruction(&Instruction::LocalSet(local));
            }
            emit_overflow_guard(func, cond_len_local, byte_mult);
            emit_checked_realloc(func, callee_realloc, cond_dest_local, align, |b| {
                emit_copy_byte_count(b, cond_len_local, byte_mult, is_compact_utf16);
            });
            func.instruction(&Instruction::LocalGet(cond_dest_local));
            func.instruction(&Instruction::LocalGet(cond_ptr_local));
            emit_copy_byte_count(func, cond_len_local, byte_mult, is_compact_utf16);
            func.instruction(&Instruction::MemoryCopy {
                src_mem: options.caller_memory,
                dst_mem: options.callee_memory,
            });
            Self::emit_conditional_inner_fixup(
                func,
                cond,
                cond_ptr_local,
                cond_dest_local,
                cond_len_local,
                options.caller_memory,
                options.callee_memory,
                callee_realloc,
                cond_dest_local + 1,
                options.caller_string_encoding,
            );
            func.instruction(&Instruction::LocalGet(callee_ptr_local));
            func.instruction(&Instruction::LocalGet(cond_dest_local));
            func.instruction(&Instruction::I32Store(at(cond.ptr_position)));
            func.instruction(&Instruction::End);
        }

        // --- Phase 3.5: Convert borrow resource handles inside the buffer ---
        // For borrow<T> where callee defines T, the adapter must convert
        // handle → rep by calling [resource-rep] and writing the rep back.
        for fixup in &options.params_area_borrow_fixups {
            // Stack: callee_ptr (for i32.store dest)
            func.instruction(&Instruction::LocalGet(callee_ptr_local));
            // Load handle from callee's buffer at byte_offset
            func.instruction(&Instruction::LocalGet(callee_ptr_local));
            func.instruction(&Instruction::I32Load(wasm_encoder::MemArg {
                offset: fixup.byte_offset as u64,
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
                ordering: None,
            }));
            // Call [resource-rep](handle) → rep
            func.instruction(&Instruction::Call(fixup.rep_func));
            // Store rep back at the same offset
            func.instruction(&Instruction::I32Store(wasm_encoder::MemArg {
                offset: fixup.byte_offset as u64,
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
                ordering: None,
            }));
        }

        Ok(callee_ptr_local)
    }

    /// Generate an adapter for the params-ptr calling convention.
    ///
    /// When flat param count > MAX_FLAT_PARAMS (16), the canonical ABI stores all
    /// params in a buffer in linear memory. Both caller and callee use:
    ///   (params_ptr: i32) → result...
    ///
    /// The adapter bridges different memories:
    /// 1. Allocate buffer in callee's memory via cabi_realloc
    /// 2. Bulk copy the params buffer from caller to callee memory
    /// 3. Fix up any (ptr, len) pairs inside the buffer — copy pointed-to data
    ///    from caller memory to callee memory and update the pointers
    /// 4. Call callee with new pointer
    /// 5. Return the result(s)
    fn generate_params_ptr_adapter(
        &self,
        site: &AdapterSite,
        options: &AdapterOptions,
        target_func: u32,
        caller_type_idx: u32,
        resource_rep_imports: &std::collections::HashMap<(String, String), u32>,
    ) -> Result<(u32, Function)> {
        // Scratch block for the params-area copy helper lives immediately after
        // the single function parameter (params_ptr = local 0), i.e. base 1.
        let scratch_count = Self::params_area_copy_scratch_count(site);

        // Post-return needs a result-save local (after params_ptr(0) + scratch).
        let has_post_return = options.callee_post_return.is_some();
        let result_save_base = 1 + scratch_count;

        let mut local_decls: Vec<(u32, wasm_encoder::ValType)> = Vec::new();
        if scratch_count > 0 {
            local_decls.push((scratch_count, wasm_encoder::ValType::I32));
        }
        // We don't know result count from here, so we handle post-return simply:
        // if there's a post-return, we'll save and restore the (i32) result.
        if has_post_return {
            local_decls.push((1, wasm_encoder::ValType::I32));
        }

        let mut func = Function::new(local_decls);

        // Phases 1–3.5: allocate callee buffer, bulk-copy, fix up pointer pairs
        // and borrow handles. params_ptr is local 0; scratch starts at index 1.
        let callee_ptr_local =
            self.emit_params_area_copy(&mut func, site, options, resource_rep_imports, 0, 1)?;

        // --- Phase 4: Call callee with the new pointer ---
        func.instruction(&Instruction::LocalGet(callee_ptr_local));
        func.instruction(&Instruction::Call(target_func));

        // --- Phase 5: Handle post-return if needed ---
        if has_post_return {
            // Save result (assume i32)
            func.instruction(&Instruction::LocalSet(result_save_base));
            // Call post-return (no args for params-ptr convention post-return)
            func.instruction(&Instruction::Call(options.callee_post_return.unwrap()));
            // Push result back
            func.instruction(&Instruction::LocalGet(result_save_base));
        }

        func.instruction(&Instruction::End);

        Ok((caller_type_idx, func))
    }

    /// Generate an adapter for the retptr calling convention.
    ///
    /// In the canonical ABI, when a function returns heap-allocated types
    /// (strings, lists, records containing them), the lowered import uses:
    ///   caller: (params..., retptr: i32) → void
    /// and the lifted export uses:
    ///   callee: (params...)               → i32 (return area pointer)
    ///
    /// The adapter bridges these conventions:
    /// 1. Copy ALL input pointer pairs from caller to callee memory
    /// 2. Call callee with remapped params (excluding retptr)
    /// 3. Read flat results from callee's return area
    /// 4. Copy pointed-to data for each result pointer pair to caller memory
    /// 5. Write fixed-up flat results at caller's retptr
    /// 6. Call post-return for callee cleanup
    #[allow(clippy::too_many_arguments)]
    fn generate_retptr_adapter(
        &self,
        site: &AdapterSite,
        merged: &MergedModule,
        options: &AdapterOptions,
        target_func: u32,
        caller_type_idx: u32,
        caller_param_count: usize,
        callee_param_count: usize,
        resource_rep_imports: &std::collections::HashMap<(String, String), u32>,
    ) -> Result<(u32, Function)> {
        let retptr_local = (caller_param_count - 1) as u32;
        // #393: this used to be `.unwrap_or(8)`. An unknown return-area size
        // became a plausible number that went straight into a `memory.copy`
        // length, so a 16-byte record was copied as 8 — the fused module
        // validated, ran without trapping, and returned a value with its later
        // fields zeroed. A silent wrong answer is the worst failure this tool
        // can produce; refuse instead.
        let return_area_size = site.requirements.return_area_byte_size.ok_or_else(|| {
            crate::Error::AdapterGeneration(format!(
                "#393: cannot fuse the cross-memory call to '{}' ({}): the callee's return-area \
                 size is unknown, so the copy length cannot be established. meld will not guess \
                 it — a short copy silently zeroes the tail of the result. This usually means a \
                 result type meld could not resolve; please report the interface on meld#393.",
                site.export_name, site.import_module
            ))
        })?;

        let param_ptr_positions = &site.requirements.pointer_pair_positions;
        let result_ptr_offsets = &site.requirements.result_pointer_pair_offsets;
        let num_param_pairs = param_ptr_positions.len();
        let _num_result_pairs = result_ptr_offsets.len();

        // Compute fixup depth: each nesting level needs 4 scratch locals
        let param_fixup_depth = Self::max_fixup_depth(&site.requirements.param_copy_layouts);
        let result_fixup_depth = Self::max_fixup_depth(&site.requirements.result_copy_layouts);
        // #512: conditional pairs (option/result/variant payloads) need the
        // same per-level scratch as unconditional ones (Phase 1b / 5b).
        let cond_fixup_depth =
            Self::max_cond_fixup_depth(&site.requirements.conditional_pointer_pairs).max(
                Self::max_cond_fixup_depth(&site.requirements.conditional_result_pointer_pairs),
            );
        let max_fixup_depth = param_fixup_depth
            .max(result_fixup_depth)
            .max(cond_fixup_depth);

        let has_cond_param_pairs = !site.requirements.conditional_pointer_pairs.is_empty();
        let has_cond_result_pairs = !site
            .requirements
            .conditional_result_pointer_pairs
            .is_empty();

        // #371 / SR-58: COMBINED convention — flat params > 16 AND flat results > 1.
        //   caller (lowered):  (params_ptr, retptr) → ()
        //   callee (lifted):   (params_ptr)        → i32 (return area ptr)
        // The params satisfy the params-ptr convention (all params live behind a
        // single pointer into caller memory), while the results still satisfy the
        // retptr convention. When memories differ, the caller's params_ptr cannot
        // be passed raw to the callee — the whole params buffer (with its inner
        // string/list/resource pointers) must be copied into callee memory first,
        // exactly like the pure params-ptr adapter does. The flat
        // `pointer_pair_positions` describe FLAT param slots that do NOT exist in
        // this convention (params are behind the pointer), so the outbound flat
        // copy (Phase 0/1/1b) is meaningless here and MUST be skipped — indexing
        // those flat positions as locals would corrupt scratch/retptr locals.
        let uses_params_area = site.requirements.params_area_byte_size.is_some()
            && (options.caller_memory != options.callee_memory || options.copy_within_memory);

        if uses_params_area {
            // Fail LOUD rather than emit silently-wrong code for shapes the
            // params-area copy cannot bridge.
            if callee_param_count != 1 {
                return Err(crate::Error::AdapterGeneration(format!(
                    "#371 combined params-ptr+retptr adapter for import '{}': expected callee to \
                     take exactly 1 params_ptr param, found {} — cannot bridge safely",
                    site.import_name, callee_param_count,
                )));
            }
            if options.callee_realloc.is_none() {
                return Err(crate::Error::AdapterGeneration(format!(
                    "#371 combined params-ptr+retptr adapter for import '{}': no callee realloc — \
                     cannot allocate the cross-memory params buffer",
                    site.import_name,
                )));
            }
            // emit_params_area_copy only bridges borrow handles inside the buffer
            // for the 2-component case (callee defines the resource), via
            // params_area_borrow_fixups. A borrow<T> where the callee does NOT
            // define T (3-component chain) has no in-buffer fixup emitted (see
            // the `// 3-component chains ... could be added here` note where
            // params_area_borrow_fixups is populated), so the handle would reach
            // the callee UNCONVERTED. Refuse rather than emit a silently-wrong
            // handle. (Mirrors the same unhandled shape in the pure params-ptr
            // adapter; own<T> is fine — the callee converts it internally.)
            if let Some(op) = site
                .requirements
                .params_area_resource_positions
                .iter()
                .find(|op| !op.is_owned && !op.callee_defines_resource)
            {
                return Err(crate::Error::AdapterGeneration(format!(
                    "#371 combined params-ptr+retptr adapter for import '{}': borrow<{}> inside a \
                     >16-flat-param buffer needs a 3-component resource-rep chain, which the \
                     params-area copy does not yet bridge — refusing to emit an unconverted handle",
                    site.import_name, op.import_field,
                )));
            }
        }

        // Scratch locals layout (all i32, after caller params):
        //   [dest_ptr_0..dest_ptr_N]  (one per param pointer pair)
        //   [cond_dest_ptr]           (reused for conditional param/result copies)
        //   [result_ptr]              (return area pointer from callee)
        //   [data_ptr] [data_len] [caller_new_ptr]  (reused for each result pair)
        //   [loop_idx, inner_ptr, inner_len, new_ptr] × depth  (for nested fixup loops)
        //   [params-area copy scratch block]  (#371, only when uses_params_area)
        let mut scratch_count: u32 = 0;
        let dest_ptr_base = caller_param_count as u32;
        if num_param_pairs > 0 && options.callee_realloc.is_some() {
            scratch_count += num_param_pairs as u32;
        }
        let cond_dest_ptr_local = caller_param_count as u32 + scratch_count;
        if has_cond_param_pairs || has_cond_result_pairs {
            scratch_count += 1;
        }
        let result_ptr_local = caller_param_count as u32 + scratch_count;
        scratch_count += 1;
        let data_ptr_local = caller_param_count as u32 + scratch_count;
        scratch_count += 1;
        let data_len_local = caller_param_count as u32 + scratch_count;
        scratch_count += 1;
        let caller_new_ptr_local = caller_param_count as u32 + scratch_count;
        scratch_count += 1;
        let fixup_locals_base = caller_param_count as u32 + scratch_count;
        scratch_count += 4 * max_fixup_depth; // 4 locals per nesting level
        if !options.inner_resource_fixups.is_empty() {
            scratch_count += 1; // resource loop counter
        }
        // #371: reserve the params-area copy scratch block AT THE END so no
        // existing scratch/local index shifts. Passed to emit_params_area_copy.
        let params_area_scratch_base = caller_param_count as u32 + scratch_count;
        if uses_params_area {
            scratch_count += Self::params_area_copy_scratch_count(site);
        }
        // #517: last, so no index above shifts: the (ptr, len) shadow of a
        // conditional param pair whose flat slots are i64.
        let cond_shadow_base = caller_param_count as u32 + scratch_count;
        if has_cond_param_pairs {
            scratch_count += 2;
        }

        let local_decls = vec![(scratch_count, wasm_encoder::ValType::I32)];
        let mut func = Function::new(local_decls);

        // Phase 0: Convert borrow resource handles.
        // #371: resource_rep_calls carry FLAT param indices; in params-area mode
        // those flat slots don't exist (borrow handles live inside the buffer and
        // are fixed up by emit_params_area_copy via params_area_borrow_fixups), so
        // skip the flat Phase 0 to avoid clobbering the retptr / scratch locals.
        if !uses_params_area {
            emit_resource_borrow_phase0(&mut func, &options.resource_rep_calls);
        }

        // #371: emit the cross-memory params-area copy (Phases 1–3.5 of the
        // params-ptr adapter). params_ptr is caller local 0; the copied callee
        // buffer pointer is captured for the callee call below.
        let params_area_callee_ptr = if uses_params_area {
            log::debug!(
                "#371 combined params-ptr+retptr adapter: import={} params_buf={}B ({} inner ptr \
                 pairs, {} borrow fixups) — copying params area across memories",
                site.import_name,
                site.requirements.params_area_byte_size.unwrap_or(0),
                site.requirements.params_area_pointer_pair_offsets.len(),
                options.params_area_borrow_fixups.len(),
            );
            Some(self.emit_params_area_copy(
                &mut func,
                site,
                options,
                resource_rep_imports,
                0, // caller params_ptr is local 0
                params_area_scratch_base,
            )?)
        } else {
            None
        };

        // --- Phase 1: Outbound copy of ALL pointer pairs (caller → callee) ---
        // Skipped in params-area mode (params live behind the pointer, not in
        // flat slots — see uses_params_area rationale above).
        if let Some(callee_realloc) = options
            .callee_realloc
            .filter(|_| !param_ptr_positions.is_empty() && !uses_params_area)
        {
            let param_layouts = &site.requirements.param_copy_layouts;
            for (pair_idx, &ptr_pos) in param_ptr_positions.iter().enumerate() {
                let len_pos = ptr_pos + 1;
                let dest_local = dest_ptr_base + pair_idx as u32;
                let byte_mult = param_layouts
                    .get(pair_idx)
                    .map(|cl| {
                        cl.unit_bytes(options.caller_string_encoding == StringEncoding::Utf16)
                    })
                    .unwrap_or(1);

                // Param-side (caller → callee) tagged latin1+utf16 string —
                // governed by the caller encoding; byte_mult == 1 selects the
                // byte-granular string / list<u8> case. See the memory-copy
                // adapter's param-copy loop for the full reasoning.
                let is_compact_utf16 =
                    options.caller_string_encoding == StringEncoding::Latin1 && byte_mult == 1;
                let realloc_align = if is_compact_utf16
                    || (options.caller_string_encoding == StringEncoding::Utf16 && byte_mult == 2)
                {
                    2
                } else {
                    1
                };
                // A non-string list asks for its element alignment (Canonical ABI).
                let realloc_align = param_layouts
                    .get(pair_idx)
                    .and_then(|cl| cl.list_element_align())
                    .unwrap_or(realloc_align);

                // Allocate: dest = cabi_realloc(0, 0, align, <byte count>)
                emit_overflow_guard(&mut func, len_pos, byte_mult);
                emit_checked_realloc(&mut func, callee_realloc, dest_local, realloc_align, |b| {
                    emit_copy_byte_count(b, len_pos, byte_mult, is_compact_utf16);
                });

                // Copy: memory.copy callee_mem caller_mem (dest, src, <byte count>)
                func.instruction(&Instruction::LocalGet(dest_local));
                func.instruction(&Instruction::LocalGet(ptr_pos));
                emit_copy_byte_count(&mut func, len_pos, byte_mult, is_compact_utf16);
                func.instruction(&Instruction::MemoryCopy {
                    src_mem: options.caller_memory,
                    dst_mem: options.callee_memory,
                });

                // Fix up inner pointers if element type has owned data
                if let Some(crate::resolver::CopyLayout::Elements {
                    element_size,
                    inner_pointers,
                    ..
                }) = param_layouts.get(pair_idx)
                    && !inner_pointers.is_empty()
                {
                    Self::emit_inner_pointer_fixup(
                        &mut func,
                        inner_pointers,
                        *element_size,
                        ptr_pos,    // src_base (caller's original ptr)
                        dest_local, // dst_base (callee's copy)
                        len_pos,    // count (element count)
                        options.caller_memory,
                        options.callee_memory,
                        callee_realloc,
                        fixup_locals_base,
                        // Param-side: governed by the caller's string encoding.
                        options.caller_string_encoding,
                    );
                }

                // Fix up inner resource handles after bulk copy
                if let Some(crate::resolver::CopyLayout::Elements {
                    element_size,
                    inner_resources,
                    ..
                }) = param_layouts.get(pair_idx)
                    && !inner_resources.is_empty()
                    && !options.inner_resource_fixups.is_empty()
                {
                    let element_size = *element_size;
                    let res_loop_idx = fixup_locals_base + 4 * max_fixup_depth;
                    func.instruction(&Instruction::I32Const(0));
                    func.instruction(&Instruction::LocalSet(res_loop_idx));
                    func.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
                    func.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
                    func.instruction(&Instruction::LocalGet(res_loop_idx));
                    func.instruction(&Instruction::LocalGet(len_pos));
                    func.instruction(&Instruction::I32GeU);
                    func.instruction(&Instruction::BrIf(1));
                    for fixup in &options.inner_resource_fixups {
                        let byte_offset = fixup.byte_offset;
                        let rep_func = fixup.rep_func;
                        // UCA-A-16: per-element discriminant guards (see the
                        // sibling loop in `generate_adapter`). Empty =
                        // unconditional; mirrors `emit_inner_pointer_fixup`.
                        let guarded = Self::emit_inner_resource_guard_chain(
                            &mut func,
                            &fixup.guards,
                            dest_local,
                            res_loop_idx,
                            element_size,
                            options.callee_memory,
                        );
                        // Push addr for store
                        func.instruction(&Instruction::LocalGet(dest_local));
                        func.instruction(&Instruction::LocalGet(res_loop_idx));
                        func.instruction(&Instruction::I32Const(element_size as i32));
                        func.instruction(&Instruction::I32Mul);
                        func.instruction(&Instruction::I32Add);
                        // Load handle
                        func.instruction(&Instruction::LocalGet(dest_local));
                        func.instruction(&Instruction::LocalGet(res_loop_idx));
                        func.instruction(&Instruction::I32Const(element_size as i32));
                        func.instruction(&Instruction::I32Mul);
                        func.instruction(&Instruction::I32Add);
                        func.instruction(&Instruction::I32Load(wasm_encoder::MemArg {
                            offset: byte_offset as u64,
                            align: 2,
                            target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
                            ordering: None,
                        }));
                        func.instruction(&Instruction::Call(rep_func));
                        func.instruction(&Instruction::I32Store(wasm_encoder::MemArg {
                            offset: byte_offset as u64,
                            align: 2,
                            target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
                            ordering: None,
                        }));
                        if guarded {
                            func.instruction(&Instruction::End); // end UCA-A-16 guard If
                        }
                    }
                    func.instruction(&Instruction::LocalGet(res_loop_idx));
                    func.instruction(&Instruction::I32Const(1));
                    func.instruction(&Instruction::I32Add);
                    func.instruction(&Instruction::LocalSet(res_loop_idx));
                    func.instruction(&Instruction::Br(0));
                    func.instruction(&Instruction::End);
                    func.instruction(&Instruction::End);
                }
            }
        }

        // --- Phase 1b: Conditional param copy (option/result/variant params) ---
        // Skipped in params-area mode (flat conditional params don't exist —
        // see uses_params_area rationale above).
        if let Some(callee_realloc) = options
            .callee_realloc
            .filter(|_| has_cond_param_pairs && !uses_params_area)
        {
            // The same emitter as the flat memory-copy adapter (it emitted the
            // same instructions here, in a copy of the loop): guard chain
            // (LS-P-10), realloc, copy, #512 inner fixup, pointer replaced.
            // #517: it reads an i64-joined payload slot wrapped to i32.
            let caller_param_types: Vec<wasm_encoder::ValType> = merged
                .types
                .get(caller_type_idx as usize)
                .map(|t| t.params.clone())
                .unwrap_or_default();
            Self::emit_flat_conditional_param_copies(
                &mut func,
                site,
                options,
                callee_realloc,
                cond_dest_ptr_local,
                fixup_locals_base,
                cond_shadow_base,
                &caller_param_types,
            );
        }

        // Push callee params (after all pointer remapping)
        if let Some(callee_ptr_local) = params_area_callee_ptr {
            // #371 combined convention: the callee takes a single params_ptr;
            // pass the freshly-copied callee-memory buffer, NOT the caller's raw
            // params_ptr (local 0). callee_param_count == 1 is enforced above.
            func.instruction(&Instruction::LocalGet(callee_ptr_local));
        } else if !param_ptr_positions.is_empty() && options.callee_realloc.is_some() {
            for i in 0..callee_param_count as u32 {
                if let Some(pair_idx) = param_ptr_positions.iter().position(|&pos| pos == i) {
                    func.instruction(&Instruction::LocalGet(dest_ptr_base + pair_idx as u32));
                } else {
                    func.instruction(&Instruction::LocalGet(i));
                }
            }
        } else {
            for i in 0..callee_param_count {
                func.instruction(&Instruction::LocalGet(i as u32));
            }
        }

        // --- Phase 2: Call callee → get return area pointer ---
        func.instruction(&Instruction::Call(target_func));
        func.instruction(&Instruction::LocalSet(result_ptr_local));
        // Canonical ABI "unaligned pointer": the callee's return-area pointer
        // is checked when its results are lifted, then the caller's retptr
        // when they are stored (component-model alignment.wast).
        let return_area_align = site.requirements.return_area_max_align;
        emit_align_check(&mut func, result_ptr_local, return_area_align);
        emit_align_check(&mut func, retptr_local, return_area_align);

        // --- Phase 3+4+5: Process return area and write to retptr ---
        // For each result pointer pair, copy the pointed-to data and fix up.
        // For scalar values in the return area, copy them using correctly-sized
        // load/store instructions based on the canonical ABI memory layout.
        let result_layouts = &site.requirements.result_copy_layouts;
        let return_area_slots = &site.requirements.return_area_slots;

        if let Some(caller_realloc) = options
            .caller_realloc
            .filter(|_| !result_ptr_offsets.is_empty())
        {
            // Walk return area slots from the canonical ABI layout.
            // Pointer-pair slots trigger cross-memory data copy + fixup.
            // Scalar slots are copied with correctly-sized load/store.
            let mut result_pair_idx: usize = 0;
            for slot in return_area_slots {
                if slot.is_pointer_pair {
                    // This is a pointer pair [data_ptr, data_len] — need to copy data
                    let ptr_offset = slot.byte_offset;
                    let len_offset = slot.byte_offset + 4;
                    let byte_mult = result_layouts
                        .get(result_pair_idx)
                        .map(|cl| {
                            cl.unit_bytes(options.callee_string_encoding == StringEncoding::Utf16)
                        })
                        .unwrap_or(1);

                    // Load data_ptr and data_len from callee's return area
                    func.instruction(&Instruction::LocalGet(result_ptr_local));
                    func.instruction(&Instruction::I32Load(wasm_encoder::MemArg {
                        offset: ptr_offset as u64,
                        align: 2,
                        target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
                        ordering: None,
                    }));
                    func.instruction(&Instruction::LocalSet(data_ptr_local));

                    func.instruction(&Instruction::LocalGet(result_ptr_local));
                    func.instruction(&Instruction::I32Load(wasm_encoder::MemArg {
                        offset: len_offset as u64,
                        align: 2,
                        target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
                        ordering: None,
                    }));
                    func.instruction(&Instruction::LocalSet(data_len_local));

                    // Result-side (callee → caller): a returned latin1+utf16
                    // string has its length tagged per the *callee* encoding.
                    // byte_mult == 1 selects the byte-granular string / list<u8>
                    // case; the length stored back into the caller's return area
                    // stays tagged (only the byte count is masked here).
                    let is_compact_utf16 =
                        options.callee_string_encoding == StringEncoding::Latin1 && byte_mult == 1;
                    let realloc_align = if is_compact_utf16
                        || (options.callee_string_encoding == StringEncoding::Utf16
                            && byte_mult == 2)
                    {
                        2
                    } else {
                        1
                    };
                    // A non-string list asks for its element alignment (Canonical ABI).
                    let realloc_align = result_layouts
                        .get(result_pair_idx)
                        .and_then(|cl| cl.list_element_align())
                        .unwrap_or(realloc_align);

                    // Allocate in caller's memory: <byte count> bytes
                    emit_overflow_guard(&mut func, data_len_local, byte_mult);
                    emit_checked_realloc(
                        &mut func,
                        caller_realloc,
                        caller_new_ptr_local,
                        realloc_align,
                        |b| {
                            emit_copy_byte_count(b, data_len_local, byte_mult, is_compact_utf16);
                        },
                    );

                    // Copy data bytes from callee → caller
                    func.instruction(&Instruction::LocalGet(caller_new_ptr_local));
                    func.instruction(&Instruction::LocalGet(data_ptr_local));
                    emit_copy_byte_count(&mut func, data_len_local, byte_mult, is_compact_utf16);
                    func.instruction(&Instruction::MemoryCopy {
                        src_mem: options.callee_memory,
                        dst_mem: options.caller_memory,
                    });

                    // Fix up inner pointers in the result (callee → caller direction)
                    if let Some(crate::resolver::CopyLayout::Elements {
                        element_size,
                        inner_pointers,
                        ..
                    }) = result_layouts.get(result_pair_idx)
                        && !inner_pointers.is_empty()
                    {
                        Self::emit_inner_pointer_fixup(
                            &mut func,
                            inner_pointers,
                            *element_size,
                            data_ptr_local,       // src_base (callee's original)
                            caller_new_ptr_local, // dst_base (caller's copy)
                            data_len_local,       // count
                            options.callee_memory,
                            options.caller_memory,
                            caller_realloc,
                            fixup_locals_base,
                            // Result-side: governed by the callee's string encoding.
                            options.callee_string_encoding,
                        );
                    }

                    // Write fixed-up [new_ptr, data_len] to retptr
                    func.instruction(&Instruction::LocalGet(retptr_local));
                    func.instruction(&Instruction::LocalGet(caller_new_ptr_local));
                    func.instruction(&Instruction::I32Store(wasm_encoder::MemArg {
                        offset: ptr_offset as u64,
                        align: 2,
                        target: wasm_encoder::MemArgTarget::Memory(options.caller_memory),
                        ordering: None,
                    }));

                    func.instruction(&Instruction::LocalGet(retptr_local));
                    func.instruction(&Instruction::LocalGet(data_len_local));
                    func.instruction(&Instruction::I32Store(wasm_encoder::MemArg {
                        offset: len_offset as u64,
                        align: 2,
                        target: wasm_encoder::MemArgTarget::Memory(options.caller_memory),
                        ordering: None,
                    }));

                    result_pair_idx += 1;
                } else {
                    // Scalar value — copy with correctly-sized load/store
                    let byte_offset = slot.byte_offset;
                    func.instruction(&Instruction::LocalGet(retptr_local));
                    func.instruction(&Instruction::LocalGet(result_ptr_local));
                    match slot.byte_size {
                        8 => {
                            func.instruction(&Instruction::I64Load(wasm_encoder::MemArg {
                                offset: byte_offset as u64,
                                align: 3, // 2^3 = 8
                                target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
                                ordering: None,
                            }));
                            func.instruction(&Instruction::I64Store(wasm_encoder::MemArg {
                                offset: byte_offset as u64,
                                align: 3,
                                target: wasm_encoder::MemArgTarget::Memory(options.caller_memory),
                                ordering: None,
                            }));
                        }
                        2 => {
                            func.instruction(&Instruction::I32Load16U(wasm_encoder::MemArg {
                                offset: byte_offset as u64,
                                align: 1, // 2^1 = 2
                                target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
                                ordering: None,
                            }));
                            func.instruction(&Instruction::I32Store16(wasm_encoder::MemArg {
                                offset: byte_offset as u64,
                                align: 1,
                                target: wasm_encoder::MemArgTarget::Memory(options.caller_memory),
                                ordering: None,
                            }));
                        }
                        1 => {
                            func.instruction(&Instruction::I32Load8U(wasm_encoder::MemArg {
                                offset: byte_offset as u64,
                                align: 0, // 2^0 = 1
                                target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
                                ordering: None,
                            }));
                            func.instruction(&Instruction::I32Store8(wasm_encoder::MemArg {
                                offset: byte_offset as u64,
                                align: 0,
                                target: wasm_encoder::MemArgTarget::Memory(options.caller_memory),
                                ordering: None,
                            }));
                        }
                        _ => {
                            // 4 bytes (i32/f32) or fallback
                            func.instruction(&Instruction::I32Load(wasm_encoder::MemArg {
                                offset: byte_offset as u64,
                                align: 2, // 2^2 = 4
                                target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
                                ordering: None,
                            }));
                            func.instruction(&Instruction::I32Store(wasm_encoder::MemArg {
                                offset: byte_offset as u64,
                                align: 2,
                                target: wasm_encoder::MemArgTarget::Memory(options.caller_memory),
                                ordering: None,
                            }));
                        }
                    }
                }
            }
        } else {
            // No result pointer pairs — bulk copy the entire return area
            func.instruction(&Instruction::LocalGet(retptr_local)); // dst
            func.instruction(&Instruction::LocalGet(result_ptr_local)); // src
            func.instruction(&Instruction::I32Const(return_area_size as i32)); // size
            func.instruction(&Instruction::MemoryCopy {
                src_mem: options.callee_memory,
                dst_mem: options.caller_memory,
            });
        }

        // --- Phase 5b: Conditional result copy (option/result/variant in return area) ---
        if let Some(caller_realloc) = options.caller_realloc.filter(|_| has_cond_result_pairs) {
            for cond in &site.requirements.conditional_result_pointer_pairs {
                let ptr_offset = cond.ptr_position;
                let len_offset = cond.ptr_position + 4;
                let byte_mult = cond
                    .copy_layout
                    .unit_bytes(options.callee_string_encoding == StringEncoding::Utf16);

                // Outer-guard AND-chain (LS-P-10) before firing the copy.
                // Each guard's discriminant is loaded from the callee's
                // return area at its byte offset using the matching width.
                emit_conditional_guard_chain_byte(
                    &mut func,
                    cond,
                    result_ptr_local,
                    options.callee_memory,
                );
                func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));

                // Load ptr and len from callee's return area
                func.instruction(&Instruction::LocalGet(result_ptr_local));
                func.instruction(&Instruction::I32Load(wasm_encoder::MemArg {
                    offset: ptr_offset as u64,
                    align: 2,
                    target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
                    ordering: None,
                }));
                func.instruction(&Instruction::LocalSet(data_ptr_local));

                func.instruction(&Instruction::LocalGet(result_ptr_local));
                func.instruction(&Instruction::I32Load(wasm_encoder::MemArg {
                    offset: len_offset as u64,
                    align: 2,
                    target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
                    ordering: None,
                }));
                func.instruction(&Instruction::LocalSet(data_len_local));

                // Result-side (callee → caller) conditional string: tagged per
                // the *callee* encoding. byte_mult == 1 ⇒ byte-granular string /
                // list<u8>; the length written back to the retptr stays tagged.
                let is_compact_utf16 =
                    options.callee_string_encoding == StringEncoding::Latin1 && byte_mult == 1;
                let realloc_align = if is_compact_utf16
                    || (options.callee_string_encoding == StringEncoding::Utf16 && byte_mult == 2)
                {
                    2
                } else {
                    1
                };
                // A non-string list asks for its element alignment (Canonical ABI).
                let realloc_align = cond
                    .copy_layout
                    .list_element_align()
                    .unwrap_or(realloc_align);

                // Allocate in caller memory
                emit_overflow_guard(&mut func, data_len_local, byte_mult);
                emit_checked_realloc(
                    &mut func,
                    caller_realloc,
                    caller_new_ptr_local,
                    realloc_align,
                    |b| {
                        emit_copy_byte_count(b, data_len_local, byte_mult, is_compact_utf16);
                    },
                );

                // Copy data from callee → caller
                func.instruction(&Instruction::LocalGet(caller_new_ptr_local));
                func.instruction(&Instruction::LocalGet(data_ptr_local));
                emit_copy_byte_count(&mut func, data_len_local, byte_mult, is_compact_utf16);
                func.instruction(&Instruction::MemoryCopy {
                    src_mem: options.callee_memory,
                    dst_mem: options.caller_memory,
                });

                // #512: deep-copy the buffer's inner (ptr, len) pairs — the
                // strings of `tags: list<string>` inside a returned
                // `option<record>`. Must run before Phase 6 post-return,
                // which frees the callee's source buffers.
                Self::emit_conditional_inner_fixup(
                    &mut func,
                    cond,
                    data_ptr_local,       // src_base (callee's original)
                    caller_new_ptr_local, // dst_base (caller's copy)
                    data_len_local,       // count
                    options.callee_memory,
                    options.caller_memory,
                    caller_realloc,
                    fixup_locals_base,
                    // Result-side: governed by the callee's string encoding.
                    options.callee_string_encoding,
                );

                // Write fixed-up ptr to caller's retptr
                func.instruction(&Instruction::LocalGet(retptr_local));
                func.instruction(&Instruction::LocalGet(caller_new_ptr_local));
                func.instruction(&Instruction::I32Store(wasm_encoder::MemArg {
                    offset: ptr_offset as u64,
                    align: 2,
                    target: wasm_encoder::MemArgTarget::Memory(options.caller_memory),
                    ordering: None,
                }));

                func.instruction(&Instruction::End);
            }
        }

        // --- Phase 6: Call post-return for callee cleanup ---
        if let Some(post_return_func) = options.callee_post_return {
            func.instruction(&Instruction::LocalGet(result_ptr_local));
            func.instruction(&Instruction::Call(post_return_func));
        }

        // Return void (retptr convention — results written to memory)
        func.instruction(&Instruction::End);

        Ok((caller_type_idx, func))
    }

    /// Compute the maximum nesting depth of inner pointer fixups.
    /// Each level needs 4 scratch locals (loop_idx, inner_ptr, inner_len, new_ptr).
    fn max_fixup_depth(layouts: &[crate::resolver::CopyLayout]) -> u32 {
        fn depth(layout: &crate::resolver::CopyLayout) -> u32 {
            match layout {
                crate::resolver::CopyLayout::Bulk { .. } => 0,
                crate::resolver::CopyLayout::Elements { inner_pointers, .. } => {
                    if inner_pointers.is_empty() {
                        0
                    } else {
                        1 + inner_pointers
                            .iter()
                            .map(|ip| depth(&ip.copy_layout))
                            .max()
                            .unwrap_or(0)
                    }
                }
            }
        }
        layouts.iter().map(depth).max().unwrap_or(0)
    }

    /// [`Self::max_fixup_depth`] over the copy layouts of conditional
    /// (option/result/variant payload) pointer pairs.
    ///
    /// #512: these layouts were never counted, so an adapter whose ONLY
    /// nested indirection sat behind a discriminant (`option<list<string>>`)
    /// declared no fixup scratch locals at all — and no fixup was emitted.
    fn max_cond_fixup_depth(conds: &[crate::resolver::ConditionalPointerPair]) -> u32 {
        conds
            .iter()
            .map(|c| Self::max_fixup_depth(std::slice::from_ref(&c.copy_layout)))
            .max()
            .unwrap_or(0)
    }

    /// Deep-copy the per-element inner (ptr, len) pairs of a conditional
    /// pointer pair's buffer, after that buffer has been bulk-copied from
    /// `src_base` to `dst_base`.
    ///
    /// #512: the conditional copy paths copied the OUTER buffer only. For a
    /// `list<string>` behind an option/result/variant discriminant (e.g. the
    /// `tags` field of a returned `option<record { .., tags: list<string> }>`)
    /// that copies the array of `(ptr, len)` string descriptors verbatim, so
    /// every descriptor in the destination still holds a SOURCE-memory
    /// address. The fused module validated, ran at exit 0, and the reader
    /// saw whatever bytes happened to live at those addresses in its own
    /// memory — the reporter saw empty strings. The unconditional pair paths
    /// have always done this fixup; the conditional ones now do the same.
    ///
    /// No-op for `Bulk` layouts and for `Elements` without inner pointers.
    #[allow(clippy::too_many_arguments)]
    fn emit_conditional_inner_fixup(
        func: &mut Function,
        cond: &crate::resolver::ConditionalPointerPair,
        src_base_local: u32,
        dst_base_local: u32,
        count_local: u32,
        src_mem: u32,
        dst_mem: u32,
        realloc_func: u32,
        locals_base: u32,
        string_encoding: StringEncoding,
    ) {
        if let crate::resolver::CopyLayout::Elements {
            element_size,
            inner_pointers,
            ..
        } = &cond.copy_layout
            && !inner_pointers.is_empty()
        {
            Self::emit_inner_pointer_fixup(
                func,
                inner_pointers,
                *element_size,
                src_base_local,
                dst_base_local,
                count_local,
                src_mem,
                dst_mem,
                realloc_func,
                locals_base,
                string_encoding,
            );
        }
    }

    /// Memory-copy and return-area adapters: copy every conditional
    /// (option/result/variant payload) pointer pair among the FLAT params
    /// into callee memory, replacing each param's pointer local in place when
    /// its guard chain holds.
    ///
    /// The scratch locals are i32 and reserved for this copy alone: one
    /// destination pointer, `4 * max_cond_fixup_depth` for the inner-fixup
    /// levels (#512), and two that shadow a pair in i64 slots (#517).
    #[allow(clippy::too_many_arguments)]
    fn emit_flat_conditional_param_copies(
        func: &mut Function,
        site: &AdapterSite,
        options: &AdapterOptions,
        callee_realloc: u32,
        // i32 scratch: the callee-side buffer pointer.
        dest_ptr_local: u32,
        // i32 scratch: 4 locals per nesting level of inner (ptr, len) fixup.
        fixup_base: u32,
        // #517: two adjacent i32 scratch locals, the (ptr, len) of a pair
        // whose own flat slots are i64.
        shadow_base: u32,
        // Types of the adapter's params (the flat slots).
        local_types: &[wasm_encoder::ValType],
    ) {
        for cond in &site.requirements.conditional_pointer_pairs {
            // #517: a variant payload slot joined with an i64/f64 of another
            // case is i64. The copy below is written for i32 locals, so such
            // a pair is read into the shadow locals with `i32.wrap_i64` (as
            // `lift_flat_variant` does), inside the guard, and the new pointer
            // is written back zero-extended (as `lower_flat_variant` does).
            let slot_ptr = cond.ptr_position;
            let slot_len = cond.ptr_position + 1;
            let ptr_is_i64 = flat_local_is_i64(slot_ptr, local_types);
            let shadowed = ptr_is_i64 || flat_local_is_i64(slot_len, local_types);
            let (ptr_local, len_local) = if shadowed {
                (shadow_base, shadow_base + 1)
            } else {
                (slot_ptr, slot_len)
            };
            let byte_mult = cond
                .copy_layout
                .unit_bytes(options.caller_string_encoding == StringEncoding::Utf16);
            // Param-side (caller → callee) tagged latin1+utf16 string: see
            // the unconditional param-copy loop in the memory-copy adapter.
            let is_compact_utf16 =
                options.caller_string_encoding == StringEncoding::Latin1 && byte_mult == 1;
            let realloc_align = if is_compact_utf16
                || (options.caller_string_encoding == StringEncoding::Utf16 && byte_mult == 2)
            {
                2
            } else {
                1
            };
            // A non-string list asks for its element alignment (Canonical ABI).
            let realloc_align = cond
                .copy_layout
                .list_element_align()
                .unwrap_or(realloc_align);

            // if (all guards in chain hold) { copy and replace ptr }
            // — outer-guard ANDing matters for nested option/result/variant
            // payloads where reading only the inner disc byte could be
            // sampling unrelated payload bytes in another arm (LS-P-10).
            emit_conditional_guard_chain_flat(func, cond, 0, local_types);
            func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));

            if shadowed {
                emit_flat_i32_get(func, slot_ptr, local_types);
                func.instruction(&Instruction::LocalSet(ptr_local));
                emit_flat_i32_get(func, slot_len, local_types);
                func.instruction(&Instruction::LocalSet(len_local));
            }

            // Allocate: new_ptr = cabi_realloc(0, 0, align, <byte count>)
            emit_overflow_guard(func, len_local, byte_mult);
            emit_checked_realloc(func, callee_realloc, dest_ptr_local, realloc_align, |b| {
                emit_copy_byte_count(b, len_local, byte_mult, is_compact_utf16);
            });

            // Copy: memory.copy callee caller (dest, src, <byte count>)
            func.instruction(&Instruction::LocalGet(dest_ptr_local));
            func.instruction(&Instruction::LocalGet(ptr_local));
            emit_copy_byte_count(func, len_local, byte_mult, is_compact_utf16);
            func.instruction(&Instruction::MemoryCopy {
                src_mem: options.caller_memory,
                dst_mem: options.callee_memory,
            });

            // #512: deep-copy the buffer's inner (ptr, len) pairs.
            Self::emit_conditional_inner_fixup(
                func,
                cond,
                ptr_local,      // src_base (caller's original)
                dest_ptr_local, // dst_base (callee's copy)
                len_local,      // count
                options.caller_memory,
                options.callee_memory,
                callee_realloc,
                fixup_base,
                options.caller_string_encoding,
            );

            // Replace the original ptr with the new ptr in callee memory
            func.instruction(&Instruction::LocalGet(dest_ptr_local));
            if ptr_is_i64 {
                func.instruction(&Instruction::I64ExtendI32U);
            }
            func.instruction(&Instruction::LocalSet(slot_ptr));

            func.instruction(&Instruction::End); // end if
        }
    }

    /// Emit the per-element discriminant-guard chain for an inner-resource
    /// fixup, returning `true` if an `If` was opened (caller must close it
    /// with `End` after the conversion). Mirrors the guard emission inside
    /// [`Self::emit_inner_pointer_fixup`] (UCA-A-16): each guard's
    /// discriminant byte is loaded from the per-element base
    /// (`dst_base + loop_idx * element_size + guard.position`) at the width
    /// selected by `guard.byte_size`, compared to `guard.value`, AND-chained,
    /// and the result drives an `If`. Empty guards → no `If` (unconditional).
    fn emit_inner_resource_guard_chain(
        func: &mut Function,
        guards: &[crate::resolver::DiscriminantGuard],
        dst_base_local: u32,
        loop_idx: u32,
        element_size: u32,
        dst_mem: u32,
    ) -> bool {
        if guards.is_empty() {
            return false;
        }
        let mut emitted_any = false;
        for guard in guards {
            func.instruction(&Instruction::LocalGet(dst_base_local));
            func.instruction(&Instruction::LocalGet(loop_idx));
            func.instruction(&Instruction::I32Const(element_size as i32));
            func.instruction(&Instruction::I32Mul);
            func.instruction(&Instruction::I32Add);
            let mem_arg = wasm_encoder::MemArg {
                offset: guard.position as u64,
                align: 0,
                target: wasm_encoder::MemArgTarget::Memory(dst_mem),
                ordering: None,
            };
            match guard.byte_size {
                1 => func.instruction(&Instruction::I32Load8U(mem_arg)),
                2 => func.instruction(&Instruction::I32Load16U(wasm_encoder::MemArg {
                    align: 1,
                    ..mem_arg
                })),
                _ => func.instruction(&Instruction::I32Load(wasm_encoder::MemArg {
                    align: 2,
                    ..mem_arg
                })),
            };
            func.instruction(&Instruction::I32Const(guard.value as i32));
            func.instruction(&Instruction::I32Eq);
            if emitted_any {
                func.instruction(&Instruction::I32And);
            }
            emitted_any = true;
        }
        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        true
    }

    /// Emit wasm instructions that fix up inner pointers after a bulk copy.
    ///
    /// After bulk-copying `count` elements of `element_size` bytes from one
    /// memory to another, inner (ptr, len) pairs within each element still
    /// reference the source memory. This method generates a wasm loop that:
    /// 1. Iterates over each element
    /// 2. For each inner pointer pair at a known offset:
    ///    a. Reads (ptr, len) from the destination copy
    ///    b. Allocates `len * inner_byte_mult` bytes in the destination memory
    ///    c. Copies data from source memory to destination memory
    ///    d. Writes the new pointer back into the destination element
    ///
    /// `locals_base` is the first available scratch local index (all i32).
    /// This method uses 4 scratch locals: [loop_idx, inner_ptr, inner_len, new_ptr].
    #[allow(clippy::too_many_arguments)]
    fn emit_inner_pointer_fixup(
        func: &mut Function,
        inner_pointers: &[crate::resolver::InnerPointer],
        element_size: u32,
        _src_base_local: u32, // local holding source array base pointer (reserved for future deep copy)
        dst_base_local: u32,  // local holding destination array base pointer
        count_local: u32,     // local holding element count
        src_mem: u32,
        dst_mem: u32,
        realloc_func: u32,
        locals_base: u32,
        // True when the governing canonical-ABI string encoding (caller's for
        // param-side copies, callee's for result-side copies) is `latin1+utf16`
        // (modelled as `StringEncoding::Latin1`). When set, a byte-granular
        // inner buffer (`byte_mult == 1`) is treated as a tag-encoded string:
        // its byte count is masked/doubled via `emit_copy_byte_count`. The
        // pointer-pair length stored back into the destination element is the
        // ORIGINAL (still-tagged) operand, so the callee/caller decoder still
        // sees the tag. `CopyLayout` cannot distinguish a nested `string` from
        // a nested `list<u8>`, but the latter is unaffected: a legitimate
        // list<u8> count is < 2^31, so its tag bit is clear and the tag-aware
        // path returns `len` unchanged (see `emit_copy_byte_count`).
        string_encoding: StringEncoding,
    ) {
        if inner_pointers.is_empty() {
            return;
        }
        let loop_idx = locals_base;
        let inner_ptr = locals_base + 1;
        let inner_len = locals_base + 2;
        let new_ptr = locals_base + 3;

        // Initialize loop counter to 0
        func.instruction(&Instruction::I32Const(0));
        func.instruction(&Instruction::LocalSet(loop_idx));

        // block $exit { loop $cont {
        func.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        func.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));

        // if loop_idx >= count: break
        func.instruction(&Instruction::LocalGet(loop_idx));
        func.instruction(&Instruction::LocalGet(count_local));
        func.instruction(&Instruction::I32GeU);
        func.instruction(&Instruction::BrIf(1)); // break to $exit

        // For each inner pointer descriptor:
        for ip in inner_pointers {
            let inner_offset = ip.byte_offset;
            let inner_layout = &ip.copy_layout;
            let byte_mult = inner_layout.unit_bytes(string_encoding == StringEncoding::Utf16);

            // LS-P-12: AND-evaluate this descriptor's per-element discriminant
            // guards. Empty guards → unconditional fixup (the historic
            // Record/Tuple/List path). Non-empty → load each guard's
            // discriminant byte from the per-element base
            // (`dst_base + loop_idx * element_size + guard.position`) at the
            // right width (`I32Load{8U,16U,_}` per `guard.byte_size`),
            // compare with `guard.value`, AND-chain the results, and wrap
            // the entire fixup body in an `If` so it only fires when every
            // enclosing option/result/variant arm holds.
            let guarded = !ip.guards.is_empty();
            if guarded {
                let mut emitted_any = false;
                for guard in &ip.guards {
                    func.instruction(&Instruction::LocalGet(dst_base_local));
                    func.instruction(&Instruction::LocalGet(loop_idx));
                    func.instruction(&Instruction::I32Const(element_size as i32));
                    func.instruction(&Instruction::I32Mul);
                    func.instruction(&Instruction::I32Add);
                    let mem_arg = wasm_encoder::MemArg {
                        offset: guard.position as u64,
                        align: 0,
                        target: wasm_encoder::MemArgTarget::Memory(dst_mem),
                        ordering: None,
                    };
                    match guard.byte_size {
                        1 => func.instruction(&Instruction::I32Load8U(mem_arg)),
                        2 => func.instruction(&Instruction::I32Load16U(wasm_encoder::MemArg {
                            align: 1,
                            ..mem_arg
                        })),
                        _ => func.instruction(&Instruction::I32Load(wasm_encoder::MemArg {
                            align: 2,
                            ..mem_arg
                        })),
                    };
                    func.instruction(&Instruction::I32Const(guard.value as i32));
                    func.instruction(&Instruction::I32Eq);
                    if emitted_any {
                        func.instruction(&Instruction::I32And);
                    }
                    emitted_any = true;
                }
                func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
            }

            // elem_offset = loop_idx * element_size + inner_offset
            // Read inner_ptr from dst_base[elem_offset]
            func.instruction(&Instruction::LocalGet(dst_base_local));
            func.instruction(&Instruction::LocalGet(loop_idx));
            func.instruction(&Instruction::I32Const(element_size as i32));
            func.instruction(&Instruction::I32Mul);
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::I32Const(inner_offset as i32));
            func.instruction(&Instruction::I32Add);
            // Now stack has: dst_base + loop_idx * element_size + inner_offset
            // But we need to load from the SOURCE memory (the pointer values
            // in the dst copy still point to src memory after bulk copy)
            func.instruction(&Instruction::I32Load(wasm_encoder::MemArg {
                offset: 0,
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(dst_mem),
                ordering: None,
            }));
            func.instruction(&Instruction::LocalSet(inner_ptr));

            // Read inner_len from dst_base[elem_offset + 4]
            func.instruction(&Instruction::LocalGet(dst_base_local));
            func.instruction(&Instruction::LocalGet(loop_idx));
            func.instruction(&Instruction::I32Const(element_size as i32));
            func.instruction(&Instruction::I32Mul);
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::I32Const(inner_offset as i32 + 4));
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::I32Load(wasm_encoder::MemArg {
                offset: 0,
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(dst_mem),
                ordering: None,
            }));
            func.instruction(&Instruction::LocalSet(inner_len));

            // A byte-granular inner buffer in a latin1+utf16 component is a
            // tag-encoded string; mask/double its byte count. Non-byte-granular
            // inner buffers and list<u8> are handled by the plain path.
            let inner_is_compact_utf16 =
                string_encoding == StringEncoding::Latin1 && byte_mult == 1;
            let inner_utf16_string = string_encoding == StringEncoding::Utf16
                && matches!(
                    inner_layout,
                    crate::resolver::CopyLayout::Bulk { string: true, .. }
                );

            // Allocate inner data in dst memory: new_ptr = realloc(0, 0, align, <byte count>)
            emit_overflow_guard(func, inner_len, byte_mult);
            // #514: a nested non-string list (the `list<u32>` of a
            // `list<list<u32>>`) asks for its element's Canonical ABI
            // alignment, as the top-level copy does. It asked for 1.
            let inner_align = inner_layout.list_element_align().unwrap_or(
                if inner_is_compact_utf16 || inner_utf16_string {
                    2
                } else {
                    1
                },
            );
            emit_checked_realloc(func, realloc_func, new_ptr, inner_align, |b| {
                emit_copy_byte_count(b, inner_len, byte_mult, inner_is_compact_utf16)
            });

            // Copy data from src memory to dst memory
            // memory.copy dst_mem src_mem (new_ptr, inner_ptr, <byte count>)
            func.instruction(&Instruction::LocalGet(new_ptr));
            func.instruction(&Instruction::LocalGet(inner_ptr));
            emit_copy_byte_count(func, inner_len, byte_mult, inner_is_compact_utf16);
            func.instruction(&Instruction::MemoryCopy { src_mem, dst_mem });

            // Recursively fix up inner-inner pointers if the inner layout
            // itself has pointer pairs (e.g., list<list<string>>).
            if let crate::resolver::CopyLayout::Elements {
                element_size: inner_elem_size,
                inner_pointers: inner_inner,
                ..
            } = inner_layout
                && !inner_inner.is_empty()
            {
                // Use the next set of 4 scratch locals for the recursive level
                Self::emit_inner_pointer_fixup(
                    func,
                    inner_inner,
                    *inner_elem_size,
                    inner_ptr, // src_base: the original source ptr
                    new_ptr,   // dst_base: the newly allocated copy
                    inner_len, // count: element count
                    src_mem,
                    dst_mem,
                    realloc_func,
                    locals_base + 4, // next level gets next 4 scratch locals
                    string_encoding,
                );
            }

            // Write new_ptr back to dst element
            func.instruction(&Instruction::LocalGet(dst_base_local));
            func.instruction(&Instruction::LocalGet(loop_idx));
            func.instruction(&Instruction::I32Const(element_size as i32));
            func.instruction(&Instruction::I32Mul);
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::I32Const(inner_offset as i32));
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::LocalGet(new_ptr));
            func.instruction(&Instruction::I32Store(wasm_encoder::MemArg {
                offset: 0,
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(dst_mem),
                ordering: None,
            }));
            // len stays the same — no need to update it

            if guarded {
                func.instruction(&Instruction::End); // end LS-P-12 per-element guard If
            }
        }

        // Increment loop counter
        func.instruction(&Instruction::LocalGet(loop_idx));
        func.instruction(&Instruction::I32Const(1));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::LocalSet(loop_idx));

        // Continue loop
        func.instruction(&Instruction::Br(0)); // br $cont

        // }} end loop, end block
        func.instruction(&Instruction::End); // end loop
        func.instruction(&Instruction::End); // end block
    }

    /// The caller's merged type index when this site uses the retptr
    /// convention (caller lowers `(params.., retptr) -> ()`, callee lifts
    /// `(params..) -> i32`), else `None`. Same predicate the memory-copy
    /// adapter uses ([`Self::is_retptr_call`]).
    fn retptr_caller_type(
        &self,
        site: &AdapterSite,
        merged: &MergedModule,
        callee_type_idx: u32,
    ) -> Option<u32> {
        let callee_t = merged.types.get(callee_type_idx as usize)?;
        let caller_type_idx = site.import_func_type_idx.and_then(|local_ti| {
            merged
                .type_index_map
                .get(&(site.from_component, site.from_module, local_ti))
                .copied()
        })?;
        let caller_t = merged.types.get(caller_type_idx as usize)?;
        Self::is_retptr_call(
            caller_t.params.len(),
            callee_t.params.len(),
            caller_t.results.len(),
            callee_t.results.len(),
            callee_t.results.first(),
        )
        .then_some(caller_type_idx)
    }

    /// #602: the refusal for a call that spills its params to a params area
    /// (more than 16 flat values) and needs a string converted between the
    /// two components' encodings. No emitter copies the area and transcodes
    /// within it.
    fn spilled_params_transcode_refusal(
        site: &AdapterSite,
        options: &AdapterOptions,
    ) -> crate::Error {
        crate::Error::AdapterGeneration(format!(
            "#602: the call to '{}' ({}) passes more than 16 flat parameters, so they travel \
             in a params area in memory, and the two components use different string \
             encodings ({:?} -> {:?}). meld has no transcoding adapter that copies a params \
             area, so it can convert no string of this call, in a parameter or in the result. \
             Refusing rather than handing the callee the caller's area.",
            site.export_name,
            site.import_module,
            options.caller_string_encoding,
            options.callee_string_encoding
        ))
    }

    /// #545: cross-encoding call whose result is one `string` / `list<T>`
    /// returned through the retptr convention. Composed from the emitters the
    /// async-lift adapters already use and test, so the sync path gets the
    /// same per-direction coverage rather than a second implementation:
    ///
    /// 1. [`Self::guard_async_cross_encoding_strings`]: refuse any direction
    ///    the emitters below would raw-copy instead of transcode.
    /// 2. [`Self::emit_param_copy_step`]: transcode/copy each `(ptr, len)`
    ///    param from caller memory into callee memory, rewriting the locals.
    /// 3. Call the callee; it returns a pointer to its return area (callee
    ///    memory), whose first 8 bytes are the result `(ptr, len)`.
    /// 4. [`Self::emit_ptr_pair_result_writeback_from_locals`]: allocate in
    ///    caller memory, transcode `callee_enc -> caller_enc` (or copy), walk
    ///    nested indirections, store `(new_ptr, len)` at the caller's retptr.
    /// 5. Post-return with the callee's return-area pointer.
    ///
    /// Any other result shape is refused, loudly: it is not emitted at all
    /// rather than emitted wrong.
    fn generate_transcoding_retptr_adapter(
        &self,
        site: &AdapterSite,
        merged: &MergedModule,
        options: &AdapterOptions,
        target_func: u32,
        callee_type_idx: u32,
        caller_type_idx: u32,
    ) -> Result<(u32, Function)> {
        let refuse = |why: &str| {
            Err(crate::Error::AdapterGeneration(format!(
                "#545: cannot transcode the call to '{}' ({}): {why}. meld will not emit an \
                 adapter it cannot make correct.",
                site.export_name, site.import_module
            )))
        };
        let callee_t = merged.types.get(callee_type_idx as usize).cloned();
        let caller_t = merged.types.get(caller_type_idx as usize).cloned();
        let (Some(callee_t), Some(caller_t)) = (callee_t, caller_t) else {
            return refuse("its caller or callee core type is unknown");
        };
        let caller_param_count = caller_t.params.len();
        let callee_param_count = callee_t.params.len();
        if caller_param_count != callee_param_count + 1 {
            return refuse("the caller lowers more than one extra (retptr) parameter");
        }
        let r = &site.requirements;
        // #602: with more than 16 flat params the caller lowers `(params_ptr,
        // retptr)` and the callee lifts `(params_ptr)`, which passes the count
        // check above. `pointer_pair_positions` still holds FLAT positions, so
        // the copy step below took `(params_ptr, retptr)` for a string's
        // `(ptr, len)`, and nothing copied the params area. Under multi memory
        // the fused module trapped where the unfused one returns.
        if r.params_area_byte_size.is_some() {
            return Err(Self::spilled_params_transcode_refusal(site, options));
        }
        let result_type = match r.result_wit_types.as_slice() {
            [
                t @ (crate::parser::ComponentValType::String
                | crate::parser::ComponentValType::List(_)),
            ] => t.clone(),
            _ => return refuse("its result is not a single string or list"),
        };
        if r.return_area_byte_size != Some(8) || r.result_pointer_pair_offsets != [0] {
            return refuse("its return area is not exactly one (ptr, len) pair");
        }
        if !site.crosses_memory || options.caller_memory == options.callee_memory {
            return refuse("caller and callee share a memory (see #361)");
        }
        // `emit_param_copy_step` resolves memories per component; the writeback
        // below uses the site's resolved ones. They must be the same memories.
        if crate::merger::component_memory_index(merged, site.from_component)
            != options.caller_memory
            || crate::merger::component_memory_index(merged, site.to_component)
                != options.callee_memory
        {
            return refuse("its resolved memories disagree with the components' memories");
        }
        let Some(caller_realloc) = options.caller_realloc else {
            return refuse("no caller realloc could be resolved for the result (#515)");
        };
        // Every param pointer pair needs its WIT type, so the copy step can
        // tell a string (transcoded) from a `list<u8>` (copied verbatim).
        if r.param_wit_types.len() < r.pointer_pair_positions.len() {
            return refuse("the WIT type of a (ptr, len) parameter is unknown");
        }
        // #600: the copy step skips conditional pairs. An `option<string>`
        // param next to a string result reached the callee uncopied.
        if let Some(why) = Self::copy_step_gap(site, options) {
            return Err(Self::untranscoded_shape_refusal(site, options, why));
        }
        Self::guard_async_cross_encoding_strings(site)?;

        // Locals: caller params, then the same 23-local scratch block the async
        // stackful adapter uses (offsets documented there: +0 param-step
        // new_ptr, +1..=+10 writeback + nested patch, +11..=+16 depth-1
        // nested, +12 param transcode, +17..=+22 result transcode), then one
        // more for the callee's return-area pointer.
        let l_scratch = caller_param_count as u32;
        let l_area = l_scratch + 23;
        let retptr_local = callee_param_count as u32;
        let mut body = Function::new([(24, wasm_encoder::ValType::I32)]);

        emit_resource_borrow_phase0(&mut body, &options.resource_rep_calls);

        self.emit_param_copy_step(
            &mut body,
            site,
            merged,
            &caller_t,
            caller_param_count,
            callee_param_count,
            l_scratch,
            l_scratch + 12,
            options.callee_realloc,
        );

        for i in 0..callee_param_count {
            body.instruction(&Instruction::LocalGet(i as u32));
        }
        body.instruction(&Instruction::Call(target_func));
        body.instruction(&Instruction::LocalSet(l_area));

        let area = |offset| wasm_encoder::MemArg {
            offset,
            align: 2,
            target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
            ordering: None,
        };
        body.instruction(&Instruction::LocalGet(l_area));
        body.instruction(&Instruction::I32Load(area(0)));
        body.instruction(&Instruction::LocalSet(l_scratch + 1));
        body.instruction(&Instruction::LocalGet(l_area));
        body.instruction(&Instruction::I32Load(area(4)));
        body.instruction(&Instruction::LocalSet(l_scratch + 2));

        self.emit_ptr_pair_result_writeback_from_locals(
            &mut body,
            Some(&result_type),
            retptr_local,
            caller_realloc,
            options.caller_memory,
            options.callee_memory,
            l_scratch + 1,
            l_scratch + 17,
            r.caller_encoding,
            r.callee_encoding,
            matches!(
                r.callee_encoding,
                Some(crate::parser::CanonStringEncoding::CompactUtf16)
            ),
        );

        if let Some(post_return) = options.callee_post_return {
            body.instruction(&Instruction::LocalGet(l_area));
            body.instruction(&Instruction::Call(post_return));
        }
        body.instruction(&Instruction::End);
        Ok((caller_type_idx, body))
    }

    /// #600: the refusal for a cross-encoding call in a shape no emitter
    /// transcodes. `why` names the shape.
    fn untranscoded_shape_refusal(
        site: &AdapterSite,
        options: &AdapterOptions,
        why: &str,
    ) -> crate::Error {
        crate::Error::AdapterGeneration(format!(
            "#600: the call to '{}' ({}) passes strings between components with different \
             string encodings ({:?} -> {:?}), in a shape meld does not transcode: {why}. \
             Refusing rather than handing the callee the caller's pointers.",
            site.export_name,
            site.import_module,
            options.caller_string_encoding,
            options.callee_string_encoding
        ))
    }

    /// What [`Self::emit_param_copy_step`] does NOT copy, as a reason to
    /// refuse, or `None` when the step covers every pointer the params carry.
    ///
    /// The step walks `pointer_pair_positions`, the UNCONDITIONAL `(ptr,
    /// len)` pairs. It never looks at `conditional_pointer_pairs`, so a
    /// string or list behind an option, result or variant discriminant would
    /// reach the callee as the caller's pointer (#600: measured with
    /// issue600-option-string-param-string-result, 1002 fused against 1069
    /// unfused). It converts no resource handle inside a copied list either.
    fn copy_step_gap(site: &AdapterSite, options: &AdapterOptions) -> Option<&'static str> {
        let r = &site.requirements;
        if !r.conditional_pointer_pairs.is_empty() {
            return Some("a string or list sits inside an option, result or variant parameter");
        }
        if r.param_wit_types.len() != r.pointer_pair_positions.len()
            || r.param_copy_layouts.len() != r.pointer_pair_positions.len()
        {
            return Some("the type of a (ptr, len) parameter is unknown");
        }
        if !options.inner_resource_fixups.is_empty() {
            return Some("a list parameter holds resource handles");
        }
        // The copy step reads the resolver's encodings, not the utf8 default
        // the route compared: with one side untraced (`None`: no canon lift or
        // lower matched, which is not the same as an absent option, which the
        // parser already reads as utf8) every string would be copied as it is.
        if r.caller_encoding.is_none() || r.callee_encoding.is_none() {
            return Some("the string encoding of one side of the call is unknown");
        }
        // Each pair on its own: a pointer inside a list element that the
        // emitter's type walk does not find stays a caller pointer.
        r.param_copy_layouts
            .iter()
            .zip(&r.param_wit_types)
            .find_map(|(layout, ty)| Self::param_pair_copy_gap(Some(layout), Some(ty)))
    }

    /// #603: a cross-encoding call with flat results whose strings are not
    /// the single `(ptr, len)` in params 0 and 1: a string behind another
    /// field of a flat record, several strings, a `list<string>`.
    ///
    /// The flat emitters in [`Self::generate_transcoding_adapter`] read
    /// params 0 and 1 whatever the signature. This adapter is the flat-result
    /// twin of [`Self::generate_transcoding_retptr_adapter`]: the same
    /// [`Self::emit_param_copy_step`] transcodes or copies every unconditional
    /// pair at its own flat position, then the callee is called with the
    /// rewritten locals and its flat results are returned (after post-return).
    /// The same guard decides which nested shapes the step transcodes.
    ///
    /// Refused (#600): anything [`Self::copy_step_gap`] names, own<T> results,
    /// and a call within one memory, which the copy step does not handle.
    fn generate_transcoding_flat_adapter(
        &self,
        site: &AdapterSite,
        merged: &MergedModule,
        options: &AdapterOptions,
        target_func: u32,
        type_idx: u32,
    ) -> Result<(u32, Function)> {
        let refuse = |why: &str| Err(Self::untranscoded_shape_refusal(site, options, why));
        let Some(func_type) = merged.types.get(type_idx as usize).cloned() else {
            return refuse("the callee's core type is unknown");
        };
        if let Some(why) = Self::copy_step_gap(site, options) {
            return refuse(why);
        }
        if !options.resource_new_calls.is_empty() {
            return refuse("the call returns an owned resource");
        }
        if !site.crosses_memory
            || options.caller_memory == options.callee_memory
            || crate::merger::component_memory_index(merged, site.from_component)
                != options.caller_memory
            || crate::merger::component_memory_index(merged, site.to_component)
                != options.callee_memory
        {
            return refuse(
                "caller and callee share a memory, where only a single top-level string \
                 parameter is transcoded",
            );
        }
        if options.callee_realloc.is_none() {
            return refuse("no callee realloc could be resolved (#515)");
        }
        // Nested shapes and directions the copy step would raw-copy.
        Self::guard_async_cross_encoding_strings(site).map_err(|e| {
            Self::untranscoded_shape_refusal(
                site,
                options,
                &format!("the copy step does not transcode it ({e})"),
            )
        })?;

        // Locals: params, then the copy step's block at the offsets the
        // return-area twin uses (+0 new_ptr, +1..=+10 the nested per-element
        // walk, 5 per depth and at most 2 deep, +12..=+17 the transcode
        // loops), then one per result when post-return needs them saved.
        let param_count = func_type.params.len();
        let l_scratch = param_count as u32;
        let transcode_base = l_scratch + 12;
        let result_base = l_scratch + 18;
        let mut local_decls = vec![(18u32, wasm_encoder::ValType::I32)];
        let save_results = options.callee_post_return.is_some();
        if save_results {
            local_decls.extend(func_type.results.iter().map(|t| (1u32, *t)));
        }
        let mut body = Function::new(local_decls);

        emit_resource_borrow_phase0(&mut body, &options.resource_rep_calls);

        self.emit_param_copy_step(
            &mut body,
            site,
            merged,
            &func_type,
            param_count,
            param_count,
            l_scratch,
            transcode_base,
            options.callee_realloc,
        );

        for i in 0..param_count {
            body.instruction(&Instruction::LocalGet(i as u32));
        }
        body.instruction(&Instruction::Call(target_func));

        if let Some(post_return) = options.callee_post_return {
            let n = func_type.results.len() as u32;
            for i in (0..n).rev() {
                body.instruction(&Instruction::LocalSet(result_base + i));
            }
            for i in 0..n {
                body.instruction(&Instruction::LocalGet(result_base + i));
            }
            body.instruction(&Instruction::Call(post_return));
            for i in 0..n {
                body.instruction(&Instruction::LocalGet(result_base + i));
            }
        }
        body.instruction(&Instruction::End);
        Ok((type_idx, body))
    }

    /// Generate an adapter with string transcoding
    fn generate_transcoding_adapter(
        &self,
        site: &AdapterSite,
        merged: &MergedModule,
        options: &AdapterOptions,
    ) -> Result<(u32, Function)> {
        // #515: the transcoding emitters fall back to a plain direct call when
        // there is no callee realloc -- the callee would then read the CALLER's
        // pointer (and, same-memory, the wrong encoding). Refuse instead.
        Self::require_reallocs_for_copy(site, options, false)?;
        if options.caller_string_encoding != options.callee_string_encoding
            && !site.requirements.pointer_pair_positions.is_empty()
            && options.callee_realloc.is_none()
        {
            return Err(crate::Error::AdapterGeneration(format!(
                "#515: the call to '{}' ({}) must transcode string/list parameters \
                 ({:?} -> {:?}) into the callee's memory, but no callee `realloc` could be \
                 resolved (the `canon lift` names none, or it could not be traced to a \
                 function). meld will not forward the caller's pointer unconverted.",
                site.export_name,
                site.import_module,
                options.caller_string_encoding,
                options.callee_string_encoding
            )));
        }
        let target_func = self.resolve_target_function(site, merged)?;
        let type_idx = merged
            .defined_func(target_func)
            .map(|f| f.type_idx)
            .unwrap_or(0);

        // #545: a string/list RESULT makes the caller lower with a retptr,
        // `(params.., retptr) -> ()`, while the callee lifts `(params..) ->
        // i32` (a pointer to its return area). The flat emitters below take
        // the CALLEE's type and transcode params only, so they produced an
        // adapter the caller cannot call (invalid module). Route that shape
        // to the retptr emitter, which also transcodes the result back.
        if let Some(caller_type_idx) = self.retptr_caller_type(site, merged, type_idx) {
            return self.generate_transcoding_retptr_adapter(
                site,
                merged,
                options,
                target_func,
                type_idx,
                caller_type_idx,
            );
        }

        // #600: the flat emitters below transcode exactly one buffer, the
        // (ptr, len) pair in params 0 and 1, and forward every other param
        // unchanged. Any other shape (a `list<string>`, a second string or
        // list, a string inside a record, a spilled params area) reached them
        // too: the callee got the caller's pointers, with no error. Refuse
        // every shape the emitters do not transcode.
        let r = &site.requirements;
        // #602: a spilled params area is one of those shapes. It is refused
        // under its own issue, so the message says what is missing.
        if options.caller_string_encoding != options.callee_string_encoding
            && r.params_area_byte_size.is_some()
        {
            return Err(Self::spilled_params_transcode_refusal(site, options));
        }
        // `param_wit_types` has one entry per UNCONDITIONAL (ptr, len) pair, so
        // it cannot see a string behind an option, result or variant
        // discriminant: `f(s: string, o: option<string>)` passed this test and
        // `o` reached the callee as the caller's pointer and length (#600,
        // found with issue600-string-and-option-string). Conditional pairs
        // are checked on their own.
        if options.caller_string_encoding != options.callee_string_encoding
            && !(r.pointer_pair_positions.as_slice() == [0]
                && r.conditional_pointer_pairs.is_empty()
                && matches!(
                    r.param_wit_types.as_slice(),
                    [crate::parser::ComponentValType::String]
                ))
        {
            // #603: every other shape goes to the copy-step adapter, which
            // transcodes each unconditional pair where it sits, or refuses.
            return self.generate_transcoding_flat_adapter(
                site,
                merged,
                options,
                target_func,
                type_idx,
            );
        }

        let func_type = merged.types.get(type_idx as usize);
        let param_count = func_type.map(|t| t.params.len()).unwrap_or(0);
        let result_count = func_type.map(|t| t.results.len()).unwrap_or(0);
        let result_types: Vec<wasm_encoder::ValType> =
            func_type.map(|t| t.results.clone()).unwrap_or_default();
        let needs_post_return_save = options.callee_post_return.is_some() && result_count > 0;

        // Determine how many scratch locals are needed for transcoding
        let needs_transcoding_locals = !matches!(
            (
                options.caller_string_encoding,
                options.callee_string_encoding
            ),
            (StringEncoding::Utf8, StringEncoding::Utf8)
        );

        // Scratch locals: src_idx, dst_idx, out_ptr, cu/byte, code_point, and
        // a 6th unit. In the UTF-16→UTF-8 direction the 6th unit is `cu2`
        // (the second surrogate unit, used by the low-surrogate validation —
        // LS-P-16 mid-string mitigation). In the UTF-8→UTF-16 direction the
        // 6th unit is `cont` (a continuation byte being validated — #251
        // malformed-UTF-8 hardening: invalid continuation / lead / overlong /
        // surrogate / out-of-range detection). Only one direction's transcoder
        // runs per generated function, so the two uses never alias.
        let scratch_locals: u32 = if needs_transcoding_locals { 6 } else { 0 };
        let post_return_base = param_count as u32 + scratch_locals;

        let mut local_decls: Vec<(u32, wasm_encoder::ValType)> = Vec::new();
        if scratch_locals > 0 {
            local_decls.push((scratch_locals, wasm_encoder::ValType::I32));
        }
        if needs_post_return_save {
            for ty in &result_types {
                local_decls.push((1, *ty));
            }
        }
        let mut func = Function::new(local_decls);

        // Phase 0: Convert borrow resource handles
        emit_resource_borrow_phase0(&mut func, &options.resource_rep_calls);

        // The #253 latin1+utf16 transcoders dispatch on the length tag with an
        // `If`/`Else` whose two legs each call the target and leave the
        // function's result on the stack. The block must therefore carry the
        // function's result type so the value isn't trapped inside the block.
        // Flat string-call results are 0 or 1 value (multi-value returns go
        // through a retptr param); we only need Empty / single-result here.
        let transcode_block_ty = match result_types.as_slice() {
            [] => wasm_encoder::BlockType::Empty,
            [ty] => wasm_encoder::BlockType::Result(*ty),
            _ => {
                return Err(crate::Error::AdapterGeneration(format!(
                    "string transcoding with {} flat results is unsupported \
                     (expected 0 or 1; multi-value returns use a retptr) — see #253",
                    result_types.len()
                )));
            }
        };

        // Generate transcoding logic based on encoding pair

        match (
            options.caller_string_encoding,
            options.callee_string_encoding,
        ) {
            (StringEncoding::Utf8, StringEncoding::Utf8) => {
                // No transcoding needed, just copy
                for i in 0..param_count {
                    func.instruction(&Instruction::LocalGet(i as u32));
                }
                func.instruction(&Instruction::Call(target_func));
            }

            (StringEncoding::Utf8, StringEncoding::Utf16) => {
                // UTF-8 to UTF-16 transcoding
                // This would call a transcoding helper function
                self.emit_utf8_to_utf16_transcode(&mut func, param_count, target_func, options);
            }

            (StringEncoding::Utf16, StringEncoding::Utf8) => {
                // UTF-16 to UTF-8 transcoding
                self.emit_utf16_to_utf8_transcode(&mut func, param_count, target_func, options);
            }

            (StringEncoding::Latin1, StringEncoding::Utf8) => {
                // latin1+utf16 → UTF-8. Branches on the source length tag
                // (#253): tag-clear takes the 1-byte Latin-1 path; tag-set
                // re-reads the source as UTF-16 and transcodes to UTF-8.
                self.emit_latin1_to_utf8_transcode(
                    &mut func,
                    param_count,
                    target_func,
                    options,
                    transcode_block_ty,
                );
            }

            (StringEncoding::Latin1, StringEncoding::Utf16) => {
                // #253: latin1+utf16 → UTF-16. Branches on the source length
                // tag: tag-clear zero-extends each Latin-1 byte; tag-set does a
                // verbatim UTF-16 code-unit copy.
                self.emit_latin1_to_utf16_transcode(
                    &mut func,
                    param_count,
                    target_func,
                    options,
                    transcode_block_ty,
                );
            }

            (StringEncoding::Utf8, StringEncoding::Latin1) => {
                // #253: UTF-8 → latin1+utf16. Two-phase encoder: if every code
                // point ≤ 0xFF, write Latin-1 (tag clear); else write UTF-16
                // (tag set).
                self.emit_utf8_to_latin1_transcode(
                    &mut func,
                    param_count,
                    target_func,
                    options,
                    transcode_block_ty,
                );
            }

            (StringEncoding::Utf16, StringEncoding::Latin1) => {
                // #253: UTF-16 → latin1+utf16. Two-phase encoder mirroring the
                // UTF-8 case but scanning UTF-16 code units / surrogate pairs.
                self.emit_utf16_to_latin1_transcode(
                    &mut func,
                    param_count,
                    target_func,
                    options,
                    transcode_block_ty,
                );
            }

            (caller_enc, callee_enc) if caller_enc == callee_enc => {
                // Same encoding (e.g. Utf16→Utf16, Latin1→Latin1): no
                // transcoding needed, a verbatim copy is correct.
                for i in 0..param_count {
                    func.instruction(&Instruction::LocalGet(i as u32));
                }
                func.instruction(&Instruction::Call(target_func));
            }

            (caller_enc, callee_enc) => {
                // #253: a cross-encoding pair with no transcoder implemented
                // (e.g. Latin1→Utf16, Utf8→Latin1, Utf16→Latin1 — note
                // CompactUTF16 maps to Latin1). Previously this fell through
                // to a verbatim byte copy, silently MIS-transcoding
                // well-formed input (H-4.4). Fail loudly instead of emitting
                // a wrong adapter — the per-pair transcoders are tracked as
                // follow-up work. Reaching here means the resolver requested
                // a transcoding meld cannot yet perform correctly.
                return Err(crate::Error::AdapterGeneration(format!(
                    "unsupported string transcoding: {caller_enc:?} -> {callee_enc:?} \
                     (no transcoder implemented; a verbatim copy would silently \
                     corrupt well-formed input — see #253)"
                )));
            }
        }

        // Post-return: call cabi_post_return with the function's flat return values
        if let Some(post_return_func) = options.callee_post_return {
            if result_count > 0 {
                // Save return values to scratch locals (pop in reverse order)
                for i in (0..result_count).rev() {
                    func.instruction(&Instruction::LocalSet(post_return_base + i as u32));
                }
                // Pass saved values to cabi_post_return
                for i in 0..result_count {
                    func.instruction(&Instruction::LocalGet(post_return_base + i as u32));
                }
                func.instruction(&Instruction::Call(post_return_func));
                // Push return values back for the caller
                for i in 0..result_count {
                    func.instruction(&Instruction::LocalGet(post_return_base + i as u32));
                }
            } else {
                // No results — just call post-return
                func.instruction(&Instruction::Call(post_return_func));
            }
        }

        func.instruction(&Instruction::End);

        Ok((type_idx, func))
    }

    /// Emit UTF-8 to UTF-16 transcoding
    ///
    /// Decodes variable-length UTF-8 (1-4 bytes per code point) and encodes
    /// as UTF-16 (1-2 code units per code point, with surrogate pairs for
    /// code points >= U+10000).
    ///
    /// Assumes params start with (ptr: i32, len: i32) where len is byte count.
    /// Calls target with (out_ptr: i32, code_unit_count: i32, ...rest).
    fn emit_utf8_to_utf16_transcode(
        &self,
        func: &mut Function,
        param_count: usize,
        target_func: u32,
        options: &AdapterOptions,
    ) {
        let callee_realloc = match options.callee_realloc {
            Some(idx) => idx,
            None => {
                log::warn!(
                    "UTF-8→UTF-16 transcode: no callee realloc, falling back to direct call"
                );
                for i in 0..param_count {
                    func.instruction(&Instruction::LocalGet(i as u32));
                }
                func.instruction(&Instruction::Call(target_func));
                return;
            }
        };

        // Scratch locals: src_idx, dst_idx (code units), out_ptr, byte,
        // code_point, and cont (a continuation byte being validated — #251).
        let src_idx_local = param_count as u32;
        let dst_idx_local = param_count as u32 + 1;
        let out_ptr_local = param_count as u32 + 2;
        let byte_local = param_count as u32 + 3;
        let cp_local = param_count as u32 + 4;
        let cont_local = param_count as u32 + 5;

        // Source reads use caller_memory, destination writes use callee_memory
        let src_mem8 = wasm_encoder::MemArg {
            offset: 0,
            align: 0,
            target: wasm_encoder::MemArgTarget::Memory(options.caller_memory),
            ordering: None,
        };
        let dst_mem16 = wasm_encoder::MemArg {
            offset: 0,
            align: 1,
            target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
            ordering: None,
        };

        // Step 1: Allocate output buffer = 2 * input_len bytes via cabi_realloc
        // (each UTF-8 byte produces at most one UTF-16 code unit = 2 bytes).
        // Guards against the two memory-safety hazards identified in LS-A-7:
        //   (a) i32.mul is modulo 2^32 — trap if len > u32::MAX/2 before the
        //       multiply, so alloc_size cannot wrap below the actual required
        //       byte count that the transcode loop will write.
        //   (b) cabi_realloc may return 0 on OOM — trap before writing so
        //       the loop cannot corrupt callee memory at offset 0.
        let callee_align = alignment_for_encoding(options.callee_string_encoding);
        func.instruction(&Instruction::LocalGet(1)); // input_len
        func.instruction(&Instruction::I32Const((u32::MAX / 2) as i32));
        func.instruction(&Instruction::I32GtU);
        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        func.instruction(&Instruction::Unreachable);
        func.instruction(&Instruction::End);

        // #621: alloc_size = 2 * input_len; a NULL answer traps only when
        // the request was nonzero (LS-A-7 leg b).
        emit_checked_realloc(func, callee_realloc, out_ptr_local, callee_align, |b| {
            b.instruction(&Instruction::LocalGet(1));
            b.instruction(&Instruction::I32Const(2));
            b.instruction(&Instruction::I32Mul);
        });

        // Step 2: Initialize loop counters
        func.instruction(&Instruction::I32Const(0));
        func.instruction(&Instruction::LocalSet(src_idx_local));
        func.instruction(&Instruction::I32Const(0));
        func.instruction(&Instruction::LocalSet(dst_idx_local));

        // Step 3: Transcoding loop
        func.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        func.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));

        // if src_idx >= input_len, break
        func.instruction(&Instruction::LocalGet(src_idx_local));
        func.instruction(&Instruction::LocalGet(1));
        func.instruction(&Instruction::I32GeU);
        func.instruction(&Instruction::BrIf(1));

        // Read lead byte from caller memory
        func.instruction(&Instruction::LocalGet(0));
        func.instruction(&Instruction::LocalGet(src_idx_local));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::I32Load8U(src_mem8));
        func.instruction(&Instruction::LocalSet(byte_local));

        // --- Decode UTF-8 sequence into code_point, advance src_idx ---
        //
        // #251 malformed-UTF-8 hardening. The decode arms below validate the
        // *content* of every multi-byte sequence, not just (LS-P-19)
        // truncation. The Canonical ABI's `load_string_from_range` traps on
        // any ill-formed UTF-8 (`except UnicodeError: trap()`; H-4.4
        // incorrect transcoding), so every invalid case below emits
        // `unreachable` (#598 / SR-134).
        //
        // Helper closures keep the repeated WASM emission DRY:

        // Emit: trap on invalid UTF-8.
        let emit_invalid_trap = |func: &mut Function| {
            // Invalid encoding traps, as `load_string_from_range` does (#598 / SR-134).
            func.instruction(&Instruction::Unreachable);
        };

        // Push mem8[ptr + src_idx + off] onto the stack (a continuation byte).
        let push_byte_at = |func: &mut Function, off: i32| {
            func.instruction(&Instruction::LocalGet(0));
            func.instruction(&Instruction::LocalGet(src_idx_local));
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::I32Const(off));
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::I32Load8U(src_mem8));
        };

        // Push: (cont_local & 0xC0) != 0x80  (true => NOT a continuation byte).
        let push_not_continuation = |func: &mut Function| {
            func.instruction(&Instruction::LocalGet(cont_local));
            func.instruction(&Instruction::I32Const(0xC0));
            func.instruction(&Instruction::I32And);
            func.instruction(&Instruction::I32Const(0x80));
            func.instruction(&Instruction::I32Ne);
        };

        // if byte < 0x80: 1-byte ASCII
        func.instruction(&Instruction::LocalGet(byte_local));
        func.instruction(&Instruction::I32Const(0x80));
        func.instruction(&Instruction::I32LtU);
        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        {
            // code_point = byte
            func.instruction(&Instruction::LocalGet(byte_local));
            func.instruction(&Instruction::LocalSet(cp_local));
            // src_idx += 1
            func.instruction(&Instruction::LocalGet(src_idx_local));
            func.instruction(&Instruction::I32Const(1));
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::LocalSet(src_idx_local));
        }
        func.instruction(&Instruction::Else);
        {
            // if byte < 0xC2: invalid lead — a lone continuation byte
            // (0x80–0xBF) masquerading as a lead, or an overlong 2-byte lead
            // (0xC0, 0xC1). #251 case 2. Reject before the 2-byte arm so these
            // never enter the decoder. → trap.
            func.instruction(&Instruction::LocalGet(byte_local));
            func.instruction(&Instruction::I32Const(0xC2));
            func.instruction(&Instruction::I32LtU);
            func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
            {
                emit_invalid_trap(func);
            }
            func.instruction(&Instruction::Else);
            {
                // if byte < 0xE0: 2-byte sequence (lead 0xC2–0xDF, well-formed).
                func.instruction(&Instruction::LocalGet(byte_local));
                func.instruction(&Instruction::I32Const(0xE0));
                func.instruction(&Instruction::I32LtU);
                func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                {
                    // LS-P-19: trap when the 2-byte sequence's continuation
                    // byte would be read past the end of input (truncated
                    // multi-byte lead), as `load_string_from_range` does.
                    func.instruction(&Instruction::LocalGet(src_idx_local));
                    func.instruction(&Instruction::I32Const(1));
                    func.instruction(&Instruction::I32Add);
                    func.instruction(&Instruction::LocalGet(1));
                    func.instruction(&Instruction::I32GeU);
                    func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                    {
                        // Truncated 2-byte lead → trap.
                        emit_invalid_trap(func);
                    }
                    func.instruction(&Instruction::Else);
                    {
                        // #251 case 1: validate the continuation byte.
                        push_byte_at(func, 1);
                        func.instruction(&Instruction::LocalSet(cont_local));
                        push_not_continuation(func);
                        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                        {
                            // b1 is not a continuation byte → trap.
                            emit_invalid_trap(func);
                        }
                        func.instruction(&Instruction::Else);
                        {
                            // cp = (byte & 0x1F) << 6 | (b1 & 0x3F).
                            // Lead >= 0xC2 guarantees cp >= 0x80, so no overlong
                            // check is needed (the 0xC0/0xC1 leads were rejected
                            // above).
                            func.instruction(&Instruction::LocalGet(byte_local));
                            func.instruction(&Instruction::I32Const(0x1F));
                            func.instruction(&Instruction::I32And);
                            func.instruction(&Instruction::I32Const(6));
                            func.instruction(&Instruction::I32Shl);
                            func.instruction(&Instruction::LocalGet(cont_local));
                            func.instruction(&Instruction::I32Const(0x3F));
                            func.instruction(&Instruction::I32And);
                            func.instruction(&Instruction::I32Or);
                            func.instruction(&Instruction::LocalSet(cp_local));
                            // src_idx += 2
                            func.instruction(&Instruction::LocalGet(src_idx_local));
                            func.instruction(&Instruction::I32Const(2));
                            func.instruction(&Instruction::I32Add);
                            func.instruction(&Instruction::LocalSet(src_idx_local));
                        }
                        func.instruction(&Instruction::End); // end 2-byte continuation check
                    }
                    func.instruction(&Instruction::End); // end LS-P-19 (2-byte) check
                }
                func.instruction(&Instruction::Else);
                {
                    // if byte < 0xF0: 3-byte sequence (lead 0xE0–0xEF).
                    func.instruction(&Instruction::LocalGet(byte_local));
                    func.instruction(&Instruction::I32Const(0xF0));
                    func.instruction(&Instruction::I32LtU);
                    func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                    {
                        // LS-P-19: trap when the 3-byte sequence's
                        // continuation bytes would extend past the end of
                        // input (`load_string_from_range`).
                        func.instruction(&Instruction::LocalGet(src_idx_local));
                        func.instruction(&Instruction::I32Const(2));
                        func.instruction(&Instruction::I32Add);
                        func.instruction(&Instruction::LocalGet(1));
                        func.instruction(&Instruction::I32GeU);
                        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                        {
                            // Truncated 3-byte lead → trap.
                            emit_invalid_trap(func);
                        }
                        func.instruction(&Instruction::Else);
                        {
                            // #251 case 1: validate BOTH continuation bytes.
                            // not_cont(b1) | not_cont(b2) → reject.
                            push_byte_at(func, 1);
                            func.instruction(&Instruction::LocalSet(cont_local));
                            push_not_continuation(func);
                            push_byte_at(func, 2);
                            func.instruction(&Instruction::LocalSet(cont_local));
                            push_not_continuation(func);
                            func.instruction(&Instruction::I32Or);
                            func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                            {
                                // A continuation byte is not 10xxxxxx → trap.
                                emit_invalid_trap(func);
                            }
                            func.instruction(&Instruction::Else);
                            {
                                // cp = (byte & 0x0F) << 12 | (b1 & 0x3F) << 6 | (b2 & 0x3F)
                                func.instruction(&Instruction::LocalGet(byte_local));
                                func.instruction(&Instruction::I32Const(0x0F));
                                func.instruction(&Instruction::I32And);
                                func.instruction(&Instruction::I32Const(12));
                                func.instruction(&Instruction::I32Shl);
                                // b1
                                push_byte_at(func, 1);
                                func.instruction(&Instruction::I32Const(0x3F));
                                func.instruction(&Instruction::I32And);
                                func.instruction(&Instruction::I32Const(6));
                                func.instruction(&Instruction::I32Shl);
                                func.instruction(&Instruction::I32Or);
                                // b2
                                push_byte_at(func, 2);
                                func.instruction(&Instruction::I32Const(0x3F));
                                func.instruction(&Instruction::I32And);
                                func.instruction(&Instruction::I32Or);
                                func.instruction(&Instruction::LocalSet(cp_local));
                                // #251 cases 3 & 4: reject overlong
                                // (cp < 0x800) and UTF-8-encoded surrogates
                                // (0xD800 <= cp < 0xE000). overlong | surrogate.
                                func.instruction(&Instruction::LocalGet(cp_local));
                                func.instruction(&Instruction::I32Const(0x800));
                                func.instruction(&Instruction::I32LtU);
                                func.instruction(&Instruction::LocalGet(cp_local));
                                func.instruction(&Instruction::I32Const(0xD800));
                                func.instruction(&Instruction::I32GeU);
                                func.instruction(&Instruction::LocalGet(cp_local));
                                func.instruction(&Instruction::I32Const(0xE000));
                                func.instruction(&Instruction::I32LtU);
                                func.instruction(&Instruction::I32And);
                                func.instruction(&Instruction::I32Or);
                                func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                                {
                                    // Overlong or surrogate → trap.
                                    emit_invalid_trap(func);
                                }
                                func.instruction(&Instruction::Else);
                                {
                                    // Well-formed 3-byte. src_idx += 3.
                                    func.instruction(&Instruction::LocalGet(src_idx_local));
                                    func.instruction(&Instruction::I32Const(3));
                                    func.instruction(&Instruction::I32Add);
                                    func.instruction(&Instruction::LocalSet(src_idx_local));
                                }
                                func.instruction(&Instruction::End); // end 3-byte overlong/surrogate check
                            }
                            func.instruction(&Instruction::End); // end 3-byte continuation check
                        }
                        func.instruction(&Instruction::End); // end LS-P-19 (3-byte) check
                    }
                    func.instruction(&Instruction::Else);
                    {
                        // 4-byte sequence (byte >= 0xF0).
                        // #251 case 2: leads 0xF5–0xFF can only produce
                        // out-of-range code points; reject them up front so
                        // they never enter the 4-byte decoder.
                        func.instruction(&Instruction::LocalGet(byte_local));
                        func.instruction(&Instruction::I32Const(0xF5));
                        func.instruction(&Instruction::I32GeU);
                        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                        {
                            emit_invalid_trap(func);
                        }
                        func.instruction(&Instruction::Else);
                        {
                            // LS-P-19: trap when the 4-byte sequence's
                            // continuation bytes would extend past the end of
                            // input (`load_string_from_range`) — without this
                            // guard a truncated 4-byte lead at the buffer tail
                            // reads up to 3 bytes of attacker-adjacent caller
                            // memory.
                            func.instruction(&Instruction::LocalGet(src_idx_local));
                            func.instruction(&Instruction::I32Const(3));
                            func.instruction(&Instruction::I32Add);
                            func.instruction(&Instruction::LocalGet(1));
                            func.instruction(&Instruction::I32GeU);
                            func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                            {
                                // Truncated 4-byte lead → trap.
                                emit_invalid_trap(func);
                            }
                            func.instruction(&Instruction::Else);
                            {
                                // #251 case 1: validate all THREE continuation bytes.
                                push_byte_at(func, 1);
                                func.instruction(&Instruction::LocalSet(cont_local));
                                push_not_continuation(func);
                                push_byte_at(func, 2);
                                func.instruction(&Instruction::LocalSet(cont_local));
                                push_not_continuation(func);
                                func.instruction(&Instruction::I32Or);
                                push_byte_at(func, 3);
                                func.instruction(&Instruction::LocalSet(cont_local));
                                push_not_continuation(func);
                                func.instruction(&Instruction::I32Or);
                                func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                                {
                                    // A continuation byte is not 10xxxxxx → trap.
                                    emit_invalid_trap(func);
                                }
                                func.instruction(&Instruction::Else);
                                {
                                    // cp = (byte & 0x07) << 18 | (b1 & 0x3F) << 12 | (b2 & 0x3F) << 6 | (b3 & 0x3F)
                                    func.instruction(&Instruction::LocalGet(byte_local));
                                    func.instruction(&Instruction::I32Const(0x07));
                                    func.instruction(&Instruction::I32And);
                                    func.instruction(&Instruction::I32Const(18));
                                    func.instruction(&Instruction::I32Shl);
                                    // b1
                                    push_byte_at(func, 1);
                                    func.instruction(&Instruction::I32Const(0x3F));
                                    func.instruction(&Instruction::I32And);
                                    func.instruction(&Instruction::I32Const(12));
                                    func.instruction(&Instruction::I32Shl);
                                    func.instruction(&Instruction::I32Or);
                                    // b2
                                    push_byte_at(func, 2);
                                    func.instruction(&Instruction::I32Const(0x3F));
                                    func.instruction(&Instruction::I32And);
                                    func.instruction(&Instruction::I32Const(6));
                                    func.instruction(&Instruction::I32Shl);
                                    func.instruction(&Instruction::I32Or);
                                    // b3
                                    push_byte_at(func, 3);
                                    func.instruction(&Instruction::I32Const(0x3F));
                                    func.instruction(&Instruction::I32And);
                                    func.instruction(&Instruction::I32Or);
                                    func.instruction(&Instruction::LocalSet(cp_local));
                                    // #251 cases 3 & 5: reject overlong
                                    // (cp < 0x10000) and out-of-range
                                    // (cp > 0x10FFFF). overlong | oor.
                                    func.instruction(&Instruction::LocalGet(cp_local));
                                    func.instruction(&Instruction::I32Const(0x10000));
                                    func.instruction(&Instruction::I32LtU);
                                    func.instruction(&Instruction::LocalGet(cp_local));
                                    func.instruction(&Instruction::I32Const(0x10FFFF));
                                    func.instruction(&Instruction::I32GtU);
                                    func.instruction(&Instruction::I32Or);
                                    func.instruction(&Instruction::If(
                                        wasm_encoder::BlockType::Empty,
                                    ));
                                    {
                                        // Overlong or out-of-range → trap.
                                        emit_invalid_trap(func);
                                    }
                                    func.instruction(&Instruction::Else);
                                    {
                                        // Well-formed 4-byte. src_idx += 4.
                                        func.instruction(&Instruction::LocalGet(src_idx_local));
                                        func.instruction(&Instruction::I32Const(4));
                                        func.instruction(&Instruction::I32Add);
                                        func.instruction(&Instruction::LocalSet(src_idx_local));
                                    }
                                    func.instruction(&Instruction::End); // end 4-byte overlong/oor check
                                }
                                func.instruction(&Instruction::End); // end 4-byte continuation check
                            }
                            func.instruction(&Instruction::End); // end LS-P-19 (4-byte) check
                        }
                        func.instruction(&Instruction::End); // end 4-byte invalid-lead check
                    }
                    func.instruction(&Instruction::End); // end 3-byte vs 4-byte
                }
                func.instruction(&Instruction::End); // end 2-byte vs 3+byte
            }
            func.instruction(&Instruction::End); // end invalid-lead vs valid-multibyte
        }
        func.instruction(&Instruction::End); // end 1-byte vs 2+byte

        // --- Encode code_point as UTF-16 ---

        // if code_point < 0x10000: BMP, single code unit
        func.instruction(&Instruction::LocalGet(cp_local));
        func.instruction(&Instruction::I32Const(0x10000));
        func.instruction(&Instruction::I32LtU);
        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        {
            // out[dst_idx * 2] = code_point as u16
            func.instruction(&Instruction::LocalGet(out_ptr_local));
            func.instruction(&Instruction::LocalGet(dst_idx_local));
            func.instruction(&Instruction::I32Const(1));
            func.instruction(&Instruction::I32Shl);
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::LocalGet(cp_local));
            func.instruction(&Instruction::I32Store16(dst_mem16));
            // dst_idx += 1
            func.instruction(&Instruction::LocalGet(dst_idx_local));
            func.instruction(&Instruction::I32Const(1));
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::LocalSet(dst_idx_local));
        }
        func.instruction(&Instruction::Else);
        {
            // Supplementary plane: surrogate pair
            // high = 0xD800 + ((code_point - 0x10000) >> 10)
            func.instruction(&Instruction::LocalGet(out_ptr_local));
            func.instruction(&Instruction::LocalGet(dst_idx_local));
            func.instruction(&Instruction::I32Const(1));
            func.instruction(&Instruction::I32Shl);
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::I32Const(0xD800));
            func.instruction(&Instruction::LocalGet(cp_local));
            func.instruction(&Instruction::I32Const(0x10000));
            func.instruction(&Instruction::I32Sub);
            func.instruction(&Instruction::I32Const(10));
            func.instruction(&Instruction::I32ShrU);
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::I32Store16(dst_mem16));

            // low = 0xDC00 + ((code_point - 0x10000) & 0x3FF)
            func.instruction(&Instruction::LocalGet(out_ptr_local));
            func.instruction(&Instruction::LocalGet(dst_idx_local));
            func.instruction(&Instruction::I32Const(1));
            func.instruction(&Instruction::I32Shl);
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::I32Const(2));
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::I32Const(0xDC00));
            func.instruction(&Instruction::LocalGet(cp_local));
            func.instruction(&Instruction::I32Const(0x10000));
            func.instruction(&Instruction::I32Sub);
            func.instruction(&Instruction::I32Const(0x3FF));
            func.instruction(&Instruction::I32And);
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::I32Store16(dst_mem16));

            // dst_idx += 2 (two code units)
            func.instruction(&Instruction::LocalGet(dst_idx_local));
            func.instruction(&Instruction::I32Const(2));
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::LocalSet(dst_idx_local));
        }
        func.instruction(&Instruction::End); // end BMP vs supplementary

        // Continue loop
        func.instruction(&Instruction::Br(0));

        func.instruction(&Instruction::End); // end loop
        func.instruction(&Instruction::End); // end block

        // Step 4: Call target with (out_ptr, code_unit_count, ...rest params)
        func.instruction(&Instruction::LocalGet(out_ptr_local));
        func.instruction(&Instruction::LocalGet(dst_idx_local));
        for i in 2..param_count {
            func.instruction(&Instruction::LocalGet(i as u32));
        }
        func.instruction(&Instruction::Call(target_func));
    }

    /// Emit UTF-16 to UTF-8 transcoding
    ///
    /// Reads UTF-16 code units (2 bytes each), handles surrogate pairs for
    /// code points >= U+10000, and encodes as variable-length UTF-8 (1-4 bytes).
    ///
    /// Assumes params start with (ptr: i32, len: i32) where len is code unit count.
    /// Calls target with (out_ptr: i32, byte_len: i32, ...rest).
    fn emit_utf16_to_utf8_transcode(
        &self,
        func: &mut Function,
        param_count: usize,
        target_func: u32,
        options: &AdapterOptions,
    ) {
        let callee_realloc = match options.callee_realloc {
            Some(idx) => idx,
            None => {
                log::warn!(
                    "UTF-16→UTF-8 transcode: no callee realloc, falling back to direct call"
                );
                for i in 0..param_count {
                    func.instruction(&Instruction::LocalGet(i as u32));
                }
                func.instruction(&Instruction::Call(target_func));
                return;
            }
        };

        // Scratch locals: src_idx (code units), dst_idx (bytes), out_ptr, cu, code_point
        let src_idx_local = param_count as u32;
        let dst_idx_local = param_count as u32 + 1;
        let out_ptr_local = param_count as u32 + 2;
        let cu_local = param_count as u32 + 3;
        let cp_local = param_count as u32 + 4;
        let cu2_local = param_count as u32 + 5;

        // Source reads (UTF-16) use caller_memory, destination writes (UTF-8) use callee_memory
        let src_mem16 = wasm_encoder::MemArg {
            offset: 0,
            align: 1,
            target: wasm_encoder::MemArgTarget::Memory(options.caller_memory),
            ordering: None,
        };
        let dst_mem8 = wasm_encoder::MemArg {
            offset: 0,
            align: 0,
            target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
            ordering: None,
        };

        // Step 1: Allocate output buffer = 3 * input_code_units bytes
        // (worst case: all BMP chars in U+0800-U+FFFF → 3 bytes UTF-8 each).
        // See LS-A-7: guard against i32.mul wrap (leg a) and cabi_realloc
        // OOM (leg b) before writing into callee memory.
        let callee_align = alignment_for_encoding(options.callee_string_encoding);
        func.instruction(&Instruction::LocalGet(1)); // input_len
        func.instruction(&Instruction::I32Const((u32::MAX / 3) as i32));
        func.instruction(&Instruction::I32GtU);
        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        func.instruction(&Instruction::Unreachable);
        func.instruction(&Instruction::End);

        // #621: alloc_size = 3 * input_len; a NULL answer traps only when
        // the request was nonzero (LS-A-7 leg b).
        emit_checked_realloc(func, callee_realloc, out_ptr_local, callee_align, |b| {
            b.instruction(&Instruction::LocalGet(1));
            b.instruction(&Instruction::I32Const(3));
            b.instruction(&Instruction::I32Mul);
        });

        // Step 2: Initialize loop counters
        func.instruction(&Instruction::I32Const(0));
        func.instruction(&Instruction::LocalSet(src_idx_local));
        func.instruction(&Instruction::I32Const(0));
        func.instruction(&Instruction::LocalSet(dst_idx_local));

        // Step 3: Transcoding loop
        func.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        func.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));

        // if src_idx >= input_len (code units), break
        func.instruction(&Instruction::LocalGet(src_idx_local));
        func.instruction(&Instruction::LocalGet(1));
        func.instruction(&Instruction::I32GeU);
        func.instruction(&Instruction::BrIf(1));

        // Read code unit: cu = mem16[ptr + src_idx * 2]
        func.instruction(&Instruction::LocalGet(0));
        func.instruction(&Instruction::LocalGet(src_idx_local));
        func.instruction(&Instruction::I32Const(1));
        func.instruction(&Instruction::I32Shl);
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::I32Load16U(src_mem16));
        func.instruction(&Instruction::LocalSet(cu_local));

        // --- Detect surrogate pairs ---
        // if cu >= 0xD800 && cu < 0xDC00: high surrogate
        func.instruction(&Instruction::LocalGet(cu_local));
        func.instruction(&Instruction::I32Const(0xD800_u32 as i32));
        func.instruction(&Instruction::I32GeU);
        func.instruction(&Instruction::LocalGet(cu_local));
        func.instruction(&Instruction::I32Const(0xDC00_u32 as i32));
        func.instruction(&Instruction::I32LtU);
        func.instruction(&Instruction::I32And);
        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        {
            // LS-P-16: trap when a lone high surrogate sits at the last code
            // unit of the input (this also closes a 2-byte OOB read into
            // adjacent caller linear memory). `load_string_from_range`
            // traps on malformed UTF-16 (`except UnicodeError: trap()`),
            // #598 / SR-134. When `src_idx + 1 >= input_len` take the trap
            // path; otherwise read the low surrogate and compute the full
            // code point.
            func.instruction(&Instruction::LocalGet(src_idx_local));
            func.instruction(&Instruction::I32Const(1));
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::LocalGet(1));
            func.instruction(&Instruction::I32GeU);
            func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
            {
                // Invalid encoding traps, as `load_string_from_range` does (#598 / SR-134).
                func.instruction(&Instruction::Unreachable);
            }
            func.instruction(&Instruction::Else);
            {
                // High surrogate with at least one more code unit available.
                // LS-P-16 (mid-string mitigation): validate that the next
                // unit is actually a low surrogate before treating this as a
                // pair. An unvalidated second unit (e.g. a high surrogate
                // followed by an ASCII char) underflows `cu2 - 0xDC00` and
                // yields a garbage code point that the 4-byte encoder writes
                // into callee memory (H-4.4 incorrect transcoding). The
                // The Canonical ABI traps on it instead.
                // cu2 = mem16[ptr + (src_idx + 1) * 2]
                func.instruction(&Instruction::LocalGet(0));
                func.instruction(&Instruction::LocalGet(src_idx_local));
                func.instruction(&Instruction::I32Const(1));
                func.instruction(&Instruction::I32Add);
                func.instruction(&Instruction::I32Const(1));
                func.instruction(&Instruction::I32Shl);
                func.instruction(&Instruction::I32Add);
                func.instruction(&Instruction::I32Load16U(src_mem16));
                func.instruction(&Instruction::LocalSet(cu2_local));

                // is_low_surrogate = (cu2 >= 0xDC00) && (cu2 < 0xE000)
                func.instruction(&Instruction::LocalGet(cu2_local));
                func.instruction(&Instruction::I32Const(0xDC00_u32 as i32));
                func.instruction(&Instruction::I32GeU);
                func.instruction(&Instruction::LocalGet(cu2_local));
                func.instruction(&Instruction::I32Const(0xE000_u32 as i32));
                func.instruction(&Instruction::I32LtU);
                func.instruction(&Instruction::I32And);
                func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                {
                    // Valid surrogate pair:
                    // cp = 0x10000 + ((cu - 0xD800) << 10) + (cu2 - 0xDC00)
                    func.instruction(&Instruction::I32Const(0x10000));
                    func.instruction(&Instruction::LocalGet(cu_local));
                    func.instruction(&Instruction::I32Const(0xD800_u32 as i32));
                    func.instruction(&Instruction::I32Sub);
                    func.instruction(&Instruction::I32Const(10));
                    func.instruction(&Instruction::I32Shl);
                    func.instruction(&Instruction::I32Add);
                    func.instruction(&Instruction::LocalGet(cu2_local));
                    func.instruction(&Instruction::I32Const(0xDC00_u32 as i32));
                    func.instruction(&Instruction::I32Sub);
                    func.instruction(&Instruction::I32Add);
                    func.instruction(&Instruction::LocalSet(cp_local));
                    // src_idx += 2 (consume both units)
                    func.instruction(&Instruction::LocalGet(src_idx_local));
                    func.instruction(&Instruction::I32Const(2));
                    func.instruction(&Instruction::I32Add);
                    func.instruction(&Instruction::LocalSet(src_idx_local));
                }
                func.instruction(&Instruction::Else);
                {
                    // Mid-string lone high surrogate → trap.
                    // Invalid encoding traps, as `load_string_from_range` does (#598 / SR-134).
                    func.instruction(&Instruction::Unreachable);
                }
                func.instruction(&Instruction::End); // end low-surrogate validation
            }
            func.instruction(&Instruction::End); // end LS-P-16 lone-surrogate check
        }
        func.instruction(&Instruction::Else);
        {
            // Not a high surrogate. A lone LOW surrogate (cu in
            // [0xDC00, 0xE000)) cannot legitimately appear unpaired here —
            // the high-surrogate arm above consumes both halves of every
            // valid pair, so any low surrogate reaching this branch is
            // malformed input. Trap per `load_string_from_range` (#249,
            // #598 / SR-134) rather than emitting the malformed 3-byte UTF-8
            // of a surrogate code point (ED B0 80 .. ED BF BF). Any other
            // unit is a genuine BMP scalar value, encoded directly and
            // exactly one code unit is consumed.
            // if is_low_surrogate(cu) { trap } else { cp = cu }
            func.instruction(&Instruction::LocalGet(cu_local));
            func.instruction(&Instruction::I32Const(0xDC00_u32 as i32));
            func.instruction(&Instruction::I32GeU);
            func.instruction(&Instruction::LocalGet(cu_local));
            func.instruction(&Instruction::I32Const(0xE000_u32 as i32));
            func.instruction(&Instruction::I32LtU);
            func.instruction(&Instruction::I32And);
            func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
            {
                // Invalid encoding traps, as `load_string_from_range` does (#598 / SR-134).
                func.instruction(&Instruction::Unreachable);
            }
            func.instruction(&Instruction::Else);
            {
                func.instruction(&Instruction::LocalGet(cu_local));
                func.instruction(&Instruction::LocalSet(cp_local));
            }
            func.instruction(&Instruction::End); // end lone-low-surrogate check
            // src_idx += 1
            func.instruction(&Instruction::LocalGet(src_idx_local));
            func.instruction(&Instruction::I32Const(1));
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::LocalSet(src_idx_local));
        }
        func.instruction(&Instruction::End); // end surrogate detection

        // --- Encode code_point as UTF-8 ---
        // Shared with the async param transcoder via the extracted free fn
        // (#272 inc 2) so both paths use one validated 1–4-byte encoder.
        emit_utf8_encode_codepoint(func, dst_mem8, out_ptr_local, dst_idx_local, cp_local);

        // Continue loop
        func.instruction(&Instruction::Br(0));

        func.instruction(&Instruction::End); // end loop
        func.instruction(&Instruction::End); // end block

        // Step 4: Call target with (out_ptr, byte_count, ...rest params)
        func.instruction(&Instruction::LocalGet(out_ptr_local));
        func.instruction(&Instruction::LocalGet(dst_idx_local));
        for i in 2..param_count {
            func.instruction(&Instruction::LocalGet(i as u32));
        }
        func.instruction(&Instruction::Call(target_func));
    }

    /// Emit `latin1+utf16` → UTF-8 transcoding.
    ///
    /// meld models the canonical-ABI `latin1+utf16` encoding as
    /// [`StringEncoding::Latin1`]. The length operand (local 1) is **tagged**
    /// (see [`UTF16_TAG`]):
    /// - tag **clear** → the source is Latin-1 (1 byte/char); decode each byte
    ///   0x00–0xFF as code point U+0000–U+00FF and re-encode as UTF-8. This is
    ///   the path the pre-#253 implementation always took.
    /// - tag **set** → the source is UTF-16 (`count = len & !UTF16_TAG` code
    ///   units); the correct behaviour is a full UTF-16 → UTF-8 transcode
    ///   (surrogate pairs; a malformed unit traps — the exact
    ///   semantics of [`Self::emit_utf16_to_utf8_transcode`]).
    ///
    /// We dispatch at runtime on the tag. The two arms share the destination
    /// target call: each inner emitter reads the (now-masked) code count from
    /// local 1 and emits its own `Call(target_func)`, so the `If`/`Else` is two
    /// complete, self-contained sub-programs.
    fn emit_latin1_to_utf8_transcode(
        &self,
        func: &mut Function,
        param_count: usize,
        target_func: u32,
        options: &AdapterOptions,
        block_ty: wasm_encoder::BlockType,
    ) {
        // Decode the tag, then rewrite local 1 to the *masked* count so the
        // inner emitters (which read local 1) see the untagged code/byte count.
        // tag_set := (len & UTF16_TAG) != 0 ; len := len & !UTF16_TAG
        let tag_local = param_count as u32; // reuse first scratch local
        func.instruction(&Instruction::LocalGet(1));
        func.instruction(&Instruction::I32Const(UTF16_TAG));
        func.instruction(&Instruction::I32And);
        func.instruction(&Instruction::LocalSet(tag_local));
        func.instruction(&Instruction::LocalGet(1));
        func.instruction(&Instruction::I32Const(!UTF16_TAG));
        func.instruction(&Instruction::I32And);
        func.instruction(&Instruction::LocalSet(1));

        func.instruction(&Instruction::LocalGet(tag_local));
        func.instruction(&Instruction::If(block_ty));
        {
            // Tag set: the latin1+utf16 source is UTF-16 — transcode as such.
            self.emit_utf16_to_utf8_transcode(func, param_count, target_func, options);
        }
        func.instruction(&Instruction::Else);
        {
            // Tag clear: pure Latin-1 source — the original 1-byte path.
            self.emit_latin1_pure_to_utf8_transcode(func, param_count, target_func, options);
        }
        func.instruction(&Instruction::End);
    }

    /// The tag-clear (pure Latin-1) leg of `latin1+utf16` → UTF-8.
    ///
    /// Latin-1 (ISO 8859-1) maps 1:1 to Unicode code points 0x00-0xFF.
    /// UTF-8 encoding: 0x00-0x7F → 1 byte, 0x80-0xFF → 2 bytes.
    /// Max output size = 2 * input length.
    ///
    /// Assumes params start with (ptr: i32, len: i32) where `len` is the
    /// (already tag-masked) Latin-1 byte count.
    fn emit_latin1_pure_to_utf8_transcode(
        &self,
        func: &mut Function,
        param_count: usize,
        target_func: u32,
        options: &AdapterOptions,
    ) {
        let callee_realloc = match options.callee_realloc {
            Some(idx) => idx,
            None => {
                // No realloc available — fall back to direct call
                log::warn!(
                    "Latin-1→UTF-8 transcode: no callee realloc, falling back to direct call"
                );
                for i in 0..param_count {
                    func.instruction(&Instruction::LocalGet(i as u32));
                }
                func.instruction(&Instruction::Call(target_func));
                return;
            }
        };

        // Scratch locals start after the function's original params.
        // We use local indices: param_count+0 = src_idx, +1 = dst_idx,
        // +2 = out_ptr, +3 = byte
        let src_idx_local = param_count as u32;
        let dst_idx_local = param_count as u32 + 1;
        let out_ptr_local = param_count as u32 + 2;
        let byte_local = param_count as u32 + 3;

        // Source reads (Latin-1) use caller_memory, destination writes (UTF-8) use callee_memory
        let src_mem = wasm_encoder::MemArg {
            offset: 0,
            align: 0,
            target: wasm_encoder::MemArgTarget::Memory(options.caller_memory),
            ordering: None,
        };
        let dst_mem = wasm_encoder::MemArg {
            offset: 0,
            align: 0,
            target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
            ordering: None,
        };

        // Step 1: Allocate output buffer = 2 * input_len via cabi_realloc.
        // See LS-A-7: guard against i32.mul wrap (leg a) and cabi_realloc
        // OOM (leg b) before writing into callee memory.
        let callee_align = alignment_for_encoding(options.callee_string_encoding);
        func.instruction(&Instruction::LocalGet(1)); // input_len
        func.instruction(&Instruction::I32Const((u32::MAX / 2) as i32));
        func.instruction(&Instruction::I32GtU);
        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        func.instruction(&Instruction::Unreachable);
        func.instruction(&Instruction::End);

        // #621: alloc_size = 2 * input_len; a NULL answer traps only when
        // the request was nonzero (LS-A-7 leg b).
        emit_checked_realloc(func, callee_realloc, out_ptr_local, callee_align, |b| {
            b.instruction(&Instruction::LocalGet(1));
            b.instruction(&Instruction::I32Const(2));
            b.instruction(&Instruction::I32Mul);
        });

        // Step 2: Initialize loop counters
        func.instruction(&Instruction::I32Const(0));
        func.instruction(&Instruction::LocalSet(src_idx_local));
        func.instruction(&Instruction::I32Const(0));
        func.instruction(&Instruction::LocalSet(dst_idx_local));

        // Step 3: Transcoding loop
        func.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        func.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));

        // if src_idx >= input_len, break
        func.instruction(&Instruction::LocalGet(src_idx_local));
        func.instruction(&Instruction::LocalGet(1)); // input_len
        func.instruction(&Instruction::I32GeU);
        func.instruction(&Instruction::BrIf(1)); // br to outer block (done)

        // Read byte from source: memory[string_ptr + src_idx]
        func.instruction(&Instruction::LocalGet(0)); // string_ptr
        func.instruction(&Instruction::LocalGet(src_idx_local));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::I32Load8U(src_mem));
        func.instruction(&Instruction::LocalSet(byte_local));

        // if byte < 0x80: ASCII — write single byte
        func.instruction(&Instruction::LocalGet(byte_local));
        func.instruction(&Instruction::I32Const(0x80));
        func.instruction(&Instruction::I32LtU);
        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));

        // ASCII path: out[dst_idx] = byte
        func.instruction(&Instruction::LocalGet(out_ptr_local));
        func.instruction(&Instruction::LocalGet(dst_idx_local));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::LocalGet(byte_local));
        func.instruction(&Instruction::I32Store8(dst_mem));
        // dst_idx += 1
        func.instruction(&Instruction::LocalGet(dst_idx_local));
        func.instruction(&Instruction::I32Const(1));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::LocalSet(dst_idx_local));

        func.instruction(&Instruction::Else);

        // Non-ASCII (0x80-0xFF): encode as 2-byte UTF-8
        // First byte: 0xC0 | (byte >> 6)
        func.instruction(&Instruction::LocalGet(out_ptr_local));
        func.instruction(&Instruction::LocalGet(dst_idx_local));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::I32Const(0xC0));
        func.instruction(&Instruction::LocalGet(byte_local));
        func.instruction(&Instruction::I32Const(6));
        func.instruction(&Instruction::I32ShrU);
        func.instruction(&Instruction::I32Or);
        func.instruction(&Instruction::I32Store8(dst_mem));

        // Second byte: 0x80 | (byte & 0x3F)
        func.instruction(&Instruction::LocalGet(out_ptr_local));
        func.instruction(&Instruction::LocalGet(dst_idx_local));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::I32Const(1));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::I32Const(0x80));
        func.instruction(&Instruction::LocalGet(byte_local));
        func.instruction(&Instruction::I32Const(0x3F));
        func.instruction(&Instruction::I32And);
        func.instruction(&Instruction::I32Or);
        func.instruction(&Instruction::I32Store8(dst_mem));

        // dst_idx += 2
        func.instruction(&Instruction::LocalGet(dst_idx_local));
        func.instruction(&Instruction::I32Const(2));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::LocalSet(dst_idx_local));

        func.instruction(&Instruction::End); // end if/else

        // src_idx += 1
        func.instruction(&Instruction::LocalGet(src_idx_local));
        func.instruction(&Instruction::I32Const(1));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::LocalSet(src_idx_local));

        // Continue loop
        func.instruction(&Instruction::Br(0));

        func.instruction(&Instruction::End); // end loop
        func.instruction(&Instruction::End); // end block

        // Step 4: Call target with (out_ptr, dst_idx, ...rest params)
        func.instruction(&Instruction::LocalGet(out_ptr_local));
        func.instruction(&Instruction::LocalGet(dst_idx_local));
        // Pass remaining params through
        for i in 2..param_count {
            func.instruction(&Instruction::LocalGet(i as u32));
        }
        func.instruction(&Instruction::Call(target_func));
    }

    /// Emit `latin1+utf16` → UTF-16 transcoding (#253).
    ///
    /// The source length operand (local 1) is **tagged** (see [`UTF16_TAG`]):
    /// - tag **clear** → the source is Latin-1; zero-extend each byte
    ///   0x00–0xFF to one UTF-16 code unit U+0000–U+00FF (the #253 increment-2
    ///   path, total and unambiguous).
    /// - tag **set** → the source is *already* UTF-16 (`count = len &
    ///   !UTF16_TAG` code units); the destination is UTF-16, so this is a
    ///   verbatim code-unit copy (2 bytes per unit, preserving surrogate pairs
    ///   byte-for-byte).
    ///
    /// We dispatch at runtime on the tag, masking local 1 to the code count
    /// first so the inner emitters see the untagged count.
    fn emit_latin1_to_utf16_transcode(
        &self,
        func: &mut Function,
        param_count: usize,
        target_func: u32,
        options: &AdapterOptions,
        block_ty: wasm_encoder::BlockType,
    ) {
        let tag_local = param_count as u32; // reuse first scratch local
        func.instruction(&Instruction::LocalGet(1));
        func.instruction(&Instruction::I32Const(UTF16_TAG));
        func.instruction(&Instruction::I32And);
        func.instruction(&Instruction::LocalSet(tag_local));
        func.instruction(&Instruction::LocalGet(1));
        func.instruction(&Instruction::I32Const(!UTF16_TAG));
        func.instruction(&Instruction::I32And);
        func.instruction(&Instruction::LocalSet(1));

        func.instruction(&Instruction::LocalGet(tag_local));
        func.instruction(&Instruction::If(block_ty));
        {
            // Tag set: source is UTF-16 already → verbatim code-unit copy.
            self.emit_utf16_verbatim_copy(func, param_count, target_func, options);
        }
        func.instruction(&Instruction::Else);
        {
            // Tag clear: pure Latin-1 → zero-extend each byte.
            self.emit_latin1_pure_to_utf16_transcode(func, param_count, target_func, options);
        }
        func.instruction(&Instruction::End);
    }

    /// Verbatim UTF-16 → UTF-16 code-unit copy across memories.
    ///
    /// Used by the `latin1+utf16` → UTF-16 transcoder when the source's tag
    /// bit is set (the source is already UTF-16). Copies `count` (local 1)
    /// code units = `2 * count` bytes from caller to callee memory, preserving
    /// surrogate pairs byte-for-byte. Calls target with (out_ptr, count,
    /// ...rest).
    fn emit_utf16_verbatim_copy(
        &self,
        func: &mut Function,
        param_count: usize,
        target_func: u32,
        options: &AdapterOptions,
    ) {
        let callee_realloc = match options.callee_realloc {
            Some(idx) => idx,
            None => {
                log::warn!("UTF-16 verbatim copy: no callee realloc, falling back to direct call");
                for i in 0..param_count {
                    func.instruction(&Instruction::LocalGet(i as u32));
                }
                func.instruction(&Instruction::Call(target_func));
                return;
            }
        };

        // Scratch (after params): +1 = idx (code unit), +2 = out_ptr, +3 = cu.
        // (+0 holds the tag flag, set by the caller; do not reuse it.)
        let idx_local = param_count as u32 + 1;
        let out_ptr_local = param_count as u32 + 2;
        let cu_local = param_count as u32 + 3;

        let src_mem16 = wasm_encoder::MemArg {
            offset: 0,
            align: 1,
            target: wasm_encoder::MemArgTarget::Memory(options.caller_memory),
            ordering: None,
        };
        let dst_mem16 = wasm_encoder::MemArg {
            offset: 0,
            align: 1,
            target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
            ordering: None,
        };

        // Allocate 2 * count bytes (LS-A-7: wrap guard + OOM guard).
        let callee_align = alignment_for_encoding(options.callee_string_encoding);
        func.instruction(&Instruction::LocalGet(1)); // count
        func.instruction(&Instruction::I32Const((u32::MAX / 2) as i32));
        func.instruction(&Instruction::I32GtU);
        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        func.instruction(&Instruction::Unreachable);
        func.instruction(&Instruction::End);

        // #621: alloc_size = 2 * input_len; a NULL answer traps only when
        // the request was nonzero (LS-A-7 leg b).
        emit_checked_realloc(func, callee_realloc, out_ptr_local, callee_align, |b| {
            b.instruction(&Instruction::LocalGet(1));
            b.instruction(&Instruction::I32Const(2));
            b.instruction(&Instruction::I32Mul);
        });

        func.instruction(&Instruction::I32Const(0));
        func.instruction(&Instruction::LocalSet(idx_local));

        func.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        func.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));

        func.instruction(&Instruction::LocalGet(idx_local));
        func.instruction(&Instruction::LocalGet(1));
        func.instruction(&Instruction::I32GeU);
        func.instruction(&Instruction::BrIf(1));

        // cu = mem16[src_ptr + idx*2]
        func.instruction(&Instruction::LocalGet(0));
        func.instruction(&Instruction::LocalGet(idx_local));
        func.instruction(&Instruction::I32Const(1));
        func.instruction(&Instruction::I32Shl);
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::I32Load16U(src_mem16));
        func.instruction(&Instruction::LocalSet(cu_local));

        // mem16[out_ptr + idx*2] = cu
        func.instruction(&Instruction::LocalGet(out_ptr_local));
        func.instruction(&Instruction::LocalGet(idx_local));
        func.instruction(&Instruction::I32Const(1));
        func.instruction(&Instruction::I32Shl);
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::LocalGet(cu_local));
        func.instruction(&Instruction::I32Store16(dst_mem16));

        func.instruction(&Instruction::LocalGet(idx_local));
        func.instruction(&Instruction::I32Const(1));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::LocalSet(idx_local));

        func.instruction(&Instruction::Br(0));
        func.instruction(&Instruction::End); // loop
        func.instruction(&Instruction::End); // block

        // Call target with (out_ptr, count, ...rest).
        func.instruction(&Instruction::LocalGet(out_ptr_local));
        func.instruction(&Instruction::LocalGet(1));
        for i in 2..param_count {
            func.instruction(&Instruction::LocalGet(i as u32));
        }
        func.instruction(&Instruction::Call(target_func));
    }

    /// The tag-clear (pure Latin-1) leg of `latin1+utf16` → UTF-16.
    ///
    /// This direction is **total and unambiguous**: every Latin-1 byte
    /// 0x00–0xFF maps to exactly one UTF-16 code unit U+0000–U+00FF by
    /// zero-extension. There are no surrogates, no multi-unit forms, and no
    /// malformed inputs to reject — a u8 load is already the final code unit.
    /// The UTF-16 code-unit count therefore equals the Latin-1 byte count
    /// (1:1), and the output buffer is exactly `2 * byte_len` bytes.
    ///
    /// Assumes params start with (ptr: i32, byte_len: i32) where byte_len is
    /// the (tag-masked) Latin-1 byte count (== char count). Calls target with
    /// (out_ptr: i32, code_unit_count: i32, ...rest); code_unit_count ==
    /// byte_len.
    fn emit_latin1_pure_to_utf16_transcode(
        &self,
        func: &mut Function,
        param_count: usize,
        target_func: u32,
        options: &AdapterOptions,
    ) {
        let callee_realloc = match options.callee_realloc {
            Some(idx) => idx,
            None => {
                // No realloc available — fall back to direct call.
                log::warn!(
                    "Latin-1→UTF-16 transcode: no callee realloc, falling back to direct call"
                );
                for i in 0..param_count {
                    func.instruction(&Instruction::LocalGet(i as u32));
                }
                func.instruction(&Instruction::Call(target_func));
                return;
            }
        };

        // Scratch locals start after the function's original params:
        //   param_count+0 = src_idx (also the destination code-unit index, 1:1)
        //   param_count+1 = out_ptr
        //   param_count+2 = byte
        // Stays within the shared scratch-local budget (param_count+0..+5).
        let src_idx_local = param_count as u32;
        let out_ptr_local = param_count as u32 + 1;
        let byte_local = param_count as u32 + 2;

        // Source reads (Latin-1, 1 byte) use caller_memory; destination writes
        // (UTF-16, 2 bytes per code unit) use callee_memory.
        let src_mem = wasm_encoder::MemArg {
            offset: 0,
            align: 0,
            target: wasm_encoder::MemArgTarget::Memory(options.caller_memory),
            ordering: None,
        };
        let dst_mem16 = wasm_encoder::MemArg {
            offset: 0,
            align: 1,
            target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
            ordering: None,
        };

        // Step 1: Allocate output buffer = 2 * byte_len via cabi_realloc (each
        // Latin-1 byte produces exactly one UTF-16 code unit = 2 bytes). See
        // LS-A-7: guard against i32.mul wrap (leg a) and cabi_realloc OOM
        // (leg b) before writing into callee memory.
        let callee_align = alignment_for_encoding(options.callee_string_encoding);
        func.instruction(&Instruction::LocalGet(1)); // byte_len
        func.instruction(&Instruction::I32Const((u32::MAX / 2) as i32));
        func.instruction(&Instruction::I32GtU);
        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        func.instruction(&Instruction::Unreachable);
        func.instruction(&Instruction::End);

        // #621: alloc_size = 2 * input_len; a NULL answer traps only when
        // the request was nonzero (LS-A-7 leg b).
        emit_checked_realloc(func, callee_realloc, out_ptr_local, callee_align, |b| {
            b.instruction(&Instruction::LocalGet(1));
            b.instruction(&Instruction::I32Const(2));
            b.instruction(&Instruction::I32Mul);
        });

        // Step 2: Initialize loop counter.
        func.instruction(&Instruction::I32Const(0));
        func.instruction(&Instruction::LocalSet(src_idx_local));

        // Step 3: Transcoding loop over each source byte.
        func.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        func.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));

        // if src_idx >= byte_len, break
        func.instruction(&Instruction::LocalGet(src_idx_local));
        func.instruction(&Instruction::LocalGet(1)); // byte_len
        func.instruction(&Instruction::I32GeU);
        func.instruction(&Instruction::BrIf(1)); // br to outer block (done)

        // Read byte from source: memory[string_ptr + src_idx].
        // A u8 load is already zero-extended, so it IS the UTF-16 code unit.
        func.instruction(&Instruction::LocalGet(0)); // string_ptr
        func.instruction(&Instruction::LocalGet(src_idx_local));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::I32Load8U(src_mem));
        func.instruction(&Instruction::LocalSet(byte_local));

        // Store as a 16-bit code unit: out[src_idx * 2] = byte.
        func.instruction(&Instruction::LocalGet(out_ptr_local));
        func.instruction(&Instruction::LocalGet(src_idx_local));
        func.instruction(&Instruction::I32Const(1));
        func.instruction(&Instruction::I32Shl); // src_idx * 2
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::LocalGet(byte_local));
        func.instruction(&Instruction::I32Store16(dst_mem16));

        // src_idx += 1
        func.instruction(&Instruction::LocalGet(src_idx_local));
        func.instruction(&Instruction::I32Const(1));
        func.instruction(&Instruction::I32Add);
        func.instruction(&Instruction::LocalSet(src_idx_local));

        // Continue loop
        func.instruction(&Instruction::Br(0));

        func.instruction(&Instruction::End); // end loop
        func.instruction(&Instruction::End); // end block

        // Step 4: Call target with (out_ptr, code_unit_count, ...rest params).
        // code_unit_count == byte_len (1:1 Latin-1 byte → UTF-16 code unit).
        func.instruction(&Instruction::LocalGet(out_ptr_local));
        func.instruction(&Instruction::LocalGet(1)); // byte_len == code_unit_count
        for i in 2..param_count {
            func.instruction(&Instruction::LocalGet(i as u32));
        }
        func.instruction(&Instruction::Call(target_func));
    }

    /// Emit UTF-8 → `latin1+utf16` transcoding (#253).
    ///
    /// `latin1+utf16` (meld's [`StringEncoding::Latin1`]) is the Component
    /// Model's compact representation: each string is EITHER pure Latin-1 (1
    /// byte/char, length operand tag-clear) OR UTF-16 (2 bytes/code-unit,
    /// length operand tagged with [`UTF16_TAG`]). This is therefore an
    /// *encoder*, not a lossy down-conversion — it represents every input.
    ///
    /// Two-phase:
    /// - **Phase A (scan):** decode the UTF-8 source; set `needs_utf16` if any
    ///   decoded code point exceeds 0xFF (malformed input traps in the shared
    ///   decoder, so it never reaches this check).
    /// - **Phase B (write):**
    ///   - tag clear: decode again, write each code point as one Latin-1 byte;
    ///     length = char count (no tag).
    ///   - tag set: decode again, write UTF-16 (surrogate pairs for > 0xFFFF);
    ///     length = `code_units | UTF16_TAG`.
    ///
    /// Output buffer is `2 * byte_len` bytes (the UTF-16 worst case, which also
    /// bounds the Latin-1 case since char count ≤ byte_len). Mirrors the
    /// LS-A-7 realloc/OOM/overflow guards.
    fn emit_utf8_to_latin1_transcode(
        &self,
        func: &mut Function,
        param_count: usize,
        target_func: u32,
        options: &AdapterOptions,
        block_ty: wasm_encoder::BlockType,
    ) {
        let callee_realloc = match options.callee_realloc {
            Some(idx) => idx,
            None => {
                log::warn!(
                    "UTF-8→latin1+utf16 transcode: no callee realloc, falling back to direct call"
                );
                for i in 0..param_count {
                    func.instruction(&Instruction::LocalGet(i as u32));
                }
                func.instruction(&Instruction::Call(target_func));
                return;
            }
        };

        // Locals: +0 src_idx, +1 flag/dst_idx, +2 out_ptr, +3 byte, +4 cp,
        // +5 cont. `flag` (needs_utf16) lives in +1 only during the scan; the
        // write phases re-use +1 as dst_idx.
        let src_idx_local = param_count as u32;
        let flag_local = param_count as u32 + 1;
        let dst_idx_local = param_count as u32 + 1;
        let out_ptr_local = param_count as u32 + 2;
        let byte_local = param_count as u32 + 3;
        let cp_local = param_count as u32 + 4;
        let cont_local = param_count as u32 + 5;

        let src_mem8 = wasm_encoder::MemArg {
            offset: 0,
            align: 0,
            target: wasm_encoder::MemArgTarget::Memory(options.caller_memory),
            ordering: None,
        };
        let dst_mem8 = wasm_encoder::MemArg {
            offset: 0,
            align: 0,
            target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
            ordering: None,
        };
        let dst_mem16 = wasm_encoder::MemArg {
            offset: 0,
            align: 1,
            target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
            ordering: None,
        };

        // Allocate 2 * byte_len bytes (UTF-16 worst case; bounds Latin-1 too).
        let callee_align = alignment_for_encoding(options.callee_string_encoding);
        func.instruction(&Instruction::LocalGet(1)); // byte_len
        func.instruction(&Instruction::I32Const((u32::MAX / 2) as i32));
        func.instruction(&Instruction::I32GtU);
        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        func.instruction(&Instruction::Unreachable);
        func.instruction(&Instruction::End);

        // #621: alloc_size = 2 * input_len; a NULL answer traps only when
        // the request was nonzero (LS-A-7 leg b).
        emit_checked_realloc(func, callee_realloc, out_ptr_local, callee_align, |b| {
            b.instruction(&Instruction::LocalGet(1));
            b.instruction(&Instruction::I32Const(2));
            b.instruction(&Instruction::I32Mul);
        });

        // --- Phase A: scan to decide latin1-vs-utf16. ---
        func.instruction(&Instruction::I32Const(0));
        func.instruction(&Instruction::LocalSet(flag_local)); // needs_utf16 = 0
        func.instruction(&Instruction::I32Const(0));
        func.instruction(&Instruction::LocalSet(src_idx_local));

        func.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        func.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
        func.instruction(&Instruction::LocalGet(src_idx_local));
        func.instruction(&Instruction::LocalGet(1));
        func.instruction(&Instruction::I32GeU);
        func.instruction(&Instruction::BrIf(1));

        emit_utf8_decode_codepoint(
            func,
            src_mem8,
            0,
            src_idx_local,
            1,
            byte_local,
            cp_local,
            cont_local,
        );
        // if cp > 0xFF: needs_utf16 = 1
        func.instruction(&Instruction::LocalGet(cp_local));
        func.instruction(&Instruction::I32Const(0xFF));
        func.instruction(&Instruction::I32GtU);
        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        func.instruction(&Instruction::I32Const(1));
        func.instruction(&Instruction::LocalSet(flag_local));
        func.instruction(&Instruction::End);

        func.instruction(&Instruction::Br(0));
        func.instruction(&Instruction::End); // loop
        func.instruction(&Instruction::End); // block

        // --- Phase B: write, branching on the flag. ---
        func.instruction(&Instruction::LocalGet(flag_local));
        func.instruction(&Instruction::If(block_ty));
        {
            // UTF-16 representation (tag set).
            func.instruction(&Instruction::I32Const(0));
            func.instruction(&Instruction::LocalSet(src_idx_local));
            func.instruction(&Instruction::I32Const(0));
            func.instruction(&Instruction::LocalSet(dst_idx_local));

            func.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
            func.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
            func.instruction(&Instruction::LocalGet(src_idx_local));
            func.instruction(&Instruction::LocalGet(1));
            func.instruction(&Instruction::I32GeU);
            func.instruction(&Instruction::BrIf(1));

            emit_utf8_decode_codepoint(
                func,
                src_mem8,
                0,
                src_idx_local,
                1,
                byte_local,
                cp_local,
                cont_local,
            );
            emit_utf16_encode_codepoint(func, dst_mem16, out_ptr_local, dst_idx_local, cp_local);

            func.instruction(&Instruction::Br(0));
            func.instruction(&Instruction::End); // loop
            func.instruction(&Instruction::End); // block

            // Call target with (out_ptr, code_units | UTF16_TAG, ...rest).
            func.instruction(&Instruction::LocalGet(out_ptr_local));
            func.instruction(&Instruction::LocalGet(dst_idx_local));
            func.instruction(&Instruction::I32Const(UTF16_TAG));
            func.instruction(&Instruction::I32Or);
            for i in 2..param_count {
                func.instruction(&Instruction::LocalGet(i as u32));
            }
            func.instruction(&Instruction::Call(target_func));
        }
        func.instruction(&Instruction::Else);
        {
            // Latin-1 representation (tag clear). cp <= 0xFF for all chars.
            func.instruction(&Instruction::I32Const(0));
            func.instruction(&Instruction::LocalSet(src_idx_local));
            func.instruction(&Instruction::I32Const(0));
            func.instruction(&Instruction::LocalSet(dst_idx_local));

            func.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
            func.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
            func.instruction(&Instruction::LocalGet(src_idx_local));
            func.instruction(&Instruction::LocalGet(1));
            func.instruction(&Instruction::I32GeU);
            func.instruction(&Instruction::BrIf(1));

            emit_utf8_decode_codepoint(
                func,
                src_mem8,
                0,
                src_idx_local,
                1,
                byte_local,
                cp_local,
                cont_local,
            );
            // out[dst_idx] = cp (one Latin-1 byte)
            func.instruction(&Instruction::LocalGet(out_ptr_local));
            func.instruction(&Instruction::LocalGet(dst_idx_local));
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::LocalGet(cp_local));
            func.instruction(&Instruction::I32Store8(dst_mem8));
            func.instruction(&Instruction::LocalGet(dst_idx_local));
            func.instruction(&Instruction::I32Const(1));
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::LocalSet(dst_idx_local));

            func.instruction(&Instruction::Br(0));
            func.instruction(&Instruction::End); // loop
            func.instruction(&Instruction::End); // block

            // Call target with (out_ptr, char_count, ...rest) — tag clear.
            func.instruction(&Instruction::LocalGet(out_ptr_local));
            func.instruction(&Instruction::LocalGet(dst_idx_local));
            for i in 2..param_count {
                func.instruction(&Instruction::LocalGet(i as u32));
            }
            func.instruction(&Instruction::Call(target_func));
        }
        func.instruction(&Instruction::End); // end flag branch
    }

    /// Emit UTF-16 → `latin1+utf16` transcoding (#253).
    ///
    /// The mirror of [`Self::emit_utf8_to_latin1_transcode`] for a UTF-16
    /// source. The source length operand (local 1) is a code-unit count.
    /// Two-phase: scan the UTF-16 code units (decoding surrogate pairs and
    /// trapping on lone surrogates per `load_string_from_range`) to decide
    /// latin1-vs-utf16; then write the chosen representation. The output buffer
    /// is `2 * code_units` bytes (the UTF-16-verbatim worst case).
    fn emit_utf16_to_latin1_transcode(
        &self,
        func: &mut Function,
        param_count: usize,
        target_func: u32,
        options: &AdapterOptions,
        block_ty: wasm_encoder::BlockType,
    ) {
        let callee_realloc = match options.callee_realloc {
            Some(idx) => idx,
            None => {
                log::warn!(
                    "UTF-16→latin1+utf16 transcode: no callee realloc, falling back to direct call"
                );
                for i in 0..param_count {
                    func.instruction(&Instruction::LocalGet(i as u32));
                }
                func.instruction(&Instruction::Call(target_func));
                return;
            }
        };

        // Locals: +0 src_idx (code units), +1 flag/dst_idx, +2 out_ptr,
        // +3 cu, +4 cp, +5 cu2.
        let src_idx_local = param_count as u32;
        let flag_local = param_count as u32 + 1;
        let dst_idx_local = param_count as u32 + 1;
        let out_ptr_local = param_count as u32 + 2;
        let cu_local = param_count as u32 + 3;
        let cp_local = param_count as u32 + 4;
        let cu2_local = param_count as u32 + 5;

        let src_mem16 = wasm_encoder::MemArg {
            offset: 0,
            align: 1,
            target: wasm_encoder::MemArgTarget::Memory(options.caller_memory),
            ordering: None,
        };
        let dst_mem8 = wasm_encoder::MemArg {
            offset: 0,
            align: 0,
            target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
            ordering: None,
        };
        let dst_mem16 = wasm_encoder::MemArg {
            offset: 0,
            align: 1,
            target: wasm_encoder::MemArgTarget::Memory(options.callee_memory),
            ordering: None,
        };

        // Allocate 2 * code_units bytes.
        let callee_align = alignment_for_encoding(options.callee_string_encoding);
        func.instruction(&Instruction::LocalGet(1));
        func.instruction(&Instruction::I32Const((u32::MAX / 2) as i32));
        func.instruction(&Instruction::I32GtU);
        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        func.instruction(&Instruction::Unreachable);
        func.instruction(&Instruction::End);

        // #621: alloc_size = 2 * input_len; a NULL answer traps only when
        // the request was nonzero (LS-A-7 leg b).
        emit_checked_realloc(func, callee_realloc, out_ptr_local, callee_align, |b| {
            b.instruction(&Instruction::LocalGet(1));
            b.instruction(&Instruction::I32Const(2));
            b.instruction(&Instruction::I32Mul);
        });

        // --- Phase A: scan to decide latin1-vs-utf16. ---
        func.instruction(&Instruction::I32Const(0));
        func.instruction(&Instruction::LocalSet(flag_local));
        func.instruction(&Instruction::I32Const(0));
        func.instruction(&Instruction::LocalSet(src_idx_local));

        func.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        func.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
        func.instruction(&Instruction::LocalGet(src_idx_local));
        func.instruction(&Instruction::LocalGet(1));
        func.instruction(&Instruction::I32GeU);
        func.instruction(&Instruction::BrIf(1));

        emit_utf16_decode_codepoint(
            func,
            src_mem16,
            0,
            src_idx_local,
            1,
            cu_local,
            cp_local,
            cu2_local,
        );
        func.instruction(&Instruction::LocalGet(cp_local));
        func.instruction(&Instruction::I32Const(0xFF));
        func.instruction(&Instruction::I32GtU);
        func.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        func.instruction(&Instruction::I32Const(1));
        func.instruction(&Instruction::LocalSet(flag_local));
        func.instruction(&Instruction::End);

        func.instruction(&Instruction::Br(0));
        func.instruction(&Instruction::End); // loop
        func.instruction(&Instruction::End); // block

        // --- Phase B: write, branching on the flag. ---
        func.instruction(&Instruction::LocalGet(flag_local));
        func.instruction(&Instruction::If(block_ty));
        {
            // UTF-16 representation (tag set). Re-decode and re-encode rather
            // than verbatim-copy so a lone surrogate traps
            // consistently with phase A's decision.
            func.instruction(&Instruction::I32Const(0));
            func.instruction(&Instruction::LocalSet(src_idx_local));
            func.instruction(&Instruction::I32Const(0));
            func.instruction(&Instruction::LocalSet(dst_idx_local));

            func.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
            func.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
            func.instruction(&Instruction::LocalGet(src_idx_local));
            func.instruction(&Instruction::LocalGet(1));
            func.instruction(&Instruction::I32GeU);
            func.instruction(&Instruction::BrIf(1));

            emit_utf16_decode_codepoint(
                func,
                src_mem16,
                0,
                src_idx_local,
                1,
                cu_local,
                cp_local,
                cu2_local,
            );
            emit_utf16_encode_codepoint(func, dst_mem16, out_ptr_local, dst_idx_local, cp_local);

            func.instruction(&Instruction::Br(0));
            func.instruction(&Instruction::End); // loop
            func.instruction(&Instruction::End); // block

            func.instruction(&Instruction::LocalGet(out_ptr_local));
            func.instruction(&Instruction::LocalGet(dst_idx_local));
            func.instruction(&Instruction::I32Const(UTF16_TAG));
            func.instruction(&Instruction::I32Or);
            for i in 2..param_count {
                func.instruction(&Instruction::LocalGet(i as u32));
            }
            func.instruction(&Instruction::Call(target_func));
        }
        func.instruction(&Instruction::Else);
        {
            // Latin-1 representation (tag clear). cp <= 0xFF for all code points.
            func.instruction(&Instruction::I32Const(0));
            func.instruction(&Instruction::LocalSet(src_idx_local));
            func.instruction(&Instruction::I32Const(0));
            func.instruction(&Instruction::LocalSet(dst_idx_local));

            func.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
            func.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
            func.instruction(&Instruction::LocalGet(src_idx_local));
            func.instruction(&Instruction::LocalGet(1));
            func.instruction(&Instruction::I32GeU);
            func.instruction(&Instruction::BrIf(1));

            emit_utf16_decode_codepoint(
                func,
                src_mem16,
                0,
                src_idx_local,
                1,
                cu_local,
                cp_local,
                cu2_local,
            );
            func.instruction(&Instruction::LocalGet(out_ptr_local));
            func.instruction(&Instruction::LocalGet(dst_idx_local));
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::LocalGet(cp_local));
            func.instruction(&Instruction::I32Store8(dst_mem8));
            func.instruction(&Instruction::LocalGet(dst_idx_local));
            func.instruction(&Instruction::I32Const(1));
            func.instruction(&Instruction::I32Add);
            func.instruction(&Instruction::LocalSet(dst_idx_local));

            func.instruction(&Instruction::Br(0));
            func.instruction(&Instruction::End); // loop
            func.instruction(&Instruction::End); // block

            func.instruction(&Instruction::LocalGet(out_ptr_local));
            func.instruction(&Instruction::LocalGet(dst_idx_local));
            for i in 2..param_count {
                func.instruction(&Instruction::LocalGet(i as u32));
            }
            func.instruction(&Instruction::Call(target_func));
        }
        func.instruction(&Instruction::End); // end flag branch
    }

    /// Resolve the target function index in the merged module
    fn resolve_target_function(&self, site: &AdapterSite, merged: &MergedModule) -> Result<u32> {
        // Look up the exported function's merged index using the original export index.
        // If the index is missing, this indicates a bug in the resolution or merging
        // pipeline -- we must not silently fall back to an arbitrary function (such as
        // index 0) because that would cause the adapter to call the wrong function at
        // runtime with no visible error.
        merged
            .function_index_map
            .get(&(site.to_component, site.to_module, site.export_func_idx))
            .copied()
            .ok_or_else(|| {
                crate::Error::AdapterGeneration(format!(
                    "Cannot resolve target function for adapter: {} -> {} \
                     (component={}, module={}, export_func_idx={}). \
                     The export may be missing or the function index map is incomplete.",
                    site.import_name,
                    site.export_name,
                    site.to_component,
                    site.to_module,
                    site.export_func_idx,
                ))
            })
    }

    /// Generate a callback-driving adapter for P3 async cross-component calls.
    ///
    /// Instead of canon lift/lower (which triggers call_might_be_recursive),
    /// the adapter drives the callee's `[async-lift]` + `[callback]` loop
    /// directly in core wasm. This emits the **single canonical trampoline
    /// shape** documented in [`crate::p3_async`] (see "Async-export callback
    /// trampoline"). The shape is the same regardless of which P3 built-ins
    /// the guest happens to use — `stream.read`, `future.read`,
    /// `task.wait`, etc. — because the trampoline only speaks to the
    /// callee through `[async-lift]` / `[callback]` and to the host
    /// through `[waitable-set-poll]`.
    ///
    /// Protocol:
    ///   1. Call `[async-lift]` entry → packed i32; low 4 bits =
    ///      [`crate::p3_async::callback::EXIT`] / `YIELD` / `WAIT` / `POLL`,
    ///      high 28 bits = waitable-set payload.
    ///   2. Loop: on `WAIT`/`POLL`, dispatch `[waitable-set-poll]`,
    ///      read the `(event_code, p1, p2)` tuple from scratch memory
    ///      (event codes per [`crate::p3_async::event`]), call `[callback]`.
    ///   3. After `EXIT`, read result globals written by the task.return
    ///      shim and return to the caller.
    fn generate_async_callback_adapter(
        &self,
        site: &AdapterSite,
        merged: &MergedModule,
    ) -> Result<AdapterFunction> {
        let name = format!(
            "$async_adapter_{}_to_{}",
            site.from_component, site.to_component
        );

        // Find the [async-lift] entry function's merged index
        let async_lift_func = self.resolve_target_function(site, merged)?;

        // Find the [callback] function's merged index by deriving its export name
        let callback_export_name = format!("[callback]{}", site.export_name);
        let callback_func = merged
            .exports
            .iter()
            .find(|e| e.kind == wasm_encoder::ExportKind::Func && e.name == callback_export_name)
            .map(|e| e.index)
            .ok_or_else(|| {
                crate::error::Error::EncodingError(format!(
                    "async adapter: cannot find callback export '{}' for '{}'",
                    callback_export_name, site.export_name,
                ))
            })?;

        // Find the waitable-set-poll host import. It's an unresolved import
        // from $root with name [waitable-set-poll] (possibly with $N suffix).
        let wsp_func = merged
            .imports
            .iter()
            .enumerate()
            .find(|(_, imp)| imp.name.starts_with("[waitable-set-poll]"))
            .map(|(i, _)| i as u32)
            .ok_or_else(|| {
                crate::error::Error::EncodingError(
                    "async adapter: cannot find [waitable-set-poll] import".to_string(),
                )
            })?;

        // Determine the caller's type (what the caller expects to call)
        let caller_type_idx = site
            .import_func_type_idx
            .and_then(|local_ti| {
                merged
                    .type_index_map
                    .get(&(site.from_component, site.from_module, local_ti))
                    .copied()
            })
            .unwrap_or(0);

        let caller_type = merged
            .types
            .get(caller_type_idx as usize)
            .cloned()
            .unwrap_or_else(|| crate::merger::MergedFuncType {
                params: Vec::new(),
                results: Vec::new(),
            });
        let caller_param_count = caller_type.params.len();
        let _caller_result_count = caller_type.results.len();

        // Find memory indices for cross-memory operations
        let callee_memory = crate::merger::component_memory_index(merged, site.to_component);
        let caller_memory = crate::merger::component_memory_index(merged, site.from_component);

        // Determine the [async-lift] entry's param count from its type.
        // The caller may have extra params (e.g., retptr for multi-value results)
        // that shouldn't be passed to the callee.
        let callee_param_count = merged
            .defined_func(async_lift_func)
            .and_then(|f| merged.types.get(f.type_idx as usize))
            .map(|t| t.params.len())
            .unwrap_or(caller_param_count);

        // Build the adapter function body
        //
        // Locals layout:
        //   0..caller_param_count: params from caller
        //   caller_param_count+0: $packed (i32) — packed return from entry/callback
        //   caller_param_count+1: $code (i32) — unpacked callback code
        //   caller_param_count+2: $payload (i32) — unpacked payload (waitable set idx)
        //   caller_param_count+3: $event_code (i32)
        //   caller_param_count+4: $p1 (i32)
        //   caller_param_count+5: $p2 (i32)
        let l_packed = caller_param_count as u32;
        let l_code = l_packed + 1;
        let l_payload = l_packed + 2;
        let l_event_code = l_packed + 3;
        let l_p1 = l_packed + 4;
        let l_p2 = l_packed + 5;

        // 6 locals for callback loop + 4 for string copy (src_ptr, src_len, dst_ptr, new_ptr)
        // + 6 for nested indirection patching (i, rec_dst, old_ptr, buf_len, new_ptr, rec_src)
        // + (#272 inc 1) the UTF-8→UTF-16 param transcode loop, which uses
        // `transcode_base ..= transcode_base+4` (src_idx, out_count, cp, byte,
        // cont) where `transcode_base = l_p2 + 16` — past the result-writeback
        // / nested-patch region so it cannot collide. That top index is
        // `l_p2 + 20 = caller_param_count + 25`, i.e. offset 25 into the local
        // block, so the block must declare 26 i32 locals (offsets 0..=25). The
        // budget was previously 22, leaving the four transcode tail locals
        // undeclared → the generated callback adapter failed wasm validation
        // ("unknown local 24") for exactly the inc-1 UTF-8→UTF-16 string-param
        // case (the stackful variant was sized correctly). #272 inc 1 fix.
        //
        // #272 inc 3 (RESULT-side transcode): the result-writeback transcode
        // REUSES the same `transcode_base = l_p2 + 16` block (offsets 21..=25,
        // already declared). The param transcode (step 0.5) and the result
        // transcode (step 3) are never simultaneously live, and that block does
        // not overlap the result-writeback/nested-patch region `l_p2 + 1 ..=
        // l_p2 + 10` (offsets 6..=15) live during step 3 — so no growth is
        // needed; top addressable index stays offset 25 < 26.
        //
        // #272 inc 4a (latin1-SOURCE param transcode): the
        // `Latin1 → UTF-8` tag-dispatch loop needs 6 scratch locals
        // (tag, src_idx, dst_idx, cp, cu, cu2) at `transcode_base = l_p2 + 16`,
        // i.e. offsets 21..=26 — one PAST the prior budget of 26. (`Latin1 →
        // UTF-16` needs only 4 — tag, idx, count, unit — offsets 21..=24, which
        // already fit.) The tag-set arm reuses the shared UTF-16 decoder, so it
        // needs `cu`/`cu2` on top of the byte/cp scratch the utf8↔utf16 loops
        // used. Grow the budget 26 → 27 so offset 26 is declared; the new tail
        // local sits past the prior budget, so nothing else uses it. Top
        // addressable index becomes offset 26 < 27 (proven by
        // `inc4a_callback_adapter_latin1_source_locals_within_budget`).
        //
        // #272 inc 4b (DEST-latin1 / tag-PRODUCING param transcode): the two
        // two-phase loops (`UTF-8 → latin1+utf16`, `UTF-16 → latin1+utf16`)
        // each use 6 scratch locals at `transcode_base = l_p2 + 16` (UTF-8:
        // flag, src_idx, dst_idx, byte, cp, cont; UTF-16: flag, src_idx,
        // dst_idx, cu, cp, cu2) — offsets 21..=26, the SAME six the inc-4a
        // `Latin1 → UTF-8` loop occupies. Two-phase needs one scan + two write
        // loops, but the scratch is reused across phases, so the per-loop scratch
        // count does not exceed 6. Top addressable index stays offset 26 < 27 —
        // the inc-4a budget already fits, no further growth. Proven by
        // `inc4b_callback_adapter_dest_latin1_locals_within_budget`.
        //
        // #272 inc 4c (latin1 RESULT-side transcode): the result-writeback REUSES
        // the SAME `transcode_base = l_p2 + 16` block for the FOUR latin1 result
        // directions (callee→caller), each using the same ≤ 6 scratch
        // (`l_p2 + 16 ..= l_p2 + 21`, offsets 21..=26) the inc-4a/4b PARAM loops
        // occupy. Param transcode (step 0.5) and result transcode (step 3) are
        // never simultaneously live, and offsets 21..=26 do not overlap the
        // result-writeback/nested region `l_p2 + 1 ..= l_p2 + 10` (offsets
        // 6..=15) live during step 3 — so NO growth; top index stays offset 26
        // < 27. Proven by
        // `inc4c_callback_adapter_latin1_result_locals_within_budget`.
        //
        // #272 inc 5a/5b (NESTED `list<string>` RESULT transcode — SIMULTANEOUS
        // LIVENESS, the highest-risk budget case): the inner transcode now runs
        // INSIDE `emit_patch_nested_indirections`' per-element loop, so the
        // nested-loop locals AND the inner transcode-loop locals are LIVE AT THE
        // SAME TIME — unlike inc 3/4c where the result transcode and the nested
        // walk were mutually exclusive. The nested loop occupies
        // `scratch_base + 4 ..= scratch_base + 9` = `l_p2 + 5 ..= l_p2 + 10`
        // (offsets 10..=15, 6 locals: i, rec_dst, old_ptr, buf_len, new_ptr,
        // rec_src). The inner transcode uses `l_transcode_base = l_p2 + 16` plus
        // `l_new_ptr = l_p2 + 9` as the out-ptr sink (already inside the nested
        // region). inc 5b's WIDEST nested directions (latin1-source / dest-latin1)
        // use SIX transcode scratch (offsets 21..=26) — the SAME block the flat
        // 6-scratch latin1 result writeback already reserves. The two regions are
        // DISJOINT (offsets 10..=15 vs 21..=26, gap at 16..=20). Top index =
        // `l_transcode_base + 5` = `l_p2 + 21` = `caller_param_count + 26` =
        // offset 26 < 27 — the existing budget fits with NO growth. Proven under
        // the REAL adapter (a dest-latin1, i.e. 6-scratch, nested result) by
        // `inc5b_callback_adapter_nested_result_dest_latin1_locals_within_budget`
        // (and the utf8→utf16 5-scratch case by the inc-5a test).
        //
        // #272 inc 5c-a/5c-b (NESTED `list<string>` PARAM nested-copy —
        // SIMULTANEOUS LIVENESS, param side): the new
        // `emit_param_nested_indirections` walk runs in STEP 0.5 (the param copy,
        // BEFORE the call), so its locals do NOT collide with the result-side
        // writeback/transcode region (step 3), which is not yet live. Its
        // per-element walk uses `scratch_local + 1 ..= scratch_local + 5` =
        // `l_p2 + 5 ..= l_p2 + 9` (offsets 10..=14, with `l_new_ptr = l_p2 + 9` =
        // offset 14 as the out-ptr sink). The inner transcode uses
        // `transcode_base ..= transcode_base + 5` = `l_p2 + 16 ..= l_p2 + 21`
        // (offsets 21..=26) — inc 5c-b's WIDEST direction (the two dest-latin1 /
        // two latin1-source loops) uses SIX transcode scratch, the SAME block the
        // flat 6-scratch latin1 param copy already reserves (inc 5c-a's utf8→utf16
        // used only 5, offsets 21..=25). The two regions are SIMULTANEOUSLY LIVE
        // (transcode runs INSIDE the per-element loop) and DISJOINT (offsets
        // 10..=14 vs 21..=26, gap at 15..=20). Top index = `l_transcode_base + 5`
        // = `l_p2 + 21` = `caller_param_count + 26` = offset 26 < 27 — the
        // existing budget fits with NO growth even for the 6-scratch case. Proven
        // under the REAL adapter (6-scratch, dest-latin1 nested param) by
        // `inc5c_b_callback_adapter_nested_param_dest_latin1_locals_within_budget`
        // (and the utf8→utf16 5-scratch case by the inc-5c-a test).
        //
        // #286 5d (DEPTH-2 nested `list<list<string>>` RESULT): the result
        // writeback now recurses one level, adding a SECOND nested-loop block at
        // `l_first_scratch + 6 = l_p2 + 11 ..= l_p2 + 16` (offsets 16..=21) LIVE
        // simultaneously with the depth-0 block (offsets 10..=15) and the leaf
        // transcode. The result `transcode_base` therefore shifts past the
        // depth-1 block to `l_p2 + 17` (6-scratch → offsets 22..=27); top index
        // offset 27 ⇒ budget grows 27 → 28. Only the deepest leaf transcodes at
        // once, so a single shared transcode block suffices. Proven under the
        // REAL adapter by `d5d_callback_adapter_depth2_nested_result_within_budget`.
        let mut body = Function::new([(28, wasm_encoder::ValType::I32)]);

        // Step 0.5: copy string/list params from caller to callee memory.
        // Shared with the stackful emitter (SR-32, #140); see
        // `emit_param_copy_step` for the full contract.
        self.emit_param_copy_step(
            &mut body,
            site,
            merged,
            &caller_type,
            caller_param_count,
            callee_param_count,
            l_p2 + 4,
            l_p2 + 16,
            crate::merger::component_realloc_index(merged, site.to_component),
        );

        // Step 1: Call [async-lift] entry with callee's params
        // (skip retptr if caller has more params than callee)
        for i in 0..callee_param_count {
            body.instruction(&Instruction::LocalGet(i as u32));
        }
        body.instruction(&Instruction::Call(async_lift_func));
        body.instruction(&Instruction::LocalSet(l_packed));

        // Unpack: code = packed & CODE_MASK, payload = packed >> PAYLOAD_SHIFT
        // (constants: see meld_core::p3_async::callback)
        body.instruction(&Instruction::LocalGet(l_packed));
        body.instruction(&Instruction::I32Const(crate::p3_async::callback::CODE_MASK));
        body.instruction(&Instruction::I32And);
        body.instruction(&Instruction::LocalSet(l_code));
        body.instruction(&Instruction::LocalGet(l_packed));
        body.instruction(&Instruction::I32Const(
            crate::p3_async::callback::PAYLOAD_SHIFT as i32,
        ));
        body.instruction(&Instruction::I32ShrU);
        body.instruction(&Instruction::LocalSet(l_payload));

        // Step 2: Callback-driving loop — single canonical shape per
        // meld_core::p3_async docs ("Async-export callback trampoline").
        // block $exit
        //   loop $drive
        //     if code == EXIT: break
        //     if code == WAIT: call waitable-set-poll
        //     else (YIELD): event = (EVENT_NONE, 0, 0)
        //     call callback(event_code, p1, p2)
        //     unpack result
        //     br $drive
        //   end
        // end
        body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));

        // if code == EXIT (0): br $exit (block index 1)
        body.instruction(&Instruction::LocalGet(l_code));
        body.instruction(&Instruction::I32Eqz);
        body.instruction(&Instruction::BrIf(1)); // break to $exit block

        // if code == WAIT (2) OR code == POLL (3): call
        // waitable-set-poll(payload, event_ptr).
        // Use scratch space at address 0 in callee memory for the 3xi32 event tuple
        // (This is safe because the callee isn't running — we're driving it).
        // POLL is the non-blocking variant of WAIT against the same call;
        // both must dispatch to the host. LS-A-9: a previous version
        // matched only WAIT, silently treating POLL as YIELD which sent
        // (EVENT_NONE, 0, 0) to [callback] and dropped the event the host
        // had ready, producing semantic drift between fused and composed
        // modules.
        body.instruction(&Instruction::LocalGet(l_code));
        body.instruction(&Instruction::I32Const(crate::p3_async::callback::WAIT));
        body.instruction(&Instruction::I32Eq);
        body.instruction(&Instruction::LocalGet(l_code));
        body.instruction(&Instruction::I32Const(crate::p3_async::callback::POLL));
        body.instruction(&Instruction::I32Eq);
        body.instruction(&Instruction::I32Or);
        body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        {
            // waitable-set-poll(set_handle, event_ptr) → i32
            body.instruction(&Instruction::LocalGet(l_payload));
            body.instruction(&Instruction::I32Const(0)); // event result ptr (scratch)
            body.instruction(&Instruction::Call(wsp_func));
            body.instruction(&Instruction::Drop); // drop poll return value

            // Read event tuple from scratch memory: [event_code, p1, p2] at addr 0
            let mem_arg = wasm_encoder::MemArg {
                offset: 0,
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                ordering: None,
            };
            body.instruction(&Instruction::I32Const(0));
            body.instruction(&Instruction::I32Load(mem_arg));
            body.instruction(&Instruction::LocalSet(l_event_code));

            let mem_arg_4 = wasm_encoder::MemArg {
                offset: 4,
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                ordering: None,
            };
            body.instruction(&Instruction::I32Const(0));
            body.instruction(&Instruction::I32Load(mem_arg_4));
            body.instruction(&Instruction::LocalSet(l_p1));

            let mem_arg_8 = wasm_encoder::MemArg {
                offset: 8,
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                ordering: None,
            };
            body.instruction(&Instruction::I32Const(0));
            body.instruction(&Instruction::I32Load(mem_arg_8));
            body.instruction(&Instruction::LocalSet(l_p2));
        }
        body.instruction(&Instruction::Else);
        {
            // YIELD (1): set event to (EVENT_NONE, 0, 0)
            body.instruction(&Instruction::I32Const(crate::p3_async::event::NONE));
            body.instruction(&Instruction::LocalSet(l_event_code));
            body.instruction(&Instruction::I32Const(0));
            body.instruction(&Instruction::LocalSet(l_p1));
            body.instruction(&Instruction::I32Const(0));
            body.instruction(&Instruction::LocalSet(l_p2));
        }
        body.instruction(&Instruction::End); // end if WAIT/YIELD

        // Call callback(event_code, p1, p2) → packed i32
        body.instruction(&Instruction::LocalGet(l_event_code));
        body.instruction(&Instruction::LocalGet(l_p1));
        body.instruction(&Instruction::LocalGet(l_p2));
        body.instruction(&Instruction::Call(callback_func));
        body.instruction(&Instruction::LocalSet(l_packed));

        // Unpack new result (same scheme as initial unpack above)
        body.instruction(&Instruction::LocalGet(l_packed));
        body.instruction(&Instruction::I32Const(crate::p3_async::callback::CODE_MASK));
        body.instruction(&Instruction::I32And);
        body.instruction(&Instruction::LocalSet(l_code));
        body.instruction(&Instruction::LocalGet(l_packed));
        body.instruction(&Instruction::I32Const(
            crate::p3_async::callback::PAYLOAD_SHIFT as i32,
        ));
        body.instruction(&Instruction::I32ShrU);
        body.instruction(&Instruction::LocalSet(l_payload));

        body.instruction(&Instruction::Br(0)); // br $drive (loop)
        body.instruction(&Instruction::End); // end loop
        body.instruction(&Instruction::End); // end block

        // Step 3: After EXIT, read result values from shim globals.
        //
        // The task.return shim (generated in step 2.5) stored the result
        // values to globals when the callee called task.return during the
        // callback loop. Read them back and return to the caller.
        //
        // Find the matching shim by looking for task_return_shims entries
        // belonging to the callee component.
        // Match by function name: extract the func name from the
        // async-lift export name (after the last '#') and find the
        // shim with the matching original_func_name.
        let adapter_func_name = site
            .export_name
            .rsplit_once('#')
            .map(|(_, name)| name)
            .unwrap_or(&site.export_name);

        // Look up result globals. First try element-segment-based mapping
        // (correct for components with forwarding modules), then fall back
        // to name-based matching (for direct task.return calls).
        let result_globals_direct = merged
            .async_result_globals
            .get(&(site.to_component, adapter_func_name.to_string()));

        let shim_info = if let Some(globals) = result_globals_direct {
            // Recover the WIT result_type from the underlying shim. The
            // direct-globals lookup gives us per-(component, func) globals;
            // find the source shim by matching globals to get its type info.
            let result_type = merged
                .task_return_shims
                .values()
                .find(|info| {
                    info.component_idx == site.to_component && info.result_globals == *globals
                })
                .and_then(|info| info.result_type.clone());
            Some(crate::merger::TaskReturnShimInfo {
                shim_func: 0,
                result_globals: globals.clone(),
                component_idx: site.to_component,
                import_name: String::new(),
                original_func_name: adapter_func_name.to_string(),
                result_type,
            })
        } else {
            // Fallback: match by component + original function name
            merged
                .task_return_shims
                .values()
                .find(|info| {
                    info.component_idx == site.to_component
                        && info.original_func_name == adapter_func_name
                })
                .cloned()
        };
        let shim_info = shim_info.as_ref();

        // Detect retptr convention: caller has more params than callee
        // and returns void — the last caller param is the result pointer.
        let uses_retptr = caller_type.results.is_empty() && caller_param_count > callee_param_count;

        // Find caller's cabi_realloc for cross-memory string copying
        let caller_realloc = crate::merger::component_realloc_index(merged, site.from_component);
        log::debug!(
            "async adapter '{}' from={} to={} caller_realloc={:?} callee_mem={} caller_mem={}",
            adapter_func_name,
            site.from_component,
            site.to_component,
            caller_realloc,
            callee_memory,
            caller_memory,
        );

        if let Some(info) = shim_info {
            if uses_retptr {
                // Retptr convention: write results to caller's return area.
                // For (ptr, len) pairs that reference callee memory, copy
                // the data to caller memory first.
                let retptr_local = callee_param_count as u32;

                // Check if this is a pointer pair: exactly 2 i32 globals
                // and memories differ (cross-memory copy needed).
                let is_ptr_len_pair = info.result_globals.len() == 2
                    && info
                        .result_globals
                        .iter()
                        .all(|(_, t)| *t == wasm_encoder::ValType::I32)
                    && callee_memory != caller_memory
                    && caller_realloc.is_some();

                if is_ptr_len_pair {
                    // Shared helper handles realloc + memory.copy +
                    // nested-indirection walk + retptr writeback.
                    self.emit_ptr_pair_result_writeback(
                        &mut body,
                        info,
                        retptr_local,
                        caller_realloc.unwrap(),
                        caller_memory,
                        callee_memory,
                        l_p2 + 1,
                        // #272 inc 3: the result transcode's 5 scratch locals.
                        // SAME index passed to `emit_param_copy_step` above
                        // (`l_p2 + 16`) — the param transcode (step 0.5) and the
                        // result transcode (step 3) are never simultaneously
                        // live. #286 5d: shifted to `l_p2 + 17` so the shared
                        // leaf-transcode block (offsets 22..=27) sits past the
                        // depth-1 recursion block `l_p2 + 11 ..= l_p2 + 16`
                        // (offsets 16..=21); both are disjoint from the depth-0
                        // nested region `l_p2 + 1 ..= l_p2 + 10` live here.
                        l_p2 + 17,
                        site.requirements.caller_encoding,
                        site.requirements.callee_encoding,
                        // Result-side: governed by the callee's string encoding.
                        matches!(
                            site.requirements.callee_encoding,
                            Some(crate::parser::CanonStringEncoding::CompactUtf16)
                        ),
                    );
                } else {
                    // Non-pointer results: write globals directly to retptr
                    // with canonical-ABI alignment padding between fields.
                    self.emit_globals_to_retptr_cabi(
                        &mut body,
                        retptr_local,
                        &info.result_globals,
                        caller_memory,
                    );
                }
            } else {
                // The globals the matched task.return shim stores must be the
                // caller's flat results, or the adapter returns too few or
                // too many values and the module is invalid. Refuse here,
                // naming the function, rather than fail validation later.
                let stored: Vec<_> = info.result_globals.iter().map(|(_, t)| *t).collect();
                if stored != caller_type.results {
                    return Err(crate::Error::UnsupportedFeature(format!(
                        "the async callee `{}` (component {}) returns through a task.return \
                         shim that stores {:?}, but the caller expects {:?}; meld matched no \
                         task.return shim of the right shape and refuses rather than emit an \
                         invalid adapter",
                        site.export_name, site.to_component, stored, caller_type.results
                    )));
                }
                // Push result values onto the stack
                for (global_idx, _) in &info.result_globals {
                    body.instruction(&Instruction::GlobalGet(*global_idx));
                }
            }
        } else {
            // #663: with no matching task.return shim the adapter has no way
            // to read the callee's result. Returning zeros gave the caller 0
            // at exit 0. Refuse when the caller expects a result; a call
            // without one has nothing to read and stays valid.
            if !caller_type.results.is_empty() || uses_retptr {
                return Err(no_task_return_shim(site, adapter_func_name));
            }
            for result_ty in &caller_type.results {
                match result_ty {
                    wasm_encoder::ValType::I32 => {
                        body.instruction(&Instruction::I32Const(0));
                    }
                    wasm_encoder::ValType::I64 => {
                        body.instruction(&Instruction::I64Const(0));
                    }
                    wasm_encoder::ValType::F32 => {
                        body.instruction(&Instruction::F32Const(0.0_f32.into()));
                    }
                    wasm_encoder::ValType::F64 => {
                        body.instruction(&Instruction::F64Const(0.0_f64.into()));
                    }
                    _ => {
                        body.instruction(&Instruction::I32Const(0));
                    }
                }
            }
        }

        body.instruction(&Instruction::End);

        let target_func = self.resolve_target_function(site, merged)?;

        Ok(AdapterFunction {
            name,
            type_idx: caller_type_idx,
            body,
            source_component: site.from_component,
            source_module: site.from_module,
            target_component: site.to_component,
            target_module: site.to_module,
            target_function: target_func,
            class: AdapterClass::Async,
            // Async-lift adapters transform (await/result delivery) — never a
            // pure identity trampoline, so never inlined (#304).
            inline_target: None,
        })
    }

    /// Step 0.5 of any async-lift adapter: copy `string` / `list<T>` params
    /// from caller memory into callee memory, allocating callee buffers via
    /// `cabi_realloc` and patching the caller's locals to point at the new
    /// callee-side buffers. Shared between callback and stackful emitters so
    /// the cross-memory contract has a single source of truth (SR-12,
    /// SR-17).
    ///
    /// `scratch_local` is the local index the helper uses to hold the
    /// realloc result. Callers must reserve at least one i32 local at that
    /// index. Both emitters allocate their local layout so the scratch sits
    /// just past the caller's params and per-emitter loop locals.
    ///
    /// `transcode_base` is the first of 5 DEDICATED i32 scratch locals
    /// (`transcode_base ..= transcode_base + 4`: src_idx, dst_idx/out_count,
    /// cp, byte, cont) the UTF-8 → UTF-16 transcode path (#272 inc 1) uses;
    /// they must not alias the param locals, `scratch_local`, or the
    /// result-writeback / nested-patch scratch. Same-encoding copies never
    /// touch them.
    #[allow(clippy::too_many_arguments)]
    fn emit_param_copy_step(
        &self,
        body: &mut Function,
        site: &AdapterSite,
        merged: &MergedModule,
        caller_type: &crate::merger::MergedFuncType,
        caller_param_count: usize,
        callee_param_count: usize,
        scratch_local: u32,
        transcode_base: u32,
        // #545: the callee realloc, chosen by the caller. The async emitters
        // pass `component_realloc_index` (unchanged behaviour); the sync
        // transcoding adapter passes the #515-traced `options.callee_realloc`,
        // because the component-level lookup misses a realloc the `canon lift`
        // names under another export name, and this step then SKIPS the copy.
        callee_realloc: Option<u32>,
    ) {
        // `pointer_pair_positions` from the resolver are flat indices into
        // the component-type param list, computed by
        // `pointer_pair_param_positions` walking the function's params with
        // `flat_count`. Canonical lowering preserves param order, so those
        // flat indices apply equally to the caller's lowered param locals
        // (the retptr the adapter inserts for results is appended after the
        // component-type params, so it never collides with a position from
        // this slice). LS-P-13: the previous code walked `caller_type.params`
        // looking for consecutive `(i32, i32)` slots and joined each with
        // `pointer_pair_positions.iter().any(|_| true)` — semantically
        // `!is_empty()`. Every adjacent integer-pair argument was then
        // treated as a (ptr, len) string/list and rewritten via
        // `cabi_realloc` + `memory.copy`, corrupting plain integer args at
        // the callee. Replaces that with the resolver's positions directly.
        let _ = (caller_type, caller_param_count, callee_param_count);
        let callee_memory = crate::merger::component_memory_index(merged, site.to_component);
        let caller_memory = crate::merger::component_memory_index(merged, site.from_component);

        let caller_ptr_positions: Vec<u32> = if site.crosses_memory && callee_realloc.is_some() {
            site.requirements.pointer_pair_positions.clone()
        } else {
            Vec::new()
        };

        if caller_ptr_positions.is_empty() {
            return;
        }

        log::debug!(
            "async adapter param copy: export={} caller_positions={:?} resolver_positions={:?}",
            site.export_name,
            caller_ptr_positions,
            site.requirements.pointer_pair_positions,
        );
        let realloc = callee_realloc.unwrap();
        let param_layouts = &site.requirements.param_copy_layouts;
        for (pair_idx, &ptr_pos) in caller_ptr_positions.iter().enumerate() {
            let ptr_local = ptr_pos;
            let len_local = ptr_local + 1;
            let l_new_ptr = scratch_local;

            let byte_mult = param_layouts
                .get(pair_idx)
                .map(|cl| match cl {
                    crate::resolver::CopyLayout::Bulk {
                        byte_multiplier, ..
                    } => *byte_multiplier,
                    crate::resolver::CopyLayout::Elements { element_size, .. } => *element_size,
                })
                .unwrap_or(1);

            // Param-side (caller → callee) async copy. This path has no
            // `AdapterOptions`, but the governing caller string encoding is
            // carried by `site.requirements.caller_encoding`; CompactUtf16 is
            // the `latin1+utf16` encoding (mapped to `StringEncoding::Latin1`
            // by `canon_to_string_encoding`). A byte-granular buffer
            // (byte_mult == 1) in such a component is a tag-encoded string,
            // so mask/double its byte count; the forwarded length stays tagged.
            let is_compact_utf16 = matches!(
                site.requirements.caller_encoding,
                Some(crate::parser::CanonStringEncoding::CompactUtf16)
            ) && byte_mult == 1;

            // #545: a 1-byte element layout is shared by `string` and
            // `list<u8>`. Only a string is text; a `list<u8>` is binary and must
            // be copied byte for byte. The transcode branches below used to
            // key on `byte_mult == 1` alone and transcoded a `list<u8>` as if
            // it were UTF-8/UTF-16 text (silent corruption, found by
            // `list_u8_param_is_copied_not_transcoded`). Decide from the
            // recovered WIT type. An unknown type (no parallel
            // `param_wit_types` entry) keeps the old reading, a string,
            // because that is what the guard in front of the async path
            // assumes. The sync caller refuses that case beforehand.
            let is_top_level_string = byte_mult == 1
                && !matches!(
                    site.requirements.param_wit_types.get(pair_idx),
                    Some(t) if !matches!(t, crate::parser::ComponentValType::String)
                );
            let realloc_align = if is_compact_utf16 { 2 } else { 1 };
            // A non-string list asks for its element alignment (Canonical ABI).
            let realloc_align = param_layouts
                .get(pair_idx)
                .and_then(|cl| cl.list_element_align())
                .unwrap_or(realloc_align);

            // #272 inc 1: a TOP-LEVEL byte-granular (byte_mult == 1) string
            // param crossing memory from a UTF-8 caller to a UTF-16 callee is
            // TRANSCODED — UTF-8 bytes decoded to code points and re-encoded as
            // UTF-16 code units — rather than raw-copied (which would leave the
            // callee reading UTF-8 bytes as UTF-16 code units: the H-4.4 defect
            // the LS-F-27 guard otherwise fails loud on). Every other case
            // (same-encoding, other directions, nested strings, result strings)
            // is either handled by the raw-copy path below or rejected by
            // `guard_async_cross_encoding_strings`. The guard is narrowed in
            // lockstep so ONLY this combo reaches this branch.
            // #582: latin1+utf16 on both sides is not a byte copy for a
            // string: a utf16-tagged source that fits latin1 is deflated.
            let copy_compact_to_compact = is_top_level_string
                && matches!(
                    site.requirements.caller_encoding,
                    Some(crate::parser::CanonStringEncoding::CompactUtf16)
                )
                && matches!(
                    site.requirements.callee_encoding,
                    Some(crate::parser::CanonStringEncoding::CompactUtf16)
                );
            if copy_compact_to_compact {
                emit_compact_utf16_to_compact_utf16_copy_param(
                    body,
                    realloc,
                    caller_memory,
                    callee_memory,
                    ptr_local,
                    len_local,
                    l_new_ptr,
                    transcode_base,
                );
                continue;
            }

            let transcode_utf8_to_utf16 = is_top_level_string
                && matches!(
                    site.requirements.caller_encoding,
                    Some(crate::parser::CanonStringEncoding::Utf8)
                )
                && matches!(
                    site.requirements.callee_encoding,
                    Some(crate::parser::CanonStringEncoding::Utf16)
                );

            if transcode_utf8_to_utf16 {
                let src_mem8 = wasm_encoder::MemArg {
                    offset: 0,
                    align: 0,
                    target: wasm_encoder::MemArgTarget::Memory(caller_memory),
                    ordering: None,
                };
                let dst_mem16 = wasm_encoder::MemArg {
                    offset: 0,
                    align: 1,
                    target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                    ordering: None,
                };
                emit_utf8_to_utf16_transcode_param(
                    body,
                    realloc,
                    src_mem8,
                    dst_mem16,
                    ptr_local,
                    len_local,
                    l_new_ptr,
                    transcode_base,     // src_idx
                    transcode_base + 1, // dst_idx / out code-unit count
                    transcode_base + 2, // cp
                    transcode_base + 3, // byte
                    transcode_base + 4, // cont
                );
                continue;
            }

            // #272 inc 2: the REVERSE direction — a TOP-LEVEL byte-granular
            // (byte_mult == 1) string param crossing memory from a UTF-16
            // caller to a UTF-8 callee is TRANSCODED (UTF-16 code units decoded
            // to code points and re-encoded as UTF-8 bytes) rather than
            // raw-copied (which would leave the callee reading UTF-16 code
            // units as UTF-8 bytes — the H-4.4 defect). The guard is narrowed
            // in lockstep so ONLY this combo (in addition to inc 1's) reaches
            // this branch.
            let transcode_utf16_to_utf8 = is_top_level_string
                && matches!(
                    site.requirements.caller_encoding,
                    Some(crate::parser::CanonStringEncoding::Utf16)
                )
                && matches!(
                    site.requirements.callee_encoding,
                    Some(crate::parser::CanonStringEncoding::Utf8)
                );

            if transcode_utf16_to_utf8 {
                let src_mem16 = wasm_encoder::MemArg {
                    offset: 0,
                    align: 1,
                    target: wasm_encoder::MemArgTarget::Memory(caller_memory),
                    ordering: None,
                };
                let dst_mem8 = wasm_encoder::MemArg {
                    offset: 0,
                    align: 0,
                    target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                    ordering: None,
                };
                emit_utf16_to_utf8_transcode_param(
                    body,
                    realloc,
                    1, // realloc align (utf-8 callee, byte-granular)
                    src_mem16,
                    dst_mem8,
                    ptr_local,
                    len_local,
                    l_new_ptr,
                    transcode_base,     // src_idx (code units)
                    transcode_base + 1, // dst_idx / out byte count
                    transcode_base + 2, // cp
                    transcode_base + 3, // cu
                    transcode_base + 4, // cu2
                );
                continue;
            }

            // #272 inc 4a: a TOP-LEVEL byte-granular string param crossing
            // memory from a `latin1+utf16` (CompactUtf16) caller to a UTF-16 or
            // UTF-8 callee is TRANSCODED with runtime tag dispatch (the
            // CompactUtf16 length operand is tag-encoded: tag-clear → Latin-1
            // source, tag-set → UTF-16 source). A raw copy would leave the
            // callee reading the tagged operand and tag-set UTF-16 bytes with
            // the wrong shape (the H-4.4 defect the LS-F-27 guard otherwise
            // fails loud on). The DEST-latin1 directions (X → CompactUtf16) are
            // a later sub-increment and still fail loud. The guard is narrowed
            // in lockstep so ONLY these combos (plus inc 1/2) reach this branch.
            let caller_is_latin1 = matches!(
                site.requirements.caller_encoding,
                Some(crate::parser::CanonStringEncoding::CompactUtf16)
            );
            let transcode_latin1_to_utf16 = is_top_level_string
                && caller_is_latin1
                && matches!(
                    site.requirements.callee_encoding,
                    Some(crate::parser::CanonStringEncoding::Utf16)
                );
            let transcode_latin1_to_utf8 = is_top_level_string
                && caller_is_latin1
                && matches!(
                    site.requirements.callee_encoding,
                    Some(crate::parser::CanonStringEncoding::Utf8)
                );

            if transcode_latin1_to_utf16 {
                // Source reads are Latin-1 (1 byte) on the tag-clear arm or
                // UTF-16 (2 bytes) on the tag-set arm — both from caller memory.
                let src_mem8 = wasm_encoder::MemArg {
                    offset: 0,
                    align: 0,
                    target: wasm_encoder::MemArgTarget::Memory(caller_memory),
                    ordering: None,
                };
                let src_mem16 = wasm_encoder::MemArg {
                    offset: 0,
                    align: 1,
                    target: wasm_encoder::MemArgTarget::Memory(caller_memory),
                    ordering: None,
                };
                let dst_mem16 = wasm_encoder::MemArg {
                    offset: 0,
                    align: 1,
                    target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                    ordering: None,
                };
                emit_latin1_to_utf16_transcode_param(
                    body,
                    realloc,
                    src_mem8,
                    src_mem16,
                    dst_mem16,
                    ptr_local,
                    len_local,
                    l_new_ptr,
                    transcode_base,     // tag
                    transcode_base + 1, // idx
                    transcode_base + 2, // count
                    transcode_base + 3, // unit
                );
                continue;
            }

            if transcode_latin1_to_utf8 {
                let src_mem8 = wasm_encoder::MemArg {
                    offset: 0,
                    align: 0,
                    target: wasm_encoder::MemArgTarget::Memory(caller_memory),
                    ordering: None,
                };
                let src_mem16 = wasm_encoder::MemArg {
                    offset: 0,
                    align: 1,
                    target: wasm_encoder::MemArgTarget::Memory(caller_memory),
                    ordering: None,
                };
                let dst_mem8 = wasm_encoder::MemArg {
                    offset: 0,
                    align: 0,
                    target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                    ordering: None,
                };
                emit_latin1_to_utf8_transcode_param(
                    body,
                    realloc,
                    1, // realloc align (utf-8 callee, byte-granular)
                    src_mem8,
                    src_mem16,
                    dst_mem8,
                    ptr_local,
                    len_local,
                    l_new_ptr,
                    transcode_base,     // tag
                    transcode_base + 1, // src_idx
                    transcode_base + 2, // dst_idx / out byte count
                    transcode_base + 3, // cp
                    transcode_base + 4, // cu
                    transcode_base + 5, // cu2
                );
                continue;
            }

            // #272 inc 4b: a TOP-LEVEL byte-granular string param crossing
            // memory from a UTF-8 or UTF-16 caller to a `latin1+utf16`
            // (CompactUtf16) callee is TRANSCODED two-phase (scan the source to
            // decide latin1-vs-utf16, then write the chosen representation with
            // the [`UTF16_TAG`]-tagged length). These are the two DEST-latin1 /
            // tag-PRODUCING directions that completed the latin1 tail (the
            // latin1-SOURCE directions landed in inc 4a). A raw copy would leave
            // the callee reading an untagged length + the wrong byte shape (the
            // H-4.4 defect the LS-F-27 guard otherwise fails loud on). Result-
            // side latin1 and nested strings are later sub-increments and still
            // fail loud. The guard is narrowed in lockstep so ONLY these combos
            // (plus inc 1/2/4a) reach this branch.
            let callee_is_latin1 = matches!(
                site.requirements.callee_encoding,
                Some(crate::parser::CanonStringEncoding::CompactUtf16)
            );
            let transcode_utf8_to_latin1 = is_top_level_string
                && callee_is_latin1
                && matches!(
                    site.requirements.caller_encoding,
                    Some(crate::parser::CanonStringEncoding::Utf8)
                );
            let transcode_utf16_to_latin1 = is_top_level_string
                && callee_is_latin1
                && matches!(
                    site.requirements.caller_encoding,
                    Some(crate::parser::CanonStringEncoding::Utf16)
                );

            if transcode_utf8_to_latin1 {
                // Source is UTF-8 (caller mem); dest is latin1+utf16: the
                // tag-clear arm writes Latin-1 bytes (1 byte), the tag-set arm
                // writes UTF-16 code units (2 bytes) — both into callee mem.
                let src_mem8 = wasm_encoder::MemArg {
                    offset: 0,
                    align: 0,
                    target: wasm_encoder::MemArgTarget::Memory(caller_memory),
                    ordering: None,
                };
                let dst_mem8 = wasm_encoder::MemArg {
                    offset: 0,
                    align: 0,
                    target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                    ordering: None,
                };
                let dst_mem16 = wasm_encoder::MemArg {
                    offset: 0,
                    align: 1,
                    target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                    ordering: None,
                };
                emit_utf8_to_latin1_transcode_param(
                    body,
                    realloc,
                    2, // realloc align (latin1+utf16 callee, utf16-worst-case)
                    src_mem8,
                    dst_mem8,
                    dst_mem16,
                    ptr_local,
                    len_local,
                    l_new_ptr,
                    transcode_base,     // flag (needs_utf16)
                    transcode_base + 1, // src_idx
                    transcode_base + 2, // dst_idx
                    transcode_base + 3, // byte
                    transcode_base + 4, // cp
                    transcode_base + 5, // cont
                );
                continue;
            }

            if transcode_utf16_to_latin1 {
                let src_mem16 = wasm_encoder::MemArg {
                    offset: 0,
                    align: 1,
                    target: wasm_encoder::MemArgTarget::Memory(caller_memory),
                    ordering: None,
                };
                let dst_mem8 = wasm_encoder::MemArg {
                    offset: 0,
                    align: 0,
                    target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                    ordering: None,
                };
                let dst_mem16 = wasm_encoder::MemArg {
                    offset: 0,
                    align: 1,
                    target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                    ordering: None,
                };
                emit_utf16_to_latin1_transcode_param(
                    body,
                    realloc,
                    2, // realloc align (latin1+utf16 callee, utf16-worst-case)
                    src_mem16,
                    dst_mem8,
                    dst_mem16,
                    ptr_local,
                    len_local,
                    l_new_ptr,
                    transcode_base,     // flag (needs_utf16)
                    transcode_base + 1, // src_idx
                    transcode_base + 2, // dst_idx
                    transcode_base + 3, // cu
                    transcode_base + 4, // cp
                    transcode_base + 5, // cu2
                );
                continue;
            }

            // Allocate: cabi_realloc(0, 0, align, <byte count>)
            emit_overflow_guard(body, len_local, byte_mult);
            emit_checked_realloc(body, realloc, l_new_ptr, realloc_align, |b| {
                emit_copy_byte_count(b, len_local, byte_mult, is_compact_utf16);
            });

            // Copy: memory.copy new_ptr <- old_ptr, <byte count>
            body.instruction(&Instruction::LocalGet(l_new_ptr));
            body.instruction(&Instruction::LocalGet(ptr_local));
            emit_copy_byte_count(body, len_local, byte_mult, is_compact_utf16);
            body.instruction(&Instruction::MemoryCopy {
                dst_mem: callee_memory,
                src_mem: caller_memory,
            });

            // Replace the ptr param with the new callee-memory ptr
            body.instruction(&Instruction::LocalGet(l_new_ptr));
            body.instruction(&Instruction::LocalSet(ptr_local));

            // #272 inc 5c-a: the OUTER bulk copy above is SHALLOW — for a
            // pointer-bearing aggregate PARAM (an `Elements` layout, e.g.
            // `list<string>`) the inner string `(ptr, len)` headers it copied
            // into callee memory at `l_new_ptr` still point into CALLER memory
            // (gap #281). Walk each element's inner indirections and, per the
            // recovered WIT type (`collect_indirections` is_string signal),
            // either TRANSCODE (string + Utf8→Utf16) or DEEP-COPY VERBATIM
            // (list<u8> / same-encoding string) the inner buffer into callee
            // memory + re-point its header. This is the param mirror of the
            // result-side `emit_patch_nested_indirections`; direction is
            // caller → callee (src = caller, dst = callee). The guard
            // (`guard_async_cross_encoding_strings`) only lets a `list<string>`
            // PARAM in the Utf8→Utf16 (or same-encoding) shape reach here; other
            // directions / records / deeper nesting still fail loud, so the
            // emitter's nested-param set ≡ the guard's nested-param allow-set.
            //
            // Locals: `scratch_local + 1 ..= scratch_local + 5` (the per-element
            // walk, DISJOINT from `l_new_ptr = scratch_local`) and the
            // `transcode_base` block (5 for utf8→utf16). Step 0.5 (param copy)
            // runs BEFORE the call, so these never collide with the result-side
            // writeback/transcode region (step 3), which is not yet live.
            // For a `list<T>` param the element type `T` is descended (matching
            // how the layout's `Elements` came from the list); a non-list /
            // non-`Elements` shape carries no nested-param walk.
            let is_elements = matches!(
                param_layouts.get(pair_idx),
                Some(crate::resolver::CopyLayout::Elements { .. })
            );
            if is_elements
                && let Some(
                    crate::parser::ComponentValType::List(elem)
                    | crate::parser::ComponentValType::FixedSizeList(elem, _),
                ) = site.requirements.param_wit_types.get(pair_idx)
            {
                emit_param_nested_indirections(
                    body,
                    elem.as_ref(),
                    l_new_ptr, // array ptr (copied list, callee memory)
                    len_local, // element count
                    byte_mult, // elem_size (Elements.element_size)
                    scratch_local + 1,
                    realloc,
                    caller_memory,
                    callee_memory,
                    site.requirements.caller_encoding,
                    site.requirements.callee_encoding,
                    transcode_base,
                );
            }
        }
    }

    /// Return true if a `[callback]<export>` companion export exists in the
    /// merged module. The Component Model spec attaches `(callback ...)` to a
    /// canonical lift to opt into callback-mode async; meld surfaces that
    /// option as a sibling export so the adapter can find the callback by
    /// name. Absence of the companion means the canonical used stackful
    /// lifting (SR-32, #140).
    fn has_callback_export(&self, site: &AdapterSite, merged: &MergedModule) -> bool {
        let callback_export_name = format!("[callback]{}", site.export_name);
        merged
            .exports
            .iter()
            .any(|e| e.kind == wasm_encoder::ExportKind::Func && e.name == callback_export_name)
    }

    /// Emit the cross-memory writeback for an async-lift result that is a
    /// `(ptr, len)` pair (string / list<T>). Allocates a buffer in caller
    /// memory via `cabi_realloc`, copies the source bytes from callee
    /// memory, walks nested indirections if the list element type
    /// contains them, and writes `(new_ptr, len)` to the caller's retptr.
    ///
    /// Shared between callback and stackful async-lift emitters so the
    /// cross-memory contract has a single source of truth (SR-12 /
    /// SR-17). The caller must reserve at least 4 consecutive scratch
    /// i32 locals starting at `scratch_base`, plus the 6 locals
    /// `emit_patch_nested_indirections` consumes starting at
    /// `scratch_base + 4`.
    ///
    /// `transcode_base` is the first of 5 DEDICATED i32 scratch locals
    /// (`transcode_base ..= transcode_base + 4`) the #272 inc-3 RESULT
    /// transcode path uses (src_idx, dst_idx/out_count, cp, + two decode/encode
    /// scratch). They must not alias the param locals, `scratch_base ..
    /// scratch_base + 9` (the writeback + nested-patch region that IS live
    /// during this call), or the retptr local. Both async emitters pass the
    /// SAME local index they pass to `emit_param_copy_step` as its
    /// `transcode_base`: the param-side transcode runs in step 0.5 (before the
    /// lift call) and the result-side transcode runs in step 3 (after it), so
    /// those locals are never simultaneously live and may be shared. The
    /// same-encoding raw-copy + compact-utf16 path never touches them.
    ///
    /// `caller_encoding` / `callee_encoding` are the raw canon string
    /// encodings. A RESULT string is PRODUCED by the callee (in
    /// `callee_encoding`) and READ by the caller (in `caller_encoding`), so the
    /// result transcode direction is `callee_enc → caller_enc` — the REVERSE of
    /// the param side. When the result is a TOP-LEVEL byte-granular string and
    /// that direction is UTF-8 → UTF-16 or UTF-16 → UTF-8 (#272 inc 3), the raw
    /// `memory.copy` is replaced by the matching transcode loop (SOURCE =
    /// callee memory, DEST = caller memory) and the OUTPUT code-unit/byte count
    /// — not the source length — is written to the retptr. Everything else
    /// keeps the raw-copy + compact-utf16 tag path; the guard
    /// `guard_async_cross_encoding_strings` fails loud on any direction this
    /// branch does not transcode.
    #[allow(clippy::too_many_arguments)]
    fn emit_ptr_pair_result_writeback(
        &self,
        body: &mut Function,
        info: &crate::merger::TaskReturnShimInfo,
        retptr_local: u32,
        caller_realloc_func: u32,
        caller_memory: u32,
        callee_memory: u32,
        scratch_base: u32,
        transcode_base: u32,
        caller_encoding: Option<crate::parser::CanonStringEncoding>,
        callee_encoding: Option<crate::parser::CanonStringEncoding>,
        // True when the *callee* string encoding is `latin1+utf16`
        // (CompactUtf16). A byte-granular result buffer (`elem_size == 1`,
        // i.e. a top-level `string`) then carries a tag-encoded length whose
        // byte count must be masked/doubled. The len written back to the
        // retptr stays tagged. #253.
        callee_compact_utf16: bool,
    ) {
        let (ptr_global, _) = info.result_globals[0];
        let (len_global, _) = info.result_globals[1];

        // Read source ptr and len from shim globals into the writeback's
        // first two scratch locals, then run the shared writeback.
        body.instruction(&Instruction::GlobalGet(ptr_global));
        body.instruction(&Instruction::LocalSet(scratch_base));
        body.instruction(&Instruction::GlobalGet(len_global));
        body.instruction(&Instruction::LocalSet(scratch_base + 1));
        self.emit_ptr_pair_result_writeback_from_locals(
            body,
            info.result_type.as_ref(),
            retptr_local,
            caller_realloc_func,
            caller_memory,
            callee_memory,
            scratch_base,
            transcode_base,
            caller_encoding,
            callee_encoding,
            callee_compact_utf16,
        );
    }

    /// The memory-crossing half of [`Self::emit_ptr_pair_result_writeback`],
    /// shared with the sync transcoding adapter (#545): the source `(ptr,
    /// len)` is already in `scratch_base` / `scratch_base + 1` (CALLEE
    /// memory), wherever it came from (the async shim globals, or a sync
    /// callee's return area). Allocates in caller memory, copies or
    /// transcodes (`callee_enc -> caller_enc`), walks nested indirections,
    /// and writes `(new_ptr, len)` to the caller's retptr. Same scratch
    /// contract as the wrapper.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn emit_ptr_pair_result_writeback_from_locals(
        &self,
        body: &mut Function,
        result_type: Option<&crate::parser::ComponentValType>,
        retptr_local: u32,
        caller_realloc_func: u32,
        caller_memory: u32,
        callee_memory: u32,
        scratch_base: u32,
        transcode_base: u32,
        caller_encoding: Option<crate::parser::CanonStringEncoding>,
        callee_encoding: Option<crate::parser::CanonStringEncoding>,
        callee_compact_utf16: bool,
    ) {
        // Determine the per-element byte size and alignment from the
        // WIT result type. For string the element is 1 byte; for
        // list<u32> it's 4; for list<record{...}> it's the record's
        // CABI size. Without a known type we fall back to 1 (string-
        // like).
        let (elem_size, elem_align, list_elem_ty) = match result_type {
            Some(crate::parser::ComponentValType::List(elem))
            | Some(crate::parser::ComponentValType::FixedSizeList(elem, _)) => {
                let (s, a) = cabi_size_align(elem);
                (s, a, Some(elem.as_ref().clone()))
            }
            Some(crate::parser::ComponentValType::String) => (1, 1, None),
            _ => (1, 1, None),
        };

        let l_src_ptr = scratch_base;
        let l_src_len = scratch_base + 1;
        let l_dst_ptr = scratch_base + 2;
        let l_byte_count = scratch_base + 3;

        // #272 inc 3: a TOP-LEVEL byte-granular RESULT string crossing memory
        // is TRANSCODED, for the utf8↔utf16 directions, instead of raw-copied.
        //
        // DIRECTION SUBTLETY: a result string is PRODUCED BY THE CALLEE (in
        // `callee_encoding`) and READ BY THE CALLER (in `caller_encoding`), so
        // the result transcode direction is `callee_enc → caller_enc` — the
        // REVERSE of the param side (caller_enc → callee_enc). SOURCE = callee
        // memory (where the callee wrote the result), DEST = caller memory
        // (where the caller reads it).
        //   * callee Utf8  → caller Utf16  ⇒ emit_utf8_to_utf16_transcode_param
        //   * callee Utf16 → caller Utf8   ⇒ emit_utf16_to_utf8_transcode_param
        // A nested result (`list<string>`, so `list_elem_ty.is_some()`), a
        // latin1/CompactUtf16 direction, or a non-byte-granular result keeps
        // the raw-copy + compact-utf16 tag path below; the guard fails loud on
        // any cross-encoding result this branch does not transcode. The
        // top-level string is exactly `elem_size == 1 && list_elem_ty.is_none()`
        // (a top-level `string` result, or the `None`/unknown fallback).
        let top_level_byte_string = elem_size == 1 && list_elem_ty.is_none();
        let result_transcode_utf8_to_utf16 = top_level_byte_string
            && matches!(
                callee_encoding,
                Some(crate::parser::CanonStringEncoding::Utf8)
            )
            && matches!(
                caller_encoding,
                Some(crate::parser::CanonStringEncoding::Utf16)
            );
        let result_transcode_utf16_to_utf8 = top_level_byte_string
            && matches!(
                callee_encoding,
                Some(crate::parser::CanonStringEncoding::Utf16)
            )
            && matches!(
                caller_encoding,
                Some(crate::parser::CanonStringEncoding::Utf8)
            );

        // #272 inc 4c: the FOUR latin1 (CompactUtf16) RESULT directions —
        // mirroring the inc-4a/4b latin1 PARAM directions but `callee → caller`
        // (a result is produced by the callee, read by the caller). SOURCE =
        // callee memory, DEST = caller memory, realloc in CALLER memory via
        // `caller_realloc_func`. Each calls the matching already-runtime-verified
        // loop fn (inc 4a/4b); the loop fn does its OWN realloc internally (the
        // writeback does NOT pre-size), rewrites `l_src_ptr` → out_ptr and
        // `l_src_len` → the (possibly tagged) OUTPUT length, and `out_ptr_local =
        // l_dst_ptr` keeps the `(l_dst_ptr, l_src_len)` retptr write below
        // correct.
        //   * callee CompactUtf16 → caller Utf16 ⇒ emit_latin1_to_utf16 (2*count)
        //   * callee CompactUtf16 → caller Utf8  ⇒ emit_latin1_to_utf8  (3*count)
        //   * callee Utf8  → caller CompactUtf16 ⇒ emit_utf8_to_latin1  (2*len)
        //   * callee Utf16 → caller CompactUtf16 ⇒ emit_utf16_to_latin1 (2*len)
        let callee_is_latin1 = matches!(
            callee_encoding,
            Some(crate::parser::CanonStringEncoding::CompactUtf16)
        );
        let caller_is_latin1 = matches!(
            caller_encoding,
            Some(crate::parser::CanonStringEncoding::CompactUtf16)
        );
        let result_transcode_latin1_to_utf16 = top_level_byte_string
            && callee_is_latin1
            && matches!(
                caller_encoding,
                Some(crate::parser::CanonStringEncoding::Utf16)
            );
        let result_transcode_latin1_to_utf8 = top_level_byte_string
            && callee_is_latin1
            && matches!(
                caller_encoding,
                Some(crate::parser::CanonStringEncoding::Utf8)
            );
        let result_transcode_utf8_to_latin1 = top_level_byte_string
            && caller_is_latin1
            && matches!(
                callee_encoding,
                Some(crate::parser::CanonStringEncoding::Utf8)
            );
        let result_transcode_utf16_to_latin1 = top_level_byte_string
            && caller_is_latin1
            && matches!(
                callee_encoding,
                Some(crate::parser::CanonStringEncoding::Utf16)
            );

        // #582: latin1+utf16 on both sides: deflate a utf16-tagged result
        // that fits latin1 (see `emit_compact_utf16_to_compact_utf16_copy_param`).
        let result_copy_compact_to_compact = top_level_byte_string
            && callee_is_latin1
            && caller_is_latin1
            && matches!(result_type, Some(crate::parser::ComponentValType::String));
        if result_copy_compact_to_compact {
            emit_compact_utf16_to_compact_utf16_copy_param(
                body,
                caller_realloc_func,
                callee_memory,
                caller_memory,
                l_src_ptr,
                l_src_len,
                l_dst_ptr,
                transcode_base,
            );
        } else if result_transcode_utf8_to_utf16 {
            // SOURCE = callee memory (UTF-8 bytes), DEST = caller memory
            // (UTF-16 code units). Realloc worst case 2*len bytes (each UTF-8
            // byte → ≤ 1 UTF-16 code unit) — handled by the loop fn (align 2,
            // overflow guard). The loop rewrites `l_src_ptr` → out_ptr (caller
            // mem) and `l_src_len` → output UTF-16 code-unit count; passing
            // `out_ptr_local = l_dst_ptr` makes `l_dst_ptr` hold that out_ptr
            // too, so the existing `(l_dst_ptr, l_src_len)` retptr write below
            // forwards the transcoded pointer + OUTPUT length.
            let src_mem8 = wasm_encoder::MemArg {
                offset: 0,
                align: 0,
                target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                ordering: None,
            };
            let dst_mem16 = wasm_encoder::MemArg {
                offset: 0,
                align: 1,
                target: wasm_encoder::MemArgTarget::Memory(caller_memory),
                ordering: None,
            };
            emit_utf8_to_utf16_transcode_param(
                body,
                caller_realloc_func,
                src_mem8,
                dst_mem16,
                l_src_ptr,
                l_src_len,
                l_dst_ptr,
                transcode_base,     // src_idx
                transcode_base + 1, // dst_idx / out code-unit count
                transcode_base + 2, // cp
                transcode_base + 3, // byte
                transcode_base + 4, // cont
            );
        } else if result_transcode_utf16_to_utf8 {
            // SOURCE = callee memory (UTF-16 code units), DEST = caller memory
            // (UTF-8 bytes). Realloc worst case 3*len bytes (≤ 3 UTF-8 bytes
            // per UTF-16 code unit) — handled by the loop fn (align 1, overflow
            // guard). The loop rewrites `l_src_ptr` → out_ptr and `l_src_len` →
            // output UTF-8 byte count; `out_ptr_local = l_dst_ptr` keeps the
            // retptr write below correct.
            let src_mem16 = wasm_encoder::MemArg {
                offset: 0,
                align: 1,
                target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                ordering: None,
            };
            let dst_mem8 = wasm_encoder::MemArg {
                offset: 0,
                align: 0,
                target: wasm_encoder::MemArgTarget::Memory(caller_memory),
                ordering: None,
            };
            emit_utf16_to_utf8_transcode_param(
                body,
                caller_realloc_func,
                1, // realloc align (utf-8 caller, byte-granular)
                src_mem16,
                dst_mem8,
                l_src_ptr,
                l_src_len,
                l_dst_ptr,
                transcode_base,     // src_idx (code units)
                transcode_base + 1, // dst_idx / out byte count
                transcode_base + 2, // cp
                transcode_base + 3, // cu
                transcode_base + 4, // cu2
            );
        } else if result_transcode_latin1_to_utf16 {
            // callee CompactUtf16 → caller Utf16. SOURCE = callee memory (a
            // tag-encoded latin1+utf16 buffer; tag-clear → Latin-1 bytes,
            // tag-set → verbatim UTF-16 code units), DEST = caller memory
            // (UTF-16). `l_src_len` holds the TAGGED source length; the loop
            // masks it and rewrites `l_src_len` to the UNTAGGED output code-unit
            // count. The loop reallocs internally (2*count, align 2). 4 scratch.
            let src_mem8 = wasm_encoder::MemArg {
                offset: 0,
                align: 0,
                target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                ordering: None,
            };
            let src_mem16 = wasm_encoder::MemArg {
                offset: 0,
                align: 1,
                target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                ordering: None,
            };
            let dst_mem16 = wasm_encoder::MemArg {
                offset: 0,
                align: 1,
                target: wasm_encoder::MemArgTarget::Memory(caller_memory),
                ordering: None,
            };
            emit_latin1_to_utf16_transcode_param(
                body,
                caller_realloc_func,
                src_mem8,
                src_mem16,
                dst_mem16,
                l_src_ptr,
                l_src_len,
                l_dst_ptr,
                transcode_base,     // tag
                transcode_base + 1, // idx
                transcode_base + 2, // count
                transcode_base + 3, // unit
            );
        } else if result_transcode_latin1_to_utf8 {
            // callee CompactUtf16 → caller Utf8. SOURCE = callee memory
            // (tag-encoded), DEST = caller memory (UTF-8). The loop reallocs
            // internally (3*count, align 1) and rewrites `l_src_len` to the
            // output UTF-8 byte count. 6 scratch.
            let src_mem8 = wasm_encoder::MemArg {
                offset: 0,
                align: 0,
                target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                ordering: None,
            };
            let src_mem16 = wasm_encoder::MemArg {
                offset: 0,
                align: 1,
                target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                ordering: None,
            };
            let dst_mem8 = wasm_encoder::MemArg {
                offset: 0,
                align: 0,
                target: wasm_encoder::MemArgTarget::Memory(caller_memory),
                ordering: None,
            };
            emit_latin1_to_utf8_transcode_param(
                body,
                caller_realloc_func,
                1, // realloc align (utf-8 caller, byte-granular)
                src_mem8,
                src_mem16,
                dst_mem8,
                l_src_ptr,
                l_src_len,
                l_dst_ptr,
                transcode_base,     // tag
                transcode_base + 1, // src_idx
                transcode_base + 2, // dst_idx / out byte count
                transcode_base + 3, // cp
                transcode_base + 4, // cu
                transcode_base + 5, // cu2
            );
        } else if result_transcode_utf8_to_latin1 {
            // callee Utf8 → caller CompactUtf16. SOURCE = callee memory (UTF-8),
            // DEST = caller memory (latin1+utf16, two-phase tag-PRODUCING). The
            // loop reallocs internally (2*len, align 2) and rewrites `l_src_len`
            // to the TAGGED output length (Latin-1 byte count, tag clear; or
            // UTF-16 code-unit count | UTF16_TAG, tag set) — the retptr len stays
            // tagged, exactly as a latin1+utf16 caller reads it. 6 scratch.
            let src_mem8 = wasm_encoder::MemArg {
                offset: 0,
                align: 0,
                target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                ordering: None,
            };
            let dst_mem8 = wasm_encoder::MemArg {
                offset: 0,
                align: 0,
                target: wasm_encoder::MemArgTarget::Memory(caller_memory),
                ordering: None,
            };
            let dst_mem16 = wasm_encoder::MemArg {
                offset: 0,
                align: 1,
                target: wasm_encoder::MemArgTarget::Memory(caller_memory),
                ordering: None,
            };
            emit_utf8_to_latin1_transcode_param(
                body,
                caller_realloc_func,
                2, // realloc align (latin1+utf16 caller, utf16-worst-case)
                src_mem8,
                dst_mem8,
                dst_mem16,
                l_src_ptr,
                l_src_len,
                l_dst_ptr,
                transcode_base,     // flag (needs_utf16)
                transcode_base + 1, // src_idx
                transcode_base + 2, // dst_idx
                transcode_base + 3, // byte
                transcode_base + 4, // cp
                transcode_base + 5, // cont
            );
        } else if result_transcode_utf16_to_latin1 {
            // callee Utf16 → caller CompactUtf16. SOURCE = callee memory
            // (UTF-16), DEST = caller memory (latin1+utf16, two-phase
            // tag-PRODUCING). The loop reallocs internally (2*len, align 2) and
            // rewrites `l_src_len` to the TAGGED output length. 6 scratch.
            let src_mem16 = wasm_encoder::MemArg {
                offset: 0,
                align: 1,
                target: wasm_encoder::MemArgTarget::Memory(callee_memory),
                ordering: None,
            };
            let dst_mem8 = wasm_encoder::MemArg {
                offset: 0,
                align: 0,
                target: wasm_encoder::MemArgTarget::Memory(caller_memory),
                ordering: None,
            };
            let dst_mem16 = wasm_encoder::MemArg {
                offset: 0,
                align: 1,
                target: wasm_encoder::MemArgTarget::Memory(caller_memory),
                ordering: None,
            };
            emit_utf16_to_latin1_transcode_param(
                body,
                caller_realloc_func,
                2, // realloc align (latin1+utf16 caller, utf16-worst-case)
                src_mem16,
                dst_mem8,
                dst_mem16,
                l_src_ptr,
                l_src_len,
                l_dst_ptr,
                transcode_base,     // flag (needs_utf16)
                transcode_base + 1, // src_idx
                transcode_base + 2, // dst_idx
                transcode_base + 3, // cu
                transcode_base + 4, // cp
                transcode_base + 5, // cu2
            );
        } else {
            // A top-level byte-granular result (elem_size == 1) in a latin1+utf16
            // callee is a tag-encoded string; its byte count must be masked/doubled.
            let top_compact_utf16 = callee_compact_utf16 && elem_size == 1;
            // byte_count = <tag-aware byte count> | len * elem_size, with LS-A-7 guard
            emit_overflow_guard(body, l_src_len, elem_size);
            emit_copy_byte_count(body, l_src_len, elem_size, top_compact_utf16);
            body.instruction(&Instruction::LocalSet(l_byte_count));

            // Allocate in caller memory: cabi_realloc(0, 0, align, byte_count).
            // A utf16 payload needs 2-byte alignment.
            let realloc_align = if top_compact_utf16 { 2 } else { elem_align };
            emit_checked_realloc(
                body,
                caller_realloc_func,
                l_dst_ptr,
                realloc_align as i32,
                |b| {
                    b.instruction(&Instruction::LocalGet(l_byte_count));
                },
            );

            // Copy from callee memory to caller memory
            body.instruction(&Instruction::LocalGet(l_dst_ptr));
            body.instruction(&Instruction::LocalGet(l_src_ptr));
            body.instruction(&Instruction::LocalGet(l_byte_count));
            body.instruction(&Instruction::MemoryCopy {
                dst_mem: caller_memory,
                src_mem: callee_memory,
            });

            // Walk nested indirections (string fields, nested lists) if the
            // list element type carries them. #272 inc 5a: an inner `string`
            // (NOT a `list<u8>`) in the callee=Utf8 → caller=Utf16 RESULT
            // direction is transcoded; the encodings + a disjoint transcode
            // scratch block (`transcode_base`, past the nested-loop region) are
            // threaded through. SRC = callee, DST = caller (the result
            // direction).
            if let Some(elem_ty) = &list_elem_ty {
                emit_patch_nested_indirections(
                    body,
                    elem_ty,
                    l_dst_ptr,
                    l_src_ptr,
                    l_src_len,
                    elem_size,
                    scratch_base + 4,
                    caller_realloc_func,
                    caller_memory,
                    callee_memory,
                    callee_compact_utf16,
                    caller_encoding,
                    callee_encoding,
                    transcode_base,
                );
            }
        }

        // Write (new_ptr, len) to retptr at offsets 0 and 4 (both i32,
        // align 2). The pair layout is fixed by the canonical ABI for
        // string and list<T> returns, so no align_up needed here.
        let mem_arg_0 = wasm_encoder::MemArg {
            offset: 0,
            align: 2,
            target: wasm_encoder::MemArgTarget::Memory(caller_memory),
            ordering: None,
        };
        let mem_arg_4 = wasm_encoder::MemArg {
            offset: 4,
            align: 2,
            target: wasm_encoder::MemArgTarget::Memory(caller_memory),
            ordering: None,
        };
        body.instruction(&Instruction::LocalGet(retptr_local));
        body.instruction(&Instruction::LocalGet(l_dst_ptr));
        body.instruction(&Instruction::I32Store(mem_arg_0));
        body.instruction(&Instruction::LocalGet(retptr_local));
        body.instruction(&Instruction::LocalGet(l_src_len));
        body.instruction(&Instruction::I32Store(mem_arg_4));
    }

    /// Emit the canonical-ABI store sequence that writes each task.return
    /// result global to the caller's retptr buffer at the spec-required
    /// offset. Both the callback and stackful async-lift emitters use
    /// this so the writeback contract has a single source of truth.
    ///
    /// Critical invariant — alignment padding between fields:
    ///
    /// The canonical ABI aligns every record/tuple field up to its
    /// natural alignment before placing it. For example, a result whose
    /// flat lowering contains `[I32, I64]` lays out as i32 at offset 0,
    /// 4 bytes of padding, i64 at offset 8 (record size 16). A naïve
    /// "advance offset by flat byte size" loop would write the i64 at
    /// offset 4 — the caller's canon.lower then reads stale/zero bytes
    /// at offset 8. Wasm engines treat `MemArg.align` as a hint and do
    /// not trap on misalignment, so the bug is silent data corruption.
    ///
    /// Surfaced by the v0.8.0 pre-release Mythos delta-pass; pinned by
    /// `cabi_alignment_stackful_retptr_writes_i64_at_offset_8`.
    fn emit_globals_to_retptr_cabi(
        &self,
        body: &mut Function,
        retptr_local: u32,
        result_globals: &[(u32, wasm_encoder::ValType)],
        caller_memory: u32,
    ) {
        fn align_up(n: u32, a: u32) -> u32 {
            (n + a - 1) & !(a - 1)
        }
        fn natural(val_ty: &wasm_encoder::ValType) -> (u32, u32) {
            // (size, alignment) per canonical-ABI flattening; align is
            // identical to size for primitive numeric types.
            match val_ty {
                wasm_encoder::ValType::I64 | wasm_encoder::ValType::F64 => (8, 8),
                wasm_encoder::ValType::I32 | wasm_encoder::ValType::F32 => (4, 4),
                _ => (4, 4),
            }
        }

        let mut offset = 0u32;
        for (global_idx, val_ty) in result_globals {
            let (size, align) = natural(val_ty);
            offset = align_up(offset, align);
            body.instruction(&Instruction::LocalGet(retptr_local));
            body.instruction(&Instruction::GlobalGet(*global_idx));
            let mem_arg = wasm_encoder::MemArg {
                offset: offset as u64,
                align: match val_ty {
                    wasm_encoder::ValType::I64 | wasm_encoder::ValType::F64 => 3,
                    _ => 2,
                },
                target: wasm_encoder::MemArgTarget::Memory(caller_memory),
                ordering: None,
            };
            match val_ty {
                wasm_encoder::ValType::I32 => {
                    body.instruction(&Instruction::I32Store(mem_arg));
                }
                wasm_encoder::ValType::I64 => {
                    body.instruction(&Instruction::I64Store(mem_arg));
                }
                wasm_encoder::ValType::F32 => {
                    body.instruction(&Instruction::F32Store(mem_arg));
                }
                wasm_encoder::ValType::F64 => {
                    body.instruction(&Instruction::F64Store(mem_arg));
                }
                _ => {
                    body.instruction(&Instruction::I32Store(mem_arg));
                }
            }
            offset += size;
        }
    }

    /// Emit the stackful-mode async-lift trampoline (SR-32, #140).
    ///
    /// Stackful lifting per the Component Model spec: a canonical lift
    /// with `(canon lift ... async ...)` but **no** `(callback ...)`
    /// option. The runtime treats the lifted call as a fiber boundary —
    /// the wasm code inside may call `task.wait`/`task.yield` to suspend,
    /// and the runtime resumes the fiber transparently. From the
    /// adapter's perspective, the call looks synchronous: invoke the
    /// lift, await its return, read result globals.
    ///
    /// Generated wasm shape:
    ///
    /// ```wat
    /// (func $async_stackful_adapter_<from>_to_<to>
    ///   ;; step 0.5: cross-memory param copy (shared with callback path)
    ///   ;; step 1:   call [async-lift]<export> — runtime-managed fiber
    ///   ;; step 1.5: drop the lift's stackful return value (irrelevant —
    ///   ;;           result has already been written via task.return)
    ///   ;; step 3:   read result from async_result_globals and return
    ///   ;;           to caller (push-on-stack OR write-to-retptr)
    /// )
    /// ```
    ///
    /// The Phase 1 `thread::*` host-intrinsic ABI was never consumed by this
    /// trampoline and was retired in #547; see ADR-1 and ADR-9.
    ///
    /// Result readback covers:
    /// - Push-results-onto-stack: caller expects direct results
    /// - Retptr with non-pointer scalars: write globals at offset to
    ///   caller's return buffer
    ///
    /// Returning lists / strings from stackful mode (cross-memory copy
    /// of `(ptr, len)` results) is deferred to a follow-up; this emitter
    /// errors clearly if asked to handle that case for now.
    fn generate_async_stackful_adapter(
        &self,
        site: &AdapterSite,
        merged: &MergedModule,
    ) -> Result<AdapterFunction> {
        let name = format!(
            "$async_stackful_adapter_{}_to_{}",
            site.from_component, site.to_component
        );

        let async_lift_func = self.resolve_target_function(site, merged)?;

        let caller_type_idx = site
            .import_func_type_idx
            .and_then(|local_ti| {
                merged
                    .type_index_map
                    .get(&(site.from_component, site.from_module, local_ti))
                    .copied()
            })
            .unwrap_or(0);

        let caller_type = merged
            .types
            .get(caller_type_idx as usize)
            .cloned()
            .unwrap_or_else(|| crate::merger::MergedFuncType {
                params: Vec::new(),
                results: Vec::new(),
            });
        let caller_param_count = caller_type.params.len();

        let caller_memory = crate::merger::component_memory_index(merged, site.from_component);

        let callee_param_count = merged
            .defined_func(async_lift_func)
            .and_then(|f| merged.types.get(f.type_idx as usize))
            .map(|t| t.params.len())
            .unwrap_or(caller_param_count);

        // Locals layout (simpler than callback mode — no packed/code/payload):
        //   0..caller_param_count: params from caller
        //   +0:        $scratch — used by step 0.5 helper for new_ptr
        //   +1..+4:    ptr-pair result writeback scratch (src_ptr,
        //              src_len, dst_ptr, byte_count)
        //   +5..+10:   nested-indirection patching scratch (consumed by
        //              `emit_patch_nested_indirections`)
        let l_scratch = caller_param_count as u32;

        // 11 locals total: 1 for step 0.5 + 4 for ptr-pair writeback +
        // 6 for nested-indirection patching. Plus 1 headroom = 12. + 6
        // (#272 inc 1) for the UTF-8→UTF-16 param transcode loop (src_idx,
        // out_count, cp, byte, cont — at `l_scratch + 12 ..`, past the
        // writeback / nested-patch region) = 18.
        //
        // #272 inc 3 (RESULT-side transcode): REUSES the same
        // `l_scratch + 12 ..= l_scratch + 16` transcode block (already
        // declared). Param (step 0.5) and result (step 3) transcodes never
        // run simultaneously, and that block does not overlap the
        // writeback/nested region `l_scratch + 1 ..= l_scratch + 10` live in
        // step 3 — so no growth; top index stays `l_scratch + 16` < 18.
        //
        // #272 inc 4a (latin1-SOURCE param transcode): the `Latin1 → UTF-8`
        // tag-dispatch loop uses 6 scratch locals (tag, src_idx, dst_idx, cp,
        // cu, cu2) at `transcode_base = l_scratch + 12`, i.e. offsets 12..=17 —
        // top `l_scratch + 17` < 18, so the existing budget already fits the
        // STACKFUL variant (only the callback variant, whose transcode block
        // starts higher, needed growing). (`Latin1 → UTF-16` needs only 4 —
        // offsets 12..=15.) Proven by
        // `inc4a_stackful_adapter_latin1_source_locals_within_budget`.
        //
        // #272 inc 4b (DEST-latin1 / tag-PRODUCING param transcode): the two
        // two-phase loops (`UTF-8 → latin1+utf16`, `UTF-16 → latin1+utf16`) each
        // use 6 scratch locals at `transcode_base = l_scratch + 12`, i.e.
        // offsets 12..=17 — the SAME six the inc-4a `Latin1 → UTF-8` loop
        // occupies (scratch reused across the scan + write phases). Top index
        // stays `l_scratch + 17` < 18, so the budget already fits with NO
        // growth. Proven by
        // `inc4b_stackful_adapter_dest_latin1_locals_within_budget`.
        //
        // #272 inc 4c (latin1 RESULT-side transcode): the result-writeback REUSES
        // the SAME `transcode_base = l_scratch + 12` block for the FOUR latin1
        // result directions (callee→caller), each using ≤ 6 scratch
        // (`l_scratch + 12 ..= l_scratch + 17`, offsets 12..=17). Param (step
        // 0.5) and result (step 3) transcodes are never simultaneously live, and
        // offsets 12..=17 do not overlap the writeback/nested region `l_scratch +
        // 1 ..= l_scratch + 10` (offsets 1..=10) live during step 3 — so NO
        // growth; top index stays `l_scratch + 17` < 18. Proven by
        // `inc4c_stackful_adapter_latin1_result_locals_within_budget`.
        //
        // #272 inc 5a/5b (NESTED `list<string>` RESULT transcode — SIMULTANEOUS
        // LIVENESS): the inner transcode runs INSIDE the per-element nested loop,
        // so both regions are live at once. The nested loop occupies
        // `l_scratch + 1 + 4 ..= l_scratch + 1 + 9` = `l_scratch + 5 ..=
        // l_scratch + 10` (offsets 5..=10, 6 locals). The inner transcode uses
        // `l_transcode_base = l_scratch + 12` plus `l_new_ptr = l_scratch + 9` as
        // the out-ptr sink (inside the nested region). inc 5b's WIDEST nested
        // directions (latin1-source / dest-latin1) use SIX transcode scratch
        // (offsets 12..=17) — the SAME block the flat 6-scratch latin1 result
        // writeback already reserves. The two regions are DISJOINT (offsets
        // 5..=10 vs 12..=17, gap at 11). Top index = `l_transcode_base + 5` =
        // `l_scratch + 17` = offset 17 < 18 — the existing budget fits with NO
        // growth. Proven under the REAL adapter (a dest-latin1, 6-scratch, nested
        // result) by
        // `inc5b_stackful_adapter_nested_result_dest_latin1_locals_within_budget`
        // (and the utf8→utf16 5-scratch case by the inc-5a test).
        //
        // #272 inc 5c-a/5c-b (NESTED `list<string>` PARAM nested-copy —
        // SIMULTANEOUS LIVENESS, param side): the new
        // `emit_param_nested_indirections` walk runs in STEP 0.5 (BEFORE the
        // call), disjoint in TIME from the result writeback (step 3). Its
        // per-element walk uses `scratch_local + 1 ..= scratch_local + 5` =
        // `l_scratch + 1 ..= l_scratch + 5` (offsets 1..=5, with `l_new_ptr =
        // l_scratch + 5` = offset 5 as the out-ptr sink). The inner transcode
        // uses `transcode_base ..= transcode_base + 5` = `l_scratch + 12 ..=
        // l_scratch + 17` (offsets 12..=17) — inc 5c-b's WIDEST direction (the
        // two dest-latin1 / two latin1-source loops) uses SIX transcode scratch,
        // the SAME block the flat 6-scratch latin1 param copy already reserves
        // (inc 5c-a's utf8→utf16 used only 5, offsets 12..=16). The two are
        // SIMULTANEOUSLY LIVE and DISJOINT (offsets 1..=5 vs 12..=17, gap at
        // 6..=11). Top index = `l_transcode_base + 5` = `l_scratch + 17` = offset
        // 17 < 18 — the existing budget fits with NO growth even for the
        // 6-scratch case. Proven under the REAL adapter (6-scratch, dest-latin1
        // nested param) by
        // `inc5c_b_stackful_adapter_nested_param_dest_latin1_locals_within_budget`
        // (and the utf8→utf16 5-scratch case by the inc-5c-a test).
        //
        // #286 5d (DEPTH-2 nested `list<list<string>>` RESULT): the result
        // writeback recurses one level, adding a SECOND nested-loop block at
        // `l_first_scratch + 6 = l_scratch + 11 ..= l_scratch + 16` (offsets
        // 11..=16) LIVE with the depth-0 block (offsets 5..=10) and the leaf
        // transcode. The result `transcode_base` shifts past it to `l_scratch +
        // 17` (6-scratch → offsets 17..=22); top index offset 22 ⇒ budget grows
        // 18 → 23. Proven under the REAL adapter by
        // `d5d_stackful_adapter_depth2_nested_result_within_budget`.
        let mut body = Function::new([(23, wasm_encoder::ValType::I32)]);

        // Step 0.5: cross-memory param copy (shared with callback path)
        self.emit_param_copy_step(
            &mut body,
            site,
            merged,
            &caller_type,
            caller_param_count,
            callee_param_count,
            l_scratch,
            l_scratch + 12,
            crate::merger::component_realloc_index(merged, site.to_component),
        );

        // Step 1: call [async-lift] entry. In stackful mode the runtime
        // treats this call as a fiber boundary; control returns once the
        // fiber has run to completion (including any task.wait suspensions
        // the body issues internally).
        for i in 0..callee_param_count {
            body.instruction(&Instruction::LocalGet(i as u32));
        }
        body.instruction(&Instruction::Call(async_lift_func));

        // Step 1.5: drop any return value the lift function produces. In
        // stackful mode the real result has already been written to the
        // task.return shim globals from inside the lift body; the wasm-
        // level return value (if any) is a control word the runtime owns.
        let lift_result_count = merged
            .defined_func(async_lift_func)
            .and_then(|f| merged.types.get(f.type_idx as usize))
            .map(|t| t.results.len())
            .unwrap_or(0);
        for _ in 0..lift_result_count {
            body.instruction(&Instruction::Drop);
        }

        // Step 3: read result values from task.return shim globals.
        let adapter_func_name = site
            .export_name
            .rsplit_once('#')
            .map(|(_, name)| name)
            .unwrap_or(&site.export_name);

        let result_globals_direct = merged
            .async_result_globals
            .get(&(site.to_component, adapter_func_name.to_string()));

        let shim_info = if let Some(globals) = result_globals_direct {
            let result_type = merged
                .task_return_shims
                .values()
                .find(|info| {
                    info.component_idx == site.to_component && info.result_globals == *globals
                })
                .and_then(|info| info.result_type.clone());
            Some(crate::merger::TaskReturnShimInfo {
                shim_func: 0,
                result_globals: globals.clone(),
                component_idx: site.to_component,
                import_name: String::new(),
                original_func_name: adapter_func_name.to_string(),
                result_type,
            })
        } else {
            merged
                .task_return_shims
                .values()
                .find(|info| {
                    info.component_idx == site.to_component
                        && info.original_func_name == adapter_func_name
                })
                .cloned()
        };

        let uses_retptr = caller_type.results.is_empty() && caller_param_count > callee_param_count;

        if let Some(info) = shim_info.as_ref() {
            if uses_retptr {
                let retptr_local = callee_param_count as u32;
                let callee_memory =
                    crate::merger::component_memory_index(merged, site.to_component);
                let caller_realloc =
                    crate::merger::component_realloc_index(merged, site.from_component);
                let is_ptr_pair = info.result_globals.len() == 2
                    && info
                        .result_globals
                        .iter()
                        .all(|(_, t)| *t == wasm_encoder::ValType::I32)
                    && callee_memory != caller_memory
                    && caller_realloc.is_some();

                if is_ptr_pair {
                    // Cross-memory (string / list<T>) return: realloc
                    // in caller memory, copy, walk nested indirections,
                    // write (new_ptr, len) to retptr. Shared with the
                    // callback path; see `emit_ptr_pair_result_writeback`.
                    self.emit_ptr_pair_result_writeback(
                        &mut body,
                        info,
                        retptr_local,
                        caller_realloc.unwrap(),
                        caller_memory,
                        callee_memory,
                        l_scratch + 1,
                        // #272 inc 3: the result transcode's 5 scratch locals.
                        // SAME index passed to `emit_param_copy_step` above
                        // (`l_scratch + 12`) — param (step 0.5) and result
                        // (step 3) transcodes are never simultaneously live.
                        // #286 5d: shifted to `l_scratch + 17` so the shared
                        // leaf-transcode block (offsets 17..=22) sits past the
                        // depth-1 recursion block `l_scratch + 11 ..= l_scratch +
                        // 16` (offsets 11..=16); both disjoint from the depth-0
                        // nested region `l_scratch + 1 ..= l_scratch + 10`.
                        l_scratch + 17,
                        site.requirements.caller_encoding,
                        site.requirements.callee_encoding,
                        // Result-side: governed by the callee's string encoding.
                        matches!(
                            site.requirements.callee_encoding,
                            Some(crate::parser::CanonStringEncoding::CompactUtf16)
                        ),
                    );
                } else {
                    // Non-pointer results: write globals directly to retptr
                    // with canonical-ABI alignment padding between fields
                    // (shared helper, see `emit_globals_to_retptr_cabi`).
                    self.emit_globals_to_retptr_cabi(
                        &mut body,
                        retptr_local,
                        &info.result_globals,
                        caller_memory,
                    );
                }
            } else {
                // Push result values onto the stack for the caller.
                for (global_idx, _) in &info.result_globals {
                    body.instruction(&Instruction::GlobalGet(*global_idx));
                }
            }
        } else {
            // No matching task.return shim — emit default values per
            // caller result types so the adapter is still a valid wasm
            // function. The merger should always wire shims for
            // async-lifted exports, so reaching here implies a parse-
            // time invariant violation; logging keeps the path visible.
            // #663: refuse rather than hand the caller zeros at exit 0.
            if !caller_type.results.is_empty() || uses_retptr {
                return Err(no_task_return_shim(site, adapter_func_name));
            }
            for result_ty in &caller_type.results {
                match result_ty {
                    wasm_encoder::ValType::I32 => {
                        body.instruction(&Instruction::I32Const(0));
                    }
                    wasm_encoder::ValType::I64 => {
                        body.instruction(&Instruction::I64Const(0));
                    }
                    wasm_encoder::ValType::F32 => {
                        body.instruction(&Instruction::F32Const(0.0_f32.into()));
                    }
                    wasm_encoder::ValType::F64 => {
                        body.instruction(&Instruction::F64Const(0.0_f64.into()));
                    }
                    _ => {
                        body.instruction(&Instruction::I32Const(0));
                    }
                }
            }
        }

        body.instruction(&Instruction::End);

        let target_func = self.resolve_target_function(site, merged)?;

        Ok(AdapterFunction {
            name,
            type_idx: caller_type_idx,
            body,
            source_component: site.from_component,
            source_module: site.from_module,
            target_component: site.to_component,
            target_module: site.to_module,
            target_function: target_func,
            class: AdapterClass::Async,
            // Async-lift adapter — transforms, never a pure trampoline (#304).
            inline_target: None,
        })
    }
}

impl FactStyleGenerator {
    /// #272 / LS-F-27 cross-encoding async-string guard.
    ///
    /// Returns `Ok` (allow-through) for an async-lift site ONLY when both:
    ///   * there is nothing to transcode — the call doesn't cross memory, the
    ///     encodings match, or there is no byte-granular `(ptr, len)` buffer at
    ///     all (a `list<u32>`/record-only call is encoding-independent); OR
    ///   * EVERY byte-granular PARAM is **top-level** AND its caller→callee
    ///     direction is one of the 6 implemented combos — utf8↔utf16 (#272 inc
    ///     1/2), latin1↔utf8/utf16 (#272 inc 4a/4b) — (`emit_param_copy_step`
    ///     transcodes it), AND EVERY byte-granular RESULT is **top-level** AND
    ///     its callee→caller direction is one of the SAME 6 implemented combos —
    ///     utf8↔utf16 (#272 inc 3), latin1↔utf8/utf16 (#272 inc 4c) —
    ///     (`emit_ptr_pair_result_writeback` transcodes it). All 6 param AND all
    ///     6 result directions are now implemented.
    ///
    /// DIRECTION SUBTLETY: a param crosses caller→callee, but a RESULT is
    /// produced by the callee and read by the caller, so its transcode
    /// direction is callee→caller — the REVERSE. The result-allow predicate
    /// therefore checks `callee_enc → caller_enc`, matching the
    /// `result_transcode_*` triggers in `emit_ptr_pair_result_writeback`.
    ///
    /// EVERY other cross-encoding combo — a NESTED (`list<string>`) param OR
    /// result (its inner string is still raw-copied by
    /// `emit_patch_nested_indirections`) — still FAILS LOUD, because the
    /// emitters would otherwise raw-copy the bytes and silently mis-transcode
    /// (the H-4.4 defect). This is safety-critical: the guard's allow-predicate
    /// and the UNION of the emitter transcode-triggers (the param triggers plus
    /// the result triggers) must be IDENTICAL — any allow-but-not-transcode is
    /// silent corruption.
    fn guard_async_cross_encoding_strings(site: &AdapterSite) -> Result<()> {
        if !site.crosses_memory {
            return Ok(());
        }
        let caller_enc = site
            .requirements
            .caller_encoding
            .map(canon_to_string_encoding);
        let callee_enc = site
            .requirements
            .callee_encoding
            .map(canon_to_string_encoding);
        // Only meaningful when both sides have a known, differing encoding.
        let (caller_enc, callee_enc) = match (caller_enc, callee_enc) {
            (Some(a), Some(b)) if a != b => (a, b),
            _ => return Ok(()),
        };

        // Is there a byte-granular (ptr, len) param or result whose bytes the
        // async emitter would raw-copy — at ANY nesting depth? A nested string
        // (e.g. `list<string>`) has a non-byte-granular TOP-LEVEL layout
        // (`Elements{element_size: 8}`) but a byte-granular inner pointer that
        // `emit_patch_nested_indirections` raw-copies; the detection recurses
        // into `inner_pointers` to match the emitter's depth (LS-F-27
        // under-trip fix). A ptr-pair position with no recorded layout defaults
        // to byte-granular in the emitters (`byte_mult` falls back to 1), so
        // treat a bare position (no parallel layout) as a string too.
        let param_has_string = site
            .requirements
            .pointer_pair_positions
            .iter()
            .enumerate()
            .any(|(i, _)| {
                site.requirements
                    .param_copy_layouts
                    .get(i)
                    .map(Self::layout_bears_byte_granular_buffer)
                    .unwrap_or(true)
            });
        let result_has_string = site
            .requirements
            .result_pointer_pair_offsets
            .iter()
            .enumerate()
            .any(|(i, _)| {
                site.requirements
                    .result_copy_layouts
                    .get(i)
                    .map(Self::layout_bears_byte_granular_buffer)
                    .unwrap_or(true)
            });

        if !param_has_string && !result_has_string {
            // Encoding-independent (no string-like buffer): nothing to
            // transcode, nothing to raw-copy-corrupt.
            return Ok(());
        }

        // The implemented async transcodes are a TOP-LEVEL string PARAM in
        // EITHER UTF-8 → UTF-16 (#272 inc 1) or UTF-16 → UTF-8 (#272 inc 2).
        // Allow those through; reject everything else. The direction is
        // compared on the raw canon enums (UTF-8 / UTF-16 strictly, not the
        // StringEncoding mapping that collapses latin1+utf16 onto Latin1), so a
        // CompactUtf16 endpoint never satisfies either predicate. This MUST
        // stay identical to the `transcode_*` triggers in `emit_param_copy_step`
        // — any divergence between the guard's allow-set and the emitter's
        // transcode-set is silent corruption.
        let direction_is_utf8_to_utf16 = matches!(
            site.requirements.caller_encoding,
            Some(crate::parser::CanonStringEncoding::Utf8)
        ) && matches!(
            site.requirements.callee_encoding,
            Some(crate::parser::CanonStringEncoding::Utf16)
        );
        let direction_is_utf16_to_utf8 = matches!(
            site.requirements.caller_encoding,
            Some(crate::parser::CanonStringEncoding::Utf16)
        ) && matches!(
            site.requirements.callee_encoding,
            Some(crate::parser::CanonStringEncoding::Utf8)
        );
        // #272 inc 4a: the latin1-SOURCE param directions — a `latin1+utf16`
        // (CompactUtf16) CALLER to a UTF-16 or UTF-8 callee. The
        // `emit_param_copy_step` tag-dispatch loops
        // (`emit_latin1_to_{utf16,utf8}_transcode_param`) transcode exactly
        // these; the DEST-latin1 directions (`X → CompactUtf16`) are a later
        // sub-increment and stay fail-loud, so the callee side is matched on the
        // raw canon enum (UTF-16 / UTF-8 strictly), NOT a StringEncoding mapping.
        let direction_is_latin1_to_utf16 = matches!(
            site.requirements.caller_encoding,
            Some(crate::parser::CanonStringEncoding::CompactUtf16)
        ) && matches!(
            site.requirements.callee_encoding,
            Some(crate::parser::CanonStringEncoding::Utf16)
        );
        let direction_is_latin1_to_utf8 = matches!(
            site.requirements.caller_encoding,
            Some(crate::parser::CanonStringEncoding::CompactUtf16)
        ) && matches!(
            site.requirements.callee_encoding,
            Some(crate::parser::CanonStringEncoding::Utf8)
        );
        // #272 inc 4b: the DEST-latin1 / tag-PRODUCING param directions — a
        // UTF-8 or UTF-16 CALLER to a `latin1+utf16` (CompactUtf16) callee. The
        // `emit_param_copy_step` two-phase loops
        // (`emit_{utf8,utf16}_to_latin1_transcode_param`) transcode exactly
        // these (scan → pick representation → tagged-length output), completing
        // all 6 PARAM directions. RESULT-side latin1 (a CompactUtf16 callee
        // PRODUCING a result) is completed in #272 inc 4c below; only NESTED
        // latin1 strings stay fail-loud.
        let direction_is_utf8_to_latin1 = matches!(
            site.requirements.caller_encoding,
            Some(crate::parser::CanonStringEncoding::Utf8)
        ) && matches!(
            site.requirements.callee_encoding,
            Some(crate::parser::CanonStringEncoding::CompactUtf16)
        );
        let direction_is_utf16_to_latin1 = matches!(
            site.requirements.caller_encoding,
            Some(crate::parser::CanonStringEncoding::Utf16)
        ) && matches!(
            site.requirements.callee_encoding,
            Some(crate::parser::CanonStringEncoding::CompactUtf16)
        );
        let direction_is_implemented = direction_is_utf8_to_utf16
            || direction_is_utf16_to_utf8
            || direction_is_latin1_to_utf16
            || direction_is_latin1_to_utf8
            || direction_is_utf8_to_latin1
            || direction_is_utf16_to_latin1;
        // #272 inc 3: a top-level byte-granular RESULT string is now transcoded
        // by `emit_ptr_pair_result_writeback`, for the utf8↔utf16 directions.
        // The RESULT transcode direction is `callee_enc → caller_enc` (the
        // callee PRODUCES the result, the caller READS it) — the REVERSE of the
        // param side. So the result is implemented iff `callee → caller` is
        // UTF-8 → UTF-16 or UTF-16 → UTF-8. This MUST stay identical to the
        // `result_transcode_*` triggers in `emit_ptr_pair_result_writeback`.
        let result_dir_is_utf8_to_utf16 = matches!(
            site.requirements.callee_encoding,
            Some(crate::parser::CanonStringEncoding::Utf8)
        ) && matches!(
            site.requirements.caller_encoding,
            Some(crate::parser::CanonStringEncoding::Utf16)
        );
        let result_dir_is_utf16_to_utf8 = matches!(
            site.requirements.callee_encoding,
            Some(crate::parser::CanonStringEncoding::Utf16)
        ) && matches!(
            site.requirements.caller_encoding,
            Some(crate::parser::CanonStringEncoding::Utf8)
        );
        // #272 inc 4c: the FOUR latin1 (CompactUtf16) RESULT directions are now
        // transcoded by `emit_ptr_pair_result_writeback` (mirroring the inc-4a/4b
        // latin1 PARAM directions, but `callee → caller`). This MUST stay
        // identical to the `result_transcode_latin1_*` / `result_transcode_*_to_latin1`
        // triggers in `emit_ptr_pair_result_writeback`.
        let result_callee_is_latin1 = matches!(
            site.requirements.callee_encoding,
            Some(crate::parser::CanonStringEncoding::CompactUtf16)
        );
        let result_caller_is_latin1 = matches!(
            site.requirements.caller_encoding,
            Some(crate::parser::CanonStringEncoding::CompactUtf16)
        );
        let result_dir_is_latin1_to_utf16 = result_callee_is_latin1
            && matches!(
                site.requirements.caller_encoding,
                Some(crate::parser::CanonStringEncoding::Utf16)
            );
        let result_dir_is_latin1_to_utf8 = result_callee_is_latin1
            && matches!(
                site.requirements.caller_encoding,
                Some(crate::parser::CanonStringEncoding::Utf8)
            );
        let result_dir_is_utf8_to_latin1 = result_caller_is_latin1
            && matches!(
                site.requirements.callee_encoding,
                Some(crate::parser::CanonStringEncoding::Utf8)
            );
        let result_dir_is_utf16_to_latin1 = result_caller_is_latin1
            && matches!(
                site.requirements.callee_encoding,
                Some(crate::parser::CanonStringEncoding::Utf16)
            );
        let result_dir_is_implemented = result_dir_is_utf8_to_utf16
            || result_dir_is_utf16_to_utf8
            || result_dir_is_latin1_to_utf16
            || result_dir_is_latin1_to_utf8
            || result_dir_is_utf8_to_latin1
            || result_dir_is_utf16_to_latin1;
        // Every byte-granular RESULT must be a TOP-LEVEL byte-granular string
        // (directly `Bulk{1}` or a bare offset) AND the callee→caller direction
        // must be implemented — `emit_ptr_pair_result_writeback` only transcodes
        // a top-level string; a nested (`list<string>`) result's inner string is
        // still raw-copied by `emit_patch_nested_indirections`, so it stays
        // fail-loud, as does any latin1/CompactUtf16 result direction. When
        // there is NO byte-granular result this is trivially satisfied.
        let result_top_level_ok = !result_has_string
            || (result_dir_is_implemented
                && site
                    .requirements
                    .result_pointer_pair_offsets
                    .iter()
                    .enumerate()
                    .all(
                        |(i, _)| match site.requirements.result_copy_layouts.get(i) {
                            // Bare offset (no recorded layout) → emitter treats it as
                            // a top-level byte-granular string.
                            None => true,
                            // Bears a byte-granular buffer ⇒ must be a TOP-LEVEL one;
                            // a nested string stays raw-copied / fail-loud.
                            Some(cl) if Self::layout_bears_byte_granular_buffer(cl) => {
                                Self::layout_is_top_level_byte_granular(cl)
                            }
                            // Not a string (e.g. list<u32>): encoding-independent.
                            Some(_) => true,
                        },
                    ));

        // #272 inc 5a: a NESTED `list<string>` RESULT (one level of nesting) is
        // now ALLOWED — but ONLY in the callee=Utf8 → caller=Utf16 direction AND
        // ONLY when every nested byte-granular indirection is a `string` (not a
        // `list<u8>`). `emit_patch_nested_indirections` transcodes exactly those
        // inner strings and raw-copies everything else; a nested `list<u8>` in
        // this direction would be raw-copied (CORRECT — never transcoded), but
        // the *guard* must NOT allow that case through, because the allow-set
        // must equal the transcode-set: allowing a raw-copied `list<u8>` here
        // would not corrupt it (it is correctly raw-copied), yet a MIXED
        // `list<{ string, list<u8> }>` would have its string inner transcoded
        // and its list<u8> inner raw-copied — which IS correct — but deeper /
        // record / other-direction nesting is out of inc-5a scope and stays
        // fail-loud. So we allow the nested case ONLY when ALL nested
        // indirections are strings (a pure `list<string>` shape), reading the
        // SAME `collect_indirections` string-ness signal the emitter consults.
        //
        // The WIT result types are walked via `collect_indirections`: for a
        // `list<T>` result the inner element `T` is descended; the result is
        // nested-string-allowed iff there is at least one nested indirection and
        // every one is `is_string == true`.
        let result_inner_all_strings = !site.requirements.result_wit_types.is_empty()
            && site.requirements.result_wit_types.iter().all(|ty| {
                let inner_indirections = match ty {
                    crate::parser::ComponentValType::List(elem)
                    | crate::parser::ComponentValType::FixedSizeList(elem, _) => {
                        collect_indirections(elem, 0)
                    }
                    // A non-list result has no inner-element indirections to walk
                    // for the nested case; the top-level path handles it.
                    _ => Vec::new(),
                };
                // Every inner indirection of THIS result must be transcodable for
                // the nested transcode to be safe. #286 5d: a leaf is transcodable
                // iff it is a `string` OR a `list<string>` (depth-2 — the emitter
                // recurses one level); a nested `list<u8>` or deeper-than-2 nesting
                // makes the whole result NOT nested-string-allowed (fail-loud).
                inner_indirections
                    .iter()
                    .all(indirection_transcodable_depth2)
            })
            // At least one result must actually carry a nested string for this
            // predicate to widen the allow-set (a pure `list<u32>` has no inner
            // indirections — `all` is vacuously true — but is already handled by
            // the top-level path and must not be mistaken for a nested string).
            && site.requirements.result_wit_types.iter().any(|ty| match ty {
                crate::parser::ComponentValType::List(elem)
                | crate::parser::ComponentValType::FixedSizeList(elem, _) => {
                    let inner = collect_indirections(elem, 0);
                    !inner.is_empty()
                        && inner.iter().all(indirection_transcodable_depth2)
                }
                _ => false,
            });
        // #272 inc 5b: the nested `list<string>` RESULT is now ALLOWED in ALL
        // SIX result directions (`result_dir_is_implemented`) — inc 5a shipped
        // only callee=Utf8 → caller=Utf16; inc 5b adds the other five
        // (utf16→utf8, the two latin1-SOURCE and the two dest-latin1
        // directions). `emit_patch_nested_indirections` transcodes the inner
        // strings for exactly these six directions, so the allow-set ≡ the
        // emitter's nested transcode triggers. A nested `list<u8>`
        // (is_string == false) and nested PARAMS remain fail-loud.
        let result_nested_string_ok = result_dir_is_implemented && result_inner_all_strings;

        let result_ok = result_top_level_ok || result_nested_string_ok;
        // #600: the decision is made PER PARAM, never across the collection.
        // The predicate this replaces asked "does every param's element type
        // yield only transcodable indirections" (`.all()`, vacuously true for
        // a list whose element type `collect_indirections` cannot see into)
        // and "does some param carry a nested string" (`.any()`). One
        // `list<string>` param then vouched for every other list param, and
        // `emit_param_nested_indirections` shallow-copied the others:
        // `f(a: list<string>, b: list<record { s: string, n: u32 }>)` fused
        // and handed the callee b's strings at the caller's addresses in the
        // caller's encoding (issue600-list-string-and-list-record).
        //
        // [`Self::param_pair_copy_gap`] reads each pair's copy layout, which
        // the resolver built from fully resolved types, against what the
        // emitter will find in that pair's WIT type. A top-level string is
        // transcoded in the six implemented directions (#272 inc 1/2/4a/4b);
        // a list is allowed only when the emitter reaches every pointer its
        // elements hold (#272 inc 5c, #286 5d).
        let every_param_pair_is_copied = site
            .requirements
            .pointer_pair_positions
            .iter()
            .enumerate()
            .all(|(i, _)| {
                Self::param_pair_copy_gap(
                    site.requirements.param_copy_layouts.get(i),
                    site.requirements.param_wit_types.get(i),
                )
                .is_none()
            });

        // Params allowed iff every pair is one the copy step copies whole AND,
        // when a pair carries a string, the caller→callee direction is one of
        // the six implemented (utf8↔utf16 etc.).
        let param_ok =
            every_param_pair_is_copied && (!param_has_string || direction_is_implemented);

        if param_ok && result_ok {
            return Ok(());
        }

        Err(crate::Error::AdapterGeneration(format!(
            "async cross-encoding string transcoding is not yet supported \
             (caller {caller_enc:?} != callee {callee_enc:?}); only a \
             top-level string param (all 6 directions — UTF-8 ↔ UTF-16 #272 inc \
             1/2, latin1+utf16 ↔ UTF-16/UTF-8 #272 inc 4a/4b) or a top-level \
             string result (all 6 directions — UTF-8 ↔ UTF-16 #272 inc 3, \
             latin1+utf16 ↔ UTF-16/UTF-8 #272 inc 4c) is implemented — a \
             verbatim copy of any other case (a NESTED list<string> param or \
             result) would silently mis-transcode — see #272"
        )))
    }

    /// Is this copy layout a TOP-LEVEL byte-granular `(ptr, len)` buffer — i.e.
    /// a direct `Bulk{1}` — as opposed to a NESTED byte-granular buffer reached
    /// through an `Elements`' `inner_pointers` (e.g. the inner string of a
    /// `list<string>`)? The #272 inc-1 transcode only rewrites the top-level
    /// param `(ptr, len)`; a nested inner string is still raw-copied by
    /// `emit_patch_nested_indirections`, so the guard must keep failing loud on
    /// it. An `Elements{element_size: 1}` is itself a top-level byte buffer
    /// (a `list<u8>` lowering shape) but is encoding-independent; it never
    /// reaches this check because `transcode_utf8_to_utf16` only fires for the
    /// `Bulk` byte_mult==1 string shape. Treated conservatively as NOT
    /// top-level-string so it cannot widen the allow-through.
    fn layout_is_top_level_byte_granular(cl: &crate::resolver::CopyLayout) -> bool {
        matches!(
            cl,
            crate::resolver::CopyLayout::Bulk {
                byte_multiplier: 1,
                ..
            }
        )
    }

    /// Recursively: does this copy layout carry a byte-granular `(ptr, len)`
    /// buffer at ANY nesting depth — the conservative proxy for "a string the
    /// async emitter would raw-copy without transcoding"? `Bulk{1}` /
    /// `Elements{element_size: 1}` are byte-granular; an `Elements` is also a
    /// carrier if any of its `inner_pointers` is (e.g. `list<string>`, whose
    /// top-level `Elements{element_size: 8}` holds a `Bulk{1}` inner string).
    /// This must match the depth of `emit_patch_nested_indirections`, which
    /// copies inner buffers — otherwise a nested cross-encoding string
    /// under-trips the guard and silently mis-transcodes (LS-F-27).
    fn layout_bears_byte_granular_buffer(cl: &crate::resolver::CopyLayout) -> bool {
        match cl {
            crate::resolver::CopyLayout::Bulk {
                byte_multiplier, ..
            } => *byte_multiplier == 1,
            crate::resolver::CopyLayout::Elements {
                element_size,
                inner_pointers,
                ..
            } => {
                *element_size == 1
                    || inner_pointers
                        .iter()
                        .any(|ip| Self::layout_bears_byte_granular_buffer(&ip.copy_layout))
            }
        }
    }

    /// #600: what [`Self::emit_param_copy_step`] would leave uncopied in ONE
    /// `(ptr, len)` param, as a reason to refuse, or `None` when it copies
    /// the pair whole.
    ///
    /// `layout` is the pair's copy layout. The resolver builds it from fully
    /// resolved types, so its `inner_pointers` name every pointer a list
    /// element holds, also behind a named record, a tuple, an inner list or
    /// an option. `ty` is the pair's WIT type as the copy step sees it:
    /// [`emit_param_nested_indirections`] finds inner pointers with
    /// [`collect_indirections`], which does not follow a `Type(idx)`
    /// reference and skips option, result and variant payloads. Where the two
    /// disagree the emitter copies the element array and leaves a pointer
    /// into the caller's memory, in the caller's encoding.
    ///
    /// A pair with no layout is read as a top-level string by the emitter
    /// and is not a gap here.
    fn param_pair_copy_gap(
        layout: Option<&crate::resolver::CopyLayout>,
        ty: Option<&crate::parser::ComponentValType>,
    ) -> Option<&'static str> {
        use crate::parser::ComponentValType as CVT;
        use crate::resolver::CopyLayout;
        let Some(CopyLayout::Elements {
            element_size,
            inner_pointers,
            ..
        }) = layout
        else {
            // A bare pair or a `Bulk`: one buffer, no pointers inside it.
            return None;
        };
        if inner_pointers.is_empty() {
            // The async guard has always refused a one-byte `Elements` next
            // to a cross-encoding string (it cannot tell it from text).
            return (*element_size == 1).then_some("a list parameter has one-byte elements");
        }
        let Some(CVT::List(elem) | CVT::FixedSizeList(elem, _)) = ty else {
            return Some("the element type of a list parameter is unknown");
        };
        if !Self::nested_copy_reaches_every_pointer(layout.unwrap(), elem, 0) {
            return Some(
                "a list parameter's elements hold a string or list that the copy step does \
                 not reach (inside a named record, a tuple, an option, result or variant, or \
                 a nested list)",
            );
        }
        // Allow-set = transcode-set (#272 inc 5c, #286 5d): every pointer in an
        // element must be a string or a list of strings. An inner `list<u8>`
        // or `list<u32>` stays refused, as it was before this was per param.
        if !collect_indirections(elem, 0)
            .iter()
            .all(indirection_transcodable_depth2)
        {
            return Some("a list parameter's elements hold a list that is not a list of strings");
        }
        None
    }

    /// Does [`emit_param_nested_indirections`], walking elements of type
    /// `elem`, copy every pointer that `layout` says such an element holds?
    ///
    /// It copies the pointers [`collect_indirections`] returns: a string
    /// (transcoded), a list whose elements hold no pointers (copied), and one
    /// level down a list whose elements hold only strings. `depth` is 0 for
    /// the elements of a top-level list param and 1 for the elements of a
    /// list inside them, where the emitter no longer recurses.
    fn nested_copy_reaches_every_pointer(
        layout: &crate::resolver::CopyLayout,
        elem: &crate::parser::ComponentValType,
        depth: u32,
    ) -> bool {
        let found = collect_indirections(elem, 0);
        let inner_pointers = match layout {
            // No pointers inside the buffer, whatever the type says.
            crate::resolver::CopyLayout::Bulk { .. } => return true,
            crate::resolver::CopyLayout::Elements { inner_pointers, .. } => inner_pointers,
        };
        if found.len() != inner_pointers.len() {
            return false;
        }
        let mut by_offset: Vec<&crate::resolver::InnerPointer> = inner_pointers.iter().collect();
        by_offset.sort_by_key(|ip| ip.byte_offset);
        found.iter().zip(by_offset).all(|(ind, ip)| {
            // A guarded pointer sits behind a discriminant the emitter never
            // reads.
            if !ip.guards.is_empty() || ip.byte_offset != ind.offset {
                return false;
            }
            match &ind.kind {
                IndirectionKind::String => {
                    matches!(ip.copy_layout, crate::resolver::CopyLayout::Bulk { .. })
                }
                IndirectionKind::List { elem: inner } => {
                    let sub = collect_indirections(inner, 0);
                    (sub.is_empty() || (depth == 0 && sub.iter().all(|s| s.is_string())))
                        && Self::nested_copy_reaches_every_pointer(
                            &ip.copy_layout,
                            inner,
                            depth + 1,
                        )
                }
            }
        })
    }
}

impl AdapterGenerator for FactStyleGenerator {
    fn generate(
        &self,
        merged: &MergedModule,
        graph: &DependencyGraph,
    ) -> Result<Vec<AdapterFunction>> {
        let (resource_rep_imports, resource_new_imports) = build_resource_import_maps(merged);
        let mut adapters = Vec::new();

        for (idx, site) in graph.adapter_sites.iter().enumerate() {
            if site.is_async_lift {
                // #272 / H-4.4 LS-F-27: the async emitters (`emit_param_copy_step`
                // / `emit_ptr_pair_result_writeback`) copy string/(ptr,len)
                // buffers via `memory.copy` with no transcoding. The sync
                // dispatch routes cross-encoding string calls to
                // `generate_transcoding_adapter`; the async branch never did.
                // A cross-memory async-lift call passing/returning a string in
                // one encoding while the other side expects a different
                // encoding would therefore raw-copy the bytes and silently
                // mis-transcode (the H-4.4 defect #253/#271 closed for sync).
                // Full async transcoding is the tracked #272 capability; until
                // then we FAIL LOUD rather than emit a silently-corrupting copy.
                Self::guard_async_cross_encoding_strings(site)?;
                // #582: the async copy step and writeback now deflate a
                // latin1+utf16 string, but no async oracle covers that yet, so
                // refuse until one does rather than claim it.
                if is_compact_utf16_both_sides_with_strings(site) {
                    return Err(crate::Error::AdapterGeneration(format!(
                        "#582: the async call to '{}' ({}) passes strings between two \
                         latin1+utf16 components in different memories; meld does not yet \
                         verify the required deflation on the async path.",
                        site.export_name, site.import_module
                    )));
                }
                let adapter = if self.has_callback_export(site, merged) {
                    self.generate_async_callback_adapter(site, merged)?
                } else {
                    self.generate_async_stackful_adapter(site, merged)?
                };
                adapters.push(adapter);
                continue;
            }
            let adapter = self.generate_adapter(
                site,
                merged,
                idx,
                &resource_rep_imports,
                &resource_new_imports,
            )?;
            adapters.push(adapter);
        }

        Ok(adapters)
    }
}

impl AdapterOptions {
    /// Check if this call site needs string transcoding
    pub fn needs_transcoding(&self) -> bool {
        self.caller_string_encoding != self.callee_string_encoding
    }

    /// Check if this call site crosses memory boundaries
    pub fn crosses_memory(&self) -> bool {
        self.caller_memory != self.callee_memory
    }
}

#[cfg(test)]
mod tests {
    /// #599: the result-area check traps on an invalid char, an out-of-range
    /// case index, and an invalid payload of the selected case, and passes a
    /// valid area and an invalid payload of an unselected case.
    // rivet: verifies SR-130
    // rivet: verifies SWV-144
    #[test]
    fn result_area_check_traps_exactly_on_invalid_loaded_values() {
        use crate::parser::MemCheck;
        use wasm_encoder::{
            CodeSection, ExportKind, ExportSection, Function, FunctionSection, Instruction,
            MemorySection, MemoryType, Module, TypeSection, ValType,
        };
        // func 0: callee, returns the area pointer 16. func 1: the adapter.
        let mut callee = Function::new([]);
        callee.instruction(&Instruction::I32Const(16));
        callee.instruction(&Instruction::End);
        let mut adapter = Function::new([(1, ValType::I64)]);
        adapter.instruction(&Instruction::Call(0));
        adapter.instruction(&Instruction::End);
        // (char, option<char>) at 16: char at +0, case byte at +4, payload at +8.
        let checks = vec![
            MemCheck::Char { offset: 0 },
            MemCheck::Case {
                offset: 4,
                size: 1,
                count: 2,
                payloads: vec![(1, vec![MemCheck::Char { offset: 8 }])],
            },
        ];
        let adapter = super::splice_call_checks(
            adapter,
            0,
            &[],
            0,
            &[],
            &checks,
            &[],
            0,
            true,
            super::StringEncoding::Utf8,
            super::StringEncoding::Utf8,
        )
        .unwrap();
        let mut m = Module::new();
        let mut ty = TypeSection::new();
        ty.ty().function([], [ValType::I32]);
        let mut fs = FunctionSection::new();
        fs.function(0);
        fs.function(0);
        let mut mem = MemorySection::new();
        mem.memory(MemoryType {
            minimum: 1,
            maximum: None,
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
        let mut ex = ExportSection::new();
        ex.export("f", ExportKind::Func, 1);
        ex.export("mem", ExportKind::Memory, 0);
        let mut code = CodeSection::new();
        code.function(&callee);
        code.function(&adapter);
        m.section(&ty)
            .section(&fs)
            .section(&mem)
            .section(&ex)
            .section(&code);
        let bytes = m.finish();
        wasmparser::Validator::new().validate_all(&bytes).unwrap();

        let engine = wasmtime::Engine::default();
        let module = wasmtime::Module::new(&engine, &bytes).unwrap();
        let run = |c: u32, case: u8, payload: u32| -> Option<i32> {
            let mut store = wasmtime::Store::new(&engine, ());
            let inst = wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
            let memory = inst.get_memory(&mut store, "mem").unwrap();
            memory.write(&mut store, 16, &c.to_le_bytes()).unwrap();
            memory.write(&mut store, 20, &[case]).unwrap();
            memory
                .write(&mut store, 24, &payload.to_le_bytes())
                .unwrap();
            let f = inst.get_typed_func::<(), i32>(&mut store, "f").unwrap();
            f.call(&mut store, ()).ok()
        };
        assert_eq!(run(0x41, 1, 0x42), Some(16), "valid area passes");
        assert_eq!(
            run(0x41, 0, 0xD800),
            Some(16),
            "an unselected payload is not checked"
        );
        assert_eq!(run(0xD800, 0, 0), None, "a surrogate char traps");
        assert_eq!(run(0x11_0000, 0, 0), None, "a char above 0x10FFFF traps");
        assert_eq!(run(0x41, 2, 0), None, "case index 2 of 2 traps");
        assert_eq!(
            run(0x41, 1, 0xDFFF),
            None,
            "the selected payload is checked"
        );
        // Fails closed when the body never calls the target.
        let mut no_call = Function::new([]);
        no_call.instruction(&Instruction::I32Const(0));
        no_call.instruction(&Instruction::End);
        assert!(
            super::splice_call_checks(
                no_call,
                0,
                &[],
                0,
                &[],
                &checks,
                &[],
                0,
                true,
                super::StringEncoding::Utf8,
                super::StringEncoding::Utf8,
            )
            .is_err()
        );
    }

    /// #599 step 2: the param checks run before the call on the callee's args:
    /// each element of a flat `list<char>`, and a params-area case index.
    // rivet: verifies SR-131
    // rivet: verifies SWV-145
    #[test]
    fn param_checks_loop_over_list_elements_and_the_params_area() {
        use crate::parser::{MemCheck, ParamCheck};
        use wasm_encoder::{
            CodeSection, ExportKind, ExportSection, Function, FunctionSection, Instruction,
            MemorySection, MemoryType, Module, TypeSection, ValType,
        };
        let build = |checks: Vec<ParamCheck>, nparams: u32| {
            let params: Vec<ValType> = (0..nparams).map(|_| ValType::I32).collect();
            // func 0: callee, returns 7. func 1: adapter forwarding its params.
            let mut callee = Function::new([]);
            callee.instruction(&Instruction::I32Const(7));
            callee.instruction(&Instruction::End);
            let mut adapter = Function::new([]);
            for i in 0..nparams {
                adapter.instruction(&Instruction::LocalGet(i));
            }
            adapter.instruction(&Instruction::Call(0));
            adapter.instruction(&Instruction::End);
            let adapter = super::splice_call_checks(
                adapter,
                nparams,
                &params,
                0,
                &checks,
                &[],
                &[],
                0,
                true,
                super::StringEncoding::Utf8,
                super::StringEncoding::Utf8,
            )
            .unwrap();
            let mut m = Module::new();
            let mut ty = TypeSection::new();
            ty.ty().function(params.clone(), [ValType::I32]);
            let mut fs = FunctionSection::new();
            fs.function(0);
            fs.function(0);
            let mut mem = MemorySection::new();
            mem.memory(MemoryType {
                minimum: 1,
                maximum: None,
                memory64: false,
                shared: false,
                page_size_log2: None,
            });
            let mut ex = ExportSection::new();
            ex.export("f", ExportKind::Func, 1);
            ex.export("mem", ExportKind::Memory, 0);
            let mut code = CodeSection::new();
            code.function(&callee);
            code.function(&adapter);
            m.section(&ty)
                .section(&fs)
                .section(&mem)
                .section(&ex)
                .section(&code);
            let bytes = m.finish();
            wasmparser::Validator::new().validate_all(&bytes).unwrap();
            bytes
        };
        let engine = wasmtime::Engine::default();
        let call = |bytes: &[u8], mem: &[(usize, u32)], args: &[i32]| -> Option<i32> {
            let module = wasmtime::Module::new(&engine, bytes).unwrap();
            let mut store = wasmtime::Store::new(&engine, ());
            let inst = wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
            let memory = inst.get_memory(&mut store, "mem").unwrap();
            for &(at, v) in mem {
                memory.write(&mut store, at, &v.to_le_bytes()).unwrap();
            }
            let f = inst.get_func(&mut store, "f").unwrap();
            let args: Vec<wasmtime::Val> = args.iter().map(|&a| wasmtime::Val::I32(a)).collect();
            let mut out = [wasmtime::Val::I32(0)];
            f.call(&mut store, &args, &mut out)
                .ok()
                .map(|_| out[0].unwrap_i32())
        };
        // list<char> at flat slots (0, 1): three chars at 64.
        let list = build(
            vec![ParamCheck::FlatList {
                ptr_slot: 0,
                elem_size: 4,
                elem: vec![MemCheck::Char { offset: 0 }],
            }],
            2,
        );
        let chars = |c: u32| vec![(64, 0x41), (68, c), (72, 0x43)];
        assert_eq!(
            call(&list, &chars(0x42), &[64, 3]),
            Some(7),
            "valid list passes"
        );
        assert_eq!(
            call(&list, &chars(0xD800), &[64, 3]),
            None,
            "a surrogate element traps"
        );
        assert_eq!(
            call(&list, &chars(0xD800), &[64, 1]),
            Some(7),
            "elements past len are not read"
        );
        assert_eq!(call(&list, &[], &[64, 0]), Some(7), "an empty list passes");
        // params area: a 3-case enum's index at byte 4 of the area at 128.
        let area = build(
            vec![ParamCheck::Area(vec![MemCheck::Case {
                offset: 4,
                size: 1,
                count: 3,
                payloads: vec![],
            }])],
            1,
        );
        assert_eq!(
            call(&area, &[(132, 2)], &[128]),
            Some(7),
            "case 2 of 3 passes"
        );
        assert_eq!(call(&area, &[(132, 3)], &[128]), None, "case 3 of 3 traps");
    }

    /// #599 step 3: a list or string `(ptr, len)` traps when `ptr` is
    /// misaligned or `ptr + bytes` passes the end of the caller's memory,
    /// computed without wrapping; the exact end of memory is in bounds.
    // rivet: verifies SR-132
    // rivet: verifies SWV-146
    #[test]
    fn pointer_checks_trap_on_misalignment_and_out_of_bounds() {
        use crate::parser::FlatParamLift as L;
        use wasm_encoder::{
            CodeSection, ExportKind, ExportSection, Function, FunctionSection, Instruction,
            MemorySection, MemoryType, Module, TypeSection, ValType,
        };
        let build = |lift: L, enc: super::StringEncoding| {
            let mut f = Function::new([]);
            f.instruction(&Instruction::I32Const(7));
            f.instruction(&Instruction::End);
            let body = super::prepend_flat_param_lifts(f, 2, &[(0, lift)], 0, enc).unwrap();
            let mut m = Module::new();
            let mut ty = TypeSection::new();
            ty.ty()
                .function([ValType::I32, ValType::I32], [ValType::I32]);
            let mut fs = FunctionSection::new();
            fs.function(0);
            let mut mem = MemorySection::new();
            mem.memory(MemoryType {
                minimum: 1,
                maximum: None,
                memory64: false,
                shared: false,
                page_size_log2: None,
            });
            let mut ex = ExportSection::new();
            ex.export("f", ExportKind::Func, 0);
            let mut code = CodeSection::new();
            code.function(&body);
            m.section(&ty)
                .section(&fs)
                .section(&mem)
                .section(&ex)
                .section(&code);
            let bytes = m.finish();
            wasmparser::Validator::new().validate_all(&bytes).unwrap();
            bytes
        };
        let engine = wasmtime::Engine::default();
        let ok = |bytes: &[u8], ptr: u32, len: u32| -> bool {
            let module = wasmtime::Module::new(&engine, bytes).unwrap();
            let mut store = wasmtime::Store::new(&engine, ());
            let inst = wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
            let f = inst
                .get_typed_func::<(u32, u32), i32>(&mut store, "f")
                .unwrap();
            f.call(&mut store, (ptr, len)).is_ok()
        };
        // list<u32>: align 4, 4 bytes per element; memory is 65536 bytes.
        let list = build(L::List { align: 4, size: 4 }, super::StringEncoding::Utf8);
        assert!(ok(&list, 64, 3), "aligned and in bounds");
        assert!(
            ok(&list, 65536 - 8, 2),
            "ending exactly at the end of memory"
        );
        assert!(!ok(&list, 66, 1), "misaligned pointer traps");
        assert!(!ok(&list, 65536 - 8, 3), "one element past the end traps");
        assert!(
            !ok(&list, 64, 0x4000_0000),
            "len * 4 wrapping 2^32 still traps"
        );
        // utf16 string: align 2, 2 bytes per unit.
        let s16 = build(L::String, super::StringEncoding::Utf16);
        assert!(ok(&s16, 64, 10));
        assert!(!ok(&s16, 65, 1), "odd utf16 pointer traps");
        assert!(!ok(&s16, 65536 - 2, 2), "utf16 units past the end trap");
        // latin1+utf16: tag bit set means 2 bytes per unit.
        let s1 = build(L::String, super::StringEncoding::Latin1);
        assert!(ok(&s1, 65536 - 4, 4), "latin1 (untagged) 4 bytes fit");
        assert!(
            !ok(&s1, 65536 - 4, 0x8000_0004),
            "tagged utf16 needs 8 bytes and traps"
        );
        // utf8: align 1.
        let s8 = build(L::String, super::StringEncoding::Utf8);
        assert!(ok(&s8, 65535, 1));
        assert!(!ok(&s8, 65535, 2));
    }

    /// #599 step 4: under multi-memory, a bool byte is rewritten to 0/1 and a
    /// flags word loses undeclared bits; under --memory shared nothing is
    /// written and such a value traps instead.
    // rivet: verifies SR-133
    // rivet: verifies SWV-147
    #[test]
    fn memory_normalisation_writes_under_multi_and_traps_under_shared() {
        use crate::parser::MemCheck;
        use wasm_encoder::{
            CodeSection, ExportKind, ExportSection, Function, FunctionSection, Instruction,
            MemorySection, MemoryType, Module, TypeSection, ValType,
        };
        let checks = vec![
            MemCheck::Bool { offset: 0 },
            MemCheck::FlagsMask {
                offset: 2,
                size: 2,
                mask: 0x1FF,
            },
        ];
        let build = |crosses_memory: bool| {
            let mut adapter = Function::new([]);
            adapter.instruction(&Instruction::Call(0));
            adapter.instruction(&Instruction::End);
            let body = super::splice_call_checks(
                adapter,
                0,
                &[],
                0,
                &[],
                &checks,
                &[],
                0,
                crosses_memory,
                super::StringEncoding::Utf8,
                super::StringEncoding::Utf8,
            )
            .unwrap();
            let mut callee = Function::new([]);
            callee.instruction(&Instruction::I32Const(16));
            callee.instruction(&Instruction::End);
            let mut m = Module::new();
            let mut ty = TypeSection::new();
            ty.ty().function([], [ValType::I32]);
            let mut fs = FunctionSection::new();
            fs.function(0);
            fs.function(0);
            let mut mem = MemorySection::new();
            mem.memory(MemoryType {
                minimum: 1,
                maximum: None,
                memory64: false,
                shared: false,
                page_size_log2: None,
            });
            let mut ex = ExportSection::new();
            ex.export("f", ExportKind::Func, 1);
            ex.export("mem", ExportKind::Memory, 0);
            let mut code = CodeSection::new();
            code.function(&callee);
            code.function(&body);
            m.section(&ty)
                .section(&fs)
                .section(&mem)
                .section(&ex)
                .section(&code);
            let bytes = m.finish();
            wasmparser::Validator::new().validate_all(&bytes).unwrap();
            bytes
        };
        let engine = wasmtime::Engine::default();
        let run = |bytes: &[u8], b: u8, flags: u16| -> Option<(u8, u16)> {
            let module = wasmtime::Module::new(&engine, bytes).unwrap();
            let mut store = wasmtime::Store::new(&engine, ());
            let inst = wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
            let memory = inst.get_memory(&mut store, "mem").unwrap();
            memory.write(&mut store, 16, &[b]).unwrap();
            memory.write(&mut store, 18, &flags.to_le_bytes()).unwrap();
            let f = inst.get_typed_func::<(), i32>(&mut store, "f").unwrap();
            f.call(&mut store, ()).ok()?;
            let mut out = [0u8; 4];
            memory.read(&store, 16, &mut out).unwrap();
            Some((out[0], u16::from_le_bytes([out[2], out[3]])))
        };
        // Multi-memory: normalise in place.
        let m = build(true);
        assert_eq!(
            run(&m, 0, 0x0105),
            Some((0, 0x0105)),
            "valid values are unchanged"
        );
        assert_eq!(run(&m, 1, 0x01FF), Some((1, 0x01FF)));
        assert_eq!(
            run(&m, 2, 0xFF05),
            Some((1, 0x0105)),
            "bool 2 becomes 1, undeclared bits drop"
        );
        assert_eq!(run(&m, 0xFF, 0xFE00), Some((1, 0x0000)));
        // --memory shared: never write; trap on a value that needs normalising.
        let s = build(false);
        assert_eq!(
            run(&s, 1, 0x01FF),
            Some((1, 0x01FF)),
            "valid values pass untouched"
        );
        assert_eq!(run(&s, 2, 0x0105), None, "bool 2 traps");
        assert_eq!(run(&s, 0, 0x0305), None, "an undeclared flag bit traps");
    }

    /// #586: the spliced check traps exactly on non-scalar-value `char`s, and
    /// leaves the original body (its locals and instructions) intact.
    // rivet: verifies SR-121
    // rivet: verifies SWV-135
    #[test]
    fn char_param_check_traps_exactly_on_invalid_chars() {
        use wasm_encoder::{
            CodeSection, ExportKind, ExportSection, Function, FunctionSection, Instruction, Module,
            TypeSection, ValType,
        };
        // Original body: one i64 local, returns param 1 + 7 (so the splice
        // must keep both the locals and the instructions after it).
        let mut f = Function::new([(1, ValType::I64)]);
        f.instruction(&Instruction::LocalGet(1));
        f.instruction(&Instruction::I32Const(7));
        f.instruction(&Instruction::I32Add);
        f.instruction(&Instruction::End);
        let body = super::prepend_flat_param_lifts(
            f,
            2,
            &[(0, crate::parser::FlatParamLift::Char)],
            0,
            super::StringEncoding::Utf8,
        )
        .unwrap();
        let mut m = Module::new();
        let mut ty = TypeSection::new();
        ty.ty()
            .function([ValType::I32, ValType::I32], [ValType::I32]);
        let mut fs = FunctionSection::new();
        fs.function(0);
        let mut ex = ExportSection::new();
        ex.export("f", ExportKind::Func, 0);
        let mut code = CodeSection::new();
        code.function(&body);
        m.section(&ty).section(&fs).section(&ex).section(&code);
        let bytes = m.finish();
        wasmparser::Validator::new().validate_all(&bytes).unwrap();

        let engine = wasmtime::Engine::default();
        let module = wasmtime::Module::new(&engine, &bytes).unwrap();
        let mut store = wasmtime::Store::new(&engine, ());
        let inst = wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
        let run = inst
            .get_typed_func::<(u32, i32), i32>(&mut store, "f")
            .unwrap();
        for (c, ok) in [
            (0u32, true),
            (0xD7FF, true),
            (0xD800, false),
            (0xDBFF, false),
            (0xDC00, false),
            (0xDFFF, false),
            (0xE000, true),
            (0x10_FFFF, true),
            (0x11_0000, false),
            (u32::MAX, false),
        ] {
            let r = run.call(&mut store, (c, 35));
            if ok {
                assert_eq!(r.unwrap(), 42, "{c:#x} is a scalar value and must pass");
            } else {
                assert!(r.is_err(), "{c:#x} is not a scalar value and must trap");
            }
        }
    }

    use super::*;

    /// Memory index of a decoded linear-memory `memarg` (wasmparser 0.263
    /// replaced `MemArg::memory` with a `target` that can also name a GC array).
    fn test_memarg_memory(memarg: &wasmparser::MemArg) -> u32 {
        match memarg.target {
            wasmparser::MemArgTarget::Memory(m) => m,
            other => panic!("expected a linear-memory memarg, got {other:?}"),
        }
    }

    #[test]
    fn test_adapter_options_default() {
        let options = AdapterOptions::default();
        assert_eq!(options.caller_string_encoding, StringEncoding::Utf8);
        assert_eq!(options.callee_string_encoding, StringEncoding::Utf8);
        assert!(!options.needs_transcoding());
    }

    /// #286 5d-pre — the type-carrying [`Indirection`] descriptor must
    /// distinguish a nested `list<string>` from a nested `list<u8>` by the
    /// element WIT type it CARRIES, where the former flat
    /// `(offset, sub_elem_size, is_string)` tuple discarded it. This is the
    /// prerequisite for depth-N recursion (5d): the emitter can only recurse
    /// into an inner pointer-bearing list if the descriptor told it the list's
    /// element type.
    ///
    /// CRITICAL 5d-pre invariant (NO behaviour change): both `list<list<string>>`
    /// and `list<list<u8>>` still collect to a single `List { .. }` leaf with
    /// `is_string() == false`, so the guard's `.all(is_string)` allow-predicate
    /// still REJECTS them and they stay fail-loud — exactly as before. 5d-pre
    /// only adds the carried `elem`; it does not widen the allow-set.
    #[test]
    fn collect_indirections_carries_nested_list_element_type_5d_pre() {
        use crate::parser::{ComponentValType as CVT, PrimitiveValType as P};

        // Depth-1, transcodable: outer `list<string>` ⇒ element `string`.
        let string_leaves = collect_indirections(&CVT::String, 0);
        assert_eq!(string_leaves.len(), 1, "string ⇒ one leaf");
        assert!(
            string_leaves[0].is_string(),
            "a `string` leaf is transcode-eligible"
        );
        assert_eq!(string_leaves[0].sub_elem_size, 1, "string is byte-granular");

        // Depth-1, NOT a buffer indirection: outer `list<u8>` ⇒ element `u8`
        // (a primitive) ⇒ no inner indirection at all (top-level bulk copy
        // handles it). Unchanged from the tuple form.
        let u8_elem = collect_indirections(&CVT::Primitive(P::U8), 0);
        assert!(
            u8_elem.is_empty(),
            "a primitive `u8` element has no (ptr,len) indirection"
        );

        // Depth-2: outer `list<list<string>>` ⇒ element `list<string>`.
        let nested_string = collect_indirections(&CVT::List(Box::new(CVT::String)), 0);
        assert_eq!(nested_string.len(), 1, "list<string> ⇒ one List leaf");
        assert!(
            !nested_string[0].is_string(),
            "5d-pre invariant: a nested list leaf is NOT a string ⇒ guard still \
             rejects list<list<string>> ⇒ fail-loud preserved"
        );
        assert_eq!(
            nested_string[0].sub_elem_size, 8,
            "a `string` sub-element is an 8-byte (ptr,len) pair"
        );
        // The carried element type — the 5d seam — must be `string`.
        match &nested_string[0].kind {
            IndirectionKind::List { elem } => assert!(
                matches!(**elem, CVT::String),
                "list<string> leaf must carry elem = String for 5d recursion"
            ),
            IndirectionKind::String => panic!("list<string> leaf must be a List, not a String"),
        }

        // Depth-2: outer `list<list<u8>>` ⇒ element `list<u8>`.
        let nested_u8 = collect_indirections(
            &CVT::List(Box::new(CVT::List(Box::new(CVT::Primitive(P::U8))))),
            0,
        );
        // NB: called on the *element* `list<u8>` ⇒ one List leaf (the inner
        // `list<u8>`); `collect_indirections` does not pre-expand nested lists.
        let nested_u8_elem = collect_indirections(&CVT::List(Box::new(CVT::Primitive(P::U8))), 0);
        assert_eq!(nested_u8_elem.len(), 1, "list<u8> ⇒ one List leaf");
        assert!(
            !nested_u8_elem[0].is_string(),
            "5d-pre invariant: list<u8> leaf is NOT a string ⇒ guard rejects \
             list<list<u8>> ⇒ stays fail-loud AND is never transcoded"
        );
        // The carried element type distinguishes it from the list<string> leaf:
        // THIS is what the flat tuple could not express.
        match &nested_u8_elem[0].kind {
            IndirectionKind::List { elem } => assert!(
                matches!(**elem, CVT::Primitive(P::U8)),
                "list<u8> leaf must carry elem = u8 — distinct from the \
                 list<string> leaf's elem = String"
            ),
            IndirectionKind::String => panic!("list<u8> leaf must be a List, not a String"),
        }
        // Sanity: the depth-2 outer call yields the same single List leaf
        // (one level; no pre-expansion).
        assert_eq!(nested_u8.len(), 1);
    }

    /// LS-P-19 — `emit_utf8_to_utf16_transcode` must TRAP on truncated
    /// multi-byte UTF-8 sequences instead of reading past the end of the
    /// input buffer.
    ///
    /// The mirror of LS-P-16 on the UTF-8→UTF-16 direction. Each multi-byte
    /// branch (2-byte, 3-byte, 4-byte) reads continuation bytes at
    /// `src_idx + 1`, `+2`, `+3`; without a bounds guard a string ending on
    /// a truncated lead byte would load 1–3 bytes of attacker-adjacent
    /// caller memory. The guard now emits `unreachable`: the Canonical ABI's
    /// `load_string_from_range` does `memory[ptr:ptr+byte_length]
    /// .decode(encoding)` with `except UnicodeError: trap()`, and wasmtime
    /// traps on such input (#598 / SR-134). U+FFFD substitution is NOT
    /// spec-conformant.
    ///
    /// Pinned structurally: the LS-P-19 trap marker must appear at all three
    /// branches AND no `I32Const(0xFFFD)` may be emitted outside test code.
    #[test]
    fn ls_p_19_utf8_to_utf16_continuation_byte_traps() {
        const SRC: &str = include_str!("fact.rs");
        let non_test = SRC.split("\n#[cfg(test)]\nmod ").next().unwrap();
        let marker = "LS-P-19: trap when the";
        let marker_count = non_test.matches(marker).count();
        assert!(
            marker_count >= 3,
            "fact.rs must retain LS-P-19 trap markers for all three \
             multi-byte branches (2-byte, 3-byte, 4-byte) in \
             emit_utf8_to_utf16_transcode; found {marker_count}",
        );
        let fffd_count = non_test.matches("I32Const(0xFFFD)").count();
        assert_eq!(
            fffd_count, 0,
            "U+FFFD substitution contradicts `load_string_from_range` \
             (`except UnicodeError: trap()`); found {fffd_count} \
             I32Const(0xFFFD) emissions outside test code",
        );
        assert!(
            non_test
                .matches("Invalid encoding traps, as `load_string_from_range` does")
                .count()
                >= 8,
            "every invalid-encoding site must emit the trap",
        );
    }

    /// LS-P-16 — `emit_utf16_to_utf8_transcode` must TRAP on a lone high
    /// surrogate at end-of-input rather than reading past the buffer or
    /// substituting U+FFFD.
    ///
    /// The surrogate-pair `If` arm reads a second `I32Load16U` at
    /// `mem16[ptr + (src_idx + 1) * 2]`; for an input whose last code unit
    /// is a high surrogate that is 2 bytes past the buffer, so the arm is
    /// gated on `src_idx + 1 >= input_len` and that path emits
    /// `unreachable`. The Canonical ABI's `load_string_from_range` does
    /// `.decode(encoding)` with `except UnicodeError: trap()`, and wasmtime
    /// traps on the unfused component (#598 / SR-134).
    ///
    /// Pinned structurally: after the LS-P-16 marker the bounds-failure path
    /// must emit `Instruction::Unreachable` and no `I32Const(0xFFFD)`.
    #[test]
    fn ls_p_16_utf16_lone_high_surrogate_traps() {
        const SRC: &str = include_str!("fact.rs");
        let non_test = SRC.split("\n#[cfg(test)]\nmod ").next().unwrap();
        let marker = "LS-P-16: trap when a lone high surrogate";
        let pos = non_test.find(marker).unwrap_or_else(|| {
            panic!(
                "fact.rs must retain the LS-P-16 marker `{marker}`; \
                 without the guard, the surrogate-pair If arm reads \
                 2 bytes past the UTF-16 input buffer when input ends on a \
                 lone high surrogate",
            )
        });
        let after = &non_test[pos..];
        let block = &after[..after.len().min(3000)];
        assert!(
            block.contains("Instruction::Unreachable"),
            "LS-P-16 bounds-failure path must emit Instruction::Unreachable",
        );
        assert!(
            !block.contains("I32Const(0xFFFD)"),
            "LS-P-16 path must not substitute U+FFFD",
        );
        // The trap path is gated on `src_idx + 1 >= input_len`.
        assert!(
            block.contains("I32GeU"),
            "LS-P-16 path must still gate on an I32GeU comparison against \
             input_len",
        );
    }

    /// LS-P-14 — the nested-list inner copy in `emit_patch_nested_indirections`
    /// must guard `len * sub_elem_size` against 32-bit overflow before
    /// computing `buf_len` for `cabi_realloc` + `memory.copy`.
    ///
    /// Before the fix, the inner copy path loaded the callee-supplied `len`
    /// from callee memory, multiplied by `sub_elem_size` with a bare
    /// `i32.mul` (wrapping mod 2³²), stored to `l_buf_len`, then used
    /// `l_buf_len` for the buffer allocation and `memory.copy`. A callee-
    /// controlled `len` near `u32::MAX / sub_elem_size` wrapped `buf_len`
    /// to a small value; the subsequent `old_ptr + buf_len > mem_bytes`
    /// bounds check used `i32.add` which also wrapped and was bypassed;
    /// the adapter then under-allocated and under-copied the inner list
    /// while the caller's bulk-copied outer `(ptr, len)` retained the
    /// original large `len` — silent truncation. Surfaced by the mythos-
    /// auto delta-pass on PR #179. Fix calls `emit_overflow_guard(body,
    /// l_buf_len, sub_elem_size as u32)` after loading `len` and before
    /// the multiplication.
    ///
    /// This test pins the contract by emitting the function via
    /// `emit_patch_nested_indirections` for an element type that has an
    /// inner `list<u32>` indirection (`sub_elem_size = 4`, non-trivial),
    /// extracts the encoded body bytes, and asserts they contain at least
    /// one `Unreachable` opcode (`0x00`) — the only place that opcode is
    /// emitted along this path is inside `emit_overflow_guard`.
    #[test]
    fn ls_p_14_nested_list_inner_copy_emits_overflow_guard() {
        use crate::parser::{ComponentValType, PrimitiveValType};
        use wasm_encoder::{Function, ValType};

        // Element type: `record { items: list<u32> }`. The record has one
        // inner pointer pair (the list) with sub_elem_size = element_size
        // of u32 = 4. That's the dangerous `len * 4` multiplication path.
        let elem_ty = ComponentValType::Record(vec![(
            "items".to_string(),
            ComponentValType::List(Box::new(ComponentValType::Primitive(PrimitiveValType::U32))),
        )]);

        // Function with enough locals to cover l_first_scratch..+5 plus a
        // few spare. Six i32 locals starting at index 0.
        let mut func = Function::new(vec![(12, ValType::I32)]);

        // The dst/src/len locals and the scratch base are all i32 indices
        // we just point at slots 0..11 — the function body only cares
        // about local references being in-range.
        emit_patch_nested_indirections(
            &mut func, &elem_ty, /* l_dst_ptr = */ 0, /* l_callee_src = */ 1,
            /* l_src_len = */ 2,
            /* elem_size = */ 8, // record { ptr:i32, len:i32 } = 8 bytes
            /* l_first_scratch = */ 3, /* realloc_func = */ 99,
            /* caller_memory = */ 0, /* callee_memory = */ 1,
            /* callee_compact_utf16 = */ false,
            // No encodings ⇒ inner `list<u32>` stays raw-copied (no transcode).
            /* caller_encoding = */
            None, /* callee_encoding = */ None,
            // Transcode block is never entered here; any in-range base is fine.
            /* l_transcode_base = */
            9,
        );

        // wasm_encoder::Function has no public bytes() accessor on stable;
        // round-trip through a Module to get encoded bytes we can scan.
        func.instruction(&wasm_encoder::Instruction::End);
        let mut module = wasm_encoder::Module::new();
        let mut code_section = wasm_encoder::CodeSection::new();
        code_section.function(&func);
        module.section(&code_section);
        let body_bytes: Vec<u8> = module.finish();

        // Unreachable opcode is 0x00; it only appears in
        // emit_overflow_guard along this path. Without the fix, no
        // Unreachable is emitted by the inner copy and the buf_len
        // computation wraps silently.
        assert!(
            body_bytes.contains(&0x00),
            "emit_patch_nested_indirections must emit an Unreachable \
             (LS-P-14 overflow guard) for the inner len * sub_elem_size \
             multiplication; before the fix, no Unreachable was emitted \
             and a callee-controlled len could wrap buf_len silently",
        );
    }

    #[test]
    fn test_adapter_options_needs_transcoding() {
        let options = AdapterOptions {
            callee_string_encoding: StringEncoding::Utf16,
            ..Default::default()
        };
        assert!(options.needs_transcoding());
    }

    #[test]
    fn test_adapter_options_crosses_memory() {
        let mut options = AdapterOptions::default();
        assert!(!options.crosses_memory());

        options.callee_memory = 1;
        assert!(options.crosses_memory());
    }

    #[test]
    fn test_fact_generator_creation() {
        let config = AdapterConfig::default();
        let _generator = FactStyleGenerator::new(config);
    }

    // ---------------------------------------------------------------
    // SR-17: String transcoding correctness
    //
    // These tests verify the adapter's string encoding handling:
    //   - canon_to_string_encoding mapping
    //   - alignment_for_encoding values
    //   - needs_transcoding detection for all encoding pairs
    //   - Scratch local allocation for transcoding paths
    //
    // Currently supported transcoding paths:
    //   - UTF-8  <-> UTF-8  (no-op, direct call)
    //   - UTF-8   -> UTF-16 (emit_utf8_to_utf16_transcode)
    //   - UTF-16  -> UTF-8  (emit_utf16_to_utf8_transcode)
    //   - Latin-1 -> UTF-8  (emit_latin1_to_utf8_transcode)
    //
    // Edge cases NOT yet tested at runtime:
    //   - UTF-8  -> Latin-1 (falls through to direct call, no transcoding)
    //   - UTF-16 -> Latin-1 (falls through to direct call, no transcoding)
    //   - Latin-1 -> UTF-16 (falls through to direct call, no transcoding)
    //   - Latin-1 <-> Latin-1 (no-op, direct call)
    //   - Surrogate pair handling for non-BMP characters (U+10000+)
    //   - Overlong UTF-8 sequences (malformed input)
    //   - Lone surrogates in UTF-16 input
    //
    // For full SR-17 coverage, runtime tests with wasmtime are needed
    // to verify actual byte-level correctness of the transcoding loops.
    // See tests/adapter_safety.rs for the runtime harness pattern.
    // ---------------------------------------------------------------

    #[test]
    fn test_sr17_canon_to_string_encoding_utf8() {
        assert_eq!(
            canon_to_string_encoding(CanonStringEncoding::Utf8),
            StringEncoding::Utf8,
            "SR-17: CanonStringEncoding::Utf8 should map to StringEncoding::Utf8"
        );
    }

    #[test]
    fn test_sr17_canon_to_string_encoding_utf16() {
        assert_eq!(
            canon_to_string_encoding(CanonStringEncoding::Utf16),
            StringEncoding::Utf16,
            "SR-17: CanonStringEncoding::Utf16 should map to StringEncoding::Utf16"
        );
    }

    #[test]
    fn test_sr17_canon_to_string_encoding_compact_utf16() {
        // CompactUTF16 (latin1+utf16) is treated as Latin1 for adapter purposes.
        // The canonical ABI spec defines CompactUTF16 as an optimization where
        // strings that fit in Latin-1 use 1 byte/char, otherwise UTF-16.
        // The adapter treats it as Latin-1 because that's the worst-case element
        // size (1 byte), and the caller is responsible for the compact encoding.
        assert_eq!(
            canon_to_string_encoding(CanonStringEncoding::CompactUtf16),
            StringEncoding::Latin1,
            "SR-17: CompactUTF16 should map to Latin1 for adapter purposes"
        );
    }

    #[test]
    fn test_sr17_alignment_for_utf8() {
        assert_eq!(
            alignment_for_encoding(StringEncoding::Utf8),
            1,
            "SR-17: UTF-8 alignment should be 1 (byte-aligned)"
        );
    }

    #[test]
    fn test_sr17_alignment_for_utf16() {
        assert_eq!(
            alignment_for_encoding(StringEncoding::Utf16),
            2,
            "SR-17: UTF-16 alignment should be 2 (2-byte aligned for code units)"
        );
    }

    #[test]
    fn test_sr17_alignment_for_latin1() {
        // #253: `Latin1` is meld's model of the canonical-ABI `latin1+utf16`
        // encoding. Its string buffer may hold UTF-16 code units (the tag-set
        // representation), so the canonical ABI requires 2-byte alignment for
        // the string pointer — NOT 1. (A pure-Latin-1-only encoding would be 1,
        // but meld has no such encoding; Latin1 IS latin1+utf16.)
        assert_eq!(
            alignment_for_encoding(StringEncoding::Latin1),
            2,
            "#253: latin1+utf16 alignment should be 2 (buffer may hold UTF-16)"
        );
    }

    #[test]
    fn test_sr17_needs_transcoding_same_encoding() {
        // No transcoding needed when both sides use the same encoding
        let utf8_utf8 = AdapterOptions {
            caller_string_encoding: StringEncoding::Utf8,
            callee_string_encoding: StringEncoding::Utf8,
            ..Default::default()
        };
        assert!(
            !utf8_utf8.needs_transcoding(),
            "SR-17: UTF-8 to UTF-8 should not need transcoding"
        );

        let utf16_utf16 = AdapterOptions {
            caller_string_encoding: StringEncoding::Utf16,
            callee_string_encoding: StringEncoding::Utf16,
            ..Default::default()
        };
        assert!(
            !utf16_utf16.needs_transcoding(),
            "SR-17: UTF-16 to UTF-16 should not need transcoding"
        );

        let latin1_latin1 = AdapterOptions {
            caller_string_encoding: StringEncoding::Latin1,
            callee_string_encoding: StringEncoding::Latin1,
            ..Default::default()
        };
        assert!(
            !latin1_latin1.needs_transcoding(),
            "SR-17: Latin-1 to Latin-1 should not need transcoding"
        );
    }

    #[test]
    fn test_sr17_needs_transcoding_different_encodings() {
        // All cross-encoding pairs must require transcoding
        let pairs = [
            (StringEncoding::Utf8, StringEncoding::Utf16),
            (StringEncoding::Utf8, StringEncoding::Latin1),
            (StringEncoding::Utf16, StringEncoding::Utf8),
            (StringEncoding::Utf16, StringEncoding::Latin1),
            (StringEncoding::Latin1, StringEncoding::Utf8),
            (StringEncoding::Latin1, StringEncoding::Utf16),
        ];
        for (caller, callee) in &pairs {
            let options = AdapterOptions {
                caller_string_encoding: *caller,
                callee_string_encoding: *callee,
                ..Default::default()
            };
            assert!(
                options.needs_transcoding(),
                "SR-17: {:?} to {:?} should need transcoding",
                caller,
                callee
            );
        }
    }

    #[test]
    fn test_sr17_needs_transcoding_independent_of_memory() {
        // Transcoding depends on encoding, not memory indices.
        // Same encoding with different memories should NOT need transcoding.
        let options = AdapterOptions {
            caller_string_encoding: StringEncoding::Utf8,
            callee_string_encoding: StringEncoding::Utf8,
            caller_memory: 0,
            callee_memory: 1,
            ..Default::default()
        };
        assert!(
            !options.needs_transcoding(),
            "SR-17: same encoding across different memories should not need transcoding"
        );
        assert!(
            options.crosses_memory(),
            "SR-17: different memory indices should cross memory boundaries"
        );
    }

    #[test]
    fn test_sr17_needs_transcoding_and_crosses_memory() {
        // When both encoding differs AND memory differs, both flags should be true.
        let options = AdapterOptions {
            caller_string_encoding: StringEncoding::Utf8,
            callee_string_encoding: StringEncoding::Utf16,
            caller_memory: 0,
            callee_memory: 1,
            ..Default::default()
        };
        assert!(
            options.needs_transcoding(),
            "SR-17: UTF-8 to UTF-16 should need transcoding"
        );
        assert!(
            options.crosses_memory(),
            "SR-17: different memory indices should cross memory boundaries"
        );
    }

    // ---------------------------------------------------------------
    // LS-A-7: Transcoder overflow + null-check guards
    //
    // The three transcode emitters must emit, for every generated
    // adapter:
    //   (a) an I32GtU check on input_len against u32::MAX/K followed
    //       by an `if ... unreachable end` trap — prevents i32.mul
    //       wrapping to a small alloc_size.
    //   (b) an I32Eqz check on the cabi_realloc return followed by
    //       `if ... unreachable end` — prevents the transcode loop
    //       writing to callee memory offset 0 when OOM returns null.
    //
    // These byte-scan tests are the PoC referenced in loss-scenarios
    // LS-A-7. They fail on the unfixed emitter and pass once both
    // guards are present.
    // ---------------------------------------------------------------

    /// Return `true` iff the byte-encoded function body `body` contains the
    /// #621 conditional NULL guard `emit_checked_realloc` emits:
    /// `i32.eqz; <size expr>; i32.const 0; i32.ne; i32.and; if; unreachable;
    /// end`, i.e. a NULL realloc result traps only for a nonzero request.
    /// Opcodes: i32.eqz = 0x45, i32.const 0 = 0x41 0x00, i32.ne = 0x47,
    /// i32.and = 0x71, if (empty) = 0x04 0x40, unreachable = 0x00, end = 0x0B.
    /// The size expression between `i32.eqz` and the tail is at most 12 bytes.
    #[cfg(test)]
    fn body_has_conditional_null_guard(body: &[u8]) -> bool {
        const TAIL: [u8; 8] = [0x41, 0x00, 0x47, 0x71, 0x04, 0x40, 0x00, 0x0B];
        body.windows(TAIL.len())
            .enumerate()
            .filter(|(_, w)| *w == TAIL)
            .any(|(at, _)| body[at.saturating_sub(13)..at].contains(&0x45))
    }

    /// Return `true` iff the byte-encoded function body `body` contains
    /// a `i32.gt_u; if; unreachable; end` sequence.
    /// Opcodes: i32.gt_u = 0x4B, if = 0x04, block type empty = 0x40,
    /// unreachable = 0x00, end = 0x0B.
    #[cfg(test)]
    fn body_has_gtu_if_unreachable(body: &[u8]) -> bool {
        body.windows(5).any(|w| w == [0x4B, 0x04, 0x40, 0x00, 0x0B])
    }

    fn emit_transcode(options: AdapterOptions) -> Vec<u8> {
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let mut f = Function::new([(8, wasm_encoder::ValType::I32)]);
        // param_count=2 matches string param (ptr, len) lowered shape.
        // target_func=0 is a placeholder — the emitter only uses it for
        // the tail call, which this test doesn't execute.
        if options.caller_string_encoding == StringEncoding::Utf8
            && options.callee_string_encoding == StringEncoding::Utf16
        {
            gen_.emit_utf8_to_utf16_transcode(&mut f, 2, 0, &options);
        } else if options.caller_string_encoding == StringEncoding::Utf16
            && options.callee_string_encoding == StringEncoding::Utf8
        {
            gen_.emit_utf16_to_utf8_transcode(&mut f, 2, 0, &options);
        } else if options.caller_string_encoding == StringEncoding::Latin1
            && options.callee_string_encoding == StringEncoding::Utf8
        {
            // The test only inspects the emitted byte patterns (it never
            // validates or runs the body), so the tag-dispatch block type is
            // immaterial here; Empty keeps the raw body well-formed for the
            // structural pattern checks.
            gen_.emit_latin1_to_utf8_transcode(
                &mut f,
                2,
                0,
                &options,
                wasm_encoder::BlockType::Empty,
            );
        } else {
            panic!("unsupported encoding pair for test");
        }
        f.into_raw_body()
    }

    fn transcode_options(caller: StringEncoding, callee: StringEncoding) -> AdapterOptions {
        AdapterOptions {
            caller_string_encoding: caller,
            callee_string_encoding: callee,
            caller_memory: 0,
            callee_memory: 1,
            callee_realloc: Some(0),
            ..Default::default()
        }
    }

    #[test]
    fn ls_a_7_utf8_to_utf16_emits_overflow_and_null_guards() {
        let body = emit_transcode(transcode_options(
            StringEncoding::Utf8,
            StringEncoding::Utf16,
        ));
        assert!(
            body_has_gtu_if_unreachable(&body),
            "LS-A-7: UTF-8→UTF-16 transcoder missing overflow guard \
             (i32.gt_u; if; unreachable; end) before the i32.mul"
        );
        assert!(
            body_has_conditional_null_guard(&body),
            "LS-A-7: UTF-8→UTF-16 transcoder missing cabi_realloc null \
             guard (i32.eqz; <size>; i32.const 0; i32.ne; i32.and; if; unreachable; end) after the call"
        );
    }

    #[test]
    fn ls_a_7_utf16_to_utf8_emits_overflow_and_null_guards() {
        let body = emit_transcode(transcode_options(
            StringEncoding::Utf16,
            StringEncoding::Utf8,
        ));
        assert!(
            body_has_gtu_if_unreachable(&body),
            "LS-A-7: UTF-16→UTF-8 transcoder missing overflow guard"
        );
        assert!(
            body_has_conditional_null_guard(&body),
            "LS-A-7: UTF-16→UTF-8 transcoder missing cabi_realloc null guard"
        );
    }

    #[test]
    fn ls_a_7_latin1_to_utf8_emits_overflow_and_null_guards() {
        let body = emit_transcode(transcode_options(
            StringEncoding::Latin1,
            StringEncoding::Utf8,
        ));
        assert!(
            body_has_gtu_if_unreachable(&body),
            "LS-A-7: Latin-1→UTF-8 transcoder missing overflow guard"
        );
        assert!(
            body_has_conditional_null_guard(&body),
            "LS-A-7: Latin-1→UTF-8 transcoder missing cabi_realloc null guard"
        );
    }

    // ---------------------------------------------------------------
    // SR-32 / #140 phase 2 — stackful lifting routing
    //
    // The dispatcher must detect a stackful lift (an `[async-lift]`
    // export with no `[callback]<export>` companion in the merged
    // module) and route it to the stackful emitter rather than the
    // callback emitter. Until commit 3 lands the trampoline body, the
    // stackful emitter returns a clear error that names SR-32 / #140
    // so audit and CI surface the path.

    fn empty_merged() -> crate::merger::MergedModule {
        use crate::merger::MergedModule;
        MergedModule {
            types: Vec::new(),
            imports: Vec::new(),
            functions: Vec::new(),
            tables: Vec::new(),
            memories: Vec::new(),
            globals: Vec::new(),
            defined_global_i32_const: std::collections::HashMap::new(),
            exports: Vec::new(),
            start_function: None,
            elements: Vec::new(),
            data_segments: Vec::new(),
            custom_sections: Vec::new(),
            fused_function_names: std::collections::BTreeMap::new(),
            function_index_map: std::collections::HashMap::new(),
            memory_index_map: std::collections::HashMap::new(),
            table_index_map: std::collections::HashMap::new(),
            global_index_map: std::collections::HashMap::new(),
            type_index_map: std::collections::HashMap::new(),
            realloc_map: std::collections::HashMap::new(),
            import_counts: Default::default(),
            import_memory_indices: Vec::new(),
            import_realloc_indices: Vec::new(),
            import_lower_sites: Vec::new(),
            resource_rep_by_component: std::collections::HashMap::new(),
            resource_new_by_component: std::collections::HashMap::new(),
            handle_tables: std::collections::HashMap::new(),
            task_return_shims: std::collections::HashMap::new(),
            async_result_globals: std::collections::HashMap::new(),
            rewrite_params: std::collections::HashMap::new(),
            unmapped_import_stubs: std::collections::HashMap::new(),
            pending_wired_imports: std::collections::HashSet::new(),
            import_aliases: Default::default(),
            import_export_origins: Default::default(),
            shared_stack_top: None,
            stackless_providers: 0,
            placements: Vec::new(),
        }
    }

    // ---------------------------------------------------------------
    // #390 — the return-area convention on a SAME-MEMORY boundary.
    //
    //   caller (lowered): (params_ptr, sp_ptr, retptr) -> ()
    //   callee (lifted):  (params_ptr, sp_ptr)         -> i32
    //
    // The two signatures DIFFER whenever the canonical ABI's flattening
    // limits put the sides on different conventions — i.e. exactly when a
    // record travels through linear memory. `generate_memory_copy_adapter`
    // already detects this (`uses_retptr`) and routes to
    // `generate_retptr_adapter`. The `Direct` path has no equivalent.

    fn retptr_same_memory_site() -> (crate::merger::MergedModule, crate::resolver::AdapterSite) {
        use crate::merger::{MergedFuncType, MergedFunction};
        use crate::resolver::AdapterSite;
        let mut merged = empty_merged();

        // type 0 — callee (lifted): (params_ptr, sp_ptr) -> retarea_ptr
        merged.types.push(MergedFuncType {
            params: vec![wasm_encoder::ValType::I32, wasm_encoder::ValType::I32],
            results: vec![wasm_encoder::ValType::I32],
        });
        // type 1 — caller (lowered): (params_ptr, sp_ptr, retptr) -> ()
        merged.types.push(MergedFuncType {
            params: vec![
                wasm_encoder::ValType::I32,
                wasm_encoder::ValType::I32,
                wasm_encoder::ValType::I32,
            ],
            results: vec![],
        });

        merged.functions.push(MergedFunction {
            type_idx: 0,
            body: Function::new([]),
            origin: (1, 0, 0),
            synthetic_kind: None,
        });
        merged.function_index_map.insert((1, 0, 0), 0);
        // The caller module's local type 0 IS the lowered import type.
        merged.type_index_map.insert((0, 0, 0), 1);

        let mut site = AdapterSite {
            from_component: 0,
            from_module: 0,
            import_name: "tick".into(),
            import_module: "falcon:cascade/rate@0.7.0".into(),
            import_func_type_idx: Some(0),
            to_component: 1,
            to_module: 0,
            export_name: "tick".into(),
            export_func_idx: 0,
            crosses_memory: false, // `--memory shared`
            is_async_lift: false,
            requirements: Default::default(),
        };
        // `torque-setpoint` is a record of four f32s: 16 bytes of return area,
        // entirely self-contained (no indirections, no post-return).
        site.requirements.return_area_byte_size = Some(16);
        (merged, site)
    }

    /// #512 fixture: a cross-memory site with the given caller (lowered) and
    /// callee (lifted) core signatures. Callee lift = merged func 0; caller
    /// realloc = merged func 1 (component 0, memory 0); callee realloc =
    /// merged func 2 (component 1, memory 1).
    fn issue512_cross_memory_site(
        caller: (Vec<wasm_encoder::ValType>, Vec<wasm_encoder::ValType>),
        callee: (Vec<wasm_encoder::ValType>, Vec<wasm_encoder::ValType>),
    ) -> (crate::merger::MergedModule, crate::resolver::AdapterSite) {
        use crate::merger::{MergedFuncType, MergedFunction};
        use wasm_encoder::ValType;
        let mut merged = empty_merged();
        merged.types.push(MergedFuncType {
            params: callee.0,
            results: callee.1,
        }); // type 0: callee
        merged.types.push(MergedFuncType {
            params: caller.0,
            results: caller.1,
        }); // type 1: caller
        merged.types.push(MergedFuncType {
            params: vec![ValType::I32; 4],
            results: vec![ValType::I32],
        }); // type 2: cabi_realloc
        for (type_idx, origin) in [(0, (1, 0, 0)), (2, (0, 0, 1)), (2, (1, 0, 1))] {
            merged.functions.push(MergedFunction {
                type_idx,
                body: Function::new([]),
                origin,
                synthetic_kind: None,
            });
        }
        merged.function_index_map.insert((1, 0, 0), 0);
        merged.type_index_map.insert((0, 0, 0), 1);
        merged.realloc_map.insert((0, 0), 1);
        merged.realloc_map.insert((1, 0), 2);
        merged.memory_index_map.insert((0, 0, 0), 0);
        merged.memory_index_map.insert((1, 0, 0), 1);
        let site = crate::resolver::AdapterSite {
            from_component: 0,
            from_module: 0,
            import_name: "get".into(),
            import_module: "demo:cx/store@0.1.0".into(),
            import_func_type_idx: Some(0),
            to_component: 1,
            to_module: 0,
            export_name: "get".into(),
            export_func_idx: 0,
            crosses_memory: true,
            is_async_lift: false,
            requirements: Default::default(),
        };
        (merged, site)
    }

    /// `list<string>`: 8-byte `(ptr, len)` elements, each a byte string.
    fn issue512_list_string_layout() -> crate::resolver::CopyLayout {
        crate::resolver::CopyLayout::Elements {
            element_size: 8,
            inner_pointers: vec![crate::resolver::InnerPointer::unconditional(
                0,
                crate::resolver::CopyLayout::Bulk {
                    byte_multiplier: 1,
                    string: false,
                    element_align: crate::resolver::natural_align(1),
                },
            )],
            inner_resources: Vec::new(),
            element_align: crate::resolver::natural_align(8),
        }
    }

    fn issue512_cond_pair(
        disc: u32,
        ptr: u32,
        disc_size: u32,
        layout: crate::resolver::CopyLayout,
    ) -> crate::resolver::ConditionalPointerPair {
        crate::resolver::ConditionalPointerPair {
            discriminant_position: disc,
            discriminant_value: 1,
            ptr_position: ptr,
            copy_layout: layout,
            discriminant_byte_size: disc_size,
            outer_guards: Vec::new(),
        }
    }

    /// Generate the adapter, check every referenced local is declared, and
    /// return how many times it calls merged function `realloc`.
    fn issue512_realloc_calls(
        merged: &crate::merger::MergedModule,
        site: &crate::resolver::AdapterSite,
        realloc: u32,
        label: &str,
    ) -> usize {
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let empty = std::collections::HashMap::new();
        let adapter = gen_
            .generate_adapter(site, merged, 0, &empty, &empty)
            .expect("adapter generation");
        let raw = adapter.body.clone().into_raw_body();
        let fb = wasmparser::FunctionBody::new(wasmparser::BinaryReader::new(&raw, 0));
        let calls = fb
            .get_operators_reader()
            .expect("operators")
            .into_iter()
            .filter(|op| {
                matches!(op, Ok(wasmparser::Operator::Call { function_index }) if *function_index == realloc)
            })
            .count();
        assert_locals_within_budget(adapter.body, site_caller_param_count(site, merged), label);
        calls
    }

    /// #512, the reported shape: `-> option<list<string>>` (and every
    /// `option<record{.., list<string>}>`) through the retptr adapter's
    /// conditional result copy (Phase 5b). One realloc for the outer
    /// descriptor array is not enough: each string needs its own, in the
    /// CALLER's memory. Before the fix the inner fixup was never emitted.
    #[test]
    fn issue512_retptr_conditional_result_list_string_is_deep_copied() {
        use wasm_encoder::ValType::I32;
        // caller: (retptr) -> ();  callee: () -> i32 (return area ptr)
        let (merged, mut site) =
            issue512_cross_memory_site((vec![I32], vec![]), (vec![], vec![I32]));
        // return area: disc u8 @0, list (ptr, len) @4..12
        site.requirements.return_area_byte_size = Some(12);
        site.requirements.conditional_result_pointer_pairs =
            vec![issue512_cond_pair(0, 4, 1, issue512_list_string_layout())];
        assert_eq!(
            issue512_realloc_calls(&merged, &site, 1, "#512 retptr Phase 5b"),
            2,
            "#512: outer list realloc + one per-element string realloc in caller memory"
        );
    }

    /// #512, param side, memory-copy adapter: `(option<list<string>>) -> u32`
    /// (flat: disc, ptr, len). Shape `r` of the fixture.
    #[test]
    fn issue512_memcopy_conditional_param_list_string_is_deep_copied() {
        use wasm_encoder::ValType::I32;
        let sig = (vec![I32, I32, I32], vec![I32]);
        let (merged, mut site) = issue512_cross_memory_site(sig.clone(), sig);
        site.requirements.conditional_pointer_pairs =
            vec![issue512_cond_pair(0, 1, 4, issue512_list_string_layout())];
        assert_eq!(
            issue512_realloc_calls(&merged, &site, 2, "#512 memcopy conditional param"),
            2,
            "#512: outer list realloc + one per-element string realloc in callee memory"
        );
    }

    /// #512 sibling, memory-copy adapter with BOTH an unconditional and a
    /// conditional pointer param: `(a: string, x: option<string>) -> u32`
    /// (flat: a_ptr, a_len, disc, x_ptr, x_len). Shape `q` of the fixture.
    /// The conditional copy lived only in the `else` arm of the unconditional
    /// one, so `x` reached the callee as a raw caller address.
    #[test]
    fn issue512_memcopy_mixed_params_copy_the_conditional_pair_too() {
        use wasm_encoder::ValType::I32;
        let sig = (vec![I32; 5], vec![I32]);
        let (merged, mut site) = issue512_cross_memory_site(sig.clone(), sig);
        site.requirements.pointer_pair_positions = vec![0];
        site.requirements.param_copy_layouts = vec![crate::resolver::CopyLayout::Bulk {
            byte_multiplier: 1,
            string: false,
            element_align: crate::resolver::natural_align(1),
        }];
        site.requirements.conditional_pointer_pairs = vec![issue512_cond_pair(
            2,
            3,
            4,
            crate::resolver::CopyLayout::Bulk {
                byte_multiplier: 1,
                string: false,
                element_align: crate::resolver::natural_align(1),
            },
        )];
        assert_eq!(
            issue512_realloc_calls(&merged, &site, 2, "#512 memcopy mixed params"),
            2,
            "one callee realloc for `a`, one for `x`"
        );
    }

    /// #390 — the fix, both halves.
    ///
    /// The adapter the caller calls must be typed as the CALLER's import, and
    /// the boundary must not be inlined (which would wire the caller straight to
    /// the differently-typed callee). Before the fix this emitted a body typed
    /// `[i32,i32] -> [i32]` for a caller calling `[i32,i32,i32] -> []`, and set
    /// `inline_target = Some(callee)` on top — the module failed
    /// `wasm-tools validate` while meld exited 0.
    #[test]
    fn issue390_same_memory_retptr_boundary_is_bridged_not_inlined() {
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let (merged, site) = retptr_same_memory_site();
        let empty = std::collections::HashMap::new();
        let adapter = gen_
            .generate_adapter(&site, &merged, 0, &empty, &empty)
            .expect("adapter generation");

        let caller_ti = merged.type_index_map[&(0, 0, 0)];
        assert_eq!(
            adapter.type_idx, caller_ti,
            "#390: the adapter the caller calls must be typed as the caller's IMPORT, \
             not as the callee's export"
        );
        assert!(
            adapter.inline_target.is_none(),
            "#390: a convention bridge is NOT a pure identity forward and must not be \
             inlined (the #304 INVARIANT)"
        );
        assert_eq!(
            adapter.class,
            AdapterClass::Direct,
            "same memory + same encoding stays Direct; only the body and wiring change"
        );
    }

    /// The bridge body itself: forward the params, call the callee, and copy its
    /// return area to the caller's retptr. Pinned as instructions because a body
    /// that merely *validates* can still copy the wrong bytes.
    #[test]
    fn issue390_bridge_copies_the_return_area_to_the_callers_retptr() {
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let (merged, site) = retptr_same_memory_site();
        let empty = std::collections::HashMap::new();
        let adapter = gen_
            .generate_adapter(&site, &merged, 0, &empty, &empty)
            .expect("adapter generation");

        use wasmparser::Operator;
        let raw = adapter.body.into_raw_body();
        let fb = wasmparser::FunctionBody::new(wasmparser::BinaryReader::new(&raw, 0));
        let ops: Vec<String> = fb
            .get_operators_reader()
            .expect("operators")
            .into_iter()
            .map(|op| match op.expect("operator") {
                Operator::LocalGet { local_index } => format!("local.get {local_index}"),
                Operator::Call { function_index } => format!("call {function_index}"),
                Operator::I32Const { value } => format!("i32.const {value}"),
                Operator::MemoryCopy { dst_mem, src_mem } => {
                    format!("memory.copy {dst_mem} {src_mem}")
                }
                Operator::End => "end".to_string(),
                other => format!("{other:?}"),
            })
            .collect();

        // (dst, src, len) is `memory.copy`'s operand order, so the caller's
        // retptr is pushed FIRST and the callee's returned return-area pointer
        // lands as `src` straight off the call — no scratch local.
        assert_eq!(
            ops,
            vec![
                "local.get 2".to_string(), // dst = the caller's retptr
                "local.get 0".to_string(), // forwarded params...
                "local.get 1".to_string(),
                "call 0".to_string(),       // src = callee's return-area pointer
                "i32.const 16".to_string(), // len = return_area_byte_size
                "memory.copy 0 0".to_string(), // one shared memory
                "end".to_string(),
            ],
            "#390 bridge body"
        );
    }

    /// The loud backstop: a signature mismatch meld cannot safely bridge must
    /// be an error, never a silently-invalid module. A `post-return` would free
    /// what the results point at after a flat copy, so it is refused.
    #[test]
    fn issue390_unbridgeable_mismatch_hard_fails() {
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let (mut merged, mut site) = retptr_same_memory_site();
        // Give the callee a post-return: now a flat return-area copy is unsound.
        merged.functions.push(crate::merger::MergedFunction {
            type_idx: 0,
            body: Function::new([]),
            origin: (1, 0, 1),
            synthetic_kind: None,
        });
        merged.function_index_map.insert((1, 0, 1), 1);
        site.requirements.callee_post_return = Some((0, 1));

        let empty = std::collections::HashMap::new();
        let err = gen_
            .generate_adapter(&site, &merged, 0, &empty, &empty)
            .expect_err("#390: an unbridgeable mismatch must fail loudly");
        let msg = err.to_string();
        assert!(msg.contains("#390"), "error must name the issue: {msg}");
        assert!(
            msg.contains("post-return"),
            "error must say WHY it cannot bridge: {msg}"
        );
    }

    /// The other unbridgeable case, kept explicit because the temptation is to
    /// "helpfully" default the size. The resolver only records
    /// `return_area_byte_size` when it exceeds 4 bytes, and a `None` is
    /// ambiguous between "the area is small" and "the callee's lift info was
    /// never found". Guessing either way is a memory bug — over-copying reads
    /// and writes past both areas, under-copying truncates the results — so the
    /// only sound response is to refuse.
    #[test]
    fn issue390_unknown_return_area_size_hard_fails() {
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let (merged, mut site) = retptr_same_memory_site();
        site.requirements.return_area_byte_size = None;

        let empty = std::collections::HashMap::new();
        let err = gen_
            .generate_adapter(&site, &merged, 0, &empty, &empty)
            .expect_err("#390: an unknown return-area size must not be guessed");
        let msg = err.to_string();
        assert!(msg.contains("#390"), "error must name the issue: {msg}");
        assert!(
            msg.contains("return-area size"),
            "error must say the SIZE is what is missing: {msg}"
        );
    }

    /// #663: the async adapters refuse when the callee has no task.return
    /// shim and the caller expects a result. Unit tests that build a bare
    /// `MergedModule` for other properties (locals budget, dispatch) register
    /// the shim a real fusion would have: one i32 global per caller result.
    fn with_tr_shim(
        merged: &crate::merger::MergedModule,
        site: &crate::resolver::AdapterSite,
    ) -> crate::merger::MergedModule {
        let mut m = merged.clone();
        let func_name = site
            .export_name
            .rsplit_once('#')
            .map(|(_, n)| n)
            .unwrap_or(&site.export_name)
            .to_string();
        if m.task_return_shims
            .values()
            .any(|i| i.component_idx == site.to_component && i.original_func_name == func_name)
        {
            return m;
        }
        // The caller's type as the emitter resolves it: the local type index
        // mapped through `type_index_map`, falling back to merged type 0.
        let caller_ti = site
            .import_func_type_idx
            .and_then(|t| {
                m.type_index_map
                    .get(&(site.from_component, site.from_module, t))
                    .copied()
            })
            .unwrap_or(0);
        let results = m
            .types
            .get(caller_ti as usize)
            .map(|t| t.results.clone())
            .unwrap_or_default();
        let mut result_globals = Vec::new();
        for ty in results {
            let idx = m.import_counts.global + m.globals.len() as u32;
            m.globals.push(crate::merger::MergedGlobal {
                ty: wasm_encoder::GlobalType {
                    val_type: ty,
                    mutable: true,
                    shared: false,
                },
                init_expr: match ty {
                    wasm_encoder::ValType::I64 => wasm_encoder::ConstExpr::i64_const(0),
                    wasm_encoder::ValType::F32 => {
                        wasm_encoder::ConstExpr::f32_const(0.0_f32.into())
                    }
                    wasm_encoder::ValType::F64 => {
                        wasm_encoder::ConstExpr::f64_const(0.0_f64.into())
                    }
                    _ => wasm_encoder::ConstExpr::i32_const(0),
                },
                init_ref_func: None,
                init_ref_origin: None,
            });
            result_globals.push((idx, ty));
        }
        let key = u32::MAX - m.task_return_shims.len() as u32;
        m.task_return_shims.insert(
            key,
            crate::merger::TaskReturnShimInfo {
                shim_func: 0,
                result_globals,
                component_idx: site.to_component,
                import_name: "[task-return]0".into(),
                original_func_name: func_name,
                result_type: None,
            },
        );
        m
    }

    fn async_lift_site(export_name: &str) -> crate::resolver::AdapterSite {
        use crate::resolver::AdapterSite;
        AdapterSite {
            from_component: 0,
            from_module: 0,
            import_name: "x".into(),
            import_module: "m".into(),
            import_func_type_idx: None,
            to_component: 1,
            to_module: 0,
            export_name: export_name.into(),
            export_func_idx: 0,
            crosses_memory: false,
            is_async_lift: true,
            requirements: Default::default(),
        }
    }

    /// Build a cross-memory async-lift site carrying a single byte-granular
    /// `(ptr, len)` string param, parameterised by caller/callee canon
    /// encodings. Used by the #272 / LS-F-27 guard matrix.
    fn async_xenc_string_param_site(
        caller: crate::parser::CanonStringEncoding,
        callee: crate::parser::CanonStringEncoding,
    ) -> crate::resolver::AdapterSite {
        let mut site = async_lift_site("[async-lift]greet");
        site.crosses_memory = true;
        site.requirements.pointer_pair_positions = vec![0];
        site.requirements.param_copy_layouts = vec![crate::resolver::CopyLayout::Bulk {
            byte_multiplier: 1,
            string: false,
            element_align: crate::resolver::natural_align(1),
        }];
        site.requirements.caller_encoding = Some(caller);
        site.requirements.callee_encoding = Some(callee);
        site
    }

    /// Build a cross-memory async-lift site whose param or result is a
    /// `list<string>`: top-level `Elements{element_size: 8}` (NOT byte-granular)
    /// with a byte-granular `Bulk{1}` inner string. Exercises the LS-F-27
    /// under-trip fix — the guard must recurse into `inner_pointers`.
    fn async_xenc_nested_list_string_site(on_result: bool) -> crate::resolver::AdapterSite {
        use crate::parser::CanonStringEncoding;
        use crate::resolver::{CopyLayout, InnerPointer};
        let list_of_string = CopyLayout::Elements {
            element_size: 8,
            inner_pointers: vec![InnerPointer::unconditional(
                0,
                CopyLayout::Bulk {
                    byte_multiplier: 1,
                    string: false,
                    element_align: crate::resolver::natural_align(1),
                },
            )],
            inner_resources: vec![],
            element_align: crate::resolver::natural_align(8),
        };
        let mut site = async_lift_site("[async-lift]greet");
        site.crosses_memory = true;
        if on_result {
            site.requirements.result_pointer_pair_offsets = vec![0];
            site.requirements.result_copy_layouts = vec![list_of_string];
        } else {
            site.requirements.pointer_pair_positions = vec![0];
            site.requirements.param_copy_layouts = vec![list_of_string];
        }
        site.requirements.caller_encoding = Some(CanonStringEncoding::Utf8);
        site.requirements.callee_encoding = Some(CanonStringEncoding::Utf16);
        site
    }

    /// LS-F-27 (under-trip fix): a cross-encoding async `list<string>` PARAM —
    /// non-byte-granular top-level layout, byte-granular inner string the
    /// emitter raw-copies — must fail loud. Pre-fix the guard inspected only
    /// the top-level layout and silently let this through (#272 under-trip,
    /// confirmed by an adversarial Mythos pass).
    #[test]
    fn ls_f_27_async_cross_encoding_nested_list_string_param_fails_loud() {
        let site = async_xenc_nested_list_string_site(false);
        FactStyleGenerator::guard_async_cross_encoding_strings(&site)
            .expect_err("cross-encoding async list<string> param must fail loud (nested string)");
    }

    /// LS-F-27 (under-trip fix), result side.
    #[test]
    fn ls_f_27_async_cross_encoding_nested_list_string_result_fails_loud() {
        let site = async_xenc_nested_list_string_site(true);
        FactStyleGenerator::guard_async_cross_encoding_strings(&site)
            .expect_err("cross-encoding async list<string> result must fail loud (nested string)");
    }

    /// LS-F-27 negative (the recursion must not OVER-trip): a cross-encoding
    /// async `list<list<u32>>` — nested but with NO byte-granular buffer at any
    /// depth (inner `Elements{element_size: 4}`) — must still pass.
    #[test]
    fn ls_f_27_async_cross_encoding_nested_no_string_ok() {
        use crate::parser::CanonStringEncoding;
        use crate::resolver::{CopyLayout, InnerPointer};
        let list_of_list_u32 = CopyLayout::Elements {
            element_size: 8,
            inner_pointers: vec![InnerPointer::unconditional(
                0,
                CopyLayout::Elements {
                    element_size: 4,
                    inner_pointers: vec![],
                    inner_resources: vec![],
                    element_align: crate::resolver::natural_align(4),
                },
            )],
            inner_resources: vec![],
            element_align: crate::resolver::natural_align(8),
        };
        let mut site = async_lift_site("[async-lift]f");
        site.crosses_memory = true;
        site.requirements.pointer_pair_positions = vec![0];
        site.requirements.param_copy_layouts = vec![list_of_list_u32];
        site.requirements.caller_encoding = Some(CanonStringEncoding::Utf8);
        site.requirements.callee_encoding = Some(CanonStringEncoding::Utf16);
        FactStyleGenerator::guard_async_cross_encoding_strings(&site)
            .expect("nested list<list<u32>> with no string must NOT trip the guard");
    }

    /// #272 inc 1: a top-level UTF-8 → UTF-16 string PARAM crossing memory is
    /// now the IMPLEMENTED async transcode case, so the guard must ALLOW it
    /// through (the emitter transcodes rather than raw-copies). Previously this
    /// case failed loud (LS-F-27); inc 1 legitimately flips it to success. The
    /// runtime differential proof that the transcode is correct (not a raw
    /// copy) lives in the `async_cross_encoding` runtime test target.
    #[test]
    fn inc1_async_utf8_to_utf16_top_level_string_param_allowed() {
        use crate::parser::CanonStringEncoding;
        let site =
            async_xenc_string_param_site(CanonStringEncoding::Utf8, CanonStringEncoding::Utf16);
        assert!(
            FactStyleGenerator::guard_async_cross_encoding_strings(&site).is_ok(),
            "#272 inc 1: a top-level UTF-8 → UTF-16 async string param must be \
             allowed through (transcoded), not fail loud"
        );
    }

    /// #272 inc 2: the REVERSE direction — a top-level UTF-16 → UTF-8 string
    /// PARAM crossing memory is now the IMPLEMENTED async transcode case, so
    /// the guard must ALLOW it through (the emitter transcodes rather than
    /// raw-copies). Previously this case failed loud (LS-F-27); inc 2
    /// legitimately flips it to success. The runtime differential proof that
    /// the transcode is correct (not a raw copy) lives in the
    /// `async_cross_encoding` runtime test target.
    #[test]
    fn inc2_async_utf16_to_utf8_top_level_string_param_allowed() {
        use crate::parser::CanonStringEncoding;
        let site =
            async_xenc_string_param_site(CanonStringEncoding::Utf16, CanonStringEncoding::Utf8);
        assert!(
            FactStyleGenerator::guard_async_cross_encoding_strings(&site).is_ok(),
            "#272 inc 2: a top-level UTF-16 → UTF-8 async string param must be \
             allowed through (transcoded), not fail loud"
        );
    }

    /// #272 inc 4a: a top-level latin1+utf16 (CompactUtf16) → UTF-16 string
    /// PARAM crossing memory is now the IMPLEMENTED async transcode case (tag
    /// dispatch in `emit_latin1_to_utf16_transcode_param`), so the guard must
    /// ALLOW it through. Previously it failed loud (LS-F-27). The runtime
    /// differential proof lives in the `async_cross_encoding` target.
    #[test]
    fn inc4a_async_latin1_to_utf16_top_level_string_param_allowed() {
        use crate::parser::CanonStringEncoding;
        let site = async_xenc_string_param_site(
            CanonStringEncoding::CompactUtf16,
            CanonStringEncoding::Utf16,
        );
        assert!(
            FactStyleGenerator::guard_async_cross_encoding_strings(&site).is_ok(),
            "#272 inc 4a: a top-level latin1+utf16 → UTF-16 async string param \
             must be allowed through (transcoded), not fail loud"
        );
    }

    /// #272 inc 4a: a top-level latin1+utf16 (CompactUtf16) → UTF-8 string PARAM
    /// is also implemented (tag dispatch in
    /// `emit_latin1_to_utf8_transcode_param`), so the guard must ALLOW it.
    #[test]
    fn inc4a_async_latin1_to_utf8_top_level_string_param_allowed() {
        use crate::parser::CanonStringEncoding;
        let site = async_xenc_string_param_site(
            CanonStringEncoding::CompactUtf16,
            CanonStringEncoding::Utf8,
        );
        assert!(
            FactStyleGenerator::guard_async_cross_encoding_strings(&site).is_ok(),
            "#272 inc 4a: a top-level latin1+utf16 → UTF-8 async string param \
             must be allowed through (transcoded), not fail loud"
        );
    }

    /// #272 inc 4b: the DEST-latin1 / tag-PRODUCING param directions — a UTF-8
    /// or UTF-16 CALLER to a latin1+utf16 (CompactUtf16) callee — are now the
    /// IMPLEMENTED async transcode case (the two-phase
    /// `emit_{utf8,utf16}_to_latin1_transcode_param` loops), so the guard must
    /// ALLOW them through. Previously (inc 4a) they failed loud. This completes
    /// all 6 PARAM directions. The runtime differential proof lives in the
    /// `async_cross_encoding` target.
    #[test]
    fn inc4b_async_dest_latin1_param_directions_allowed() {
        use crate::parser::CanonStringEncoding;
        let utf8_to_latin1 = async_xenc_string_param_site(
            CanonStringEncoding::Utf8,
            CanonStringEncoding::CompactUtf16,
        );
        assert!(
            FactStyleGenerator::guard_async_cross_encoding_strings(&utf8_to_latin1).is_ok(),
            "#272 inc 4b: UTF-8 → latin1+utf16 (DEST-latin1) async string param \
             must be allowed through (transcoded), not fail loud"
        );
        let utf16_to_latin1 = async_xenc_string_param_site(
            CanonStringEncoding::Utf16,
            CanonStringEncoding::CompactUtf16,
        );
        assert!(
            FactStyleGenerator::guard_async_cross_encoding_strings(&utf16_to_latin1).is_ok(),
            "#272 inc 4b: UTF-16 → latin1+utf16 (DEST-latin1) async string param \
             must be allowed through (transcoded), not fail loud"
        );
    }

    /// #272 inc 4c: a latin1-SOURCE (CompactUtf16) callee PRODUCING a top-level
    /// RESULT string read by a UTF-8 caller (result dir callee→caller =
    /// latin1→utf8) is now the IMPLEMENTED async transcode case — the result
    /// writeback calls `emit_latin1_to_utf8_transcode_param`. Previously this
    /// failed loud (inc 4a out of scope); inc 4c legitimately flips it to allow.
    #[test]
    fn inc4c_async_latin1_to_utf8_top_level_string_result_allowed() {
        use crate::parser::CanonStringEncoding;
        let mut site = async_lift_site("[async-lift]greet");
        site.crosses_memory = true;
        site.requirements.result_pointer_pair_offsets = vec![0];
        site.requirements.result_copy_layouts = vec![crate::resolver::CopyLayout::Bulk {
            byte_multiplier: 1,
            string: false,
            element_align: crate::resolver::natural_align(1),
        }];
        // caller=Utf8, callee=CompactUtf16 ⇒ result dir (callee→caller) =
        // latin1→utf8, now transcoded by the result writeback.
        site.requirements.caller_encoding = Some(CanonStringEncoding::Utf8);
        site.requirements.callee_encoding = Some(CanonStringEncoding::CompactUtf16);
        assert!(
            FactStyleGenerator::guard_async_cross_encoding_strings(&site).is_ok(),
            "#272 inc 4c: a top-level latin1 → UTF-8 (callee→caller) async string \
             result must be allowed through (transcoded), not fail loud"
        );
    }

    /// #272 inc 4a (scope guard, still fail-loud): a NESTED latin1-source
    /// `list<string>` param (top-level `Elements{element_size: 8}`, byte-granular
    /// inner string) must STILL fail loud — only TOP-LEVEL latin1-source params
    /// are transcoded; the inner string is still raw-copied.
    #[test]
    fn inc4a_async_nested_latin1_source_param_still_fails_loud() {
        use crate::parser::CanonStringEncoding;
        use crate::resolver::{CopyLayout, InnerPointer};
        let list_of_string = CopyLayout::Elements {
            element_size: 8,
            inner_pointers: vec![InnerPointer::unconditional(
                0,
                CopyLayout::Bulk {
                    byte_multiplier: 1,
                    string: false,
                    element_align: crate::resolver::natural_align(1),
                },
            )],
            inner_resources: vec![],
            element_align: crate::resolver::natural_align(8),
        };
        let mut site = async_lift_site("[async-lift]greet");
        site.crosses_memory = true;
        site.requirements.pointer_pair_positions = vec![0];
        site.requirements.param_copy_layouts = vec![list_of_string];
        site.requirements.caller_encoding = Some(CanonStringEncoding::CompactUtf16);
        site.requirements.callee_encoding = Some(CanonStringEncoding::Utf16);
        assert!(
            FactStyleGenerator::guard_async_cross_encoding_strings(&site).is_err(),
            "#272 inc 4a: a NESTED latin1+utf16 list<string> param must still \
             fail loud (inner string is raw-copied)"
        );
    }

    /// #272 inc 4b (scope guard, still fail-loud): a NESTED DEST-latin1
    /// `list<string>` param (UTF-8 caller, CompactUtf16 callee; top-level
    /// `Elements{element_size: 8}` with a byte-granular inner string) must STILL
    /// fail loud — only TOP-LEVEL dest-latin1 params are two-phase transcoded;
    /// the inner string is still raw-copied by `emit_patch_nested_indirections`.
    #[test]
    fn inc4b_async_nested_dest_latin1_param_still_fails_loud() {
        use crate::parser::CanonStringEncoding;
        use crate::resolver::{CopyLayout, InnerPointer};
        let list_of_string = CopyLayout::Elements {
            element_size: 8,
            inner_pointers: vec![InnerPointer::unconditional(
                0,
                CopyLayout::Bulk {
                    byte_multiplier: 1,
                    string: false,
                    element_align: crate::resolver::natural_align(1),
                },
            )],
            inner_resources: vec![],
            element_align: crate::resolver::natural_align(8),
        };
        let mut site = async_lift_site("[async-lift]greet");
        site.crosses_memory = true;
        site.requirements.pointer_pair_positions = vec![0];
        site.requirements.param_copy_layouts = vec![list_of_string];
        site.requirements.caller_encoding = Some(CanonStringEncoding::Utf8);
        site.requirements.callee_encoding = Some(CanonStringEncoding::CompactUtf16);
        assert!(
            FactStyleGenerator::guard_async_cross_encoding_strings(&site).is_err(),
            "#272 inc 4b: a NESTED dest-latin1 list<string> param must still \
             fail loud (inner string is raw-copied)"
        );
    }

    /// LS-F-27 (still fail-loud): an UNIMPLEMENTED case — a NESTED latin1
    /// (CompactUtf16) `list<string>` RESULT (top-level `Elements{element_size:
    /// 8}` with a byte-granular inner string). #272 inc 4c implemented all 6
    /// TOP-LEVEL result directions, but a NESTED result's inner string is still
    /// raw-copied by `emit_patch_nested_indirections`, so this remains the
    /// canonical fail-loud case carrying the diagnostic. (Top-level latin1
    /// results now ALLOW — see `inc4c_async_*_result_allowed`.) Asserts both the
    /// error variant and the diagnostic text — the message must still explain the
    /// gap and cite #272.
    #[test]
    fn ls_f_27_async_cross_encoding_unimplemented_direction_fails_loud() {
        use crate::parser::CanonStringEncoding;
        use crate::resolver::{CopyLayout, InnerPointer};
        let nested_list_of_string = CopyLayout::Elements {
            element_size: 8,
            inner_pointers: vec![InnerPointer::unconditional(
                0,
                CopyLayout::Bulk {
                    byte_multiplier: 1,
                    string: false,
                    element_align: crate::resolver::natural_align(1),
                },
            )],
            inner_resources: vec![],
            element_align: crate::resolver::natural_align(8),
        };
        let mut site = async_lift_site("[async-lift]greet");
        site.crosses_memory = true;
        site.requirements.result_pointer_pair_offsets = vec![0];
        site.requirements.result_copy_layouts = vec![nested_list_of_string];
        // caller=Utf8, callee=CompactUtf16 ⇒ a latin1 result direction, and the
        // result is NESTED, so the inner string is raw-copied → fail loud.
        site.requirements.caller_encoding = Some(CanonStringEncoding::Utf8);
        site.requirements.callee_encoding = Some(CanonStringEncoding::CompactUtf16);
        let err = FactStyleGenerator::guard_async_cross_encoding_strings(&site)
            .expect_err("a NESTED latin1 list<string> RESULT must still fail loud");
        match err {
            crate::Error::AdapterGeneration(msg) => {
                assert!(
                    msg.contains("async cross-encoding string transcoding is not yet supported")
                        && msg.contains("#272"),
                    "LS-F-27 guard message must explain the cross-encoding gap and \
                     cite #272; got: {msg}"
                );
            }
            other => panic!("LS-F-27: expected AdapterGeneration error, got {other:?}"),
        }
    }

    /// #272 inc 4c: the MIRROR latin1 RESULT direction — a UTF-16 caller reading
    /// a latin1+utf16 callee's RESULT (result dir callee→caller = latin1→utf16)
    /// — is now implemented; the result writeback calls
    /// `emit_latin1_to_utf16_transcode_param`. Previously fail-loud (inc 4b out
    /// of scope); inc 4c legitimately flips it to allow.
    #[test]
    fn inc4c_async_latin1_to_utf16_top_level_string_result_allowed() {
        use crate::parser::CanonStringEncoding;
        let mut site = async_lift_site("[async-lift]greet");
        site.crosses_memory = true;
        site.requirements.result_pointer_pair_offsets = vec![0];
        site.requirements.result_copy_layouts = vec![crate::resolver::CopyLayout::Bulk {
            byte_multiplier: 1,
            string: false,
            element_align: crate::resolver::natural_align(1),
        }];
        site.requirements.caller_encoding = Some(CanonStringEncoding::Utf16);
        site.requirements.callee_encoding = Some(CanonStringEncoding::CompactUtf16);
        assert!(
            FactStyleGenerator::guard_async_cross_encoding_strings(&site).is_ok(),
            "#272 inc 4c: a top-level latin1 → UTF-16 (callee→caller) async string \
             result must be allowed through (transcoded), not fail loud"
        );
    }

    /// #272 inc 3: a top-level byte-granular RESULT string crossing memory in a
    /// utf8↔utf16 direction is now the IMPLEMENTED async transcode case, so the
    /// guard must ALLOW it through (the result writeback transcodes rather than
    /// raw-copies). Previously this case failed loud (LS-F-27); inc 3
    /// legitimately flips it to success.
    ///
    /// DIRECTION SUBTLETY: caller=Utf16, callee=Utf8 means the RESULT (produced
    /// by the callee, read by the caller) transcodes callee→caller = Utf8→Utf16
    /// — an implemented direction. The runtime differential proof for the
    /// transcode loop itself lives in the `async_cross_encoding` target.
    #[test]
    fn inc3_async_utf8_to_utf16_top_level_string_result_allowed() {
        use crate::parser::CanonStringEncoding;
        let mut site = async_lift_site("[async-lift]greet");
        site.crosses_memory = true;
        site.requirements.result_pointer_pair_offsets = vec![0];
        site.requirements.result_copy_layouts = vec![crate::resolver::CopyLayout::Bulk {
            byte_multiplier: 1,
            string: false,
            element_align: crate::resolver::natural_align(1),
        }];
        // caller=Utf16, callee=Utf8 ⇒ result dir (callee→caller) = Utf8→Utf16.
        site.requirements.caller_encoding = Some(CanonStringEncoding::Utf16);
        site.requirements.callee_encoding = Some(CanonStringEncoding::Utf8);
        assert!(
            FactStyleGenerator::guard_async_cross_encoding_strings(&site).is_ok(),
            "#272 inc 3: a top-level UTF-8 → UTF-16 (callee→caller) async string \
             result must be allowed through (transcoded), not fail loud"
        );

        // The mirror result direction (callee=Utf16, caller=Utf8 ⇒ result dir
        // Utf16→Utf8) is also implemented and must be allowed.
        let mut mirror = async_lift_site("[async-lift]greet");
        mirror.crosses_memory = true;
        mirror.requirements.result_pointer_pair_offsets = vec![0];
        mirror.requirements.result_copy_layouts = vec![crate::resolver::CopyLayout::Bulk {
            byte_multiplier: 1,
            string: false,
            element_align: crate::resolver::natural_align(1),
        }];
        mirror.requirements.caller_encoding = Some(CanonStringEncoding::Utf8);
        mirror.requirements.callee_encoding = Some(CanonStringEncoding::Utf16);
        assert!(
            FactStyleGenerator::guard_async_cross_encoding_strings(&mirror).is_ok(),
            "#272 inc 3: a top-level UTF-16 → UTF-8 (callee→caller) async string \
             result must be allowed through (transcoded), not fail loud"
        );
    }

    /// #272 inc 4c: the two DEST-latin1 RESULT directions — a CompactUtf16
    /// caller reading a UTF-8 (or UTF-16) callee's RESULT (result dir
    /// callee→caller = utf8→latin1, utf16→latin1) — are now implemented; the
    /// result writeback calls the two-phase tag-PRODUCING `emit_utf8_to_latin1`
    /// / `emit_utf16_to_latin1` loops. Previously these failed loud (inc 3);
    /// inc 4c legitimately flips both to allow. Together with the two
    /// latin1-SOURCE result tests above, all FOUR latin1 result directions (and
    /// thus all 6 result directions) are now allowed.
    #[test]
    fn inc4c_async_dest_latin1_top_level_string_result_allowed() {
        use crate::parser::CanonStringEncoding;
        // callee=Utf8, caller=CompactUtf16 ⇒ result dir = utf8→latin1.
        let mut utf8_to_latin1 = async_lift_site("[async-lift]greet");
        utf8_to_latin1.crosses_memory = true;
        utf8_to_latin1.requirements.result_pointer_pair_offsets = vec![0];
        utf8_to_latin1.requirements.result_copy_layouts = vec![crate::resolver::CopyLayout::Bulk {
            byte_multiplier: 1,
            string: false,
            element_align: crate::resolver::natural_align(1),
        }];
        utf8_to_latin1.requirements.caller_encoding = Some(CanonStringEncoding::CompactUtf16);
        utf8_to_latin1.requirements.callee_encoding = Some(CanonStringEncoding::Utf8);
        assert!(
            FactStyleGenerator::guard_async_cross_encoding_strings(&utf8_to_latin1).is_ok(),
            "#272 inc 4c: a top-level UTF-8 → latin1 (callee→caller) async string \
             result must be allowed through (transcoded), not fail loud"
        );

        // callee=Utf16, caller=CompactUtf16 ⇒ result dir = utf16→latin1.
        let mut utf16_to_latin1 = async_lift_site("[async-lift]greet");
        utf16_to_latin1.crosses_memory = true;
        utf16_to_latin1.requirements.result_pointer_pair_offsets = vec![0];
        utf16_to_latin1.requirements.result_copy_layouts =
            vec![crate::resolver::CopyLayout::Bulk {
                byte_multiplier: 1,
                string: false,
                element_align: crate::resolver::natural_align(1),
            }];
        utf16_to_latin1.requirements.caller_encoding = Some(CanonStringEncoding::CompactUtf16);
        utf16_to_latin1.requirements.callee_encoding = Some(CanonStringEncoding::Utf16);
        assert!(
            FactStyleGenerator::guard_async_cross_encoding_strings(&utf16_to_latin1).is_ok(),
            "#272 inc 4c: a top-level UTF-16 → latin1 (callee→caller) async string \
             result must be allowed through (transcoded), not fail loud"
        );
    }

    /// LS-F-27 must NOT over-trip: a SAME-encoding async string call keeps
    /// working (no transcode needed, raw copy is correct).
    #[test]
    fn ls_f_27_same_encoding_async_string_ok() {
        use crate::parser::CanonStringEncoding;
        let site =
            async_xenc_string_param_site(CanonStringEncoding::Utf8, CanonStringEncoding::Utf8);
        assert!(
            FactStyleGenerator::guard_async_cross_encoding_strings(&site).is_ok(),
            "LS-F-27: same-encoding async string must not trip the guard"
        );
    }

    /// LS-F-27 must NOT over-trip: a CROSS-encoding async call with NO string
    /// param/result (e.g. a `list<u32>`, element size 4 — encoding-independent)
    /// keeps working. Differing encodings alone must not block the call.
    #[test]
    fn ls_f_27_cross_encoding_async_no_string_ok() {
        use crate::parser::CanonStringEncoding;
        // A non-byte-element list param: element_size 4 → not a string.
        let mut site = async_lift_site("[async-lift]sum");
        site.crosses_memory = true;
        site.requirements.pointer_pair_positions = vec![0];
        site.requirements.param_copy_layouts = vec![crate::resolver::CopyLayout::Elements {
            element_size: 4,
            inner_pointers: Vec::new(),
            inner_resources: Vec::new(),
            element_align: crate::resolver::natural_align(4),
        }];
        site.requirements.caller_encoding = Some(CanonStringEncoding::Utf8);
        site.requirements.callee_encoding = Some(CanonStringEncoding::Utf16);
        assert!(
            FactStyleGenerator::guard_async_cross_encoding_strings(&site).is_ok(),
            "LS-F-27: cross-encoding async with no string must not trip the guard"
        );

        // And a cross-encoding async call with NO ptr-pairs at all.
        let mut bare = async_lift_site("[async-lift]noop");
        bare.crosses_memory = true;
        bare.requirements.caller_encoding = Some(CanonStringEncoding::Utf8);
        bare.requirements.callee_encoding = Some(CanonStringEncoding::Utf16);
        assert!(
            FactStyleGenerator::guard_async_cross_encoding_strings(&bare).is_ok(),
            "LS-F-27: cross-encoding async with no ptr-pairs must not trip"
        );
    }

    /// LS-F-27 must NOT over-trip: a cross-encoding async string that does
    /// NOT cross memory (shared-memory mode) keeps working — there is only
    /// one memory and one encoding in play.
    #[test]
    fn ls_f_27_cross_encoding_async_same_memory_ok() {
        use crate::parser::CanonStringEncoding;
        let mut site =
            async_xenc_string_param_site(CanonStringEncoding::Utf8, CanonStringEncoding::Utf16);
        site.crosses_memory = false;
        assert!(
            FactStyleGenerator::guard_async_cross_encoding_strings(&site).is_ok(),
            "LS-F-27: non-cross-memory async string must not trip the guard"
        );
    }

    /// LS-F-27 wiring: the guard is reached through the real `generate`
    /// dispatch (not just the helper), so a graph with a STILL-unimplemented
    /// cross-encoding async string site (here UTF-8 → latin1+utf16, which
    /// neither inc 1 nor inc 2 transcodes) makes `generate` return Err before
    /// emitting a silently-corrupting adapter. (The now-implemented UTF-8 →
    /// UTF-16 and UTF-16 → UTF-8 param cases are covered by
    /// `inc1_async_utf8_to_utf16_top_level_string_param_allowed` /
    /// `inc2_async_utf16_to_utf8_top_level_string_param_allowed` and the runtime
    /// differential tests.)
    #[test]
    fn ls_f_27_generate_dispatch_rejects_cross_encoding_async_string() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let merged = empty_merged();
        let site = async_xenc_string_param_site(
            CanonStringEncoding::Utf8,
            CanonStringEncoding::CompactUtf16,
        );
        let graph = crate::resolver::DependencyGraph {
            async_edges: Vec::new(),
            instantiation_order: vec![0, 1],
            resolved_imports: std::collections::HashMap::new(),
            unresolved_imports: Vec::new(),
            adapter_sites: vec![site],
            resource_graph: None,
            stream_pair_graph: None,
            module_resolutions: Vec::new(),
            reexporter_components: Vec::new(),
            reexporter_resources: Vec::new(),
        };
        let res = <FactStyleGenerator as AdapterGenerator>::generate(&gen_, &merged, &graph);
        assert!(
            res.is_err(),
            "LS-F-27: generate() must reject a cross-encoding async string site"
        );
    }

    #[test]
    fn sr32_has_callback_export_detects_companion() {
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let site = async_lift_site("[async-lift]foo");

        let mut with_cb = empty_merged();
        with_cb.exports.push(crate::merger::MergedExport {
            name: "[callback][async-lift]foo".into(),
            kind: wasm_encoder::ExportKind::Func,
            index: 0,
        });
        assert!(gen_.has_callback_export(&site, &with_cb));

        let without_cb = empty_merged();
        assert!(!gen_.has_callback_export(&site, &without_cb));
    }

    #[test]
    fn sr32_stackful_emitter_handles_no_shim_with_default_results() {
        // With no task.return shim in the empty merged module and an
        // empty caller_type (no results), the emitter should still emit
        // a valid adapter — body just ends. The path is the "no shim,
        // no results" branch (warns via log) and validates that the
        // overall emitter wiring compiles and produces an
        // AdapterFunction without panicking.
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let site = async_lift_site("[async-lift]bar");
        let mut merged = empty_merged();
        // Make resolve_target_function succeed by providing a defined
        // function the site can point at; the emitter doesn't actually
        // require the function to be well-typed for this minimal test.
        merged.functions.push(crate::merger::MergedFunction {
            type_idx: 0,
            body: wasm_encoder::Function::new([]),
            origin: (1, 0, 0),
            synthetic_kind: None,
        });
        merged.types.push(crate::merger::MergedFuncType {
            params: Vec::new(),
            results: Vec::new(),
        });
        merged.function_index_map.insert((1, 0, 0), 0);

        let adapter = gen_
            .generate_async_stackful_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("stackful emitter must succeed for trivial site");
        assert_eq!(
            adapter.name, "$async_stackful_adapter_0_to_1",
            "adapter name must follow the stackful naming convention"
        );
    }

    #[test]
    fn sr32_stackful_emitter_shape_pins_call_drop_globalget() {
        // SR-32 acceptance: with a real shim wired into the merged
        // module, the stackful emitter must produce a body that
        // structurally matches the documented trampoline shape — call
        // the lift function, drop its return, read the result global,
        // end. Pin the wasm opcodes so future refactors that drift
        // away from this shape break the test loudly.
        //
        // Opcodes:
        //   local.get  = 0x20
        //   call       = 0x10
        //   drop       = 0x1A
        //   global.get = 0x23
        //   end        = 0x0B

        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let mut merged = empty_merged();

        // Type 0: () -> i32 — minimal lift signature returning one i32
        // that the stackful trampoline will drop.
        merged.types.push(crate::merger::MergedFuncType {
            params: Vec::new(),
            results: vec![wasm_encoder::ValType::I32],
        });
        // The lift function lives at merged index 0.
        merged.functions.push(crate::merger::MergedFunction {
            type_idx: 0,
            body: wasm_encoder::Function::new([]),
            origin: (1, 0, 0),
            synthetic_kind: None,
        });
        merged.function_index_map.insert((1, 0, 0), 0);

        // A result global at index 7 — the stackful trampoline must
        // emit `global.get 7` followed by the function epilogue.
        // We register it both in async_result_globals (the primary
        // lookup) and in task_return_shims (for the fallback path the
        // emitter consults to recover the result type).
        // The emitter looks up shims by `adapter_func_name`, derived
        // from `export_name.rsplit_once('#')`. When the export has no
        // '#', the lookup uses the full export name verbatim — match
        // that here.
        let lookup_name = "[async-lift]ping".to_string();
        let globals = vec![(7u32, wasm_encoder::ValType::I32)];
        merged
            .async_result_globals
            .insert((1, lookup_name.clone()), globals.clone());
        merged.task_return_shims.insert(
            0,
            crate::merger::TaskReturnShimInfo {
                shim_func: 0,
                result_globals: globals.clone(),
                component_idx: 1,
                import_name: "[task-return]0".into(),
                original_func_name: lookup_name.clone(),
                result_type: None,
            },
        );

        // Site: caller has the same result shape so we hit the
        // push-results-on-stack branch (no retptr), which is the
        // simplest readback the structural pin needs to cover.
        let mut site = async_lift_site("[async-lift]ping");
        site.import_func_type_idx = Some(0);
        site.crosses_memory = false;

        let adapter = gen_
            .generate_async_stackful_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("stackful emitter must succeed");

        let body = adapter.body.into_raw_body();

        assert!(
            body.contains(&0x10),
            "stackful trampoline must emit `call` (0x10) to lift func; \
             body={body:?}",
        );
        assert!(
            body.contains(&0x1A),
            "stackful trampoline must emit `drop` (0x1A) after the lift \
             call (lift result is owned by runtime, not caller); body={body:?}",
        );
        assert!(
            body.contains(&0x23),
            "stackful trampoline must emit `global.get` (0x23) for \
             result readback; body={body:?}",
        );
        assert_eq!(
            body.last(),
            Some(&0x0B),
            "stackful trampoline body must end with `end` (0x0B); \
             body={body:?}",
        );
    }

    fn read_uleb(buf: &[u8]) -> (u64, usize) {
        let mut result: u64 = 0;
        let mut shift = 0;
        let mut consumed = 0;
        for b in buf {
            consumed += 1;
            result |= ((b & 0x7f) as u64) << shift;
            if b & 0x80 == 0 {
                break;
            }
            shift += 7;
        }
        (result, consumed)
    }

    /// #272 STEP-1 differential: confirm whether a CROSS-ENCODING async
    /// string PARAM is silently raw-copied (no transcode) by the async
    /// emitter, transcoded, or rejected. Builds a cross-memory async-lift
    /// site whose caller lowers a string param in UTF-8 while the callee
    /// lifts it in UTF-16 (`pointer_pair_positions=[0]`), then inspects
    /// the emitted body.
    ///
    /// Verdict recorded by the assertions below: the body emits
    /// `memory.copy` (0xFC 0x0A) and contains NO UTF-8↔UTF-16 transcode
    /// loop, i.e. the cross-encoding string crosses memory as raw bytes
    /// reinterpreted under the wrong encoding — verdict (a), CONFIRMED
    /// silent corruption. The post-fix guard test below
    /// (`ls_f_27_async_cross_encoding_string_param_fails_loud`) asserts
    /// this same shape is now rejected with an `AdapterGeneration` error.
    #[test]
    #[ignore = "STEP-1 evidence: pre-fix this asserted raw-copy; post-fix the \
                emitter fails loud (see ls_f_27_* gate). Kept ignored as the \
                documented confirmation record."]
    fn issue_272_step1_async_cross_encoding_param_was_raw_copied() {
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let mut merged = empty_merged();

        // Caller type: (ptr: i32, len: i32) -> () — a lowered string param.
        merged.types.push(crate::merger::MergedFuncType {
            params: vec![wasm_encoder::ValType::I32, wasm_encoder::ValType::I32],
            results: vec![],
        });
        // Lift type: (ptr, len) -> ()
        merged.types.push(crate::merger::MergedFuncType {
            params: vec![wasm_encoder::ValType::I32, wasm_encoder::ValType::I32],
            results: vec![],
        });
        merged.functions.push(crate::merger::MergedFunction {
            type_idx: 1,
            body: wasm_encoder::Function::new([]),
            origin: (1, 0, 0),
            synthetic_kind: None,
        });
        merged.function_index_map.insert((1, 0, 0), 0);
        // callee realloc at idx 1
        merged.functions.push(crate::merger::MergedFunction {
            type_idx: 1,
            body: wasm_encoder::Function::new([]),
            origin: (1, 0, 0),
            synthetic_kind: None,
        });
        merged.realloc_map.insert((1, 0), 1);
        merged.memory_index_map.insert((0, 0, 0), 0);
        merged.memory_index_map.insert((1, 0, 0), 1);

        let mut site = async_lift_site("[async-lift]greet");
        site.from_component = 0;
        site.to_component = 1;
        site.import_func_type_idx = Some(0);
        site.crosses_memory = true;
        // String param at flat position 0; caller UTF-8, callee UTF-16.
        site.requirements.pointer_pair_positions = vec![0];
        site.requirements.param_copy_layouts = vec![crate::resolver::CopyLayout::Bulk {
            byte_multiplier: 1,
            string: false,
            element_align: crate::resolver::natural_align(1),
        }];
        site.requirements.caller_encoding = Some(crate::parser::CanonStringEncoding::Utf8);
        site.requirements.callee_encoding = Some(crate::parser::CanonStringEncoding::Utf16);

        let adapter = gen_
            .generate_async_stackful_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("pre-fix: async emitter raw-copies cross-encoding string");
        let body = adapter.body.into_raw_body();
        let has_memcopy = body.windows(2).any(|w| w == [0xFC, 0x0A]);
        assert!(
            has_memcopy,
            "STEP-1: cross-encoding async string param raw-copied via memory.copy"
        );
    }

    /// Regression test for the cross-memory ptr-pair stackful return
    /// path. Before v0.8.1 this returned an explicit "deferred to
    /// follow-up" error rather than emit wasm. The fix routes through
    /// `emit_ptr_pair_result_writeback` (shared with the callback
    /// path) so the emitter produces the realloc + memory.copy +
    /// retptr write sequence required by SR-12 / SR-17 for cross-
    /// memory string / list<T> returns.
    ///
    /// The byte-scan asserts the body contains the marker opcodes:
    ///   call             = 0x10  (cabi_realloc + lift call)
    ///   memory.copy      = 0xFC 0x0A  (cross-memory copy of the buffer)
    ///   i32.store        = 0x36  (writing new_ptr and len to retptr)
    ///   end              = 0x0B
    #[test]
    fn stackful_ptr_pair_return_emits_realloc_memcopy_retptr_writes() {
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let mut merged = empty_merged();

        // Caller type: (retptr: i32) -> ()
        merged.types.push(crate::merger::MergedFuncType {
            params: vec![wasm_encoder::ValType::I32],
            results: vec![],
        });
        // Lift type: () -> ()
        merged.types.push(crate::merger::MergedFuncType {
            params: vec![],
            results: vec![],
        });

        // Lift function lives in callee (component 1) at merged idx 0.
        merged.functions.push(crate::merger::MergedFunction {
            type_idx: 1,
            body: wasm_encoder::Function::new([]),
            origin: (1, 0, 0),
            synthetic_kind: None,
        });
        merged.function_index_map.insert((1, 0, 0), 0);

        // Caller's cabi_realloc lives at merged idx 1 (defined function).
        merged.functions.push(crate::merger::MergedFunction {
            type_idx: 1,
            body: wasm_encoder::Function::new([]),
            origin: (0, 0, 0),
            synthetic_kind: None,
        });
        merged.realloc_map.insert((0, 0), 1);

        // Two memories: caller at idx 0, callee at idx 1.
        merged.memory_index_map.insert((0, 0, 0), 0);
        merged.memory_index_map.insert((1, 0, 0), 1);

        // Result globals: a (ptr, len) pair both i32, with a String
        // result_type so elem_size = 1.
        let lookup_name = "[async-lift]greet".to_string();
        let globals = vec![
            (20u32, wasm_encoder::ValType::I32),
            (21u32, wasm_encoder::ValType::I32),
        ];
        merged
            .async_result_globals
            .insert((1, lookup_name.clone()), globals.clone());
        merged.task_return_shims.insert(
            0,
            crate::merger::TaskReturnShimInfo {
                shim_func: 0,
                result_globals: globals.clone(),
                component_idx: 1,
                import_name: "[task-return]0".into(),
                original_func_name: lookup_name.clone(),
                result_type: Some(crate::parser::ComponentValType::String),
            },
        );

        // Site: from=0 (caller), to=1 (callee), crosses_memory=true.
        let mut site = async_lift_site("[async-lift]greet");
        site.from_component = 0;
        site.to_component = 1;
        site.import_func_type_idx = Some(0);
        site.crosses_memory = true;

        let adapter = gen_
            .generate_async_stackful_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("stackful emitter must succeed for ptr-pair return");

        let body = adapter.body.into_raw_body();

        // memory.copy is encoded as 0xFC 0x0A followed by dst-mem and
        // src-mem indices. The 2-byte prefix is the deterministic marker.
        let has_memcopy = body.windows(2).any(|w| w == [0xFC, 0x0A]);
        assert!(
            has_memcopy,
            "stackful ptr-pair return must emit memory.copy (0xFC 0x0A) \
             for cross-memory buffer copy; body={body:?}",
        );

        // i32.store is opcode 0x36 — must appear at least twice for
        // the retptr (new_ptr at offset 0, len at offset 4).
        let i32_store_count = body.iter().filter(|&&b| b == 0x36).count();
        assert!(
            i32_store_count >= 2,
            "stackful ptr-pair return must emit >=2 i32.store (0x36) \
             for retptr (new_ptr, len); found {i32_store_count} in body \
             ={body:?}",
        );

        // The body must include a call (0x10) — at minimum the
        // cabi_realloc call inside emit_checked_realloc plus the lift
        // call. >=2 is the spec-required minimum.
        let call_count = body.iter().filter(|&&b| b == 0x10).count();
        assert!(
            call_count >= 2,
            "stackful ptr-pair return must emit >=2 call (0x10) — at \
             least cabi_realloc + lift; found {call_count} in body={body:?}",
        );

        assert_eq!(
            body.last(),
            Some(&0x0B),
            "body must end with `end` (0x0B); body={body:?}",
        );
    }

    // === SR-14 / SR-18 structural adapter fixtures ============================
    //
    // Distinct, non-adjacent merged indices so the two `call` targets and the
    // two memories are unambiguously identifiable in the decoded body.
    const SR_CALLER_MEM: u32 = 0;
    const SR_CALLEE_MEM: u32 = 2;
    const SR_TARGET_FUNC: u32 = 0;
    const SR_CALLEE_REALLOC: u32 = 5;

    /// Build a MergedModule + sync cross-memory AdapterSite that takes the
    /// **params-ptr** convention (caller lowers all params behind a single
    /// pointer into caller memory; the adapter must allocate a buffer in callee
    /// memory, `memory.copy` the buffer across, then call the callee). No
    /// pointer pairs inside the buffer -> the minimal shape: exactly one
    /// `cabi_realloc` call, one bulk `memory.copy`, one callee call.
    fn sr_params_ptr_merged_and_site() -> (crate::merger::MergedModule, crate::resolver::AdapterSite)
    {
        use crate::merger::{MergedFuncType, MergedFunction};
        let mut merged = empty_merged();

        // type 0: caller (params_ptr: i32) -> ()   [lowered params-ptr]
        merged.types.push(MergedFuncType {
            params: vec![wasm_encoder::ValType::I32],
            results: vec![],
        });
        // type 1: callee (params_ptr: i32) -> ()   [lifted params-ptr]
        merged.types.push(MergedFuncType {
            params: vec![wasm_encoder::ValType::I32],
            results: vec![],
        });

        // Defined functions 0..=SR_CALLEE_REALLOC. import_counts.func == 0, so
        // defined_func(i) == functions[i]. Target lives at 0 (callee type 1);
        // the callee realloc lives at 5 (non-adjacent).
        for _ in 0..=SR_CALLEE_REALLOC {
            merged.functions.push(MergedFunction {
                type_idx: 1, // callee params-ptr type; only the target's is read
                body: wasm_encoder::Function::new([]),
                origin: (1, 0, 0),
                synthetic_kind: None,
            });
        }
        // Target export resolves via (to_component, to_module, export_func_idx).
        merged.function_index_map.insert((1, 0, 0), SR_TARGET_FUNC);
        // Caller type resolves via type_index_map[(from_comp, from_mod, local)].
        merged.type_index_map.insert((0, 0, 0), 0);

        // Two distinct memories: caller=0, callee=2.
        merged.memory_index_map.insert((0, 0, 0), SR_CALLER_MEM);
        merged.memory_index_map.insert((1, 0, 0), SR_CALLEE_MEM);
        // Callee cabi_realloc for the cross-memory buffer allocation.
        merged.realloc_map.insert((1, 0), SR_CALLEE_REALLOC);

        let mut site = crate::resolver::AdapterSite {
            from_component: 0,
            from_module: 0,
            import_name: "params-ptr-call".into(),
            import_module: "test:dep/iface".into(),
            import_func_type_idx: Some(0),
            to_component: 1,
            to_module: 0,
            export_name: "params-ptr-call".into(),
            export_func_idx: 0,
            crosses_memory: true,
            is_async_lift: false,
            requirements: Default::default(),
        };
        // A >16-flat-param buffer lives behind one pointer; no inner pointer
        // pairs -> the clean realloc + bulk-copy + call shape.
        site.requirements.params_area_byte_size = Some(64);
        site.requirements.params_area_max_align = 8;

        (merged, site)
    }

    /// Build a MergedModule + sync cross-memory AdapterSite that takes the
    /// **retptr** convention (callee returns a return-area pointer into CALLEE
    /// memory; the adapter copies the return area back to the caller's retptr
    /// buffer in CALLER memory — the REVERSED memory direction of the args
    /// copy). No result pointer pairs -> the bulk return-area copy shape.
    fn sr_retptr_merged_and_site() -> (crate::merger::MergedModule, crate::resolver::AdapterSite) {
        use crate::merger::{MergedFuncType, MergedFunction};
        let mut merged = empty_merged();

        // type 0: caller (retptr: i32) -> ()
        merged.types.push(MergedFuncType {
            params: vec![wasm_encoder::ValType::I32],
            results: vec![],
        });
        // type 1: callee () -> i32  (returns the return-area pointer)
        merged.types.push(MergedFuncType {
            params: vec![],
            results: vec![wasm_encoder::ValType::I32],
        });
        // Target (lifted callee) at merged index 0 (type 1); a caller
        // cabi_realloc at merged index 3 (non-adjacent) for the result buffer.
        const SR_CALLER_REALLOC: u32 = 3;
        for _ in 0..=SR_CALLER_REALLOC {
            merged.functions.push(MergedFunction {
                type_idx: 1,
                body: wasm_encoder::Function::new([]),
                origin: (1, 0, 0),
                synthetic_kind: None,
            });
        }
        merged.function_index_map.insert((1, 0, 0), 0);
        merged.type_index_map.insert((0, 0, 0), 0);
        merged.memory_index_map.insert((0, 0, 0), SR_CALLER_MEM);
        merged.memory_index_map.insert((1, 0, 0), SR_CALLEE_MEM);
        // Caller realloc allocates the copied-back result buffer in caller mem.
        merged.realloc_map.insert((0, 0), SR_CALLER_REALLOC);

        let mut site = crate::resolver::AdapterSite {
            from_component: 0,
            from_module: 0,
            import_name: "retptr-call".into(),
            import_module: "test:dep/iface".into(),
            import_func_type_idx: Some(0),
            to_component: 1,
            to_module: 0,
            export_name: "retptr-call".into(),
            export_func_idx: 0,
            crosses_memory: true,
            is_async_lift: false,
            requirements: Default::default(),
        };
        // retptr convention returning a single `(ptr, len)` string. The result
        // pointer pair drives the directional result path: load ptr/len FROM the
        // callee return area, `memory.copy` the payload callee -> caller, then
        // store the fixed-up (ptr, len) INTO the caller's retptr buffer. This
        // exercises BOTH the reversed `memory.copy` and the reversed
        // `i32.load`(callee) / `i32.store`(caller) directions of SR-14.
        site.requirements.return_area_byte_size = Some(8);
        site.requirements.result_pointer_pair_offsets = vec![0];
        site.requirements.result_copy_layouts = vec![crate::resolver::CopyLayout::Bulk {
            byte_multiplier: 1,
            string: false,
            element_align: crate::resolver::natural_align(1),
        }];
        site.requirements.return_area_slots = vec![crate::resolver::ReturnAreaSlot {
            byte_offset: 0,
            byte_size: 4,
            is_pointer_pair: true,
        }];

        (merged, site)
    }

    /// Decoded, owned view of the operators an adapter body needs for the
    /// SR-14/SR-18 structural checks. Positions are operator indices so
    /// ordering can be asserted. `memory.copy` fields are destructured BY NAME
    /// (`dst_mem` / `src_mem`) — the binary encoding is `0xFC 0x0A <dst> <src>`
    /// (destination first, see the comment at the stackful test above), and
    /// `wasm_encoder`'s constructor lists `src_mem` first, so a positional
    /// decode here would silently assert the REVERSE property.
    struct DecodedAdapter {
        /// (op_index, dst_mem, src_mem)
        memcopies: Vec<(usize, u32, u32)>,
        /// (op_index, function_index)
        calls: Vec<(usize, u32)>,
        /// (op_index, memory_index)
        loads: Vec<(usize, u32)>,
        /// (op_index, memory_index)
        stores: Vec<(usize, u32)>,
    }

    fn decode_adapter(
        site: crate::resolver::AdapterSite,
        merged: crate::merger::MergedModule,
    ) -> DecodedAdapter {
        use wasmparser::Operator;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let empty = std::collections::HashMap::new();
        let adapter = gen_
            .generate_adapter(&site, &merged, 0, &empty, &empty)
            .expect("adapter must generate");
        let raw = adapter.body.into_raw_body();
        let fb = wasmparser::FunctionBody::new(wasmparser::BinaryReader::new(&raw, 0));
        let mut out = DecodedAdapter {
            memcopies: Vec::new(),
            calls: Vec::new(),
            loads: Vec::new(),
            stores: Vec::new(),
        };
        for (i, op) in fb.get_operators_reader().unwrap().into_iter().enumerate() {
            match op.expect("operator") {
                // Destructure by field name — see DecodedAdapter doc comment.
                Operator::MemoryCopy { dst_mem, src_mem } => {
                    out.memcopies.push((i, dst_mem, src_mem))
                }
                Operator::Call { function_index } => out.calls.push((i, function_index)),
                Operator::I32Load { memarg }
                | Operator::I32Load8U { memarg }
                | Operator::I32Load16U { memarg } => {
                    out.loads.push((i, test_memarg_memory(&memarg)))
                }
                Operator::I32Store { memarg }
                | Operator::I32Store8 { memarg }
                | Operator::I32Store16 { memarg } => {
                    out.stores.push((i, test_memarg_memory(&memarg)))
                }
                _ => {}
            }
        }
        out
    }

    /// SR-18 — Adapter instruction ordering (converts the inspection-only
    /// requirement into a mechanically-checked test).
    ///
    /// Requirement: the adapter emits `cabi_realloc` BEFORE `memory.copy`, and
    /// `memory.copy` BEFORE the callee call. Decodes the params-ptr adapter
    /// (alloc callee buffer -> bulk-copy args across -> call callee) and pins
    /// the operator order.
    ///
    /// Teeth: the two `call`s are identified by their DISTINCT, non-adjacent
    /// merged indices (realloc = 5, callee = 0), so a swap can't alias. Moving
    /// the Phase-2 `memory.copy` above the Phase-1 `emit_checked_realloc` in
    /// `emit_params_area_copy`, or moving the callee call ahead of the copy,
    /// reorders these positions -> red.
    #[test]
    fn sr18_adapter_emits_realloc_before_copy_before_call() {
        let (merged, site) = sr_params_ptr_merged_and_site();
        let d = decode_adapter(site, merged);

        // Exactly one bulk copy and exactly two calls (realloc + callee): the
        // minimal no-inner-pointer shape. Guards against a future shape change
        // silently invalidating the ordering literals.
        assert_eq!(
            d.memcopies.len(),
            1,
            "params-ptr adapter must emit exactly one bulk memory.copy; got {:?}",
            d.memcopies
        );
        assert_eq!(
            d.calls.len(),
            2,
            "params-ptr adapter must emit exactly two calls (cabi_realloc + \
             callee); got {:?}",
            d.calls
        );

        let (copy_pos, _dst, _src) = d.memcopies[0];
        let realloc_call = d
            .calls
            .iter()
            .find(|(_, f)| *f == SR_CALLEE_REALLOC)
            .expect("a call to the callee cabi_realloc (fn 5) must be present");
        let target_call = d
            .calls
            .iter()
            .find(|(_, f)| *f == SR_TARGET_FUNC)
            .expect("a call to the callee target (fn 0) must be present");

        assert!(
            realloc_call.0 < copy_pos,
            "SR-18: cabi_realloc (op {}) must precede memory.copy (op {})",
            realloc_call.0,
            copy_pos
        );
        assert!(
            copy_pos < target_call.0,
            "SR-18: memory.copy (op {}) must precede the callee call (op {})",
            copy_pos,
            target_call.0
        );
    }

    /// SR-14 — Correct memory index usage in adapters (structural assertion
    /// complementing the cross-memory runtime differentials in
    /// `wit_bindgen_runtime.rs`).
    ///
    /// Requirement: for arguments, `memory.copy` source = caller memory,
    /// destination = callee memory; for return values the direction is
    /// reversed, and the same directions govern the `i32.load` / `i32.store`
    /// used to read the callee return area and write the caller retptr buffer.
    ///
    /// Args side (params-ptr adapter): the bulk buffer copy is caller -> callee.
    /// Result side (retptr adapter, single `(ptr,len)` string result): the
    /// payload copy is callee -> caller; the ptr/len are LOADED from the callee
    /// return area and STORED into the caller retptr buffer.
    ///
    /// Teeth: memories are asymmetric and non-adjacent (caller = 0, callee = 2)
    /// and the expected indices are literals, NOT re-derived from the
    /// `memory_index_map` the fixture populated. Swapping `src_mem`/`dst_mem` at
    /// fact.rs:6779-6780 (args) or 7491-7493 (result), or using the wrong
    /// `memory_index` on the result load/store, flips a literal -> red.
    #[test]
    fn sr14_adapter_memory_indices_caller_to_callee() {
        // --- Arguments: caller -> callee ---
        let (merged, site) = sr_params_ptr_merged_and_site();
        let args = decode_adapter(site, merged);
        assert_eq!(
            args.memcopies.len(),
            1,
            "params-ptr args adapter must emit exactly one memory.copy; got {:?}",
            args.memcopies
        );
        let (_, dst, src) = args.memcopies[0];
        assert_eq!(
            (src, dst),
            (SR_CALLER_MEM, SR_CALLEE_MEM),
            "SR-14 args: memory.copy source must be caller memory ({SR_CALLER_MEM}) \
             and destination callee memory ({SR_CALLEE_MEM}); got src={src}, dst={dst}"
        );

        // --- Return values: reversed (callee -> caller), incl. load/store ---
        let (merged, site) = sr_retptr_merged_and_site();
        let ret = decode_adapter(site, merged);
        assert_eq!(
            ret.memcopies.len(),
            1,
            "retptr result adapter must emit exactly one payload memory.copy; got {:?}",
            ret.memcopies
        );
        let (_, dst, src) = ret.memcopies[0];
        assert_eq!(
            (src, dst),
            (SR_CALLEE_MEM, SR_CALLER_MEM),
            "SR-14 results: memory.copy direction must be REVERSED — source callee \
             memory ({SR_CALLEE_MEM}), destination caller memory ({SR_CALLER_MEM}); \
             got src={src}, dst={dst}"
        );
        // Every result-area load reads from callee memory; every retptr store
        // writes to caller memory. (Non-empty so the assertion has bite.)
        assert!(
            !ret.loads.is_empty() && !ret.stores.is_empty(),
            "retptr result path must emit i32.load (callee) and i32.store (caller); \
             loads={:?}, stores={:?}",
            ret.loads,
            ret.stores
        );
        assert!(
            ret.loads.iter().all(|(_, m)| *m == SR_CALLEE_MEM),
            "SR-14 results: return-area i32.load must read CALLEE memory \
             ({SR_CALLEE_MEM}); got {:?}",
            ret.loads
        );
        assert!(
            ret.stores.iter().all(|(_, m)| *m == SR_CALLER_MEM),
            "SR-14 results: retptr i32.store must write CALLER memory \
             ({SR_CALLER_MEM}); got {:?}",
            ret.stores
        );
    }

    /// #515: a cross-memory TRANSCODING site (UTF-8 caller -> UTF-16 callee,
    /// string param) with no resolvable callee realloc used to fall back to a
    /// direct call that handed the callee the CALLER's pointer. Refuse.
    #[test]
    fn transcode_cross_memory_without_callee_realloc_is_refused_515() {
        use crate::merger::{MergedFuncType, MergedFunction};
        let mut merged = empty_merged();
        merged.types.push(MergedFuncType {
            params: vec![wasm_encoder::ValType::I32, wasm_encoder::ValType::I32],
            results: vec![],
        });
        merged.functions.push(MergedFunction {
            type_idx: 0,
            body: wasm_encoder::Function::new([]),
            origin: (1, 0, 0),
            synthetic_kind: None,
        });
        merged.function_index_map.insert((1, 0, 0), 0);
        merged.type_index_map.insert((0, 0, 0), 0);
        merged.memory_index_map.insert((0, 0, 0), SR_CALLER_MEM);
        merged.memory_index_map.insert((1, 0, 0), SR_CALLEE_MEM);
        // No realloc anywhere (neither `realloc_map` nor `callee_alloc`).
        let mut site = crate::resolver::AdapterSite {
            from_component: 0,
            from_module: 0,
            import_name: "greet".into(),
            import_module: "test:dep/iface".into(),
            import_func_type_idx: Some(0),
            to_component: 1,
            to_module: 0,
            export_name: "greet".into(),
            export_func_idx: 0,
            crosses_memory: true,
            is_async_lift: false,
            requirements: Default::default(),
        };
        site.requirements.pointer_pair_positions = vec![0];
        site.requirements.param_copy_layouts = vec![crate::resolver::CopyLayout::Bulk {
            byte_multiplier: 1,
            string: false,
            element_align: crate::resolver::natural_align(1),
        }];
        site.requirements.caller_encoding = Some(crate::parser::CanonStringEncoding::Utf8);
        site.requirements.callee_encoding = Some(crate::parser::CanonStringEncoding::Utf16);

        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let empty = std::collections::HashMap::new();
        let err = match gen_.generate_adapter(&site, &merged, 0, &empty, &empty) {
            Ok(_) => panic!("#515: a transcode with no callee realloc must not generate"),
            Err(e) => e.to_string(),
        };
        assert!(
            err.contains("#515") && err.contains("callee `realloc`"),
            "{err}"
        );
    }

    /// #515: the >16-flat-param buffer is a parameter copy; with no callee
    /// realloc the old code called function 0 (here the TARGET) as the allocator.
    #[test]
    fn params_area_without_callee_realloc_is_refused_not_function_zero_515() {
        let (mut merged, site) = sr_params_ptr_merged_and_site();
        merged.realloc_map.clear();
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let empty = std::collections::HashMap::new();
        let err = match gen_.generate_adapter(&site, &merged, 0, &empty, &empty) {
            Ok(_) => panic!("#515: a params-area copy with no callee realloc must not generate"),
            Err(e) => e.to_string(),
        };
        assert!(
            err.contains("#515") && err.contains("callee `realloc`"),
            "{err}"
        );
    }

    /// #515 (F2): a crossing site whose calling module has NO memory (and no
    /// traced lower) used to default `caller_memory` to 0 -- the callee's memory
    /// -- so the site looked same-memory and the gate and every copy were skipped.
    /// `crosses_memory` is the resolver's verdict; with the memory unknown, refuse.
    #[test]
    fn crossing_site_with_unresolved_memory_is_refused_not_same_memory_515() {
        let (mut merged, site) = sr_retptr_merged_and_site();
        assert!(site.crosses_memory);
        merged.memory_index_map.remove(&(0, 0, 0));
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let empty = std::collections::HashMap::new();
        let err = match gen_.generate_adapter(&site, &merged, 0, &empty, &empty) {
            Ok(_) => panic!("#515: an unresolvable caller memory must not look same-memory"),
            Err(e) => e.to_string(),
        };
        assert!(
            err.contains("#515") && err.contains("could not resolve"),
            "{err}"
        );
    }

    /// #515: the realloc named by the `canon lower` (decomposed onto the site)
    /// wins over `realloc_map`, which only knows the module that DEFINES the
    /// allocator -- here the caller module (0) defines none, module 7 does.
    #[test]
    fn caller_realloc_comes_from_the_lower_not_the_calling_module_515() {
        let (mut merged, mut site) = sr_retptr_merged_and_site();
        merged.realloc_map.clear();
        merged.function_index_map.insert((0, 7, 2), 3);
        site.requirements.caller_alloc = Some(crate::resolver::ResolvedAlloc {
            memory: (7, 0),
            realloc: Some((7, 2)),
        });
        merged.memory_index_map.insert((0, 7, 0), SR_CALLER_MEM);
        let decoded = decode_adapter(site, merged);
        assert!(
            decoded.calls.iter().any(|(_, f)| *f == 3),
            "#515: the result copy must allocate with the lower's realloc (merged 3); \
             calls={:?}",
            decoded.calls
        );
    }

    /// #515: a cross-memory result copy with NO resolvable caller realloc must be
    /// refused, never skipped (the old behaviour returned the callee's pointer).
    #[test]
    fn missing_caller_realloc_is_an_error_not_a_skipped_copy_515() {
        let (mut merged, site) = sr_retptr_merged_and_site();
        merged.realloc_map.clear();
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let empty = std::collections::HashMap::new();
        let err = match gen_.generate_adapter(&site, &merged, 0, &empty, &empty) {
            Ok(_) => panic!("#515: an uncopyable result must not generate an adapter"),
            Err(e) => e.to_string(),
        };
        assert!(
            err.contains("#515") && err.contains("caller `realloc`"),
            "{err}"
        );
    }

    /// Build a merged module + async-lift site for a SINGLE top-level
    /// `(ptr, len)` STRING RESULT crossing memory (caller has a retptr param,
    /// the lift returns void and writes the result via task.return globals),
    /// with the given caller/callee canon string encodings — for the #272 inc-3
    /// result-side local-bounds integration tests. The caller type (merged type
    /// 0) has one i32 retptr param, so `caller_param_count == 1`. A
    /// `[callback]` companion export is registered so the CALLBACK emitter
    /// dispatches; the stackful test renames it.
    fn xenc_string_result_merged_and_site(
        caller_enc: crate::parser::CanonStringEncoding,
        callee_enc: crate::parser::CanonStringEncoding,
    ) -> (crate::merger::MergedModule, crate::resolver::AdapterSite) {
        use wasm_encoder::{EntityType, ExportKind, Function, ValType};
        let mut merged = empty_merged();
        // type 0: (retptr: i32) -> () — caller type; one retptr param, void.
        merged.types.push(crate::merger::MergedFuncType {
            params: vec![ValType::I32],
            results: Vec::new(),
        });
        // type 1: () -> i32 — lift (callback-mode packed return).
        merged.types.push(crate::merger::MergedFuncType {
            params: Vec::new(),
            results: vec![ValType::I32],
        });
        // type 2: (i32,i32,i32,i32) -> i32 — cabi_realloc.
        merged.types.push(crate::merger::MergedFuncType {
            params: vec![ValType::I32; 4],
            results: vec![ValType::I32],
        });
        // lift func @ merged 0 (callee component 1).
        merged.functions.push(crate::merger::MergedFunction {
            type_idx: 1,
            body: Function::new([]),
            origin: (1, 0, 0),
            synthetic_kind: None,
        });
        merged.function_index_map.insert((1, 0, 0), 0);
        // caller's cabi_realloc @ merged 1 (caller component 0) — the result
        // writeback reallocs in CALLER memory.
        merged.functions.push(crate::merger::MergedFunction {
            type_idx: 2,
            body: Function::new([]),
            origin: (0, 0, 0),
            synthetic_kind: None,
        });
        merged.realloc_map.insert((0, 0), 1);
        // caller memory = component 0, callee memory = component 1.
        merged.memory_index_map.insert((0, 0, 0), 0);
        merged.memory_index_map.insert((1, 0, 0), 1);

        // Result globals: a (ptr, len) i32 pair with a String result_type so
        // elem_size == 1 (a top-level string result).
        let lookup_name = "[async-lift]greet".to_string();
        let globals = vec![
            (20u32, wasm_encoder::ValType::I32),
            (21u32, wasm_encoder::ValType::I32),
        ];
        merged
            .async_result_globals
            .insert((1, lookup_name.clone()), globals.clone());
        merged.task_return_shims.insert(
            0,
            crate::merger::TaskReturnShimInfo {
                shim_func: 0,
                result_globals: globals.clone(),
                component_idx: 1,
                import_name: "[task-return]0".into(),
                original_func_name: lookup_name.clone(),
                result_type: Some(crate::parser::ComponentValType::String),
            },
        );

        let export_name = "[async-lift]greet";
        merged.exports.push(crate::merger::MergedExport {
            name: format!("[callback]{export_name}"),
            kind: ExportKind::Func,
            index: 0,
        });
        merged.imports.push(crate::merger::MergedImport {
            module: "$root".into(),
            name: "[waitable-set-poll]".into(),
            entity_type: EntityType::Function(0),
            component_idx: None,
        });

        let mut site = async_lift_site(export_name);
        site.from_component = 0;
        site.to_component = 1;
        site.import_func_type_idx = Some(0); // caller type (retptr) → 1 param
        site.crosses_memory = true;
        site.requirements.result_pointer_pair_offsets = vec![0];
        site.requirements.result_copy_layouts = vec![crate::resolver::CopyLayout::Bulk {
            byte_multiplier: 1,
            string: false,
            element_align: crate::resolver::natural_align(1),
        }];
        site.requirements.caller_encoding = Some(caller_enc);
        site.requirements.callee_encoding = Some(callee_enc);
        (merged, site)
    }

    /// #272 inc-3 (integration, callback): the CALLBACK async adapter's
    /// top-level STRING RESULT transcode path must not reference a local past
    /// its declared budget. caller=Utf16, callee=Utf8 ⇒ the RESULT transcode
    /// direction (callee→caller) is Utf8→Utf16, an implemented direction. The
    /// result transcode reuses the param-transcode local block (`l_p2 + 16 ..=
    /// l_p2 + 20`, declared by the budget of 26); this proves it for the REAL
    /// adapter — the budget-bug class inc-1 shipped.
    #[test]
    fn inc3_callback_adapter_result_string_locals_within_budget() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let (merged, site) = xenc_string_result_merged_and_site(
            CanonStringEncoding::Utf16,
            CanonStringEncoding::Utf8,
        );
        let adapter = gen_
            .generate_async_callback_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("callback emitter must succeed for the inc-3 result-string site");
        let cpc = site_caller_param_count(&site, &merged);
        assert_locals_within_budget(adapter.body, cpc, "#272 inc-3 callback result");
    }

    /// #272 inc-3 (integration, stackful): the STACKFUL async adapter's
    /// top-level STRING RESULT transcode path must likewise stay within its
    /// declared budget (18); the result transcode reuses the param-transcode
    /// block `l_scratch + 12 ..= l_scratch + 16`.
    #[test]
    fn inc3_stackful_adapter_result_string_locals_within_budget() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let (mut merged, site) = xenc_string_result_merged_and_site(
            CanonStringEncoding::Utf16,
            CanonStringEncoding::Utf8,
        );
        // The stackful path dispatches on a non-`[callback]` export; rename the
        // companion so `generate_async_stackful_adapter` is under test.
        merged.exports[0].name = site.export_name.clone();
        let adapter = gen_
            .generate_async_stackful_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("stackful emitter must succeed for the inc-3 result-string site");
        let cpc = site_caller_param_count(&site, &merged);
        assert_locals_within_budget(adapter.body, cpc, "#272 inc-3 stackful result");
    }

    /// #272 inc-4c (integration, callback): the CALLBACK async adapter's
    /// top-level latin1 STRING RESULT transcode path must not reference a local
    /// past its declared budget (27). The latin1 result loops reuse the
    /// param-transcode block `transcode_base = l_p2 + 16` with ≤ 6 scratch
    /// (`l_p2 + 16 ..= l_p2 + 21`, offsets 21..=26 — top index offset 26 < 27),
    /// the SAME six the inc-4a/4b PARAM loops occupy, never colliding with the
    /// result-writeback live locals (`l_p2 + 1 ..= l_p2 + 10`). Covers BOTH the
    /// source-latin1 result case (callee=CompactUtf16, caller=Utf16 ⇒ result dir
    /// latin1→utf16, the 4-scratch loop) AND the dest-latin1 result case
    /// (callee=Utf8, caller=CompactUtf16 ⇒ result dir utf8→latin1, the 6-scratch
    /// two-phase loop — the worst case for the budget). Generates the REAL
    /// adapters — the budget-bug class inc-1 shipped.
    #[test]
    fn inc4c_callback_adapter_latin1_result_locals_within_budget() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());

        // Source-latin1 result: callee=CompactUtf16 → caller=Utf16 (4 scratch).
        let (merged_src, site_src) = xenc_string_result_merged_and_site(
            CanonStringEncoding::Utf16,
            CanonStringEncoding::CompactUtf16,
        );
        let adapter_src = gen_
            .generate_async_callback_adapter(&site_src, &with_tr_shim(&merged_src, &site_src))
            .expect("callback emitter must succeed for the inc-4c latin1-source result site");
        let cpc_src = site_caller_param_count(&site_src, &merged_src);
        assert_locals_within_budget(
            adapter_src.body,
            cpc_src,
            "#272 inc-4c callback latin1-source result",
        );

        // Dest-latin1 result: callee=Utf8 → caller=CompactUtf16 (6 scratch, the
        // two-phase tag-producing loop — the budget worst case).
        let (merged_dst, site_dst) = xenc_string_result_merged_and_site(
            CanonStringEncoding::CompactUtf16,
            CanonStringEncoding::Utf8,
        );
        let adapter_dst = gen_
            .generate_async_callback_adapter(&site_dst, &with_tr_shim(&merged_dst, &site_dst))
            .expect("callback emitter must succeed for the inc-4c dest-latin1 result site");
        let cpc_dst = site_caller_param_count(&site_dst, &merged_dst);
        assert_locals_within_budget(
            adapter_dst.body,
            cpc_dst,
            "#272 inc-4c callback dest-latin1 result",
        );
    }

    /// #272 inc-4c (integration, stackful): the STACKFUL async adapter's
    /// top-level latin1 STRING RESULT transcode path must likewise stay within
    /// its declared budget (18). The latin1 result loops reuse `transcode_base =
    /// l_scratch + 12` with ≤ 6 scratch (offsets 12..=17 — top index < 18),
    /// never colliding with the writeback region `l_scratch + 1 ..= l_scratch +
    /// 10`. Covers both the source-latin1 and dest-latin1 result cases.
    #[test]
    fn inc4c_stackful_adapter_latin1_result_locals_within_budget() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());

        // Source-latin1 result: callee=CompactUtf16 → caller=Utf16 (4 scratch).
        let (mut merged_src, site_src) = xenc_string_result_merged_and_site(
            CanonStringEncoding::Utf16,
            CanonStringEncoding::CompactUtf16,
        );
        merged_src.exports[0].name = site_src.export_name.clone();
        let adapter_src = gen_
            .generate_async_stackful_adapter(&site_src, &with_tr_shim(&merged_src, &site_src))
            .expect("stackful emitter must succeed for the inc-4c latin1-source result site");
        let cpc_src = site_caller_param_count(&site_src, &merged_src);
        assert_locals_within_budget(
            adapter_src.body,
            cpc_src,
            "#272 inc-4c stackful latin1-source result",
        );

        // Dest-latin1 result: callee=Utf8 → caller=CompactUtf16 (6 scratch).
        let (mut merged_dst, site_dst) = xenc_string_result_merged_and_site(
            CanonStringEncoding::CompactUtf16,
            CanonStringEncoding::Utf8,
        );
        merged_dst.exports[0].name = site_dst.export_name.clone();
        let adapter_dst = gen_
            .generate_async_stackful_adapter(&site_dst, &with_tr_shim(&merged_dst, &site_dst))
            .expect("stackful emitter must succeed for the inc-4c dest-latin1 result site");
        let cpc_dst = site_caller_param_count(&site_dst, &merged_dst);
        assert_locals_within_budget(
            adapter_dst.body,
            cpc_dst,
            "#272 inc-4c stackful dest-latin1 result",
        );
    }

    /// Build a merged module + async-lift site for a NESTED `list<string>`
    /// RESULT crossing memory (caller has a retptr param, the lift returns void
    /// and writes the result via task.return globals), with the given
    /// caller/callee canon string encodings — for the #272 inc-5a result-side
    /// local-bounds integration tests. Mirrors `xenc_string_result_merged_and_site`
    /// but the result is `list<string>` (`result_type = List(String)`,
    /// `Elements{8, [Bulk{1}]}` layout) so the nested-indirection walk (and, in
    /// the Utf8→Utf16 direction, the inner transcode that runs INSIDE the nested
    /// per-element loop) is exercised on the REAL adapter — the highest-risk
    /// simultaneous-liveness budget case.
    fn xenc_list_string_result_merged_and_site(
        caller_enc: crate::parser::CanonStringEncoding,
        callee_enc: crate::parser::CanonStringEncoding,
    ) -> (crate::merger::MergedModule, crate::resolver::AdapterSite) {
        // Depth-1: outer result = `list<string>` (outer element = `string`).
        xenc_nested_result_merged_and_site(
            caller_enc,
            callee_enc,
            crate::parser::ComponentValType::String,
        )
    }

    /// #286 5d: depth-2 fixture — outer result = `list<list<string>>` (outer
    /// element = `list<string>`), so the writeback recurses one level.
    fn xenc_list_list_string_result_merged_and_site(
        caller_enc: crate::parser::CanonStringEncoding,
        callee_enc: crate::parser::CanonStringEncoding,
    ) -> (crate::merger::MergedModule, crate::resolver::AdapterSite) {
        xenc_nested_result_merged_and_site(
            caller_enc,
            callee_enc,
            crate::parser::ComponentValType::List(Box::new(
                crate::parser::ComponentValType::String,
            )),
        )
    }

    /// Shared fixture: build a merged module + async-lift site whose result is
    /// `list<OUTER_ELEM>`. `outer_elem = string` → `list<string>` (depth-1);
    /// `outer_elem = list<string>` → `list<list<string>>` (depth-2).
    fn xenc_nested_result_merged_and_site(
        caller_enc: crate::parser::CanonStringEncoding,
        callee_enc: crate::parser::CanonStringEncoding,
        outer_elem: crate::parser::ComponentValType,
    ) -> (crate::merger::MergedModule, crate::resolver::AdapterSite) {
        use wasm_encoder::{EntityType, ExportKind, Function, ValType};
        let mut merged = empty_merged();
        // type 0: (retptr: i32) -> () — caller type; one retptr param, void.
        merged.types.push(crate::merger::MergedFuncType {
            params: vec![ValType::I32],
            results: Vec::new(),
        });
        // type 1: () -> i32 — lift (callback-mode packed return).
        merged.types.push(crate::merger::MergedFuncType {
            params: Vec::new(),
            results: vec![ValType::I32],
        });
        // type 2: (i32,i32,i32,i32) -> i32 — cabi_realloc.
        merged.types.push(crate::merger::MergedFuncType {
            params: vec![ValType::I32; 4],
            results: vec![ValType::I32],
        });
        // lift func @ merged 0 (callee component 1).
        merged.functions.push(crate::merger::MergedFunction {
            type_idx: 1,
            body: Function::new([]),
            origin: (1, 0, 0),
            synthetic_kind: None,
        });
        merged.function_index_map.insert((1, 0, 0), 0);
        // caller's cabi_realloc @ merged 1 (caller component 0).
        merged.functions.push(crate::merger::MergedFunction {
            type_idx: 2,
            body: Function::new([]),
            origin: (0, 0, 0),
            synthetic_kind: None,
        });
        merged.realloc_map.insert((0, 0), 1);
        // caller memory = component 0, callee memory = component 1.
        merged.memory_index_map.insert((0, 0, 0), 0);
        merged.memory_index_map.insert((1, 0, 0), 1);

        // The outer result type is `list<outer_elem>`: `list<string>` (depth-1,
        // outer_elem = string) or `list<list<string>>` (depth-2, outer_elem =
        // list<string>). The writeback recurses when the element bears nested
        // pointer indirections.
        let list_string = crate::parser::ComponentValType::List(Box::new(outer_elem));

        // Result globals: a (ptr, len) i32 pair with a `list<string>`
        // result_type so the writeback walks nested indirections.
        let lookup_name = "[async-lift]greet".to_string();
        let globals = vec![
            (20u32, wasm_encoder::ValType::I32),
            (21u32, wasm_encoder::ValType::I32),
        ];
        merged
            .async_result_globals
            .insert((1, lookup_name.clone()), globals.clone());
        merged.task_return_shims.insert(
            0,
            crate::merger::TaskReturnShimInfo {
                shim_func: 0,
                result_globals: globals.clone(),
                component_idx: 1,
                import_name: "[task-return]0".into(),
                original_func_name: lookup_name.clone(),
                result_type: Some(list_string.clone()),
            },
        );

        let export_name = "[async-lift]greet";
        merged.exports.push(crate::merger::MergedExport {
            name: format!("[callback]{export_name}"),
            kind: ExportKind::Func,
            index: 0,
        });
        merged.imports.push(crate::merger::MergedImport {
            module: "$root".into(),
            name: "[waitable-set-poll]".into(),
            entity_type: EntityType::Function(0),
            component_idx: None,
        });

        let mut site = async_lift_site(export_name);
        site.from_component = 0;
        site.to_component = 1;
        site.import_func_type_idx = Some(0); // caller type (retptr) → 1 param
        site.crosses_memory = true;
        site.requirements.result_pointer_pair_offsets = vec![0];
        // `list<string>` lowers to `Elements{element_size: 8, inner: [Bulk{1}]}`.
        site.requirements.result_copy_layouts = vec![crate::resolver::CopyLayout::Elements {
            element_size: 8,
            inner_pointers: vec![crate::resolver::InnerPointer::unconditional(
                0,
                crate::resolver::CopyLayout::Bulk {
                    byte_multiplier: 1,
                    string: false,
                    element_align: crate::resolver::natural_align(1),
                },
            )],
            inner_resources: Vec::new(),
            element_align: crate::resolver::natural_align(8),
        }];
        site.requirements.result_wit_types = vec![list_string];
        site.requirements.caller_encoding = Some(caller_enc);
        site.requirements.callee_encoding = Some(callee_enc);
        (merged, site)
    }

    /// #272 inc-5a (integration, callback): the CALLBACK async adapter's NESTED
    /// `list<string>` RESULT transcode path (callee=Utf8 → caller=Utf16) must not
    /// reference a local past its declared budget (27) under SIMULTANEOUS
    /// liveness — the inner transcode runs INSIDE the nested per-element loop, so
    /// the nested-loop locals (`l_p2 + 5 ..= l_p2 + 10`, offsets 10..=15) AND the
    /// transcode-loop locals (`l_p2 + 16 ..= l_p2 + 20`, offsets 21..=25) are live
    /// at once. They are DISJOINT and the top index (offset 25) < 27. Generates
    /// the REAL adapter for a `list<string>` result site — the budget-bug class
    /// inc-1 shipped, now under the worst-case simultaneous-liveness shape.
    #[test]
    fn inc5a_callback_adapter_nested_result_locals_within_budget() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        // callee=Utf8 → caller=Utf16 ⇒ the RESULT direction transcodes the inner
        // strings (the implemented inc-5a direction).
        let (merged, site) = xenc_list_string_result_merged_and_site(
            CanonStringEncoding::Utf16,
            CanonStringEncoding::Utf8,
        );
        let adapter = gen_
            .generate_async_callback_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("callback emitter must succeed for the inc-5a list<string> result site");
        let cpc = site_caller_param_count(&site, &merged);
        assert_locals_within_budget(adapter.body, cpc, "#272 inc-5a callback nested result");
    }

    /// #272 inc-5a (integration, stackful): the STACKFUL async adapter's NESTED
    /// `list<string>` RESULT transcode path must likewise stay within its declared
    /// budget (18) under simultaneous liveness — nested loop `l_scratch + 5 ..=
    /// l_scratch + 10` (offsets 5..=10) vs transcode `l_scratch + 12 ..= l_scratch
    /// + 16` (offsets 12..=16), DISJOINT, top index (offset 16) < 18.
    #[test]
    fn inc5a_stackful_adapter_nested_result_locals_within_budget() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let (mut merged, site) = xenc_list_string_result_merged_and_site(
            CanonStringEncoding::Utf16,
            CanonStringEncoding::Utf8,
        );
        // The stackful path dispatches on a non-`[callback]` export; rename the
        // companion so `generate_async_stackful_adapter` is under test.
        merged.exports[0].name = site.export_name.clone();
        let adapter = gen_
            .generate_async_stackful_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("stackful emitter must succeed for the inc-5a list<string> result site");
        let cpc = site_caller_param_count(&site, &merged);
        assert_locals_within_budget(adapter.body, cpc, "#272 inc-5a stackful nested result");
    }

    /// #286 5d (integration, callback): the CALLBACK async adapter's DEPTH-2
    /// `list<list<string>>` RESULT recursion must stay within the grown budget
    /// (28) under simultaneous liveness — depth-0 loop (offsets 10..=15), depth-1
    /// recursion loop (offsets 16..=21), and the shared leaf transcode
    /// (`l_p2 + 17 ..= l_p2 + 22`, offsets 22..=27) all live at once, DISJOINT,
    /// top index offset 27 < 28. Generates the REAL adapter — the budget-bug
    /// class (unknown-local overflow AND valid-but-wrong local-reuse collision)
    /// the synthetic loop oracle cannot reach.
    #[test]
    fn d5d_callback_adapter_depth2_nested_result_within_budget() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let (merged, site) = xenc_list_list_string_result_merged_and_site(
            CanonStringEncoding::Utf16,
            CanonStringEncoding::Utf8,
        );
        let adapter = gen_
            .generate_async_callback_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("callback emitter must succeed for the #286 5d list<list<string>> result");
        let cpc = site_caller_param_count(&site, &merged);
        assert_locals_within_budget(adapter.body, cpc, "#286 5d callback depth-2 nested result");
    }

    /// #286 5d (integration, stackful): the STACKFUL adapter's DEPTH-2
    /// `list<list<string>>` RESULT recursion must stay within the grown budget
    /// (23) — depth-0 loop (offsets 5..=10), depth-1 recursion loop (offsets
    /// 11..=16), shared leaf transcode (`l_scratch + 17 ..= l_scratch + 22`,
    /// offsets 17..=22), DISJOINT, top index offset 22 < 23. Generates the REAL
    /// adapter.
    #[test]
    fn d5d_stackful_adapter_depth2_nested_result_within_budget() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let (mut merged, site) = xenc_list_list_string_result_merged_and_site(
            CanonStringEncoding::Utf16,
            CanonStringEncoding::Utf8,
        );
        merged.exports[0].name = site.export_name.clone();
        let adapter = gen_
            .generate_async_stackful_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("stackful emitter must succeed for the #286 5d list<list<string>> result");
        let cpc = site_caller_param_count(&site, &merged);
        assert_locals_within_budget(adapter.body, cpc, "#286 5d stackful depth-2 nested result");
    }

    /// #286 5d guard (POSITIVE): a DEPTH-2 `list<list<string>>` RESULT in the
    /// callee=Utf8 → caller=Utf16 direction is now ALLOWED — the emitter recurses
    /// one level and transcodes the deepest strings.
    #[test]
    fn d5d_async_nested_list_list_string_result_allowed() {
        use crate::parser::CanonStringEncoding;
        let (_merged, site) = xenc_list_list_string_result_merged_and_site(
            CanonStringEncoding::Utf16,
            CanonStringEncoding::Utf8,
        );
        FactStyleGenerator::guard_async_cross_encoding_strings(&site)
            .expect("#286 5d: a depth-2 list<list<string>> result (Utf8 → Utf16) must be ALLOWED");
    }

    /// #286 5d guard (NEGATIVE — allow-set ≡ transcode-set): a DEPTH-2
    /// `list<list<u8>>` RESULT must STAY FAIL-LOUD — the deepest leaf is a
    /// `list<u8>` (binary, raw-copied, never transcoded), so the recursion guard
    /// rejects it and the adapter must not be generated for cross-encoding.
    #[test]
    fn d5d_async_nested_list_list_u8_result_fail_loud() {
        use crate::parser::{CanonStringEncoding, ComponentValType, PrimitiveValType};
        let (_merged, site) = xenc_nested_result_merged_and_site(
            CanonStringEncoding::Utf16,
            CanonStringEncoding::Utf8,
            ComponentValType::List(Box::new(ComponentValType::Primitive(PrimitiveValType::U8))),
        );
        assert!(
            FactStyleGenerator::guard_async_cross_encoding_strings(&site).is_err(),
            "#286 5d: a depth-2 list<list<u8>> result must stay FAIL-LOUD (deepest leaf \
             is binary list<u8>, never transcoded)"
        );
    }

    /// #286 5d guard (NEGATIVE — depth bound): a DEPTH-3
    /// `list<list<list<string>>>` RESULT must STAY FAIL-LOUD — the emitter
    /// recurses exactly one level and the async-adapter budget is sized for
    /// depth-2; the guard must not widen past what the emitter+budget support.
    #[test]
    fn d5d_async_nested_depth3_result_fail_loud() {
        use crate::parser::{CanonStringEncoding, ComponentValType};
        let depth2 = ComponentValType::List(Box::new(ComponentValType::List(Box::new(
            ComponentValType::String,
        ))));
        let (_merged, site) = xenc_nested_result_merged_and_site(
            CanonStringEncoding::Utf16,
            CanonStringEncoding::Utf8,
            depth2, // outer_elem = list<list<string>> ⇒ result = list<list<list<string>>>
        );
        assert!(
            FactStyleGenerator::guard_async_cross_encoding_strings(&site).is_err(),
            "#286 5d: a depth-3 list<list<list<string>>> result must stay FAIL-LOUD \
             (emitter recurses one level; budget sized for depth-2)"
        );
    }

    /// #272 inc-5a guard: a NESTED `list<string>` RESULT in the callee=Utf8 →
    /// caller=Utf16 direction is now ALLOWED (the emitter transcodes its inner
    /// strings). The guard must NOT fail loud.
    #[test]
    fn inc5a_async_nested_list_string_result_utf8_to_utf16_allowed() {
        use crate::parser::CanonStringEncoding;
        let (_merged, site) = xenc_list_string_result_merged_and_site(
            CanonStringEncoding::Utf16, // caller READS Utf16
            CanonStringEncoding::Utf8,  // callee PRODUCES Utf8
        );
        FactStyleGenerator::guard_async_cross_encoding_strings(&site).expect(
            "#272 inc-5a: a nested list<string> result in callee=Utf8 → caller=Utf16 \
             must be ALLOWED (the emitter transcodes the inner strings)",
        );
    }

    /// #272 inc-5a guard (NEGATIVE — blocker): a NESTED `list<u8>` RESULT (here a
    /// `list<list<u8>>`) must stay FAIL-LOUD even in the Utf8 → Utf16 direction:
    /// a nested `list<u8>` is `is_string == false`, so it is raw-copied, NOT
    /// transcoded — the guard's allow-set must not widen to it (no allow-but-raw-
    /// copy gap). The guard consults the SAME `collect_indirections` string-ness
    /// signal as the emitter, so it correctly rejects this.
    #[test]
    fn inc5a_async_nested_list_u8_result_not_transcoded() {
        use crate::parser::{CanonStringEncoding, ComponentValType, PrimitiveValType};
        let (_merged, mut site) = xenc_list_string_result_merged_and_site(
            CanonStringEncoding::Utf16,
            CanonStringEncoding::Utf8,
        );
        // Replace the result with `list<list<u8>>` — the inner element is
        // `list<u8>` (is_string == false). The lowered layout is identical to a
        // `list<string>` outer shape's at the descriptor level (Elements with an
        // inner byte-granular pointer), proving the guard cannot rely on layout
        // alone and must consult the WIT string-ness signal.
        let list_list_u8 = ComponentValType::List(Box::new(ComponentValType::List(Box::new(
            ComponentValType::Primitive(PrimitiveValType::U8),
        ))));
        site.requirements.result_wit_types = vec![list_list_u8];
        // Outer element is `list<u8>` ⇒ element_size 4 (a (ptr,len) pair lowering
        // is still Elements with an inner Bulk{1}); the descriptor is byte-granular
        // at the inner level exactly like list<string>.
        site.requirements.result_copy_layouts = vec![crate::resolver::CopyLayout::Elements {
            element_size: 8,
            inner_pointers: vec![crate::resolver::InnerPointer::unconditional(
                0,
                crate::resolver::CopyLayout::Bulk {
                    byte_multiplier: 1,
                    string: false,
                    element_align: crate::resolver::natural_align(1),
                },
            )],
            inner_resources: Vec::new(),
            element_align: crate::resolver::natural_align(8),
        }];
        let err = FactStyleGenerator::guard_async_cross_encoding_strings(&site)
            .expect_err("#272 inc-5a: a nested list<u8> result must stay FAIL-LOUD");
        assert!(
            matches!(err, crate::Error::AdapterGeneration(_)),
            "expected AdapterGeneration fail-loud for nested list<u8>, got {err:?}"
        );
    }

    /// #272 inc-5b guard: the FIVE remaining nested `list<string>` RESULT
    /// directions (everything except inc-5a's callee=Utf8 → caller=Utf16) are now
    /// ALLOWED — `emit_patch_nested_indirections` transcodes the inner strings in
    /// all six directions, so the guard allow-set widens in lockstep. Each
    /// `(caller_enc, callee_enc)` pair below is a result direction the emitter now
    /// handles; the guard must NOT fail loud on any of them.
    #[test]
    fn inc5b_async_nested_list_string_result_all_remaining_directions_allowed() {
        use crate::parser::CanonStringEncoding as E;
        // (caller READS, callee PRODUCES) — the result direction is callee → caller.
        let dirs = [
            (E::Utf8, E::Utf16),         // callee Utf16 → caller Utf8
            (E::Utf16, E::CompactUtf16), // callee CompactUtf16 → caller Utf16
            (E::Utf8, E::CompactUtf16),  // callee CompactUtf16 → caller Utf8
            (E::CompactUtf16, E::Utf8),  // callee Utf8 → caller CompactUtf16
            (E::CompactUtf16, E::Utf16), // callee Utf16 → caller CompactUtf16
        ];
        for (caller_enc, callee_enc) in dirs {
            let (_merged, site) = xenc_list_string_result_merged_and_site(caller_enc, callee_enc);
            FactStyleGenerator::guard_async_cross_encoding_strings(&site).unwrap_or_else(|e| {
                panic!(
                    "#272 inc-5b: nested list<string> result direction \
                     (callee={callee_enc:?} → caller={caller_enc:?}) must be ALLOWED, got {e:?}"
                )
            });
        }
    }

    /// #272 inc-5a guard (NEGATIVE — nested PARAM): a nested `list<string>` PARAM
    /// (as opposed to a result) stays FAIL-LOUD — inc-5a only extends the RESULT
    /// side; nested params remain raw-copied / fail-loud.
    #[test]
    fn inc5a_async_nested_list_string_param_still_fails_loud() {
        use crate::parser::CanonStringEncoding;
        let mut site = async_lift_site("[async-lift]take");
        site.from_component = 0;
        site.to_component = 1;
        site.crosses_memory = true;
        // A nested `list<string>` PARAM: top-level Elements{8} with an inner
        // Bulk{1} string. Param direction utf8→utf16 (an implemented TOP-LEVEL
        // direction) — but NESTED params are not implemented, so it must fail.
        site.requirements.pointer_pair_positions = vec![0];
        site.requirements.param_copy_layouts = vec![crate::resolver::CopyLayout::Elements {
            element_size: 8,
            inner_pointers: vec![crate::resolver::InnerPointer::unconditional(
                0,
                crate::resolver::CopyLayout::Bulk {
                    byte_multiplier: 1,
                    string: false,
                    element_align: crate::resolver::natural_align(1),
                },
            )],
            inner_resources: Vec::new(),
            element_align: crate::resolver::natural_align(8),
        }];
        site.requirements.caller_encoding = Some(CanonStringEncoding::Utf8);
        site.requirements.callee_encoding = Some(CanonStringEncoding::Utf16);
        let err = FactStyleGenerator::guard_async_cross_encoding_strings(&site).expect_err(
            "#272 inc-5a: a nested list<string> PARAM must stay FAIL-LOUD (inc-5a \
             extends only the RESULT side)",
        );
        assert!(
            matches!(err, crate::Error::AdapterGeneration(_)),
            "expected AdapterGeneration fail-loud for nested param, got {err:?}"
        );
    }

    /// #272 inc-5b guard (NEGATIVE — blocker, all directions): a nested
    /// `list<u8>` RESULT (`list<list<u8>>`) stays FAIL-LOUD in EVERY result
    /// direction — a `list<u8>` inner is `is_string == false`, so it is
    /// raw-copied (never transcoded) by `emit_patch_nested_indirections`; the
    /// guard must reject it regardless of encoding direction so the allow-set
    /// equals the transcode-set. inc-5a proved only utf8→utf16; this covers the
    /// five inc-5b directions too.
    #[test]
    fn inc5b_async_nested_list_u8_result_not_transcoded_all_directions() {
        use crate::parser::{CanonStringEncoding as E, ComponentValType, PrimitiveValType};
        let dirs = [
            (E::Utf16, E::Utf8),         // utf8 → utf16
            (E::Utf8, E::Utf16),         // utf16 → utf8
            (E::Utf16, E::CompactUtf16), // latin1 → utf16
            (E::Utf8, E::CompactUtf16),  // latin1 → utf8
            (E::CompactUtf16, E::Utf8),  // utf8 → latin1
            (E::CompactUtf16, E::Utf16), // utf16 → latin1
        ];
        for (caller_enc, callee_enc) in dirs {
            let (_merged, mut site) =
                xenc_list_string_result_merged_and_site(caller_enc, callee_enc);
            // Replace the result with `list<list<u8>>` — inner `list<u8>`
            // (is_string == false). Same lowered descriptor as `list<string>`.
            let list_list_u8 = ComponentValType::List(Box::new(ComponentValType::List(Box::new(
                ComponentValType::Primitive(PrimitiveValType::U8),
            ))));
            site.requirements.result_wit_types = vec![list_list_u8];
            site.requirements.result_copy_layouts = vec![crate::resolver::CopyLayout::Elements {
                element_size: 8,
                inner_pointers: vec![crate::resolver::InnerPointer::unconditional(
                    0,
                    crate::resolver::CopyLayout::Bulk {
                        byte_multiplier: 1,
                        string: false,
                        element_align: crate::resolver::natural_align(1),
                    },
                )],
                inner_resources: Vec::new(),
                element_align: crate::resolver::natural_align(8),
            }];
            let err = FactStyleGenerator::guard_async_cross_encoding_strings(&site).unwrap_err();
            assert!(
                matches!(err, crate::Error::AdapterGeneration(_)),
                "#272 inc-5b: nested list<u8> result (callee={callee_enc:?} → \
                 caller={caller_enc:?}) must stay FAIL-LOUD, got {err:?}"
            );
        }
    }

    /// #272 inc-5b (integration, callback — the 6-SCRATCH case): the CALLBACK
    /// async adapter's NESTED `list<string>` RESULT transcode path for a
    /// DEST-LATIN1 direction (callee=Utf16 → caller=CompactUtf16, the widest
    /// 6-scratch inner loop) must stay within its declared budget (27) under
    /// SIMULTANEOUS liveness — the nested-loop locals (`l_p2 + 5 ..= l_p2 + 10`,
    /// offsets 10..=15) AND the 6 transcode-loop locals (`l_p2 + 16 ..= l_p2 +
    /// 21`, offsets 21..=26) are live at once. DISJOINT; top index offset 26 < 27.
    #[test]
    fn inc5b_callback_adapter_nested_result_dest_latin1_locals_within_budget() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        // callee=Utf16 → caller=CompactUtf16 ⇒ the dest-latin1 6-scratch loop.
        let (merged, site) = xenc_list_string_result_merged_and_site(
            CanonStringEncoding::CompactUtf16,
            CanonStringEncoding::Utf16,
        );
        let adapter = gen_
            .generate_async_callback_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("callback emitter must succeed for the inc-5b dest-latin1 result site");
        let cpc = site_caller_param_count(&site, &merged);
        assert_locals_within_budget(
            adapter.body,
            cpc,
            "#272 inc-5b callback nested result dest-latin1",
        );
    }

    /// #272 inc-5b (integration, stackful — the 6-SCRATCH case): the STACKFUL
    /// async adapter's NESTED `list<string>` RESULT transcode for a DEST-LATIN1
    /// direction must stay within its declared budget (18) under simultaneous
    /// liveness — nested loop `l_scratch + 5 ..= l_scratch + 10` (offsets 5..=10)
    /// vs 6 transcode locals `l_scratch + 12 ..= l_scratch + 17` (offsets
    /// 12..=17), DISJOINT, top index offset 17 < 18.
    #[test]
    fn inc5b_stackful_adapter_nested_result_dest_latin1_locals_within_budget() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let (mut merged, site) = xenc_list_string_result_merged_and_site(
            CanonStringEncoding::CompactUtf16,
            CanonStringEncoding::Utf16,
        );
        // Rename the companion export so the stackful path is under test.
        merged.exports[0].name = site.export_name.clone();
        let adapter = gen_
            .generate_async_stackful_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("stackful emitter must succeed for the inc-5b dest-latin1 result site");
        let cpc = site_caller_param_count(&site, &merged);
        assert_locals_within_budget(
            adapter.body,
            cpc,
            "#272 inc-5b stackful nested result dest-latin1",
        );
    }

    /// Regression test for the alignment-padding bug surfaced by the
    /// v0.8.0 pre-release Mythos delta-pass on adapter/fact.rs.
    ///
    /// The stackful and callback emitters both advance the retptr
    /// write offset by only the flat size of each result global (4 or
    /// 8 bytes) without aligning up to the next field's natural
    /// alignment. For a result whose flat lowering contains
    /// `[I32, I64]` (record `{u32, u64}`, tuple `(s32, s64)`,
    /// `result<u64, u32>`, etc.), the canonical-ABI offset of the i64
    /// is 8 (i32 at 0, 4 bytes padding, i64 at 8 — record size 16).
    /// The emitter produced 4. Callers reading the retptr per CABI
    /// see stale/zero bytes for the high-order field.
    ///
    /// Hazard: H-4 (canonical ABI lowering mismatch). Maps to UCA-A-13
    /// generically — the stated context is "variants with i64/f64
    /// payload" but any aggregate whose flat lowering interleaves
    /// 4-byte and 8-byte fields realises the same defect.
    ///
    /// Engines treat MemArg `align` as a hint, so this is silent data
    /// corruption with no trap.
    #[test]
    fn cabi_alignment_stackful_retptr_writes_i64_at_offset_8() {
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let mut merged = empty_merged();

        // Caller type: (retptr: i32) -> ()
        merged.types.push(crate::merger::MergedFuncType {
            params: vec![wasm_encoder::ValType::I32],
            results: vec![],
        });
        // Lift type: () -> ()
        merged.types.push(crate::merger::MergedFuncType {
            params: vec![],
            results: vec![],
        });
        merged.functions.push(crate::merger::MergedFunction {
            type_idx: 1,
            body: wasm_encoder::Function::new([]),
            origin: (1, 0, 0),
            synthetic_kind: None,
        });
        merged.function_index_map.insert((1, 0, 0), 0);

        let lookup_name = "[async-lift]mixed".to_string();
        let globals = vec![
            (10u32, wasm_encoder::ValType::I32),
            (11u32, wasm_encoder::ValType::I64),
        ];
        merged
            .async_result_globals
            .insert((1, lookup_name.clone()), globals.clone());
        merged.task_return_shims.insert(
            0,
            crate::merger::TaskReturnShimInfo {
                shim_func: 0,
                result_globals: globals.clone(),
                component_idx: 1,
                import_name: "[task-return]0".into(),
                original_func_name: lookup_name.clone(),
                result_type: None,
            },
        );

        let mut site = async_lift_site("[async-lift]mixed");
        site.import_func_type_idx = Some(0);
        site.crosses_memory = false;

        let adapter = gen_
            .generate_async_stackful_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("stackful emitter must succeed");

        let raw = adapter.body.into_raw_body();

        // i64.store opcode is 0x37 followed by LEB align then LEB offset.
        let mut i = 0;
        let mut found_offset: Option<u64> = None;
        while i < raw.len() {
            if raw[i] == 0x37 {
                let (_align, n1) = read_uleb(&raw[i + 1..]);
                let (offset, _n2) = read_uleb(&raw[i + 1 + n1..]);
                found_offset = Some(offset);
                break;
            }
            i += 1;
        }

        let offset = found_offset.expect("body must contain i64.store");
        assert_eq!(
            offset, 8,
            "i64 result must store at CABI-aligned offset 8 for record \
             {{i32, i64}} (i32 at 0, 4 bytes padding, i64 at 8); emitter \
             produced offset {offset} — callers reading retptr per CABI \
             would see stale bytes",
        );
    }

    /// LS-N verification gate convention alias. Pins LS-A-10
    /// (async-lift retptr writeback skips CABI alignment padding)
    /// via the discoverable `ls_a_10_*` name. Same body as the
    /// pre-existing `cabi_alignment_stackful_retptr_writes_i64_at_offset_8`
    /// regression test.
    #[test]
    fn ls_a_10_cabi_align_retptr_writeback() {
        cabi_alignment_stackful_retptr_writes_i64_at_offset_8();
    }

    /// LS-A-9: `generate_async_callback_adapter` must dispatch
    /// `[waitable-set-poll]` on **both** `WAIT (2)` and `POLL (3)`.
    /// The pre-fix `if code == WAIT` branch let POLL fall through to
    /// the YIELD path, which sent `(EVENT_NONE, 0, 0)` to `[callback]`
    /// and dropped any event the host had ready — silent semantic
    /// drift between fused and composed modules with no host trap.
    ///
    /// Asserts the WAIT/POLL OR-pattern is present in the emitted
    /// adapter body: the byte sequence
    ///
    ///     local.get l_code (0x20 <leb128>)
    ///     i32.const WAIT=2 (0x41 0x02)
    ///     i32.eq           (0x46)
    ///     local.get l_code (0x20 <leb128>)
    ///     i32.const POLL=3 (0x41 0x03)
    ///     i32.eq           (0x46)
    ///     i32.or           (0x72)
    ///
    /// Pin-by-substring is robust against unrelated body changes
    /// (locals layout, surrounding control flow) — what we care about
    /// is that `i32.const 2 / i32.eq / i32.const 3 / i32.eq / i32.or`
    /// appears in that order somewhere in the loop body.
    /// Regression for #272 inc-1 (integration, not just loop logic): the
    /// callback async adapter's UTF-8→UTF-16 string-param transcode path must
    /// not reference a local past its declared budget. As shipped, the budget
    /// was 22 (top addressable local `caller_params + 21`) but the transcode
    /// loop reaches `caller_params + 25`, so the generated callback adapter
    /// failed wasm validation ("unknown local 24") for exactly the inc-1 case.
    /// An adversarial Mythos pass found this: the runtime oracle drives the
    /// transcode *emitter* via a synthetic module with a large-enough local
    /// block, so it never exercised the real callback adapter's budget. This
    /// generates the REAL callback adapter for the inc-1 site and asserts every
    /// referenced local is addressable (params + declared locals).
    #[test]
    fn inc1_callback_adapter_transcode_locals_within_budget() {
        use wasm_encoder::{EntityType, ExportKind, Function, ValType};
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let mut merged = empty_merged();
        // type 0: () -> i32 (lift, callback-mode packed return).
        merged.types.push(crate::merger::MergedFuncType {
            params: Vec::new(),
            results: vec![ValType::I32],
        });
        // type 1: (i32, i32) -> () — caller type, one (ptr,len) string param.
        merged.types.push(crate::merger::MergedFuncType {
            params: vec![ValType::I32, ValType::I32],
            results: Vec::new(),
        });
        // type 2: (i32,i32,i32,i32) -> i32 — cabi_realloc.
        merged.types.push(crate::merger::MergedFuncType {
            params: vec![ValType::I32; 4],
            results: vec![ValType::I32],
        });
        // lift func @ merged 0, realloc func @ merged 1.
        merged.functions.push(crate::merger::MergedFunction {
            type_idx: 0,
            body: Function::new([]),
            origin: (1, 0, 0),
            synthetic_kind: None,
        });
        merged.function_index_map.insert((1, 0, 0), 0);
        merged.functions.push(crate::merger::MergedFunction {
            type_idx: 2,
            body: Function::new([]),
            origin: (1, 0, 1),
            synthetic_kind: None,
        });
        merged.realloc_map.insert((1, 0), 1);
        // caller memory = component 0, callee memory = component 1.
        merged.memory_index_map.insert((0, 0, 0), 0);
        merged.memory_index_map.insert((1, 0, 0), 1);
        let export_name = "[async-lift]greet";
        merged.exports.push(crate::merger::MergedExport {
            name: format!("[callback]{export_name}"),
            kind: ExportKind::Func,
            index: 0,
        });
        merged.imports.push(crate::merger::MergedImport {
            module: "$root".into(),
            name: "[waitable-set-poll]".into(),
            entity_type: EntityType::Function(0),
            component_idx: None,
        });

        let mut site = async_lift_site(export_name);
        site.from_component = 0;
        site.to_component = 1;
        site.import_func_type_idx = Some(1); // caller type (i32,i32) → 2 params
        site.crosses_memory = true;
        site.requirements.pointer_pair_positions = vec![0];
        site.requirements.param_copy_layouts = vec![crate::resolver::CopyLayout::Bulk {
            byte_multiplier: 1,
            string: false,
            element_align: crate::resolver::natural_align(1),
        }];
        site.requirements.caller_encoding = Some(crate::parser::CanonStringEncoding::Utf8);
        site.requirements.callee_encoding = Some(crate::parser::CanonStringEncoding::Utf16);

        let adapter = gen_
            .generate_async_callback_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("callback emitter must succeed for the inc-1 utf8→utf16 string-param site");

        let caller_param_count = 2u32; // type 1 has two i32 params
        let raw = adapter.body.into_raw_body();
        let fb = wasmparser::FunctionBody::new(wasmparser::BinaryReader::new(&raw, 0));
        let mut declared = 0u32;
        for lp in fb.get_locals_reader().expect("locals reader") {
            let (count, _ty) = lp.expect("local pair");
            declared += count;
        }
        let total_locals = caller_param_count + declared;
        let mut max_idx = 0u32;
        let mut found = false;
        for op in fb.get_operators_reader().expect("ops reader") {
            match op.expect("operator") {
                wasmparser::Operator::LocalGet { local_index }
                | wasmparser::Operator::LocalSet { local_index }
                | wasmparser::Operator::LocalTee { local_index } => {
                    found = true;
                    max_idx = max_idx.max(local_index);
                }
                _ => {}
            }
        }
        assert!(found, "adapter body should reference locals");
        assert!(
            max_idx < total_locals,
            "#272 inc-1: callback adapter references local {max_idx} but only \
             {total_locals} are addressable ({caller_param_count} params + \
             {declared} declared) — transcode locals overflow the budget",
        );
    }

    /// Build a merged module + async-lift site for a `list<string>` PARAM
    /// crossing memory (caller type has one (ptr,len) pair for the outer list),
    /// with the given caller/callee canon string encodings — for the #272
    /// inc-5c-a PARAM-side nested-copy + local-bounds integration tests. Mirrors
    /// `xenc_string_param_merged_and_site` but the param is `list<string>`
    /// (`param_wit_type = List(String)`, `Elements{8, [Bulk{1}]}` layout) so the
    /// PARAM nested-indirection walk (and, in the Utf8→Utf16 direction, the inner
    /// transcode that runs INSIDE the nested per-element loop) is exercised on
    /// the REAL adapter — the param-side mirror of the inc-5a result builder.
    fn xenc_list_string_param_merged_and_site(
        caller_enc: crate::parser::CanonStringEncoding,
        callee_enc: crate::parser::CanonStringEncoding,
    ) -> (crate::merger::MergedModule, crate::resolver::AdapterSite) {
        // Depth-1: outer param = `list<string>` (outer element = `string`).
        xenc_nested_param_merged_and_site(
            caller_enc,
            callee_enc,
            crate::parser::ComponentValType::String,
        )
    }

    /// #286 5d: depth-2 fixture — outer param = `list<list<string>>` (outer
    /// element = `list<string>`), so `emit_param_nested_indirections` recurses.
    fn xenc_list_list_string_param_merged_and_site(
        caller_enc: crate::parser::CanonStringEncoding,
        callee_enc: crate::parser::CanonStringEncoding,
    ) -> (crate::merger::MergedModule, crate::resolver::AdapterSite) {
        xenc_nested_param_merged_and_site(
            caller_enc,
            callee_enc,
            crate::parser::ComponentValType::List(Box::new(
                crate::parser::ComponentValType::String,
            )),
        )
    }

    /// Shared fixture: build a merged module + async-lift site whose PARAM is
    /// `list<OUTER_ELEM>`. `outer_elem = string` → `list<string>` (depth-1);
    /// `outer_elem = list<string>` → `list<list<string>>` (depth-2).
    fn xenc_nested_param_merged_and_site(
        caller_enc: crate::parser::CanonStringEncoding,
        callee_enc: crate::parser::CanonStringEncoding,
        outer_elem: crate::parser::ComponentValType,
    ) -> (crate::merger::MergedModule, crate::resolver::AdapterSite) {
        use wasm_encoder::{EntityType, ExportKind, Function, ValType};
        let mut merged = empty_merged();
        // type 0: () -> i32 (lift, callback-mode packed return).
        merged.types.push(crate::merger::MergedFuncType {
            params: Vec::new(),
            results: vec![ValType::I32],
        });
        // type 1: (i32, i32) -> () — caller type, one (ptr,len) for the outer
        // `list<string>` param.
        merged.types.push(crate::merger::MergedFuncType {
            params: vec![ValType::I32, ValType::I32],
            results: Vec::new(),
        });
        // type 2: (i32,i32,i32,i32) -> i32 — cabi_realloc.
        merged.types.push(crate::merger::MergedFuncType {
            params: vec![ValType::I32; 4],
            results: vec![ValType::I32],
        });
        // lift func @ merged 0, callee realloc @ merged 1.
        merged.functions.push(crate::merger::MergedFunction {
            type_idx: 0,
            body: Function::new([]),
            origin: (1, 0, 0),
            synthetic_kind: None,
        });
        merged.function_index_map.insert((1, 0, 0), 0);
        merged.functions.push(crate::merger::MergedFunction {
            type_idx: 2,
            body: Function::new([]),
            origin: (1, 0, 1),
            synthetic_kind: None,
        });
        merged.realloc_map.insert((1, 0), 1);
        // caller memory = component 0, callee memory = component 1.
        merged.memory_index_map.insert((0, 0, 0), 0);
        merged.memory_index_map.insert((1, 0, 0), 1);
        let export_name = "[async-lift]greet";
        merged.exports.push(crate::merger::MergedExport {
            name: format!("[callback]{export_name}"),
            kind: ExportKind::Func,
            index: 0,
        });
        merged.imports.push(crate::merger::MergedImport {
            module: "$root".into(),
            name: "[waitable-set-poll]".into(),
            entity_type: EntityType::Function(0),
            component_idx: None,
        });

        // Outer param type `list<outer_elem>`: `list<string>` (depth-1) or
        // `list<list<string>>` (depth-2). `emit_param_nested_indirections`
        // recurses when the element bears nested pointer indirections.
        let list_string = crate::parser::ComponentValType::List(Box::new(outer_elem));

        let mut site = async_lift_site(export_name);
        site.from_component = 0;
        site.to_component = 1;
        site.import_func_type_idx = Some(1); // caller type (i32,i32) → 2 params
        site.crosses_memory = true;
        site.requirements.pointer_pair_positions = vec![0];
        // `list<string>` lowers to `Elements{element_size: 8, inner: [Bulk{1}]}`.
        site.requirements.param_copy_layouts = vec![crate::resolver::CopyLayout::Elements {
            element_size: 8,
            inner_pointers: vec![crate::resolver::InnerPointer::unconditional(
                0,
                crate::resolver::CopyLayout::Bulk {
                    byte_multiplier: 1,
                    string: false,
                    element_align: crate::resolver::natural_align(1),
                },
            )],
            inner_resources: Vec::new(),
            element_align: crate::resolver::natural_align(8),
        }];
        site.requirements.param_wit_types = vec![list_string];
        site.requirements.caller_encoding = Some(caller_enc);
        site.requirements.callee_encoding = Some(callee_enc);
        (merged, site)
    }

    /// #272 inc-5c-a (index-alignment fix): a MIXED `(u32, list<string>)` async
    /// PARAM site — a SCALAR before the pointer-bearing `list<string>`. This is
    /// the shape the index-alignment bug needs: the `list<string>` is the 2nd
    /// top-level param but the 1st (and only) POINTER PAIR. The resolver now
    /// populates `param_wit_types` PER-POINTER-PAIR (`[list<string>]`, len 1),
    /// so the emitter's `param_wit_types.get(pair_idx=0)` correctly returns the
    /// `list<string>` and the nested walk fires. The old per-top-level-param
    /// population returned `[u32, list<string>]`, so `.get(0)` returned `u32`,
    /// the List match failed, and the nested transcode/deep-copy was silently
    /// skipped (re-opening #281 + an H-4.4 wrong-encoding miss) while the guard
    /// (whole-collection `.iter().all/any()`) still ALLOWED the site.
    fn xenc_mixed_scalar_list_string_param_merged_and_site(
        caller_enc: crate::parser::CanonStringEncoding,
        callee_enc: crate::parser::CanonStringEncoding,
    ) -> (crate::merger::MergedModule, crate::resolver::AdapterSite) {
        // Start from the single-`list<string>`-param site and graft a leading
        // scalar so the pointer pair sits at flat index 1, not 0.
        let (mut merged, mut site) = xenc_list_string_param_merged_and_site(caller_enc, callee_enc);
        // Caller type now (i32 [u32], i32 [ptr], i32 [len]) → 3 params; replace
        // type 1 in place (it is the caller type the site references).
        merged.types[1].params = vec![
            wasm_encoder::ValType::I32, // u32 scalar
            wasm_encoder::ValType::I32, // list ptr
            wasm_encoder::ValType::I32, // list len
        ];
        // The `list<string>` pointer pair is now at flat index 1 (after the
        // u32 at 0). `param_copy_layouts` stays length-1 (the scalar bears no
        // pointer pair) — exactly as `collect_param_copy_layouts` would build it.
        site.requirements.pointer_pair_positions = vec![1];
        // `param_wit_types` stays the PER-POINTER-PAIR value `[list<string>]`
        // (len 1), NOT `[u32, list<string>]` — this is precisely what the fixed
        // `collect_param_wit_types` yields for `(u32, list<string>)`.
        // (Left unchanged from the single-param helper.)
        (merged, site)
    }

    /// Count `memory.copy` ops in a generated adapter body.
    fn count_memcopies(adapter: crate::adapter::AdapterFunction) -> usize {
        let raw = adapter.body.into_raw_body();
        let fb = wasmparser::FunctionBody::new(wasmparser::BinaryReader::new(&raw, 0));
        let mut n = 0usize;
        for op in fb.get_operators_reader().expect("ops reader") {
            if let wasmparser::Operator::MemoryCopy { .. } = op.expect("operator") {
                n += 1;
            }
        }
        n
    }

    /// Count total operators in a generated adapter body (a coarse proxy for
    /// "the nested walk was emitted" — skipping it makes the body strictly
    /// shorter).
    fn count_ops(adapter: crate::adapter::AdapterFunction) -> usize {
        let raw = adapter.body.into_raw_body();
        let fb = wasmparser::FunctionBody::new(wasmparser::BinaryReader::new(&raw, 0));
        fb.get_operators_reader()
            .expect("ops reader")
            .into_iter()
            .map(|op| {
                op.expect("operator");
            })
            .count()
    }

    /// #272 inc-5c-a (index-alignment regression): a MIXED `(u32, list<string>)`
    /// async PARAM site in the transcoding direction (caller=Utf8 →
    /// callee=Utf16) must run the SAME nested-param walk as the single
    /// `list<string>` param — even though the list is the 2nd top-level param /
    /// 1st pointer pair. PRE-fix (`param_wit_types` per-top-level-param → `[u32,
    /// list<string>]`) the emitter's `.get(pair_idx=0)` returned `u32`, the List
    /// match failed, and the nested walk was SILENTLY SKIPPED — making the mixed
    /// adapter SHORTER than the single-param one (re-opening #281 + an H-4.4
    /// wrong-encoding miss) while the guard still ALLOWED the site. POST-fix
    /// (per-pointer-pair → `[list<string>]`) the two adapters emit the IDENTICAL
    /// nested transcode (the leading scalar adds no param-copy work), so their
    /// op counts match.
    ///
    /// NB: in the utf8→utf16 direction the INNER string is transcoded by a
    /// per-byte loop, NOT a `memory.copy`, so a raw memory.copy count is 1 for
    /// both shapes here; the op-count equivalence is what proves the nested walk
    /// fired (the same-encoding sibling test pins the 2-`memory.copy` deep-copy).
    #[test]
    fn inc5c_a_mixed_param_nested_list_string_after_scalar_transcodes() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let (mixed_merged, mixed_site) = xenc_mixed_scalar_list_string_param_merged_and_site(
            CanonStringEncoding::Utf8,  // caller PROVIDES Utf8
            CanonStringEncoding::Utf16, // callee READS Utf16
        );
        // Guard-vs-emitter consistency: the guard must ALLOW this mixed shape
        // (no allow-but-skip) before we assert the emitter transcodes it.
        FactStyleGenerator::guard_async_cross_encoding_strings(&mixed_site).expect(
            "#272 inc-5c-a: a (u32, list<string>) param in caller=Utf8 → callee=Utf16 \
             must be ALLOWED — the emitter transcodes the inner strings",
        );
        let mixed_ops = count_ops(
            gen_.generate_async_callback_adapter(
                &mixed_site,
                &with_tr_shim(&mixed_merged, &mixed_site),
            )
            .expect("callback emitter must succeed for the mixed param site"),
        );

        // Reference: the single `list<string>` param (pointer pair at index 0)
        // in the SAME direction — its nested walk is the known-good baseline.
        let (single_merged, single_site) = xenc_list_string_param_merged_and_site(
            CanonStringEncoding::Utf8,
            CanonStringEncoding::Utf16,
        );
        let single_ops = count_ops(
            gen_.generate_async_callback_adapter(
                &single_site,
                &with_tr_shim(&single_merged, &single_site),
            )
            .expect("callback emitter must succeed for the single param site"),
        );

        assert_eq!(
            mixed_ops, single_ops,
            "#272 inc-5c-a (index-alignment): the (u32, list<string>) PARAM adapter must \
             emit the SAME nested-param transcode walk as the single list<string> param \
             (the leading scalar adds no param-copy work) — a SHORTER body means the \
             nested walk was silently skipped (param_wit_types index misalignment, \
             re-opening #281 + H-4.4)"
        );
    }

    /// #272 inc-5c-b (mixed-param alignment, NEW direction): the same index-
    /// alignment property as the inc-5c-a Utf8→Utf16 test, but in a direction
    /// inc 5c-b newly wires (caller=Utf16 → callee=Utf8). A MIXED `(u32,
    /// list<string>)` PARAM must run the SAME nested-param walk as the single
    /// `list<string>` param — the leading scalar must not shift the per-pointer-
    /// pair index and silently skip the nested transcode for the new direction.
    /// Op-count equivalence proves the per-pointer-pair alignment holds for the
    /// new direction too.
    #[test]
    fn inc5c_b_mixed_param_nested_list_string_utf16_to_utf8_alignment() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let (mixed_merged, mixed_site) = xenc_mixed_scalar_list_string_param_merged_and_site(
            CanonStringEncoding::Utf16, // caller PROVIDES Utf16
            CanonStringEncoding::Utf8,  // callee READS Utf8
        );
        FactStyleGenerator::guard_async_cross_encoding_strings(&mixed_site).expect(
            "#272 inc-5c-b: a (u32, list<string>) param in caller=Utf16 → callee=Utf8 \
             must be ALLOWED — the emitter transcodes the inner strings",
        );
        let mixed_ops = count_ops(
            gen_.generate_async_callback_adapter(
                &mixed_site,
                &with_tr_shim(&mixed_merged, &mixed_site),
            )
            .expect("callback emitter must succeed for the mixed param site (utf16→utf8)"),
        );
        let (single_merged, single_site) = xenc_list_string_param_merged_and_site(
            CanonStringEncoding::Utf16,
            CanonStringEncoding::Utf8,
        );
        let single_ops = count_ops(
            gen_.generate_async_callback_adapter(
                &single_site,
                &with_tr_shim(&single_merged, &single_site),
            )
            .expect("callback emitter must succeed for the single param site (utf16→utf8)"),
        );
        assert_eq!(
            mixed_ops, single_ops,
            "#272 inc-5c-b (mixed-param alignment, utf16→utf8): the (u32, list<string>) \
             PARAM adapter must emit the SAME nested-param transcode walk as the single \
             list<string> param — a SHORTER body means the nested walk was silently \
             skipped (param_wit_types index misalignment) for the new direction"
        );
    }

    /// #272 inc-5c-a (#281 same-encoding deep-copy, mixed shape): a MIXED
    /// `(u32, list<string>)` async PARAM in a SAME-encoding (Utf8→Utf8) site
    /// must STILL deep-copy each inner string (2 memory.copy) — the #281 fix
    /// fires regardless of the leading scalar. Pins that the index alignment
    /// holds in the no-transcode path too.
    #[test]
    fn inc5c_a_mixed_param_nested_list_string_same_encoding_deep_copies() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let (merged, site) = xenc_mixed_scalar_list_string_param_merged_and_site(
            CanonStringEncoding::Utf8,
            CanonStringEncoding::Utf8,
        );
        let adapter = gen_
            .generate_async_callback_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("callback emitter must succeed for the same-encoding mixed param site");
        let memcopies = count_memcopies(adapter);
        assert_eq!(
            memcopies, 2,
            "#272 inc-5c-a: a same-encoding (u32, list<string>) PARAM must deep-copy \
             the OUTER element array AND each INNER string buffer (2 memory.copy) — \
             closing the #281 shallow-copy gap even with a leading scalar"
        );
    }

    /// #272 inc-5c-a (the #281 same-encoding deep-copy fix): a `list<string>`
    /// PARAM in a SAME-encoding (Utf8→Utf8) cross-MEMORY async-lift site emits
    /// the OUTER bulk `memory.copy` AND, per the new nested-param walk, one INNER
    /// deep-copy per element — 2 total. PRE-inc-5c-a this was 1 (the shallow
    /// outer copy only), leaving the inner string buffers dangling into CALLER
    /// memory (gap #281). The count going from 1 → 2 pins the fix.
    #[test]
    fn inc5c_a_step0_list_string_param_premise() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        // Same encoding so the cross-encoding guard passes (early Ok); the
        // premise is purely about the deep-copy SHAPE, independent of transcode.
        let (merged, site) = xenc_list_string_param_merged_and_site(
            CanonStringEncoding::Utf8,
            CanonStringEncoding::Utf8,
        );
        let adapter = gen_
            .generate_async_callback_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("callback emitter must succeed for the list<string> param site");
        let raw = adapter.body.into_raw_body();
        let fb = wasmparser::FunctionBody::new(wasmparser::BinaryReader::new(&raw, 0));
        let mut memcopies = 0usize;
        for op in fb.get_operators_reader().expect("ops reader") {
            if let wasmparser::Operator::MemoryCopy { .. } = op.expect("operator") {
                memcopies += 1;
            }
        }
        // Post inc-5c-a same-encoding deep-copy: 1 OUTER bulk copy + 1 INNER
        // deep-copy per the nested walk = 2. Pre-fix this was 1 (the shallow
        // outer copy only — gap #281, premise confirmed during development).
        assert_eq!(
            memcopies, 2,
            "#272 inc 5c-a: a same-encoding list<string> PARAM must deep-copy the \
             OUTER element array AND each INNER string buffer (2 memory.copy) — \
             closing the #281 shallow-copy gap"
        );
    }

    /// #272 inc-5c-a (integration, callback): the CALLBACK async adapter's NESTED
    /// `list<string>` PARAM nested-copy path (caller=Utf8 → callee=Utf16) must not
    /// reference a local past its declared budget (27) under SIMULTANEOUS liveness
    /// — the inner transcode runs INSIDE `emit_param_nested_indirections`' per-
    /// element loop, so the nested-walk locals (`scratch_local + 1 ..= scratch_local
    /// + 5` = `l_p2 + 5 ..= l_p2 + 9`, offsets 10..=14) AND the transcode-loop
    /// locals (`transcode_base ..= transcode_base + 4` = `l_p2 + 16 ..= l_p2 + 20`,
    /// offsets 21..=25) are live at once. They are DISJOINT (gap at 15..=20) and
    /// the top index (offset 25) < 27. Step 0.5 (param copy) runs BEFORE the call,
    /// so this region does not collide with the result-side writeback/transcode
    /// region (step 3). Generates the REAL adapter for a `list<string>` param site.
    #[test]
    fn inc5c_a_callback_adapter_nested_param_locals_within_budget() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        // caller=Utf8 → callee=Utf16 ⇒ the PARAM direction transcodes the inner
        // strings (the implemented inc-5c-a direction).
        let (merged, site) = xenc_list_string_param_merged_and_site(
            CanonStringEncoding::Utf8,
            CanonStringEncoding::Utf16,
        );
        let adapter = gen_
            .generate_async_callback_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("callback emitter must succeed for the inc-5c-a list<string> param site");
        let cpc = site_caller_param_count(&site, &merged);
        assert_locals_within_budget(adapter.body, cpc, "#272 inc-5c-a callback nested param");
    }

    /// #272 inc-5c-a (integration, stackful): the STACKFUL async adapter's NESTED
    /// `list<string>` PARAM nested-copy path must likewise stay within its declared
    /// budget (18) under simultaneous liveness — nested walk `l_scratch + 1 ..=
    /// l_scratch + 5` (offsets 1..=5) vs transcode `l_scratch + 12 ..= l_scratch +
    /// 16` (offsets 12..=16), DISJOINT (gap at 6..=11), top index (offset 16) < 18.
    #[test]
    fn inc5c_a_stackful_adapter_nested_param_locals_within_budget() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let (mut merged, site) = xenc_list_string_param_merged_and_site(
            CanonStringEncoding::Utf8,
            CanonStringEncoding::Utf16,
        );
        // The stackful path dispatches on a non-`[callback]` export; rename the
        // companion so `generate_async_stackful_adapter` is under test.
        merged.exports[0].name = site.export_name.clone();
        let adapter = gen_
            .generate_async_stackful_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("stackful emitter must succeed for the inc-5c-a list<string> param site");
        let cpc = site_caller_param_count(&site, &merged);
        assert_locals_within_budget(adapter.body, cpc, "#272 inc-5c-a stackful nested param");
    }

    /// #286 5d (integration, callback): the CALLBACK async adapter's DEPTH-2
    /// `list<list<string>>` PARAM recursion must stay within budget (28) under
    /// simultaneous liveness — depth-0 nested walk (offsets 10..=14), depth-1
    /// recursion block (`l_first_scratch + 5 = l_p2 + 10 ..= l_p2 + 14`, offsets
    /// 15..=19), shared leaf transcode (`transcode_base = l_p2 + 16 ..= l_p2 + 21`,
    /// offsets 21..=26) — all DISJOINT, top index offset 26 < 28. The param
    /// transcode_base already sat past the depth-1 block (no relayout needed; the
    /// result-side growth to 28 provides the headroom). Generates the REAL
    /// adapter — the budget-bug class the synthetic loop oracle cannot reach.
    #[test]
    fn d5d_callback_adapter_depth2_nested_param_within_budget() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let (merged, site) = xenc_list_list_string_param_merged_and_site(
            CanonStringEncoding::Utf8,
            CanonStringEncoding::Utf16,
        );
        let adapter = gen_
            .generate_async_callback_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("callback emitter must succeed for the #286 5d list<list<string>> param");
        let cpc = site_caller_param_count(&site, &merged);
        assert_locals_within_budget(adapter.body, cpc, "#286 5d callback depth-2 nested param");
    }

    /// #286 5d (integration, stackful): the STACKFUL adapter's DEPTH-2
    /// `list<list<string>>` PARAM recursion must stay within budget (23). Layout:
    /// depth-0 walk at offsets 1..=5, depth-1 recursion block at offsets 6..=10
    /// (`l_scratch + 6 ..= l_scratch + 10`), shared transcode at offsets 12..=17
    /// (`l_scratch + 12 ..= l_scratch + 17`) — all DISJOINT, top index offset
    /// less than 23. Generates the REAL adapter.
    #[test]
    fn d5d_stackful_adapter_depth2_nested_param_within_budget() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let (mut merged, site) = xenc_list_list_string_param_merged_and_site(
            CanonStringEncoding::Utf8,
            CanonStringEncoding::Utf16,
        );
        merged.exports[0].name = site.export_name.clone();
        let adapter = gen_
            .generate_async_stackful_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("stackful emitter must succeed for the #286 5d list<list<string>> param");
        let cpc = site_caller_param_count(&site, &merged);
        assert_locals_within_budget(adapter.body, cpc, "#286 5d stackful depth-2 nested param");
    }

    /// #286 5d guard (POSITIVE, param): a DEPTH-2 `list<list<string>>` PARAM in the
    /// caller=Utf8 → callee=Utf16 direction is now ALLOWED — the param emitter
    /// recurses one level and transcodes the deepest strings.
    #[test]
    fn d5d_async_nested_list_list_string_param_allowed() {
        use crate::parser::CanonStringEncoding;
        let (_merged, site) = xenc_list_list_string_param_merged_and_site(
            CanonStringEncoding::Utf8,
            CanonStringEncoding::Utf16,
        );
        FactStyleGenerator::guard_async_cross_encoding_strings(&site)
            .expect("#286 5d: a depth-2 list<list<string>> param (Utf8 → Utf16) must be ALLOWED");
    }

    /// #286 5d guard (NEGATIVE, param — allow-set ≡ transcode-set): a DEPTH-2
    /// `list<list<u8>>` PARAM must STAY FAIL-LOUD (deepest leaf is binary
    /// `list<u8>`, deep-copied not transcoded).
    #[test]
    fn d5d_async_nested_list_list_u8_param_fail_loud() {
        use crate::parser::{CanonStringEncoding, ComponentValType, PrimitiveValType};
        let (_merged, site) = xenc_nested_param_merged_and_site(
            CanonStringEncoding::Utf8,
            CanonStringEncoding::Utf16,
            ComponentValType::List(Box::new(ComponentValType::Primitive(PrimitiveValType::U8))),
        );
        assert!(
            FactStyleGenerator::guard_async_cross_encoding_strings(&site).is_err(),
            "#286 5d: a depth-2 list<list<u8>> param must stay FAIL-LOUD"
        );
    }

    /// #600 guard (NEGATIVE, param, decided per param): a `list<string>`
    /// param next to a list whose elements hold a string the emitter's type
    /// walk does not find. The layout, built from resolved types, says each
    /// element of the second list holds a pointer; `collect_indirections`
    /// finds none behind a `Type(idx)` element (a named record, a tuple, an
    /// inner list) or inside an option. The first list used to vouch for the
    /// second, on the async path and on both sync copy-step adapters.
    #[test]
    fn issue600_a_list_string_param_does_not_vouch_for_the_list_next_to_it() {
        use crate::parser::{CanonStringEncoding, ComponentValType};
        for (what, second) in [
            ("list<Type(idx)>", ComponentValType::Type(7)),
            (
                "list<option<string>>",
                ComponentValType::Option(Box::new(ComponentValType::String)),
            ),
        ] {
            let (_merged, mut site) = xenc_list_string_param_merged_and_site(
                CanonStringEncoding::Utf16,
                CanonStringEncoding::Utf8,
            );
            FactStyleGenerator::guard_async_cross_encoding_strings(&site)
                .expect("control: the list<string> param alone is allowed");
            let layout = site.requirements.param_copy_layouts[0].clone();
            site.requirements.pointer_pair_positions = vec![0, 2];
            site.requirements.param_copy_layouts.push(layout);
            site.requirements
                .param_wit_types
                .push(ComponentValType::List(Box::new(second)));
            FactStyleGenerator::guard_async_cross_encoding_strings(&site).expect_err(what);
            assert!(
                FactStyleGenerator::copy_step_gap(&site, &AdapterOptions::default()).is_some(),
                "{what}: the sync copy-step adapters must refuse it too"
            );
        }
    }

    /// The route into the copy-step adapters compares encodings that default
    /// to utf8 when the resolver found no canonical options for one side. The
    /// emitters read the undefaulted ones and would copy every string as it
    /// is, so a call with one side unknown is refused.
    #[test]
    fn issue600_a_call_with_one_unknown_string_encoding_is_refused() {
        use crate::parser::CanonStringEncoding;
        let (_merged, mut site) = xenc_list_string_param_merged_and_site(
            CanonStringEncoding::Utf16,
            CanonStringEncoding::Utf8,
        );
        let options = AdapterOptions::default();
        assert_eq!(FactStyleGenerator::copy_step_gap(&site, &options), None);
        site.requirements.caller_encoding = None;
        let why = FactStyleGenerator::copy_step_gap(&site, &options).expect("refused");
        assert!(why.contains("encoding"), "{why}");
    }

    /// #286 5d guard (NEGATIVE, param — depth bound): a DEPTH-3
    /// `list<list<list<string>>>` PARAM must STAY FAIL-LOUD (emitter recurses one
    /// level; budget sized for depth-2).
    #[test]
    fn d5d_async_nested_depth3_param_fail_loud() {
        use crate::parser::{CanonStringEncoding, ComponentValType};
        let depth2 = ComponentValType::List(Box::new(ComponentValType::List(Box::new(
            ComponentValType::String,
        ))));
        let (_merged, site) = xenc_nested_param_merged_and_site(
            CanonStringEncoding::Utf8,
            CanonStringEncoding::Utf16,
            depth2,
        );
        assert!(
            FactStyleGenerator::guard_async_cross_encoding_strings(&site).is_err(),
            "#286 5d: a depth-3 list<list<list<string>>> param must stay FAIL-LOUD"
        );
    }

    /// #272 inc-5c-a guard: a NESTED `list<string>` PARAM in the caller=Utf8 →
    /// callee=Utf16 direction is now ALLOWED (the emitter transcodes its inner
    /// strings). The guard must NOT fail loud.
    #[test]
    fn inc5c_a_async_nested_list_string_param_utf8_to_utf16_allowed() {
        use crate::parser::CanonStringEncoding;
        let (_merged, site) = xenc_list_string_param_merged_and_site(
            CanonStringEncoding::Utf8,  // caller PROVIDES Utf8
            CanonStringEncoding::Utf16, // callee READS Utf16
        );
        FactStyleGenerator::guard_async_cross_encoding_strings(&site).expect(
            "#272 inc-5c-a: a nested list<string> param in caller=Utf8 → callee=Utf16 \
             must be ALLOWED (the emitter transcodes the inner strings)",
        );
    }

    /// #272 inc-5c-a guard (negative): a NESTED `list<list<u8>>` PARAM in the
    /// caller=Utf8 → callee=Utf16 direction must STILL fail loud — the allow-set
    /// equals the transcode-set, and a nested `list<u8>` (is_string == false) is
    /// never transcoded (it is deep-copied verbatim, but the guard refuses to
    /// widen the allow-set for it, matching the result-side rule).
    #[test]
    fn inc5c_a_async_nested_list_u8_param_still_fails_loud() {
        use crate::parser::CanonStringEncoding;
        use crate::parser::{ComponentValType, PrimitiveValType};
        let (mut _merged, mut site) = xenc_list_string_param_merged_and_site(
            CanonStringEncoding::Utf8,
            CanonStringEncoding::Utf16,
        );
        // Replace the param WIT type with `list<list<u8>>` (inner is_string ==
        // false). The lowered layout stays an `Elements` aggregate; only the WIT
        // type's string-ness flips.
        site.requirements.param_wit_types = vec![ComponentValType::List(Box::new(
            ComponentValType::List(Box::new(ComponentValType::Primitive(PrimitiveValType::U8))),
        ))];
        FactStyleGenerator::guard_async_cross_encoding_strings(&site).expect_err(
            "#272 inc-5c-a: a nested list<list<u8>> param must STILL fail loud \
             (is_string == false — never transcoded, allow-set ≡ transcode-set)",
        );
    }

    /// #272 inc-5c-b guard: a NESTED `list<string>` PARAM in caller=Utf16 →
    /// callee=Utf8 is now ALLOWED — inc 5c-b completes all 6 nested-param
    /// directions (was fail-loud under inc 5c-a, which wired only Utf8→Utf16).
    #[test]
    fn inc5c_b_async_nested_list_string_param_utf16_to_utf8_allowed() {
        use crate::parser::CanonStringEncoding;
        let (_merged, site) = xenc_list_string_param_merged_and_site(
            CanonStringEncoding::Utf16,
            CanonStringEncoding::Utf8,
        );
        FactStyleGenerator::guard_async_cross_encoding_strings(&site).expect(
            "#272 inc-5c-b: a nested list<string> param in caller=Utf16 → callee=Utf8 \
             must be ALLOWED (inc 5c-b transcodes the inner strings)",
        );
    }

    /// #272 inc-5c-a guard (negative): a NESTED `list<record { data: list<u8> }>`
    /// PARAM (a record element with a non-string inner buffer) must STILL fail
    /// loud — `collect_indirections` reports the record's inner `list<u8>` as
    /// `is_string == false`, so the allow-set (≡ transcode-set) refuses it. This
    /// pins that records / deeper structure are out of the inc-5c-a slice unless
    /// EVERY inner indirection is a string.
    #[test]
    fn inc5c_a_async_nested_record_param_still_fails_loud() {
        use crate::parser::CanonStringEncoding;
        use crate::parser::ComponentValType;
        let (_merged, mut site) = xenc_list_string_param_merged_and_site(
            CanonStringEncoding::Utf8,
            CanonStringEncoding::Utf16,
        );
        site.requirements.param_wit_types = vec![ComponentValType::List(Box::new(
            ComponentValType::Record(vec![(
                "data".to_string(),
                ComponentValType::List(Box::new(ComponentValType::Primitive(
                    crate::parser::PrimitiveValType::U8,
                ))),
            )]),
        ))];
        FactStyleGenerator::guard_async_cross_encoding_strings(&site).expect_err(
            "#272 inc-5c-a: a nested list<record{list<u8>}> param must STILL fail \
             loud (inner is_string == false)",
        );
    }

    /// #272 inc-5c-b (integration, callback): the CALLBACK async adapter's NESTED
    /// `list<string>` PARAM nested-copy path in a DEST-LATIN1 direction
    /// (caller=Utf8 → callee=CompactUtf16) — the WIDEST (6-scratch) inner
    /// transcode loop — must not reference a local past its declared budget (27)
    /// under SIMULTANEOUS liveness. The nested-walk locals (`l_p2 + 5 ..= l_p2 +
    /// 9`, offsets 10..=14) AND the 6-scratch transcode-loop locals
    /// (`transcode_base ..= transcode_base + 5` = `l_p2 + 16 ..= l_p2 + 21`,
    /// offsets 21..=26) are live at once. DISJOINT (gap at 15..=20), top index
    /// (offset 26) < 27 — NO growth even for the 6-scratch case.
    #[test]
    fn inc5c_b_callback_adapter_nested_param_dest_latin1_locals_within_budget() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        // caller=Utf8 → callee=CompactUtf16 ⇒ the 6-scratch dest-latin1
        // (tag-producing) inner transcode loop, the widest of the 6 directions.
        let (merged, site) = xenc_list_string_param_merged_and_site(
            CanonStringEncoding::Utf8,
            CanonStringEncoding::CompactUtf16,
        );
        let adapter = gen_
            .generate_async_callback_adapter(&site, &with_tr_shim(&merged, &site))
            .expect(
                "callback emitter must succeed for the inc-5c-b dest-latin1 list<string> param",
            );
        let cpc = site_caller_param_count(&site, &merged);
        assert_locals_within_budget(
            adapter.body,
            cpc,
            "#272 inc-5c-b callback nested param (6-scratch dest-latin1)",
        );
    }

    /// #272 inc-5c-b (integration, stackful): the STACKFUL async adapter's NESTED
    /// `list<string>` PARAM nested-copy path in the WIDEST (6-scratch) dest-latin1
    /// direction must stay within its declared budget (18) under simultaneous
    /// liveness — nested walk (offsets 1..=5) vs 6-scratch transcode (`l_scratch +
    /// 12 ..= l_scratch + 17`, offsets 12..=17), DISJOINT (gap at 6..=11), top
    /// index (offset 17) < 18.
    #[test]
    fn inc5c_b_stackful_adapter_nested_param_dest_latin1_locals_within_budget() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let (mut merged, site) = xenc_list_string_param_merged_and_site(
            CanonStringEncoding::Utf8,
            CanonStringEncoding::CompactUtf16,
        );
        merged.exports[0].name = site.export_name.clone();
        let adapter = gen_
            .generate_async_stackful_adapter(&site, &with_tr_shim(&merged, &site))
            .expect(
                "stackful emitter must succeed for the inc-5c-b dest-latin1 list<string> param",
            );
        let cpc = site_caller_param_count(&site, &merged);
        assert_locals_within_budget(
            adapter.body,
            cpc,
            "#272 inc-5c-b stackful nested param (6-scratch dest-latin1)",
        );
    }

    /// #272 inc-5c-b guard: each of the FIVE new nested `list<string>` PARAM
    /// directions is now ALLOWED (inc 5c-a shipped only Utf8→Utf16). The
    /// allow-set ≡ `emit_param_nested_indirections`' 6-way transcode dispatch.
    #[test]
    fn inc5c_b_async_nested_list_string_param_all_new_directions_allowed() {
        use crate::parser::CanonStringEncoding as Enc;
        // The 5 directions inc 5c-b adds on top of 5c-a's Utf8→Utf16.
        let dirs = [
            (Enc::Utf16, Enc::Utf8),
            (Enc::CompactUtf16, Enc::Utf16),
            (Enc::CompactUtf16, Enc::Utf8),
            (Enc::Utf8, Enc::CompactUtf16),
            (Enc::Utf16, Enc::CompactUtf16),
        ];
        for (caller, callee) in dirs {
            let (_merged, site) = xenc_list_string_param_merged_and_site(caller, callee);
            FactStyleGenerator::guard_async_cross_encoding_strings(&site).unwrap_or_else(|e| {
                panic!(
                    "#272 inc-5c-b: nested list<string> param {caller:?}→{callee:?} must be \
                     ALLOWED, got {e:?}"
                )
            });
        }
    }

    /// #272 inc-5c-b guard (negative): a NESTED `list<list<u8>>` PARAM must STILL
    /// fail loud in EVERY one of the 6 directions — a nested `list<u8>`
    /// (is_string == false) is deep-copied verbatim, never transcoded, so the
    /// allow-set (≡ transcode-set) never widens for it.
    #[test]
    fn inc5c_b_async_nested_list_u8_param_fails_loud_all_directions() {
        use crate::parser::CanonStringEncoding as Enc;
        use crate::parser::{ComponentValType, PrimitiveValType};
        let dirs = [
            (Enc::Utf8, Enc::Utf16),
            (Enc::Utf16, Enc::Utf8),
            (Enc::CompactUtf16, Enc::Utf16),
            (Enc::CompactUtf16, Enc::Utf8),
            (Enc::Utf8, Enc::CompactUtf16),
            (Enc::Utf16, Enc::CompactUtf16),
        ];
        for (caller, callee) in dirs {
            let (_merged, mut site) = xenc_list_string_param_merged_and_site(caller, callee);
            site.requirements.param_wit_types = vec![ComponentValType::List(Box::new(
                ComponentValType::List(Box::new(ComponentValType::Primitive(PrimitiveValType::U8))),
            ))];
            FactStyleGenerator::guard_async_cross_encoding_strings(&site).unwrap_err();
        }
    }

    /// #286 5d (was #272 inc-5c-b negative): DEPTH-2 list nesting
    /// (`list<list<string>>`) PARAM is now ALLOWED in every implemented direction
    /// — `emit_param_nested_indirections` recurses one level and transcodes the
    /// deeper strings (the allow-set ≡ transcode-set widened to depth-2). Before
    /// #286 5d this asserted fail-loud; that invariant is intentionally inverted.
    /// (Depth-3 and nested `list<u8>` still fail loud — see
    /// `d5d_async_nested_depth3_param_fail_loud` /
    /// `d5d_async_nested_list_list_u8_param_fail_loud`.)
    #[test]
    fn d5d_async_deeper_list_nesting_param_allowed_all_directions() {
        use crate::parser::CanonStringEncoding as Enc;
        use crate::parser::ComponentValType;
        let dirs = [
            (Enc::Utf8, Enc::Utf16),
            (Enc::Utf16, Enc::Utf8),
            (Enc::CompactUtf16, Enc::Utf16),
            (Enc::CompactUtf16, Enc::Utf8),
            (Enc::Utf8, Enc::CompactUtf16),
            (Enc::Utf16, Enc::CompactUtf16),
        ];
        for (caller, callee) in dirs {
            let (_merged, mut site) = xenc_list_string_param_merged_and_site(caller, callee);
            // list<list<string>>
            site.requirements.param_wit_types = vec![ComponentValType::List(Box::new(
                ComponentValType::List(Box::new(ComponentValType::String)),
            ))];
            FactStyleGenerator::guard_async_cross_encoding_strings(&site).unwrap_or_else(|e| {
                panic!("#286 5d: depth-2 list<list<string>> param must be ALLOWED for {caller:?}→{callee:?}: {e}")
            });
        }
    }

    /// Build a merged module + async-lift site for a SINGLE top-level
    /// `(ptr, len)` string param crossing memory, with the given caller/callee
    /// canon string encodings, for the inc-2 local-bounds integration tests.
    /// The caller type (merged type 1) has two i32 params, so
    /// `caller_param_count == 2`.
    fn xenc_string_param_merged_and_site(
        caller_enc: crate::parser::CanonStringEncoding,
        callee_enc: crate::parser::CanonStringEncoding,
    ) -> (crate::merger::MergedModule, crate::resolver::AdapterSite) {
        use wasm_encoder::{EntityType, ExportKind, Function, ValType};
        let mut merged = empty_merged();
        // type 0: () -> i32 (lift, callback-mode packed return).
        merged.types.push(crate::merger::MergedFuncType {
            params: Vec::new(),
            results: vec![ValType::I32],
        });
        // type 1: (i32, i32) -> () — caller type, one (ptr,len) string param.
        merged.types.push(crate::merger::MergedFuncType {
            params: vec![ValType::I32, ValType::I32],
            results: Vec::new(),
        });
        // type 2: (i32,i32,i32,i32) -> i32 — cabi_realloc.
        merged.types.push(crate::merger::MergedFuncType {
            params: vec![ValType::I32; 4],
            results: vec![ValType::I32],
        });
        // lift func @ merged 0, realloc func @ merged 1.
        merged.functions.push(crate::merger::MergedFunction {
            type_idx: 0,
            body: Function::new([]),
            origin: (1, 0, 0),
            synthetic_kind: None,
        });
        merged.function_index_map.insert((1, 0, 0), 0);
        merged.functions.push(crate::merger::MergedFunction {
            type_idx: 2,
            body: Function::new([]),
            origin: (1, 0, 1),
            synthetic_kind: None,
        });
        merged.realloc_map.insert((1, 0), 1);
        // caller memory = component 0, callee memory = component 1.
        merged.memory_index_map.insert((0, 0, 0), 0);
        merged.memory_index_map.insert((1, 0, 0), 1);
        let export_name = "[async-lift]greet";
        merged.exports.push(crate::merger::MergedExport {
            name: format!("[callback]{export_name}"),
            kind: ExportKind::Func,
            index: 0,
        });
        merged.imports.push(crate::merger::MergedImport {
            module: "$root".into(),
            name: "[waitable-set-poll]".into(),
            entity_type: EntityType::Function(0),
            component_idx: None,
        });

        let mut site = async_lift_site(export_name);
        site.from_component = 0;
        site.to_component = 1;
        site.import_func_type_idx = Some(1); // caller type (i32,i32) → 2 params
        site.crosses_memory = true;
        site.requirements.pointer_pair_positions = vec![0];
        site.requirements.param_copy_layouts = vec![crate::resolver::CopyLayout::Bulk {
            byte_multiplier: 1,
            string: false,
            element_align: crate::resolver::natural_align(1),
        }];
        site.requirements.caller_encoding = Some(caller_enc);
        site.requirements.callee_encoding = Some(callee_enc);
        (merged, site)
    }

    /// Derive the REAL caller param count for an async-lift site, exactly as
    /// the callback/stackful emitters do: resolve `site.import_func_type_idx`
    /// (the caller's local type index) through `merged.type_index_map` to the
    /// merged func type, and take its param count. This is the same value
    /// `generate_async_{callback,stackful}_adapter` use to lay out the local
    /// block, so the local-bounds assertion below is tight for ALL increments
    /// rather than assuming a fixed `2` (the inc-4a Mythos accuracy flag).
    fn site_caller_param_count(
        site: &crate::resolver::AdapterSite,
        merged: &crate::merger::MergedModule,
    ) -> u32 {
        let caller_type_idx = site
            .import_func_type_idx
            .and_then(|local_ti| {
                merged
                    .type_index_map
                    .get(&(site.from_component, site.from_module, local_ti))
                    .copied()
            })
            .unwrap_or(0);
        merged
            .types
            .get(caller_type_idx as usize)
            .map(|t| t.params.len() as u32)
            .unwrap_or(0)
    }

    /// Assert that every local referenced in `adapter_body` is addressable
    /// given `caller_param_count` params plus the declared local count.
    fn assert_locals_within_budget(
        adapter_body: wasm_encoder::Function,
        caller_param_count: u32,
        label: &str,
    ) {
        let raw = adapter_body.into_raw_body();
        let fb = wasmparser::FunctionBody::new(wasmparser::BinaryReader::new(&raw, 0));
        let mut declared = 0u32;
        for lp in fb.get_locals_reader().expect("locals reader") {
            let (count, _ty) = lp.expect("local pair");
            declared += count;
        }
        let total_locals = caller_param_count + declared;
        let mut max_idx = 0u32;
        let mut found = false;
        for op in fb.get_operators_reader().expect("ops reader") {
            match op.expect("operator") {
                wasmparser::Operator::LocalGet { local_index }
                | wasmparser::Operator::LocalSet { local_index }
                | wasmparser::Operator::LocalTee { local_index } => {
                    found = true;
                    max_idx = max_idx.max(local_index);
                }
                _ => {}
            }
        }
        assert!(found, "{label}: adapter body should reference locals");
        assert!(
            max_idx < total_locals,
            "{label}: adapter references local {max_idx} but only {total_locals} \
             are addressable ({caller_param_count} params + {declared} declared) \
             — transcode locals overflow the budget",
        );
    }

    /// #272 inc-2 (integration, callback): the CALLBACK async adapter's
    /// UTF-16→UTF-8 string-param transcode path must not reference a local past
    /// its declared budget. The inc-2 transcode loop uses the SAME number of
    /// scratch locals (5: src_idx, dst_idx, cp, cu, cu2) as inc-1, so the
    /// callback budget of 26 (top addressable `caller_params + 25`; transcode
    /// top `caller_params + 25`) already suffices — but the runtime oracle (a
    /// synthetic module with a large local block) can't prove that for the REAL
    /// adapter, so this generates it and asserts every referenced local is
    /// addressable. This is the integration check that caught the inc-1
    /// "unknown local 24" bug.
    #[test]
    fn inc2_callback_adapter_utf16_to_utf8_locals_within_budget() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let (merged, site) = xenc_string_param_merged_and_site(
            CanonStringEncoding::Utf16,
            CanonStringEncoding::Utf8,
        );
        let adapter = gen_
            .generate_async_callback_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("callback emitter must succeed for the inc-2 utf16→utf8 string-param site");
        let cpc = site_caller_param_count(&site, &merged);
        assert_locals_within_budget(adapter.body, cpc, "#272 inc-2 callback");
    }

    /// #272 inc-2 (integration, stackful): the STACKFUL async adapter's
    /// UTF-16→UTF-8 string-param transcode path must likewise stay within its
    /// declared budget (18; `transcode_base = l_scratch + 12`, top
    /// `caller_params + 16` ≤ `caller_params + 17`). Inc 1 added only the
    /// callback bounds test; this adds the stackful variant so BOTH async
    /// emitters are integration-checked for the implemented transcode site.
    #[test]
    fn inc2_stackful_adapter_utf16_to_utf8_locals_within_budget() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let (mut merged, mut site) = xenc_string_param_merged_and_site(
            CanonStringEncoding::Utf16,
            CanonStringEncoding::Utf8,
        );
        // The stackful path dispatches on a non-`[callback]` export; rename the
        // export so `generate_async_stackful_adapter` is the one under test.
        merged.exports[0].name = site.export_name.clone();
        site.requirements.caller_encoding = Some(CanonStringEncoding::Utf16);
        site.requirements.callee_encoding = Some(CanonStringEncoding::Utf8);
        let adapter = gen_
            .generate_async_stackful_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("stackful emitter must succeed for the inc-2 utf16→utf8 string-param site");
        let cpc = site_caller_param_count(&site, &merged);
        assert_locals_within_budget(adapter.body, cpc, "#272 inc-2 stackful");
    }

    /// #272 inc-4a (integration, callback): the CALLBACK async adapter's
    /// latin1-SOURCE string-param transcode path must not reference a local past
    /// its declared budget. The `Latin1 → UTF-8` tag-dispatch loop uses 6
    /// scratch locals (tag, src_idx, dst_idx, cp, cu, cu2) at
    /// `transcode_base = l_p2 + 16`, i.e. offsets 21..=26 — top
    /// `caller_params + 26`, which required GROWING the callback budget 26 → 27.
    /// This generates the REAL adapter for both latin1-source sites (callee=Utf8
    /// AND callee=Utf16) and asserts every referenced local is addressable — the
    /// integration check the loop-only runtime oracle cannot reach (the same
    /// budget-bug class inc-1 shipped).
    #[test]
    fn inc4a_callback_adapter_latin1_source_locals_within_budget() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        // callee=Utf8 is the wider (6-scratch) loop — the one that grew the budget.
        let (merged8, site8) = xenc_string_param_merged_and_site(
            CanonStringEncoding::CompactUtf16,
            CanonStringEncoding::Utf8,
        );
        let adapter8 = gen_
            .generate_async_callback_adapter(&site8, &with_tr_shim(&merged8, &site8))
            .expect("callback emitter must succeed for the inc-4a latin1→utf8 string-param site");
        let cpc8 = site_caller_param_count(&site8, &merged8);
        assert_locals_within_budget(adapter8.body, cpc8, "#272 inc-4a callback latin1→utf8");

        let (merged16, site16) = xenc_string_param_merged_and_site(
            CanonStringEncoding::CompactUtf16,
            CanonStringEncoding::Utf16,
        );
        let adapter16 = gen_
            .generate_async_callback_adapter(&site16, &with_tr_shim(&merged16, &site16))
            .expect("callback emitter must succeed for the inc-4a latin1→utf16 string-param site");
        let cpc16 = site_caller_param_count(&site16, &merged16);
        assert_locals_within_budget(adapter16.body, cpc16, "#272 inc-4a callback latin1→utf16");
    }

    /// #272 inc-4a (integration, stackful): the STACKFUL async adapter's
    /// latin1-SOURCE string-param transcode path must stay within its declared
    /// budget (18). The `Latin1 → UTF-8` loop uses 6 scratch at
    /// `transcode_base = l_scratch + 12`, i.e. offsets 12..=17 — top
    /// `caller_params + 17` < 18, so the stackful variant fits WITHOUT growing
    /// (only the callback variant grew). Generates the REAL adapter for both
    /// latin1-source sites (callee=Utf8 AND callee=Utf16).
    #[test]
    fn inc4a_stackful_adapter_latin1_source_locals_within_budget() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let (mut merged8, site8) = xenc_string_param_merged_and_site(
            CanonStringEncoding::CompactUtf16,
            CanonStringEncoding::Utf8,
        );
        // Stackful dispatches on a non-`[callback]` export; rename the companion.
        merged8.exports[0].name = site8.export_name.clone();
        let adapter8 = gen_
            .generate_async_stackful_adapter(&site8, &with_tr_shim(&merged8, &site8))
            .expect("stackful emitter must succeed for the inc-4a latin1→utf8 string-param site");
        let cpc8 = site_caller_param_count(&site8, &merged8);
        assert_locals_within_budget(adapter8.body, cpc8, "#272 inc-4a stackful latin1→utf8");

        let (mut merged16, site16) = xenc_string_param_merged_and_site(
            CanonStringEncoding::CompactUtf16,
            CanonStringEncoding::Utf16,
        );
        merged16.exports[0].name = site16.export_name.clone();
        let adapter16 = gen_
            .generate_async_stackful_adapter(&site16, &with_tr_shim(&merged16, &site16))
            .expect("stackful emitter must succeed for the inc-4a latin1→utf16 string-param site");
        let cpc16 = site_caller_param_count(&site16, &merged16);
        assert_locals_within_budget(adapter16.body, cpc16, "#272 inc-4a stackful latin1→utf16");
    }

    /// #272 inc-4b (integration, callback): the CALLBACK async adapter's
    /// DEST-latin1 string-param transcode path (UTF-8/UTF-16 → latin1+utf16)
    /// must not reference a local past its declared budget. Each two-phase loop
    /// uses 6 scratch locals at `transcode_base = l_p2 + 16` (offsets 21..=26 —
    /// the same six the inc-4a `Latin1 → UTF-8` loop occupies, reused across the
    /// scan + write phases), so the inc-4a budget of 27 already fits with NO
    /// growth. Generates the REAL adapter for BOTH dest-latin1 sites (caller=Utf8
    /// AND caller=Utf16) and asserts every referenced local is addressable, with
    /// the NOW-ACCURATE caller-param-count derivation.
    #[test]
    fn inc4b_callback_adapter_dest_latin1_locals_within_budget() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        // caller=Utf8 → latin1+utf16 (the UTF-8 two-phase encoder).
        let (merged8, site8) = xenc_string_param_merged_and_site(
            CanonStringEncoding::Utf8,
            CanonStringEncoding::CompactUtf16,
        );
        let adapter8 = gen_
            .generate_async_callback_adapter(&site8, &with_tr_shim(&merged8, &site8))
            .expect("callback emitter must succeed for the inc-4b utf8→latin1 string-param site");
        let cpc8 = site_caller_param_count(&site8, &merged8);
        assert_locals_within_budget(adapter8.body, cpc8, "#272 inc-4b callback utf8→latin1");

        // caller=Utf16 → latin1+utf16 (the UTF-16 two-phase encoder).
        let (merged16, site16) = xenc_string_param_merged_and_site(
            CanonStringEncoding::Utf16,
            CanonStringEncoding::CompactUtf16,
        );
        let adapter16 = gen_
            .generate_async_callback_adapter(&site16, &with_tr_shim(&merged16, &site16))
            .expect("callback emitter must succeed for the inc-4b utf16→latin1 string-param site");
        let cpc16 = site_caller_param_count(&site16, &merged16);
        assert_locals_within_budget(adapter16.body, cpc16, "#272 inc-4b callback utf16→latin1");
    }

    /// #272 inc-4b (integration, stackful): the STACKFUL async adapter's
    /// DEST-latin1 string-param transcode path must stay within its declared
    /// budget (18). Each two-phase loop uses 6 scratch at
    /// `transcode_base = l_scratch + 12`, i.e. offsets 12..=17 — top
    /// `caller_params + 17` < 18, so the stackful variant fits WITHOUT growing.
    /// Generates the REAL adapter for both dest-latin1 sites.
    #[test]
    fn inc4b_stackful_adapter_dest_latin1_locals_within_budget() {
        use crate::parser::CanonStringEncoding;
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let (mut merged8, site8) = xenc_string_param_merged_and_site(
            CanonStringEncoding::Utf8,
            CanonStringEncoding::CompactUtf16,
        );
        // Stackful dispatches on a non-`[callback]` export; rename the companion.
        merged8.exports[0].name = site8.export_name.clone();
        let adapter8 = gen_
            .generate_async_stackful_adapter(&site8, &with_tr_shim(&merged8, &site8))
            .expect("stackful emitter must succeed for the inc-4b utf8→latin1 string-param site");
        let cpc8 = site_caller_param_count(&site8, &merged8);
        assert_locals_within_budget(adapter8.body, cpc8, "#272 inc-4b stackful utf8→latin1");

        let (mut merged16, site16) = xenc_string_param_merged_and_site(
            CanonStringEncoding::Utf16,
            CanonStringEncoding::CompactUtf16,
        );
        merged16.exports[0].name = site16.export_name.clone();
        let adapter16 = gen_
            .generate_async_stackful_adapter(&site16, &with_tr_shim(&merged16, &site16))
            .expect("stackful emitter must succeed for the inc-4b utf16→latin1 string-param site");
        let cpc16 = site_caller_param_count(&site16, &merged16);
        assert_locals_within_budget(adapter16.body, cpc16, "#272 inc-4b stackful utf16→latin1");
    }

    #[test]
    fn ls_a_9_callback_adapter_dispatches_both_wait_and_poll() {
        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let mut merged = empty_merged();

        // Type 0: () -> i32 — minimal lift signature matching the
        // callback-mode return convention (packed callback code i32).
        merged.types.push(crate::merger::MergedFuncType {
            params: Vec::new(),
            results: vec![wasm_encoder::ValType::I32],
        });

        // The lift function lives at merged index 0.
        merged.functions.push(crate::merger::MergedFunction {
            type_idx: 0,
            body: wasm_encoder::Function::new([]),
            origin: (1, 0, 0),
            synthetic_kind: None,
        });
        merged.function_index_map.insert((1, 0, 0), 0);

        // The [callback] companion export — the callback adapter
        // resolves this by name (`[callback]<export_name>`).
        let export_name = "[async-lift]async_export";
        merged.exports.push(crate::merger::MergedExport {
            name: format!("[callback]{export_name}"),
            kind: wasm_encoder::ExportKind::Func,
            index: 0,
        });

        // Required host import — the adapter looks up
        // [waitable-set-poll] by name prefix.
        merged.imports.push(crate::merger::MergedImport {
            module: "$root".into(),
            name: "[waitable-set-poll]".into(),
            entity_type: wasm_encoder::EntityType::Function(0),
            component_idx: None,
        });

        let mut site = async_lift_site(export_name);
        site.import_func_type_idx = Some(0);
        site.crosses_memory = false;

        let adapter = gen_
            .generate_async_callback_adapter(&site, &with_tr_shim(&merged, &site))
            .expect("callback emitter must succeed with [callback] + [waitable-set-poll] wired");

        let body = adapter.body.into_raw_body();

        // The WAIT/POLL OR-pattern as raw bytes. WAIT=2 / POLL=3 both
        // fit in single-byte sleb128. We omit the `local.get l_code`
        // bytes from the pattern (their leb128 encoding depends on
        // local index) and assert the constant+compare+or skeleton
        // appears in order.
        const WAIT_POLL_OR_TAIL: &[u8] = &[
            0x41, 0x02, // i32.const WAIT (2)
            0x46, // i32.eq
            0x20, // local.get … (l_code; one-byte leb when index<128)
        ];
        const POLL_OR: &[u8] = &[
            0x41, 0x03, // i32.const POLL (3)
            0x46, // i32.eq
            0x72, // i32.or
        ];

        let wait_idx = body
            .windows(WAIT_POLL_OR_TAIL.len())
            .position(|w| w == WAIT_POLL_OR_TAIL)
            .unwrap_or_else(|| {
                panic!(
                    "callback adapter body must contain WAIT(2)/eq/local.get \
                     prefix of the OR-pattern; body={body:?}"
                )
            });
        let poll_idx = body[wait_idx..]
            .windows(POLL_OR.len())
            .position(|w| w == POLL_OR)
            .unwrap_or_else(|| {
                panic!(
                    "callback adapter body must contain POLL(3)/eq/or \
                     tail of the OR-pattern AFTER the WAIT match at \
                     offset {wait_idx}; body={body:?}"
                )
            });
        assert!(
            poll_idx > 0,
            "POLL_OR pattern must come after WAIT pattern in body \
             (locals interleave between them); poll_idx={poll_idx}"
        );
    }

    /// LS-A-8: For a `list<record { x: borrow<A>, y: borrow<B> }>` (or
    /// any list whose elements carry borrows to multiple distinct
    /// resource types), `analyze_call_site` must select the **correct
    /// per-type** `[resource-rep]` import for each inner-resource
    /// slot. A previous version did `resource_rep_imports.values()
    /// .next()` — HashMap iteration order, so the rep_func picked for
    /// each slot was effectively random, routing borrow handles of
    /// resource A through resource B's rep_func and vice versa
    /// (silent rep-vs-handle confusion across the cross-component
    /// handle boundary, H-4/H-4.2, UCA-A-7).
    ///
    /// The fix threads a pre-resolved `rep_import: Option<(String,
    /// String)>` through `InnerResource`, populated at site-
    /// requirements time; fact.rs looks the rep_func up per-type
    /// rather than via `.values().next()`.
    ///
    /// This test pins the per-type lookup. It builds adversarial
    /// inputs: two `InnerResource`s pointing at distinct rep_import
    /// keys, a `resource_rep_imports` map binding each key to a
    /// distinct func index, and asserts the resulting
    /// `options.inner_resource_fixups` pair each byte_offset with
    /// the **correct** func — never crossed.
    #[test]
    fn ls_a_8_inner_list_rep_func_selected_by_type_not_iteration_order() {
        use crate::resolver::{AdapterRequirements, CopyLayout, InnerResource};

        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let merged = empty_merged();

        // Adversarial inner-resources: borrow<A> at offset 0 and
        // borrow<B> at offset 4 (two i32 handles in the record).
        let rep_a_key = ("$root".to_string(), "[resource-rep]res_a".to_string());
        let rep_b_key = ("$root".to_string(), "[resource-rep]res_b".to_string());
        let inner_a = InnerResource {
            byte_offset: 0,
            resource_type_id: 100,
            is_owned: false,
            rep_import: Some(rep_a_key.clone()),
            guards: Vec::new(),
        };
        let inner_b = InnerResource {
            byte_offset: 4,
            resource_type_id: 200,
            is_owned: false,
            rep_import: Some(rep_b_key.clone()),
            guards: Vec::new(),
        };

        // Build a single Elements layout carrying both inner-
        // resources. The element_size + inner_pointers fields don't
        // matter for this assertion — `analyze_call_site` only walks
        // `inner_resources`.
        let layout = CopyLayout::Elements {
            element_size: 8,
            inner_pointers: Vec::new(),
            inner_resources: vec![inner_a, inner_b],
            element_align: crate::resolver::natural_align(8),
        };

        let requirements = AdapterRequirements {
            param_copy_layouts: vec![layout],
            ..Default::default()
        };

        let mut site = async_lift_site("[lift]list_of_borrows");
        site.requirements = requirements;
        site.is_async_lift = false;

        // Two distinct rep_func indices, deliberately chosen so a
        // HashMap-iteration `.values().next()` would pick wrongly
        // for at least one of them.
        let mut rep_imports = std::collections::HashMap::new();
        rep_imports.insert(rep_a_key.clone(), 100u32);
        rep_imports.insert(rep_b_key.clone(), 200u32);
        let new_imports = std::collections::HashMap::new();

        // Sample many times to make non-determinism observable. If the
        // impl picked `.values().next()`, hash-seed-randomised
        // iteration order would yield the wrong pairing under at
        // least some seeds; with the type-pinned lookup the result is
        // identical every run.
        for _ in 0..32 {
            let options = gen_.analyze_call_site(&site, &merged, &rep_imports, &new_imports);
            assert_eq!(
                options.inner_resource_fixups.len(),
                2,
                "both inner-resources must produce fixups; got {options:?}",
            );
            // Find the fixup tagged at offset 0 and 4 — they MUST map
            // to rep_func 100 and 200 respectively (i.e., the
            // resource type's own rep_func, not the other one).
            let off_0 = options
                .inner_resource_fixups
                .iter()
                .find(|f| f.byte_offset == 0)
                .expect("must have fixup at offset 0");
            let off_4 = options
                .inner_resource_fixups
                .iter()
                .find(|f| f.byte_offset == 4)
                .expect("must have fixup at offset 4");
            assert_eq!(
                off_0.rep_func, 100,
                "borrow<A> at offset 0 must select rep_a's func (100); got {off_0:?}",
            );
            assert_eq!(
                off_4.rep_func, 200,
                "borrow<B> at offset 4 must select rep_b's func (200); got {off_4:?}",
            );
        }
    }

    /// LS-A-8 sibling case: when an `InnerResource` has no
    /// `rep_import` (i.e., the resolver couldn't map the type id to
    /// an import), the fixup must be **skipped** with a warning —
    /// NOT fall back to an arbitrary HashMap entry, which was the
    /// pre-fix behavior.
    #[test]
    fn ls_a_8_no_rep_import_skips_fixup_rather_than_picking_arbitrary() {
        use crate::resolver::{AdapterRequirements, CopyLayout, InnerResource};

        let gen_ = FactStyleGenerator::new(AdapterConfig::default());
        let merged = empty_merged();

        let inner = InnerResource {
            byte_offset: 0,
            resource_type_id: 999,
            is_owned: false,
            rep_import: None, // resolver failed to map; pre-fix would `.values().next()`
            guards: Vec::new(),
        };

        let requirements = AdapterRequirements {
            param_copy_layouts: vec![CopyLayout::Elements {
                element_size: 4,
                inner_pointers: Vec::new(),
                inner_resources: vec![inner],
                element_align: crate::resolver::natural_align(4),
            }],
            ..Default::default()
        };

        let mut site = async_lift_site("[lift]list_borrow_unmapped");
        site.requirements = requirements;
        site.is_async_lift = false;

        // Even though imports are present, the lookup must skip when
        // rep_import is None — not silently fall back.
        let mut rep_imports = std::collections::HashMap::new();
        rep_imports.insert(
            ("$root".to_string(), "[resource-rep]res_other".to_string()),
            777u32,
        );
        let new_imports = std::collections::HashMap::new();

        let options = gen_.analyze_call_site(&site, &merged, &rep_imports, &new_imports);
        assert!(
            options.inner_resource_fixups.is_empty(),
            "InnerResource with rep_import=None must NOT produce a \
             fixup (pre-fix bug fell back to HashMap.values().next() \
             yielding 777 arbitrarily); got {options:?}",
        );
    }
}
