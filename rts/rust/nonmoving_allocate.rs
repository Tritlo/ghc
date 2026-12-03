use core::arch::x86_64::{_mm_cmpeq_epi8, _mm_loadu_si128, _mm_movemask_epi8, _mm_setzero_si128};
use core::ffi::{c_int, c_void};

unsafe extern "C" {
    fn memchr(bytes: *const c_void, byte: c_int, count: usize) -> *mut c_void;
}

core::arch::global_asm!(".hidden ghc_rust_advance_next_free");

/// Find the next zero bitmap entry after the allocated block.
///
/// # Safety
/// `bitmap` must contain `block_count` bytes, and `current` must be less than
/// `block_count`.
#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_advance_next_free(
    bitmap: *const u8,
    current: u16,
    block_count: u32,
) -> u16 {
    let start = usize::from(current) + 1;
    let count = block_count as usize;
    if start + 16 <= count {
        // Check the first 16 bytes locally. Use memchr for longer scans.
        let bytes = unsafe { _mm_loadu_si128(bitmap.add(start).cast()) };
        let mask = unsafe { _mm_movemask_epi8(_mm_cmpeq_epi8(bytes, _mm_setzero_si128())) };
        if mask != 0 {
            return (start + mask.trailing_zeros() as usize) as u16;
        }
    } else {
        for index in start..count {
            if unsafe { *bitmap.add(index) } == 0 {
                return index as u16;
            }
        }
        return block_count as u16;
    }
    let tail = start + 16;
    let found = unsafe { memchr(bitmap.add(tail).cast(), 0, count - tail) };
    if found.is_null() {
        block_count as u16
    } else {
        (found as usize - bitmap as usize) as u16
    }
}
