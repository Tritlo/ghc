use core::ffi::{c_int, c_void};
use core::mem::{offset_of, size_of};
use core::slice;

#[repr(C)]
struct SectionIndex {
    start: usize,
    end: usize,
    object: *mut c_void,
}

const _: () = {
    assert!(size_of::<SectionIndex>() == 24);
    assert!(offset_of!(SectionIndex, start) == 0);
    assert!(offset_of!(SectionIndex, end) == 8);
    assert!(offset_of!(SectionIndex, object) == 16);
};

core::arch::global_asm!(".hidden ghc_rust_find_section_idx");

/// Return the last section that starts before `addr` if it contains `addr`.
///
/// # Safety
/// `indices` must point to `n_sections` sorted entries when the count is
/// positive.
#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_find_section_idx(
    indices: *const SectionIndex,
    n_sections: c_int,
    addr: usize,
) -> c_int {
    if n_sections <= 0 {
        return -1;
    }
    let entries = unsafe { slice::from_raw_parts(indices, n_sections as usize) };
    let upper = entries.partition_point(|entry| entry.start <= addr);
    if upper == 0 || addr >= entries[upper - 1].end {
        -1
    } else {
        (upper - 1) as c_int
    }
}
