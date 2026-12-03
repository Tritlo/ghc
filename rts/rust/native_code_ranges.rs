use core::ffi::{c_char, c_void};
use core::mem::{offset_of, size_of};

#[repr(C)]
struct NativeCodeRange {
    start: *mut c_void,
    end: *mut c_void,
    next: *mut NativeCodeRange,
}

const _: () = {
    assert!(size_of::<NativeCodeRange>() == 24);
    assert!(offset_of!(NativeCodeRange, start) == 0);
    assert!(offset_of!(NativeCodeRange, end) == 8);
    assert!(offset_of!(NativeCodeRange, next) == 16);
};

unsafe extern "C" {
    fn stgMallocBytes(size: usize, message: *const c_char) -> *mut c_void;
    fn stgFree(pointer: *mut c_void);
}

core::arch::global_asm!(
    ".hidden ghc_rust_add_native_code_range",
    ".hidden ghc_rust_free_native_code_ranges",
);

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_add_native_code_range(
    head: *mut *mut NativeCodeRange,
    base: usize,
    vaddr: usize,
    size: usize,
) {
    unsafe {
        let range = stgMallocBytes(size_of::<NativeCodeRange>(), c"loadNativeObjCb_".as_ptr())
            .cast::<NativeCodeRange>();
        let start = base.wrapping_add(vaddr);
        (*range).start = start as *mut c_void;
        (*range).end = start.wrapping_add(size) as *mut c_void;
        (*range).next = *head;
        *head = range;
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_free_native_code_ranges(mut range: *mut NativeCodeRange) {
    unsafe {
        while !range.is_null() {
            let next = (*range).next;
            stgFree(range.cast());
            range = next;
        }
    }
}
