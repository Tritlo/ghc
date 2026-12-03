use core::ffi::{c_int, c_void};
use core::mem::{offset_of, size_of};

#[repr(C)]
struct InitFiniList {
    section: *mut c_void,
    priority: u32,
    kind: c_int,
    next: *mut InitFiniList,
}

const _: () = {
    assert!(size_of::<InitFiniList>() == 24);
    assert!(offset_of!(InitFiniList, section) == 0);
    assert!(offset_of!(InitFiniList, priority) == 8);
    assert!(offset_of!(InitFiniList, kind) == 12);
    assert!(offset_of!(InitFiniList, next) == 16);
};

unsafe extern "C" {
    fn stgMallocBytes(size: usize, message: *const core::ffi::c_char) -> *mut c_void;
    fn stgFree(pointer: *mut c_void);
}

core::arch::global_asm!(
    ".hidden ghc_rust_add_init_fini",
    ".hidden ghc_rust_free_init_fini_list",
);

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_add_init_fini(
    head: *mut *mut InitFiniList,
    section: *mut c_void,
    kind: c_int,
    priority: u32,
) {
    unsafe {
        let node = stgMallocBytes(size_of::<InitFiniList>(), c"addInitFini".as_ptr())
            .cast::<InitFiniList>();
        (*node).section = section;
        (*node).kind = kind;
        (*node).priority = priority;
        (*node).next = *head;
        *head = node;
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_free_init_fini_list(mut node: *mut InitFiniList) {
    unsafe {
        while !node.is_null() {
            let next = (*node).next;
            stgFree(node.cast());
            node = next;
        }
    }
}
