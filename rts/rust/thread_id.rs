use core::ffi::{c_int, c_void};

core::arch::global_asm!(".hidden ghc_rust_eq_thread");
core::arch::global_asm!(".hidden ghc_rust_cmp_thread_ids");
core::arch::global_asm!(".hidden ghc_rust_read_thread_id");

#[unsafe(no_mangle)]
extern "C" fn ghc_rust_eq_thread(left: *const c_void, right: *const c_void) -> bool {
    left == right
}

#[unsafe(no_mangle)]
extern "C" fn ghc_rust_cmp_thread_ids(left: u64, right: u64) -> c_int {
    if left < right { -1 } else { 1 }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_read_thread_id(id: *const u64) -> u64 {
    unsafe { id.read() }
}
