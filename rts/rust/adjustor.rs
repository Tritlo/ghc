use core::ffi::{CStr, c_char, c_int};

core::arch::global_asm!(".hidden ghc_rust_total_argument_size");

/// Count the argument type bytes on native 64-bit targets.
///
/// # Safety
///
/// `type_string` must point to a NUL-terminated string.
#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_total_argument_size(type_string: *const c_char) -> c_int {
    unsafe { CStr::from_ptr(type_string) }.to_bytes().len() as c_int
}
