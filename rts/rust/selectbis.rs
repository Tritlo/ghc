#![no_std]

use core::ffi::c_int;

/// Check whether select can represent a file descriptor.
#[unsafe(no_mangle)]
pub extern "C" fn ghc_rust_selectbis_fd_in_range(fd: c_int, max: c_int) -> bool {
    fd >= 0 && fd < max
}
