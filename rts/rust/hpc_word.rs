use core::ffi::{c_int, c_void};

unsafe extern "C" {
    fn getc(file: *mut c_void) -> c_int;
}

// Note [HPC numeric stream]
// ~~~~~~~~~~~~~~~~~~~~~~~~~
// C owns the .tix file and its current character. Rust consumes only decimal
// digits and leaves the first non-digit character for the C parser.
core::arch::global_asm!(".hidden ghc_rust_hpc_expect_word64");

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_hpc_expect_word64(file: *mut c_void, current: *mut c_int) -> u64 {
    let mut value = 0_u64;
    unsafe {
        while (*current >= b'0' as c_int) && (*current <= b'9' as c_int) {
            value = value
                .wrapping_mul(10)
                .wrapping_add((*current - b'0' as c_int) as u64);
            *current = getc(file);
        }
    }
    value
}
