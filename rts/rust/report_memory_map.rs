use core::ffi::{c_char, c_int, c_void};

unsafe extern "C" {
    fn fread(buffer: *mut c_void, size: usize, count: usize, file: *mut c_void) -> usize;
    fn ferror(file: *mut c_void) -> c_int;
    fn __errno_location() -> *mut c_int;
    fn strerror(error: c_int) -> *const c_char;
    fn debugBelch(format: *const c_char, ...);
}

core::arch::global_asm!(".hidden ghc_rust_report_memory_map");

// Note [Memory-map read bound]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~~~
// fread returns at most the requested 255 bytes. The buffer has one
// extra byte for the terminator. This bound permits unchecked indexing.
#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_report_memory_map(file: *mut c_void) {
    unsafe {
        let mut buffer = [0u8; 256];
        loop {
            let count = fread(buffer.as_mut_ptr().cast(), 1, buffer.len() - 1, file);
            let read_errno = *__errno_location();
            if count > 0 {
                *buffer.get_unchecked_mut(count) = 0;
                debugBelch(c"%s".as_ptr(), buffer.as_ptr().cast::<c_char>());
            }
            if count < buffer.len() - 1 {
                if ferror(file) != 0 {
                    debugBelch(c"  Error: %s\n".as_ptr(), strerror(read_errno));
                }
                break;
            }
        }
    }
}
