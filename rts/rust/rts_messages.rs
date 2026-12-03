use core::ffi::{c_char, c_int, c_uint, c_void};

unsafe extern "C" {
    fn barf(format: *const c_char, ...) -> !;
    fn errorBelch(format: *const c_char, ...);
    fn fprintf(stream: *mut c_void, format: *const c_char, ...) -> c_int;
}

/// Print the default allocation failure message to the supplied C stream.
///
/// # Safety
///
/// The caller must pass a valid C stream and a terminated message string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_malloc_fail_hook(
    request_size: usize,
    message: *const c_char,
    stream: *mut c_void,
) {
    unsafe {
        fprintf(
            stream,
            c"malloc: failed on request for %lu bytes; message: %s\n".as_ptr(),
            request_size,
            message,
        );
    }
}

/// Print the default stack overflow message and its enabled suggestion.
#[unsafe(no_mangle)]
pub extern "C" fn ghc_rust_stack_overflow_hook(
    stack_size: usize,
    suggestions: c_int,
    all_options: c_int,
) {
    unsafe {
        errorBelch(
            c"Stack space overflow: current size %lu bytes.".as_ptr(),
            stack_size,
        );
        if suggestions != 0 {
            if all_options != 0 {
                errorBelch(c"Use `+RTS -Ksize -RTS' to increase it.".as_ptr());
            } else {
                errorBelch(
                    c"Relink with -rtsopts and use `+RTS -Ksize -RTS' to increase it.".as_ptr(),
                );
            }
        }
    }
}

/// Print the default heap exhaustion message and its enabled suggestion.
#[unsafe(no_mangle)]
pub extern "C" fn ghc_rust_out_of_heap_hook(
    heap_size: usize,
    suggestions: c_int,
    all_options: c_int,
) {
    unsafe {
        if heap_size == 0 {
            errorBelch(c"Out of memory\n".as_ptr());
        } else {
            errorBelch(c"Heap exhausted;".as_ptr());
            errorBelch(
                c"Current maximum heap size is %lu bytes (%lu MB).".as_ptr(),
                heap_size,
                heap_size / (1024 * 1024),
            );
            if suggestions != 0 {
                if all_options != 0 {
                    errorBelch(c"Use `+RTS -M<size>' to increase it.".as_ptr());
                } else {
                    errorBelch(
                        c"Relink with -rtsopts and use `+RTS -M<size>' to increase it.".as_ptr(),
                    );
                }
            }
        }
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn sbarf(message: *const c_char) -> ! {
    unsafe { barf(c"%s".as_ptr(), message) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn pbarf(format: *const c_char, ptr: *mut c_void) -> ! {
    unsafe { barf(format, ptr) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ssbarf(format: *const c_char, message: *const c_char) -> ! {
    unsafe { barf(format, message) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn _assertFail(filename: *const c_char, line: c_uint) -> ! {
    unsafe {
        barf(
            c"ASSERTION FAILED: file %s, line %u\n".as_ptr(),
            filename,
            line,
        )
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn _warnFail(filename: *const c_char, line: c_uint) {
    unsafe {
        errorBelch(
            c"ASSERTION FAILED: file %s, line %u\n".as_ptr(),
            filename,
            line,
        )
    };
}
