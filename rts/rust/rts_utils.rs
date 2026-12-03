use core::ffi::{CStr, c_char, c_int, c_void};
use core::ptr::{copy_nonoverlapping, null_mut};

unsafe extern "C" {
    fn strnlen(s: *const c_char, maxlen: usize) -> usize;
    fn stgMallocBytes(size: usize, label: *const c_char) -> *mut c_void;
    fn nanosleep(request: *const Timespec, remaining: *mut Timespec) -> c_int;
    fn __errno_location() -> *mut c_int;
}

#[repr(C)]
struct Timespec {
    seconds: i64,
    nanoseconds: i64,
}

core::arch::global_asm!(".hidden stgStrndup");
core::arch::global_asm!(".hidden showStgWord64");
core::arch::global_asm!(".hidden ghc_rust_drop_extension");
core::arch::global_asm!(".hidden ghc_rust_rts_sleep");

/// Sleep for a duration in nanoseconds. Retry after an interrupt.
///
/// C checks the native `timespec` layout and supplies the interrupt code.
#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_rts_sleep(delay: i64, interrupted: c_int) -> c_int {
    let mut request = Timespec {
        seconds: delay / 1_000_000_000,
        nanoseconds: delay % 1_000_000_000,
    };
    loop {
        let result = unsafe { nanosleep(&raw const request, &raw mut request) };
        if result != -1 || unsafe { *__errno_location() } != interrupted {
            return result;
        }
    }
}

/// Remove a matching suffix from a mutable path.
///
/// The suffix must be shorter than the path, as in the C entry.
///
/// # Safety
///
/// Both pointers must reference terminated strings. `path` must be writable.
#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_drop_extension(path: *mut c_char, extension: *const c_char) {
    unsafe {
        let path_bytes = CStr::from_ptr(path).to_bytes();
        let suffix = CStr::from_ptr(extension).to_bytes();
        if suffix.len() < path_bytes.len() && path_bytes.ends_with(suffix) {
            path.add(path_bytes.len() - suffix.len()).write(0);
        }
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn stgStrndup(s: *const c_char, limit: usize) -> *mut c_char {
    unsafe {
        let len = strnlen(s, limit);
        let dest = stgMallocBytes(len.wrapping_add(1), c"stgStrndup".as_ptr()).cast::<c_char>();
        if dest.is_null() {
            return null_mut();
        }
        if len != 0 {
            copy_nonoverlapping(s, dest, len);
        }
        dest.add(len).write(0);
        dest
    }
}

// Note [Word64 formatting buffer]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
// A Word64 has at most 20 decimal digits. Grouping adds at most 6 commas.
// The caller supplies space for those 26 bytes and a final zero byte.
#[unsafe(no_mangle)]
unsafe extern "C" fn showStgWord64(mut value: u64, out: *mut c_char, commas: bool) -> *mut c_char {
    let mut reversed = [0_u8; 26];
    let mut len = 0;
    let mut group = 0;

    loop {
        unsafe {
            reversed
                .as_mut_ptr()
                .add(len)
                .write(b'0' + (value % 10) as u8)
        };
        len += 1;
        group += 1;
        value /= 10;
        if value == 0 {
            break;
        }
        if commas && group == 3 {
            unsafe { reversed.as_mut_ptr().add(len).write(b',') };
            len += 1;
            group = 0;
        }
    }

    for i in 0..len {
        unsafe {
            out.add(i)
                .write(*reversed.as_ptr().add(len - i - 1) as c_char)
        };
    }
    unsafe { out.add(len).write(0) };
    out
}
