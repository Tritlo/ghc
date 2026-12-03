use core::ffi::{CStr, c_char, c_int};

core::arch::global_asm!(".hidden ghc_rust_select_io_manager");
core::arch::global_asm!(".hidden ghc_rust_show_io_manager");

// The C caller checks the available manager set and enum values for each way.
#[unsafe(no_mangle)]
pub extern "C" fn ghc_rust_select_io_manager(flag: c_int, threaded: bool) -> c_int {
    match (threaded, flag) {
        (true, 0 | 4) => 0,  // mio
        (false, 0 | 3) => 2, // poll
        (false, 1) => 0,     // select
        (false, 2) => 1,     // selectbis
        _ => -1,
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn ghc_rust_show_io_manager(manager: c_int, threaded: bool) -> *mut c_char {
    let name = match (threaded, manager) {
        (true, 0) => c"mio",
        (false, 0) => c"select",
        (false, 1) => c"selectbis",
        (false, 2) => c"poll",
        _ => return core::ptr::null_mut(),
    };
    name.as_ptr().cast_mut()
}

/// Parse a native I/O manager name and check the available manager mask.
///
/// The C caller checks the flag and result values.
///
/// # Safety
///
/// `name` must point to a terminated string. `flag` must be writable when the
/// requested manager is available.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_parse_io_manager_flag(
    name: *const c_char,
    flag: *mut c_int,
    available: u32,
) -> c_int {
    let requested = match unsafe { CStr::from_ptr(name) }.to_bytes() {
        b"auto" | b"native" | b"posix" => 0,
        b"select" => 1,
        b"selectbis" => 2,
        b"poll" => 3,
        b"mio" => 4,
        b"winio" => 5,
        b"win32-legacy" => 6,
        _ => return 2,
    };

    if requested != 0 && available & (1 << requested) == 0 {
        return 1;
    }
    unsafe { flag.write(requested) };
    0
}

/// Return the byte multiplier for an RTS size suffix, or zero for an unknown suffix.
#[unsafe(no_mangle)]
pub extern "C" fn ghc_rust_rts_size_unit(suffix: u8, word_size: usize) -> u64 {
    match suffix {
        b't' | b'T' => 1 << 40,
        b'g' | b'G' => 1 << 30,
        b'm' | b'M' => 1 << 20,
        b'k' | b'K' => 1 << 10,
        b'w' | b'W' => word_size as u64,
        b'b' | b'B' | 0 => 1,
        _ => 0,
    }
}
