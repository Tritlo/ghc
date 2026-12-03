use core::ffi::{c_char, c_int, c_void};
use core::mem::size_of;

unsafe extern "C" {
    fn stgMallocBytes(size: usize, label: *const c_char) -> *mut c_void;
    fn stgReallocBytes(pointer: *mut c_void, size: usize, label: *const c_char) -> *mut c_void;
}

/// Grow the user-signal handler table and initialize its new slots.
///
/// # Safety
///
/// The caller must hold the signal-table lock and block the installed signal.
/// `table` and `count` must point to the RTS table state. The allocator must
/// return writable storage or terminate the process on failure.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_more_signal_handlers(
    table: *mut *mut isize,
    count: *mut isize,
    signal: c_int,
    default_action: isize,
) {
    let old_count = unsafe { count.read() };
    if (signal as isize) < old_count {
        return;
    }

    let new_count = signal as isize + 1;
    let bytes = new_count as usize * size_of::<isize>();
    let old_table = unsafe { table.read() };
    let grown = if old_table.is_null() {
        unsafe { stgMallocBytes(bytes, c"more_handlers".as_ptr()) }
    } else {
        unsafe { stgReallocBytes(old_table.cast(), bytes, c"more_handlers".as_ptr()) }
    }
    .cast::<isize>();

    unsafe { table.write(grown) };
    for index in old_count..new_count {
        unsafe { grown.add(index as usize).write(default_action) };
    }
    unsafe { count.write(new_count) };
}
