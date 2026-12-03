use core::ffi::{c_int, c_void};
use core::ptr::null_mut;
use core::sync::atomic::{AtomicPtr, Ordering};

unsafe extern "C" {
    fn tcsetattr(fd: c_int, action: c_int, termios: *const c_void) -> c_int;
}

static SAVED_TERMIOS: [AtomicPtr<c_void>; 3] = [const { AtomicPtr::new(null_mut()) }; 3];

core::arch::global_asm!(
    ".hidden ghc_rust_get_saved_termios",
    ".hidden ghc_rust_set_saved_termios",
    ".hidden ghc_rust_restore_termios",
);

/// Restore the saved terminal settings on standard descriptors.
///
/// C blocks SIGTTOU around this call.
#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_restore_termios(action: c_int) {
    for (fd, saved) in SAVED_TERMIOS.iter().enumerate() {
        let termios = saved.load(Ordering::Relaxed);
        if !termios.is_null() {
            unsafe { tcsetattr(fd as c_int, action, termios) };
        }
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_get_saved_termios(fd: c_int) -> *mut c_void {
    match usize::try_from(fd)
        .ok()
        .and_then(|index| SAVED_TERMIOS.get(index))
    {
        Some(slot) => slot.load(Ordering::Relaxed),
        None => null_mut(),
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_set_saved_termios(fd: c_int, ts: *mut c_void) {
    if let Some(slot) = usize::try_from(fd)
        .ok()
        .and_then(|index| SAVED_TERMIOS.get(index))
    {
        slot.store(ts, Ordering::Relaxed);
    }
}
