use core::ffi::{c_int, c_short, c_uint};
use core::mem::{offset_of, size_of};
use core::sync::atomic::{AtomicBool, Ordering};

static PAUSE_REQUEST: AtomicBool = AtomicBool::new(false);
static EXIT_REQUEST: AtomicBool = AtomicBool::new(false);

#[repr(C)]
struct Timespec {
    seconds: i64,
    nanoseconds: i64,
}

#[repr(C)]
struct PollFd {
    fd: c_int,
    events: c_short,
    revents: c_short,
}

const _: () = {
    assert!(size_of::<Timespec>() == 16);
    assert!(offset_of!(Timespec, nanoseconds) == 8);
    assert!(size_of::<PollFd>() == 8);
    assert!(offset_of!(PollFd, events) == 4);
};

core::arch::global_asm!(
    ".hidden ghc_rust_ticker_init_requests",
    ".hidden ghc_rust_ticker_load_requests",
    ".hidden ghc_rust_ticker_set_paused",
    ".hidden ghc_rust_ticker_exit_requested",
    ".hidden ghc_rust_ticker_request_exit",
    ".hidden ghc_rust_ticker_init_timeout",
    ".hidden ghc_rust_ticker_init_pollfd",
);

/// Set the interval for the native ppoll ticker.
///
/// # Safety
///
/// `timeout` must point to a writable native timespec.
#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_ticker_init_timeout(timeout: *mut Timespec, interval: i64) {
    unsafe {
        (*timeout).seconds = interval / 1_000_000_000;
        (*timeout).nanoseconds = interval % 1_000_000_000;
    }
}

/// Set the descriptor and event mask for the native ppoll ticker.
///
/// # Safety
///
/// `pollfd` must point to a writable native pollfd.
#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_ticker_init_pollfd(pollfd: *mut PollFd, fd: c_int, events: c_short) {
    unsafe {
        (*pollfd).fd = fd;
        (*pollfd).events = events;
    }
}

#[unsafe(no_mangle)]
extern "C" fn ghc_rust_ticker_init_requests() {
    PAUSE_REQUEST.store(true, Ordering::Relaxed);
    EXIT_REQUEST.store(false, Ordering::Relaxed);
}

#[unsafe(no_mangle)]
extern "C" fn ghc_rust_ticker_load_requests() -> c_uint {
    let paused = PAUSE_REQUEST.load(Ordering::Acquire);
    let exit = EXIT_REQUEST.load(Ordering::Relaxed);
    c_uint::from(paused) | (c_uint::from(exit) << 1)
}

#[unsafe(no_mangle)]
extern "C" fn ghc_rust_ticker_set_paused(paused: bool) {
    PAUSE_REQUEST.store(paused, Ordering::Release);
}

#[unsafe(no_mangle)]
extern "C" fn ghc_rust_ticker_exit_requested() -> bool {
    EXIT_REQUEST.load(Ordering::Relaxed)
}

#[unsafe(no_mangle)]
extern "C" fn ghc_rust_ticker_request_exit() {
    EXIT_REQUEST.store(true, Ordering::Release);
}
