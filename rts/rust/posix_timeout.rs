use core::ffi::{c_int, c_long};
use core::mem::{offset_of, size_of};
use core::ptr::null_mut;

// Keep these poll and select limits in sync with the C fallback in posix/Timeout.c.
const MAX_POLL_MS: i64 = i32::MAX as i64 / 1000;
const MAX_POLL_NS: i64 = MAX_POLL_MS * 1_000_000;
const MAX_SELECT_SECONDS: i64 = 2_678_400;

#[repr(C)]
struct Timespec {
    tv_sec: c_long,
    tv_nsec: c_long,
}

#[repr(C)]
struct Timeval {
    tv_sec: c_long,
    tv_usec: c_long,
}

const _: () = {
    assert!(size_of::<Timespec>() == 16);
    assert!(offset_of!(Timespec, tv_sec) == 0);
    assert!(offset_of!(Timespec, tv_nsec) == 8);
    assert!(size_of::<Timeval>() == 16);
    assert!(offset_of!(Timeval, tv_sec) == 0);
    assert!(offset_of!(Timeval, tv_usec) == 8);
};

core::arch::global_asm!(
    ".hidden ghc_rust_timeout_as_poll_timeout",
    ".hidden ghc_rust_timeout_as_timespec",
    ".hidden ghc_rust_timeout_as_timeval",
);

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_timeout_as_poll_timeout(waittime: i64) -> c_int {
    if waittime <= 0 {
        return waittime as c_int;
    }
    if waittime >= MAX_POLL_NS {
        MAX_POLL_MS as c_int
    } else {
        ((waittime + 999_999) / 1_000_000) as c_int
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_timeout_as_timespec(
    waittime: i64,
    tv: *mut Timespec,
) -> *mut Timespec {
    if waittime < 0 {
        return null_mut();
    }
    unsafe {
        *tv = if waittime < MAX_POLL_NS {
            Timespec {
                tv_sec: waittime / 1_000_000_000,
                tv_nsec: waittime % 1_000_000_000,
            }
        } else {
            Timespec {
                tv_sec: MAX_POLL_MS / 1000,
                tv_nsec: 0,
            }
        };
    }
    tv
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_timeout_as_timeval(waittime: i64, tv: *mut Timeval) -> *mut Timeval {
    if waittime < 0 {
        return null_mut();
    }
    let seconds = waittime / 1_000_000_000;
    unsafe {
        *tv = if seconds < MAX_SELECT_SECONDS {
            Timeval {
                tv_sec: seconds,
                tv_usec: (waittime / 1000) % 1_000_000,
            }
        } else {
            Timeval {
                tv_sec: MAX_SELECT_SECONDS,
                tv_usec: 0,
            }
        };
    }
    tv
}
