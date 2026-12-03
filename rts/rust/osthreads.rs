use core::ffi::{c_int, c_void};
use core::mem::{offset_of, size_of};

unsafe extern "C" {
    fn pthread_cond_destroy(cond: *mut c_void) -> c_int;
    fn pthread_cond_broadcast(cond: *mut c_void) -> c_int;
    fn pthread_cond_signal(cond: *mut c_void) -> c_int;
    fn pthread_mutex_destroy(mutex: *mut c_void) -> c_int;
    fn pthread_self() -> usize;
    fn sched_yield() -> c_int;
}

core::arch::global_asm!(".hidden ghc_rust_condition_close");
core::arch::global_asm!(".hidden ghc_rust_condition_broadcast");
core::arch::global_asm!(".hidden ghc_rust_condition_signal");
core::arch::global_asm!(".hidden ghc_rust_yield_thread");
core::arch::global_asm!(".hidden ghc_rust_os_thread_id");
core::arch::global_asm!(".hidden ghc_rust_os_thread_is_alive");
core::arch::global_asm!(".hidden ghc_rust_mutex_close");

/// Close a condition variable after its waiters have left.
#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_condition_close(cond: *mut c_void) -> c_int {
    unsafe { pthread_cond_destroy(cond) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_condition_broadcast(cond: *mut c_void) -> c_int {
    unsafe { pthread_cond_broadcast(cond) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_condition_signal(cond: *mut c_void) -> c_int {
    unsafe { pthread_cond_signal(cond) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_yield_thread() {
    unsafe { sched_yield() };
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_os_thread_id() -> usize {
    unsafe { pthread_self() }
}

#[unsafe(no_mangle)]
extern "C" fn ghc_rust_os_thread_is_alive() -> bool {
    true
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_mutex_close(mutex: *mut c_void) {
    unsafe { pthread_mutex_destroy(mutex) };
}

const NANOSECONDS_PER_SECOND: i64 = 1_000_000_000;

#[repr(C)]
struct Timespec {
    tv_sec: i64,
    tv_nsec: i64,
}

const _: () = {
    assert!(size_of::<Timespec>() == 16);
    assert!(offset_of!(Timespec, tv_nsec) == 8);
};

// Note [Condition deadline arithmetic]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
// C reads the condition clock. Rust adds the RTS duration and normalizes
// nanoseconds. The seconds addition uses the native x86-64 unsigned result.
core::arch::global_asm!(".hidden ghc_rust_condition_deadline");

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_condition_deadline(ts: *mut Timespec, timeout: i64) {
    unsafe {
        let seconds = timeout / NANOSECONDS_PER_SECOND;
        let remainder = timeout % NANOSECONDS_PER_SECOND;
        let nanos = (*ts).tv_nsec.wrapping_add(remainder);
        let carry = nanos / NANOSECONDS_PER_SECOND;
        (*ts).tv_sec = ((*ts).tv_sec as u64)
            .wrapping_add(seconds as u64)
            .wrapping_add(carry as u64) as i64;
        (*ts).tv_nsec = nanos % NANOSECONDS_PER_SECOND;
    }
}
