use core::ffi::{c_int, c_long, c_void};
use core::mem::{offset_of, size_of};
use core::ptr;
use core::sync::atomic::{AtomicBool, AtomicI32, Ordering};

#[repr(C)]
struct Timespec {
    sec: i64,
    nsec: i64,
}

const _: () = assert!(size_of::<Timespec>() == 16);

#[derive(Default)]
#[repr(C)]
struct Timeval {
    sec: c_long,
    usec: c_long,
}

#[derive(Default)]
#[repr(C)]
struct Rusage {
    utime: Timeval,
    stime: Timeval,
    _before_majflt: [c_long; 5],
    majflt: c_long,
    _after_majflt: [c_long; 8],
}

const _: () = assert!(size_of::<Timeval>() == 16 && offset_of!(Timeval, usec) == 8);
const _: () = assert!(size_of::<Rusage>() == 144 && offset_of!(Rusage, majflt) == 72);

unsafe extern "C" {
    fn clock_gettime(clock: c_int, time: *mut Timespec) -> c_int;
    fn clock_getcpuclockid(pid: c_int, clock: *mut c_int) -> c_int;
    fn sysconf(name: c_int) -> c_long;
    fn getrusage(who: c_int, usage: *mut Rusage) -> c_int;
    fn gettimeofday(time: *mut Timeval, zone: *mut c_void) -> c_int;
}

core::arch::global_asm!(".hidden ghc_rust_clock_time_ns");
core::arch::global_asm!(".hidden ghc_rust_thread_cpu_clock_usable");
core::arch::global_asm!(".hidden ghc_rust_process_cpu_clock_usable");
core::arch::global_asm!(".hidden ghc_rust_process_cpu_time_fallback");
core::arch::global_asm!(".hidden ghc_rust_unix_epoch_time");
core::arch::global_asm!(".hidden ghc_rust_page_faults");

static THREAD_CLOCK_CHECKED: AtomicBool = AtomicBool::new(false);
static PROCESS_CLOCK_RESULT: AtomicI32 = AtomicI32::new(-2);

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_thread_cpu_clock_usable() -> bool {
    if !THREAD_CLOCK_CHECKED.load(Ordering::Relaxed) {
        let mut clock = 0;
        if unsafe { clock_getcpuclockid(0, &raw mut clock) } != 0 {
            return false;
        }
        THREAD_CLOCK_CHECKED.store(true, Ordering::Relaxed);
    }
    true
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_process_cpu_clock_usable(sc_cputime: c_int) -> bool {
    let mut result = PROCESS_CLOCK_RESULT.load(Ordering::Relaxed);
    if result == -2 {
        result = unsafe { sysconf(sc_cputime) } as c_int;
        PROCESS_CLOCK_RESULT.store(result, Ordering::Relaxed);
    }
    result != -1
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_clock_time_ns(clock: c_int, out: *mut u64) -> c_int {
    unsafe {
        let mut time = Timespec { sec: 0, nsec: 0 };
        let status = clock_gettime(clock, &raw mut time);
        if status == 0 {
            out.write(time.sec.wrapping_mul(1_000_000_000).wrapping_add(time.nsec) as u64);
        }
        status
    }
}

fn read_rusage(who: c_int) -> Rusage {
    let mut usage = Rusage::default();
    unsafe { getrusage(who, &raw mut usage) };
    usage
}

#[unsafe(no_mangle)]
extern "C" fn ghc_rust_process_cpu_time_fallback(who: c_int) -> i64 {
    let usage = read_rusage(who);
    usage
        .utime
        .sec
        .wrapping_add(usage.stime.sec)
        .wrapping_mul(1_000_000_000)
        .wrapping_add(
            usage
                .utime
                .usec
                .wrapping_add(usage.stime.usec)
                .wrapping_mul(1_000),
        )
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_unix_epoch_time(sec: *mut u64, nsec: *mut u32) {
    let mut time = Timeval::default();
    unsafe { gettimeofday(&raw mut time, ptr::null_mut()) };
    unsafe {
        sec.write(time.sec as u64);
        nsec.write(time.usec.wrapping_mul(1_000) as u32);
    }
}

#[unsafe(no_mangle)]
extern "C" fn ghc_rust_page_faults(who: c_int) -> u64 {
    read_rusage(who).majflt as u64
}
