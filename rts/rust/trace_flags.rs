use core::ffi::c_int;

const FLAG_COUNT: usize = 8;

core::arch::global_asm!(".hidden ghc_rust_update_trace_flag_cache");

/// Build the eight-byte cache from the RTS trace and debug flags.
///
/// C checks the cache layout and supplies the source flags.
///
/// # Safety
///
/// `cache` must point to the writable cache checked at the C call site.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_update_trace_flag_cache(
    cache: *mut u8,
    trace_scheduler: bool,
    trace_gc: bool,
    trace_nonmoving_gc: bool,
    trace_spark_sampled: bool,
    trace_spark_full: bool,
    trace_user: bool,
    trace_ipe: bool,
    debug_scheduler: bool,
    debug_gc: bool,
    debug_sparks: bool,
    debug_ipe: bool,
) {
    let scheduler = trace_scheduler || debug_scheduler;
    let gc = trace_gc || debug_gc || debug_scheduler;
    let spark_full = trace_spark_full || debug_sparks;
    let ipe = trace_ipe || debug_ipe;
    let cap = scheduler || gc || trace_spark_sampled || spark_full || trace_user || ipe;
    let flags = [
        scheduler,
        gc,
        trace_nonmoving_gc,
        trace_spark_sampled,
        spark_full,
        trace_user,
        cap,
        ipe,
    ];
    for (index, value) in flags.into_iter().enumerate() {
        unsafe { cache.add(index).write(value as u8) };
    }
}

/// Read one byte from the C trace-flag cache.
///
/// # Safety
///
/// `cache` must point to the eight-byte cache checked at the C call site.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_get_trace_flag(cache: *const u8, flag: c_int) -> bool {
    let index = flag as usize;
    index < FLAG_COUNT && unsafe { cache.add(index).read() != 0 }
}

/// Write one byte in the C trace-flag cache.
///
/// # Safety
///
/// `cache` must point to the eight-byte cache checked at the C call site.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_set_trace_flag(cache: *mut u8, flag: c_int, value: bool) {
    let index = flag as usize;
    if index < FLAG_COUNT {
        unsafe { cache.add(index).write(value as u8) };
    }
}
