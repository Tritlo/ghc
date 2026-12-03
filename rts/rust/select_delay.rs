use core::ffi::c_long;

// Note [Select delay saturation]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
// On this 64-bit target, LowResTime has nanosecond resolution. Return the
// maximum Time when a microsecond delay would overflow the signed Time value.
core::arch::global_asm!(".hidden ghc_rust_select_delay_target");

#[unsafe(no_mangle)]
extern "C" fn ghc_rust_select_delay_target(microseconds: c_long, elapsed: i64) -> usize {
    let remaining = (i64::MAX - elapsed) / 1_000;
    if microseconds > remaining {
        i64::MAX as usize
    } else {
        elapsed.wrapping_add(microseconds.wrapping_mul(1_000)) as usize
    }
}
