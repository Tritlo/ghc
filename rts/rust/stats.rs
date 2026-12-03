use core::ptr;

core::arch::global_asm!(".hidden ghc_rust_stats_times");

/// Calculate derived times from a copied RTS statistics record.
///
/// # Safety
///
/// `out` must point to four writable `i64` values. The outputs are CPU,
/// elapsed, mutator CPU, and mutator elapsed times, in that order.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_stats_times(
    current_cpu: i64,
    current_elapsed: i64,
    init_cpu: i64,
    init_elapsed: i64,
    gc_cpu: i64,
    gc_elapsed: i64,
    nonmoving_gc_cpu: i64,
    out: *mut i64,
) {
    let cpu = current_cpu.wrapping_sub(init_cpu);
    let elapsed = current_elapsed.wrapping_sub(init_elapsed);
    unsafe {
        ptr::write(out, cpu);
        ptr::write(out.add(1), elapsed);
        ptr::write(
            out.add(2),
            cpu.wrapping_sub(gc_cpu).wrapping_sub(nonmoving_gc_cpu),
        );
        ptr::write(out.add(3), elapsed.wrapping_sub(gc_elapsed));
    }
}
