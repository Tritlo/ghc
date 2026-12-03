use core::hint::spin_loop;
use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

unsafe extern "C" {
    fn yieldThread();
}

// Note [Shared spin-lock atomics]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
// C uses sequentially consistent compare-and-swap on SpinLock.lock.
// Rust uses the same order on success and failure. C releases the lock
// with a release store. Debug counters use relaxed atomic increments.
core::arch::global_asm!(".hidden ghc_rust_acquire_spin_lock_slow_path");

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_acquire_spin_lock_slow_path(
    lock: *mut usize,
    spin: *mut u64,
    yield_count: *mut u64,
    attempts: u32,
) {
    unsafe {
        let lock = &*(lock as *const AtomicUsize);
        let spin = if spin.is_null() {
            None
        } else {
            Some(&*(spin as *const AtomicU64))
        };
        let yield_count = if yield_count.is_null() {
            None
        } else {
            Some(&*(yield_count as *const AtomicU64))
        };
        loop {
            for _ in 0..attempts {
                if spin.is_some() || lock.load(Ordering::Relaxed) != 0 {
                    if lock
                        .compare_exchange(1, 0, Ordering::SeqCst, Ordering::SeqCst)
                        .is_ok()
                    {
                        return;
                    }
                }
                if let Some(spin) = spin {
                    spin.fetch_add(1, Ordering::Relaxed);
                }
                spin_loop();
            }
            if let Some(yield_count) = yield_count {
                yield_count.fetch_add(1, Ordering::Relaxed);
            }
            yieldThread();
        }
    }
}
