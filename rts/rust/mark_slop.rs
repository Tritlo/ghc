use core::sync::atomic::{AtomicUsize, Ordering};

core::arch::global_asm!(".hidden ghc_rust_write_slop_marker");

/// Write the marker used by a heap scan to skip slop.
///
/// See Note [Slop marker memory ordering] in ClosureMacros.h.
///
/// # Safety
///
/// `slop` must point to `n` writable, word-aligned words.
#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_write_slop_marker(slop: *mut usize, n: usize) {
    unsafe {
        if n == 1 {
            AtomicUsize::from_ptr(slop).store(0, Ordering::Relaxed);
        } else if n >= 2 {
            AtomicUsize::from_ptr(slop).store(usize::MAX, Ordering::Relaxed);
            AtomicUsize::from_ptr(slop.add(1)).store(n - 2, Ordering::Release);
        }
    }
}
