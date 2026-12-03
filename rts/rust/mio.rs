use core::ffi::c_int;
use core::mem::size_of;
use core::sync::atomic::{AtomicI32, Ordering};

const _: () = assert!(size_of::<c_int>() == 4);

static TIMER_CONTROL_FD: AtomicI32 = AtomicI32::new(-1);

core::arch::global_asm!(".hidden ghc_rust_timer_control_fd_store");
core::arch::global_asm!(".hidden ghc_rust_timer_control_fd_load");
core::arch::global_asm!(".hidden ghc_rust_timer_control_fd_load_seq_cst");

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_timer_control_fd_store(fd: c_int) {
    TIMER_CONTROL_FD.store(fd, Ordering::Relaxed);
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_timer_control_fd_load() -> c_int {
    TIMER_CONTROL_FD.load(Ordering::Relaxed)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_timer_control_fd_load_seq_cst() -> c_int {
    TIMER_CONTROL_FD.load(Ordering::SeqCst)
}
