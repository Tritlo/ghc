use core::ffi::c_void;
use core::mem::{align_of, size_of};
use core::sync::atomic::{AtomicPtr, Ordering};

const _: () = assert!(size_of::<AtomicPtr<c_void>>() == size_of::<*mut c_void>());
const _: () = assert!(align_of::<AtomicPtr<c_void>>() == align_of::<*mut c_void>());

core::arch::global_asm!(".hidden ghc_rust_enqueue_message");

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_enqueue_message(
    inbox: *mut *mut c_void,
    link: *mut *mut c_void,
    msg: *mut c_void,
) {
    let inbox = unsafe { &*inbox.cast::<AtomicPtr<c_void>>() };
    let previous = inbox.load(Ordering::Relaxed);
    unsafe { link.write(previous) };
    inbox.store(msg, Ordering::Relaxed);
}
