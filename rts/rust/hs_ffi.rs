use core::ffi::{c_char, c_int, c_void};

// Note [HsFFI pointer ABI]
// ~~~~~~~~~~~~~~~~~~~~~~~~
// On native x86-64, a function pointer and a data pointer have the same ABI.
// The C build checks their sizes before it uses these Rust entries.
unsafe extern "C" {
    fn setProgArgv(argc: c_int, argv: *mut *mut c_char);
    fn performBlockingMajorGC();
    fn stablePtrLock();
    fn stablePtrUnlock();
    fn freeStablePtr(ptr: *mut c_void);
    fn freeStablePtrUnsafe(ptr: *mut c_void);
    fn freeHaskellFunctionPtr(ptr: *mut c_void);
    fn freeMyTask();
}

#[unsafe(no_mangle)]
unsafe extern "C" fn hs_set_argv(argc: c_int, argv: *mut *mut c_char) {
    unsafe { setProgArgv(argc, argv) };
}

#[unsafe(no_mangle)]
unsafe extern "C" fn hs_perform_gc() {
    unsafe { performBlockingMajorGC() };
}

// Note [Stable pointer FFI locking]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
// The unsafe free entry requires the caller to hold the stable pointer lock.
// The other free entry acquires the lock inside freeStablePtr.
#[unsafe(no_mangle)]
unsafe extern "C" fn hs_lock_stable_ptr_table() {
    unsafe { stablePtrLock() };
}

#[unsafe(no_mangle)]
unsafe extern "C" fn hs_lock_stable_tables() {
    unsafe { stablePtrLock() };
}

#[unsafe(no_mangle)]
unsafe extern "C" fn hs_unlock_stable_ptr_table() {
    unsafe { stablePtrUnlock() };
}

#[unsafe(no_mangle)]
unsafe extern "C" fn hs_unlock_stable_tables() {
    unsafe { stablePtrUnlock() };
}

#[unsafe(no_mangle)]
unsafe extern "C" fn hs_free_stable_ptr(ptr: *mut c_void) {
    unsafe { freeStablePtr(ptr) };
}

#[unsafe(no_mangle)]
unsafe extern "C" fn hs_free_stable_ptr_unsafe(ptr: *mut c_void) {
    unsafe { freeStablePtrUnsafe(ptr) };
}

#[unsafe(no_mangle)]
unsafe extern "C" fn hs_free_fun_ptr(ptr: *mut c_void) {
    unsafe { freeHaskellFunctionPtr(ptr) };
}

#[unsafe(no_mangle)]
unsafe extern "C" fn hs_thread_done() {
    unsafe { freeMyTask() };
}
