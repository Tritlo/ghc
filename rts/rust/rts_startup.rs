use core::ffi::c_int;

unsafe extern "C" {
    fn exit(code: c_int) -> !;
}

core::arch::global_asm!(".hidden ghc_rust_stg_exit");

/// Terminate the process after C calls the exit hook.
#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_stg_exit(code: c_int) -> ! {
    unsafe { exit(code) }
}
