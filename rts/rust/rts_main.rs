use core::ffi::c_int;

core::arch::global_asm!(".hidden ghc_rust_main_exit_status");

#[unsafe(no_mangle)]
extern "C" fn ghc_rust_main_exit_status(status: c_int) -> c_int {
    match status {
        1 => 0,
        2 => 250,
        3 => 252,
        4 => 251,
        _ => -1,
    }
}
