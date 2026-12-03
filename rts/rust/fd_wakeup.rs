use core::ffi::{c_int, c_uint, c_void};
use core::mem::size_of;

unsafe extern "C" {
    fn eventfd(initval: c_uint, flags: c_int) -> c_int;
    fn close(fd: c_int) -> c_int;
    fn write(fd: c_int, data: *const c_void, length: usize) -> isize;
    fn read(fd: c_int, data: *mut c_void, length: usize) -> isize;
}

core::arch::global_asm!(
    ".hidden ghc_rust_new_fd_wakeup",
    ".hidden ghc_rust_close_fd_wakeup",
    ".hidden ghc_rust_send_fd_wakeup",
    ".hidden ghc_rust_collect_fd_wakeup",
);

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_new_fd_wakeup(
    flags: c_int,
    fd_r: *mut c_int,
    fd_w: *mut c_int,
) -> c_int {
    unsafe {
        let fd = eventfd(0, flags);
        if fd >= 0 {
            fd_r.write(fd);
            fd_w.write(fd);
        }
        fd
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_close_fd_wakeup(fd: c_int) {
    unsafe {
        close(fd);
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_send_fd_wakeup(fd: c_int) -> isize {
    let value: u64 = 1;
    unsafe { write(fd, (&raw const value).cast(), size_of::<u64>()) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_collect_fd_wakeup(fd: c_int) -> isize {
    let mut value: u64 = 0;
    unsafe { read(fd, (&raw mut value).cast(), size_of::<u64>()) }
}
