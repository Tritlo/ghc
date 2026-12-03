use core::ffi::c_void;

unsafe extern "C" {
    fn freeMyTask();
}

/*
Note [RTS API scalar payloads]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The C wrapper removes the closure tag and selects the payload for its RTS
way. It passes a word-aligned pointer. Rust reads the declared scalar type.
*/
unsafe fn read_scalar<T: Copy>(payload: *const c_void) -> T {
    unsafe { (payload as *const T).read() }
}

/*
Note [RTS API constructor payloads]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
C allocates each closure and installs its way-specific header. Rust writes
the payload at the pointer that C supplies. Narrow values write only their
declared width, as the C constructors do.
*/
unsafe fn write_scalar<T>(payload: *mut c_void, value: T) {
    unsafe { (payload as *mut T).write(value) }
}

core::arch::global_asm!(".hidden ghc_rust_rts_write_u8");
core::arch::global_asm!(".hidden ghc_rust_rts_write_u16");
core::arch::global_asm!(".hidden ghc_rust_rts_write_u32");
core::arch::global_asm!(".hidden ghc_rust_rts_write_u64");
core::arch::global_asm!(".hidden ghc_rust_rts_write_float");
core::arch::global_asm!(".hidden ghc_rust_rts_write_double");
core::arch::global_asm!(".hidden ghc_rust_rts_write_pointer");
core::arch::global_asm!(".hidden ghc_rust_rts_write_application");
core::arch::global_asm!(".hidden ghc_rust_rts_mk_bool");
core::arch::global_asm!(".hidden ghc_rust_rts_done");

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_rts_done() {
    unsafe { freeMyTask() };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_rts_write_u8(payload: *mut c_void, value: u8) {
    unsafe { write_scalar(payload, value) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_rts_write_u16(payload: *mut c_void, value: u16) {
    unsafe { write_scalar(payload, value) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_rts_write_u32(payload: *mut c_void, value: u32) {
    unsafe { write_scalar(payload, value) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_rts_write_u64(payload: *mut c_void, value: u64) {
    unsafe { write_scalar(payload, value) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_rts_write_float(payload: *mut c_void, value: f32) {
    unsafe { write_scalar(payload, value) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_rts_write_double(payload: *mut c_void, value: f64) {
    unsafe { write_scalar(payload, value) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_rts_write_pointer(payload: *mut c_void, value: *mut c_void) {
    unsafe { write_scalar(payload, value) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_rts_write_application(
    payload: *mut c_void,
    function: *mut c_void,
    argument: *mut c_void,
) {
    unsafe {
        let slots = payload.cast::<*mut c_void>();
        slots.write(function);
        slots.add(1).write(argument);
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn ghc_rust_rts_mk_bool(
    value: i64,
    false_closure: *mut c_void,
    true_closure: *mut c_void,
) -> *mut c_void {
    if value == 0 {
        false_closure.map_addr(|address| address | 1)
    } else {
        true_closure.map_addr(|address| address | 2)
    }
}

core::arch::global_asm!(".hidden ghc_rust_rts_get_char");
core::arch::global_asm!(".hidden ghc_rust_rts_get_int");
core::arch::global_asm!(".hidden ghc_rust_rts_get_int8");
core::arch::global_asm!(".hidden ghc_rust_rts_get_int16");
core::arch::global_asm!(".hidden ghc_rust_rts_get_int32");
core::arch::global_asm!(".hidden ghc_rust_rts_get_int64");
core::arch::global_asm!(".hidden ghc_rust_rts_get_word");
core::arch::global_asm!(".hidden ghc_rust_rts_get_word8");
core::arch::global_asm!(".hidden ghc_rust_rts_get_word16");
core::arch::global_asm!(".hidden ghc_rust_rts_get_word32");
core::arch::global_asm!(".hidden ghc_rust_rts_get_word64");
core::arch::global_asm!(".hidden ghc_rust_rts_get_float");
core::arch::global_asm!(".hidden ghc_rust_rts_get_double");
core::arch::global_asm!(".hidden ghc_rust_rts_get_pointer");
core::arch::global_asm!(".hidden ghc_rust_rts_get_bool");

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_rts_get_char(payload: *const c_void) -> u32 {
    unsafe { read_scalar::<usize>(payload) as u32 }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_rts_get_int(payload: *const c_void) -> i64 {
    unsafe { read_scalar(payload) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_rts_get_int8(payload: *const c_void) -> i8 {
    unsafe { read_scalar(payload) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_rts_get_int16(payload: *const c_void) -> i16 {
    unsafe { read_scalar(payload) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_rts_get_int32(payload: *const c_void) -> i32 {
    unsafe { read_scalar(payload) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_rts_get_int64(payload: *const c_void) -> i64 {
    unsafe { read_scalar(payload) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_rts_get_word(payload: *const c_void) -> u64 {
    unsafe { read_scalar(payload) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_rts_get_word8(payload: *const c_void) -> u8 {
    unsafe { read_scalar(payload) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_rts_get_word16(payload: *const c_void) -> u16 {
    unsafe { read_scalar(payload) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_rts_get_word32(payload: *const c_void) -> u32 {
    unsafe { read_scalar(payload) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_rts_get_word64(payload: *const c_void) -> u64 {
    unsafe { read_scalar(payload) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_rts_get_float(payload: *const c_void) -> f32 {
    unsafe { read_scalar(payload) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_rts_get_double(payload: *const c_void) -> f64 {
    unsafe { read_scalar(payload) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ghc_rust_rts_get_pointer(payload: *const c_void) -> *mut c_void {
    unsafe { read_scalar(payload) }
}

#[unsafe(no_mangle)]
pub extern "C" fn ghc_rust_rts_get_bool(tag: usize, constructor_tag: usize) -> i64 {
    if tag != 0 {
        (tag - 1) as i64
    } else if constructor_tag == 0 {
        0
    } else {
        1
    }
}
