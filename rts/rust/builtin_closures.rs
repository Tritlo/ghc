use core::ffi::c_void;
use core::ptr::null_mut;
use core::sync::atomic::{AtomicPtr, Ordering};

const INTLIKE_MIN: isize = -16;
const INTLIKE_COUNT: usize = 272;
const CHARLIKE_COUNT: usize = 256;

// Note [Builtin closure layout]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
// Rust defines the arrays with the C symbol names in native mixed RTS builds.
// C supplies the info pointers from ghc_hs_iface during RTS startup.
// Profiling and ThreadSanitizer builds use the C arrays and initializer.
#[repr(C)]
struct IntCharlikeClosure {
    info: AtomicPtr<c_void>,
    data: usize,
}

const EMPTY: IntCharlikeClosure = IntCharlikeClosure {
    info: AtomicPtr::new(null_mut()),
    data: 0,
};

const _: () = {
    assert!(core::mem::size_of::<IntCharlikeClosure>() == 2 * core::mem::size_of::<usize>());
    assert!(core::mem::offset_of!(IntCharlikeClosure, data) == core::mem::size_of::<usize>());
};

#[unsafe(export_name = "stg_INTLIKE_closure")]
static mut INTLIKE: [IntCharlikeClosure; INTLIKE_COUNT] = [const { EMPTY }; INTLIKE_COUNT];

#[unsafe(export_name = "stg_CHARLIKE_closure")]
static mut CHARLIKE: [IntCharlikeClosure; CHARLIKE_COUNT] = [const { EMPTY }; CHARLIKE_COUNT];

core::arch::global_asm!(".hidden ghc_rust_init_builtin_closures");

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_init_builtin_closures(
    int_info: *const c_void,
    char_info: *const c_void,
) {
    unsafe {
        let intlike = (&raw mut INTLIKE).cast::<IntCharlikeClosure>();
        for i in 0..INTLIKE_COUNT {
            let closure = intlike.add(i);
            (*closure)
                .info
                .store(int_info.cast_mut(), Ordering::Relaxed);
            (*closure).data = (INTLIKE_MIN + i as isize) as usize;
        }

        let charlike = (&raw mut CHARLIKE).cast::<IntCharlikeClosure>();
        for i in 0..CHARLIKE_COUNT {
            let closure = charlike.add(i);
            (*closure)
                .info
                .store(char_info.cast_mut(), Ordering::Relaxed);
            (*closure).data = i;
        }
    }
}
