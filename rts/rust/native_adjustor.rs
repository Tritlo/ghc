use core::ffi::{c_char, c_void};
use core::mem::{MaybeUninit, offset_of, size_of};
use core::sync::atomic::{AtomicPtr, Ordering};

#[repr(C)]
struct AdjustorContext {
    hptr: *mut c_void,
    wptr: *mut c_void,
}

const _: () = {
    assert!(size_of::<AdjustorContext>() == 2 * size_of::<*mut c_void>());
    assert!(offset_of!(AdjustorContext, wptr) == size_of::<*mut c_void>());
};

static SIMPLE_POOL: AtomicPtr<c_void> = AtomicPtr::new(core::ptr::null_mut());
static COMPLEX_POOL: AtomicPtr<c_void> = AtomicPtr::new(core::ptr::null_mut());

// Note [Native adjustor templates]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
// C describes the assembly templates. Rust creates the pools and selects one
// for each wrapper. AdjustorPool owns executable memory and copies the
// context before createAdjustor returns.
unsafe extern "C" {
    static simple_ccall_adjustor_template: u8;
    static complex_ccall_adjustor_template: u8;
    fn new_adjustor_pool_from_template(template: *const c_void) -> *mut c_void;
    fn alloc_adjustor(pool: *mut c_void, context: *const AdjustorContext) -> *mut c_void;
    fn free_adjustor(adjustor: *mut c_void, context: *mut AdjustorContext);
    fn freeStablePtr(handle: *mut c_void);
}

unsafe fn needs_stack_slot(types: *const c_char) -> bool {
    let mut index = 0;
    let mut integer_args = 0;
    loop {
        let code = unsafe { *types.add(index) };
        if code == 0 {
            return false;
        }
        if code != b'f' as c_char && code != b'd' as c_char {
            integer_args += 1;
            if integer_args == 6 {
                return true;
            }
        }
        index += 1;
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn initAdjustors() {
    unsafe {
        let simple =
            new_adjustor_pool_from_template((&raw const simple_ccall_adjustor_template).cast());
        SIMPLE_POOL.store(simple, Ordering::Release);
        let complex =
            new_adjustor_pool_from_template((&raw const complex_ccall_adjustor_template).cast());
        COMPLEX_POOL.store(complex, Ordering::Release);
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn createAdjustor(
    hptr: *mut c_void,
    wptr: *mut c_void,
    types: *const c_char,
) -> *mut c_void {
    let context = AdjustorContext { hptr, wptr };
    let pool = if unsafe { needs_stack_slot(types) } {
        COMPLEX_POOL.load(Ordering::Acquire)
    } else {
        SIMPLE_POOL.load(Ordering::Acquire)
    };
    unsafe { alloc_adjustor(pool, &context) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn freeHaskellFunctionPtr(adjustor: *mut c_void) {
    unsafe {
        let mut context = MaybeUninit::<AdjustorContext>::uninit();
        free_adjustor(adjustor, context.as_mut_ptr());
        freeStablePtr(context.assume_init().hptr);
    }
}
