use core::ffi::{c_char, c_void};
use core::mem::{offset_of, size_of};
use core::ptr::{copy, null_mut};

#[repr(C)]
struct ProddableBlock {
    start: usize,
    end: usize,
}

#[repr(C)]
struct ProddableBlockSet {
    size: usize,
    capacity: usize,
    data: *mut ProddableBlock,
}

// Note [Proddable block layout]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
// ObjectCode embeds this set. C and Rust check its layout before they
// share the pointer. The RTS allocator owns the interval array.
const _: () = {
    assert!(size_of::<ProddableBlock>() == 16);
    assert!(size_of::<ProddableBlockSet>() == 24);
    assert!(offset_of!(ProddableBlockSet, size) == 0);
    assert!(offset_of!(ProddableBlockSet, capacity) == 8);
    assert!(offset_of!(ProddableBlockSet, data) == 16);
};

unsafe extern "C" {
    fn stgReallocBytes(ptr: *mut c_void, size: usize, message: *const c_char) -> *mut c_void;
    fn stgFree(ptr: *mut c_void);
}

// See Note [Proddable blocks] in ProddableBlocks.c.
fn find_lower(set: &ProddableBlockSet, value: usize) -> usize {
    let mut left = 0;
    let mut right = set.size;
    while left < right {
        let mid = left + (right - left) / 2;
        if unsafe { (*set.data.add(mid)).start } < value {
            left = mid + 1;
        } else {
            right = mid;
        }
    }
    left
}

unsafe fn ensure_capacity(set: &mut ProddableBlockSet, needed: usize) {
    if needed > set.capacity {
        let capacity = if set.capacity == 0 {
            4.max(needed)
        } else {
            set.capacity.wrapping_mul(2).max(needed)
        };
        let bytes = capacity.wrapping_mul(size_of::<ProddableBlock>());
        set.data = unsafe {
            stgReallocBytes(set.data.cast(), bytes, c"addProddableBlock".as_ptr()).cast()
        };
        set.capacity = capacity;
    }
}

core::arch::global_asm!(".hidden ghc_rust_init_proddable_blocks");
core::arch::global_asm!(".hidden ghc_rust_free_proddable_blocks");
core::arch::global_asm!(".hidden ghc_rust_contains_proddable_span");
core::arch::global_asm!(".hidden ghc_rust_add_proddable_block");

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_init_proddable_blocks(set: *mut ProddableBlockSet) {
    unsafe {
        (*set).size = 0;
        (*set).capacity = 0;
        (*set).data = null_mut();
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_free_proddable_blocks(set: *mut ProddableBlockSet) {
    unsafe {
        stgFree((*set).data.cast());
        (*set).size = 0;
        (*set).capacity = 0;
        (*set).data = null_mut();
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_contains_proddable_span(
    set: *const ProddableBlockSet,
    start: usize,
    end: usize,
) -> bool {
    unsafe {
        if end < start {
            return false;
        }
        let set = &*set;
        let index = find_lower(set, start);
        if index < set.size && (*set.data.add(index)).start == start {
            end <= (*set.data.add(index)).end
        } else {
            index > 0 && end <= (*set.data.add(index - 1)).end
        }
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_add_proddable_block(
    set: *mut ProddableBlockSet,
    start: usize,
    size: usize,
) -> bool {
    unsafe {
        let Some(end) = start.checked_add(size) else {
            return false;
        };
        let set = &mut *set;
        let mut index = find_lower(set, start);
        if index > 0
            && (start <= (*set.data.add(index - 1)).end
                || (*set.data.add(index - 1)).end.checked_add(1) == Some(start))
        {
            index -= 1;
            (*set.data.add(index)).end = (*set.data.add(index)).end.max(end);
        } else {
            ensure_capacity(set, set.size + 1);
            copy(
                set.data.add(index),
                set.data.add(index + 1),
                set.size - index,
            );
            set.data.add(index).write(ProddableBlock { start, end });
            set.size += 1;
        }

        let mut right = index;
        while right < set.size {
            let current_end = (*set.data.add(index)).end;
            let next_start = (*set.data.add(right)).start;
            if next_start > current_end && current_end.checked_add(1) != Some(next_start) {
                break;
            }
            (*set.data.add(index)).end = current_end.max((*set.data.add(right)).end);
            right += 1;
        }
        if right != index {
            copy(
                set.data.add(right),
                set.data.add(index + 1),
                set.size - right,
            );
            set.size -= right - index - 1;
        }
        true
    }
}
