use core::mem::size_of;

core::arch::global_asm!(".hidden ghc_rust_vector_quot_rem");

// Note [Vector quotient preconditions]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
// GHC's LLVM backend leaves a zero divisor or signed MIN / -1 undefined.
// C promotes 8- and 16-bit signed lanes to int and narrows the result.
// Use wrapping division for those lanes to match that narrowing on x86.
// For other lanes, use checked division and require a valid result. This
// keeps Rust panic handlers out of the RTS and retains GHC's precondition.
macro_rules! lanes {
    ($ty:ty, $narrow:expr, $x:ident, $y:ident, $result:ident, $remainder:ident) => {
        unsafe {
            for lane in 0..(16 / size_of::<$ty>()) {
                let offset = lane * size_of::<$ty>();
                let a = $x.add(offset).cast::<$ty>().read_unaligned();
                let b = $y.add(offset).cast::<$ty>().read_unaligned();
                let value = if $remainder {
                    if $narrow {
                        if b == 0 {
                            core::hint::unreachable_unchecked();
                        }
                        a.wrapping_rem(b)
                    } else {
                        a.checked_rem(b).unwrap_unchecked()
                    }
                } else if $narrow {
                    if b == 0 {
                        core::hint::unreachable_unchecked();
                    }
                    a.wrapping_div(b)
                } else {
                    a.checked_div(b).unwrap_unchecked()
                };
                $result.add(offset).cast::<$ty>().write_unaligned(value);
            }
        }
    };
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_vector_quot_rem(
    x: *const u8,
    y: *const u8,
    result: *mut u8,
    bits: u8,
    is_signed: bool,
    remainder: bool,
) {
    match (bits, is_signed) {
        (8, true) => lanes!(i8, true, x, y, result, remainder),
        (16, true) => lanes!(i16, true, x, y, result, remainder),
        (32, true) => lanes!(i32, false, x, y, result, remainder),
        (64, true) => lanes!(i64, false, x, y, result, remainder),
        (8, false) => lanes!(u8, false, x, y, result, remainder),
        (16, false) => lanes!(u16, false, x, y, result, remainder),
        (32, false) => lanes!(u32, false, x, y, result, remainder),
        (64, false) => lanes!(u64, false, x, y, result, remainder),
        _ => unsafe { core::hint::unreachable_unchecked() },
    }
}
