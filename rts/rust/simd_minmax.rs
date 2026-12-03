core::arch::global_asm!(".hidden ghc_rust_minmax_64x2");

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_minmax_64x2(
    x: *const u64,
    y: *const u64,
    result: *mut u64,
    is_signed: bool,
    is_max: bool,
) {
    unsafe {
        for lane in 0..2 {
            let a = x.add(lane).read();
            let b = y.add(lane).read();
            let take_a = if is_signed {
                if is_max {
                    (a as i64) > (b as i64)
                } else {
                    (a as i64) < (b as i64)
                }
            } else if is_max {
                a > b
            } else {
                a < b
            };
            result.add(lane).write(if take_a { a } else { b });
        }
    }
}
