// Note [M32 allocation threshold]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
// C supplies the page size and its way-specific page-header size. Rust uses
// the same unsigned rounding and comparison as the C allocator.
core::arch::global_asm!(".hidden ghc_rust_m32_is_large_object");

#[unsafe(no_mangle)]
extern "C" fn ghc_rust_m32_is_large_object(
    size: usize,
    alignment: usize,
    page_size: usize,
    header_size: usize,
) -> bool {
    let mask = alignment.wrapping_sub(1);
    let rounded_header = header_size.wrapping_add(mask) & !mask;
    size >= page_size.wrapping_sub(rounded_header)
}
