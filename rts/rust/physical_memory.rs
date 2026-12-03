/// Convert the system page count to bytes with the RTS unsigned-word rule.
#[unsafe(no_mangle)]
pub extern "C" fn ghc_rust_physical_memory_bytes(pages: u64, page_size: u64) -> u64 {
    pages.wrapping_mul(page_size)
}
