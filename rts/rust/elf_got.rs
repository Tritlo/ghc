core::arch::global_asm!(".hidden ghc_rust_need_got_slot");

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_need_got_slot(info: u8) -> bool {
    let binding = info >> 4;
    let symbol_type = info & 0x0f;
    binding == 1 || binding == 2 || symbol_type == 3
}
