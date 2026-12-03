use core::ffi::c_ulong;
use core::mem::{offset_of, size_of};

#[repr(C)]
struct SymbolExtra {
    addr: u64,
    jump_island: [u8; 8],
}

const _: () = {
    assert!(size_of::<SymbolExtra>() == 16);
    assert!(offset_of!(SymbolExtra, addr) == 0);
    assert!(offset_of!(SymbolExtra, jump_island) == 8);
    assert!(size_of::<c_ulong>() == 8);
};

core::arch::global_asm!(".hidden ghc_rust_make_symbol_extra");

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_make_symbol_extra(extra: *mut SymbolExtra, target: c_ulong) {
    unsafe {
        (*extra).addr = target as u64;
        // The jump reads `addr` at RIP - 14. The final two bytes reserve
        // space for TLSGD GOT entries. See Note [TLSGD relocation] in elf_tlsgd.c.
        (*extra).jump_island = [0xff, 0x25, 0xf2, 0xff, 0xff, 0xff, 0, 0];
    }
}
