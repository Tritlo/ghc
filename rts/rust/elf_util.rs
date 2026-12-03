use core::ffi::{c_char, c_uint, c_ulong, c_void};
use core::mem::{offset_of, size_of};
use core::ptr::null_mut;

#[repr(C)]
struct ElfSymbol {
    name: *mut c_void,
    addr: *mut c_void,
    got_addr: *mut c_void,
    elf_sym: *mut c_void,
}

#[repr(C)]
struct ElfSymbolTable {
    index: c_uint,
    symbols: *mut ElfSymbol,
    n_symbols: usize,
    names: *mut c_char,
    next: *mut ElfSymbolTable,
}

// Note [ELF symbol table layout]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
// C extracts the list head from ObjectCode. Rust reads only the fields
// above. The C adapter and these assertions check the shared layout.
const _: () = {
    assert!(size_of::<ElfSymbolTable>() == 40);
    assert!(offset_of!(ElfSymbolTable, index) == 0);
    assert!(offset_of!(ElfSymbolTable, symbols) == 8);
    assert!(offset_of!(ElfSymbolTable, n_symbols) == 16);
    assert!(offset_of!(ElfSymbolTable, names) == 24);
    assert!(offset_of!(ElfSymbolTable, next) == 32);
    assert!(size_of::<ElfSymbol>() == 32);
    assert!(size_of::<c_ulong>() == 8);
};

core::arch::global_asm!(".hidden ghc_rust_find_symbol_table");
core::arch::global_asm!(".hidden ghc_rust_find_elf_symbol");

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_find_symbol_table(
    mut table: *mut ElfSymbolTable,
    index: c_uint,
) -> *mut ElfSymbolTable {
    unsafe {
        while !table.is_null() {
            if (*table).index == index {
                return table;
            }
            table = (*table).next;
        }
        null_mut()
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_find_elf_symbol(
    table: *mut ElfSymbolTable,
    index: c_ulong,
) -> *mut ElfSymbol {
    unsafe {
        if table.is_null() || index >= (*table).n_symbols as c_ulong {
            null_mut()
        } else {
            (*table).symbols.add(index as usize)
        }
    }
}
