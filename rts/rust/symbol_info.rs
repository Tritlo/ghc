use core::ffi::{c_char, c_void};
use core::mem::size_of;

#[repr(C)]
struct SymbolInfo {
    kind: u32,
}

type Updater = unsafe extern "C" fn(*mut SymbolInfo);

unsafe extern "C" {
    fn lookupStrHashTable(table: *const c_void, label: *const c_char) -> *mut SymbolInfo;
    fn insertStrHashTable(table: *mut c_void, label: *const c_char, info: *const SymbolInfo);
    fn stgMallocBytes(size: usize, message: *const c_char) -> *mut c_void;
}

core::arch::global_asm!(
    ".hidden ghc_rust_set_symbol_info",
    ".hidden ghc_rust_is_symbol_kind",
    ".hidden ghc_rust_update_symbol_kind",
);

unsafe fn find_or_create(slot: *mut *mut c_void, label: *const c_char) -> *mut SymbolInfo {
    unsafe {
        let mut table = *slot;
        let mut info = core::ptr::null_mut();
        if table.is_null() {
            table = super::hash_api::allocHashTable().cast();
            *slot = table;
        } else {
            info = lookupStrHashTable(table, label);
        }
        if info.is_null() {
            info = stgMallocBytes(size_of::<SymbolInfo>(), c"setSymbolInfo".as_ptr()).cast();
            (*info).kind = 0;
        }
        info
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_set_symbol_info(
    slot: *mut *mut c_void,
    label: *const c_char,
    updater: Updater,
) {
    unsafe {
        let info = find_or_create(slot, label);
        updater(info);
        insertStrHashTable(*slot, label, info);
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_is_symbol_kind(
    table: *const c_void,
    label: *const c_char,
    kind: u32,
) -> bool {
    if table.is_null() || label.is_null() {
        return false;
    }
    unsafe {
        let info = lookupStrHashTable(table, label);
        !info.is_null() && (*info).kind & kind == kind
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ghc_rust_update_symbol_kind(
    slot: *mut *mut c_void,
    label: *const c_char,
    kind: u32,
    set: bool,
) {
    unsafe {
        let info = find_or_create(slot, label);
        if set {
            (*info).kind |= kind;
        } else {
            (*info).kind &= !kind;
        }
        insertStrHashTable(*slot, label, info);
    }
}
