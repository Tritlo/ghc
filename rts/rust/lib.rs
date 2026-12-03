#![no_std]

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod adjustor;
mod adjustor_slots;
mod alloc_array;
mod atomic_access;
mod archive_member;
mod block_count;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod builtin_closures;
mod c_finalizers;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod check_unload;
mod cafs;
mod closure_table;
mod clone_stack;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod closure_flags;
mod arena;
mod encode;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod elf_got;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod elf_util;
mod exec_page;
#[cfg(target_os = "linux")]
mod fd_wakeup;
mod eventlog_file_writer;
mod file_lock;
mod finalizer_batch;
mod foreign_exports;
mod gc_budget;
mod hash_chain;
mod hash_insert;
mod hash_walk;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod hs_ffi;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod hs_iface;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod runtime_options;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod hpc_word;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod idle_gc;
mod pool;
#[cfg(target_os = "linux")]
mod posix_time;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod posix_signals;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod physical_memory;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod posix_timeout;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod posix_ticker;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod spin_lock;
mod incall;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod init_fini;
mod liveness;
mod mark_count;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod mark_slop;
mod mark_weak;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod message_inbox;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod mio;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod native_code_ranges;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod m32_size;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod native_adjustor;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod osthreads;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod nonmoving_allocate;
#[cfg(ghc_use_large_address_space)]
mod mblock_extents;
mod prim_float;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod proddable;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod report_memory_map;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod select_delay;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod rts_main;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod rts_startup;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod rts_api;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod rts_messages;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod rts_utils;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod stats;
mod stable_name;
mod stable_ptr;
mod static_ptr_table;
mod simd_minmax;
mod symbol_info;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod symbol_extras;
mod suspended_calls;
mod sweep;
mod thread_label;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod thread_id;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod timer;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod trace_flags;
#[cfg(unix)]
mod tty;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod unique_globals;
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
mod timeout_queue;
mod top_handler;
mod vector_quot_rem;

mod hash_api {
    use core::ffi::{c_int, c_void};

    #[repr(C)]
    pub(super) struct HashTable {
        _private: [u8; 0],
    }

    pub(super) type Hash = unsafe extern "C" fn(*const HashTable, usize) -> c_int;
    type Compare = unsafe extern "C" fn(usize, usize) -> c_int;
    type Free = unsafe extern "C" fn(*mut c_void);

    unsafe extern "C" {
        pub(super) fn allocHashTable() -> *mut HashTable;
        pub(super) fn freeHashTable(table: *mut HashTable, free: Option<Free>);
        pub(super) fn keyCountHashTable(table: *mut HashTable) -> c_int;
        pub(super) fn hashWord(table: *const HashTable, key: usize) -> c_int;
        pub(super) fn insertHashTable(table: *mut HashTable, key: usize, data: *const c_void);
        pub(super) fn removeHashTable(
            table: *mut HashTable,
            key: usize,
            data: *const c_void,
        ) -> *mut c_void;
        pub(super) fn lookupHashTable_(
            table: *const HashTable,
            key: usize,
            hash: Hash,
            compare: Compare,
        ) -> *mut c_void;
        pub(super) fn insertHashTable_(
            table: *mut HashTable,
            key: usize,
            data: *const c_void,
            hash: Hash,
        );
        pub(super) fn removeHashTable_(
            table: *mut HashTable,
            key: usize,
            data: *const c_void,
            hash: Hash,
            compare: Compare,
        ) -> *mut c_void;
    }
}
