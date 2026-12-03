// Note [Shared unique globals]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~~~
// Compiler code accesses these symbols by address. It uses atomic
// operations for the counter. Keep one writable definition in the RTS.
#[unsafe(export_name = "ghc_unique_counter64")]
pub static mut GHC_UNIQUE_COUNTER64: u64 = 0;

#[unsafe(export_name = "ghc_unique_inc")]
pub static mut GHC_UNIQUE_INC: isize = 1;
