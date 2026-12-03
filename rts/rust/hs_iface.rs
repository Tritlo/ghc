use core::ffi::c_void;
use core::ptr::null_mut;

// See Note [RTS/ghc-internal interface] in RtsToHsIface.c.
#[unsafe(export_name = "ghc_hs_iface")]
pub static mut GHC_HS_IFACE: *mut c_void = null_mut();
