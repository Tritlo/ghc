use core::ptr::with_exposed_provenance_mut;
use core::sync::atomic::{AtomicU8, AtomicU16, AtomicU32, AtomicU64, Ordering};

macro_rules! atomic_access {
    ($read:ident, $write:ident, $atomic:ty, $value:ty, $result:ty) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $read(address: usize) -> $result {
            unsafe {
                <$atomic>::from_ptr(with_exposed_provenance_mut::<$value>(address))
                    .load(Ordering::SeqCst) as $result
            }
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $write(address: usize, value: $result) {
            unsafe {
                <$atomic>::from_ptr(with_exposed_provenance_mut::<$value>(address))
                    .store(value as $value, Ordering::SeqCst);
            }
        }
    };
}

atomic_access!(hs_atomicread8, hs_atomicwrite8, AtomicU8, u8, usize);
atomic_access!(hs_atomicread16, hs_atomicwrite16, AtomicU16, u16, usize);
atomic_access!(hs_atomicread32, hs_atomicwrite32, AtomicU32, u32, usize);
atomic_access!(hs_atomicread64, hs_atomicwrite64, AtomicU64, u64, u64);

// Note [Narrow atomic arguments]
// ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
// GHC passes narrow values in machine words. Their high bits can contain
// unrelated data. Convert each value to the element width before use.
macro_rules! atomic_fetch {
    ($name:ident, $atomic:ty, $value:ty, $result:ty, $operation:ident) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name(address: usize, value: $result) -> $result {
            unsafe {
                <$atomic>::from_ptr(with_exposed_provenance_mut::<$value>(address))
                    .$operation(value as $value, Ordering::SeqCst) as $result
            }
        }
    };
}

macro_rules! atomic_exchange {
    ($name:ident, $atomic:ty, $value:ty, $result:ty) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name(address: usize, value: $result) -> $result {
            unsafe {
                <$atomic>::from_ptr(with_exposed_provenance_mut::<$value>(address))
                    .swap(value as $value, Ordering::SeqCst) as $result
            }
        }
    };
}

macro_rules! atomic_compare_exchange {
    ($name:ident, $atomic:ty, $value:ty, $result:ty) => {
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name(address: usize, old: $result, new: $result) -> $result {
            unsafe {
                let atomic = <$atomic>::from_ptr(with_exposed_provenance_mut::<$value>(address));
                match atomic.compare_exchange(
                    old as $value,
                    new as $value,
                    Ordering::SeqCst,
                    Ordering::SeqCst,
                ) {
                    Ok(previous) | Err(previous) => previous as $result,
                }
            }
        }
    };
}

atomic_fetch!(hs_atomic_add8, AtomicU8, u8, usize, fetch_add);
atomic_fetch!(hs_atomic_add16, AtomicU16, u16, usize, fetch_add);
atomic_fetch!(hs_atomic_add32, AtomicU32, u32, usize, fetch_add);
atomic_fetch!(hs_atomic_add64, AtomicU64, u64, u64, fetch_add);
atomic_fetch!(hs_atomic_sub8, AtomicU8, u8, usize, fetch_sub);
atomic_fetch!(hs_atomic_sub16, AtomicU16, u16, usize, fetch_sub);
atomic_fetch!(hs_atomic_sub32, AtomicU32, u32, usize, fetch_sub);
atomic_fetch!(hs_atomic_sub64, AtomicU64, u64, u64, fetch_sub);
atomic_fetch!(hs_atomic_and8, AtomicU8, u8, usize, fetch_and);
atomic_fetch!(hs_atomic_and16, AtomicU16, u16, usize, fetch_and);
atomic_fetch!(hs_atomic_and32, AtomicU32, u32, usize, fetch_and);
atomic_fetch!(hs_atomic_and64, AtomicU64, u64, u64, fetch_and);
atomic_fetch!(hs_atomic_nand8, AtomicU8, u8, usize, fetch_nand);
atomic_fetch!(hs_atomic_nand16, AtomicU16, u16, usize, fetch_nand);
atomic_fetch!(hs_atomic_nand32, AtomicU32, u32, usize, fetch_nand);
atomic_fetch!(hs_atomic_nand64, AtomicU64, u64, u64, fetch_nand);
atomic_fetch!(hs_atomic_or8, AtomicU8, u8, usize, fetch_or);
atomic_fetch!(hs_atomic_or16, AtomicU16, u16, usize, fetch_or);
atomic_fetch!(hs_atomic_or32, AtomicU32, u32, usize, fetch_or);
atomic_fetch!(hs_atomic_or64, AtomicU64, u64, u64, fetch_or);
atomic_fetch!(hs_atomic_xor8, AtomicU8, u8, usize, fetch_xor);
atomic_fetch!(hs_atomic_xor16, AtomicU16, u16, usize, fetch_xor);
atomic_fetch!(hs_atomic_xor32, AtomicU32, u32, usize, fetch_xor);
atomic_fetch!(hs_atomic_xor64, AtomicU64, u64, u64, fetch_xor);

atomic_exchange!(hs_xchg8, AtomicU8, u8, usize);
atomic_exchange!(hs_xchg16, AtomicU16, u16, usize);
atomic_exchange!(hs_xchg32, AtomicU32, u32, usize);
atomic_exchange!(hs_xchg64, AtomicU64, u64, u64);

atomic_compare_exchange!(hs_cmpxchg8, AtomicU8, u8, usize);
atomic_compare_exchange!(hs_cmpxchg16, AtomicU16, u16, usize);
atomic_compare_exchange!(hs_cmpxchg32, AtomicU32, u32, usize);
atomic_compare_exchange!(hs_cmpxchg64, AtomicU64, u64, u64);
