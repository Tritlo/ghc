/* ----------------------------------------------------------------------------
 *
 * (c) The GHC Team, 1998-2012
 *
 * Utilities for marking slop callable from Cmm
 *
 * N.B. If you are in C you should rather using the inlineable utilities
 * (e.g. overwritingClosure) defined in ClosureMacros.h.
 *
 * -------------------------------------------------------------------------- */

#include "Rts.h"

#if defined(USE_RUST_RTS) && !defined(TSAN_ENABLED) && \
    defined(linux_HOST_OS) && defined(x86_64_HOST_ARCH)
#define GHC_RUST_SLOP_MARKER 1
GHC_STATIC_ASSERT(sizeof(StgWord) == sizeof(size_t), "slop word size");
RTS_PRIVATE void ghc_rust_write_slop_marker(StgWord *slop, StgWord n);
#endif

void stg_writeSlopMarker (StgWord *slop, StgWord n)
{
#if defined(GHC_RUST_SLOP_MARKER)
    ghc_rust_write_slop_marker(slop, n);
#else
    writeSlopMarker(slop, n);
#endif
}

void stg_overwritingClosure (StgClosure *p)
{
    overwritingClosure(p);
}

void stg_overwritingClosureSize (StgClosure *p, uint32_t size /* in words */)
{
    overwritingClosureSize(p, size);
}
