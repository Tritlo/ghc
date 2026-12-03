/* -----------------------------------------------------------------------------
 *
 * User-overridable RTS hooks.
 *
 * ---------------------------------------------------------------------------*/

#include "rts/PosixSource.h"
#include "Rts.h"
#include "Hooks.h"

#include <stdio.h>

#if defined(USE_RUST_RTS) && !defined(TSAN_ENABLED) && defined(x86_64_HOST_ARCH) && defined(linux_HOST_OS)
RTS_PRIVATE void ghc_rust_malloc_fail_hook(W_ request_size, const char *msg, FILE *stream);
#endif

void
MallocFailHook (W_ request_size /* in bytes */, const char *msg)
{
#if defined(USE_RUST_RTS) && !defined(TSAN_ENABLED) && defined(x86_64_HOST_ARCH) && defined(linux_HOST_OS)
    ghc_rust_malloc_fail_hook(request_size, msg, stderr);
#else
    fprintf(stderr, "malloc: failed on request for %" FMT_Word " bytes; message: %s\n", request_size, msg);
#endif
}

