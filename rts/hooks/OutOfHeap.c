/* -----------------------------------------------------------------------------
 *
 * User-overridable RTS hooks.
 *
 * ---------------------------------------------------------------------------*/

#include "rts/PosixSource.h"
#include "Rts.h"
#include "Hooks.h"
#include "RtsFlags.h"
#include <stdio.h>

#if defined(USE_RUST_RTS) && !defined(TSAN_ENABLED) && defined(x86_64_HOST_ARCH) && defined(linux_HOST_OS)
RTS_PRIVATE void ghc_rust_out_of_heap_hook(W_ heap_size, int suggestions, int all_options);
#endif

void
OutOfHeapHook (W_ request_size, W_ heap_size) /* both sizes in bytes */
{
    (void)request_size;   /* keep gcc -Wall happy */
#if defined(USE_RUST_RTS) && !defined(TSAN_ENABLED) && defined(x86_64_HOST_ARCH) && defined(linux_HOST_OS)
    ghc_rust_out_of_heap_hook(heap_size, rtsConfig.rts_opts_suggestions,
                              rtsConfig.rts_opts_enabled == RtsOptsAll);
#else
    if (heap_size > 0) {
        errorBelch("Heap exhausted;");
        errorBelch("Current maximum heap size is %" FMT_Word
                   " bytes (%" FMT_Word " MB).",
                   heap_size, heap_size / (1024*1024));

        if (rtsConfig.rts_opts_suggestions == true) {

            if (rtsConfig.rts_opts_enabled == RtsOptsAll) {
                errorBelch("Use `+RTS -M<size>' to increase it.");
            } else {
                errorBelch("Relink with -rtsopts and "
                           "use `+RTS -M<size>' to increase it.");
            }

        }
    } else {
        errorBelch("Out of memory\n");
    }
#endif
}
