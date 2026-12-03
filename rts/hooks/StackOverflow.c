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
RTS_PRIVATE void ghc_rust_stack_overflow_hook(W_ stack_size, int suggestions, int all_options);
#endif

void
StackOverflowHook (W_ stack_size)    /* in bytes */
{
#if defined(USE_RUST_RTS) && !defined(TSAN_ENABLED) && defined(x86_64_HOST_ARCH) && defined(linux_HOST_OS)
    ghc_rust_stack_overflow_hook(stack_size, rtsConfig.rts_opts_suggestions,
                                 rtsConfig.rts_opts_enabled == RtsOptsAll);
#else
    errorBelch("Stack space overflow: current size %" FMT_Word " bytes.",
               stack_size);

    if (rtsConfig.rts_opts_suggestions == true) {
        if (rtsConfig.rts_opts_enabled == RtsOptsAll) {
            errorBelch("Use `+RTS -Ksize -RTS' to increase it.");
        } else {
            errorBelch("Relink with -rtsopts and "
                       "use `+RTS -Ksize -RTS' to increase it.");
        }
    }
#endif
}
