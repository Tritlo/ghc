#include "Rts.h"
#include "BuiltinClosures.h"
#include "Prelude.h"
#include <stddef.h>

/*
 * Note [CHARLIKE and INTLIKE closures]
 * ~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
 * These are static representations of Chars and small Ints, so that
 * we can remove dynamic Chars and Ints during garbage collection and
 * replace them with references to the static objects.
 */

#if defined(USE_RUST_RTS) && !defined(TSAN_ENABLED) && \
    defined(linux_HOST_OS) && defined(x86_64_HOST_ARCH) && !defined(PROFILING)
/* See Note [Builtin closure layout] in rts/rust/builtin_closures.rs. */
#define GHC_RUST_BUILTIN_CLOSURES 1
GHC_STATIC_ASSERT(sizeof(StgIntCharlikeClosure) == 2 * sizeof(StgWord),
                  "StgIntCharlikeClosure size");
GHC_STATIC_ASSERT(offsetof(StgIntCharlikeClosure, data) == sizeof(StgWord),
                  "StgIntCharlikeClosure data offset");
RTS_PRIVATE void ghc_rust_init_builtin_closures(const StgInfoTable *int_info,
                                                 const StgInfoTable *char_info);
#else
StgIntCharlikeClosure stg_INTLIKE_closure[MAX_INTLIKE - MIN_INTLIKE + 1];
StgIntCharlikeClosure stg_CHARLIKE_closure[MAX_CHARLIKE - MIN_CHARLIKE + 1];
#endif

void initBuiltinClosures(void) {
#if defined(GHC_RUST_BUILTIN_CLOSURES)
    ghc_rust_init_builtin_closures(Izh_con_info, Czh_con_info);
#else
    // INTLIKE closures
    for (int i = MIN_INTLIKE; i <= MAX_INTLIKE; i++) {
        StgIntCharlikeClosure *c = &stg_INTLIKE_closure[i - MIN_INTLIKE];
        SET_HDR((StgClosure* ) c, Izh_con_info, CCS_SYSTEM_OR_NULL);
        c->data = i;
    }

    // CHARLIKE closures
    for (int i = MIN_CHARLIKE; i <= MAX_CHARLIKE; i++) {
        StgIntCharlikeClosure *c = &stg_CHARLIKE_closure[i - MIN_CHARLIKE];
        SET_HDR((StgClosure* ) c, Czh_con_info, CCS_SYSTEM_OR_NULL);
        c->data = i;
    }
#endif
}
