/* -----------------------------------------------------------------------------
 *
 * (c) The GHC Team, 1998-2005
 *
 * The MIO I/O manager RTS stub.
 *
 * This I/O manager lives primarily in Haskell in the ghc-internal package.
 * This file implementes the required subset of the RTS's internal I/O manager
 * API.
 *
 * ---------------------------------------------------------------------------*/

#include "rts/PosixSource.h"
#include "Rts.h"

#include "Schedule.h"
#include "RtsUtils.h"
#include "Prelude.h"
#include "ThreadLabels.h"

#include "MIO.h"
#include "IOManager.h"
#include "IOManagerInternals.h"

#if defined(HAVE_ERRNO_H)
# include <errno.h>
#endif

#include <stdlib.h>
#include <unistd.h>

#if defined(USE_RUST_RTS) && !defined(TSAN_ENABLED) && \
    defined(linux_HOST_OS) && defined(x86_64_HOST_ARCH)
RTS_PRIVATE void ghc_rust_timer_control_fd_store(int fd);
RTS_PRIVATE int ghc_rust_timer_control_fd_load(void);
RTS_PRIVATE int ghc_rust_timer_control_fd_load_seq_cst(void);
#define TIMER_CONTROL_FD_STORE(fd) ghc_rust_timer_control_fd_store(fd)
#define TIMER_CONTROL_FD_LOAD() ghc_rust_timer_control_fd_load()
#define TIMER_CONTROL_FD_LOAD_SEQ_CST() ghc_rust_timer_control_fd_load_seq_cst()
#else
// Here's the pipe into which we will send our signals
static int timer_manager_control_wr_fd = -1;
#define TIMER_CONTROL_FD_STORE(fd) RELAXED_STORE(&timer_manager_control_wr_fd, fd)
#define TIMER_CONTROL_FD_LOAD() RELAXED_LOAD(&timer_manager_control_wr_fd)
#define TIMER_CONTROL_FD_LOAD_SEQ_CST() SEQ_CST_LOAD(&timer_manager_control_wr_fd)
#endif
// TODO: Eliminate these globals. Put then into the CapIOManager, but the
// problem is these are shared across all caps, not per cap.

#define IO_MANAGER_DIE    0xfe

void setTimerManagerControlFd(int fd) {
    TIMER_CONTROL_FD_STORE(fd);
}

#if defined(THREADED_RTS)
void timerManagerNotifySignal(int sig, siginfo_t *info)
{
    StgWord8 buf[sizeof(siginfo_t) + 1];
    int r;

    buf[0] = sig;
    if (info == NULL) {
        // info may be NULL on Solaris (see #3790)
        memset(buf+1, 0, sizeof(siginfo_t));
    } else {
        memcpy(buf+1, info, sizeof(siginfo_t));
    }

    int timer_control_fd = TIMER_CONTROL_FD_LOAD();
    if (0 <= timer_control_fd)
    {
        r = write(timer_control_fd, buf, sizeof(siginfo_t)+1);
        if (r == -1 && errno == EAGAIN) {
            errorBelch("lost signal due to full pipe: %d\n", sig);
        }
    }

    // If the IO manager hasn't told us what the FD of the write end
    // of its pipe is, there's not much we can do here, so just ignore
    // the signal..
}
#endif


#if defined(THREADED_RTS)
void
ioManagerDie (void)
{
    StgWord8 byte = (StgWord8)IO_MANAGER_DIE;
    uint32_t i;
    int r;

    {
        // Shut down timer manager
        const int fd = TIMER_CONTROL_FD_LOAD();
        if (0 <= fd) {
            r = write(fd, &byte, 1);
            if (r == -1) { sysErrorBelch("ioManagerDie: write"); }
            TIMER_CONTROL_FD_STORE(-1);
        }
    }

    {
        // Shut down IO managers
        for (i=0; i < getNumCapabilities(); i++) {
            const int fd = RELAXED_LOAD(&getCapability(i)->iomgr->control_fd);
            if (0 <= fd) {
                r = write(fd, &byte, 1);
                if (r == -1) { sysErrorBelch("ioManagerDie: write"); }
                RELAXED_STORE(&getCapability(i)->iomgr->control_fd, -1);
            }
        }
    }
}

void
ioManagerStartCap (Capability **cap)
{
    rts_evalIO(cap,ensureIOManagerIsRunning_closure,NULL);
}

void
ioManagerStart (void)
{
    // Make sure the IO manager thread is running
    Capability *cap;
    if (TIMER_CONTROL_FD_LOAD_SEQ_CST() < 0) {
        cap = rts_lock();
        ioManagerStartCap(&cap);
        rts_unlock(cap);
    }
}
#endif

