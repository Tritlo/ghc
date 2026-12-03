/* -----------------------------------------------------------------------------
 *
 * (c) The GHC Team, 1998-2009
 *
 * TTY-related functionality
 *
 * ---------------------------------------------------------------------------*/

#include "rts/PosixSource.h"
#include "Rts.h"

#include "RtsUtils.h" // __hscore_get/set prototypes
#include "TTY.h"

#if defined(HAVE_TERMIOS_H)
#include <termios.h>
#endif
#if defined(HAVE_SIGNAL_H)
#include <signal.h>
#endif

// Here we save the terminal settings on the standard file
// descriptors, if we need to change them (eg. to support NoBuffering
// input).
#if defined(USE_RUST_RTS) && !defined(TSAN_ENABLED)
RTS_PRIVATE void *ghc_rust_get_saved_termios(int fd);
RTS_PRIVATE void ghc_rust_set_saved_termios(int fd, void *ts);
#else
static void *saved_termios[3] = {NULL,NULL,NULL};
#endif

#if defined(USE_RUST_RTS) && !defined(TSAN_ENABLED) && \
    defined(linux_HOST_OS) && defined(x86_64_HOST_ARCH) && \
    defined(HAVE_TERMIOS_H)
#define GHC_RUST_TTY_RESET 1
RTS_PRIVATE void ghc_rust_restore_termios(int action);
#endif

void*
__hscore_get_saved_termios(int fd)
{
#if defined(USE_RUST_RTS) && !defined(TSAN_ENABLED)
  return ghc_rust_get_saved_termios(fd);
#else
  return (0 <= fd &&
            fd < (int)(sizeof(saved_termios) / sizeof(*saved_termios))) ?
  saved_termios[fd] : NULL;
#endif
}

void
__hscore_set_saved_termios(int fd, void* ts)
{
#if defined(USE_RUST_RTS) && !defined(TSAN_ENABLED)
  ghc_rust_set_saved_termios(fd, ts);
#else
  if (0 <= fd && fd < (int)(sizeof(saved_termios) / sizeof(*saved_termios))) {
    saved_termios[fd] = ts;
  }
#endif
}

void
resetTerminalSettings (void)
{
#if HAVE_TERMIOS_H
    // Reset the terminal settings on the standard file descriptors,
    // if we changed them.  See System.Posix.Internals.tcSetAttr for
    // more details, including the reason we temporarily disable
    // SIGTTOU here.
    {
        sigset_t sigset, old_sigset;
        sigemptyset(&sigset);
        sigaddset(&sigset, SIGTTOU);
        sigprocmask(SIG_BLOCK, &sigset, &old_sigset);
#if defined(GHC_RUST_TTY_RESET)
        ghc_rust_restore_termios(TCSANOW);
#else
        for (int fd = 0; fd <= 2; fd++) {
            struct termios* ts =
                (struct termios*)__hscore_get_saved_termios(fd);
            if (ts != NULL) {
                tcsetattr(fd,TCSANOW,ts);
            }
        }
#endif
        sigprocmask(SIG_SETMASK, &old_sigset, NULL);
    }
#endif
}
