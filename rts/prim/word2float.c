#include "Rts.h"

#if !defined(USE_RUST_RTS) || !defined(x86_64_HOST_ARCH) || !defined(linux_HOST_OS)

StgFloat
hs_word2float32(StgWord x)
{
  return x;
}

StgDouble
hs_word2float64(StgWord x)
{
  return x;
}

#endif
