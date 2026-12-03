#if defined(__SSE2__)
#include "Rts.h"
#include <stdint.h>
#include <string.h>
#include <emmintrin.h>

#if defined(USE_RUST_RTS) && !defined(TSAN_ENABLED)
RTS_PRIVATE void ghc_rust_minmax_64x2(const uint64_t *x, const uint64_t *y,
                                      uint64_t *result, bool is_signed, bool is_max);

static v128 minmax_64x2(v128 xx, v128 yy, bool is_signed, bool is_max)
{
  uint64_t x[2], y[2], result[2];
  memcpy(x, &xx, sizeof x);
  memcpy(y, &yy, sizeof y);
  ghc_rust_minmax_64x2(x, y, result, is_signed, is_max);
  v128 zz;
  memcpy(&zz, result, sizeof zz);
  return zz;
}

v128 hs_minInt64X2(v128 xx, v128 yy)  { return minmax_64x2(xx, yy, true, false); }
v128 hs_maxInt64X2(v128 xx, v128 yy)  { return minmax_64x2(xx, yy, true, true); }
v128 hs_minWord64X2(v128 xx, v128 yy) { return minmax_64x2(xx, yy, false, false); }
v128 hs_maxWord64X2(v128 xx, v128 yy) { return minmax_64x2(xx, yy, false, true); }

#else

// SSE2 does not provide min/max instructions for Int64X2/Word64X2.
// In fact, even comparison instructions require SSE4.2.
// Therefore, for SSE2, we implement the min/max operations in C.
// If performance is critical, your choices are:
//   * use the LLVM backend, or
//   * enable SSE4.2, or
//   * implement min/max in NCG.

v128 hs_minInt64X2(v128 xx, v128 yy)
{
  int64_t x[2], y[2];
  memcpy(x, &xx, 16);
  memcpy(y, &yy, 16);
  int64_t z0 = x[0] < y[0] ? x[0] : y[0];
  int64_t z1 = x[1] < y[1] ? x[1] : y[1];
  return (v128) _mm_set_epi64x(z1, z0);
}

v128 hs_maxInt64X2(v128 xx, v128 yy)
{
  int64_t x[2], y[2];
  memcpy(x, &xx, 16);
  memcpy(y, &yy, 16);
  int64_t z0 = x[0] < y[0] ? y[0] : x[0];
  int64_t z1 = x[1] < y[1] ? y[1] : x[1];
  return (v128) _mm_set_epi64x(z1, z0);
}

v128 hs_minWord64X2(v128 xx, v128 yy)
{
  uint64_t x[2], y[2];
  memcpy(x, &xx, 16);
  memcpy(y, &yy, 16);
  uint64_t z0 = x[0] < y[0] ? x[0] : y[0];
  uint64_t z1 = x[1] < y[1] ? x[1] : y[1];
  return (v128) _mm_set_epi64x(z1, z0);
}

v128 hs_maxWord64X2(v128 xx, v128 yy)
{
  uint64_t x[2], y[2];
  memcpy(x, &xx, 16);
  memcpy(y, &yy, 16);
  uint64_t z0 = x[0] < y[0] ? y[0] : x[0];
  uint64_t z1 = x[1] < y[1] ? y[1] : x[1];
  return (v128) _mm_set_epi64x(z1, z0);
}

#endif

#endif
