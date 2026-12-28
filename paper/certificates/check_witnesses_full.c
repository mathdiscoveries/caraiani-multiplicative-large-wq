/* Full-range witness search below the sharpened threshold P*(q), for one odd
prime q per run.

Here R_I*(q) = floor(sqrt(32 q^4)) + floor(sqrt(64 q^3)) + 2 and
P*(q) = max((64 q + 1)^2, R_I*(q)^2), matching CaraianiSemigroup.P_sharp.

For every odd prime p < P*(q), p != q, decide by exhaustive search whether p
has a P-witness and an I-witness (definitions of Section 1):

  P-witness: odd s, t in [1, p-1], both prime to q, with 2p | q s t + 1
             and k = (q s t + 1)/(2p) <= p - 1.  For each odd s prime to q
             the congruence q s t = -1 (mod p) fixes t in [1, p-1], so the
             loop over s is exhaustive.
  I-witness: D, m in [1, p-1] with pq | 2 D m - 1 and q not dividing
             k = (2 D m - 1)/(pq).  For each D prime to q the congruence
             2 D m = 1 (mod pq) fixes m in [1, pq-1], so the loop over D
             is exhaustive (D divisible by q gives 2Dm = 0 mod q).

Every candidate is re-tested against the full definition in 128-bit
integer arithmetic.  Prints one line per q:

  q=<q> P*(q)=<P*>: <n> odd primes p < P*(q), p != q, searched; <a> above
  y(q)=<y>; without a witness: [<list>]

This program is the full-range replay of Table 1 for every row; compute.py
compares its output, certificates/check_witnesses_full.out, with the table.

Build and run (from the paper folder):
  sh certificates/run_witnesses_full.sh > certificates/check_witnesses_full.out
*/
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;
typedef int64_t i64;
typedef uint64_t u64;

/* Exact integer floor square root of a 64-bit unsigned integer. */
static u64 isqrt64(u64 n) {
  u64 lo = 0, hi = (n < (1ULL << 32)) ? n + 1 : (1ULL << 32);
  while (lo + 1 < hi) {
    u64 mid = lo + (hi - lo) / 2;
    if ((u128)mid * mid <= (u128)n) lo = mid;
    else hi = mid;
  }
  return lo;
}

/* Inverse of a modulo n (gcd(a, n) = 1 assumed checked by caller); 0 if
   none. */
static u64 inverse(u64 a, u64 n) {
  i64 r0 = (i64)n, r1 = (i64)(a % n), x0 = 0, x1 = 1;
  while (r1 != 0) {
    i64 quo = r0 / r1, t;
    t = r0 - quo * r1; r0 = r1; r1 = t;
    t = x0 - quo * x1; x0 = x1; x1 = t;
  }
  if (r0 != 1) return 0;
  if (x0 < 0) x0 += (i64)n;
  return (u64)x0;
}

static int is_p_witness(u64 q, u64 p, u64 s, u64 t) {
  if (s < 1 || s >= p || t < 1 || t >= p) return 0;
  if (s % 2 == 0 || t % 2 == 0 || s % q == 0 || t % q == 0) return 0;
  u128 n = (u128)q * s * t + 1;
  if (n % (2 * (u128)p) != 0) return 0;
  return n / (2 * (u128)p) <= p - 1;
}

static int is_i_witness(u64 q, u64 p, u64 d, u64 m) {
  if (d < 1 || d >= p || m < 1 || m >= p) return 0;
  u128 n = 2 * (u128)d * m - 1;
  u128 pq = (u128)p * q;
  if (n % pq != 0) return 0;
  return (n / pq) % q != 0;
}

static int has_p_witness(u64 q, u64 p) {
  for (u64 s = 1; s < p; s += 2) {
    if (s % q == 0) continue;
    u64 inv = inverse((u64)((u128)q * s % p), p);
    if (inv == 0) continue;
    u64 t = (p - inv) % p; /* q s t = -1 (mod p) */
    if (is_p_witness(q, p, s, t)) return 1;
  }
  return 0;
}

static int has_i_witness(u64 q, u64 p) {
  u64 pq = p * q;
  for (u64 d = 1; d < p; d++) {
    if (d % q == 0) continue;
    u64 m = inverse((2 * d) % pq, pq); /* 2 d m = 1 (mod pq) */
    if (m == 0 || m >= p) continue;
    if (is_i_witness(q, p, d, m)) return 1;
  }
  return 0;
}

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: %s q\n", argv[0]);
    return 2;
  }
  u64 q = strtoull(argv[1], NULL, 10);
  if (q < 3 || q > 100 || q % 2 == 0) return 2;
  for (u64 d = 3; d * d <= q; d += 2)
    if (q % d == 0) return 2;
  u64 a = 64 * q + 1;
  u64 q3 = q * q * q;
  u64 q4 = q3 * q;
  u64 r_i = isqrt64(32 * q4) + isqrt64(64 * q3) + 2;
  u64 bound = a > r_i ? a * a : r_i * r_i; /* P*(q) */
  /* odd[i] = 1 when 2i + 1 is prime */
  u64 half = bound / 2 + 1;
  unsigned char *odd = malloc(half);
  if (!odd) return 3;
  memset(odd, 1, half);
  odd[0] = 0;
  for (u64 i = 3; i * i < bound; i += 2)
    if (odd[i / 2])
      for (u64 j = i * i; j < bound; j += 2 * i) odd[j / 2] = 0;
  u64 searched = 0;
  u64 bad[4096];
  u64 nbad = 0;
  for (u64 p = 3; p < bound; p += 2) {
    if (!odd[p / 2] || p == q) continue;
    searched++;
    if (!(has_p_witness(q, p) && has_i_witness(q, p))) {
      if (nbad == 4096) return 4;
      bad[nbad++] = p;
    }
  }
  u64 y = nbad ? bad[nbad - 1] : 0, above = 0;
  for (u64 p = y + 1; p < bound; p++)
    if (p % 2 && odd[p / 2] && p != q) above++;
  printf("q=%llu P*(q)=%llu: %llu odd primes p < P*(q), p != q, searched; "
         "%llu above y(q)=%llu; without a witness: [",
         (unsigned long long)q, (unsigned long long)bound,
         (unsigned long long)searched, (unsigned long long)above,
         (unsigned long long)y);
  for (u64 i = 0; i < nbad; i++)
    printf("%s%llu", i ? ", " : "", (unsigned long long)bad[i]);
  printf("]\n");
  free(odd);
  return 0;
}
