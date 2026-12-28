#!/usr/bin/env python3
"""Exhaustive witness search below the sharpened threshold P*(q) for
q = 3, 5, 7, 11 and 13 (matching all five pure-kernel primes of Theorem 4).

For every odd prime p < P*(q), p != q, decide whether p has a P-witness and
an I-witness (definitions of Section 1), by trying every odd s (then t is
forced modulo p) and every D (then m is forced modulo pq). Prints, for
each q, the number of primes searched, the count above y(q), and the list of
primes lacking a witness; Table 1 lists the same primes. Exact integer
arithmetic only.

Run: python3 certificates/check_witnesses.py
"""

# Standard Library
from math import isqrt


def sieve(n):
    out = bytearray([1]) * n
    out[0:2] = b'\x00\x00'
    for i in range(2, isqrt(n - 1) + 1):
        if out[i]:
            out[i * i::i] = bytearray(len(range(i * i, n, i)))
    return out


def R_I_sharp(q):
    return isqrt(32 * q**4) + isqrt(64 * q**3) + 2


def P_sharp(q):
    return max((64 * q + 1)**2, R_I_sharp(q)**2)


def has_p_witness(q, p):
    for s in range(1, p, 2):
        if s % q == 0:
            continue
        t = (-pow(q * s, -1, p)) % p
        n = q * s * t + 1
        if t % 2 and t % q and n % (2 * p) == 0 and n // (2 * p) < p:
            return True
    return False


def has_i_witness(q, p):
    for D in range(1, p):
        if D % q == 0:
            continue
        m = pow(2 * D, -1, p * q)
        n = 2 * D * m - 1
        if 1 <= m < p and n % (p * q) == 0 and (n // (p * q)) % q:
            return True
    return False


def main():
    for q in (3, 5, 7, 11, 13):
        bound = P_sharp(q)
        primes = sieve(bound)
        searched = [p for p in range(3, bound, 2) if primes[p] and p != q]
        missing = [p for p in searched
                   if not (has_p_witness(q, p) and has_i_witness(q, p))]
        y = missing[-1] if missing else 0
        above = sum(1 for p in searched if p > y)
        print(f'q={q} P*(q)={bound}: {len(searched)} odd primes p < P*(q), '
              f'p != q, searched; {above} above y(q)={y}; '
              f'without a witness: {missing}')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
