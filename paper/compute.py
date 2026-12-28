"""Reconstruct thresholds, witnesses, base identities and positivity bounds."""

# Standard Library
from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO
from math import ceil, floor, isqrt
from pathlib import Path
import re

# First Party
import certificate
from ouropen_emit import Emitter
from replay_inputs import check_base


HERE = Path(__file__).resolve().parent
DATA = HERE / 'replay_inputs'
DECIMAL = 2 * 5


def thresholds(q):
    radius = isqrt(2**5 * q**4) + isqrt(8**2 * q**3) + 2
    common = (8**2 * q + 1)**2
    return radius, max(common, radius**2), max(common, (4**2 * q*q + 1)**2)


def prime_count(n):
    """Sieve the distinct floor quotients of n by successively removing multiples."""
    r = isqrt(n)
    args = [n // k for k in range(1, r + 1)]
    args.extend(range(args[-1] - 1, 0, -1))
    counts = {v: v - 1 for v in args}
    for p in range(2, r + 1):
        before = counts[p - 1]
        if counts[p] == before:
            continue
        for v in args:
            if v < p*p:
                break
            counts[v] -= counts[v // p] - before
    return counts[n]


def witnesses(q, p):
    """A modular inverse fixes the second coordinate once the first is chosen."""
    pos = inv = None
    for s in range(1, p, 2):
        if s % q:
            t = -pow(q*s, -1, p) % p
            if certificate.is_p_witness(q, p, s, t):
                pos = s, t, (q*s*t + 1) // (2*p)
                break
    for d in range(1, p):
        if d % q:
            m = pow(2*d, -1, p*q)
            if certificate.is_i_witness(q, p, d, m):
                inv = d, m, (2*d*m - 1) // (q*p)
                break
    return pos, inv


def checked_output(out, name, main, path):
    buffer = StringIO()
    with redirect_stdout(buffer):
        status = main()
    out.check(name, status == 0 and buffer.getvalue().encode() == path.read_bytes())
    return buffer.getvalue()


def rounded(value, places, direction):
    scale = DECIMAL**places
    return F(direction(value * scale), scale)


def decimal_string(value, places):
    scale = DECIMAL**places
    whole, tail = divmod(int(value * scale), scale)
    return f'{whole}.{tail:0{places}d}'


def positivity(out):
    """Outward rational endpoints for every square root used in Appendix A."""
    unit = DECIMAL**(2 * 8)
    def roots(n):
        x = isqrt(n.numerator * unit**2 // n.denominator)
        return F(x, unit), F(x + 1, unit)

    def bound(name, value, places, direction):
        value = rounded(value, places, direction)
        out.emit(name, decimal_string(value, places))
        return value

    two, two_hi = roots(F(2))
    three, _ = roots(F(3))
    _, a_hi = roots(F(2, 3))
    b = 8**2
    large = b**2 // 4
    parts = [
        bound('deltaEta', 3*(1 + F(1, 3*b))/(b*b*two), 5, ceil),
        bound('deltaPrime', 1/(b*b*three), 5, ceil),
        bound('deltaLength', 4/(large*two), 5, ceil),
        bound('deltaKappa', F(3, 8)/(large**2*three)
              + F(3, 2)/(large**3*2*two*9), 6, ceil),
    ]
    delta = bound('delta', sum(parts), 4, ceil)
    l0 = bound('lambdaRho', two/4, 5, floor)
    l1 = bound('lambdaOmega', (1+a_hi)/(4*b*b), 6, ceil)
    hi = bound('lambdaUpper', a_hi/4, 4, ceil)
    factor = bound('lambdaFactor', 1-hi/4, 4, floor)
    lead = bound('mainRho', factor*l0, 5, floor)
    small = bound('mainOmega', factor*l1, 6, ceil)
    cost = bound('rhoCost', 1/(b*three), 5, ceil)
    dcost = bound('deltaCost', delta/3, 5, ceil)
    ocost = bound('omegaCost', small/isqrt(3**3), 5, ceil)
    margin = bound('pMargin', lead-cost-dcost-ocost, 2, floor)
    out.check('strict P margin', 0 < margin < lead-cost-dcost-ocost)

    r2 = bound('sqrtTwoLower', two, 2, floor)
    r3 = bound('sqrtThreeLower', three, 2, floor)
    lower = floor(4*r2*3**2 + 8*3*r3)
    out.emit('iMinPrime', thresholds(3)[0]**2)
    out.emit('sLower', lower)
    out.emit('pLower', lower**2)
    mult = bound('eightR', 8*r3, 1, floor)
    slack = floor(mult - (4*F(5, 2) + F(1, 2)))
    cost = ceil((F(lower**2, lower**2 - 1)**2 - 1)*lower**2)
    lam_min = F(lower**2 - 1, 2*lower**2)
    linear_cost = ceil(2*(2 - lam_min)/lam_min)
    errors = 1 + 1 + linear_cost + 1
    total = 1 + cost + errors
    out.emit('iSlack', slack)
    out.emit('iCost', cost)
    out.emit('nonWeil', errors)
    out.emit('iTotal', total)
    out.emit('iFloor', slack*lower)
    out.check('strict I margin', slack*lower > total and 4**2 * 2 <= lower**2)


def step_products(q, p, s, t, d, m):
    def g(x):
        return F(q*x + 1, 2*x)
    k = F(q*s*t + 1, 2*p)
    j = F(2*d*m - 1, p*q)
    assert all(0 < x < p for x in (s,t,d,m))
    assert s % 2 and t % 2 and (s*t) % q
    for a in (k, j):
        assert a.denominator == 1 and 0 < a < p
        assert a % q
    pair = g(s*t)*s*t/k, g(j*p)*j/(d*m)
    assert pair == (p, F(1, p))
    return pair


def base_example(out):
    q, h = 7, F(1, 2)
    def g(m):
        return F(q*m+1, 2*m)
    first = g(1)
    ninth = g(3**2)*h**5
    fifth = g(5)*h*ninth
    generator_index = q + 4
    out.emit('wordIndex', generator_index)
    a = g(3)*g(generator_index)
    b = a*g(a)*h
    c = b*g(b)
    relation = g(3)*g(generator_index)*g(a)*g(b)*g(3**2)**2
    exponent = relation.numerator.bit_length()-1
    out.check('positive relation', relation*h**exponent == 1)
    out.check('base word targets', (first*h*h, first*h, ninth, fifth, c)
              == (1, 2, F(1, 3**2), F(1, 5), 3**4))
    for name, value in [('wordA', a), ('wordB', b), ('wordC', c),
                        ('relationExp', exponent)]:
        out.emit(name, int(value))
    # Pick the first prime above the largest missing witness at this q.
    cutoff = max(p for p in range(3, 8**2, 2) if check_base.is_prime(p)
                 and p != q and None in witnesses(q, p))
    p = cutoff + 1
    while not check_base.is_prime(p):
        p += 1
    (s,t,k), (d,m,j) = witnesses(q,p)
    out.check('two step identities',
              step_products(q, p, s, t, d, m) == (p, F(1, p))
              and k == j == 1)
    for name, value in [('examplePrime',p), ('exampleS',s), ('exampleT',t),
                        ('exampleD',d), ('exampleM',m), ('exampleK',k)]:
        out.emit(name, value)


def search_table(out, transcript):
    rows = []
    kernel_total = total = old_total = 0
    kernel_qs = {int(q) for q in re.findall(r'q=(\d+): \d+ ranges tile', transcript)}
    qs = [p for p in range(3, 2**5, 2) if check_base.is_prime(p)]
    pattern = (r'q=(\d+) P\*\(q\)=(\d+): (\d+) odd primes p < P\*\(q\), '
               r'p != q, searched; (\d+) above y\(q\)=(\d+); without a witness: \[([\d, ]+)\]')
    lines = (DATA / 'check_witnesses_full.out').read_text().splitlines()
    out.check('one C record per odd prime', len(lines) == len(qs))
    for q, line in zip(qs, lines):
        key, limit, count, above, largest, missing = re.fullmatch(pattern, line).groups()
        radius, sharp, old = thresholds(q)
        new_pi, old_pi = prime_count(sharp), prime_count(old)
        # Both endpoints are composite squares. Remove 2 and q in each range.
        n, prev = new_pi - 2, old_pi - 2
        y = int(largest)
        exc = [p for p in range(3, y+1, 2) if p != q and check_base.is_prime(p)
               and None in witnesses(q,p)]
        tail = new_pi - prime_count(y)
        out.check(f'C range q={q}', (int(key), int(limit), int(count), int(above))
                  == (q, sharp, n, tail) and exc[-1] == y
                  and exc == [int(p) for p in missing.split(',')])
        if q in kernel_qs:
            kernel_total += tail
        total += n
        old_total += prev
        for name, value in [('radius',radius), ('sharp',sharp), ('single',old),
                            ('piSharp',new_pi), ('piSingle',old_pi), ('witnesses',tail)]:
            out.emit(f'{name}.{q}', value, auxiliary=True)
        rows.append(f'{q} & {sharp:,} & {len(exc)} & {y} & '
                    + ', '.join(map(str,exc)) + r' \\')
    out.emit_table('exceptions', '\n'.join(rows))
    out.check('packed tree total', f'{kernel_total} witness primes verified in all' in transcript)
    out.emit('kernelWitnesses', kernel_total)
    out.emit('ranges', len(qs))
    out.emit('oldCount', old_total)
    out.emit('newCount', total)
    comparison_prime = 2**5 - 1
    _, sharp_limit, single_limit = thresholds(comparison_prime)
    ratios = [('countRatio', F(old_total, total)),
              ('limitRatio', F(single_limit, sharp_limit))]
    for key, ratio in ratios:
        out.emit(key, decimal_string(rounded(ratio, 2, round), 2))


def main():
    out = Emitter()
    certificate.LEAN = DATA / 'lean'
    checked_output(out, 'base certificate replay', check_base.main, DATA/'check_base.out')
    transcript = checked_output(out, 'Lean certificate replay', certificate.main,
                                HERE/'certificate.out')
    search_table(out, transcript)
    base_example(out)
    positivity(out)
    out.save()


if __name__ == '__main__':
    main()
