#!/usr/bin/env python3
"""Independent reader of the certificates serialized in the Lean library.

The Lean modules in CaraianiSemigroup/ carry two kinds of data that
the kernel checks with `decide`: base certificates (BaseCertsQ*.lean) and
packed witness trees (WitnessQ*.lean). This script parses that data straight
from the .lean source text and checks it without the Lean checkers'
encodings of the arguments:

Base certificates (q = 3, ..., 31). Each generator is refactored here from
its key (h = 1/2, or g(m) = (qm+1)/(2m)) by trial division; the stored
factorizations are only compared with that. The script then checks that the
basis is exactly the primes r <= y(q) other than q, that the relation uses
every generator with an exponent >= 1 and has value 1, and that the word of
each basis prime has the value of that prime, all by prime valuations.

Witness trees (q = 3, 5, 7, 11, 13). Every packed leaf is unpacked into the
primes it lists and their (s1, kP, D, kI). The script checks the P-witness
and I-witness of each prime against the definitions of Section 1 of the
paper, checks with its own sieve that the primes listed are exactly the
primes in each range, and that the ranges of each q tile (y(q), P*(q)).

Exact integer arithmetic only. Run: python3 certificate.py > certificate.out
Exit status 0 only when every check passes.
"""

# Standard Library
import re
import sys
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
SLUG = 'caraiani-multiplicative-large-wq'
LEAN = None  # set by main() from lean_dir(); compute.py sets its own copy
PACK = 1 << 50
FIELD = 1 << 10
TOKEN = re.compile(r'\s*(\d+|\.[A-Za-z]+|[A-Za-z_][\w.]*|\+\+|[()\[\],⟨⟩])')


def lean_dir():
    """The CaraianiSemigroup Lean folder holding the certificates.

    In mathdisc it is findings/<slug>/lean/CaraianiSemigroup, with this
    script in papers/<slug>/draft6/. In the public repository of the
    paper it is CaraianiSemigroup/ at the top, with this script in
    paper/. Exits with an error naming every place looked when none of
    them holds the certificates."""
    up = HERE.parents
    cands = [up[0] / 'CaraianiSemigroup']
    if len(up) > 2:
        cands += [up[2] / 'findings' / SLUG / 'lean' / 'CaraianiSemigroup',
                  up[2] / 'lean' / 'CaraianiSemigroup']
    if len(up) > 1:
        cands.append(up[1] / 'lean' / 'CaraianiSemigroup')
    for cand in cands:
        if (cand / 'BaseCertsQ3_7.lean').is_file():
            return cand
    raise SystemExit('certificate.py: no CaraianiSemigroup Lean folder with '
                     'BaseCertsQ3_7.lean found; looked in: '
                     + ', '.join(map(str, cands)))


def sieve(n):
    """Primality table for 0..n-1."""
    assert n >= 2
    flag = bytearray([1]) * n
    flag[0] = flag[1] = 0
    for i in range(2, isqrt(n - 1) + 1):
        if flag[i]:
            flag[i * i::i] = bytearray(len(flag[i * i::i]))
    return flag


def r_sharp(q):
    assert q >= 3 and q % 2 == 1
    return isqrt(32 * q**4) + isqrt(64 * q**3) + 2


def p_sharp(q):
    return max((64 * q + 1)**2, r_sharp(q)**2)


def factor(n):
    """Prime factorization of n >= 1 by trial division, as a dict."""
    assert n >= 1
    out, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


# Lean term parser ----------------------------------------------------------


def tokens(text):
    pos, out = 0, []
    text = text.strip()
    while pos < len(text):
        m = TOKEN.match(text, pos)
        if not m:
            raise ValueError(f'unparsed Lean text at: {text[pos:pos + 40]!r}')
        out.append(m.group(1))
        pos = m.end()
    return out


def parse(text, env):
    """Parse a Lean data term into Python values.

    Numbers become int, lists list, anonymous constructors and pairs tuple,
    and constructor applications (.node a b) a tuple ('node', a, b). A name
    defined earlier in the same module is looked up in env; `++` joins lists
    List.append joins its two arguments and List.flatten flattens one level.
    """
    toks = tokens(text)
    pos = 0

    def atom():
        nonlocal pos
        t = toks[pos]
        pos += 1
        if t.isdigit():
            return int(t)
        if t in ('(', '⟨'):
            close = ')' if t == '(' else '⟩'
            if t == '(' and toks[pos].startswith('.'):
                ctor = toks[pos][1:]
                pos += 1
                args = []
                while toks[pos] != close:
                    args.append(atom())
                pos += 1
                return (ctor, *args)
            items = [expr()]
            while toks[pos] == ',':
                pos += 1
                items.append(expr())
            assert toks[pos] == close, toks[pos]
            pos += 1
            return items[0] if (t == '(' and len(items) == 1) else tuple(items)
        if t == '[':
            items = []
            while toks[pos] != ']':
                items.append(expr())
                if toks[pos] == ',':
                    pos += 1
            pos += 1
            return items
        if t.startswith('.'):
            return (t[1:],)
        if t == 'List.append':
            return atom() + atom()
        if t == 'List.flatten':
            return [x for part in atom() for x in part]
        if t in env:
            return env[t]
        raise ValueError(f'unknown name {t!r}')

    def expr():
        nonlocal pos
        val = atom()
        while pos < len(toks) and toks[pos] == '++':
            pos += 1
            val = val + atom()
        return val

    out = expr()
    assert pos == len(toks), toks[pos:pos + 5]
    return out


def defs(path):
    """All `private def name : T := term` data definitions of a module."""
    text = path.read_text()
    env = {}
    pat = re.compile(r'^(?:private )?def (\w+) : [^\n]*?:=(.*?)'
                     r'(?=^(?:private |theorem |lemma |def |end |/-|--|END))',
                     re.S | re.M)
    for m in pat.finditer(text + '\nEND'):
        env[m.group(1)] = parse(m.group(2), env)
    return text, env


def flatten(tree, kind):
    """Leaves of a constructor tree, left to right."""
    if tree[0] == 'empty':
        return []
    if tree[0] == 'leaf':
        return [tree[1:]]
    assert tree[0] == 'node', tree[0]
    return [x for sub in tree[1:] if isinstance(sub, tuple) and sub
            and isinstance(sub[0], str) for x in flatten(sub, kind)]


# Base certificates ---------------------------------------------------------


def gen_valuation(q, key):
    """Prime valuations of h = 1/2 (key 0) or of g(key) = (q key + 1)/(2 key)."""
    if key == 0:
        return {2: -1}
    assert key % 2 == 1, key
    v = dict(factor(q * key + 1))
    for p, e in factor(2 * key).items():
        v[p] = v.get(p, 0) - e
    return {p: e for p, e in v.items() if e}


def check_generator(q, ps, gen):
    """Refactor the generator; compare the stored factorization with it."""
    key, num, den = gen
    v = gen_valuation(q, key)
    stored = {}
    for i, e in num:
        stored[ps[i]] = stored.get(ps[i], 0) + e
    for i, e in den:
        stored[ps[i]] = stored.get(ps[i], 0) - e
    stored = {p: e for p, e in stored.items() if e}
    assert stored == v, (q, key, stored, v)
    assert set(v) <= set(ps), (q, key, v)
    return v


def word_value(vals, word):
    """Prime valuations of prod gens[i]^c over (i, c) pairs (c may be < 0)."""
    out = {}
    for i, c in word:
        for p, e in vals[i].items():
            out[p] = out.get(p, 0) + c * e
    return {p: e for p, e in out.items() if e}


def check_base(q, y, ps, gens, rel, words):
    """One base certificate: basis, generators, relation, prime words."""
    flag = sieve(y + 1)
    want = [r for r in range(2, y + 1) if flag[r] and r != q]
    assert ps == want, (q, 'basis')
    assert gens, (q, 'no generators')
    vals = [check_generator(q, ps, g) for g in gens]
    assert len(rel) == len(gens), (q, 'relation length')
    assert all(c >= 1 for c in rel), (q, 'relation exponent')
    assert word_value(vals, list(enumerate(rel))) == {}, (q, 'relation')
    assert len(words) == len(ps), (q, 'word count')
    for r, word in zip(ps, words):
        assert word, (q, r, 'empty word')
        assert word_value(vals, word) == {r: 1}, (q, r, 'word value')
    return len(gens), max(abs(c) for w in words for _, c in w)


def chunked_certs():
    """Certificates in the chunked list format (q = 3, ..., 19)."""
    for name in ('BaseCertsQ3_7.lean', 'BaseCertsQ11_19.lean'):
        text, env = defs(LEAN / name)
        calls = re.findall(r'checkBaseCertChunks (\d+) (\d+) (\w+) (\w+) '
                           r'(\w+) (\w+) = true', text)
        for q, y, ps, gs, rel, pw in calls:
            gens = [g for chunk in env[gs] for g in chunk]
            rel_flat = [c for chunk in env[rel] for c in chunk]
            words = []
            for w in env[pw]:
                flat = [c for chunk in w for c in chunk]
                assert len(flat) == len(gens)
                words.append([(i, c) for i, c in enumerate(flat) if c])
                assert all(c >= 0 for c in flat)
            yield int(q), int(y), env[ps], gens, rel_flat, words


def signed_certs():
    """Certificates in the balanced signed-word format (q = 23, 29, 31)."""
    for name in ('BaseCertsQ23.lean', 'BaseCertsQ29.lean',
                 'BaseCertsQ31.lean'):
        text, env = defs(LEAN / name)
        (q, y), = {(int(a), int(b)) for a, b in
                   re.findall(r'checkPrimesCovered (\d+) (\d+) ps_q', text)}
        ps = env[f'ps_q{q}']
        gens = [leaf[0] for leaf in flatten(env[f'gt_q{q}'], 'gen')]
        rel = [leaf[0] for leaf in flatten(env[f'rt_q{q}'], 'rel')]
        batches = re.findall(r'checkWordBatch (\d+) gt_q\d+ (\d+) (\w+) = '
                             r'true', text)
        words = {}
        for n, j0, b in batches:
            assert int(n) == len(ps)
            for k, pair in enumerate(env[b]):
                pos_t, neg_t = pair
                word = [(i, c) for i, c in flatten(pos_t, 'w')]
                word += [(i, -c) for i, c in flatten(neg_t, 'w')]
                assert int(j0) + k not in words
                words[int(j0) + k] = word
        assert sorted(words) == list(range(len(ps))), (q, 'word indices')
        yield q, y, ps, gens, rel, [words[j] for j in range(len(ps))]


# Witness trees -------------------------------------------------------------


def unpack_leaf(cnt, blk, cur):
    """Unpack cnt primes of one leaf starting at the odd number cur."""
    out = []
    for _ in range(cnt):
        w, blk = blk % PACK, blk // PACK
        gap, s1, k_p, d, k_i = (w // FIELD**i % FIELD for i in range(5))
        p = cur + 2 * gap
        out.append((p, s1, k_p, d, k_i))
        cur = p + 2
    assert blk == 0, 'leaf holds more data than its count'
    return out, cur


def walk(tree, lo, hi):
    """All (p, s1, kP, D, kI) of a WitnessTree on [lo, hi), in order."""
    if tree[0] == 'leaf':
        rows, cur = unpack_leaf(tree[1], tree[2], lo)
        assert cur <= hi + 1
        return rows
    _, mid, left, right = tree
    assert lo <= mid <= hi and mid % 2 == 1
    return walk(left, lo, mid) + walk(right, mid, hi)


def is_p_witness(q, p, s1, s2):
    """P-witness of Section 1: odd s1, s2 in [1, p-1] prime to q, 2p | q s1 s2
    + 1, k = (q s1 s2 + 1)/(2p) <= p - 1."""
    num = q * s1 * s2 + 1
    return (all(1 <= s < p and s % 2 == 1 and s % q for s in (s1, s2))
            and num % (2 * p) == 0 and num // (2 * p) <= p - 1)


def is_i_witness(q, p, d, m):
    """I-witness of Section 1: D, m in [1, p-1], pq | 2Dm - 1, q does not
    divide k = (2Dm - 1)/(pq)."""
    num = 2 * d * m - 1
    return (1 <= d < p and 1 <= m < p and num % (p * q) == 0
            and (num // (p * q)) % q != 0)


def check_witness(q, row):
    p, s1, k_p, d, k_i = row
    num = 2 * p * k_p - 1
    assert s1 >= 1 and num % (q * s1) == 0, (q, p, 'P data')
    s2 = num // (q * s1)
    assert is_p_witness(q, p, s1, s2), (q, p, 'P-witness')
    num = k_i * p * q + 1
    assert d >= 1 and num % (2 * d) == 0, (q, p, 'I data')
    assert is_i_witness(q, p, d, num // (2 * d)), (q, p, 'I-witness')


def witness_ranges():
    """(q, lo, hi, tree) of every packed range in the witness modules."""
    pat = re.compile(r'checkTreeRange(?:Fast)? (\d+) (\d+) (\w+) (\w+) '
                     r'(\d+) (\d+) (\w+) = true')
    for path in sorted(LEAN.glob('WitnessQ*.lean')):
        text, env = defs(path)
        for q, _b, _s, _m, lo, hi, tree in pat.findall(text):
            yield int(q), int(lo), int(hi), env[tree], path.name


def rejects(fn, *args):
    """True when the check fn refuses the (deliberately broken) data."""
    try:
        fn(*args)
    except AssertionError:
        return True
    return False


def controls(base, ranges):
    """Negative controls: each broken copy of real data must be refused."""
    q, y, ps, gens, rel, words = base
    cq, lo, hi, tree = ranges
    rows = walk(tree, lo, hi)
    key, num, den = gens[1]
    out = {
        'relation exponent + 1': rejects(
            check_base, q, y, ps, gens, [rel[0] + 1] + rel[1:], words),
        'relation exponent 0': rejects(
            check_base, q, y, ps, gens, [0] + rel[1:], words),
        'word exponent + 1': rejects(
            check_base, q, y, ps, gens, rel,
            [[(words[0][0][0], words[0][0][1] + 1)] + words[0][1:]]
            + words[1:]),
        'basis prime dropped': rejects(
            check_base, q, y, ps[:-1], gens, rel, words[:-1]),
        'stored factorization changed': rejects(
            check_base, q, y, ps, gens[:1] + [(key, num + [(0, 1)], den)]
            + gens[2:], rel, words),
        'generator key made even': rejects(
            check_base, q, y, ps, gens[:1] + [(key + 1, num, den)]
            + gens[2:], rel, words),
        'witness s1 changed': rejects(
            check_witness, cq, (rows[0][0], rows[0][1] + 2) + rows[0][2:]),
        'witness kI made divisible by q': rejects(
            check_witness, cq, rows[0][:4] + (rows[0][4] * cq,)),
    }
    return out


def main():
    global LEAN
    if LEAN is None:
        LEAN = lean_dir()
    failures = 0
    print('Base certificates parsed from lean/CaraianiSemigroup/BaseCerts*')
    ys = {}
    for q, y, ps, gens, rel, words in [*chunked_certs(), *signed_certs()]:
        n_gens, big = check_base(q, y, ps, gens, rel, words)
        ys[q] = y
        print(f'  q={q}: y(q)={y}, basis {len(ps)} primes, {n_gens} '
              f'generators, relation and {len(words)} prime words verified; '
              f'largest |exponent| has {len(str(big))} digits')
    print(f'  {len(ys)} base certificates verified')
    print('Witness trees parsed from lean/CaraianiSemigroup/WitnessQ*')
    by_q = {}
    for q, lo, hi, tree, name in witness_ranges():
        by_q.setdefault(q, []).append((lo, hi, tree))
    flag = sieve(max(p_sharp(q) for q in by_q) + 1)
    total = 0
    for q in sorted(by_q):
        ranges = sorted(by_q[q], key=lambda r: r[0])
        assert ranges[0][0] == ys[q] + 2, (q, 'first range starts at y + 2')
        assert ranges[-1][1] == p_sharp(q), (q, 'last range ends at P*')
        count = 0
        for (lo, hi, tree), nxt in zip(ranges, ranges[1:] + [None]):
            assert nxt is None or nxt[0] == hi, (q, 'ranges tile')
            rows = walk(tree, lo, hi)
            listed = [r[0] for r in rows]
            primes = [p for p in range(lo, hi) if flag[p]]
            assert listed == primes, (q, lo, hi, 'primes listed')
            for row in rows:
                check_witness(q, row)
            count += len(rows)
        total += count
        print(f'  q={q}: {len(ranges)} ranges tile ({ys[q]}, {p_sharp(q)}); '
              f'{count} primes, each with a verified P-witness and I-witness')
    print(f'  {total} witness primes verified in all')
    print('Negative controls (broken copies of real data)')
    base = next(chunked_certs())
    first = sorted(by_q)[0]
    lo, hi, tree = sorted(by_q[first], key=lambda r: r[0])[0]
    for name, refused in controls(base, (first, lo, hi, tree)).items():
        failures += not refused
        print(f'  {name}: {"rejected" if refused else "ACCEPTED"}')
    print('certificate.py: every check passed' if not failures else
          f'certificate.py: {failures} failures')
    return 1 if failures else 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except AssertionError as err:
        print(f'certificate.py: FAILED {err!r}')
        sys.exit(1)
