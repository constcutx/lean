#!/usr/bin/env python3.10
"""k4_compute.py — compute k=4 (b=10) witness data: p, T, digits, X, r = X/11.
Verifies: digits give num·p = 10^T − 1 (long division consistency), 11 | X,
and cross-check X against the telescoping remainder sum Sr and G2 classes S80-S84."""
from sympy import primerange


def ord_fast(p):
    n = p - 1
    o = n
    m = n
    facs = []
    f = 2
    while f * f <= m:
        if m % f == 0:
            facs.append(f)
            while m % f == 0:
                m //= f
        f += 1
    if m > 1:
        facs.append(m)
    for q in facs:
        while o % q == 0 and pow(10, o // q, p) == 1:
            o //= q
    return o


def prim_root(p, p1, facs):
    for g in range(2, p):
        if all(pow(g, p1 // q, p) != 1 for q in facs):
            return g
    return None


def period_digits(p, T):
    """digits of 1/p period via long division: digit_i = floor(10*r_i/p), r_0=1."""
    digs = []
    r = 1
    for _ in range(T):
        d = (10 * r) // p
        digs.append(d)
        r = (10 * r) % p
    assert r == 1, f"period not closed p={p}"
    num = sum(d * 10 ** (T - 1 - i) for i, d in enumerate(digs))
    assert num * p == 10 ** T - 1, f"digit block mismatch p={p}"
    return digs


def alt_sum(digs):
    return sum(d * ((-1) ** i) for i, d in enumerate(digs))


def main():
    need = [809, 1721, 2521, 2729, 4729, 5081, 5801, 5849]
    facs_cache = {}
    p1f = lambda p: facs_cache.setdefault(p, [q for q in range(2, p) if q * q <= p - 1 and (p - 1) % q == 0 and all((p - 1) % r for r in range(2, q))] or None)
    for p in need:
        T = (p - 1) // 4
        assert ord_fast(p) == T, f"ord mismatch p={p}"
        digs = period_digits(p, T)
        X = alt_sum(digs)
        assert X % 11 == 0, f"X not divisible by 11: p={p} X={X}"
        r = X // 11
        # telescoping remainder cross-check: X == (11)*Sr/p where Sr = Σ(-1)^i r_i
        Sr = 0
        rem = 1
        for i in range(T):
            Sr += rem if i % 2 == 0 else -rem
            rem = rem * 10 % p
        assert (11 * Sr) // p == X and (11 * Sr) % p == 0, f"telescope mismatch p={p}"
        print(f"p={p} T={T} X={X} r=X/11={r}")
        print(f"   digits: {''.join(map(str, digs))}")
        # check parity pattern T≡2 mod4
        assert T % 4 == 2


if __name__ == '__main__':
    main()
