#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Generate match-function code + verify numbers for witness_k3_other.lean (temp)."""
from sympy import legendre_symbol


def digits(b, p, T):
    ds = []
    r = 1 % p
    for _ in range(T):
        v = b * r
        ds.append(v // p)
        r = v % p
    return ds


def xsum(ds):
    return sum((-1) ** i * d for i, d in enumerate(ds))


CASES = [
    (2, 43, 14),
    (3, 67, 22),
    (3, 103, 34),
    (3, 151, 50),
]

for b, p, T in CASES:
    ds = digits(b, p, T)
    num = sum(d * b ** (T - 1 - i) for i, d in enumerate(ds))
    assert num * p == b ** T - 1, 'period check failed'
    ds2 = []
    r = 1
    for _ in range(T):
        r *= b
        ds2.append(r // p)
        r %= p
    assert ds2 == ds, 'long division mismatch'
    X = xsum(ds)
    S = sum(legendre_symbol(a, p) * a for a in range(1, p))
    assert S % p == 0, 'S not divisible'
    h = -S // p
    lhs = 3 * X
    assert lhs % (b + 1) == 0, '(b+1) not dividing 3X'
    rv = lhs // (b + 1) + h
    assert rv % 2 == 0, 'parity fail'
    r = rv // 2
    assert (2 * r - h) % 3 == 0
    assert X == (b + 1) * (2 * r - h) // 3, 'formula mismatch'
    print('b=%d p=%d T=%d X=%d h=%d S_Dir=%d r=%d' % (b, p, T, X, h, S, r))
    print('period="%s"' % ''.join(map(str, ds)))
    print('MATCH:')
    for i, d in enumerate(ds):
        print('  | %d => %d' % (i, d))
    print('  | _ => 0')
    print()
print('ALL OK')
