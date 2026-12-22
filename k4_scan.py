#!/usr/bin/env python3.10
"""k4_scan.py — cross-check ord_10 by brute force; scan k=4 full reptends wider."""
from sympy import primerange


def ord_bf(p):
    """Brute-force order of 10 mod p."""
    o, x = 1, 10 % p
    while x != 1:
        x = x * 10 % p
        o += 1
    return o


def ord_fast(p):
    """Order of 10 mod p via divisor reduction over p-1."""
    n = p - 1
    o = n
    m = n
    f = 2
    facs = []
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


# cross-check on small primes p != 2,5
bad = []
for p in primerange(7, 3000):
    if ord_bf(p) != ord_fast(p):
        bad.append((p, ord_bf(p), ord_fast(p)))
print("mismatches ord_fast vs brute force (p<3000):", bad if bad else "none")

# scan: p ≡ 9 (mod 16) with ord_10(p) = (p-1)/4
found = []
for p in primerange(2, 60000):
    if p % 16 != 9:
        continue
    if ord_fast(p) == (p - 1) // 4:
        found.append(p)
print("\nk=4 full reptends p≡9(mod 16), ord=(p-1)/4, p<60000:")
print(found)
print("count:", len(found))

# also: which congruence classes mod 16 occur for ord=(p-1)/4 at all?
from collections import defaultdict
cnt = defaultdict(list)
for p in primerange(2, 60000):
    if ord_fast(p) == (p - 1) // 4:
        cnt[p % 16].append(p)
print("\nord=(p-1)/4 by p mod 16 (p<60000):")
for k in sorted(cnt):
    print(f"  p%16={k}: {cnt[k][:12]} ... total {len(cnt[k])}")
