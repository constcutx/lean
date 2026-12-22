#!/usr/bin/env python3.10
"""k4_find.py — find k=4 full reptends (b=10): p ≡ 9 (mod 16), ord_10(p) = (p-1)/4,
compute period digits, alternating sum X, r = X/11 (must be integer)."""

from sympy import primerange, isprime


def ord_10(p, want=None):
    """Multiplicative order of 10 mod p (p prime, p != 2, 5).
    Computes order as divisor of p-1 (Fermat: ord | p-1), then optionally
    checks it equals want."""
    n = p - 1
    o = n
    # trial division of n for its prime factors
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


def period_digits(p, T):
    """Digits of the period of 1/p (first T digits after decimal point, which
    repeat with period T).  num = (10^T - 1)/p written as T-digit zero-padded."""
    num = (10 ** T - 1) // p
    s = str(num).zfill(T)
    return [int(c) for c in s]


def alternating_sum(digs):
    return sum(d * ((-1) ** i) for i, d in enumerate(digs))


def main():
    rows = []
    for p in primerange(2, 600):
        if p in (2, 5):
            continue
        if p % 16 != 9:
            continue
        T = (p - 1) // 4
        # ord_10(p) must equal exactly T
        if ord_10(p) != T:
            continue
        # 10^T = 1 mod p check (period length divides T; ord == T means period == T)
        assert pow(10, T, p) == 1
        digs = period_digits(p, T)
        X = alternating_sum(digs)
        r, rem = divmod(X, 11)
        rows.append((p, T, X, r, rem == 0, ''.join(map(str, digs))))
        print(f"p={p:4d} T={T:3d} X={X:5d} r=X/11={r:5d} divisible={rem==0}")
    print()
    print(f"total k=4 full reptends p<600 with p≡9 (mod 16): {len(rows)}")
    print("with T<80 (p<321):")
    for p, T, X, r, div, dg in rows:
        if T < 80:
            print(f"  p={p}  T={T}  X={X}  r={r}  digits={dg}")

    # sanity check convention on k=3 example: 1/103 digits 0097... X must be -11
    p, T = 103, 34
    assert pow(10, T, p) == 1 and ord_10(p) == T
    X3 = alternating_sum(period_digits(p, T))
    print(f"\nsanity k=3: p=103 X = {X3} (expect -11)")


if __name__ == '__main__':
    main()
