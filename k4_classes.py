#!/usr/bin/env python3.10
"""k4_classes.py — verify DFT-3 class-sum reduction for k=4 (b=10) witnesses:
X = 11·(S80-S84)/p  and  Re B1,psi8^3 = Re B1,psi8 = r = X/11 (√2 parts vanish)."""


def distinct_factors(n):
    f = []
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            f.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        f.append(m)
    return f


def prim_root(p, p1, fac):
    for g in range(2, p):
        if all(pow(g, p1 // q, p) != 1 for q in fac):
            return g
    return None


def ord_10(p):
    n = p - 1
    o = n
    for q in distinct_factors(n):
        while o % q == 0 and pow(10, o // q, p) == 1:
            o //= q
    return o


def period_digits(p, T):
    digs = []
    r = 1
    for _ in range(T):
        digs.append((10 * r) // p)
        r = (10 * r) % p
    assert r == 1
    num = sum(d * 10 ** (T - 1 - i) for i, d in enumerate(digs))
    assert num * p == 10 ** T - 1
    return digs


def class_sums_8(p, g):
    """S8e = Σ_{e'≡e (mod 8)} g^{e'}  over e' in 0..p-2 (runs through all 1..p-1)."""
    S = [0] * 8
    r = 1
    for e in range(p - 1):
        S[e % 8] += r
        r = (r * g) % p
    assert r == 1
    return S


def main():
    for p in (809, 1721, 2521):
        T = (p - 1) // 4
        assert ord_10(p) == T
        digs = period_digits(p, T)
        X = sum(d * ((-1) ** i) for i, d in enumerate(digs))
        assert X % 11 == 0
        r = X // 11
        fac = distinct_factors(p - 1)
        g = prim_root(p, p - 1, fac)
        S = class_sums_8(p, g)
        num = S[0] - S[4]
        print(f"p={p}: T={T} X={X} r={r} g={g}")
        print(f"   S80..S87 = {S}")
        print(f"   S80-S84 = {num}, X*p = {X*p}, 11*(S80-S84) = {11*num}  -> match: {X*p == 11*num}")
        # C4 = (S80-S84)/p must equal r (since X*p == 11*num)
        print(f"   (S80-S84)/p = {num}/{p} = {num/p}, r = {r} -> equal: {num == r*p}")
        # Re B1,psi8 = (S80-S84)/p + (sqrt2/2)(S81+S87-S83-S85)/p
        v2a = S[1] + S[7] - S[3] - S[5]          # √2 part of Re B1,ψ8
        v2b = -S[1] + S[3] + S[5] - S[7]         # √2 part of Re B1,ψ8^3
        print(f"   √2-part ReB(ψ8) = {v2a}, √2-part ReB(ψ8^3) = {v2b}, both zero: {v2a == 0 and v2b == 0}")


if __name__ == '__main__':
    main()
