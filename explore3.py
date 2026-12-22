#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""explore3.py — разведка-3: пороговые H_t, моменты, S1 mod 9 формула.
Запуск: python3.10 ath/lean/explore3.py
"""
import math, time
from collections import Counter
import gmpy2

def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:n + 1:i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if sieve[i]]

def prime_factors(n):
    fs = set(); d = 2
    while d * d <= n:
        while n % d == 0: fs.add(d); n //= d
        d += 1
    if n > 1: fs.add(n)
    return fs

def is_full_reptend(p, b=10):
    if p <= 2: return False
    if pow(b, p - 1, p) != 1: return False
    return all(pow(b, (p - 1) // q, p) != 1 for q in prime_factors(p - 1))

def h_legendre(p):
    s = sum(int(gmpy2.jacobi(a, p)) * a for a in range(1, p))
    return -s // p

def pearson(xs, ys):
    n = len(xs); mx = sum(xs)/n; my = sum(ys)/n
    vx = sum((x-mx)**2 for x in xs); vy = sum((y-my)**2 for y in ys)
    if vx == 0 or vy == 0: return 0.0
    return sum((x-mx)*(y-my) for x, y in zip(xs, ys)) / math.sqrt(vx*vy)

def linfit(xs, ys):
    n = len(xs); mx = sum(xs)/n; my = sum(ys)/n
    vx = sum((x-mx)**2 for x in xs)
    b = sum((x-mx)*(y-my) for x, y in zip(xs, ys))/vx
    a = my - b*mx
    return a, b, max(abs(y-(a+b*x)) for x, y in zip(xs, ys))

def main():
    t0 = time.time()
    LIM = 50000
    ps = [p for p in primes_upto(LIM) if p % 4 == 3 and p > 3 and is_full_reptend(p)]
    rows = []
    for p in ps:
        T = p - 1; m = T // 2
        h = h_legendre(p)
        r = 1; ds = []
        for _ in range(T):
            ds.append((10*r)//p); r = (10*r) % p
        # счётчики по чёт/нечёт для каждой цифры
        ce = [0]*10; co = [0]*10
        for i, d in enumerate(ds):
            if i % 2 == 0: ce[d] += 1
            else: co[d] += 1
        S1 = sum(ds[:m])
        rows.append((p, m, h, ds, ce, co, S1))
    print("n =", len(rows))
    L = []
    def W(s=""):
        L.append(str(s)); print(s)

    W("="*90)
    W("(A) H_t := #{i чёт: d_i>=t} - #{i нечёт: d_i>=t}  (t=5..9) vs h: точность регрессии H_t ~ c*h")
    for t in range(5, 10):
        xs = []; hs = []
        for p, m, h, ds, ce, co, S1 in rows:
            v = sum(ce[d] for d in range(t, 10)) - sum(co[d] for d in range(t, 10))
            xs.append(v); hs.append(h)
        # регрессия v ~ b*h  (без свободного члена и со свободным)
        a, b, res = linfit(hs, xs)
        b0 = sum(x*y for x, y in zip(xs, hs)) / sum(y*y for y in hs)
        res0 = max(abs(x - b0*y) for x, y in zip(xs, hs))
        W("  t=%d: v = %.6f*h + %.3f, maxres=%d ;  v = %.6f*h (без int), maxres=%d  r=%+.4f" %
          (t, b, a, res, b0, res0, pearson(xs, hs)))
        # разбиение по p mod 8
        for p8 in (3, 7):
            sub = [(x, y) for (p, m, h, ds, ce, co, S1), x, y in
                   zip(rows, xs, hs) if p % 8 == p8]
            if not sub: continue
            xx = [s[0] for s in sub]; yy = [s[1] for s in sub]
            b0 = sum(a*b for a, b in zip(xx, yy)) / sum(b*b for b in yy)
            res0 = max(abs(a - b0*b) for a, b in zip(xx, yy))
            W("     p≡%d mod 8 (n=%d): v = %.6f*h, maxres=%d" % (p8, len(sub), b0, res0))
    W("="*90)
    W("(B) нечётные моменты: M_k := Σ_i (-1)^i (2 d_i - 9)^k, k=1,3  (k=1: -22h)")
    for k in (1, 3):
        xs = []; hs = []
        for p, m, h, ds, ce, co, S1 in rows:
            v = sum((2*d-9)**k * (1 if i % 2 == 0 else -1) for i, d in enumerate(ds))
            xs.append(v); hs.append(h)
        a, b, res = linfit(hs, xs)
        b0 = sum(x*y for x, y in zip(xs, hs)) / sum(y*y for y in hs)
        res0 = max(abs(x - b0*y) for x, y in zip(xs, hs))
        W("  M%d: M = %.5f*h + %.2f maxres=%d ; M=%.5f*h без int maxres=%d r=%+.4f" %
          (k, b, a, res, b0, res0, pearson(xs, hs)))
        for p8 in (3, 7):
            sub = [(x, y) for (p, m, h, ds, ce, co, S1), x, y in zip(rows, xs, hs) if p % 8 == p8]
            xx = [s[0] for s in sub]; yy = [s[1] for s in sub]
            b0 = sum(a*b for a, b in zip(xx, yy)) / sum(b*b for b in yy)
            res0 = max(abs(a - b0*b) for a, b in zip(xx, yy))
            W("     p≡%d mod 8: M = %.6f*h, maxres=%d" % (p8, b0, res0))
    W("="*90)
    W("(C) δ_d точность: есть ли точная δ_d = c_d*h (по d) — поиск точных совпадений по mod 8")
    # проверим только суммы по порогам выше; δ_0 = c0^e - c0^o: d=0: r_i < p/10...
    W("="*90)
    W("(D) S1 mod 9 == (2*inv9(p) - 1) mod 9?   inv9(p): p^{-1} mod 9")
    ok = 0
    for p, m, h, ds, ce, co, S1 in rows:
        pinv = pow(p % 9, -1, 9)
        ok += (S1 % 9) == (2*pinv - 1) % 9
    W("  S1 mod 9 == 2*p^{-1}-1 (mod 9): %d/%d" % (ok, len(rows)))
    # N1+1 == (10^m+1)/p на малых p (проверка точного блочного тождества)
    okn = 0; cnt = 0
    for p, m, h, ds, ce, co, S1 in rows:
        if m > 4000: continue
        cnt += 1
        N1 = 0
        for i in range(m): N1 = N1*10 + ds[i]
        okn += (N1 + 1) * p == 10**m + 1
    W("  (N1+1)*p == 10^m + 1 (m<=4000): %d/%d" % (okn, cnt))
    W("="*90)
    W("(E) H1-H2 (#>4 первая vs вторая половина) и δ-вариации первой половины vs h")
    for tag, fn in [("H1-H2", lambda ds, m, ce, co: sum(1 for i in range(m) if ds[i] > 4) -
                    sum(1 for i in range(m, 2*m) if ds[i] > 4)),
                    ("Xf(1-я пол.)", lambda ds, m, ce, co:
                    sum(ds[i]*(1 if i % 2 == 0 else -1) for i in range(m)))]:
        xs = []; hs = []
        for p, m, h, ds, ce, co, S1 in rows:
            xs.append(fn(ds, m, ce, co)); hs.append(h)
        a, b, res = linfit(hs, xs)
        W("  %-12s: v = %.6f*h + %.2f maxres=%d r=%+.4f" %
          (tag, b, a, res, pearson(xs, hs)))
    W("time %.1f" % (time.time()-t0))
    open("ath/lean/explore3_out.txt", "w").write("\n".join(L))

main()
