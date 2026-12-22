#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""explore2.py — разведка-2: проверка природы найденных величин.
Запуск: python3.10 ath/lean/explore2.py
"""
import math, time
from collections import Counter
import gmpy2

sys_path = None  # noqa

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

def linfit2(x1, x2, ys):
    n = len(ys); m1 = sum(x1)/n; m2 = sum(x2)/n; my = sum(ys)/n
    c11 = sum((x-m1)**2 for x in x1); c22 = sum((x-m2)**2 for x in x2)
    c12 = sum((a-m1)*(b-m2) for a, b in zip(x1, x2))
    y1 = sum((a-m1)*(b-my) for a, b in zip(x1, ys)); y2 = sum((a-m2)*(b-my) for a, b in zip(x2, ys))
    det = c11*c22 - c12*c12
    cb = (y1*c22 - y2*c12)/det; cc = (y2*c11 - y1*c12)/det; ca = my - cb*m1 - cc*m2
    res = max(abs(y - (ca+cb*a+cc*b)) for a, b, y in zip(x1, x2, ys))
    return ca, cb, cc, res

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
        rows.append((p, m, h, ds))
    print("n =", len(rows))
    L = []
    def W(s=""):
        L.append(str(s)); print(s)

    # --- (1) S_half = Σ_{a<=m} (a/p), He-Ho  ---
    W("="*90); W("(1) S_half vs h;  He-Ho == -S_half ?")
    ok = 0
    vals = []
    for p, m, h, ds in rows:
        Sh = sum(int(gmpy2.jacobi(a, p)) for a in range(1, m+1))
        He = sum(1 for i in range(0, 2*m, 2) if ds[i] > 4)
        Ho = sum(1 for i in range(1, 2*m, 2) if ds[i] > 4)
        vals.append((Sh, He-Ho, h, p))
        ok += (He - Ho == -Sh)
    W("He-Ho == -S_half: %d/%d (точное тождество: d_i>4 <=> r_i>=p/2, i чёт <=> r_i кв.)" % (ok, len(rows)))
    # связь S_half с h: группировка по p mod 8 (зависит от (2/p))
    for p8 in (3, 7):
        sub = [v for v in vals if v[3] % 8 == p8]
        xs = [v[1] for v in sub]; ys = [v[2] for v in sub]
        c = sum(x*y for x, y in zip(xs, ys)) / sum(y*y for y in ys)  # S_half = -c*h + noise? берём регрессию He-Ho ~ h
        a, b, res = (0, 0, 0)
        # linfit
        my = sum(ys)/len(ys); mx = sum(xs)/len(xs)
        b = sum((x-mx)*(y-my) for x, y in zip(xs, ys))/sum((x-mx)**2 for x in xs)
        a = my - b*mx
        res = max(abs(y-(a+b*x)) for x, y in zip(xs, ys))
        W("p ≡ %d (mod 8), n=%d: (He-Ho) ~ h: slope=%+.4f int=%+.1f maxres=%d r=%+.4f" %
          (p8, len(sub), b, a, res, pearson(xs, ys)))
        # проверка (2-(2/p)): (2/p) = +1 iff p ≡ ±1 mod 8 → p≡7 mod8: (2/p)=1 → (2-(2/p))=1; p≡3: (2/p)=-1 → 3
        W("   ожидание slope = +(2-(2/p))? p≡7: +1, p≡3: +3  (для -S_half = He-Ho)")
    # --- (2) δ_d = c_d^even - c_d^odd: регрессия на h ---
    W("="*90); W("(2) δ_d = c_d^even - c_d^odd: поиск точной линейной формулы δ_d = a_d*h")
    for d in range(10):
        xs = []; hs = []
        for p, m, h, ds in rows:
            de = sum(1 for i in range(0, 2*m, 2) if ds[i] == d)
            do = sum(1 for i in range(1, 2*m, 2) if ds[i] == d)
            xs.append(de-do); hs.append(h)
        a, b, res = (0, 0, 0)
        my = sum(hs)/len(hs); mx = sum(xs)/len(xs)
        if sum((x-mx)**2 for x in xs) > 0:
            b = sum((x-mx)*(y-my) for x, y in zip(xs, hs))/sum((x-mx)**2 for x in xs)
            a = my - b*mx
            res = max(abs(y-(a+b*x)) for x, y in zip(xs, hs))
        W("  d=%d: slope(δ_d vs h)=%+.5f (как δ_d~slope*h: 1/slope=%s) r=%+.4f maxres=%d" %
          (d, (1/b if b else float('nan')), ("-" if not b else "%.4f" % (1/b)), pearson(xs, hs), res))
    # линейная комбинация с X: X = Σ d·δ_d: проверить
    W("  контроль: Σ_d d·δ_d == X == -11h (по построению)")
    # --- (3) знакопеременные схемы с блоками длины k ---
    W("="*90); W("(3) X_k := Σ_i (-1)^{floor(i/k)} d_i,  k=3,4,6 (6|T только для p≡7 mod12), k=8")
    for k in (3, 4):
        xs = []; hs = []; sub_ok = 0
        for p, m, h, ds in rows:
            T = 2*m
            if T % k != 0:
                # веса с «хвостом»: floor(i/k) до T-1; последний неполный блок игнорируем? берём полные блоки
                pass
            if T % k != 0:
                continue
            v = sum(ds[i] * (1 if (i//k) % 2 == 0 else -1) for i in range(T))
            xs.append(v); hs.append(h); sub_ok += 1
        if xs:
            my = sum(hs)/len(hs); mx = sum(xs)/len(xs)
            vx = sum((x-mx)**2 for x in xs)
            b = sum((x-mx)*(y-my) for x, y in zip(xs, hs))/vx
            a = my - b*mx
            res = max(abs(y-(a+b*x)) for x, y in zip(xs, hs))
            W("  k=%d (полные блоки, n=%d): slope(X_k~h)=%+.5f r=%+.4f maxres=%d" %
              (k, sub_ok, 1/b if b else float('nan'), pearson(xs, hs), res))
    # k=2 это X (-11h). k=8 (T%8==? T≡2 mod4 → T%8 ∈ {2,6}: никогда не делится на 8). k=4 не делится.
    # X_{1/2}: веса + по i<m, - по i>=m (половинный) = S1 - S2
    W("  k=2 (полный X) slope должен быть -1/11: X=-11h")
    xs = []; hs = []
    for p, m, h, ds in rows:
        v = sum(ds[i] for i in range(m)) - sum(ds[i] for i in range(m, 2*m))
        xs.append(v); hs.append(h)
    my = sum(hs)/len(hs); mx = sum(xs)/len(xs)
    b = sum((x-mx)*(y-my) for x, y in zip(xs, hs))/sum((x-mx)**2 for x in xs)
    a = my - b*mx
    res = max(abs(y-(a+b*x)) for x, y in zip(xs, hs))
    W("  половинный разрез (S1-S2): r=%+.4f maxres=%d" % (pearson(xs, hs), res))
    # --- (4) S1 mod 9: множество значений + совпадение с ((B1-B2)/11) mod 9 ---
    W("="*90); W("(4) S1 mod 9 множество; (B1-B2)/11 ≡ S1 (mod 9)?")
    ms = set(); okc = 0
    for p, m, h, ds in rows:
        S1 = sum(ds[:m])
        b1 = b2 = 0
        for i in range(m):
            b1 = (b1*10 + ds[i]) % 99
            b2 = (b2*10 + ds[m+i]) % 99
        ms.add(S1 % 9)
        okc += (((b1 - b2) % 99) // 11 == S1 % 9)
    W("  множество S1 mod 9: %s (всегда ≠ 2,5,8?)" % sorted(ms))
    W("  (B1-B2)/11 ≡ S1 (mod 9): %d/%d" % (okc, len(rows)))
    # --- (5) подтверждение sge == -99h и c4 == c5 ---
    W("="*90); W("(5) контроль точных: sge == -99h (все), c4 == c5 (все)")
    oks = okc4 = 0
    for p, m, h, ds in rows:
        sge = sum(ds[i]*ds[i]*(1 if i % 2 == 0 else -1) for i in range(2*m))
        oks += (sge == -99*h)
        oks2 = ds.count(4) == ds.count(5)
        okc4 += oks2
    W("  sge == -99h: %d/%d ;  c4==c5: %d/%d" % (oks, len(rows), okc4, len(rows)))
    # --- (6) S1 mod 9 vs h mod 9 (есть ли связь) ---
    W("="*90); W("(6) таблица (S1 mod 9, h mod 9)")
    tab = Counter()
    for p, m, h, ds in rows:
        S1 = sum(ds[:m])
        tab[(S1 % 9, h % 9)] += 1
    W("  " + str(sorted(tab.items())))
    W("time %.1f" % (time.time()-t0))
    open("ath/lean/explore2_out.txt", "w").write("\n".join(L))

main()
