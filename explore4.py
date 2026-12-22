#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""explore4.py — большая проверка точных формул H_t (пороговых счётчиков) на p < 300000.
h здесь := -X/11 (X из цифр; калибровка X=-11*h_legendre подтверждена на 973 p<50000),
плюс контроль h_legendre на подвыборке.
Запуск: python3.10 ath/lean/explore4.py  (долго: ~2-4 мин)
"""
import math, time, random
import gmpy2

LIM = 300000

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
    if pow(b, p - 1, p) != 1: return False
    return all(pow(b, (p - 1) // q, p) != 1 for q in prime_factors(p - 1))

def h_legendre(p):
    s = sum(int(gmpy2.jacobi(a, p)) * a for a in range(1, p))
    return -s // p

def main():
    t0 = time.time()
    ps = [p for p in primes_upto(LIM) if p % 4 == 3 and p > 3 and is_full_reptend(p)]
    out = []
    def W(s=""):
        out.append(str(s)); print(s, flush=True)
    W("p < %d, full-reptend p≡3 mod4: %d шт" % (LIM, len(ps)))
    # счётчики
    stats = dict(f7_h5=0, f7_ok=0, f3_h5=0, f3_ok=0, h7ok=0, h9ok=0, h5_3h7=0, n37=0,
                 sge_ok=0, x_check=0, x_bad=0)
    contr = []   # контроль h_legendre (случайная подвыборка 300 шт)
    random.seed(1)
    for idx, p in enumerate(ps):
        T = p - 1; m = T // 2
        r = 1; X = 0; sge = 0
        H5 = H7 = H9 = 0
        # один проход: считаем X, sge, H_t (нужны чёт/нечёт)
        for i in range(T):
            d = (10 * r) // p
            r = (10 * r) % p
            s = 1 if i % 2 == 0 else -1
            X += s * d
            sge += s * d * d
            if d >= 5: H5 += s
            if d >= 7: H7 += s
            if d >= 9: H9 += s
        h = -X // 11
        stats["x_check"] += 1
        if X % 11 != 0:
            stats["x_bad"] += 1
            if stats["x_bad"] < 5: W("X не кратен 11: p=%d X=%d" % (p, X))
        if sge == -99 * h: stats["sge_ok"] += 1
        if p % 8 == 7:
            stats["f7_h5"] += 1
            if H5 == -h: stats["f7_ok"] += 1
        else:  # p ≡ 3 mod 8
            stats["f3_h5"] += 1
            if H5 == -3 * h: stats["f3_ok"] += 1
            stats["n37"] += 1
            if H7 == -h: stats["h7ok"] += 1
            if H9 == -h: stats["h9ok"] += 1
            if H5 == 3 * H7 == 3 * H9: stats["h5_3h7"] += 1
        if idx % 10 == 0:
            contr.append((p, h_legendre(p), h))
    W("калибровка X%%11==0: %d/%d (X%%11!=0: %d)" % (stats["x_check"] - stats["x_bad"], stats["x_check"], stats["x_bad"]))
    W("sge == -99h: %d/%d" % (stats["sge_ok"], stats["x_check"]))
    W("p≡7 (mod 8): H5 == -h : %d/%d" % (stats["f7_ok"], stats["f7_h5"]))
    W("p≡3 (mod 8): H5 == -3h: %d/%d" % (stats["f3_ok"], stats["f3_h5"]))
    W("p≡3 (mod 8): H7 == -h : %d/%d" % (stats["h7ok"], stats["n37"]))
    W("p≡3 (mod 8): H9 == -h : %d/%d" % (stats["h9ok"], stats["n37"]))
    W("p≡3 (mod 8): H5 == 3H7 == 3H9: %d/%d" % (stats["h5_3h7"], stats["n37"]))
    bad = [c for c in contr if c[1] != c[2]]
    W("контроль h_legendre == -X/11 на подвыборке %d шт: расхождений %d" % (len(contr), len(bad)))
    W("time %.1fs" % (time.time() - t0))
    open("ath/lean/explore4_out.txt", "w").write("\n".join(out))

main()
