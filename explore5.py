#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""explore5.py — ВЫЧЕТНАЯ версия интервальных формул.
H_t(p) := Σ_{a ≥ t·p/10} (a/p)  =  -(Σ_{a < t·p/10} (a/p)),  t = 5..9.
Для ВСЕХ простых p ≡ 3 (mod 4) (не только full-reptend!) проверяем, принимает ли
H_t значение, кратное h(-p), и какое именно — по классам p mod 40 / mod 8.
Запуск: python3.10 ath/lean/explore5.py
"""
import math, time
from collections import Counter
import gmpy2

LIM = 100000

def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:n + 1:i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if sieve[i]]

def main():
    t0 = time.time()
    ps = [p for p in primes_upto(LIM) if p % 4 == 3 and p > 3]
    out = []
    def W(s=""):
        out.append(str(s)); print(s, flush=True)
    W("p ≡ 3 (mod 4), все простые p < %d: %d шт" % (LIM, len(ps)))
    # распределение H_t/h по классам p mod 40
    dist = Counter()
    ratios = {}
    for p in ps:
        p40 = p % 40
        if p40 not in (11, 19, 3, 7):
            continue
        # h и накопленные суммы символов одним проходом
        acc = 0
        s_full = 0
        lo = [0] * 10
        idx = 1
        for a in range(1, p):
            j = int(gmpy2.jacobi(a, p))
            acc += j
            s_full += j * a
            while idx <= 9 and a == (idx * p) // 10:
                lo[idx] = acc
                idx += 1
        h = -s_full // p
        if h == 0:
            continue
        for t in (5, 6, 7, 8, 9):
            Ht = -lo[t]                     # граница tp/10 нецелая (10 ∤ p)
            if Ht % h == 0:
                r = Ht // h
                ratios.setdefault((p40, t), Counter()).update([r])
            else:
                ratios.setdefault((p40, t), Counter()).update(["frac"])
    for (p40, t), c in sorted(ratios.items()):
        W("  p ≡ %2d (mod 40), t=%d: H_t/h распределение: %s" % (p40, t, dict(c)))
    W("time %.1fs" % (time.time() - t0))
    open("ath/lean/explore5_out.txt", "w").write("\n".join(out))

main()
