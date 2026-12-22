#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
k234_debug.py — кросс-проверка целочисленных редукций DFT-3 на малом диапазоне.
Три НЕЗАВИСИМЫХ способа вычислить/предсказать X_{T/2} для k-го рептенда:
  (1) Xd — прямой счёт по цифрам d_i = ⌊b·r_i/p⌋ (медленный, эталон);
  (2) Xf — счёт по остаткам: X = (b+1)·S_r/p (быстрый, из k234_wide.s_alt);
  (3) Pf — «общая формула» DFT-3 с комплексными B₁,ψ^m через cmath
      (X = (1/k)·Σ_j B_{1+2j}(b − ψ(b)^{1+2j}), ψ(g)=ζ_{2k}) — независимо от
      целочисленных редукций;
  (4) Pi — целочисленные редукции k234_wide (h(−p), классы S_{m,e}).
Проверяем: Xd == Xf,  Xd == Pf (float, допуск 1e-5),  Pi == Pf (редукции верны).
Запуск: python3.10 k234_debug.py [LIM=3000] [B_LO=2] [B_HI=30]
"""
import sys, math, cmath

sys.path.insert(0, '.')
import k234_wide as W   # noqa: E402


def x_digits(b, p, T):
    """X по цифрам периода (эталон)."""
    r = 1
    s = 0
    sign = 1
    for i in range(T):
        s += sign * ((b * r) // p)
        r = (r * b) % p
        sign = -sign
    return s


def B_float(p, g, order, m):
    """B₁,ψ^m = (1/p)·Σ_{a} ζ^{m·log_g a}·a, ζ = e^{2πi/order}."""
    S = [0] * order
    r = 1
    for e in range(p - 1):
        S[e % order] += r
        r = (r * g) % p
    om = cmath.exp(2j * math.pi / order)
    return sum(S[e] * om ** (m * e) for e in range(order)) / p


def general_pred_float(p, b, k):
    """Общая формула DFT-3 (float)."""
    p1 = p - 1
    fac = W.distinct_factors(p1)
    g = W.prim_root(p, p1, fac)
    order = 2 * k
    om = cmath.exp(2j * math.pi / order)
    a = None
    r = 1
    for e in range(p1):
        if r == b % p:
            a = e
            break
        r = (r * g) % p
    psi_b = om ** a
    tot = 0j
    for j in range(k):
        m = (1 + 2 * j) % order
        tot += B_float(p, g, order, m) * (b - psi_b ** m)
    return tot.real / k


def pred_int(p, b, k, h_cache, S_cache):
    """Целочисленные редукции (как в k234_wide.run) для сравнения с float."""
    p1 = p - 1
    if k in (1, 3):
        h = h_cache.get(p)
        if h is None:
            h = W.h_neg_p(p)
            h_cache[p] = h
    fac = W.distinct_factors(p1)
    if k in (2, 3, 4):
        if p not in S_cache:
            mods = {4: None, 6: None, 8: None}
            S_cache[p] = W.class_sums_multi(p, W.prim_root(p, p1, fac), {4, 6, 8})
    if k == 1:
        return -(b + 1) * h
    if k == 2:
        S4 = S_cache[p][4]
        return (b + 1) * (S4[0] - S4[2]) // p
    if k == 3:
        S6 = S_cache[p][6]
        W6 = 2 * S6[0] + S6[1] - S6[2] - 2 * S6[3] - S6[4] + S6[5]
        return (b + 1) * (W6 - h * p) // (3 * p)
    S8 = S_cache[p][8]
    return (b + 1) * (S8[0] - S8[4]) // p


def main():
    LIM = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    BL = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    BH = int(sys.argv[3]) if len(sys.argv) > 3 else 30
    bases = list(range(BL, BH + 1))
    bs = W.sieve(LIM)
    n_fast = bad_fast = 0       # Xd vs Xf
    n_fl = bad_fl = 0           # Xd vs float-формула
    n_int = bad_int = 0         # Pi vs Pf
    n_tel = bad_tel = 0         # телескоп: Xd == 0 при T ≡ 0 mod 4
    h_cache, S_cache = {}, {}
    for p in range(7, LIM + 1):
        if not bs[p]:
            continue
        p1 = p - 1
        fac = W.distinct_factors(p1)
        for b in bases:
            if b % p == 0:
                continue
            T = W.ord_mod(b, p, p1, fac)
            if T & 1:
                continue
            if T % 4 == 0:
                n_tel += 1
                if x_digits(b, p, T) != 0:
                    bad_tel += 1
                    print(f"TEL-FAIL p={p} b={b} T={T}")
                continue
            k = p1 // T
            if k > 4:
                continue
            Xd = x_digits(b, p, T)
            Sr = W.s_alt(b, p, T)
            Xf = (b + 1) * Sr // p
            n_fast += 1
            if Xd != Xf:
                bad_fast += 1
                print(f"FAST-FAIL p={p} b={b} T={T} k={k}: Xd={Xd} Xf={Xf} Sr={Sr}")
            n_fl += 1
            Pf = general_pred_float(p, b, k)
            if abs(Xd - Pf) > 1e-5:
                bad_fl += 1
                print(f"FLOAT-FAIL p={p} b={b} T={T} k={k}: X={Xd} Pf={Pf:.8f}")
            n_int += 1
            Pi = pred_int(p, b, k, h_cache, S_cache)
            if abs(Pi - Pf) > 1e-5:
                bad_int += 1
                print(f"INT-FAIL p={p} b={b} k={k}: Pi={Pi} Pf={Pf:.8f}")
    print(f"X остатки vs цифры:        {n_fast - bad_fast}/{n_fast}")
    print(f"X vs float-общая формула:  {n_fl - bad_fl}/{n_fl}")
    print(f"int-редукции vs float:     {n_int - bad_int}/{n_int}")
    print(f"телескоп T≡0 mod4: X=0:    {n_tel - bad_tel}/{n_tel}")


if __name__ == "__main__":
    main()
