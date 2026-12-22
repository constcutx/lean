#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
l_anchors.py  (задача G15 / M1)  — ЧИСЛЕННЫЕ ЯКОРЯ L(1,chi) для M3G
=====================================================================
Значения L(1,chi) для характеров порядков 2, 4, 8 (m = 1..3 по 2-адической
классификации p: p ≡ 3 (mod 4) | p ≡ 5 (mod 8) | p ≡ 9 (mod 16)), чтобы M3G
(ряды Фурье + L-функции) имела готовые числа для Lean-формализации.

Конвенции (как в G14 glue_bridge_check.py и G26 g26_m23_check.py):
  • chi строится по НАИМЕНЬШЕМУ первообразному корню g:  chi(g^j) = e^{2πi·j/ord},
    ord = 2 (m=1, символ Лежандра), 4 (m=2, psi4), 8 (m=3, psi8);
  • tau(chi) = Σ_{a=1}^{p−1} chi(a)·e^{+2πi·a/p}   (e^{+}-конвенция, как G14);
  • B_{1,chi} = (1/p)·Σ_{a=1}^{p−1} a·chi(a)  (обобщённое число Бернулли);
  • L(1,chi) = Σ_{n≥1} chi(n)/n  (условная сходимость, тип ℂ).

Якоря: m=1 (p ≡ 3 mod 4, chi = Лежандр, L вещественный = π·h(−p)/√p):
       p = 7, 11, 19, 23, 43  (повторение G14, кратко);
       m=2 (p ≡ 5 mod 8, psi4 порядок 4, НЕЧЁТНЫЙ, L комплексный):
       p = 13, 37, 157   (half-рептенды b=10/3; G10-свидетели X1 = (b+1)·u);
       m=3 (p ≡ 9 mod 16, psi8 порядок 8, НЕЧЁТНЫЙ, L комплексный):
       p = 809 (k4: C4 = ReB = 7, X = 77 = 11·7), 1609 (G26-якорь:
       B_{1,psi8} = −23 −9ζ +25i +3ζ³, ζ = e^{2πi/8}).

L(1,chi) считается 4 НЕЗАВИСИМЫМИ путями:
  (A) дигамма-форма   L = −(1/p)·Σ chi(a)·ψ(a/p)   (ψ — mpmath.digamma;
      на выборке a — кросс-сверка с формулой Гаусса про ψ(a/p));
  (B) котангенс-форма L = (π/(2p))·Σ chi(a)·cot(πa/p)  (отражение ψ; chi нечётный);
  (C) мост Фурье      L = (πi/p)·τ(chi)·conj(B_{1,chi})   (= −(πi/τ(χ̄))·B_{1,χ̄});
  (D) парные частичные суммы (numpy float, грубый контроль ~1e-5).
и сверяются со знаковыми отношениями (каждое = ±1 с 30+ знаками).

Ключевые ТОЧНЫЕ факты, проверяемые для каждого p (со знаками!):
  m=1:  τ = +i·√p, τ² = −p;  B_{1,χ} = −h(−p) ∈ ℤ;
        L·τ = −πi·B_{1,χ}  (каноническая форма G14),  L = π·h(−p)/√p.
  m=2,3 (chi комплексный НЕЧЁТНЫЙ):
        |τ|² = p;  conj(τ(χ)) = χ̄(−1)·τ(χ̄) = −τ(χ̄) (нечётный);
        L(1,χ̄) = −(πi/τ(χ))·B_{1,χ}        (G14-форма «на сопряжённом χ̄»)
        L(1,χ)  = −(πi/τ(χ̄))·B_{1,χ̄}      (G14-форма «на χ»; τ(χ̄) = −conj(τ(χ)))
                = (πi/p)·τ(χ)·conj(B_{1,χ})   (эквивалент: τ(χ)·conj(τ(χ)) = p)
        L(1,χ)·conj(τ(χ)) = πi·conj(B_{1,χ});
        ЛОВУШКА: L(1,χ) = −(πi/τ(χ))·B_{1,χ} НЕВЕРНО для комплексного χ:
        правая часть равна conj(L(1,χ)); отношение к L = L/conj(L) (|·|=1, но ≠ ±1).
  m=2 (psi4 = u + iv, u,v ∈ ℤ):  L = (πi/p)(α+iβ)(u−iv),  τ = α+iβ, т.е.
        Re L = (π/p)(αv − βu),  Im L = (π/p)(αu + βv).
        G10-свидетели: X1 = (b+1)·u, X2 = (b+1)·σ₂·v, σ₂ = ψ₄(2)/i ∈ {±1}
        (проверка по цифрам периода 1/p, 2/p в half-базе b).
  m=3 (psi8): B_{1,psi8} в (1/p)·ℤ[ζ₈]; в базисе {1, ζ, ζ²=i, ζ³}:
        S = Σ a·chi(a) = d0 + d1·ζ + d2·ζ² + d3·ζ³ (d_j ∈ ℤ),
        u = ReB = d0/p + (d1−d3)·√2/(2p),  v = ImB = d2/p + (d1+d3)·√2/(2p).

mpmath dps = 60; целые/Fraction — точные. Автор: res-G15 (M1), 08.09.2026.
Без git-коммитов. .lean не трогаем.
"""
import sys
import time
from fractions import Fraction

import mpmath as mp
import numpy as np

mp.mp.dps = 60

TOL_SIGN = mp.mpf("1e-33")   # отношения «= ±1» с 30+ знаками
TOL_ABS = mp.mpf("1e-31")

OUT = []


def emit(s=""):
    OUT.append(s)
    print(s)


def pstr(x, n=45):
    return mp.nstr(x, n)


# ============================================================ теория чисел ====
def factor_distinct(n):
    fs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        fs.append(n)
    return fs


def primitive_root(p):
    fac = factor_distinct(p - 1)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fac):
            return g
    return None


def order_of(b, p):
    o = p - 1
    for q in factor_distinct(p - 1):
        while o % q == 0 and pow(b, o // q, p) == 1:
            o //= q
    return o


def legendre(a, p):
    if a % p == 0:
        return 0
    r = pow(a % p, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def dlog_table(p, g):
    """cls[a] = e, a ≡ g^e (mod p), 0 <= e < p−1;  cls[0] = −1."""
    dlog = {}
    v = 1
    for e in range(p - 1):
        dlog[v] = e
        v = v * g % p
    assert v == 1 and len(dlog) == p - 1
    cls = [-1] * p
    for a in range(1, p):
        cls[a] = dlog[a]
    return cls


def chi_table(p, g, order):
    """chi[a] ∈ ℂ (mpmath), chi[a] = exp(2πi·(ind_g a mod order)/order); chi[0]=0."""
    cls = dlog_table(p, g)
    val = [mp.expj(2 * mp.pi * e / order) for e in range(order)]
    return [mp.mpc(0) if cls[a] < 0 else val[cls[a] % order] for a in range(p)], cls


# ====================================================== B_{1,chi} — ТОЧНО =====
def b1_m2(p, cls):
    """psi4 порядок 4: B = u + iv, u,v ∈ ℤ (проверяем делимость)."""
    s_re = s_im = 0
    for a in range(1, p):
        e = cls[a] % 4
        if e == 0:
            s_re += a
        elif e == 2:
            s_re -= a
        elif e == 1:
            s_im += a
        else:
            s_im -= a
    assert s_re % p == 0 and s_im % p == 0, f"p={p}: B не в (1/p)ℤ[i]"
    return s_re // p, s_im // p


def b1_m3(p, cls):
    """psi8 порядок 8: S = Σ a·chi(a) = d0 + d1·ζ + d2·ζ² + d3·ζ³ (d_j ∈ ℤ),
    ζ = e^{2πi/8}; B = S/p;  u = ReB, v = ImB (возвращаем точные d_j и дроби)."""
    c = [0] * 8
    for a in range(1, p):
        c[cls[a] % 8] += a
    d0, d1, d2, d3 = c[0] - c[4], c[1] - c[5], c[2] - c[6], c[3] - c[7]
    # u = d0/p + (d1−d3)·√2/(2p);  v = d2/p + (d1+d3)·√2/(2p)
    return (d0, d1, d2, d3), (Fraction(d0, p), Fraction(d1 - d3, 2 * p),
                              Fraction(d2, p), Fraction(d1 + d3, 2 * p))


# ============================================================== пути для L ====
def psi_gauss(a, p):
    """Gauss-теорема о дигамме (кросс-сверка с mpmath.digamma)."""
    m = (p - 1) // 2
    s = mp.mpf(0)
    for n in range(1, m + 1):
        s += mp.cos(2 * mp.pi * n * mp.mpf(a) / p) * mp.log(mp.sin(mp.pi * n / p))
    return (-mp.euler - mp.log(2 * p) - (mp.pi / 2) * mp.cot(mp.pi * mp.mpf(a) / p)
            + 2 * s)


def l_digamma(p, chi, gauss_sample=None):
    """(A) L = −(1/p)·Σ chi(a)·ψ(a/p); ψ — mpmath.digamma (+ выборка по Гауссу)."""
    tot = mp.mpc(0)
    for a in range(1, p):
        tot += chi[a] * mp.digamma(mp.mpf(a) / p)
    if gauss_sample:
        for a in gauss_sample:
            g = psi_gauss(a, p)
            d = mp.digamma(mp.mpf(a) / p)
            assert abs(g - d) < mp.mpf("1e-40"), f"psi_gauss vs digamma p={p} a={a}"
    return -tot / p


def l_cot(p, chi):
    """(B) L = (π/(2p))·Σ chi(a)·cot(πa/p)  (chi нечётный)."""
    s = mp.mpc(0)
    for a in range(1, p):
        s += chi[a] * mp.cot(mp.pi * mp.mpf(a) / p)
    return (mp.pi / (2 * p)) * s


def l_paired_partial(p, chi, K=30000):
    """(D) парные частичные суммы (float): пары a ↔ p−a (chi(p−a) = −chi(a)),
    остаток ≤ 4/(p·K). Независимый грубый контроль."""
    ks = np.arange(K, dtype=np.float64)
    tot = 0.0 + 0.0j
    for a in range(1, (p - 1) // 2 + 1):
        t = float(np.sum(1.0 / (a + ks * p) - 1.0 / ((p - a) + ks * p)))
        c = chi[a]
        tot += (float(c.real) + 1j * float(c.imag)) * t
    return tot


def tau_sum(p, chi):
    """tau(chi) = Σ_{a=1}^{p−1} chi(a)·e^{2πi a/p}  (e^{+}-конвенция)."""
    t = mp.mpc(0)
    for a in range(1, p):
        t += chi[a] * mp.expj(2 * mp.pi * mp.mpf(a) / p)
    return t


# ===================================================== цифровые свидетели ====
def alt_digit_sum(numer, p, T, b):
    """X = Σ_{i=0}^{T−1} d_i·(−1)^i, d_i — цифры периода дроби numer/p в базе b."""
    r = numer
    X = 0
    for i in range(T):
        rn = (r * b) % p
        d = (r * b - rn) // p
        X += d * (-1) ** i
        r = rn
    assert r == numer, f"период {numer}/{p} (b={b}) не замкнулся за T={T}"
    return X


# ================================================================ main =======
def main():
    emit("=" * 110)
    emit("l_anchors.py (G15/M1) — численные якоря L(1,chi): порядки 2, 4, 8")
    emit(f"mpmath dps = {mp.mp.dps};  время старта {time.strftime('%H:%M:%S')}")
    emit("=" * 110)

    # ---------------------------------------------------------- m = 1
    emit("\n" + "#" * 110)
    emit("# m = 1:  p ≡ 3 (mod 4),  chi = (./p) — символ Лежандра (повторение G14)")
    emit("#" * 110)
    emit(f"{'p':>4} {'h(-p)':>6} | {'B1,chi':>6} | {'tau/(i√p)':>10} {'tau²=-p?':>10}"
         f" | {'L/(πh/√p)':>9} | {'L·τ/(−πi·B1)':>14} | L(1,chi) (40 знаков)")
    M1 = {7: 1, 11: 1, 19: 1, 23: 3, 43: 1, 47: 5}
    for p, href in M1.items():
        chi, _ = chi_table(p, primitive_root(p), 2)
        S = sum(a * int(chi[a].real) for a in range(1, p))
        B1 = Fraction(S, p)
        hminus = -S // p
        assert hminus == href
        tau = tau_sum(p, chi)
        Ld = l_digamma(p, chi, gauss_sample=[1, 2, (p - 1) // 2, p - 2])
        Lc = l_cot(p, chi)
        assert abs(Ld - Lc) < mp.mpf("1e-40"), f"m=1 p={p}: digamma vs cot"
        Lpp = l_paired_partial(p, chi)
        assert abs(Lpp - complex(Ld)) < 1e-4, f"m=1 p={p}: partial"
        tgt = mp.pi * href / mp.sqrt(mp.mpf(p))
        assert abs(Ld - tgt) < TOL_ABS
        r_tau = tau / (mp.mpc(0, 1) * mp.sqrt(mp.mpf(p)))
        assert abs(r_tau - 1) < TOL_SIGN
        assert abs(tau * tau + p) < TOL_ABS
        r_can = Ld * tau / (-mp.pi * mp.mpc(0, 1) * B1)     # L·τ = −πi·B1
        assert abs(r_can - 1) < TOL_SIGN
        emit(f"{p:>4} {href:>6} | {str(B1):>6} | {pstr(r_tau, 8):>10} "
             f"{mp.nstr(tau * tau, 8):>10} | {pstr(Ld / tgt, 7):>9} | "
             f"{pstr(r_can, 12):>14} | {pstr(Ld, 40)}")

    # ---------------------------------------------------------- m = 2
    emit("\n" + "#" * 110)
    emit("# m = 2:  p ≡ 5 (mod 8),  psi4 порядок 4 (НЕЧЁТНЫЙ), L комплексный")
    emit("#   якоря p = 13, 37, 157; B1 = u + iv (u,v ∈ ℤ — точные)")
    emit("#" * 110)
    M2 = {13: (-1, -1), 37: (-1, 1), 157: (-1, -3)}     # из half_numerator_wide
    emit(f"{'p':>4} | {'B1 = u+iv':>10} | {'ord_10':>6} {'ord_3':>6} | "
         f"{'τ/√p':>24} | {'|τ|²=p':>8} | Re L, Im L (45 знаков)")
    for p, (u0, v0) in M2.items():
        assert p % 8 == 5 and legendre(-1, p) == 1
        g = primitive_root(p)
        chi, cls = chi_table(p, g, 4)
        u, v = b1_m2(p, cls)
        assert (u, v) == (u0, v0), f"p={p}: B1={u}+{v}i != ожидаемому {u0}+{v0}i"
        B1 = mp.mpc(u, v)
        # (2/p) = −1 ⟹ cls[2] нечётный; sigma2 = psi4(2)/i = ±1
        assert cls[2] % 2 == 1
        sig2 = 1 if cls[2] % 4 == 1 else -1
        tau = tau_sum(p, chi)
        assert abs(tau * mp.conj(tau) - p) < TOL_ABS
        # --- четыре пути ---
        Ld = l_digamma(p, chi, gauss_sample=[1, 3, 7, p - 4])
        Lc = l_cot(p, chi)
        assert abs(Ld - Lc) < mp.mpf("1e-40"), f"m=2 p={p}: digamma vs cot"
        # (C) мост: L = (πi/p)·τ·conj(B1)
        L_B = (mp.pi * mp.mpc(0, 1) / p) * tau * mp.conj(B1)
        assert abs(Ld - L_B) < mp.mpf("1e-35"), f"m=2 p={p}: мост не сошёлся"
        Lpp = l_paired_partial(p, chi)
        assert abs(Lpp - complex(Ld)) < 1e-4, f"m=2 p={p}: partial"
        # --- знаковые отношения ---
        # (E1) L = (πi/p)·τ·conj(B1)          -> +1
        r1 = Ld / L_B
        # (E2) conj(L) = −(πi/τ)·B1           -> +1  (каноническая форма G14, χ̄)
        r2 = mp.conj(Ld) / (-(mp.pi * mp.mpc(0, 1) / tau) * B1)
        # (E3) L·conj(τ) = πi·conj(B1)        -> +1
        r3 = Ld * mp.conj(tau) / (mp.pi * mp.mpc(0, 1) * mp.conj(B1))
        # (E4) «наивное» L = −(πi/τ)·B1: отношение = L/conj(L) — НЕ ±1 (демонстрация)
        r4 = Ld / (-(mp.pi * mp.mpc(0, 1) / tau) * B1)
        # (E5) форма с χ̄ в дигамме: −(1/p)Σχ̄(a)ψ(a/p) = conj(L(1,χ)) = L(1,χ̄)
        totb = mp.mpc(0)
        for a in range(1, p):
            totb += mp.conj(chi[a]) * mp.digamma(mp.mpf(a) / p)
        Lbar_d = -totb / p
        assert abs(Lbar_d - mp.conj(Ld)) < mp.mpf("1e-40")
        for nm, r in (("E1", r1), ("E2", r2), ("E3", r3)):
            assert abs(r - 1) < TOL_SIGN, f"m=2 p={p}: {nm} != +1 ({pstr(r, 20)})"
        assert abs(abs(r4) - 1) < TOL_SIGN and abs(r4 - 1) > mp.mpf("1e-3")
        # --- цифровые свидетели G10 (half-базы) ---
        wlines = []
        for b in (10, 3):
            if order_of(b, p) == (p - 1) // 2:
                T = (p - 1) // 2
                X1 = alt_digit_sum(1, p, T, b)
                X2 = alt_digit_sum(2, p, T, b)
                assert X1 == (b + 1) * u, f"p={p} b={b}: X1 != (b+1)u"
                assert X2 == (b + 1) * sig2 * v, f"p={p} b={b}: X2 != (b+1)σ₂v"
                wlines.append(f"b={b}: X1={X1}={(b+1)}·u ✓ X2={X2}={(b+1)}·σ₂·v ✓")
        # --- печать ---
        tau_ov = tau / mp.sqrt(mp.mpf(p))
        emit(f"{p:>4} | {u:+d}{v:+d}i (u,v∈ℤ) | {order_of(10, p):>6} "
             f"{order_of(3, p):>6} | {pstr(tau_ov, 22):>24} | "
             f"{mp.nstr(tau * mp.conj(tau), 7):>8} | {pstr(Ld.real, 45)}, {pstr(Ld.imag, 45)}")
        emit(f"      g={g}, σ₂=ψ₄(2)/i={sig2:+d};  |τ|²=p ✓;  "
             f"E1/E2/E3 = +1 ✓, E4(наивное)=L/conj(L)={pstr(r4, 16)} (≠±1 — демонстрация)")
        emit(f"      L_B-мост: L−(πi/p)τconj(B1) = {pstr(abs(Ld - L_B), 5)}  (<1e-35);  "
             f"L_digamma−L_cot = {pstr(abs(Ld - Lc), 5)};  |L−L_partial| < 1e-4 ✓")
        emit(f"      G10-свидетели (u={u}): " + "; ".join(wlines))
        emit(f"      Re L = (π/p)(αv−βu) = {pstr((mp.pi / p) * (tau.real * v - tau.imag * u), 40)}")
        emit(f"      Im L = (π/p)(αu+βv) = {pstr((mp.pi / p) * (tau.real * u + tau.imag * v), 40)}")
        # tau^2 = J·tau(χ2):  J(psi4,psi4) = Σ psi4(a)psi4(1−a) ∈ ℤ[i]
        J = mp.mpc(0)
        for a in range(1, p):
            J += chi[a] * chi[(1 - a) % p]
        t2_ov = tau * tau / (J * mp.sqrt(mp.mpf(p)))
        assert abs(t2_ov - 1) < mp.mpf("1e-33"), f"p={p}: tau² != J·√p"
        emit(f"      τ² = J(ψ₄,ψ₄)·√p:  J = {pstr(J, 30)} (∈ ℤ[i]), "
             f"τ²/√p = {pstr(tau * tau / mp.sqrt(mp.mpf(p)), 30)}")

    # ---------------------------------------------------------- m = 3
    emit("\n" + "#" * 110)
    emit("# m = 3:  p ≡ 9 (mod 16),  psi8 порядок 8 (НЕЧЁТНЫЙ), L комплексный")
    emit("#   якоря: p = 809 (k4: ReB=7, X=77=11·7), 1609 (G26: B=−23−9ζ+25i+3ζ³)")
    emit("#" * 110)
    M3 = {809: (7, None, None), 1609: (-23 - 6, 25 - 3, None)}  # (u, v, d-якорь)
    for p in (809, 1609):
        assert p % 16 == 9
        g = primitive_root(p)
        chi, cls = chi_table(p, g, 8)
        (d0, d1, d2, d3), (ud0, ud1, ud2, ud3) = b1_m3(p, cls)
        # u = d0/p + (d1−d3)√2/(2p), v = d2/p + (d1+d3)√2/(2p)
        B1 = mp.mpc(Fraction(d0, p) + Fraction(d1 - d3, 2 * p) * mp.sqrt(mp.mpf(2)),
                    Fraction(d2, p) + Fraction(d1 + d3, 2 * p) * mp.sqrt(mp.mpf(2)))
        # точные якоря
        if p == 1609:  # G26: B = −23 −9ζ +25·ζ² +3·ζ³  (ζ⁴ = −1)
            assert (d0, d1, d2, d3) == (-23 * p, -9 * p, 25 * p, 3 * p), \
                f"p=1609: d={d0},{d1},{d2},{d3}"
        if p == 809:   # k4: ReB₁,ψ₈ = ReB₁,ψ₈³ = 7  (√2-часть = 0)
            assert d0 == 7 * p and d1 == d3, f"p=809: ReB != 7? d0={d0} d1-d3={d1-d3}"
            u_exp, v_exp = 7, Fraction(d2, p)
        tau = tau_sum(p, chi)
        assert abs(tau * mp.conj(tau) - p) < TOL_ABS
        Ld = l_digamma(p, chi, gauss_sample=[1, 2, 5, 11, p - 3])
        Lc = l_cot(p, chi)
        assert abs(Ld - Lc) < mp.mpf("1e-40")
        L_B = (mp.pi * mp.mpc(0, 1) / p) * tau * mp.conj(B1)
        assert abs(Ld - L_B) < mp.mpf("1e-35"), f"m=3 p={p}: мост не сошёлся"
        Lpp = l_paired_partial(p, chi)
        assert abs(Lpp - complex(Ld)) < 1e-4
        r2 = mp.conj(Ld) / (-(mp.pi * mp.mpc(0, 1) / tau) * B1)
        r3 = Ld * mp.conj(tau) / (mp.pi * mp.mpc(0, 1) * mp.conj(B1))
        assert abs(r2 - 1) < TOL_SIGN and abs(r3 - 1) < TOL_SIGN
        # psi8^2 = psi4 (чётный, порядок 4): τ(psi8)² = J(psi8,psi8)·τ(psi4)
        chi4 = [chi[a] * chi[a] for a in range(p)]
        tau4 = tau_sum(p, chi4)
        J = mp.mpc(0)
        for a in range(1, p):
            J += chi[a] * chi[(1 - a) % p]
        t2_ok = tau * tau / (J * tau4)
        assert abs(t2_ok - 1) < mp.mpf("1e-33")
        emit(f"p = {p}   (p mod 16 = {p % 16}, g = {g}, ord_10 = {order_of(10, p)}, "
             f"ord_3 = {order_of(3, p)})")
        emit(f"  S = Σ a·ψ₈(a) = d0 + d1·ζ + d2·ζ² + d3·ζ³,  ζ = e^{{2πi/8}}:")
        emit(f"    d = ({d0}, {d1}, {d2}, {d3})   (∈ ℤ⁴)")
        emit(f"  B₁,ψ₈ = S/p:  u = ReB = {ud0} + {ud1}·√2  (= {pstr(B1.real, 45)})")
        emit(f"                v = ImB = {ud2} + {ud3}·√2  (= {pstr(B1.imag, 45)})")
        emit(f"  τ/√p = {pstr(tau / mp.sqrt(mp.mpf(p)), 40)}   (|τ|² = p ✓)")
        emit(f"  L(1,ψ₈) [дигамма] = {pstr(Ld.real, 50)} {pstr(Ld.imag, 50)}i")
        emit(f"  L(1,ψ₈) [котангенс] = {pstr(Lc.real, 50)} {pstr(Lc.imag, 50)}i")
        emit(f"  |L_d − L_c| = {pstr(abs(Ld - Lc), 5)}, |L_d − L_B-мост| = "
             f"{pstr(abs(Ld - L_B), 5)}, |L_d − L_partial| < 1e-4 ✓")
        emit(f"  отношения: conj(L)/(−(πi/τ)B1) = {pstr(r2, 18)}, "
             f"L·conj(τ)/(πi·conj(B1)) = {pstr(r3, 18)}  (оба = +1 ✓)")
        emit(f"  τ² = J(ψ₈,ψ₈)·τ(ψ₄) ✓ (J = {pstr(J, 25)});  τ(ψ₄=ψ₈²) = {pstr(tau4, 30)}")

    # ---------------------------------------------------------- формулы-итог
    emit("\n" + "=" * 110)
    emit("ИТОГ: точные формулы со знаками (проверены числами, 40–60 знаков)")
    emit("=" * 110)
    emit("Конвенции: ζ_a = e^{2πi·a/p};  τ(χ) = Σχ(a)ζ_a  (e^{+});")
    emit("           B_{1,χ} = (1/p)·Σ_{a=1}^{p−1} a·χ(a);  L(1,χ) = Σχ(n)/n.")
    emit("Характер НЕЧЁТНЫЙ (χ(−1) = −1): m=1 (p≡3(4)), m=2 (p≡5(8)), m=3 (p≡9(16)).")
    emit("")
    emit("(1) L(1,χ) = −(1/p)·Σ_{a=1}^{p−1} χ(a)·ψ(a/p)          [дигамма-телескоп,")
    emit("    сопряжения НЕТ; форма с χ̄ даёт L(1,χ̄) = conj L(1,χ)]")
    emit("(2) L(1,χ) = (π/(2p))·Σ_{a=1}^{p−1} χ(a)·cot(πa/p)     [отражение ψ]")
    emit("(3) МОСТ (обобщение G14 на порядки 4, 8 — знаки!):")
    emit("    m=1 (χ вещественный, χ̄ = χ):  L(1,χ)·τ = −πi·B_{1,χ}  [G14];  L = π·h(−p)/√p")
    emit("    m=2,3 (χ комплексный НЕЧЁТНЫЙ),  conj(τ(χ)) = −τ(χ̄):")
    emit("      L(1,χ̄) = −(πi/τ(χ))·B_{1,χ}          (G14-форма на сопряжённом χ̄)")
    emit("      L(1,χ) = −(πi/τ(χ̄))·B_{1,χ̄} = (πi/p)·τ(χ)·conj(B_{1,χ})   (эквиваленты)")
    emit("      L(1,χ)·conj(τ(χ)) = πi·conj(B_{1,χ})")
    emit("      ЛОВУШКА: L(1,χ) = −(πi/τ(χ))·B_{1,χ} НЕВЕРНО: правая часть = conj(L(1,χ)),")
    emit("      отношение = L/conj(L): |·| = 1, но ≠ ±1 (проверка E4)")
    emit("(4) |τ(χ)|² = p;  τ(χ)τ(χ̄) = χ(−1)·p = −p (нечётный);  τ(χ)² = J(χ,χ)·τ(χ²).")
    emit("(5) m=2: B₁,ψ₄ = u + iv ∈ ℤ[i];  τ = α + iβ ⟹")
    emit("      Re L = (π/p)(αv − βu),   Im L = (π/p)(αu + βv);")
    emit("      G10: X1 = (b+1)·u, X2 = (b+1)·σ₂·v (σ₂ = ψ₄(2)/i), u²+v² = 2m чётно.")
    emit("(6) m=3: S = Σa·ψ₈(a) = d0+d1ζ+d2ζ²+d3ζ³ (ζ = e^{2πi/8}, d_j ∈ ℤ);")
    emit("      u = d0/p + (d1−d3)√2/(2p),  v = d2/p + (d1+d3)√2/(2p).")
    emit("=" * 110)
    emit("ВСЕ ПРОВЕРКИ ПРОЙДЕНЫ.")

    text = "\n".join(OUT) + "\n"
    with open("ath/lean/l_anchors_out.txt", "w") as f:
        f.write(text)


if __name__ == "__main__":
    main()
