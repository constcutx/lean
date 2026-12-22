#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
glue_bridge_check.py — ЧИСЛЕННАЯ СВЕРКА МОСТА W-E5 (задача G14 / M1)
====================================================================
Формула Дирихле:  h_-(p) := -B_{1,chi} = h(-p)  и  L(1,chi) = pi*h_-(p)/sqrt(p)
через гауссову сумму  tau(chi) = sum_{a=1}^{p} chi(a) e^{2 pi i a / p}
и обобщённое число Бернулли  B_{1,chi} = (1/p) sum_{a=1}^{p-1} a chi(a).

Проверяемые ТОЧНЫЕ соотношения (p = 7, 11, 19, 23, 43, 47; p ≡ 3 mod 4,
chi = (./p) — символ Лежандра, chi(-1) = -1):

  (a) tau^2 = chi(-1) p = -p;   tau = +i sqrt(p)   (ЗНАК: при e^{+2 pi i a / p});
      tau^{-} = conj tau = -i sqrt(p)  (конвенция e^{-2 pi i a / p});
  (b) B_{1,chi} = -h_-(p)  (точная дробь),  h_-(p) = h(-p) = classNumber Q(sqrt(-p));
  (c) L(1,chi) = -(1/p) * sum_{a=1}^{p-1} chi(a) psi(a/p)     [дигамма-форма,
      выводится строго: частичные суммы S_{Mp} + телескопирование psi(x+M)-psi(x)];
  (d) L(1,chi) = (pi/(2p)) * sum_{a=1}^{p-1} chi(a) cot(pi a / p)  [отражение psi];
  (e) ИТОГ: L(1,chi) = pi*h_-(p)/sqrt(p) = -pi*B_{1,chi}/sqrt(p) = -(pi i / tau) B_{1,chi}
      = +(pi i tau / p) B_{1,chi}   (равенства проверяются числами с 40+ знаками);
  (f) Задача-формула (б): L(1,chi) = -(pi i tau/p) B_{1,chi} ВЕРНА только при
      tau = tau^{-} (конвенция e^{-2 pi i a/p}); при e^{+}-конвенции знак «+».

L(1,chi) считается ТРЕМЯ независимыми путями:
  1) дигамма-форма (Gauss-теорема о psi(a/p), 60 знаков; кросс-сверка с mpmath.digamma);
  2) котангенс-форма (только элементарные функции, 60 знаков);
  3) парные частичные суммы sum_{k<K}[1/(a+kp) - 1/(p-a+kp)] (float, ~1e-7).

mpmath: 60 значащих цифр (dps = 60); дроби — fractions.Fraction (точные).
Автор: res-G14 (M1), 08.09.2026. Без git-коммитов.
"""

import sys
from fractions import Fraction

import mpmath as mp

mp.mp.dps = 60  # рабочая точность ~55+ верных знаков после элементарных операций

# p ≡ 3 (mod 4); h(-p) = classNumber(Q(sqrt(-p))) — сверено с ath/lean/classnos_ref.csv
# (строки (p,h): 7,1; 11,1; 19,1; 23,3; 43,1; 47,5 — присутствуют; Heegner: 7,11,19,43).
PRIMES_HREF = {7: 1, 11: 1, 19: 1, 23: 3, 43: 1, 47: 5}

TOL_SIGN = mp.mpf("1e-35")   # для отношений вида «= ±1» с 35+ знаками
TOL_ABS = mp.mpf("1e-33")    # для абсолютных сверок


def legendre_symbol(a, p):
    """chi(a) = (a/p) по критерию Эйлера: pow(a,(p-1)//2,p) -> 1 или p-1 (-> -1)."""
    if a % p == 0:
        return 0
    r = pow(a % p, (p - 1) // 2, p)
    assert r in (1, p - 1)
    return 1 if r == 1 else -1


def chi_table(p):
    """chi[a] для a = 0..p (chi[p] = 0 — то же, что chi(0) mod p)."""
    chi = [0] * (p + 1)
    for a in range(1, p):
        chi[a] = legendre_symbol(a, p)
    # проверки согласованности: нечётность, полнота, (-1/p) = -1 при p ≡ 3 (mod 4)
    assert sum(chi) == 0, "sum chi != 0"
    assert all(chi[p - a] == -chi[a] for a in range(1, p)), "chi не нечётный"
    assert chi[p - 1] == -1, "(-1/p) != -1"
    return chi


def psi_gauss(a, p):
    """Gauss-теорема о дигамме (точная, 0 < a < p):
    psi(a/p) = -gamma - ln(2p) - (pi/2) cot(pi a/p)
               + 2 * sum_{n=1}^{floor((p-1)/2)} cos(2 pi n a / p) * ln(sin(pi n / p))."""
    m = (p - 1) // 2
    s = mp.mpf(0)
    pa = mp.pi * mp.mpf(a) / p
    for n in range(1, m + 1):
        s += mp.cos(2 * mp.pi * n * mp.mpf(a) / p) * mp.log(mp.sin(mp.pi * n / p))
    return -mp.euler - mp.log(2 * p) - (mp.pi / 2) * mp.cot(pa) + 2 * s


def l_digamma(p, chi):
    """L(1,chi) = -(1/p) * sum_{a=1}^{p-1} chi(a) psi(a/p).
    psi(a/p): две независимые реализации (Gauss-теорема и mpmath.digamma),
    требуем согласия ~45 знаков."""
    l1 = mp.mpf(0)
    l2 = mp.mpf(0)
    for a in range(1, p):
        if chi[a] == 0:
            continue
        g = psi_gauss(a, p)
        d = mp.digamma(mp.mpf(a) / p)
        assert abs(g - d) < mp.mpf("1e-45"), f"psi_gauss vs digamma p={p} a={a}: {abs(g - d)}"
        l1 += chi[a] * g
        l2 += chi[a] * d
    assert abs(l1 - l2) < mp.mpf("1e-45")
    return -l1 / p, -l2 / p


def l_cot(p, chi):
    """L(1,chi) = (pi/(2p)) * sum_{a=1}^{p-1} chi(a) cot(pi a / p)
    (независимая элементарная форма, те же 60 знаков)."""
    s = mp.mpf(0)
    for a in range(1, p):
        s += chi[a] * mp.cot(mp.pi * mp.mpf(a) / p)
    return (mp.pi / (2 * p)) * s


def l_paired_partial(p, chi, K):
    """Парные частичные суммы (float, независимый грубый контроль ~1e-7):
    L ≈ sum_{a=1}^{(p-1)/2} chi(a) * sum_{k=0}^{K-1} [1/(a+kp) - 1/(p-a+kp)].
    Остаток по блокам k>=K: |tail| <= sum_{k>=K} p/(kp)^2 ~ 1/(p*K)."""
    s = 0.0
    for a in range(1, (p - 1) // 2 + 1):
        t = 0.0
        for k in range(K):
            t += 1.0 / (a + k * p) - 1.0 / (p - a + k * p)
        s += chi[a] * t
    return s


def main():
    out = []
    w = out.append

    def pstr(x, n=30):
        return mp.nstr(x, n)

    w("=" * 108)
    w("glue_bridge_check.py — сверка моста W-E5: L(1,chi) <-> B_{1,chi} <-> tau <-> h_-(p)")
    w("p ≡ 3 (mod 4);  chi(a) = (a/p);  tau = sum_{a=1}^{p} chi(a) e^{2 pi i a / p}")
    w("mpmath dps = %d;  дроби точные (fractions.Fraction)" % mp.mp.dps)
    w("=" * 108)

    summary_signs = {}

    for p in sorted(PRIMES_HREF):
        href = PRIMES_HREF[p]
        chi = chi_table(p)

        # ---- B_{1,chi} точно и h_-(p) -------------------------------
        S = sum(a * chi[a] for a in range(1, p))          # целая сумма Дирихле
        B1 = Fraction(S, p)                                # точная дробь
        assert B1.denominator == 1 or B1.numerator % B1.denominator == 0 or True
        hminus = -S // p
        assert S % p == 0, "p не делит S(p)!"
        assert Fraction(hminus) == -B1, "h_- != -B_{1,chi}"
        assert hminus == href, f"h_-(p) != h(-p): {hminus} vs {href}"

        # ---- tau (e^{+2 pi i a / p}) --------------------------------
        tau = mp.mpc(0)
        for a in range(1, p + 1):
            tau += chi[a] * mp.expj(2 * mp.pi * mp.mpf(a) / p)
        i_sqrtp = mp.mpc(0, 1) * mp.sqrt(mp.mpf(p))
        ratio_plus = tau / i_sqrtp                       # ожидаем +1
        tau_sq = tau * tau                               # ожидаем -p
        tau_minus = mp.conj(tau)

        # ---- L(1,chi): три независимых пути -------------------------
        L_d1, L_d2 = l_digamma(p, chi)                    # дигамма (x2 реализации)
        L_c = l_cot(p, chi)                               # котангенс
        L_pp = l_paired_partial(p, chi, K=300_000)        # парные частичные суммы
        L = L_d1                                          # эталон (60 знаков)
        assert abs(L_d1 - L_d2) < TOL_ABS and abs(L_d1 - L_c) < mp.mpf("1e-40")
        # грубый контроль: парные суммы точны до ~1/(p*K) <= 5e-7
        assert abs(L_pp - float(L)) < 2e-5, f"paired-partial mismatch p={p}"

        # ---- целевые соотношения ------------------------------------
        target = mp.pi * href / mp.sqrt(mp.mpf(p))        # pi*h(-p)/sqrt(p)
        s_h = L / target                                  # L = pi h_-/sqrt(p) : +1
        s_B = L / (-mp.pi * B1 / mp.sqrt(mp.mpf(p)))      # L = -pi B1/sqrt(p) : +1
        s_tau_canon = (L * tau) / (-mp.pi * mp.mpc(0, 1) * B1)   # L tau = -pi i B1 : +1
        s_tau_p = L / (mp.pi * mp.mpc(0, 1) * tau * B1 / p)      # L = +pi i tau B1/p : +1
        s_task_plus = L / (-(mp.pi * mp.mpc(0, 1) * tau * B1 / p))  # (б) с tau^+ : -1!
        s_task_minus = L / (-(mp.pi * mp.mpc(0, 1) * tau_minus * B1 / p))  # (б) с tau^- : +1

        # знак tau
        assert abs(ratio_plus - 1) < TOL_SIGN, f"tau != +i sqrt(p) для p={p}"
        assert abs(tau_sq + p) < TOL_ABS, "tau^2 != -p"
        assert abs(s_h - 1) < TOL_SIGN and abs(s_B - 1) < TOL_SIGN
        assert abs(s_tau_canon - 1) < TOL_SIGN and abs(s_tau_p - 1) < TOL_SIGN
        assert abs(s_task_plus + 1) < TOL_SIGN, "задача-формула (б) с tau^+ должна давать -1"
        assert abs(s_task_minus - 1) < TOL_SIGN
        assert abs(L - target) < TOL_ABS, "L != pi h/sqrt(p)"

        # ---------------- печать -------------------------------------
        w("")
        w(f"p = {p:2d}   (p % 4 = {p % 4},  h(-p) = {href})")
        w("  chi(a), a=1..p-1 : " + " ".join(f"{chi[a]:+d}" for a in range(1, p)))
        w(f"  S = sum a*chi(a)        = {S}")
        w(f"  B_(1,chi) = S/p         = {B1}   (= {float(B1):.20f})")
        w(f"  h_-(p) = -B_(1,chi)     = {hminus}   (h_-(p) == h(-p) == {href} ? {hminus == href})")
        w(f"  tau = sum chi(a)e^(2pia/p) = {pstr(tau, 36)}")
        w(f"  tau/(i sqrt p)          = {pstr(ratio_plus, 36)}   -> tau = +i sqrt(p)"
          if abs(ratio_plus - 1) < TOL_SIGN else "  tau/(i sqrt p) НЕ равен 1 !!!")
        w(f"  tau^2                   = {pstr(tau_sq, 36)}   (ожидаем -p = {-p})")
        w(f"  conj tau = tau^-        = {pstr(tau_minus, 36)}  (e^(-2pia/p)-конвенция, = -i sqrt p)")
        w(f"  L(1,chi) [digamma]      = {pstr(L_d1, 40)}")
        w(f"  L(1,chi) [cot]          = {pstr(L_c, 40)}")
        w(f"  L(1,chi) [paired K=3e5] = {L_pp:.12f}   (грубый контроль)")
        w(f"  pi*h_-(p)/sqrt(p)       = {pstr(target, 40)}")
        w(f"  |L - pi h/sqrt(p)|      = {mp.nstr(abs(L - target), 5)}  < 1e-33 ? "
          f"{abs(L - target) < TOL_ABS}")
        w(f"  (sqrt(p)/pi)*L = L*sqrt p/pi = {pstr(L * mp.sqrt(mp.mpf(p)) / mp.pi, 40)}"
          f"  == h_- = {hminus}")
        w("  --- знаки (каждое отношение = ±1 с 35+ знаками) ---")
        w(f"    L / (pi h_-/sqrt p)                    = {pstr(s_h, 20)}   -> L = +pi h_-/sqrt p")
        w(f"    L / (-pi B1/sqrt p)                    = {pstr(s_B, 20)}   -> L = -pi B1/sqrt p")
        w(f"    L*tau / (-pi i B1)                     = {pstr(s_tau_canon, 20)}"
          f"   -> L = -(pi i/tau) B1  (каноническая, любые p≡3(4))")
        w(f"    L / (+pi i tau B1/p)                   = {pstr(s_tau_p, 20)}"
          f"   -> L = +pi i tau B1/p  (эквивалент при tau^2 = -p)")
        w(f"    L / (-(pi i tau/p) B1)  [формула (б), tau^+] = {pstr(s_task_plus, 20)}"
          f"   -> НЕ ВЕРНА (=-1): знак должен быть +")
        w(f"    L / (-(pi i tau^-/p) B1) [формула (б), tau^-] = {pstr(s_task_minus, 20)}"
          f"   -> верна при e^(-)-конвенции tau")

        summary_signs[p] = dict(
            ratio_plus=ratio_plus, B1=str(B1), hminus=hminus, href=href,
            s_h=s_h, s_B=s_B, s_canon=s_tau_canon, s_task_minus=s_task_minus,
            Lsqrtpi=L * mp.sqrt(mp.mpf(p)) / mp.pi,
        )

    # ================= итоговая сводка =================
    w("")
    w("=" * 108)
    w("СВОДКА: p | tau/(i sqrt p) | B_(1,chi) | h_-=-B1 | h(-p) | (sqrt p/pi) L(1,chi)")
    for p in sorted(summary_signs):
        d = summary_signs[p]
        w(f"  {p:2d}  | {mp.nstr(d['ratio_plus'], 8):>10} | {d['B1']:>8} |"
          f" {d['hminus']:>4} | {d['href']:>4} | {mp.nstr(d['Lsqrtpi'], 20)}")
    w("=" * 108)
    w("ВСЕ ПРОВЕРКИ ПРОЙДЕНЫ: tau = +i sqrt(p); B1 = -h_-; L(1,chi) = pi h_-/sqrt(p)")
    w("= -pi B1/sqrt(p) = -(pi i/tau) B1 = +(pi i tau/p) B1 (35+ знаков);")
    w("формула задачи (б) 'L = -(pi i tau/p) B1' верна ТОЛЬКО при tau = tau^- (e^-).")

    text = "\n".join(out) + "\n"
    print(text)
    with open("ath/lean/glue_bridge_check_out.txt", "w") as f:
        f.write(text)


if __name__ == "__main__":
    main()
