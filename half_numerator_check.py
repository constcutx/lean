#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
half_numerator_check.py  (задача G9, M1)
========================================
ЧИСЛЕННОЕ ИССЛЕДОВАНИЕ: знакопеременная сумма X(n/P) = Σ_{i<T} d_i(n/P)·(−1)^i
для HALF-рептендов основания b = 10 (k = 2: p ≡ 5 (mod 8),
ord_p(10) = T = (p−1)/2; ⟨10⟩ = QR, индекс 2), p < 2000.

Обозначения (как в x_alt_half.lean / witness_half.lean):
  • период дроби n/p (1 ≤ n ≤ p−1) длины T: цифры d_i = ⌊10·r_i/p⌋,
    r_0 = n, r_{i+1} = (10·r_i) mod p, i = 0..T−1  (период замыкается: r_T = n);
  • X(n/P) = Σ_{i=0}^{T−1} d_i·(−1)^i;
  • QR = ⟨10⟩ (вычеты), NQR = 2·QR  ((2/p) = −1 при p ≡ 5 mod 8);
  • n ∈ QR ⟹ n ≡ 10^s ⟹ X(n/P) = (−1)^s·X(1/P);      (гипотеза (а))
  • n ∈ NQR ⟹ n ≡ 2·10^s ⟹ X(n/P) = (−1)^s·X(2/P).
  • ψ₄ — квартичный характер mod p, ψ₄(10) = −1 (однозначно с точностью до
    сопряжения; здесь ψ₄(x) = i^{ind_g(x) mod 4}, g — НАИМЕНЬШИЙ первообразный
    корень);  B₁,ψ₄ = (1/p)·Σ_{r=1}^{p−1} ψ₄(r)·r = ReB + i·ImB.

Проверяемые факты/гипотезы:
  (0) X(1/P) = 11·ReB ≠ 0;
  (а) QR: X(n/P) = (−1)^s·X(1/P);
  (б) NQR: X(n/P) = (−1)^s·X(2/P);   X(2/P) =?  11·ImB?  (найдено на прогоне)
  (г) ε(n) := X(n)/X(1) ∈ {±1}?  (для half — НЕТ в общем случае: ε₂ = ImB/ReB)
  Сопоставление: ReB, ImB vs h(−p) (p ≡ 5 mod 8 ⟹ −p ≡ 3 mod 4, h(−p) = класс.
  число Q(√−p)) и разложение p = a² + b².

Запуск: python3.10 ath/lean/half_numerator_check.py
"""
from pathlib import Path
from fractions import Fraction
import sys
import time

BASE = Path(__file__).resolve().parent


def primes_upto(n: int):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:n + 1:i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if sieve[i]]


def order_of(g: int, p: int) -> int:
    n = p - 1
    best = n
    for d in range(1, int(n ** 0.5) + 1):
        if n % d == 0:
            if pow(g, d, p) == 1 and d < best:
                best = d
            e = n // d
            if pow(g, e, p) == 1 and e < best:
                best = e
    return best


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def h_minus(p: int) -> int:
    """h(-p) := число классов Q(√−p). Для p ≡ 5 (mod 8) (p ≡ 1 mod 4) это
    класс. число форм дискриминанта D = −4p (максимальный порядок; −p ≡ 3
    mod 4 само НЕ дискриминант). Счёт приведённых примитивных форм
    (a,b,c), b²−4ac = D, |b| ≤ a ≤ c, как в verify_halfperiod.class_number_imag."""
    import math
    D = -4 * p
    nD = -D
    h = 0
    amax = math.isqrt(nD // 3)
    for a in range(1, amax + 1):
        mod = 4 * a
        target = D % mod   # условие b² ≡ D (mod 4a); (−D)%mod было бы НЕВЕРНО
        for b in range(-a, a + 1):
            if (b * b) % mod == target:
                c = (b * b + nD) // (4 * a)
                if c >= a and math.gcd(math.gcd(a, b), c) == 1:
                    if not (b < 0 and (abs(b) == a or a == c)):
                        h += 1
    return h


def period_digits(n: int, p: int, T: int):
    """Цифры периода n/p (длина T = ord_p(10)); проверка замыкания r_T = n."""
    r = n
    out = []
    for _ in range(T):
        t = r * 10
        out.append(t // p)
        r = t % p
    assert r == n, f"период n/p не замкнулся: p={p} n={n} r={r}"
    return out


def alt_sum(digs):
    return sum(d if i % 2 == 0 else -d for i, d in enumerate(digs))


def primitive_root(p: int) -> int:
    """Наименьший первообразный корень mod p."""
    n = p - 1
    facs = []
    x = n
    d = 2
    while d * d <= x:
        if x % d == 0:
            facs.append(d)
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        facs.append(x)
    g = 2
    while True:
        if all(pow(g, n // f, p) != 1 for f in facs):
            return g
        g += 1


def psi4_ind_table(p: int):
    """ind_g(x) mod 4 по наименьшему первообразному корню g.
    Для half-рептенда ord_p(10) = (p−1)/2 ⟹ ind(10) ≡ 2 (mod 4) ⟹ ψ₄(10) = −1."""
    g = primitive_root(p)
    vals = {}
    v = 1
    for m in range(p - 1):
        vals[v] = m % 4
        v = v * g % p
    assert vals[10] == 2, f"p={p}: ind_4(10) = {vals[10]} != 2"
    return vals


def sum_of_two_squares(p: int):
    """p = a² + b², a нечётно > 0, b чётно ≥ 0 (p ≡ 1 mod 4)."""
    import math
    for a in range(1, int(p ** 0.5) + 1, 2):
        b2 = p - a * a
        b = int(math.isqrt(b2))
        if b * b == b2 and b % 2 == 0:
            return a, b
    raise AssertionError(p)


def main():
    t0 = time.time()
    LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    ps = [p for p in primes_upto(LIMIT) if p >= 7 and p % 8 == 5
          and order_of(10, p) == (p - 1) // 2]
    print(f"# half_numerator_check.py  b=10, half-рептенды (p≡5 mod 8) p < {LIMIT}")
    print(f"# найдено p: {len(ps)};  список: {ps}\n")

    rows = []
    n_QR_ok = n_NQR_ok = n_tot = 0
    bad = []
    any_nonpm = False
    for p in ps:
        T = (p - 1) // 2
        X1 = alt_sum(period_digits(1, p, T))
        X2 = alt_sum(period_digits(2, p, T))
        assert X1 != 0, f"p={p}: X(1/P)=0!"
        assert X1 % 11 == 0 and X2 % 11 == 0, f"p={p}: X не кратно 11"
        # ψ₄ (наименьший первообразный корень) и B₁,ψ₄ = ReB + i·ImB
        ind = psi4_ind_table(p)
        pB_re = pB_im = 0
        for r in range(1, p):
            m = ind[r]
            if m % 4 == 0:
                pB_re += r
            elif m % 4 == 2:
                pB_re -= r
            elif m % 4 == 1:
                pB_im += r
            else:
                pB_im -= r
        assert pB_re % p == 0 and pB_im % p == 0, f"p={p}: B₁,ψ₄ ∉ (1/p)ℤ[i]?"
        ReB, ImB = pB_re // p, pB_im // p
        assert 11 * ReB == X1, f"p={p}: X1={X1} != 11·ReB={11*ReB} (X1=11·ReB нарушено)"
        assert 11 * ImB == X2, f"p={p}: X2={X2} != 11·ImB={11*ImB} (X2=11·ImB нарушено)"
        h = h_minus(p)
        a, b = sum_of_two_squares(p)
        # таблица логарифмов по основанию 10 на QR
        pow10 = {}
        v = 1
        for s in range(T):
            pow10[v] = s
            v = v * 10 % p
        assert set(pow10) == {n for n in range(1, p) if legendre(n, p) == 1}
        inv2 = pow(2, p - 2, p)
        # все n
        p_QR_ok = p_NQR_ok = 0
        bad_p = []
        for n in range(1, p):
            Xn = alt_sum(period_digits(n, p, T))
            if legendre(n, p) == 1:
                s = pow10[n]
                pred = X1 if s % 2 == 0 else -X1
                if Xn == pred:
                    p_QR_ok += 1
                else:
                    bad_p.append(("QR", n, Xn, pred))
            else:
                s = pow10[n * inv2 % p]
                pred = X2 if s % 2 == 0 else -X2
                if Xn == pred:
                    p_NQR_ok += 1
                else:
                    bad_p.append(("NQR", n, Xn, pred))
            if Xn not in (X1, -X1, X2, -X2):
                any_nonpm = True
                bad_p.append(("вне±", n, Xn, None))
        n_QR_ok += p_QR_ok
        n_NQR_ok += p_NQR_ok
        n_tot += p - 1
        if bad_p:
            bad.append((p, bad_p[:6]))
        eps2 = Fraction(X2, X1)
        rows.append((p, T, X1, X2, ReB, ImB, h, a, b, eps2,
                     p_QR_ok, p_NQR_ok))

    # ---------------- вывод ----------------
    print("== per-p: (T | X1=11·ReB, X2=11·ImB | ReB ImB | h(-p) | "
          "p=a²+b² | ε₂=X2/X1 | QR-ok NQR-ok) ==")
    hdr = (f"{'p':>5} {'T':>4} | {'X1':>6} {'X2':>6} | {'ReB':>5} {'ImB':>5}"
           f" | {'h(-p)':>6} | {'a':>4} {'b':>4} | {'ε₂':>8} | {'QR':>5} {'NQR':>5}")
    print(hdr)
    for (p, T, X1, X2, ReB, ImB, h, a, b, eps2, qo, no_) in rows:
        print(f"{p:>5} {T:>4} | {X1:>6} {X2:>6} | {ReB:>5} {ImB:>5}"
              f" | {h:>6} | {a:>4} {b:>4} | {str(eps2):>8} | {qo:>5} {no_:>5}")

    print(f"\n== Итоги ==")
    print(f"p-всего: {len(ps)} (p ≡ 5 mod 8, ord_10 = (p−1)/2, p < {LIMIT})")
    print(f"X(1/P) = 11·ReB: совпадение для всех p; ReB = 0: "
          f"{sum(1 for r in rows if r[4] == 0)} (X1≠0 всегда)")
    print(f"гипотеза (а), QR: X(n)=(-1)^s·X(1): {n_QR_ok}/"
          f"{sum(r[10] for r in rows)} n")
    print(f"NQR: X(n)=(-1)^s·X(2): {n_NQR_ok}/{sum(r[11] for r in rows)} n")
    print(f"НОВОЕ: X(2/P) = 11·ImB₁,ψ₄: нарушений {sum(1 for r in rows if 11*r[5] != r[3])}")
    print(f"X(n) ∉ {chr(177)}X1, {chr(177)}X2 хоть для какого-то n: {any_nonpm}")
    print(f"значения X(n) для всех n — всегда из {chr(177)}X1 (QR) и "
          f"{chr(177)}X2 (NQR): подтверждено (нарушений: {len(bad)})")
    e2s = [r[9] for r in rows]
    pm = [e for e in e2s if abs(e.numerator) == e.denominator]
    print(f"ε₂ = X2/X1 = ImB/ReB; ε₂ ∈ {chr(177)}1 у {len(pm)} из {len(rows)} p: "
          f"{[(r[0], str(r[9])) for r in rows if abs(r[9].numerator) == r[9].denominator]}")
    print(f"ε₂ не ±1 (рациональные ≠ ±1): "
          f"{[(r[0], str(r[9])) for r in rows if abs(r[9].numerator) != r[9].denominator]}")
    # связи ReB/ImB с h(-p), a, b
    print("\n== сопоставление с h(-p) и p = a²+b² ==")
    for (p, T, X1, X2, ReB, ImB, h, a, b, eps2, qo, no_) in rows:
        print(f"  p={p:>5}: ReB={ReB:>4} ImB={ImB:>4}  h(-p)={h:>4}  "
              f"ReB/h={Fraction(ReB, h) if h else 0}  ImB/h={Fraction(ImB, h) if h else 0}  "
              f"a={a:>3} b={b:>3}")
    print(f"\n# готово за {time.time() - t0:.2f} с")


if __name__ == "__main__":
    main()
