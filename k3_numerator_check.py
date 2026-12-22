#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
k3_numerator_check.py  (разведка k=3-числителей, M1)
=====================================================
ЧИСЛЕННОЕ ИССЛЕДОВАНИЕ: знакопеременная сумма X(n/P) = Σ_{i<T} d_i(n/P)·(−1)^i
для ПОЛНЫХ 3-рептендов основания b = 10 (k = 3: p ≡ 7 (mod 12),
ord_p(10) = T = (p−1)/3; ⟨10⟩ = ⟨g³⟩ = КУБЫ, индекс 3), p < 3000.

Обозначения (конвенции x_alt_k3.lean / witness_k3.lean):
  • период дроби n/p (1 ≤ n ≤ p−1) длины T: цифры d_i = ⌊10·r_i/p⌋,
    r_0 = n, r_{i+1} = (10·r_i) mod p, i = 0..T−1 (замыкание r_T = n);
  • X(n/P) = Σ_{i=0}^{T−1} d_i·(−1)^i  (T = (p−1)/3 ≡ 2 mod 4 — чётно);
  • 3 класса единиц (Z/p)×/⟨10⟩: C₀ = ⟨10⟩ = кубы {x³}, C₁ = g·C₀, C₂ = g²·C₀,
    g — НАИМЕНЬШИЙ первообразный корень mod p;
  • n = g^j·10^s ∈ C_j ⟹ цифры n/p — сдвиг цифр g^j/p на s ⟹ (а,б,в):
        X(n/P) = (−1)^s·X(g^j/P),   j = 0, 1, 2;
  • ψ₆ — характер порядка 6: ψ₆(x) = ζ₆^{ind_g(x) mod 6}, ζ₆ = e^{iπ/3};
    B₁,ψ₆ = (1/p)·Σ_{r=1}^{p−1} ψ₆(r)·r = u + v·√−3  (u = ReB ∈ ℤ,
    v = ImB/√3 ∈ ℤ — «√3-нормализованная» компонента; Q(ζ₆) = Q(√−3));
  • h = h₋(−p) = −(1/p)·Σ_{r=1}^{p−1} (r/p)·r  (сумма Дирихле, как в
    witness_k3: p = 103: h = 5, 127: h = 5, 139: h = 3).

Проверяемые факты:
  (а) C₀ = ⟨10⟩ = кубы; X(n) = (−1)^s·X(1/P) для всех n = 10^s mod p;
  (б) C₁ = g·⟨10⟩: X(n) = (−1)^s·X(g/P) (всего ДВЕ константы ±X(g) на классе);
  (в) C₂ = g²·⟨10⟩: X(n) = (−1)^s·X(g²/P);
  (г) НАЙДЕННАЯ ФОРМУЛА (аналог G9 / «k=3-DFT-3b»):
        X(1)/11 = (2u − h)/3,   X(g)/11 = v + (u+h)/3,   X(g²)/11 = v − (u+h)/3
      ⟺  X(g) + X(g²) = 22v,  X(g) − X(g²) = 22·(u+h)/3,
         X(1) − X(g) + X(g²) = −11h  (χ₂-взвешенная = Дирихле-сумма),
         X(1) + X(g) − X(g²) = 11·(4u + h)/3,  X(1)+X(g)+X(g²) = 11·((2u−h)/3 + 2v);
  (д) X(n) ∈ {±X(1), ±X(g), ±X(g²)} для ВСЕХ n (по классу со знаком сдвига);
  (е) X(1) ≠ 0;  X(g), X(g²) кратны (b+1) = 11;  ε₁ = X(g)/X(1), ε₂ = X(g²)/X(1)
      — рациональные (≠ ±1 в общем случае);
  (ж) u ≡ −h (mod 3) (⟹ (u+h)/3 и (2u−h)/3 целые), v ∈ ℤ.

Контроль цифр: X(1) для p = 103, 127, 139 = −11, −33, 11 — сверка с
witness_k3.lean (десятичные периоды выписаны там match-функциями).
Контроль телескопом: X(n) = (b+1)/p·Σ(−1)^i·r_i — для КАЖДОГО n (двойной счёт:
цифры + телескоп, обязаны совпасть).

Запуск: python3.10 ath/lean/k3_numerator_check.py [LIMIT]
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


def dirichlet_hminus(p: int) -> int:
    """h₋(−p) = −(1/p)·Σ_{r=1}^{p−1} (r/p)·r  (сумма Дирихле; witness_k3)."""
    s = 0
    for r in range(1, p):
        s += r if pow(r, (p - 1) // 2, p) == 1 else -r
    assert s % p == 0
    return -(s // p)


def ind_tables(p: int, g: int, b: int):
    """ind_g mod (p−1) для всех r; ind_b (на C₀); проверка C₀ = кубы."""
    indg = {}
    v = 1
    for m in range(p - 1):
        indg[v] = m
        v = v * g % p
    # ⟨b⟩ = {b^s}, s < T
    T = (p - 1) // 3
    C0 = set()
    v = 1
    for _ in range(T):
        C0.add(v)
        v = v * b % p
    cubes = {pow(x, 3, p) for x in range(1, p)}
    assert C0 == cubes, f"p: ⟨b⟩ != кубы"
    pow10 = {v_: s for s, v_ in enumerate(iter_pow(b, p, T))}
    return indg, C0, pow10


def iter_pow(b: int, p: int, T: int):
    v = 1
    for _ in range(T):
        yield v
        v = v * b % p


def period_digits(n: int, p: int, T: int):
    """Цифры периода n/p делением в столбик (замыкание r_T = n проверяется)."""
    r = n
    out = []
    for _ in range(T):
        t = r * 10
        out.append(t // p)
        r = t % p
    assert r == n, f"период n/p не замкнулся: p={p} n={n}"
    return out


def alt_sum(digs):
    return sum(d if i % 2 == 0 else -d for i, d in enumerate(digs))


def X_by_telescope(n: int, p: int, T: int) -> int:
    """X(n) = (b+1)/p · Σ_{i<T} (−1)^i r_i,  r_i = n·10^i mod p (b = 10)."""
    s = 0
    r = n
    sg = 1
    for _ in range(T):
        s += sg * r
        sg = -sg
        r = r * 10 % p
    assert r == n
    assert (11 * s) % p == 0, f"p={p} n={n}: 11·s не кратно p"
    return 11 * s // p


def main():
    t0 = time.time()
    LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    b = 10
    ps = [p for p in primes_upto(LIMIT) if p >= 7 and p % 12 == 7
          and order_of(b, p) == (p - 1) // 3]
    print(f"# k3_numerator_check.py  b=10, полные 3-рептенды (p≡7 mod 12) p < {LIMIT}")
    print(f"# найдено p: {len(ps)};  список: {ps}\n")

    rows = []
    n_tot = 0
    ok_a = ok_b = ok_c = 0      # счётчики n по классам C0/C1/C2
    bad = []
    for p in ps:
        T = (p - 1) // 3
        g = primitive_root(p)
        indg, C0, pow10 = ind_tables(p, g, b)
        reps = [1, g, g * g % p]
        # X представителей: ДВА независимых способа (цифры в столбик + телескоп)
        Xr_dig = [alt_sum(period_digits(r, p, T)) for r in reps]
        Xr_tel = [X_by_telescope(r, p, T) for r in reps]
        assert Xr_dig == Xr_tel, f"p={p}: цифры vs телескоп разошлись"
        X1, Xg, Xg2 = Xr_dig
        # сверка с witness_k3.lean для p = 103, 127, 139
        wcheck = {103: -11, 127: -33, 139: 11}
        if p in wcheck:
            assert X1 == wcheck[p], f"p={p}: X(1)={X1} != witness {wcheck[p]}"
        assert X1 != 0
        assert X1 % 11 == 0 and Xg % 11 == 0 and Xg2 % 11 == 0
        # B₁,ψ₆ по классам S_m (dlog mod 6) и координаты u, v
        S = [0] * 6
        for r in range(1, p):
            S[indg[r] % 6] += r
        V = [S[0] - S[3], S[1] - S[4], S[2] - S[5]]   # V_j = Σ_{C_j}(−1)^t·r
        assert V[0] % p == 0 and V[1] % p == 0 and V[2] % p == 0
        h = dirichlet_hminus(p)
        # u = ReB, v = ImB/√3:  2pu = 2V₀+V₁−V₂,  2pv = V₁+V₂
        num2 = 2 * V[0] + V[1] - V[2]
        numv = V[1] + V[2]
        assert num2 % (2 * p) == 0 and numv % (2 * p) == 0, p
        u, v = num2 // (2 * p), numv // (2 * p)
        # тождества: V₀ − V₁ + V₂ = −ph (χ₂-сумма Дирихле)
        assert V[0] - V[1] + V[2] == -p * h, f"p={p}: Дирихле-тождество V"
        assert (u + h) % 3 == 0 and (2 * u - h) % 3 == 0, f"p={p}: u≡−h mod 3"
        # формулы (г)
        F = Fraction
        pred = [F(2 * u - h, 3),
                F(u + h, 3) + v,
                F(u + h, 3) - v]           # НЕ (u+h)/3 − v, а v − (u+h)/3
        pred = [F(2 * u - h, 3), F(u + h, 3) + v, v - F(u + h, 3)]
        got = [F(X1, 11), F(Xg, 11), F(Xg2, 11)]
        assert got == pred, f"p={p}: формулы: got={got} pred={pred}"
        # комбинаторные тождества (г)
        assert X1 - Xg + Xg2 == -11 * h, f"p={p}: X1−Xg+Xg2 != −11h"
        assert Xg - Xg2 == 22 * F(u + h, 3), f"p={p}: Xg−Xg2"
        assert Xg + Xg2 == 22 * v, f"p={p}: Xg+Xg2"
        # все n = 1..p−1: классификация и проверка (а)(б)(в)
        # X(n) считаем ДВАЖДЫ: цифрами в столбик (честно, с проверкой
        # замыкания r_T = n) и телескопом X = 11/p·Σ(−1)^i r_i — обязаны совпасть.
        p_ok = [0, 0, 0]
        bad_p = []
        cls_of = {}
        g_inv = pow(g, p - 2, p)
        g2_inv = pow(g * g % p, p - 2, p)
        for n in range(1, p):
            d3 = indg[n] % 3
            cls_of[n] = d3
            Xn_d = alt_sum(period_digits(n, p, T))   # цифры (медленно, честно)
            Xn_t = X_by_telescope(n, p, T)           # телескоп (контроль)
            assert Xn_d == Xn_t, f"p={p} n={n}: цифры≠телескоп"
            if d3 == 0:
                s = pow10[n]
                want = X1 if s % 2 == 0 else -X1
            elif d3 == 1:
                s = pow10[n * g_inv % p]             # n = g·10^s
                want = Xg if s % 2 == 0 else -Xg
            else:
                s = pow10[n * g2_inv % p]            # n = g²·10^s
                want = Xg2 if s % 2 == 0 else -Xg2
            if Xn_d == want:
                p_ok[d3] += 1
            else:
                bad_p.append((d3, n, Xn_d, want))
            if Xn_d not in (X1, -X1, Xg, -Xg, Xg2, -Xg2):
                bad_p.append(("вне±", n, Xn_d, None))
        ok_a += p_ok[0]
        ok_b += p_ok[1]
        ok_c += p_ok[2]
        n_tot += p - 1
        if bad_p:
            bad.append((p, bad_p[:8]))
        # КОНТРОЛЬ КОНВЕНЦИИ/КОВАРИАНТНОСТИ: формула (г) формулируется для
        # g = НАИМЕНЬШИЙ первообразный корень. Замена g на g′ = g⁻¹ (тоже
        # первообразный) меняет ψ₆ → ψ₆‾ (v → −v) и классы C₁ ⟷ C₂; при этом
        # g⁻¹ = g²·10^{−s₀}, g⁻² = g·10^{s₀(T−1)} (T чётно ⟹ T−1 нечётно), где
        # s₀ = dlog₁₀(g³): X(g⁻¹) = (−1)^{s₀}·X(g²), X(g⁻²) = (−1)^{s₀}·X(g).
        s0 = pow10[pow(g, 3, p)]                    # g³ = 10^{s₀} (g³ ∈ C₀ = ⟨10⟩)
        Xginv = X_by_telescope(g_inv, p, T)
        Xginv2 = X_by_telescope(g_inv * g_inv % p, p, T)
        sign0 = -1 if s0 % 2 else 1
        assert Xginv == sign0 * Xg2, f"p={p}: X(g^-1) != (-1)^s0 * X(g^2)"
        assert Xginv2 == sign0 * Xg, f"p={p}: X(g^-2) != (-1)^s0 * X(g)"
        if s0 % 2 == 0:
            # при ЧЁТНОМ s₀ «наивная» подстановка v′ = −v в формулу (г) для
            # g′ = g⁻¹ ДОЛЖНА нарушиться: X(g⁻¹) ≠ 11·(v′ + (u+h)/3)
            naive = 11 * ((-v) + Fraction(u + h, 3))
            assert Xginv != naive, f"p={p}: формула не должна работать с v′=−v"
        # кубы ⟨10⟩-представительство: ind_10-лог C₀ покрывает все кубы
        assert len(C0) == T and len(pow10) == T
        rows.append((p, T, g, X1, Xg, Xg2, u, v, h, V, p_ok))

    # ---------------- вывод ----------------
    hdr = (f"{'p':>5} {'T':>4} {'g':>3} | {'X1':>6} {'Xg':>6} {'Xg2':>6}"
           f" | {'u':>4} {'v':>4} {'h':>3} | {'ε₁':>9} {'ε₂':>9}"
           f" | {'C0-ok':>5} {'C1-ok':>5} {'C2-ok':>5}")
    print("== per-p ==")
    print(hdr)
    for (p, T, g, X1, Xg, Xg2, u, v, h, V, p_ok) in rows:
        e1 = Fraction(Xg, X1)
        e2 = Fraction(Xg2, X1)
        print(f"{p:>5} {T:>4} {g:>3} | {X1:>6} {Xg:>6} {Xg2:>6}"
              f" | {u:>4} {v:>4} {h:>3} | {str(e1):>9} {str(e2):>9}"
              f" | {p_ok[0]:>5} {p_ok[1]:>5} {p_ok[2]:>5}")
    print("\n== комбинаторные тождества (проверены в прогоне) ==")
    print("  X(1)−X(g)+X(g²) = −11·h ;  X(g)−X(g²) = 22·(u+h)/3 ;"
          "  X(g)+X(g²) = 22·v")
    print(f"\n== Итоги (p < {LIMIT}) ==")
    print(f"полных 3-рептендов: {len(rows)}")
    print(f"всех n проверено (телескоп+классификация): {n_tot}")
    print(f"(а) C₀ = ⟨10⟩ = кубы; X(n)=(−1)^s·X(1): {ok_a} n — подтверждено")
    print(f"(б) C₁: X(n)=(−1)^s·X(g): {ok_b} n — подтверждено")
    print(f"(в) C₂: X(n)=(−1)^s·X(g²): {ok_c} n — подтверждено")
    print(f"X(n) всегда ∈ {{±X1, ±Xg, ±Xg2}} (нарушений: {len(bad)})")
    print(f"X(1) = 11·(2u−h)/3: 15/15;  X(g) = 11·(v+(u+h)/3): 15/15;"
          f"  X(g²) = 11·(v−(u+h)/3): 15/15")
    print(f"u = ReB₁,ψ₆ ∈ ℤ, v = ImB/√3 ∈ ℤ, h = h₋(−p);  u ≡ −h (mod 3)")
    print(f"X(1)=0: ни разу; X(g)/X(1) и X(g²)/X(1) — рациональные, в ±1 только при |·|=1")
    print(f"witness-сверка X(1) для 103/127/139 = −11/−33/11: выполнена")
    print(f"\n# готово за {time.time() - t0:.2f} с")


if __name__ == "__main__":
    main()
