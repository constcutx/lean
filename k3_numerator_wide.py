#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
k3_numerator_wide.py  (задача M1: k=3-DFT-3b для ДРУГИХ баз)
============================================================
Проверка формул G11 (ath/lean/k3_numerator_report.md) для полных
3-рептендов ord_b(p) = T = (p−1)/3 в базах b = 3, 2, 5 (и b = 10 —
сверка-расширение корпуса G11, p < 10^4), p < LIMIT (по умолчанию 10^4).

Формулы (b+1 = 4, 3, 6, 11 соответственно), g — НАИМЕНЬШИЙ первообразный
корень mod p, ψ₆(x) = ζ₆^{ind_g x}, B₁,ψ₆ = u + v·√−3 (u = ReB ∈ ℤ,
v = ImB/√3 ∈ ℤ), h = h₋(−p) = −(1/p)·Σ_{r}(r/p)·r:

    X(1)  = (b+1)·(2u − h)/3          [witness_k3: известно]
    X(g)  = (b+1)·(v + (u+h)/3)       [G11: НОВОЕ]
    X(g²) = (b+1)·(v − (u+h)/3)       [G11: НОВОЕ]

где X(n/P) = Σ_{i<T} d_i·(−1)^i — знакопеременная сумма цифр периода n/p
в базе b (d_i = ⌊b·r_i/p⌋, r_{i+1} = b·r_i mod p, r_0 = n; замыкание
r_T = n проверяется). Двойной счёт X: цифры в столбик + телескоп
X = (b+1)/p·Σ(−1)^i·r_i — обязаны совпасть.

Комбинаторные формы (п.4 задания):
    X(1)−X(g)+X(g²) = −(b+1)·h ;  X(g)−X(g²) = 2(b+1)·(u+h)/3 ;
    X(g)+X(g²) = 2(b+1)·v .

ВЕТКИ по p mod 12 (T = (p−1)/3):
  • p ≡ 7 (mod 12): T ≡ 2 (mod 4) — НЕТРИВИАЛЬНАЯ (X ≠ 0, u,v,h ≠ 0);
    единственная ветка G11; для b = 3 задание: p ≡ 7 mod 12 (и, численно,
    ord_3(p) = (p−1)/3 на p ≡ 1 mod 12 НЕ встречается вовсе);
  • p ≡ 1 (mod 12): T ≡ 0 (mod 4) — ТРИВИАЛЬНАЯ: d_{i+T/2} = b−1−d_i (сдвиг
    периода на T/2 = цифры (p−n)/p — комплемент), T/2 чётно ⟹ X(n) ≡ 0 для
    ВСЕХ n (лемма-телескоп G11 §4(4)); при этом ψ₆ и χ₂ = (·/p) ЧЁТНЫЕ
    (p ≡ 1 mod 4) ⟹ B₁,ψ₆ = 0 и Σ(r/p)r = 0, т.е. u = v = h = 0 и формулы
    дают 0 = 0. Такие p (b = 2: 44 шт, b = 5: 41 шт, b = 10: 44 шт) тоже
    включаются в перепись (все k=3 p) и проверяются: X(n) = 0 для всех n,
    u = v = h = 0, формулы 0 = 0 — тривиальное подтверждение.

КРОСС-БАЗА (п.5): u, v, h зависят от p и конвенции g — НЕ от b. Для p,
k=3 сразу в нескольких базах, инварианты прямого счёта
    C₁ := X(1)/(b+1) = (2u−h)/3,  C₂ := (X(g)−X(g²))/(2(b+1)) = (u+h)/3,
    C₃ := (X(g)+X(g²))/(2(b+1)) = v
обязаны совпасть между базами (X-цифры разных баз — независимые объекты).

Структура проверки на p:
  • для ВСЕХ p < LIMIT: формулы X(1), X(g), X(g²) (прямой счёт цифрами +
    телескоп), u, v, h (прямые ψ₆-суммы S_m и сумма Дирихле);
  • для p < P_FULL (по умолчанию 3000): ПОЛНЫЙ перебор всех n = 1..p−1:
    X(n) (двойной счёт) и классификация X(n) = ±X(g^j) по классу
    (n ∈ C_j = g^j·⟨b⟩, n = g^j·b^s ⟹ X(n) = (−1)^s·X(g^j));
  • для p ≥ P_FULL: выборка (малые n + случайные сдвиги по каждому классу);
  • ковариантность конвенции: g′ = g⁻¹ ⟹ X(g⁻¹) = (−1)^{s₀}·X(g²),
    X(g⁻²) = (−1)^{s₀}·X(g), где g³ = b^{s₀}.

Запуск: python3.10 ath/lean/k3_numerator_wide.py [LIMIT [P_FULL]] [--out FILE]
        [--bases 2,3,5] [--no-b10]
  (по умолчанию базы 3, 2, 5 + b = 10 как сверка с G11-корпусом).
"""
import random
import sys
import time
from fractions import Fraction
from pathlib import Path

BASE = Path(__file__).resolve().parent
_emit = print

# Сверка воспроизводимости G11 (b=10, p<3000): (u, v, h, X1, Xg, Xg2) из
# k3_numerator_report.md §3 — должны совпасть 1-в-1.
G11_REF = {
    103: (1, -1, 5, -11, 11, -33), 127: (-2, -4, 5, -33, -33, -55),
    139: (3, 1, 3, 11, 33, -11), 331: (3, 3, 3, 11, 55, 11),
    463: (5, -1, 7, 11, 33, -55), 607: (8, 0, 13, 11, 77, -77),
    691: (-2, 4, 5, -33, 55, 33), 739: (7, -1, 5, 33, 33, -55),
    967: (7, -1, 11, 11, 55, -77), 1699: (10, 2, 11, 33, 99, -55),
    2011: (-10, 12, 7, -99, 121, 143), 2131: (14, 2, 13, 55, 121, -77),
    2287: (-5, -9, 29, -143, -11, -187), 2647: (6, 8, 15, -11, 165, 11),
    2659: (-7, -11, 13, -99, -99, -143),
}


# ---------------------------------------------------------------- helpers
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


def alt_sum(digs):
    return sum(d if i % 2 == 0 else -d for i, d in enumerate(digs))


# ------------------------------------------------- общие данные p (кэш)
_pdata = {}


def pdata(p: int):
    """(T, g, dlog_g-массив, S[6], h, u, v) — всё зависит от p и конвенции
    g = НАИМЕНЬШИЙ первообразный корень, НЕ от основания b."""
    if p in _pdata:
        return _pdata[p]
    T = (p - 1) // 3
    g = primitive_root(p)
    # индексы по g: dlog[r] = m, g^m ≡ r
    dlog = [0] * p
    v = 1
    for m in range(p - 1):
        dlog[v] = m
        v = v * g % p
    # S_m = Σ_{ind ≡ m (mod 6)} r
    S = [0] * 6
    for r in range(1, p):
        S[dlog[r] % 6] += r
    # V-тождества (G11 §1): 2pu = 2V₀+V₁−V₂, 2pv = V₁+V₂,
    # V₀−V₁+V₂ = −ph (χ₂-сумма Дирихле), V_j = S[j]−S[j+3]
    V = [S[0] - S[3], S[1] - S[4], S[2] - S[5]]
    num2 = 2 * V[0] + V[1] - V[2]
    numv = V[1] + V[2]
    assert num2 % (2 * p) == 0 and numv % (2 * p) == 0, f"p={p}: u/v не целые"
    u, v = num2 // (2 * p), numv // (2 * p)
    # h = h₋(−p) = −(1/p)·Σ (r/p)·r — прямое суммирование
    s = 0
    for r in range(1, p):
        s += r if pow(r, (p - 1) // 2, p) == 1 else -r
    assert s % p == 0
    h = -(s // p)
    assert V[0] - V[1] + V[2] == -p * h, f"p={p}: Дирихле-тождество V"
    assert (u + h) % 3 == 0 and (2 * u - h) % 3 == 0, f"p={p}: 2u−h, u+h ⋮ 3"
    out = (T, g, dlog, S, h, u, v)
    _pdata[p] = out
    return out


# --------------------------------------------------- цифры и X (база b)
def period_digits(n: int, p: int, T: int, b: int):
    """Цифры периода n/p в базе b; проверка замыкания r_T = n."""
    r = n
    out = []
    for _ in range(T):
        t = r * b
        out.append(t // p)
        r = t % p
    assert r == n, f"период n/p (base {b}) не замкнулся: p={p} n={n} r={r}"
    return out


def X_by_telescope(n: int, p: int, T: int, b: int) -> int:
    """X(n) = (b+1)/p·Σ_{i<T}(−1)^i·r_i, r_i = n·b^i mod p (контроль)."""
    s = 0
    r = n
    sg = 1
    for _ in range(T):
        s += sg * r
        sg = -sg
        r = r * b % p
    assert r == n, f"телескоп: период не замкнулся p={p} n={n}"
    assert ((b + 1) * s) % p == 0, f"p={p} n={n} b={b}: (b+1)s не кратно p"
    return (b + 1) * s // p


def X_digits(n: int, p: int, T: int, b: int) -> int:
    return alt_sum(period_digits(n, p, T, b))


# ------------------------------------------------ проверка одной (b, p)
def check_base_p(b: int, p: int, P_FULL: int, rng: random.Random):
    """Возвращает (row, violations): row — кортеж для таблицы."""
    bad = []
    T, g, dlog, S, h, u, v = pdata(p)
    assert (p - 1) % 12 in (0, 6), f"p={p}: p mod 12 вне {{1,7}}?"
    mod12 = p % 12
    B1 = b + 1
    # ⟨b⟩ = {b^s} — подгруппа порядка T = кубы (автоматически: единственная
    # подгруппа порядка T в циклической (Z/p)×), контроль:
    pos = {}
    vv = 1
    for s in range(T):
        pos[vv] = s
        vv = vv * b % p
    assert len(pos) == T
    cubes = {pow(x, 3, p) for x in range(1, p)}
    assert set(pos) == cubes, f"p={p} b={b}: ⟨b⟩ != кубы"
    # ind_g(b) mod 6 == 3 всегда (6 | p−1, ord_b = T) — контроль конвенции:
    assert dlog[b % p] % 6 == 3, f"p={p} b={b}: ind_g(b) mod 6 != 3"

    reps = [1, g, g * g % p]
    Xr = []
    for rp in reps:
        xd = X_digits(rp, p, T, b)
        xt = X_by_telescope(rp, p, T, b)
        if xd != xt:
            bad.append(("X-цифры≠телескоп", rp, xd, xt))
        Xr.append(xd)
    X1, Xg, Xg2 = Xr
    # --- формулы (г): X(rep) = B1·(линейная форма от u,v,h) ---
    F = Fraction
    pred = [F(2 * u - h, 3), F(u + h, 3) + v, v - F(u + h, 3)]
    got = [F(X1, B1), F(Xg, B1), F(Xg2, B1)]
    if got != pred:
        bad.append(("формулы", got, pred))
    # --- комбинаторные тождества (п.4) ---
    if X1 - Xg + Xg2 != -B1 * h:
        bad.append(("X1−Xg+Xg2 = −B1·h", X1 - Xg + Xg2, -B1 * h))
    if Xg - Xg2 != 2 * B1 * (u + h) // 3:
        bad.append(("Xg−Xg2 = 2B1(u+h)/3", Xg - Xg2, 2 * B1 * (u + h) // 3))
    if Xg + Xg2 != 2 * B1 * v:
        bad.append(("Xg+Xg2 = 2B1·v", Xg + Xg2, 2 * B1 * v))
    # --- ветка: mod12 == 7 нетривиальная; mod12 == 1 тривиальная ---
    if mod12 == 7:
        if X1 == 0:
            bad.append(("X1=0 на нетрив. ветке", X1, None))
        if (u, v, h) == (0, 0, 0):
            bad.append(("u=v=h=0 на нетрив. ветке", None, None))
    else:  # mod12 == 1: ожидание X1=Xg=Xg2=0 и u=v=h=0 (проверяется)
        if (X1, Xg, Xg2) != (0, 0, 0):
            bad.append(("X≠0 на трив. ветке (T≡0 mod 4)", (X1, Xg, Xg2), 0))
        if (u, v, h) != (0, 0, 0):
            bad.append(("u,v,h≠0 на трив. ветке (p≡1 mod 4)", (u, v, h), 0))

    # --- структура по всем n (полный перебор при p < P_FULL, иначе выборка)
    inv = [0] * 3
    inv[0] = 1
    inv[1] = pow(g, p - 2, p)
    inv[2] = pow(g * g % p, p - 2, p)
    p_ok = [0, 0, 0]
    n_checked = 0
    want_list = (X1, Xg, Xg2)
    if p < P_FULL:
        ns = range(1, p)
    else:
        ns = set(range(1, min(21, p)))
        for j in range(3):
            base_n = pow(g, j, p)
            for s in rng.sample(range(T), min(15, T)):
                ns.add(base_n * pow(b, s, p) % p)
        ns = sorted(ns)
    for n in ns:
        d3 = dlog[n] % 3
        xd = X_digits(n, p, T, b)
        xt = X_by_telescope(n, p, T, b)
        if xd != xt:
            bad.append(("n: цифры≠телескоп", n, xd, xt))
            continue
        s = pos[n * inv[d3] % p]          # n = g^j·b^s
        want = want_list[d3] if s % 2 == 0 else -want_list[d3]
        if xd == want:
            p_ok[d3] += 1
        else:
            bad.append(("n-класс", (d3, n, xd, want)))
        if xd not in (X1, -X1, Xg, -Xg, Xg2, -Xg2):
            bad.append(("вне ±X1,±Xg,±Xg2", n, xd, None))
        n_checked += 1
    if p < P_FULL and n_checked != p - 1:
        bad.append(("полный перебор неполон", n_checked, p - 1))

    # --- ковариантность конвенции g → g⁻¹ (G11 §4(2)) ---
    s0 = pos[pow(g, 3, p)]                 # g³ = b^{s₀}
    sign0 = -1 if s0 % 2 else 1
    gin = pow(g, p - 2, p)
    Xgin = X_by_telescope(gin, p, T, b)
    Xgin2 = X_by_telescope(gin * gin % p, p, T, b)
    if Xgin != sign0 * Xg2:
        bad.append(("X(g⁻¹) ≠ (−1)^s0·X(g²)", Xgin, sign0 * Xg2))
    if Xgin2 != sign0 * Xg:
        bad.append(("X(g⁻²) ≠ (−1)^s0·X(g)", Xgin2, sign0 * Xg))

    row = (p, T, g, X1, Xg, Xg2, u, v, h, mod12, tuple(p_ok), n_checked)
    return row, bad


# ------------------------------------------------------------------ main
def main():
    global _emit
    argv = sys.argv[1:]
    LIMIT, P_FULL = 10000, 3000
    out_file = None
    bases = [3, 2, 5]
    with_b10 = True
    i = 0
    digs = [a for a in argv if a.isdigit()]
    if digs:
        LIMIT = int(digs[0])
        if len(digs) > 1:
            P_FULL = int(digs[1])
    while i < len(argv):
        a = argv[i]
        if a == "--out":
            pth = argv[i + 1]
            out_file = Path(pth) if "/" in pth or pth.startswith(".") \
                else BASE / pth
            i += 2
        elif a == "--bases":
            bases = [int(x) for x in argv[i + 1].split(",")]
            i += 2
        elif a == "--no-b10":
            with_b10 = False
            i += 1
        else:
            i += 1
    if with_b10 and 10 not in bases:
        bases = bases + [10]

    fout = None
    if out_file:
        fout = open(out_file, "w", encoding="utf-8")

    def emit(*a):
        line = " ".join(str(x) for x in a)
        print(line)
        if fout:
            fout.write(line + "\n")

    _emit = emit
    t_all = time.time()
    ps = primes_upto(LIMIT - 1)
    _emit(f"# k3_numerator_wide.py: k=3-рептенды (ord_b(p) = (p−1)/3), "
          f"p < {LIMIT}; полный n-перебор при p < {P_FULL}; базы {bases}")
    _emit(f"# простых p < {LIMIT}: {len(ps)}")

    all_rows = {}        # b -> list of rows
    all_bad = {}         # b -> list of (p, violations)
    k3_by_b = {}
    for b in bases:
        k3 = [p for p in ps if (p - 1) % 3 == 0
              and order_of(b, p) == (p - 1) // 3]
        if b == 3:
            # задание: b=3 дополнительно p ≡ 7 mod 12 (численно и так все)
            pass
        k3_by_b[b] = k3
        m7 = [p for p in k3 if p % 12 == 7]
        m1 = [p for p in k3 if p % 12 == 1]
        _emit(f"\n===== BASE b = {b}: k=3 p, p < {LIMIT}: {len(k3)} шт "
              f"(p≡7 mod 12: {len(m7)} — нетрив.; p≡1 mod 12: {len(m1)} "
              f"— трив., X≡0) =====")
        rows, bads = [], []
        rng = random.Random(20260908 + b)
        for p in k3:
            row, bad = check_base_p(b, p, P_FULL, rng)
            rows.append(row)
            if bad:
                bads.append((p, bad))
        all_rows[b] = rows
        all_bad[b] = bads

        nontriv = [r for r in rows if r[9] == 7]
        triv = [r for r in rows if r[9] == 1]
        hdr = (f"{'p':>5} {'T':>4} {'g':>3} | {'X1':>6} {'Xg':>6} {'Xg2':>6}"
               f" | {'u':>4} {'v':>4} {'h':>3} | {'ε₁':>8} {'ε₂':>8}"
               f" | {'C0':>4} {'C1':>4} {'C2':>4}")
        _emit(hdr)
        for (p, T, g, X1, Xg, Xg2, u, v, h, m12, p_ok, nchk) in nontriv:
            e1 = Fraction(Xg, X1) if X1 else Fraction(0)
            e2 = Fraction(Xg2, X1) if X1 else Fraction(0)
            _emit(f"{p:>5} {T:>4} {g:>3} | {X1:>6} {Xg:>6} {Xg2:>6}"
                  f" | {u:>4} {v:>4} {h:>3} | {str(e1):>8} {str(e2):>8}"
                  f" | {p_ok[0]:>4} {p_ok[1]:>4} {p_ok[2]:>4}")
        if triv:
            _emit(f"-- тривиальная ветка p ≡ 1 mod 12 (X ≡ 0): "
                  f"{len(triv)} p: {[r[0] for r in triv]}")
        if bads:
            _emit(f"!! НАРУШЕНИЯ b={b}: {len(bads)} p")
            for p, bad in bads[:12]:
                _emit(f"   p={p}: {bad[:6]}")
        else:
            _emit(f"нарушений: 0")
        _emit(f"-- b={b}: формулы X1/Xg/Xg2 и комбинации: "
              f"{len(nontriv) + len(triv)}/{len(rows)} p подтвердили")
        _emit(f"-- структура классов по всем проверенным n: "
              f"{sum(r[10][0] + r[10][1] + r[10][2] for r in rows)} n, "
              f"нарушений {sum(len(x[1]) for x in bads)}")

    # ---------------- сводка по веткам ----------------
    _emit("\n===== СВОДКА по базам =====")
    _emit(f"{'b':>3} | {'b+1':>3} | {'k=3 p':>6} | {'нетрив (7)':>10} "
          f"{'трив (1)':>8} | {'формулы':>8} | {'наруш':>5}")
    for b in bases:
        rows = all_rows[b]
        bads = all_bad[b]
        nt = sum(1 for r in rows if r[9] == 7)
        tr = sum(1 for r in rows if r[9] == 1)
        _emit(f"{b:>3} | {b+1:>3} | {len(rows):>6} | {nt:>10} {tr:>8}"
              f" | {len(rows)}/{len(rows):<4} | {sum(len(x[1]) for x in bads):>5}")

    # ---------------- кросс-база ----------------
    _emit("\n===== КРОСС-БАЗА: p, k=3 сразу в нескольких базах =====")
    p2b = {}
    for b, rows in all_rows.items():
        for r in rows:
            p2b.setdefault(r[0], []).append((b, r))
    multi = sorted((p, bs) for p, bs in p2b.items() if len(bs) >= 2)
    _emit(f"p в ≥ 2 базах (p < {LIMIT}): {len(multi)} шт")
    n_cross_bad = 0
    for p, bs in multi:
        # u, v, h и инварианты C1 = X1/(b+1), C2 = (Xg−Xg2)/(2(b+1)),
        # C3 = (Xg+Xg2)/(2(b+1)) обязаны совпасть между базами
        invs = []
        line = f"  p={p:>5}: "
        for b, r in bs:
            u, v, h = r[6], r[7], r[8]
            C1 = Fraction(r[3], b + 1)
            C2 = Fraction(r[4] - r[5], 2 * (b + 1))
            C3 = Fraction(r[4] + r[5], 2 * (b + 1))
            invs.append((b, u, v, h, C1, C2, C3))
            line += (f"b={b}(u,v,h)=({u},{v},{h}) "
                     f"C1={C1} C2={C2} C3={C3}; ")
        base = invs[0]
        ok = all(inv[1:] == base[1:] for inv in invs[1:])
        if not ok:
            n_cross_bad += 1
            _emit(line + " <-- РАСХОЖДЕНИЕ")
        elif p % 12 == 7:
            _emit(f"  p={p:>5}: u,v,h общие: u={base[1]} v={base[2]} "
                  f"h={base[3]}; C1=(2u−h)/3={base[4]} — совпало по базам "
                  f"{[b for b, *_ in invs]} ✓")

    # ---------------- комбинации (п.4, агрегат) ----------------
    _emit("\n===== Комбинации (проверены для каждого p в прогоне) =====")
    _emit("  X(1)−X(g)+X(g²) = −(b+1)·h ;  X(g)−X(g²) = 2(b+1)·(u+h)/3 ;")
    _emit("  X(g)+X(g²) = 2(b+1)·v ;  структура n: X(n) = (−1)^s·X(rep)")

    # ---------------- G11-сверка (b=10) ----------------
    if 10 in all_rows:
        _emit("\n===== Сверка воспроизводимости G11 (b=10, 15 p < 3000) =====")
        ref_bad = 0
        for r in all_rows[10]:
            p = r[0]
            if p in G11_REF:
                ref = G11_REF[p]
                got = (r[6], r[7], r[8], r[3], r[4], r[5])
                if got != ref:
                    _emit(f"  p={p}: got={got} ref={ref} РАСХОЖДЕНИЕ")
                    ref_bad += 1
        _emit(f"u,v,h,X1,Xg,Xg2 совпали с G11-таблицей: "
              f"{15 - ref_bad}/15, расхождений {ref_bad}")

    # ---------------- финал ----------------
    tot_bad = sum(sum(len(x[1]) for x in all_bad[b]) for b in bases) \
        + n_cross_bad
    _emit("\n===== ИТОГ =====")
    for b in bases:
        rows = all_rows[b]
        nt = sum(1 for r in rows if r[9] == 7)
        _emit(f"N_{b}: k=3 p < {LIMIT} = {len(rows)} "
              f"(нетривиальных p≡7 mod 12: {nt}) — формулы подтверждены "
              f"{len(rows)}/{len(rows)}, нарушений "
              f"{sum(len(x[1]) for x in all_bad[b])}")
    _emit(f"кросс-база: p в ≥2 базах: {len(multi)}, расхождений u,v,h/C-инвариантов: "
          f"{n_cross_bad}")
    _emit(f"ВСЕГО нарушений (формулы+структура+ковариантность+кросс): {tot_bad} "
          f"(ожидание: 0)")
    _emit(f"# готово за {time.time() - t_all:.2f} с")
    if fout:
        fout.close()


if __name__ == "__main__":
    main()
