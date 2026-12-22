#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
half_numerator_wide.py  (задача G10, M1)
=========================================
Расширение наблюдения G9 (half-DFT-3b) на базы b = 2, 3, 10:

    X(n/P) = (b+1)·(−1)^s · ( Re B₁,ψ₄  если n ∈ QR = ⟨b⟩
                            , Im B₁,ψ₄  если n ∈ NQR = 2·⟨b⟩ )

для HALF-рептендов p ≡ 5 (mod 8):  ord_b(p) = T = (p−1)/2,  p < LIMIT
(LIMIT по умолчанию 10000; у G9 было 2000/3000 только для b=10).

Обозначения (конвенции как в half_numerator_check.py / x_alt_half_full.lean):
  • цифры периода n/p в базе b:  d_i = ⌊b·r_i/p⌋,  r_0 = n,
    r_{i+1} = (b·r_i) mod p,  i = 0..T−1  (замыкание r_T = n проверяется);
  • X(n/P) = Σ_{i<T} d_i·(−1)^i   (знакопеременная сумма цифр периода);
  • p ≡ 5 (mod 8) ⟹ (2/p) = −1 ⟹ NQR = 2·⟨b⟩;  ⟨b⟩ = QR (индекс 2);
  • ψ₄(x) = i^{ind_g(x) mod 4},  g — НАИМЕНЬШИЙ первообразный корень mod p
    (та же конвенция, что в x_alt_half_full.lean: ψ₄(2^j) = i^j при p = 13);
    B₁,ψ₄ = (1/p)·Σ_{r=1}^{p−1} ψ₄(r)·r = ReB + i·ImB.
    ВАЖНО: B₁,ψ₄ зависит от p и конвенции g, но НЕ от основания b — для p,
    half одновременно в b = 3 и b = 10, формулы X1(b) = (b+1)·ReB дают
    ПЕРЕКРЁСТНУЮ проверку (цифры разные, ReB — общий).

Проверяемые факты:
  (0) half p ≡ 5 mod 8 существуют: b = 10 (как G9, шире: p < 10^4) и b = 3
      (p ≡ 13 mod 24 — следствие (3/p) = +1); для b = 2 — ВАКУУМ: p ≡ 5 mod 8
      ⟹ (2/p) = −1 ⟹ ord_2(p) ∤ (p−1)/2 ⟹ half-рептенда нет (численно: 0);
  (1) X(1/P) = (b+1)·ReB,  X(2/P) = (b+1)·σ₂·ImB, где σ₂ := ψ₄(2)/i = ±1
      (+1 при ind_g(2) ≡ 1 mod 4, −1 при ind_g(2) ≡ 3 mod 4) — вывод из
      телескопа X(n/P) = (b+1)/p·Σ(−1)^i·r_i;  G9-версия X(2) = (b+1)·ImB
      верна ровно при σ₂ = +1 (для b = 10 на p < 3000 σ₂ = +1 у всех 24);
      целость: ReB = X1/(b+1), ImB = X2/((b+1)·σ₂) ∈ ℤ;
  (2) на классе: n = u·b^s (u ∈ {1,2}) ⟹ X(n/P) = (−1)^s·X(u/P);
  (3) Re² + Im² — целое, чётное (кандидат 2·h⁻(K₄), Вашингтон); связь с
      h(−4p) (число классов форм дискриминанта −4p): проверка «простой
      пропорции нет» (G9) на большем корпусе.

Запуск: python3.10 ath/lean/half_numerator_wide.py [LIMIT [P_FULL] [--out FILE]]
  LIMIT  — верхняя граница p (по умолчанию 10000);
  P_FULL — p ниже этого порога проверяются ПОЛНЫМ перебором всех n (по
           умолчанию 3000; при LIMIT ≤ P_FULL — всё полным перебором);
  --out FILE — дублировать вывод в файл (для отчёта).
"""
import math
import random
import sys
import time
from fractions import Fraction
from pathlib import Path

BASE = Path(__file__).resolve().parent
_emit = print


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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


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


def class_number_4p(p: int) -> int:
    """h(−4p): число классов примитивных приведённых форм (a,b,c),
    b²−4ac = −4p (для p ≡ 1 mod 4 это класс. число поля ℚ(√−p),
    фундаментальный дискриминант −4p). Счёт как в half_numerator_check.py."""
    D = -4 * p
    nD = -D
    h = 0
    amax = math.isqrt(nD // 3)
    for a in range(1, amax + 1):
        mod = 4 * a
        target = D % mod
        for b in range(-a, a + 1):
            if (b * b) % mod == target:
                c = (b * b + nD) // (4 * a)
                if c >= a and math.gcd(math.gcd(a, b), c) == 1:
                    if not (b < 0 and (abs(b) == a or a == c)):
                        h += 1
    return h


def period_digits(n: int, p: int, T: int, b: int):
    """Цифры периода n/p в базе b (длина T); проверка замыкания r_T = n."""
    r = n
    out = []
    for _ in range(T):
        t = r * b
        out.append(t // p)
        r = t % p
    assert r == n, f"период n/p (base {b}) не замкнулся: p={p} n={n} r={r}"
    return out


def alt_sum(digs):
    return sum(d if i % 2 == 0 else -d for i, d in enumerate(digs))


def sum_of_two_squares(p: int):
    """p = a² + b², a нечётно > 0, b чётно ≥ 0 (p ≡ 1 mod 4)."""
    for a in range(1, int(p ** 0.5) + 1, 2):
        b2 = p - a * a
        b = int(math.isqrt(b2))
        if b * b == b2 and b % 2 == 0:
            return a, b
    raise AssertionError(p)


# ------------------------------------------------------- B₁,ψ₄ (от p, не от b)
_ind_cache = {}
_B_cache = {}


def ind_table(p: int):
    """(g, vals): индексы по НАИМЕНЬШЕМУ первообразному корню g:
    vals[v] = ind_g(v) mod 4 для v = 1..p−1. Кэш по p."""
    if p in _ind_cache:
        return _ind_cache[p]
    g = primitive_root(p)
    vals = {}
    v = 1
    for m in range(p - 1):
        vals[v] = m % 4
        v = v * g % p
    assert set(vals) == set(range(1, p)), f"p={p}: g={g} не первообразный?"
    _ind_cache[p] = (g, vals)
    return g, vals


def sigma2_of(p: int) -> int:
    """σ₂ := ψ₄(2)/i ∈ {±1} = +1 при ind_g(2) ≡ 1 (mod 4), −1 при ≡ 3.
    (2 — невычет при p ≡ 5 mod 8 ⟹ ind нечётный ⟹ ψ₄(2) = ±i.)"""
    _, vals = ind_table(p)
    m2 = vals[2]
    assert m2 in (1, 3), f"p={p}: ind_g(2) mod 4 = {m2} — не нечётный?"
    return 1 if m2 == 1 else -1


def compute_B(p: int):
    """(ReB, ImB, g): B₁,ψ₄ = (1/p)·Σ_{r=1}^{p−1} ψ₄(r)·r, где
    ψ₄(x) = i^{ind_g(x) mod 4}, g — наименьший первообразный корень.
    Кэш: B зависит от p (и конвенции g), НЕ от основания периода."""
    if p in _B_cache:
        return _B_cache[p]
    g, vals = ind_table(p)
    pB_re = pB_im = 0
    for r in range(1, p):
        m = vals[r]
        if m == 0:
            pB_re += r
        elif m == 2:
            pB_re -= r
        elif m == 1:
            pB_im += r
        else:
            pB_im -= r
    assert pB_re % p == 0 and pB_im % p == 0, f"p={p}: B₁,ψ₄ ∉ (1/p)ℤ[i]?"
    out = (pB_re // p, pB_im // p, g)
    _B_cache[p] = out
    return out


# ------------------------------------------------- анализ одной базы (half)
def analyze_base_half(b: int, ps: list, LIMIT: int, P_FULL: int):
    """Половина-рептенды b, p ≡ 5 (mod 8), p < LIMIT."""
    t0 = time.time()
    ps5 = [p for p in ps if p % 8 == 5]
    half = []
    for p in ps5:
        if pow(b, (p - 1) // 2, p) != 1:      # (b/p) = −1 ⟹ ord ∤ (p−1)/2
            continue
        if order_of(b, p) == (p - 1) // 2:
            half.append(p)

    _emit(f"\n===== BASE b = {b}: half-рептенды p ≡ 5 (mod 8), "
          f"ord_{b}(p) = (p−1)/2, p < {LIMIT} =====")
    _emit(f"кандидатов p ≡ 5 mod 8: {len(ps5)};  half: {len(half)}")
    if not half:
        return half

    # остатки p mod (8b-условие Лежандра) для справки
    _emit(f"half p: {half}")

    rows = []
    n_QR_ok = n_NQR_ok = n_tot = 0
    bad = []
    for p in half:
        T = (p - 1) // 2
        X1 = alt_sum(period_digits(1, p, T, b))
        X2 = alt_sum(period_digits(2, p, T, b))
        ReB, ImB, g = compute_B(p)
        assert legendre(b, p) == 1 and pow(b, T, p) == 1
        # half ⟹ ind_g(b) ≡ 2 (mod 4) ⟹ ψ₄(b) = −1 (прямая проверка по
        # определению ψ₄; здесь же контроль конвенции g)
        _, vals = ind_table(p)
        mb = vals[b % p]
        assert mb == 2, f"p={p} b={b}: ind_g(b) mod 4 = {mb} != 2 (не half?)"
        sig2 = sigma2_of(p)      # σ₂ = ψ₄(2)/i ∈ {±1}
        assert X1 == (b + 1) * ReB, \
            f"p={p} b={b}: X1={X1} != {b+1}·ReB={ (b+1)*ReB }"
        assert X2 == (b + 1) * ImB * sig2, \
            f"p={p} b={b}: X2={X2} != {b+1}·σ₂·ImB={ (b+1)*sig2*ImB }"
        # G9-версия X2 = (b+1)·ImB верна ровно при σ₂ = +1
        assert X1 != 0 and X2 != 0, f"p={p} b={b}: X1 или X2 = 0"
        h = class_number_4p(p)
        a, bb = sum_of_two_squares(p)
        m2 = ReB * ReB + ImB * ImB          # Re² + Im²
        assert m2 % 2 == 0
        m = m2 // 2
        # ---- проверка структуры по всем n (полный перебор, p < P_FULL) ----
        dlog = {}
        v = 1
        for s in range(T):
            dlog[v] = s
            v = v * b % p
        assert set(dlog) == {n for n in range(1, p) if legendre(n, p) == 1}
        inv2 = pow(2, p - 2, p)
        p_QR_ok = p_NQR_ok = 0
        bad_p = []
        if p < P_FULL:
            for n in range(1, p):
                Xn = alt_sum(period_digits(n, p, T, b))
                if legendre(n, p) == 1:
                    s = dlog[n]
                    pred = X1 if s % 2 == 0 else -X1
                    if Xn == pred:
                        p_QR_ok += 1
                    else:
                        bad_p.append(("QR", n, Xn, pred))
                else:
                    s = dlog[n * inv2 % p]
                    pred = X2 if s % 2 == 0 else -X2
                    if Xn == pred:
                        p_NQR_ok += 1
                    else:
                        bad_p.append(("NQR", n, Xn, pred))
            n_tot += p - 1
        else:
            # выборка: по 20 случайных сдвигов на каждый класс + n = 1..20
            rng = random.Random(20260908 + p + b)
            checks = list(range(1, 21)) + \
                [pow(b, s, p) for s in
                 rng.sample(range(T), min(20, T))] + \
                [(2 * pow(b, s, p)) % p for s in
                 rng.sample(range(T), min(20, T))]
            for n in checks:
                Xn = alt_sum(period_digits(n, p, T, b))
                if legendre(n, p) == 1:
                    s = dlog[n]
                    pred = X1 if s % 2 == 0 else -X1
                    if Xn == pred:
                        p_QR_ok += 1
                    else:
                        bad_p.append(("QR", n, Xn, pred))
                else:
                    s = dlog[n * inv2 % p]
                    pred = X2 if s % 2 == 0 else -X2
                    if Xn == pred:
                        p_NQR_ok += 1
                    else:
                        bad_p.append(("NQR", n, Xn, pred))
            n_tot += len(checks)
        n_QR_ok += p_QR_ok
        n_NQR_ok += p_NQR_ok
        if bad_p:
            bad.append((p, bad_p[:5]))
        rows.append((p, T, X1, X2, ReB, ImB, h, a, bb, m, g,
                     p_QR_ok, p_NQR_ok, sig2))

    # ---------------- таблица ----------------
    hdr = (f"{'p':>5} {'T':>4} | {'X1':>7} {'X2':>7} | {'ReB':>5} {'ImB':>5}"
           f" {'σ₂':>2} | {'h(−4p)':>6} | {'a':>4} {'b':>4} | {'m':>6}"
           f" | {'QR':>5} {'NQR':>5}")
    _emit(hdr)
    for (p, T, X1, X2, ReB, ImB, h, a, bb, m, g, qo, no_, sig2) in rows:
        _emit(f"{p:>5} {T:>4} | {X1:>7} {X2:>7} | {ReB:>5} {ImB:>5}"
              f" {sig2:>+2} | {h:>6} | {a:>4} {bb:>4} | {m:>6}"
              f" | {qo:>5} {no_:>5}")

    # ---------------- итоги базы ----------------
    n_sig_plus = sum(1 for r in rows if r[13] == 1)
    _emit(f"\n-- итоги b = {b} --")
    _emit(f"X(1/P) = {b+1}·ReB: {len(rows)}/{len(rows)} совпадений, "
          f"ReB = 0: {sum(1 for r in rows if r[4] == 0)}")
    _emit(f"X(2/P) = {b+1}·σ₂·ImB (σ₂ = ψ₄(2)/i): {len(rows)}/{len(rows)} "
          f"совпадений, ImB = 0: {sum(1 for r in rows if r[5] == 0)}")
    _emit(f"из них σ₂ = +1 (G9-версия X(2/P) = {b+1}·ImB без знака): "
          f"{n_sig_plus}/{len(rows)};  σ₂ = −1: {len(rows) - n_sig_plus} "
          f"({[r[0] for r in rows if r[13] == -1]})")
    _emit(f"QR: X(n)=(-1)^s·X1: {n_QR_ok}/{n_tot} проверенных n "
          f"(полный перебор при p < {P_FULL}, иначе выборка)")
    _emit(f"NQR: X(n)=(-1)^s·X2: {n_NQR_ok}/{n_tot}; нарушений: "
          f"{sum(len(x[1]) for x in bad)}")
    # Re²+Im², чётность, связь с h(−4p)
    h2s = [r[6] // 2 for r in rows]
    _emit(f"Re²+Im² = 2m: m целое нечётное у "
          f"{sum(1 for r in rows if r[9] % 2 == 1)}/{len(rows)}; "
          f"h(−4p) чётное у {sum(1 for r in rows if r[6] % 2 == 0)}/{len(rows)}")
    eq = [(r[0], r[9], r[6] // 2) for r in rows if r[9] == r[6] // 2]
    _emit(f"m = h(−4p)/2: {len(eq)}/{len(rows)}: {eq}")
    if rows:
        _emit(f"m vs h/2 (примеры, Fraction m/(h/2)): "
              f"{[(r[0], str(Fraction(r[9], r[6] // 2))) for r in rows[:12]]}")
    _emit(f"время базы: {time.time() - t0:.2f} с\n")
    return rows


# ------------------------------------------------------- вакуум b = 2
def analyze_vacuum_b2(ps, LIMIT):
    """Ветка p ≡ 5 (mod 8) для b = 2: half-рептендов НЕТ (вакуум)."""
    t0 = time.time()
    _emit(f"\n===== BASE b = 2: ветка p ≡ 5 (mod 8) — вакуум =====")
    ps5 = [p for p in ps if p % 8 == 5]
    half = []
    for p in ps5:
        if pow(2, (p - 1) // 2, p) == 1 and order_of(2, p) == (p - 1) // 2:
            half.append(p)
    _emit(f"p ≡ 5 mod 8, p < {LIMIT}: {len(ps5)} шт")
    _emit(f"half-рептенды (ord_2 = (p−1)/2): {len(half)}  <-- ВАКУУМ")
    # (2/p) = −1 для всех: контроль
    n_neg = sum(1 for p in ps5 if legendre(2, p) == -1)
    _emit(f"контроль: (2/p) = −1 у {n_neg}/{len(ps5)} (p ≡ 5 mod 8 ⟹ всегда) "
          f"⟹ 2^((p−1)/2) ≡ −1 ⟹ ord_2 ∤ (p−1)/2 ⟹ half невозможен")
    ords = {}
    for p in ps5:
        o = order_of(2, p)
        ords[o] = ords.get(o, 0) + 1
    full = sum(1 for p in ps5 if order_of(2, p) == p - 1)
    _emit(f"распределение ord_2 (p ≡ 5 mod 8): ord_2 = p−1 у {full}, "
          f"ord_2 < p−1 у {len(ps5) - full}")
    small = sorted((p, order_of(2, p)) for p in ps5
                   if order_of(2, p) < p - 1)
    _emit(f"примеры ord_2 < p−1 (опровергают буквальное 'ord_2 = p−1', "
          f"но не half-невозможность): {small[:8]}")

    # контраст: какие half-случаи b = 2 вообще бывают
    _emit(f"\n-- контраст: half b = 2 бывает только при p ≡ ±1 mod 8 --")
    for r in (1, 7):
        cands = [p for p in ps if p % 8 == r and p >= 7 and
                 pow(2, (p - 1) // 2, p) == 1 and
                 order_of(2, p) == (p - 1) // 2]
        _emit(f"half b=2, p ≡ {r} mod 8: {len(cands)} шт: {cands[:24]}{'...' if len(cands) > 24 else ''}")
        if r == 1 and cands:
            # X(1/P) = 0 по Миди (T ≡ 0 mod 4) — подтверждение
            z = 0
            ex = []
            for p in cands[:40]:
                T = (p - 1) // 2
                X1 = alt_sum(period_digits(1, p, T, 2))
                if X1 == 0:
                    z += 1
                else:
                    ex.append((p, X1))
            _emit(f"  из них X(1/P) = 0 (Миди, T ≡ 0 mod 4): "
                  f"{z}/{min(40, len(cands))} проверено, нарушений: {ex[:3]}")
        if r == 7 and cands:
            nz = 0
            ex = []
            for p in cands[:40]:
                T = (p - 1) // 2
                X1 = alt_sum(period_digits(1, p, T, 2))
                if X1 != 0:
                    nz += 1
                    if len(ex) < 5:
                        ex.append((p, X1))
            _emit(f"  X(1/P) ≠ 0 у {nz}/{min(40, len(cands))} (T нечётно, "
                  f"ветка Girstmair ψ₂ p ≡ 3 mod 4, вне G9), примеры: {ex}")
    _emit(f"время: {time.time() - t0:.2f} с\n")


# ------------------------------------------------------------------ main
def main():
    global _emit
    argv = sys.argv[1:]
    LIMIT = 10000
    P_FULL = 3000
    out_file = None
    i = 0
    while i < len(argv):
        if argv[i] == "--out":
            pth = argv[i + 1]
            out_file = Path(pth) if "/" in pth or pth.startswith(".") \
                else BASE / pth
            i += 2
        else:
            try:
                LIMIT = int(argv[i])
            except ValueError:
                LIMIT = 10000
                P_FULL = int(argv[i])
            i += 1
    if len([a for a in argv if a.isdigit()]) == 2:
        digs = [a for a in argv if a.isdigit()]
        LIMIT, P_FULL = int(digs[0]), int(digs[1])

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
    _emit(f"# half_numerator_wide.py  bases 10/3 (half p≡5 mod 8, X≠0-ветка), "
          f"b=2: вакуум;  p < {LIMIT};  полный n-перебор при p < {P_FULL}")
    _emit(f"# простых p < {LIMIT}: {len(ps)};  время: {time.time() - t_all:.2f} с")
    _emit(f"# конвенция ψ₄: g = НАИМЕНЬШИЙ первообразный корень; "
          f"ψ₄(x) = i^{{ind_g(x) mod 4}} (как x_alt_half_full, p=13: ψ₄(2^j)=i^j)")

    # сверка счётчика h(−4p) с classnos_ref.csv (простые p ≤ 199)
    ref = {}
    try:
        for ln in (BASE / "classnos_ref.csv").read_text(encoding="utf-8").splitlines():
            ln = ln.strip()
            if not ln or ln.startswith("#"):
                continue
            a, b = ln.split(",")
            ref[int(a)] = int(b)
    except Exception as e:
        _emit(f"# classnos_ref.csv не прочитан: {e}")
    ok = tot = 0
    badref = []
    for pp, hh in sorted(ref.items()):
        if pp >= 2 and all(pp % d for d in range(2, int(pp ** 0.5) + 1)) \
                and pp <= 199 and pp % 4 == 1:
            tot += 1
            if class_number_4p(pp) == hh:
                ok += 1
            else:
                badref.append((pp, class_number_4p(pp), hh))
    _emit(f"# сверка h(−4p) с classnos_ref.csv (простые p ≡ 1 mod 4, p ≤ 199): "
          f"{ok}/{tot} совпало" + (f", расхождения {badref}" if badref else ""))

    # ---- b = 10 (как G9, шире) ----
    rows10 = analyze_base_half(10, ps, LIMIT, P_FULL)
    # ---- b = 3 ----
    rows3 = analyze_base_half(3, ps, LIMIT, P_FULL)
    # ---- b = 2: вакуум ----
    analyze_vacuum_b2(ps, LIMIT)

    # ---- кросс-база и Re²+Im² ----
    _emit("===== КРОСС-БАЗА: p, half сразу в b = 10 и b = 3 =====")
    p10 = {r[0] for r in rows10}
    p3 = {r[0] for r in rows3}
    both = sorted(p10 & p3)
    _emit(f"p ∈ half(10) ∩ half(3), p < {LIMIT}: {len(both)} шт: {both}")
    for p in both:
        row10 = next(r for r in rows10 if r[0] == p)
        row3 = next(r for r in rows3 if r[0] == p)
        assert row10[4:6] == row3[4:6], f"p={p}: ReB/ImB разошлись!"
        assert row10[13] == row3[13], f"p={p}: σ₂ разошёлся?!"
        _emit(f"  p={p}: ReB={row10[4]} ImB={row10[5]} σ₂={row10[13]:+d} "
              f"(общие, ψ₄ не зависит от b): X1(10)={row10[2]} = 11·ReB ✓, "
              f"X1(3)={row3[2]} = 4·ReB ✓, X2(10)={row10[3]} = 11·σ₂·ImB ✓, "
              f"X2(3)={row3[3]} = 4·σ₂·ImB ✓")

    _emit("\n===== Re² + Im² и h(−4p) (объединённый корпус half p, X ≠ 0) =====")
    seen = {}
    for rows in (rows10, rows3):
        for r in rows:
            seen.setdefault(r[0], r)
    data = sorted(seen.values(), key=lambda r: r[0])
    _emit(f"всего различных half p (b=10 ∪ b=3): {len(data)}")
    for r in data:
        p, T, X1, X2, ReB, ImB, h, a, bb, m, g, *_ = r
        m2 = 2 * m
        h2 = h // 2
        _emit(f"  p={p:>5}: ReB={ReB:>5} ImB={ImB:>5} | Re²+Im²={m2:>6} "
              f"= 2·{m:>4} | h(−4p)={h:>4} = 2·{h2:>3} | m/(h/2)={str(Fraction(m, h2)):>6}"
              f" | (a,b)=({a},{bb})")
    m_odd = sum(1 for r in data if r[9] % 2 == 1)
    _emit(f"итог: Re²+Im² целое чётное у {len(data)}/{len(data)}; "
          f"m = (Re²+Im²)/2 нечётное у {m_odd}/{len(data)}; "
          f"m = h(−4p)/2 у {sum(1 for r in data if r[9] == r[6] // 2)}/{len(data)}")
    _emit(f"# всего за {time.time() - t_all:.2f} с")
    if fout:
        fout.close()


if __name__ == "__main__":
    main()
