#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
hlc_check.py — Задача G4 (ROADMAP_MULTIMACHINE.md, блок G, сл.2), машина M2.
«Проверка H-LC гипотезы (δ=0 ⟺ 4-отвода) на больших данных».

Файлы-цели: ath/lean/hlc_check.py (этот скрипт), ath/lean/hlc_check_report.md,
побочно ath/lean/hlc_check_data.csv (данные по каждому full-reptend P).

--------------------------------------------------------------------------------
МАТЕМАТИКА (ath/docs/theorems.md раздел III; CODE1_report.md §3.6/§4)
--------------------------------------------------------------------------------
full-reptend простое P в базе 2: T = ord_2(P) = P−1, m = T/2 = (P−1)/2.
Биты периода 1/P: s_0..s_{T−1}, s_i = (2·r_i) div P, r_0 = 1, r_{i+1} = 2 r_i mod P.
N(x) = Σ s_i x^i ∈ F₂[x], deg < T. LC = T − deg gcd(N, x^T+1) (x^T+1 = (x^m+1)²).
δ = (P+1)/2 − LC = m+1 − LC.

Факты (доказаны в CODE1_report §3.6): Миди-комплементарность s_{i+m} = 1−s_i
⟹ U(x) := (x^m+1)/(x+1) = Σ_{i<m} x^i делит N(x), откуда LC ≤ m+1 (теорема A),
δ ≥ 0; δ = 1 не бывает (теорема B, δ≥2 для всех исключений).

Гипотеза H-LC (theorems.md, раздел III): δ=0 ⟺ минимальный многочлен
последовательности m̃(x) = (x^T+1)/gcd(N,x^T+1) РОВНО q(x) = (x+1)(x^m+1)
(= x^{m+1}+x^m+x+1 — LFSR с 4 отводами {0,1,m,m+1}; рекурренция
s_n = s_{n−1} + s_{n−m} + s_{n−m−1} над F₂ для всех n ≥ m+1).
Замечание (теоретическое, проверяется численно): т.к. U | N всегда,
q(x) аннулирует период ВСЕГДА ⟹ рекурренция 4-отводов должна выполняться у
ВСЕХ full-reptend; различающий критерий — deg m̃ (m̃ | q всегда, δ>0 ⟺ m̃ ⊊ q,
собственный делитель q, deg m̃ = m+1−δ). Численная проверка устанавливает эти
факты на больших данных и считает контрпримеры обеих формулировок.

--------------------------------------------------------------------------------
МЕТОД
--------------------------------------------------------------------------------
* детекция full-reptend: для всех простых q | (P−1): 2^((P−1)/q) ≢ 1 (mod P)
  (SPF-факторизация P−1; pow-mod);
* битовый период: int B, bit i = s_i (деление в столбик, r<−2r mod P);
* прямая проверка рекурренции 4-отводов (масочная, O(1) на P):
  B2 = B | (B << T); diff = B2 ^ (B2<<1) ^ (B2<<m) ^ (B2<<(m+1));
  рекурренция ⟺ (diff & mask)==0, mask = биты n ∈ [m+1, 3m] (полный период
  величины f(n) = s_n+s_{n−1}+s_{n−m}+s_{n−m−1}, f T-периодична);
* комплементарность половинок (sanity): (B>>m) == ~(B & ((1<<m)−1)) в m битах;
* LC: gf2_gcd(N, x^T+1) на битовых int (метод code1_bm/nist_battery);
  δ = deg g − (m−1); g кратно U = (1<<m)−1 ⟹ δ = deg(g/U);
* минимальный многочлен m̃ = (x^T+1)/g (точное деление), сравнение с
  q = (x+1)(x^m+1) и проверка m̃ | q;
* верификация BM: для первых малых FR — классический Берлекэмп–Месси по 2T
  битам (2T даёт точную периодическую LC), сравнение (L, полином) с (LC, m̃).

Контрпримеры H-LC:
  c1: δ=0, но прямая рекурренция не выполняется;
  c2: рекурренция выполняется, но δ>0 (слабая форма «δ=0 ⟺ рекурренция»);
  c3: m̃ ≠ (x+1)(x^m+1) при δ=0, либо m̃ == q при δ>0 (сильная форма H-LC).
"""
import argparse
import csv
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------- решето/SPF
def spf_upto(n):
    """Наименьший простой делитель для всех i <= n (spf[0]=spf[1]=0)."""
    spf = list(range(n + 1))
    if n >= 1:
        spf[1] = 0
    i = 2
    while i * i <= n:
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
        i += 1
    return spf


def primes_odd_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:n + 1:i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(3, n + 1, 2) if sieve[i]]


def distinct_prime_factors(n, spf):
    """Различные простые делители n (n <= len(spf)-1)."""
    fs = []
    while n > 1:
        p = spf[n]
        fs.append(p)
        while n % p == 0:
            n //= p
    return fs


def is_full_reptend(P, spf):
    """ord_2(P) == P−1 ⟺ для всех простых q | P−1: 2^((P−1)/q) ≢ 1 mod P."""
    T = P - 1
    for q in distinct_prime_factors(T, spf):
        if pow(2, T // q, P) == 1:
            return False
    return True


# ---------------------------------------------------------------- период
def period_bits(P, T):
    """Биты s_0..s_{T−1} периода 1/P в базе 2 (s_i = (2·r_i) div P), int."""
    B = 0
    r = 1
    for i in range(T):
        rr = r << 1
        if rr >= P:
            B |= 1 << i
            r = rr - P
        else:
            r = rr
    return B


# ---------------------------------------------------------------- GF(2) полиномы
def gf2_deg(a):
    return a.bit_length() - 1


def gf2_mod(a, m):
    """a mod m над F₂ (a, m — int, бит i = коэффициент при x^i)."""
    dm = gf2_deg(m)
    da = gf2_deg(a)
    while da >= dm:
        a ^= m << (da - dm)
        da = gf2_deg(a)
    return a


def gf2_gcd(a, b):
    while b:
        a, b = b, gf2_mod(a, b)
    return a


def gf2_divmod(a, b):
    """(a//b, a mod b) над F₂; b != 0."""
    db = gf2_deg(b)
    q = 0
    da = gf2_deg(a)
    while da >= db:
        sh = da - db
        a ^= b << sh
        q |= 1 << sh
        da = gf2_deg(a)
    return q, a


def bm_lc_conn(bits):
    """Классический Берлекэмп–Месси над F₂ (как nist_battery.berlekamp_massey):
    возвращает (L, C) — сложность и полином связи (C[0]=1, младшие первыми)."""
    n = len(bits)
    C = [0] * (n + 1)
    B = [0] * (n + 1)
    C[0] = B[0] = 1
    L = 0
    m = -1
    for N in range(n):
        d = bits[N]
        for i in range(1, L + 1):
            d ^= C[i] & bits[N - i]
        if d:
            Tp = C[:]
            shift = N - m
            for i in range(len(C) - shift):
                if B[i]:
                    C[i + shift] ^= 1
            if 2 * L <= N:
                L = N + 1 - L
                m = N
                B = Tp
    return L, C[: L + 1]


def bits_to_int(bits):
    v = 0
    for i, b in enumerate(bits):
        if b:
            v |= 1 << i
    return v


# ---------------------------------------------------------------- проверка
def recurrence_holds(B, m, T):
    """Прямая (побитовая) проверка рекурренции 4-отводов
    s_n = s_{n−1} ^ s_{n−m} ^ s_{n−m−1} для всех n >= m+1 (бесконечной
    периодической последовательности): f(n) T-периодична ⟹ достаточно
    n ∈ [m+1, m+T] = [m+1, 3m]."""
    B2 = B | (B << T)
    diff = B2 ^ (B2 << 1) ^ (B2 << m) ^ (B2 << (m + 1))
    mask = ((1 << (2 * m)) - 1) << (m + 1)      # биты n = m+1 .. 3m
    return (diff & mask) == 0


def complementary_halves(B, m):
    """Midy: s_{i+m} == 1 − s_i для i = 0..m−1."""
    low = B & ((1 << m) - 1)
    high = (B >> m) & ((1 << m) - 1)
    return high == (low ^ ((1 << m) - 1))


def analyze_FR(P, B, do_poly=True):
    """LC, δ, min-полином, рекурренция для full-reptend P (T = P−1, m = T/2).
    Возвращает dict."""
    T = P - 1
    m = T // 2
    R = (1 << T) | 1                       # x^T + 1 = (x^m+1)^2
    U = (1 << m) - 1                       # (x^m+1)/(x+1) = 1+x+...+x^{m−1}
    q = (1 << (m + 1)) ^ (1 << m) ^ 3      # (x+1)(x^m+1) = x^{m+1}+x^m+x+1
                                           # (XOR: при m=1 члены x^m и x сливаются)
    res = dict(P=P, T=T, m=m)
    res["comp"] = complementary_halves(B, m)
    res["rec"] = recurrence_holds(B, m, T)
    if not do_poly:
        return res
    g = gf2_gcd(B, R)
    deg_g = gf2_deg(g)
    lc = T - deg_g
    delta = deg_g - (m - 1)                # = m+1 − LC
    res["lc"] = lc
    res["delta"] = delta
    res["g_eq_U"] = (g == U)               # ⟺ δ = 0
    mpoly, rem = gf2_divmod(R, g)          # минимальный многочлен
    assert rem == 0
    res["mpoly"] = mpoly
    res["mpoly_eq_q"] = (mpoly == q)
    res["mpoly_div_q"] = (gf2_mod(q, mpoly) == 0) if mpoly != 1 else (q == 0)
    return res


# ---------------------------------------------------------------- главный прогон
def run(limit, bm_first=40, progress_sec=10.0, csv_path=None):
    t_all = time.time()
    spf = spf_upto(limit)
    primes = primes_odd_upto(limit)
    fr_list = []
    t0 = time.time()
    # --- детекция full-reptend
    for P in primes:
        if is_full_reptend(P, spf):
            fr_list.append(P)
        if time.time() - t0 > 3.0:
            t0 = time.time()
            sys.stdout.write(
                f"\r[fr-detect] простых {P}/{limit}, FR {len(fr_list)}")
            sys.stdout.flush()
    sys.stdout.write(f"\r[fr-detect] готово: {len(fr_list)} FR ≤ {limit}   \n")

    # --- анализ каждого FR
    rows = []
    d_hist = {}
    cls = {3: [0, 0, 0, 0], 5: [0, 0, 0, 0]}   # mod8: n, n_d0, sum_delta_exc, max_delta
    worst = {0: (0, 0), 1: (0, 0)}             # (delta, P) максимумы по классам
    c1, c2, c3 = [], [], []
    bm_checked = 0
    bm_mismatch = []
    t_prev = time.time()
    t_gen = t_gcd = 0.0
    t_rows = time.time()
    for i, P in enumerate(fr_list):
        T = P - 1
        t0 = time.time()
        B = period_bits(P, T)
        t_gen += time.time() - t0
        t0 = time.time()
        r = analyze_FR(P, B)
        t_gcd += time.time() - t0
        rows.append(r)
        d_hist[r["delta"]] = d_hist.get(r["delta"], 0) + 1
        c8 = P % 8
        if c8 in cls:
            k = cls[c8]
            k[0] += 1
            if r["delta"] == 0:
                k[1] += 1
            else:
                k[2] += r["delta"]
                if r["delta"] > k[3]:
                    k[3] = r["delta"]
        # контрпримеры
        if r["delta"] == 0 and not r["rec"]:
            c1.append(P)
        if r["rec"] and r["delta"] > 0:
            c2.append(P)
        if (r["delta"] == 0 and not r["mpoly_eq_q"]) or \
           (r["delta"] > 0 and r["mpoly_eq_q"]):
            c3.append(P)
        # BM-верификация на первых малых FR
        if bm_checked < bm_first:
            twoT = 2 * T
            B2T = B | (B << T)
            bits = [(B2T >> j) & 1 for j in range(twoT)]
            L, C = bm_lc_conn(bits)
            Cint = bits_to_int(C)
            if L != r["lc"] or Cint != r["mpoly"]:
                bm_mismatch.append((P, L, r["lc"], Cint, r["mpoly"]))
            bm_checked += 1
        # прогресс
        if time.time() - t_prev > progress_sec:
            t_prev = time.time()
            el = time.time() - t_rows
            rate = (i + 1) / el if el > 0 else 0
            sys.stdout.write(
                f"\r[analyze] {i + 1}/{len(fr_list)} P={P} (δ=0: "
                f"{sum(1 for r0 in rows if r0['delta'] == 0)}, искл: "
                f"{len(rows) - sum(1 for r0 in rows if r0['delta'] == 0)}), "
                f"{rate:.1f} P/с, t_gen={t_gen:.0f}s t_gcd={t_gcd:.0f}s "
                f"wall={time.time() - t_all:.0f}s    ")
            sys.stdout.flush()
    sys.stdout.write("\r" + " " * 120 + "\r")
    wall = time.time() - t_all

    # ---- итог
    out = []
    out.append(f"=== H-LC CHECK (full-reptend, base 2) limit={limit} ===")
    out.append(f"FR простых: {len(fr_list)}; wall={wall:.1f}s "
               f"(генерация периодов {t_gen:.0f}s, gcd/анализ {t_gcd:.0f}s, "
               f"~{len(fr_list) / max(wall, 1e-9):.2f} P/с)")
    out.append(f"BM-верификация (2T бит, первые {bm_checked} FR): "
               f"совпадений {bm_checked - len(bm_mismatch)}/{bm_checked}, "
               f"рассинхронов {len(bm_mismatch)}")
    for mm in bm_mismatch[:5]:
        out.append(f"   BM mismatch P={mm[0]}: L {mm[1]} vs {mm[2]}")
    out.append("")
    out.append("δ-распределение (δ = (P+1)/2 − LC):")
    total = len(fr_list)
    n_d0 = sum(1 for r in rows if r["delta"] == 0)
    n_exc = total - n_d0
    out.append(f"  всего FR: {total};  δ=0: {n_d0} ({100.0 * n_d0 / total:.2f}%); "
               f"исключений δ>0: {n_exc} ({100.0 * n_exc / total:.2f}%)")
    for d in sorted(d_hist):
        out.append(f"  δ={d}: {d_hist[d]}")
    out.append(f"  δ=1: {d_hist.get(1, 0)} (теорема B: не встречается)")
    out.append("")
    out.append("Классы P mod 8 (все FR base 2 имеют P ≡ 3 или 5 mod 8):")
    for c8 in sorted(cls):
        n, n0, sd, mx = cls[c8]
        me = sd / (n - n0) if n - n0 else 0.0
        out.append(f"  P≡{c8} mod 8: n={n}, δ=0: {n0} "
                   f"({100.0 * n0 / n:.2f}%), исключений: {n - n0}, "
                   f"среднее δ по исключениям: {me:.2f}, max δ={mx}")
    out.append("")
    out.append("Контрпримеры:")
    out.append(f"  (c1) δ=0, но рекурренция НЕ выполняется: {len(c1)}"
               + (f" -> {c1[:20]}" if c1 else ""))
    out.append(f"  (c2) рекурренция выполняется, но δ>0 (слабая форма "
               f"«δ=0 ⟺ рекурренция»): {len(c2)}"
               + (f" -> первые: {c2[:15]}" if c2 else ""))
    out.append(f"  (c3) δ=0 & m̃≠(x+1)(x^m+1), либо δ>0 & m̃=(x+1)(x^m+1) "
               f"(сильная H-LC): {len(c3)}"
               + (f" -> {c3[:20]}" if c3 else ""))
    n_rec = sum(1 for r in rows if r["rec"])
    n_norec = sum(1 for r in rows if not r["rec"])
    n_nompolyq = sum(1 for r in rows if not r["mpoly_div_q"])
    out.append("")
    out.append("Структурные факты:")
    out.append(f"  рекурренция 4-отводов выполняется: {n_rec}/{total} "
               f"({100.0 * n_rec / total:.2f}%); НЕ выполняется: {n_norec}")
    out.append(f"  m̃ | (x+1)(x^m+1) (мин. многочлен делит 4-отводный): "
               f"{total - n_nompolyq}/{total}")
    out.append(f"  m̃ == (x+1)(x^m+1): {n_d0} (должно совпадать с δ=0)")
    out.append("")
    text = "\n".join(out)
    print(text)
    if csv_path:
        with open(csv_path, "w", newline="") as f:
            w = csv.writer(f)
            w.writerow(["P", "T", "m", "rec", "comp", "lc", "delta",
                        "mpoly_eq_q", "mpoly_div_q", "P_mod_8"])
            for r in rows:
                w.writerow([r["P"], r["T"], r["m"], int(r["rec"]),
                            int(r["comp"]), r["lc"], r["delta"],
                            int(r["mpoly_eq_q"]), int(r["mpoly_div_q"]),
                            r["P"] % 8])
        print(f"CSV: {csv_path} ({len(rows)} строк)")
    return rows, text


def main():
    ap = argparse.ArgumentParser(description="H-LC check, full-reptend base 2")
    ap.add_argument("--limit", type=int, default=100000,
                    help="верхняя граница P (по умолчанию 100000)")
    ap.add_argument("--bm-first", type=int, default=40,
                    help="сколько первых FR проверить BM по 2T битам")
    ap.add_argument("--csv", type=str,
                    default=os.path.join(HERE, "hlc_check_data.csv"))
    ap.add_argument("--no-csv", action="store_true")
    args = ap.parse_args()
    csvp = None if args.no_csv else args.csv
    run(args.limit, bm_first=args.bm_first, csv_path=csvp)


if __name__ == "__main__":
    main()
