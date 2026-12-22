#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
k234_wide.py — МАССОВАЯ численная проверка теорем DFT-3 (theorems.md, 07.09)
для k-х рептендов: T = ord_p(b) = (p-1)/k, T ≡ 2 (mod 4), k = 1,2,3,4,
а также леммы-телескопа (T ≡ 0 mod 4 ⟹ X_{T/2} = 0).

Расширение прошлых проверок (x_alt_mass_50k.py: базы 2..16, p < 5·10^4:
21311+21348+21348 OK) до p < 10^5 и баз b ∈ {2..30}.

Определения:
  период 1/p в базе b: цифры d_i = floor(b·r_i/p), r_i = b^i mod p, r_0 = 1,
  T = ord_p(b); X_{T/2} = Σ_{i=0}^{T-1} d_i·(−1)^i.

Телескоп остатков (T чётное): d_i = (b·r_i − r_{i+1})/p ⟹
      X = ((b+1)/p)·S_r,   S_r := Σ_{i=0}^{T-1} (−1)^i·r_i ,
  так что X вычисляется одним проходом по остаткам (без делений),
  и одновременно проверяется целочисленность ((b+1)·S_r ≡ 0 mod p).

Предсказания DFT-3 (ψ = характер порядка 2k, ψ(g) = e^{2πi/2k}, ψ(b) = −1;
X = (1/k)·Σ_{j=0}^{k−1} B₁,ψ^{1+2j}·(b − ψ(b)^{1+2j}) = (b+1)·C_k(p)):
  k=1 (full, p≡3 mod 4):  C₁ = B₁,χ₂ = −h(−p);   X = −(b+1)·h(−p)     [Дирихле/Гирстмайр]
  k=2 (half, p≡5 mod 8):  C₂ = Re B₁,ψ₄ = (S₄₀−S₄₂)/p;  X = (b+1)·(S₄₀−S₄₂)/p
  k=3 (p≡7 mod 12):       C₃ = (2Re B₁,ψ₆ − h(−p))/3;
                          X = (b+1)·(W₆ − h(−p)·p)/(3p),
                          W₆ := 2S₆₀+S₆₁−S₆₂−2S₆₃−S₆₄+S₆₅ = 2p·Re B₁,ψ₆
  k=4 (p≡9 mod 16):       C₄ = (Re B₁,ψ₈ + Re B₁,ψ₈³)/2 = (S₈₀−S₈₄)/p;
                          X = (b+1)·(S₈₀−S₈₄)/p
где S_{m,e} = Σ_{a: log_g a ≡ e (mod m)} a (по любому первообразному корню g;
√2-слагаемые Re B₁,ψ₈ и Re B₁,ψ₈³ сокращаются в сумме).

Все предсказания проверяются ЦЕЛОЧИСЛЕННО (числа Бернулли не нужны).

Запуск:  python3.10 k234_wide.py [LIM] [B_LO] [B_HI]
Пример:  python3.10 k234_wide.py 100000 2 30     # полная массовая проверка
         python3.10 k234_wide.py 6000 2 30       # быстрый тест
"""
import sys, time
import gmpy2

# ---------------------------------------------------------------- простые числа
def sieve(n):
    bs = bytearray(b'\x01') * (n + 1)
    bs[0:2] = b'\x00\x00'
    r = int(n ** 0.5)
    for i in range(2, r + 1):
        if bs[i]:
            bs[i * i::i] = b'\x00' * (((n - i * i) // i) + 1)
    return bs

def distinct_factors(n):
    """Простые делители n (по одному)."""
    f = []
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            f.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        f.append(m)
    return f

# ---------------------------------------------------------------- порядок и корни
def ord_mod(b, p, p1, fac):
    """ord_p(b) через факторизацию p−1 (быстро: ~log^2 p)."""
    e = p1
    for q in fac:
        while e % q == 0 and pow(b, e // q, p) == 1:
            e //= q
    return e

def prim_root(p, p1, fac):
    for g in range(2, p):
        if all(pow(g, p1 // q, p) != 1 for q in fac):
            return g
    return None

# ---------------------------------------------------------------- h(−p), Дирихле
def h_neg_p(p):
    """p ≡ 3 mod 4: h(Q(√−p)) = −(1/p)·Σ_{a=1}^{p−1} (a/p)·a."""
    s = 0
    for a in range(1, p):
        s += int(gmpy2.jacobi(a, p)) * a
    return -s // p

# ---------------------------------------------------------------- классы по log_g
def class_sums_multi(p, g, mods):
    """S_{m,e} = Σ_{e' ≡ e (mod m), 0≤e'<p−1} g^{e'}  для m ∈ mods."""
    acc = {m: [0] * m for m in mods}
    r = 1
    for e in range(p - 1):
        for m in mods:
            acc[m][e % m] += r
        r = (r * g) % p
    return acc

# ---------------------------------------------------------------- X по остаткам
def s_alt(b, p, T):
    """S_r = Σ_{i=0}^{T−1} (−1)^i·r_i (r_i = b^i mod p), T чётное."""
    m = b % p
    r = 1
    s = 0
    i = 0
    while i < T:
        s += r
        r = (r * m) % p
        s -= r
        r = (r * m) % p
        i += 2
    return s

# ---------------------------------------------------------------- main
def run(LIM, B_LO, B_HI, verbose=True):
    bases = list(range(B_LO, B_HI + 1))
    bs = sieve(LIM)
    stats = {(k, b): [0, 0] for k in (1, 2, 3, 4) for b in bases}   # [cnt, ok]
    st_tel = {b: [0, 0] for b in bases}
    cnt_by_k = {1: 0, 2: 0, 3: 0, 4: 0}
    char_fail = []     # нарушение целочисленности редукций (не должно быть)
    int_fail = []      # (b+1)*S_r не делится на p (не должно быть)
    fails = []         # контрпримеры к формулам
    div_check = {"k2": [0, 0], "k3": [0, 0], "k4": [0, 0]}  # [ok, bad] делимости
    t0 = time.time()
    n_p = 0
    t_char = 0.0
    t_x = 0.0

    for p in range(7, LIM + 1):
        if not bs[p]:
            continue
        n_p += 1
        p1 = p - 1
        fac = distinct_factors(p1)
        tests = []               # (b, T, kind), kind = 1/2/3/4 или 'tel'
        need_h = False
        need_mods = set()
        for b in bases:
            if b % p == 0:
                continue
            T = ord_mod(b, p, p1, fac)
            if T & 1:
                continue
            if T % 4 == 0:                        # лемма-телескоп (k ≤ 12, как в x_alt_mass_50k)
                if p1 // T <= 12:
                    tests.append((b, T, 'tel'))
                continue
            k = p1 // T                           # T ≡ 2 (mod 4)
            if k == 1:
                tests.append((b, T, 1)); need_h = True
            elif k == 2:
                tests.append((b, T, 2)); need_mods.add(4)
            elif k == 3:
                tests.append((b, T, 3)); need_h = True; need_mods.add(6)
            elif k == 4:
                tests.append((b, T, 4)); need_mods.add(8)
            # k > 4 — вне области проверки
        if not tests:
            continue

        # ---- предсказатели для этого p
        h = None
        S = None
        if need_h:
            t1 = time.time()
            h = h_neg_p(p)
            t_char += time.time() - t1
        if need_mods:
            g = prim_root(p, p1, fac)
            t1 = time.time()
            S = class_sums_multi(p, g, need_mods)
            t_char += time.time() - t1

        for (b, T, kind) in tests:
            t1 = time.time()
            Sr = s_alt(b, p, T)
            t_x += time.time() - t1
            prod = (b + 1) * Sr
            X, rem = divmod(prod, p)
            if rem:
                int_fail.append((p, b, T, Sr))
                continue

            if kind == 'tel':
                st_tel[b][0] += 1
                if X == 0:
                    st_tel[b][1] += 1
                else:
                    fails.append((p, b, T, 'tel', X, 0))
                continue

            # целочисленные предсказания: сравниваем ПЕРЕКРЁСТНО X·den == (b+1)·num
            # (промежуточная константа C_k = num/den может быть дробной при p | (b+1);
            #  целочисленность X гарантирована теоремой)
            if kind == 1:                       # X = -(b+1)·h(-p)
                stats[(kind, b)][0] += 1
                cnt_by_k[kind] += 1
                if X == -(b + 1) * h:
                    stats[(kind, b)][1] += 1
                else:
                    fails.append((p, b, T, kind, X, -(b + 1) * h))
            elif kind == 2:                     # X = (b+1)·(S₄₀−S₄₂)/p
                num = S[4][0] - S[4][2]
                stats[(kind, b)][0] += 1
                cnt_by_k[kind] += 1
                if X * p == (b + 1) * num:
                    stats[(kind, b)][1] += 1
                else:
                    fails.append((p, b, T, kind, X, (b + 1) * num / p))
            elif kind == 3:                     # X = (b+1)·(W₆−h·p)/(3p)
                W6 = 2 * S[6][0] + S[6][1] - S[6][2] - 2 * S[6][3] - S[6][4] + S[6][5]
                num = W6 - h * p
                stats[(kind, b)][0] += 1
                cnt_by_k[kind] += 1
                if X * (3 * p) == (b + 1) * num:
                    stats[(kind, b)][1] += 1
                else:
                    fails.append((p, b, T, kind, X, (b + 1) * num / (3 * p)))
            else:                               # kind == 4: X = (b+1)·(S₈₀−S₈₄)/p
                num = S[8][0] - S[8][4]
                stats[(kind, b)][0] += 1
                cnt_by_k[kind] += 1
                if X * p == (b + 1) * num:
                    stats[(kind, b)][1] += 1
                else:
                    fails.append((p, b, T, kind, X, (b + 1) * num / p))

    dt = time.time() - t0
    return dict(stats=stats, st_tel=st_tel, fails=fails, char_fail=char_fail,
                int_fail=int_fail, div_check=div_check, cnt_by_k=cnt_by_k,
                dt=dt, t_char=t_char, t_x=t_x, n_p=n_p)

def fmt_report(res, LIM, B_LO, B_HI, bases):
    L = []
    L.append("# DFT-3 (theorems.md): МАССОВАЯ проверка формул k = 1,2,3,4")
    L.append("")
    L.append(f"- диапазон: простые p < **{LIM}** (p ≥ 7), базы b ∈ {{{B_LO}..{B_HI}}}, "
             f"k-е рептенды T = ord_p(b) = (p−1)/k, T ≡ 2 (mod 4)")
    L.append("- метод: X_{T/2} = Σ d_i·(−1)^i считается по остаткам "
             f"(X = (b+1)·S_r/p), предсказания DFT-3 — целочисленные редукции "
             "через h(−p) и классы S_{m,e} (обобщённые числа Бернулли не нужны)")
    L.append("")
    stats, st_tel = res["stats"], res["st_tel"]
    names = {1: "k=1 full p≡3 mod4:  X = −(b+1)·h(−p)",
             2: "k=2 half p≡5 mod8:  X = (b+1)·Re B₁,ψ₄",
             3: "k=3 p≡7 mod12:      X = (b+1)(2Re B₁,ψ₆ − h(−p))/3",
             4: "k=4 p≡9 mod16:      X = (b+1)(Re B₁,ψ₈+Re B₁,ψ₈³)/2"}
    tot = {k: [0, 0] for k in (1, 2, 3, 4)}
    for k in (1, 2, 3, 4):
        c = sum(stats[(k, b)][0] for b in bases)
        o = sum(stats[(k, b)][1] for b in bases)
        tot[k] = [c, o]
    # ---- сводка по k
    L.append("## 1. Сводка по k (все базы вместе)")
    L.append("")
    L.append("| k | формула | #проверок | совпадений |")
    L.append("|---|---------|----------:|-----------:|")
    for k in (1, 2, 3, 4):
        c, o = tot[k]
        L.append(f"| {k} | `{names[k]}` | {c} | {o} |")
    c_tel = sum(st_tel[b][0] for b in bases)
    o_tel = sum(st_tel[b][1] for b in bases)
    L.append(f"| — | лемма-телескоп T≡0 (mod 4) (k≤12): X = 0 | {c_tel} | {o_tel} |")
    allc = sum(tot[k][0] for k in (1, 2, 3, 4)) + c_tel
    allo = sum(tot[k][1] for k in (1, 2, 3, 4)) + o_tel
    L.append(f"| **Σ** | | **{allc}** | **{allo}** |")
    L.append("")
    # ---- таблица (k, b)
    L.append("## 2. Таблица (k, b): #p / совпадения")
    L.append("")
    hdr = "| b |" + "|".join(f" k={k} " for k in (1, 2, 3, 4)) + "|"
    L.append(hdr)
    L.append("|---|" + "---|" * 4)
    for b in bases:
        cells = []
        for k in (1, 2, 3, 4):
            c, o = stats[(k, b)]
            s = f"{o}/{c}" if c else "—"
            if c and o != c:
                s = f"**{o}/{c}** 🔥"
            cells.append(s)
        L.append(f"| {b} | " + " | ".join(cells) + " |")
    L.append("")
    L.append("| b | k=1 | k=2 | k=3 | k=4 | телескоп |")
    L.append("|---|-----|-----|-----|-----|----------|")
    for b in bases:
        cells = [f"{stats[(k,b)][1]}/{stats[(k,b)][0]}" if stats[(k,b)][0] else "—"
                 for k in (1, 2, 3, 4)]
        c, o = st_tel[b]
        cells.append(f"{o}/{c}" if c else "—")
        L.append(f"| {b} | " + " | ".join(cells) + " |")
    L.append("")
    # ---- контрпримеры
    L.append("## 3. Контрпримеры и аномалии")
    L.append("")
    if not res["fails"] and not res["char_fail"] and not res["int_fail"]:
        L.append("**Контрпримеров нет.** Все проверки сошлись.")
    else:
        for f in res["fails"][:200]:
            L.append(f"- FAIL p={f[0]} b={f[1]} T={f[2]} kind={f[3]}: "
                     f"X={f[4]}, pred={f[5]}")
        for f in res["char_fail"][:50]:
            L.append(f"- CHAR-FAIL p={f[0]} b={f[1]} k={f[2]}: числитель {f[3]} "
                     f"не делится на {f[4]} (редукция нецелая)")
        for f in res["int_fail"][:50]:
            L.append(f"- INT-FAIL p={f[0]} b={f[1]} T={f[2]}: (b+1)·S_r = {f[3]} "
                     f"не делится на p (X не целое по телескопу)")
        L.append("")
        L.append(f"(показаны первые нарушения; всего fails={len(res['fails'])}, "
                 f"char={len(res['char_fail'])}, int={len(res['int_fail'])})")
    L.append("")
    L.append("## 4. Технические детали")
    L.append("")
    L.append(f"- простых в диапазоне: {res['n_p']}")
    L.append(f"- время счёта: {res['dt']:.1f} c  (из них character-часть "
             f"{res['t_char']:.1f} c, X-циклы {res['t_x']:.1f} c)")
    L.append("- сравнение перекрёстное: X·den == (b+1)·num (дробные C_k при "
             "p | (b+1) допустимы и корректно сокращаются через (b+1))")
    L.append("- скрипт: ath/lean/k234_wide.py (расширение x_alt_mass_50k.py: "
             "p<5·10^4, b 2..16 было 21311+21348+21348 OK)")
    return "\n".join(L) + "\n"

if __name__ == "__main__":
    LIM = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
    B_LO = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    B_HI = int(sys.argv[3]) if len(sys.argv) > 3 else 30
    bases = list(range(B_LO, B_HI + 1))
    print(f"k234_wide: LIM={LIM}, bases {B_LO}..{B_HI}", flush=True)
    res = run(LIM, B_LO, B_HI)
    report = fmt_report(res, LIM, B_LO, B_HI, bases)
    print(report, flush=True)
    # краткая сводка в stdout (для быстрого взгляда)
    print("\n=== КРАТКО ===", flush=True)
    for k in (1, 2, 3, 4):
        c, o = res["cnt_by_k"][k], sum(res["stats"][(k, b)][1] for b in bases)
        print(f"k={k}: {o}/{c}", flush=True)
    ct = sum(res["st_tel"][b][0] for b in bases)
    ot = sum(res["st_tel"][b][1] for b in bases)
    print(f"tel: {ot}/{ct}", flush=True)
    print(f"fails={len(res['fails'])} char={len(res['char_fail'])} int={len(res['int_fail'])}",
          flush=True)
    print(f"time: {res['dt']:.1f} s (char {res['t_char']:.1f}, X {res['t_x']:.1f})", flush=True)
