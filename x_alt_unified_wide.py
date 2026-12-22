#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
x_alt_unified_wide.py — МАССОВАЯ верификация общей теоремы DFT-3 (B₁,χ-формул)
для k-х рептендов. Расширение численной проверки «64007» (x_alt_mass_50k.py,
p<5·10⁴, базы 2..16) до p<10⁵, базы 2..30.

Задача G2 (ROADMAP_MULTIMACHINE.md, блок G). Машина M2.
Файл-цель: ath/lean/x_alt_unified_wide.py; отчёт: ath/lean/x_alt_unified_wide_report.md.

---------------------------------------------------------------------------
МАТЕМАТИКА (theorems.md DFT-3, ath/docs/x_alt_theorem_proof.md)
---------------------------------------------------------------------------
p — простое, b — база (gcd(b,p)=1), T = ord_p(b), k = (p−1)/T (k-й рептенд),
d_i — цифры периода 1/p (d_i = ⌊b·r_i/p⌋, r_i = b^i mod p),
X_{T/2} = Σ_{i=0}^{T−1} d_i·(−1)^i — знакопеременная сумма цифр.

1) Миди-телескоп: если T ≡ 0 (mod 4) (и T чётно), то X_{T/2} = 0 (любой k).

2) Общая формула (T ≡ 2 (mod 4)): пусть g — первообразный корень mod p,
   ψ = ψ_{2k} — характер порядка 2k, ψ(g) = ζ_{2k} = e^{2πi/(2k)}.
   Тогда ψ(b) = −1 (лемма: a ≡ k mod 2k) и
        X_{T/2} = (1/k)·Σ_{j=0}^{k−1} B₁,ψ^{1+2j}·(b − ψ(b)^{1+2j})
                = ((b+1)/k)·Σ_{j=0}^{k−1} B₁,ψ^{1+2j},      B₁,χ = (1/p)·Σ_{r=1}^{p−1}χ(r)·r.
   Частные случаи (k=1..4), проверяемые отдельно в отчёте:
     k=1: X = −(b+1)·h(−p)                      (p≡3 mod 4)
     k=2: X = (b+1)·Re(B₁,ψ₄)                   (p≡5 mod 8)
     k=3: X = (b+1)·(2·Re(B₁,ψ₆) − h(−p))/3     (p≡7 mod 12)
     k=4: X = (b+1)·(Re(B₁,ψ₈) + Re(B₁,ψ₈³))/2  (p≡9 mod 16)

---------------------------------------------------------------------------
МЕТОД ПРОВЕРКИ
---------------------------------------------------------------------------
Для k ≤ 4 проверка ТОЧНАЯ (целочисленная, без float): S_m := Σ_{r< p} ψ^m(r)·r =
Σ_u Ck[u]·ζ_{2k}^{m·u}, Ck[u] = Σ_{e ≡ u (2k)} g^e — суммы по классам показателей.
Вектора коэффициентов ζ_{2k}^e в целочисленном базисе:
  k=1: ζ₂=−1, базис {1};   k=2: ζ₄=i, базис {1,i};
  k=3: ζ₆, ζ₆²=ζ₆−1, базис {1,ζ₆};   k=4: ζ₈, ζ₈⁴=−1, базис {1,ζ₈,ζ₈²,ζ₈³}.
Проверка: tot_vec = Σ_{j<k} S_vec[1+2j]; мнимые координаты == 0 и
          (b+1)·tot_vec[0] == k·p·X.    (ровно теорема, без округлений)

Для 5 ≤ k ≤ 12 проверка float (как в оригинале x_alt_mass_50k.py): та же формула
через cmath; допуск 1e-3. Охват «как в оригинале + k=1..4 недостающие».

Классы Ck[u] строятся одним проходом степеней g на p (аккумуляторы по e mod 2k
для каждого нужного k), после чего проверка — точная (k≤4) или float (k=5..12).
"""
import argparse
import cmath
import math
import multiprocessing as mp
import os
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent

# ----------------------------------------------------------------- базовые таблицы
# POWC[k][e] — целые коэффициенты разложения ζ_{2k}^e по базису (для k = 1..4)
POWC = {
    1: [[1 if e % 2 == 0 else -1] for e in range(2)],                 # ζ₂ = −1
    2: [[1, 0], [0, 1], [-1, 0], [0, -1]],                            # ζ₄ = i
    3: [[1, 0], [0, 1], [-1, 1], [-1, 0], [0, -1], [1, -1]],          # ζ₆, ζ₆²=ζ₆−1
    4: [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1],      # ζ₈, ζ₈⁴=−1
        [-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, -1]],
}
DIM = {1: 1, 2: 2, 3: 2, 4: 4}


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:n + 1:i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if sieve[i]]


def spf_upto(n):
    spf = list(range(n + 1))
    if n >= 1:
        spf[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def order_base(b, p, facs):
    """ord_p(b) через делители p−1 (facs — различные простые делители p−1)."""
    d = p - 1
    for q in facs:
        while d % q == 0 and pow(b, d // q, p) == 1:
            d //= q
    return d


def prim_root(p, facs):
    """Наименьший первообразный корень mod p (facs — делители p−1)."""
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in facs):
            return g
    raise ValueError('no prim root mod %d' % p)


def x_alt(b, p, T):
    """X_{T/2} = Σ d_i·(−1)^i, d_i — цифры периода 1/p в базе b.
    T чётно (все наши вызовы): пары цифр (d0 − d1)."""
    r = 1
    s = 0
    m = T // 2
    for _ in range(m):
        x0 = (b * r) // p
        r1 = (b * r) % p
        x1 = (b * r1) // p
        s += x0 - x1
        r = (b * r1) % p
    return s


def check_exact_k4(p, b, k, X, ck):
    """Точная проверка для k ≤ 4. ck[u] = Σ_{e≡u(2k)} g^e (u=0..2k−1)."""
    order = 2 * k
    dim = DIM[k]
    pw = POWC[k]
    total = [0] * dim
    for j in range(k):
        m = 1 + 2 * j
        for u in range(order):
            if ck[u]:
                coe = pw[(m * u) % order]
                for d in range(dim):
                    total[d] += ck[u] * coe[d]
    for d in range(1, dim):
        if total[d] != 0:
            return False
    return (b + 1) * total[0] == k * p * X


def check_float(p, b, k, X, ck, om_cache):
    """Float-проверка общей формулы (k = 5..12), как в x_alt_mass_50k.py.
    Возвращает (ok_total, ok_real_red)."""
    order = 2 * k
    om = om_cache[order]
    Bs = []
    tot = 0j
    for j in range(k):
        m = 1 + 2 * j
        B = 0j
        for u in range(order):
            if ck[u]:
                B += ck[u] * om ** ((m * u) % order)
        B /= p
        Bs.append(B)
        tot += B
    pred = (b + 1) * tot.real / k
    ok_total = abs(X - pred) < 1e-3
    # вещественная редукция (частные формулы из x_alt_theorem_proof.md)
    if k % 2 == 0:
        re_sum = sum(Bs[j].real for j in range(k // 2))
        pred2 = 2 * (b + 1) * re_sum / k
    else:
        re_sum = sum(Bs[j].real for j in range((k - 1) // 2))
        if p % 4 == 3:
            pred2 = (b + 1) * (2 * re_sum - h_neg_p(p)) / k
        else:
            pred2 = (b + 1) * 2 * re_sum / k
    ok_real = abs(X - pred2) < 1e-3
    return ok_total, ok_real


# h(−p) для вещественной редукции (p ≡ 3 mod 4), кэш по p в worker'е
_hcache = {}


def h_neg_p(p):
    v = _hcache.get(p)
    if v is None:
        half = (p - 1) // 2
        s = 0
        for a in range(1, half + 1):
            s += (a * a) % p
        v = half - (2 * s) // p
        _hcache[p] = v
    return v


def process_primes(plist, bases, maxk):
    """Обрабатывает список простых. Возвращает статистику и строки CSV."""
    facs_cache = {}
    om_cache = {o: cmath.exp(2j * math.pi / o) for o in (2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24)}
    stats = {
        'p_count': 0, 'tele': 0, 'tele_bad': 0, 'form': 0, 'form_bad': 0,
        'form_exact': 0, 'form_exact_bad': 0, 'form_float': 0, 'form_float_bad': 0,
        'real_bad': 0, 'psi_bad': 0,
    }
    byk = {}      # k -> число формульных пар (T≡2 mod 4)
    byk_bad = {}
    byb = {}      # b -> число формульных пар
    tele_byk = {}
    viol = []     # (b,p,k,T,X,kind,detail)
    rows = []     # CSV: b,p,k,T,X,kind,ok
    for p in plist:
        pm1 = p - 1
        facs = facs_cache.get(pm1)
        if facs is None:
            m = pm1
            fs = []
            d = 2
            while d * d <= m:
                if m % d == 0:
                    fs.append(d)
                    while m % d == 0:
                        m //= d
                d += 1
            if m > 1:
                fs.append(m)
            facs = fs
            facs_cache[pm1] = facs
        jobs = []      # (b, T, k, kind)
        need_char = False
        for b in bases:
            if b % p == 0:
                continue
            T = order_base(b, p, facs)
            k = pm1 // T
            if k > maxk or (T & 1):
                continue
            if T % 4 == 0:
                jobs.append((b, T, k, 'tele'))
            else:  # T ≡ 2 mod 4
                jobs.append((b, T, k, 'form'))
                need_char = True
        if not jobs:
            continue
        stats['p_count'] += 1
        # X для всех jobs
        Xs = {}
        for (b, T, k, kind) in jobs:
            X = x_alt(b, p, T)
            Xs[b] = X
            if kind == 'tele':
                stats['tele'] += 1
                tele_byk[k] = tele_byk.get(k, 0) + 1
                ok = (X == 0)
                if not ok:
                    stats['tele_bad'] += 1
                    viol.append((b, p, k, T, X, 'tele', 'X!=0'))
                rows.append((b, p, k, T, X, 'tele', 1 if ok else 0))
        if need_char:
            g = prim_root(p, facs)
            form_ks = sorted({k for (_, _, k, kind) in jobs if kind == 'form'})
            # Ck[u] = Σ_{e≡u(2k)} g^e (mod p-1 цикл), один проход на p
            accs = {k: [0] * (2 * k) for k in form_ks}
            ptrs = {k: 0 for k in form_ks}
            r = 1
            for _ in range(pm1):
                for k in form_ks:
                    accs[k][ptrs[k]] += r
                    q = ptrs[k] + 1
                    ptrs[k] = q if q < 2 * k else 0
                r = (r * g) % p
            for (b, T, k, kind) in jobs:
                if kind != 'form':
                    continue
                X = Xs[b]
                ck = accs[k]
                stats['form'] += 1
                byk[k] = byk.get(k, 0) + 1
                byb[b] = byb.get(b, 0) + 1
                if k <= 4:
                    stats['form_exact'] += 1
                    ok = check_exact_k4(p, b, k, X, ck)
                    if not ok:
                        stats['form_exact_bad'] += 1
                        stats['form_bad'] += 1
                        byk_bad[k] = byk_bad.get(k, 0) + 1
                        viol.append((b, p, k, T, X, 'form-exact', 'formula'))
                    rows.append((b, p, k, T, X, 'form', 1 if ok else 0))
                else:
                    stats['form_float'] += 1
                    ok_t, ok_r = check_float(p, b, k, X, ck, om_cache)
                    if not ok_t:
                        stats['form_float_bad'] += 1
                        stats['form_bad'] += 1
                        byk_bad[k] = byk_bad.get(k, 0) + 1
                        viol.append((b, p, k, T, X, 'form-float', 'formula'))
                    if not ok_r:
                        stats['real_bad'] += 1
                        viol.append((b, p, k, T, X, 'form-real', 'real-red'))
                    rows.append((b, p, k, T, X, 'form', 1 if ok_t else 0))
    stats['byk'] = byk
    stats['byk_bad'] = byk_bad
    stats['byb'] = byb
    stats['tele_byk'] = tele_byk
    return stats, viol, rows


def worker(args):
    plist, bases, maxk = args
    st, viol, rows = process_primes(plist, bases, maxk)
    return st, viol, rows


def merge_stats(dst, src):
    for key in ('p_count', 'tele', 'tele_bad', 'form', 'form_bad',
                'form_exact', 'form_exact_bad', 'form_float', 'form_float_bad',
                'real_bad', 'psi_bad'):
        dst[key] = dst.get(key, 0) + src.get(key, 0)
    for d, key in ((dst, 'byk'), (dst, 'byk_bad'), (dst, 'byb'), (dst, 'tele_byk')):
        for k, v in src.get(key, {}).items():
            d[key][k] = d[key].get(k, 0) + v
    return dst


def run(limit, bases, maxk, jobs, csv_path, quiet=False):
    t0 = time.time()
    primes = primes_upto(limit)
    primes = [p for p in primes if p >= 7]
    n_primes = len(primes)
    if jobs > 1 and n_primes > 200:
        chunks = []
        step = (n_primes + jobs - 1) // jobs
        for i in range(0, n_primes, step):
            chunks.append((primes[i:i + step], bases, maxk))
        with mp.Pool(jobs) as pool:
            res = pool.map(worker, chunks)
    else:
        res = [worker((primes, bases, maxk))]
    stats = {'byk': {}, 'byk_bad': {}, 'byb': {}, 'tele_byk': {}}
    viol = []
    for st, vi, _ in res:
        merge_stats(stats, st)
        viol.extend(vi)
    # CSV
    if csv_path:
        with open(csv_path, 'w') as f:
            f.write('base,p,k,T,X,kind,ok\n')
            for _, _, rows in res:
                for (b, p, k, T, X, kind, ok) in rows:
                    f.write('%d,%d,%d,%d,%d,%s,%d\n' % (b, p, k, T, X, kind, ok))
    dt = time.time() - t0
    # вывод
    lines = []
    L = lines.append
    L('Конфигурация: p < %d (p >= 7), базы %s, k <= %d, процессов %d'
      % (limit, _fmt_bases(bases), maxk, jobs))
    L('Простых в диапазоне: %d; с хотя бы одной проверкой: %d' % (n_primes, stats['p_count']))
    L('  Миди-телескоп (T≡0 mod 4, X=0): %d/%d OK' % (stats['tele'] - stats['tele_bad'], stats['tele']))
    L('  Общая формула DFT-3 (T≡2 mod 4): %d/%d OK' % (stats['form'] - stats['form_bad'], stats['form']))
    L('    из них k<=4 ТОЧНО: %d/%d OK' % (stats['form_exact'] - stats['form_exact_bad'], stats['form_exact']))
    L('    из них 5<=k<=%d float: %d/%d OK' % (maxk, stats['form_float'] - stats['form_float_bad'], stats['form_float']))
    if stats['real_bad']:
        L('  Вещественная редукция: НАРУШЕНИЙ %d' % stats['real_bad'])
    L('  Распределение формульных пар по k: %s' % (dict(sorted(stats['byk'].items())),))
    if stats['byk_bad']:
        L('  НАРУШЕНИЯ по k: %s' % (dict(sorted(stats['byk_bad'].items())),))
    L('  Распределение телескопных пар по k: %s' % (dict(sorted(stats['tele_byk'].items())),))
    if viol:
        L('НАРУШЕНИЯ (%d):' % len(viol))
        for v in viol[:25]:
            L('  %s' % (v,))
    else:
        L('НАРУШЕНИЙ: 0')
    L('Время: %.1f s' % dt)
    if csv_path:
        L('CSV: %s' % csv_path)
    out = '\n'.join(lines)
    print(out)
    return out, stats, viol, dt


def _fmt_bases(bases):
    if len(bases) == 1:
        return str(bases[0])
    return '%d..%d' % (bases[0], bases[-1])


def main(argv=None):
    ap = argparse.ArgumentParser(description='Массовая проверка DFT-3 (k-е рептенды)')
    ap.add_argument('--limit', type=int, default=100000)
    ap.add_argument('--bmin', type=int, default=2)
    ap.add_argument('--bmax', type=int, default=30)
    ap.add_argument('--maxk', type=int, default=12, help='максимальный номер рептенда k')
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--csv', type=str, default='')
    ap.add_argument('--quiet', action='store_true')
    a = ap.parse_args(argv)
    bases = list(range(a.bmin, a.bmax + 1))
    run(a.limit, bases, a.maxk, a.jobs, a.csv, a.quiet)


if __name__ == '__main__':
    main()
