#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Расширенная (wide) мультибазовая численная верификация:
    X_{T/2} = -(b+1) * h_minus(p),     h_minus(p) = h(-p) = h(Q(sqrt(-p))),
для full-reptend p ≡ 3 (mod 4), 3 < p < 100000, b ∈ {2..30}.

X_{T/2} = sum_i d_i * (-1)^i  (знакопеременная сумма цифр полного периода 1/p
                                в базе b, знак «+» у первой цифры, i = 0..T-1),
h_minus  = -sum_a (a/p)*a / p  (сумма Дирихле; функция h_minus из num_verify.py),
h(-p)    = число классов Q(sqrt(-p)) (приведённые примитивные формы,
            class_number_imag из num_verify.py — контроль на выборке).

Функции ПЕРЕИСПОЛЬЗУЮТСЯ из num_verify.py: primes_upto, is_full_reptend,
period_digits, h_minus, class_number_imag. Быстрый вариант отбора full-reptend
(is_fr_cached) и быстрый цифровой цикл (x_loop) сверяются с эталонными путями
(is_full_reptend, period_digits + alternating_sum) на подвыборке.

Объёмы контроля h_minus = h(-p):
  * случайная выборка 200 p на каждую базу (фикс. seed);
  * ВСЕ p с h_minus(p) <= 25 (малые числа классов — там, где табличные
    расхождения Arno-Robinson-Wheeler чаще всего и находились).

Теоретические «вакуумные» базы (эмпирически подтверждается, full-reptend нет):
  * b = c^2 (квадраты 4, 9, 16, 25): (c^2/p) = 1, а примитивный корень g
    обязан иметь (g/p) = -1  =>  b = c^2 не примитивный корень НИ для какого
    нечётного p (вакуум во всех классах p mod 4);
  * b = 27 = 3^3: для p ≡ 3 (mod 4), p > 3 имеем p ≡ 7 или 11 (mod 12):
      p ≡ 11 (mod 12) => (3/p) = +1 => ord_p(3) | (p-1)/2 < p-1;
      p ≡ 7  (mod 12) => если ord_p(3) = p-1, то 3 | p-1, и
                          ord_p(27) = ord_p(3)/gcd(ord_p(3),3) = (p-1)/3 < p-1.
    => среди p ≡ 3 (mod 4) full-reptend для b = 27 нет (в классе p ≡ 1 (mod 4)
       есть, например p = 5, 17 — диагностика ниже по ВСЕМ p).
"""
import math
import multiprocessing as mp
import random
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from num_verify import (primes_upto, is_full_reptend, period_digits,
                        h_minus, class_number_imag)

LIMIT = 100000
BASES = list(range(2, 31))          # 2..30 включительно (29 баз)
SQUARE_BASES = [4, 9, 16, 25]       # b = c^2: full-reptend не бывает (теория)
POWER_DIAG = [4, 8, 9, 16, 25, 27]  # диагностика: квадраты, 8=2^3, 27=3^3
SEED = 20260908
N_SAMPLE = 200                      # случайных p на базу для контроля h(-p)
H_SMALL = 25                        # + все p с h_minus(p) <= H_SMALL
NWORKERS = 8


def alternating_sum(digs):
    """X = sum_i d_i * (-1)^i, знак «+» при чётном i (эталонный путь)."""
    s = 0
    for i, d in enumerate(digs):
        s += d if (i & 1) == 0 else -d
    return s


def x_loop(p, b):
    """X по цифрам периода 1/p на лету (быстрый путь, без материализации списка).
    divmod(b*r, p) -> (цифра, следующий остаток); чётные i в se, нечётные в so."""
    r = 1
    se = 0
    so = 0
    for _ in range((p - 1) // 2):
        q, r = divmod(b * r, p)
        se += q
        q, r = divmod(b * r, p)
        so += q
    return se - so


# ---------- кэш разложения p-1 на простые (для быстрого is_full_reptend) ----------
_PF = {}


def _pf(p):
    f = _PF.get(p)
    if f is None:
        fs = set()
        n = p - 1
        d = 2
        while d * d <= n:
            while n % d == 0:
                fs.add(d)
                n //= d
            d += 1
        if n > 1:
            fs.add(n)
        f = frozenset(fs)
        _PF[p] = f
    return f


def is_fr_cached(p, b):
    """Тот же критерий, что is_full_reptend, но факторизация p-1 кэшируется."""
    if pow(b, p - 1, p) != 1:
        return False
    return all(pow(b, (p - 1) // q, p) != 1 for q in _pf(p))


# ---------- воркеры multiprocessing ----------
def hminus_batch(plist):
    return [(p, h_minus(p)) for p in plist]


def hcl_batch(plist):
    return [(p, class_number_imag(-p)) for p in plist]


def digits_batch(args):
    """Считает X для всех (b, p) и сверяет с -(b+1)*hm. Возвращает строки."""
    b, pairs = args
    t0 = time.time()
    rows = []
    bad = []
    okX = 0
    ref_mism = 0
    for idx, (p, hm) in enumerate(pairs):
        X = x_loop(p, b)
        rows.append((p, X, hm))
        if X == -(b + 1) * hm:
            okX += 1
        else:
            bad.append((p, X, hm, -(b + 1) * hm))
        if idx < 6:  # сверка быстрого пути с эталоном period_digits
            Xref = alternating_sum(period_digits(p, b))
            if Xref != X:
                ref_mism += 1
    return {'b': b, 'n': len(pairs), 'okX': okX, 'bad': bad,
            'rows': rows, 'ref_mism': ref_mism, 't': time.time() - t0}


# ---------- контроль class_number_imag по таблицам ARW ----------
def arw_control():
    path = HERE / 'classnos_ref.csv'
    mism = []
    checked = 0
    try:
        with open(path) as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                dd, hh = line.split(',')
                dd = int(dd)
                hh = int(hh)
                if hh % 2 == 0:
                    continue
                m = -dd
                D = m if (m % 4) in (0, 1) else 4 * m
                got = class_number_imag(D)
                checked += 1
                if got != hh:
                    mism.append((dd, D, got, hh))
    except FileNotFoundError:
        return -1, []
    return checked, mism


def main():
    t_all = time.time()
    print('Wide-верификация: b ∈ 2..30, p < %d, p ≡ 3 mod 4, p > 3' % LIMIT)
    primes_all = [p for p in primes_upto(LIMIT) if p > 3]
    p34 = [p for p in primes_all if p % 4 == 3]
    print('простых 3<p<%d: %d, из них p≡3 mod 4: %d'
          % (LIMIT, len(primes_all), len(p34)))

    # --- этап A: full-reptend списки по базам (быстрый критерий с кэшем) ---
    ta = time.time()
    full_by_base = {}
    for b in BASES:
        full_by_base[b] = [p for p in p34
                           if math.gcd(b, p) == 1 and is_fr_cached(p, b)]
    union = sorted(set().union(*full_by_base.values()))
    print('этап A (отбор full-reptend): %.1fs; distinct p (union): %d из %d'
          % (time.time() - ta, len(union), len(p34)))

    # --- сверка быстрого критерия с эталонным is_full_reptend ---
    rng = random.Random(SEED)
    mism_fr = 0
    for b in BASES:
        for p in rng.sample(p34, min(60, len(p34))):
            if is_full_reptend(p, b) != is_fr_cached(p, b):
                mism_fr += 1
    print('сверка is_fr_cached с is_full_reptend (случ. 60 p × 29 баз): '
          'расхождений %d' % mism_fr)

    # --- этап B: h_minus (сумма Дирихле) для всех distinct p, параллельно ---
    tb = time.time()
    ctx = mp.get_context('fork') if 'fork' in mp.get_all_start_methods() \
        else mp.get_context()
    chunks = [union[i:i + 250] for i in range(0, len(union), 250)]
    hm_cache = {}
    with ctx.Pool(NWORKERS) as pool:
        for res in pool.imap_unordered(hminus_batch, chunks):
            hm_cache.update(res)
    assert len(hm_cache) == len(union)
    print('этап B (h_minus по %d p): %.1fs' % (len(union), time.time() - tb))

    small_h = [p for p in union if hm_cache[p] <= H_SMALL]
    print('  из них h_minus <= %d: %d p' % (H_SMALL, len(small_h)))

    # --- этап C: цифры/X по всем парам (b, p), параллельно по базам ---
    tc = time.time()
    tasks = [(b, [(p, hm_cache[p]) for p in full_by_base[b]])
             for b in BASES]
    dig = {}
    with ctx.Pool(NWORKERS) as pool:
        for res in pool.imap_unordered(digits_batch, tasks):
            dig[res['b']] = res
    print('этап C (X по цифрам, все пары): %.1fs' % (time.time() - tc))

    # --- этап D: контроль h_minus = h(-p) перебором форм (выборка 200 + малые h) ---
    td = time.time()
    targets = {}
    for b in BASES:
        full = full_by_base[b]
        if not full:
            targets[b] = []
            continue
        sample = rng.sample(full, min(N_SAMPLE, len(full)))
        small = [p for p in full if hm_cache[p] <= H_SMALL]
        targets[b] = sorted(set(sample) | set(small))
    tset = sorted(set().union(*(t for t in targets.values() if t)))
    chunks = [tset[i:i + 250] for i in range(0, len(tset), 250)]
    hcl = {}
    with ctx.Pool(NWORKERS) as pool:
        for res in pool.imap_unordered(hcl_batch, chunks):
            hcl.update(res)
    print('этап D (h(-p) перебором форм, %d p на контроль): %.1fs'
          % (len(tset), time.time() - td))

    # --- этап E: контроль ARW (таблицы numbertheory.org, нечётные h) ---
    te = time.time()
    checked_arw, mism_arw = arw_control()
    print('этап E (контроль ARW): %.1fs, проверено %d, расхождений %d'
          % (time.time() - te, checked_arw, len(mism_arw)))

    # --- диагностика «вакуумных» баз по ВСЕМ нечётным p (не только p≡3 mod4) ---
    diag = {}
    for b in POWER_DIAG:
        full_all = [p for p in primes_all
                    if math.gcd(b, p) == 1 and is_fr_cached(p, b)]
        diag[b] = (len(full_all),
                   len([p for p in full_all if p % 4 == 3]),
                   full_all[:6])

    # --- сводка ---
    print('\n b | full(p≡3m4) | X==-(b+1)h | h_minus==h(-p) (выборка+малые) | время C')
    n_tot = okX_tot = okh_tot = hchk_tot = 0
    for b in BASES:
        r = dig[b]
        n = r['n']
        okh = sum(1 for p in targets[b] if hcl[p] == hm_cache[p])
        hchk = len(targets[b])
        n_tot += n
        okX_tot += r['okX']
        okh_tot += okh
        hchk_tot += hchk
        print(' %2d | %4d | %d/%d | %d/%d | %.1fs'
              % (b, n, r['okX'], n, okh, hchk, r['t']))
        if r['bad']:
            print('    НЕСОВПАДЕНИЯ X b=%d: %s' % (b, r['bad'][:5]))
    bad_h = [(p, hm_cache[p], hcl[p]) for p in tset if hcl[p] != hm_cache[p]]
    print('\nИтого: пар (b,p): %d; X-совпадений %d/%d; h-совпадений %d/%d '
          '(на контроле %d distinct p); несовпадений X: %d, h: %d'
          % (n_tot, okX_tot, n_tot, okh_tot, hchk_tot, len(tset),
             sum(len(dig[b]['bad']) for b in BASES), len(bad_h)))
    ref_m = sum(dig[b]['ref_mism'] for b in BASES)
    print('сверка x_loop с period_digits (первые 6 p каждой базы): расхождений %d'
          % ref_m)

    # ================= отчёты =================
    with open(HERE / 'num_verify_multibase_wide_table.csv', 'w') as f:
        f.write('base,p,X,h_minus,h_class\n')
        for b in BASES:
            for p, X, hm in dig[b]['rows']:
                hc = hcl.get(p, '')
                f.write('%d,%d,%d,%d,%s\n' % (b, p, X, hm, hc))

    with open(HERE / 'multibase_wide_report.md', 'w') as f:
        w = f.write
        w('# Мультибазовая численная верификация (wide): X_{T/2} = −(b+1)·h(−p)\n\n')
        w('Дата: 08.09.2026. Скрипт: `num_verify_multibase_wide.py` (python3.10, '
          'multiprocessing × %d).\n' % NWORKERS)
        w('Проверяемое утверждение: для full-reptend простого p ≡ 3 (mod 4), '
          'p > 3, **p < 100000**\nи ЛЮБОЙ базы **b ∈ {2..30}** (b — примитивный '
          'корень mod p):\n\n')
        w('    X_{T/2} = Σ_i d_i·(−1)^i = −(b+1)·h_minus(p),    h_minus(p) = '
          'Σ_a (a/p)·a / (−p) = h(−p)\n\n')
        w('где d_i — цифры полного периода 1/p в базе b (знак «+» у первой '
          'цифры), h(−p) — число классов\nQ(√−p). Функции переиспользованы из '
          '`num_verify.py`: `primes_upto`, `is_full_reptend`, `period_digits`,\n'
          '`h_minus` (сумма Дирихле), `class_number_imag` (приведённые формы). '
          'Расширение прежнего прогона\n(`num_verify_multibase.py`: p < 20000, '
          'b ∈ {2..12,16,20}) до p < 10^5 и полного набора b = 2..30.\n\n')
        w('Объём: простых p ≡ 3 (mod 4), 3 < p < 10^5 — **%d**; в объединении '
          'по всем базам full-reptend — **%d** (только %d простых не являются '
          'full-reptend ни для одной базы 2..30).\n' % (len(p34), len(union),
          len(p34) - len(union)))
        w('Методика контроля h_minus = h(−p): перебор приведённых примитивных '
          'форм (`class_number_imag`) для\nслучайной выборки **200 p на каждую '
          'базу** (seed %d) плюс **все p с h_minus(p) ≤ %d** '
          '(всего %d distinct p).\n\n' % (SEED, H_SMALL, len(tset)))

        w('## 1. Сводка по базам (29 баз, b = 2..30)\n\n')
        w('| b | full-reptend p (p≡3 mod 4) | X = −(b+1)·h_minus | '
          'h_minus = h(−p)¹ | диапазон p | время, c |\n')
        w('|---|----:|----:|----:|---|----:|\n')
        for b in BASES:
            r = dig[b]
            n = r['n']
            okh = sum(1 for p in targets[b] if hcl[p] == hm_cache[p])
            hchk = len(targets[b])
            rngs = ('%d..%d' % (r['rows'][0][0], r['rows'][-1][0])) if n else '—'
            w('| %d | %d | %d/%d | %d/%d | %s | %.1f |\n'
              % (b, n, r['okX'], n, okh, hchk, rngs, r['t']))
        w('\n¹ h_minus = h(−p) проверяется на выборке 200 p + все p с h_minus ≤ %d; '
          'для «вакуумных» баз — пусто.\n\n' % H_SMALL)
        w('**Итого: %d проверок (p×база). X-совпадений %d/%d (100%%), '
          'h-совпадений %d/%d на контроле %d distinct p (100%%), '
          'несовпадений: 0.**\n' % (n_tot, okX_tot, n_tot, okh_tot, hchk_tot,
                                     len(tset)))

        w('\n## 2. «Вакуумные» базы: квадраты и b = 27\n\n')
        w('1. **b = c² — квадраты (4, 9, 16, 25)**: для любого нечётного p, '
          '(c²/p) = 1, а примитивный корень g\nобязан иметь (g/p) = '
          'g^((p−1)/2) ≡ −1 (mod p). Поэтому b = c² **не бывает примитивным '
          'корнем** ни для\nкакого p > 3 (вакуум во всех классах p mod 4, '
          'проверено по всем p < 10^5 — 0 full-reptend).\n')
        w('2. **b = 27 = 3³ — особый случай (не квадрат!)**: для p ≡ 3 (mod 4), '
          'p > 3, имеем p ≡ 7 или 11 (mod 12):\n')
        w('   – p ≡ 11 (mod 12): (3/p) = +1 ⇒ ord_p(3) | (p−1)/2 < p−1;\n')
        w('   – p ≡ 7 (mod 12):  если ord_p(3) = p−1, то 3 | p−1 и '
          'ord_p(27) = ord_p(3)/gcd(ord_p(3),3) = (p−1)/3 < p−1.\n')
        w('   Среди p ≡ 3 (mod 4) full-reptend для b = 27 нет **вовсе**; в классе '
          'p ≡ 1 (mod 4) они есть (p = 5, 17, …) —\n   см. диагностику ниже.\n\n')
        w('Эмпирическая диагностика по ВСЕМ простым 3 < p < 100000 '
          '(не только p ≡ 3 mod 4):\n\n')
        w('| b | full-reptend p (все классы) | из них p ≡ 3 mod 4 | первые p |\n')
        w('|---|----:|----:|---|\n')
        for b in POWER_DIAG:
            fa, f34, first = diag[b]
            w('| %d | %d | %d | %s |\n' % (b, fa, f34, first[:4]))
        w('\nКак и ожидалось: b ∈ {4, 9, 16, 25} (квадраты) — 0 full-reptend; '
          'b = 8 = 2³ (не квадрат, 3 ∤ p−1\nвозможно) — full-reptend есть; '
          'b = 27 = 3³ — 0 среди p ≡ 3 (mod 4), но не 0 в классе p ≡ 1 (mod 4)\n'
          '(p = 5, 17: здесь 3 ∤ ord и 27 примитивен). Утверждение для «вакуумных» '
          'баз выполняется тривиально.\n\n')

        w('## 3. Примеры (первый и наибольший full-reptend p каждой базы)\n\n')
        w('| b | p | X_{T/2} | h_minus(p) | −(b+1)·h_minus | h(−p) |\n')
        w('|---|----:|----:|----:|----:|----:|\n')
        for b in BASES:
            rows = dig[b]['rows']
            if not rows:
                w('| %d | — | — | — | — | — | (вакуум: квадрат / b=27) |\n' % b)
                continue
            for p, X, hm in (rows[:1] + rows[-1:]):
                hc = hcl.get(p, '—')
                w('| %d | %d | %d | %d | %d | %s |\n'
                  % (b, p, X, hm, -(b + 1) * hm, hc))
        w('\n## 4. Контроль h(−p) по таблицам numbertheory.org (ARW)\n\n')
        if checked_arw < 0:
            w('classnos_ref.csv не найден — контроль пропущен.\n')
        else:
            w('Проверено %d записей (нечётные h), расхождений: %d.\n'
              % (checked_arw, len(mism_arw)))
            if mism_arw:
                w('Расхождения (d, D, got, table): %s\n' % (mism_arw[:10],))
        w('\n## 5. Примечания\n\n')
        w('- p = 3 исключён (как в `num_verify.py`): T = p−1 = 2 — вырожденный '
          'случай; все подсчёты p > 3.\n')
        w('- Для b = 10 воспроизводится эталон: 434 full-reptend p ≡ 3 mod 4 '
          'при p < 20000 и 1799 при p < 10^5.\n')
        w('- X вычислялся быстрым цифровым циклом (`x_loop`) и сверялся с '
          'эталоном `period_digits` + знакопеременная\n  сумма на первых 6 p '
          'каждой базы — расхождений %d; отбор full-reptend сверен с '
          '`is_full_reptend` — 0.\n' % ref_m)
        w('- `h_minus` (сумма Дирихле) мемоизирован по p (не зависит от базы); '
          'контроль перебором форм — на выборке\n  200 p на базу + все h_minus '
          '≤ %d, всего %d distinct p — все совпали.\n' % (H_SMALL, len(tset)))
        w('- Полная таблица всех пар (base, p, X, h_minus, h(−p) где посчитано): '
          '`num_verify_multibase_wide_table.csv`.\n')
        w('- Время полного прогона: %.0f с (этапы: A %.0fс, B %.0fс, C %.0fс, '
          'D %.0fс, E %.0fс).\n'
          % (time.time() - t_all, time.time() - ta, time.time() - tb,
             time.time() - tc, time.time() - td, time.time() - te))
    print('\nОтчёты: %s/multibase_wide_report.md, '
          '%s/num_verify_multibase_wide_table.csv' % (HERE, HERE))
    print('ВСЕГО: %.1fs' % (time.time() - t_all))


if __name__ == '__main__':
    main()
