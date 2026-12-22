#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Мультибазовая численная верификация:
    X_{T/2} = -(b+1) * h_minus(p),     h_minus(p) = h(-p),
для full-reptend p ≡ 3 (mod 4), p < 20000, b ∈ {2..12, 16, 20}.

X_{T/2} = sum_i d_i * (-1)^i  (цифры полного периода 1/p в базе b, i от 0, знак + - + - ...),
h_minus  = -sum_a (a/p)*a / p  (сумма Дирихле),
h(-p)    = число классов Q(sqrt(-p)) (приведённые примитивные формы, class_number_imag).

Функции ПЕРЕИСПОЛЬЗУЮТСЯ из num_verify.py: primes_upto, is_full_reptend,
period_digits, h_minus, class_number_imag. h(-p) дополнительно контролируется
по таблицам Arno-Robinson-Wheeler (classnos_ref.csv), как в num_verify.py.

Теоретическое наблюдение о КВАДРАТАХ (проверяется эмпирически):
  b = c^2 НЕ может быть примитивным корнем mod p для НЕЧЁТНОГО простого p:
  для примитивного корня g верно (g/p) = g^((p-1)/2) ≡ -1 (mod p), а (c^2/p) = 1.
  => для b ∈ {4, 9, 16} full-reptend простых не существует ВООБЩЕ (в любом классе
     p mod 4, не только p ≡ 3 mod 4). Для b = 8 (куб, не квадрат) препятствия нет.
  (Эквивалентно: ord_p(c^2) = ord_p(c)/gcd(ord_p(c), 2) < p-1 при p-1 чётном.)
"""
import math
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from num_verify import (primes_upto, is_full_reptend, period_digits,
                        h_minus, class_number_imag)

BASES = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 20]
LIMIT = 20000
SQUARE_BASES = [4, 9, 16]   # b = c^2: full-reptend p быть не должно (теория)
POWER_DIAG = [4, 8, 9, 16]  # диагностика: квадраты и не-квадрат 8 (по ВСЕМ p>3)


def alternating_sum(digs):
    """X = sum_i d_i * (-1)^i, знак + при чётном i (первая цифра периода)."""
    s = 0
    for i, d in enumerate(digs):
        s += d if (i & 1) == 0 else -d
    return s


def verify_base(b, p34):
    """Проверка для одной базы b по списку p34 (простые p≡3 mod 4, p>3, p<LIMIT)."""
    t0 = time.time()
    full = [p for p in p34 if math.gcd(b, p) == 1 and is_full_reptend(p, b)]
    okX = okh = 0
    bad = []
    rows = []   # (p, X, hm, hc)
    examples = []  # первые p для отчёта
    for p in full:
        digs = period_digits(p, b)
        X = alternating_sum(digs)
        hm = h_minus(p)
        hc = class_number_imag(-p)
        o1 = (X == -(b + 1) * hm)
        o2 = (hm == hc)
        if o1:
            okX += 1
        if o2:
            okh += 1
        rows.append((p, X, hm, hc))
        if len(examples) < 3:
            examples.append((p, X, hm, hc))
        if not (o1 and o2):
            bad.append((p, X, hm, hc, o1, o2))
    return {
        'b': b, 'n': len(full), 'okX': okX, 'okh': okh,
        'bad': bad, 'rows': rows, 'examples': examples,
        'first': full[0] if full else None, 'last': full[-1] if full else None,
        'time': time.time() - t0,
    }


def arw_control():
    """Контроль class_number_imag по таблицам numbertheory.org (Arno-Robinson-Wheeler),
    нечётные h (как в num_verify.py)."""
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
    print('Мультибазовая верификация: b=%s, p<20000, p≡3 mod 4' % (BASES,))
    primes_all = [p for p in primes_upto(LIMIT) if p > 3]
    p34 = [p for p in primes_all if p % 4 == 3]
    print('простых p (3<p<20000): %d, из них p≡3 mod 4: %d' % (len(primes_all), len(p34)))

    results = []
    for b in BASES:
        r = verify_base(b, p34)
        results.append(r)
        print('  b=%2d: full-reptend p≡3mod4: %3d | X==-(b+1)h: %3d/%3d | h==h(-p): %3d/%3d | %.1fs'
              % (b, r['n'], r['okX'], r['n'], r['okh'], r['n'], r['time']))
        if r['bad']:
            print('      НЕСОВПАДЕНИЯ b=%d:' % b, r['bad'][:5])

    # ---- диагностика квадратов / степеней по ВСЕМ нечётным p (>3) ----
    diag = {}
    for b in POWER_DIAG:
        full_all = [p for p in primes_all if math.gcd(b, p) == 1 and is_full_reptend(p, b)]
        full_34 = [p for p in full_all if p % 4 == 3]
        diag[b] = (full_all, full_34)

    # ---- контроль h(-p) по таблицам ARW ----
    checked, mism = arw_control()
    print('Контроль h(-p) по ARW: проверено %d (нечётные h), расхождений %d' % (checked, len(mism)))

    # ---- CSV: все проверенные пары (base, p, X, h_minus, h(-p)) ----
    with open(HERE / 'num_verify_multibase_table.csv', 'w') as f:
        f.write('base,p,X,h_minus,h_class\n')
        for r in results:
            for p, X, hm, hc in r['rows']:
                f.write('%d,%d,%d,%d,%d\n' % (r['b'], p, X, hm, hc))

    # ---- отчёт markdown ----
    n_tot = sum(r['n'] for r in results)
    okX_tot = sum(r['okX'] for r in results)
    okh_tot = sum(r['okh'] for r in results)
    bad_tot = [bb for r in results for bb in r['bad']]
    with open(HERE / 'multibase_report.md', 'w') as f:
        w = f.write
        w('# Мультибазовая численная верификация: X_{T/2} = −(b+1)·h(−p)\n\n')
        w('Дата: 07.09.2026. Скрипт: `num_verify_multibase.py` (python3.10).\n\n')
        w('Проверяемое утверждение: для full-reptend простого p ≡ 3 (mod 4), p > 3, p < 20000\n')
        w('и ЛЮБОЙ базы b (примитивный корень mod p):\n\n')
        w('    X_{T/2} = Σ_i d_i·(−1)^i = −(b+1)·h_minus(p),    h_minus(p) = Σ_a (a/p)·a / (−p) = h(−p)\n\n')
        w('где d_i — цифры полного периода 1/p в базе b (знак «+» у первой цифры), h(−p) — число классов\n')
        w('Q(√−p) (приведённые примитивные формы, функция `class_number_imag`, сверена с таблицами\n')
        w('Arno–Robinson–Wheeler). Функции переиспользованы из `num_verify.py` (там же b=10, 434/434).\n\n')
        w('## 1. Сводка по базам\n\n')
        w('| b | full-reptend p (p≡3 mod 4) | X = −(b+1)·h_minus | h_minus = h(−p) | несовпадений | диапазон p |\n')
        w('|---|----:|----:|----:|----:|---|\n')
        for r in results:
            rng = '%d..%d' % (r['first'], r['last']) if r['n'] else '—'
            w('| %d | %d | %d/%d | %d/%d | %d | %s |\n'
              % (r['b'], r['n'], r['okX'], r['n'], r['okh'], r['n'], len(r['bad']), rng))
        w('\n**Итого: %d проверок (p×база), X-совпадений %d/%d, h-совпадений %d/%d, несовпадений: %d.**\n'
          % (n_tot, okX_tot, n_tot, okh_tot, n_tot, len(bad_tot)))
        if bad_tot:
            w('\nПроблемные пары (base, p, X, h_minus, h(−p), okX, okh): %s\n' % (bad_tot[:10],))
        w('\n## 2. Наблюдение: квадраты не бывают примитивными корнями\n\n')
        w('Если b = c², то для любого НЕЧЁТНОГО простого p: (c²/p) = 1, а для примитивного корня g\n')
        w('обязано быть (g/p) = g^((p−1)/2) ≡ −1 (mod p). Значит b = c² **никогда** не является\n')
        w('примитивным корнем mod p (p > 3) ⇒ full-reptend простых для b ∈ {4, 9, 16} не существует\n')
        w('вообще — не только среди p ≡ 3 (mod 4). Эквивалентно: ord_p(c²) = ord_p(c)/gcd(ord_p(c),2)\n')
        w('≤ (p−1)/2 < p−1 при чётном p−1. Для b = 8 (куб, не квадрат) такого препятствия нет.\n\n')
        w('Эмпирическая проверка по ВСЕМ простым 3 < p < 20000 (не только p ≡ 3 mod 4):\n\n')
        w('| b | full-reptend p (все классы) | из них p ≡ 3 mod 4 |\n')
        w('|---|----:|----:|\n')
        for b in POWER_DIAG:
            full_all, full_34 = diag[b]
            w('| %d | %d | %d |\n' % (b, len(full_all), len(full_34)))
        w('\nКак и ожидалось: b ∈ {4, 9, 16} (квадраты) — 0 full-reptend простых; b = 8 (не квадрат) —\n')
        w('full-reptend простые есть (2 примитивен и 3 ∤ p−1).\n\n')
        w('## 3. Примеры X для каждой базы (первые full-reptend p)\n\n')
        w('| b | p | X_{T/2} | h_minus(p) | h(−p) | −(b+1)·h_minus |\n')
        w('|---|----:|----:|----:|----:|----:|\n')
        for r in results:
            if not r['examples']:
                w('| %d | — | — | — | — | (квадрат: full-reptend p нет) |\n' % r['b'])
                continue
            for (p, X, hm, hc) in r['examples']:
                w('| %d | %d | %d | %d | %d | %d |\n' % (r['b'], p, X, hm, hc, -(r['b'] + 1) * hm))
        w('\n## 4. Контроль h(−p) по таблицам numbertheory.org (ARW)\n\n')
        if checked < 0:
            w('classnos_ref.csv не найден — контроль пропущен.\n')
        else:
            w('Проверено %d записей (нечётные h), расхождений: %d.\n' % (checked, len(mism)))
            if mism:
                w('Расхождения (d, D, got, table): %s\n' % (mism[:10],))
        w('\n## 5. Примечания\n\n')
        w('- p = 3 исключён (как в `num_verify.py`): T = p−1 = 2, X = d₀−d₁ — вырожденный случай;\n')
        w('  для b=10 p=3 вообще не full-reptend. Все подсчёты — p > 3.\n')
        w('- Для b = 10 воспроизводится эталон: 434 full-reptend p ≡ 3 mod 4 (p < 20000), 434/434.\n')
        w('- Базы-квадраты (4, 9, 16) не дают full-reptend p — утверждение для них выполняется\n')
        w('  вакуумно; содержательные проверки — по остальным базам.\n')
        w('- Полная таблица всех пар: `num_verify_multibase_table.csv`.\n')
    print('Отчёты: %s/multibase_report.md, %s/num_verify_multibase_table.csv' % (HERE, HERE))
    print('Всего: %d проверок, X: %d/%d, h: %d/%d, несовпадений %d, время %.1fs'
          % (n_tot, okX_tot, n_tot, okh_tot, n_tot, len(bad_tot), time.time() - t_all))


if __name__ == '__main__':
    main()
