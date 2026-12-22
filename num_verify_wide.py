#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""num_verify_wide.py — широкая мультибазовая численная верификация (блок G, сл.1).

Проверяемое утверждение: для full-reptend простого p (p>3) в базе b (2 <= b <= 30,
gcd(b,p)=1, ord_p(b) = T = p−1) знакопеременная сумма цифр полного периода 1/p

    X = Σ_{i=0}^{T−1} d_i·(−1)^i,   d_i = ⌊b·r_i/p⌋, r_{i+1} = (b·r_i) mod p, r_0 = 1,

равна  X = −(b+1)·h_minus(p),  где h_minus(p) = −(1/p)·Σ_{a=1}^{p−1} (a/p)·a
((a/p) — символ Лежандра: pow(a,(p−1)//2,p) == 1).

Диапазон: ВСЕ простые p < 100000, b = 2..30, обе ветви p mod 4:
  * p ≡ 3 (mod 4): h_minus(p) вычисляется численно (симметрия a ↔ p−a при
    (−1/p) = −1: S = Σ_{a≤(p−1)/2} (2a−p)·(a/p));
  * p ≡ 1 (mod 4): (−1/p) = 1 ⟹ Σ_a (a/p)·a = 0 тождественно, h_minus(p) = 0;
    проверка сводится к X == 0 (подтверждено прямым счётом на p < 3000 в
    num_verify_wide_probe.py: 2112/2112 пар).

Дополнительный контроль (алгебра длинного деления, БЕЗ теории символов):
X·p == (b+1)·A, A = Σ (−1)^i·r_i — обязательное тождество; проверяется на выборке
пар (каждая ~500-я) как ловушка ошибок извлечения цифр.

Производительность: multiprocessing (4 процесса) по чанкам простых; цифры периода —
«деление в столбик» с плоским циклом (q = b·r; d = q//p; r = q − d·p; два
аккумулятора Xp/Xo для чётных/нечётных индексов — без знаков и tuple-аллокаций);
h_minus(p) — лениво, один раз на p, numpy-векторизованный modpow по массиву a
(int64, квадраты < 10^10 < 2^63 — переполнения нет); для p < 4000 — прямой цикл pow.

Вывод: num_verify_wide.py, num_verify_wide_table.csv (p,b,T,X,hminus,ok — все
full-пары), num_verify_wide_report.md (методика, границы, counts, нарушения,
тайминги, регрессия p<20000 против multibase_report.md, свидетели Lean).
"""
import argparse
import sys
import time
from multiprocessing import Pool
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

try:
    from num_verify import primes_upto
except Exception:  # автономный режим
    def primes_upto(n):
        sieve = bytearray([1]) * (n + 1)
        sieve[0:2] = b'\x00\x00'
        for i in range(2, int(n ** 0.5) + 1):
            if sieve[i]:
                sieve[i * i:n + 1:i] = bytearray(len(range(i * i, n + 1, i)))
        return [i for i in range(n + 1) if sieve[i]]

BASES = list(range(2, 31))          # b = 2..30, 29 баз
LIMIT_DEFAULT = 100000
# регрессия: числа full-reptend p ≡ 3 (mod 4), p < 20000 из multibase_report.md (13 баз)
REF_20000_34 = {2: 421, 3: 356, 4: 0, 5: 449, 6: 414, 7: 417, 8: 250, 9: 0,
                10: 434, 11: 434, 12: 336, 16: 0, 20: 447}
# свидетели witness_hminus.lean (b=10): p=7,19,23 -> X = −11, −11, −33
WITNESS = [(7, -11, 1), (19, -11, 1), (23, -33, 3)]
SAMPLE_A = 500      # каждая SAMPLE_A-я full-пара дополнительно проверяется по A


def prime_factors(n):
    """Различные простые делители n (множество)."""
    fs = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            fs.add(d)
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fs.add(n)
    return fs


def is_full(p, b, facs):
    """ord_p(b) == p−1 (b — примитивный корень mod p); p простое, p∤b."""
    return all(pow(b, (p - 1) // q, p) != 1 for q in facs)


def h_minus_small(p):
    """h_minus(p) = −(1/p)·Σ_{a=1}^{p−1} (a/p)·a, прямое определение (p < 4000)."""
    s = 0
    e = (p - 1) // 2
    for a in range(1, p):
        s += a if pow(a, e, p) == 1 else -a
    assert s % p == 0, 'p=%d: S=%d not divisible by p' % (p, s)
    return -s // p


_NP = None


def _get_np():
    global _NP
    if _NP is None:
        import numpy as _n
        _NP = _n
    return _NP


def h_minus(p):
    """h_minus(p) для p ≡ 3 (mod 4), p >= 4000: numpy-векторизованный modpow,
    половинный диапазон a = 1..(p−1)/2 с весом (2a−p) (симметрия (p−a/p) = −(a/p)).
    Для p ≡ 1 (mod 4): 0 (тождество, см. докстринг)."""
    if p % 4 == 1:
        return 0
    if p < 4000:
        return h_minus_small(p)
    np = _get_np()
    e = (p - 1) // 2
    m = (p - 1) // 2
    a = np.arange(1, m + 1, dtype=np.int64)
    base = a.copy()
    res = np.ones(m, dtype=np.int64)
    ee = e
    while ee:
        if ee & 1:
            res = (res * base) % p
        ee >>= 1
        if ee:
            base = (base * base) % p
    # res ∈ {1, p−1}; p−1 == −1 mod p
    S = int(np.sum(np.where(res == 1, 2 * a - p, p - 2 * a)))
    assert S % p == 0, 'p=%d: S=%d not divisible by p' % (p, S)
    return -S // p


def period_walk(p, b):
    """X = Σ d_i·(−1)^i из цифр полного периода 1/p в базе b (T = p−1 шагов).
    Плоский цикл: чётные индексы в Xp, нечётные в Xo (знаки уже учтены)."""
    T = p - 1
    r = 1
    Xp = 0
    Xo = 0
    for _ in range(T >> 1):
        q = b * r
        d = q // p
        r = q - d * p
        Xp += d
        q = b * r
        d = q // p
        r = q - d * p
        Xo += d
    return Xp - Xo


def period_walk_A(p, b):
    """То же + A = Σ r_i·(−1)^i (для контрольного тождества X·p == (b+1)·A)."""
    T = p - 1
    r = 1
    Xp = 0
    Xo = 0
    Ap = 0
    Ao = 0
    for _ in range(T >> 1):
        Ap += r
        q = b * r
        d = q // p
        r = q - d * p
        Xp += d
        Ao += r
        q = b * r
        d = q // p
        r = q - d * p
        Xo += d
    return Xp - Xo, Ap - Ao


def worker(job):
    """Обработка чанка простых. Возвращает (rows, base_cnt, fullp, alg_bad, tot_bad).
    rows: (p, b, T, X, hminus) для каждой full-пары."""
    primes, bases = job
    rows = []
    base_cnt = {b: 0 for b in bases}
    fullp = 0
    alg_bad = 0
    tot_bad = 0
    pair_no = 0
    for p in primes:
        facs = prime_factors(p - 1)
        fb = [b for b in bases if (b % p != 0) and is_full(p, b, facs)]
        if not fb:
            continue
        fullp += 1
        hm = h_minus(p)
        for b in fb:
            pair_no += 1
            if pair_no % SAMPLE_A == 0:
                X, A = period_walk_A(p, b)
                if X * p != (b + 1) * A:
                    alg_bad += 1
            else:
                X = period_walk(p, b)
            ok = (X == -(b + 1) * hm)
            if not ok:
                tot_bad += 1
            rows.append((p, b, p - 1, X, hm))
            base_cnt[b] += 1
    return rows, base_cnt, fullp, alg_bad, tot_bad


def witnesses_ok():
    """Свидетели witness_hminus.lean: p = 7,19,23, b = 10: X = −11, −11, −33."""
    bad = []
    for p, Xexp, hmexp in WITNESS:
        X = period_walk(p, 10)
        if X != Xexp:
            bad.append(('X', p, X, Xexp))
        hm = h_minus(p)
        if hm != hmexp:
            bad.append(('hm', p, hm, hmexp))
    return bad


def main():
    t0 = time.time()
    ap = argparse.ArgumentParser()
    ap.add_argument('--limit', type=int, default=LIMIT_DEFAULT)
    ap.add_argument('--out', default='num_verify_wide')
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--no-write', action='store_true',
                    help='только посчитать (замер), файлы не писать')
    args = ap.parse_args()
    LIMIT = args.limit
    OUT = args.out

    wbad = witnesses_ok()
    print('свидетели b=10 (p=7,19,23): %s' % ('OK' if not wbad else wbad), flush=True)

    ps = [p for p in primes_upto(LIMIT) if p > 3]
    print('простых p (3 < p < %d): %d' % (LIMIT, len(ps)), flush=True)

    # ---- фаза 1: full-детекция + период + h_minus (лениво) ----
    t1 = time.time()
    nchunk = max(1, args.jobs * 8)
    chunks = []
    for i in range(nchunk):
        c = ps[i * len(ps) // nchunk:(i + 1) * len(ps) // nchunk]
        if c:
            chunks.append((c, BASES))
    rows_all = []
    base_cnt = {b: 0 for b in BASES}
    fullp = alg_bad = tot_bad = 0
    if len(ps) > 1 and args.jobs > 1:
        with Pool(args.jobs) as pool:
            for k, (rows, bc, fp, ab, tb) in enumerate(pool.imap_unordered(worker, chunks), 1):
                rows_all.extend(rows)
                for b, v in bc.items():
                    base_cnt[b] += v
                fullp += fp
                alg_bad += ab
                tot_bad += tb
                if k % 8 == 0 or k == len(chunks):
                    print('  чанков %d/%d, full-пар %d (%.0fs)' %
                          (k, len(chunks), len(rows_all), time.time() - t1), flush=True)
    else:
        for k, ch in enumerate(chunks, 1):
            rows, bc, fp, ab, tb = worker(ch)
            rows_all.extend(rows)
            for b, v in bc.items():
                base_cnt[b] += v
            fullp += fp
            alg_bad += ab
            tot_bad += tb
            if k % 8 == 0 or k == len(chunks):
                print('  чанков %d/%d, full-пар %d (%.0fs)' %
                      (k, len(chunks), len(rows_all), time.time() - t1), flush=True)
    t2 = time.time()

    rows_all.sort()   # по (p, b)
    pairs = len(rows_all)
    print('full-пар: %d, различных full-p: %d, нарушений X: %d, алгебра(выборка): %d'
          % (pairs, fullp, tot_bad, alg_bad), flush=True)
    print('фаза 1 (детекция+период+h_minus): %.1fs' % (t2 - t1), flush=True)

    # ---- нарушения ----
    bad = []
    for (p, b, T, X, hm) in rows_all:
        if X != -(b + 1) * hm:
            bad.append((p, b, T, X, hm, -(b + 1) * hm))

    # ---- статистика ----
    cls = {1: 0, 3: 0}
    for (p, b, T, X, hm) in rows_all:
        cls[p % 4] += 1
    pairs_34 = cls[3]
    pairs_14 = cls[1]

    # ---- запись ----
    if not args.no_write:
        tbl = HERE / (OUT + '_table.csv')
        with open(tbl, 'w') as f:
            f.write('p,b,T,X,hminus,ok\n')
            for (p, b, T, X, hm) in rows_all:
                f.write('%d,%d,%d,%d,%d,%d\n' % (p, b, T, X, hm, int(X == -(b + 1) * hm)))
        rep = HERE / (OUT + '_report.md')
        with open(rep, 'w') as f:
            w = f.write
            w('# Широкая мультибазовая верификация: X = −(b+1)·h_minus(p)\n\n')
            w('Дата: 08.09.2026. Скрипт: `num_verify_wide.py` (python3.10, %d процесса).\n\n'
              % args.jobs)
            w('Проверяемое утверждение: для full-reptend простого p > 3 (ord_p(b) = T = p−1)\n')
            w('и базы b ∈ 2..30, gcd(b,p)=1:\n\n')
            w('    X = Σ_{i<T} d_i·(−1)^i = −(b+1)·h_minus(p),   h_minus(p) = −(1/p)·Σ_{a=1}^{p−1} (a/p)·a,\n\n')
            w('d_i — цифры полного периода 1/p в базе b («деление в столбик», r_0 = 1,\n')
            w('r_{i+1} = (b·r_i) mod p, d_i = ⌊b·r_i/p⌋), (a/p) — символ Лежандра\n')
            w('(pow(a,(p−1)//2,p) == 1). Проверяются ВСЕ классы p mod 4.\n\n')
            w('## 1. Границы и объём\n\n')
            w('- Простые p: 3 < p < %d, всего %d простых.\n' % (LIMIT, len(ps)))
            w('- Базы: b = 2..30 (29 баз; b-квадраты 4, 9, 16, 25 не бывают примитивными\n')
            w('  корнями: (c²/p) = 1, а (g/p) = −1 для примитивного корня g).\n')
            w('- Full-пар (p, b): **%d**; различных full-reptend p: **%d**\n'
              % (pairs, fullp))
            w('  (p ≡ 3 mod 4: %d пар; p ≡ 1 mod 4: %d пар, все с h_minus = 0 по тождеству\n'
              % (pairs_34, pairs_14))
            w('  Σ(a/p)·a = 0 при (−1/p) = 1; на p < 3000 тождество проверено прямым счётом,\n')
            w('  2112/2112 пар).\n')
            w('- h_minus(p): лениво, один раз на p; p < 4000 — прямой цикл pow по определению;\n')
            w('  p ≥ 4000, p ≡ 3 (mod 4) — numpy-векторизованный modpow по массиву\n')
            w('  a = 1..(p−1)/2 с весом (2a−p) (симметрия (p−a/p) = −(a/p)).\n')
            w('- Контроль алгебры длинного деления X·p == (b+1)·A (A = Σ(−1)^i·r_i,\n')
            w('  обязательное тождество, выборка каждой %d-й full-пары): нарушений %d.\n'
              % (SAMPLE_A, alg_bad))
            w('\n## 2. Результат\n\n')
            w('Нарушений X == −(b+1)·h_minus: **%d** из %d проверок.\n' % (len(bad), pairs))
            if bad:
                w('\nПроблемные пары (p, b, T, X, h_minus, −(b+1)·h_minus):\n\n')
                for (p, b, T, X, hm, ex) in bad[:30]:
                    w('- p=%d, b=%d: X=%d != %d (h_minus=%d)\n' % (p, b, X, ex, hm))
            w('\n## 3. Сводка по базам (все full-пары p < %d)\n\n' % LIMIT)
            w('| b | full-пар | X-ok | первый p | первый X |\n|---|----:|----:|---:|---:|\n')
            seen = {}
            for (p, b, T, X, hm) in rows_all:
                if b not in seen:
                    seen[b] = (p, X, hm)
            for b in BASES:
                n = base_cnt[b]
                if n:
                    p0, X0, hm0 = seen[b]
                    nb = sum(1 for (pp, bb, T, X, hm) in rows_all
                             if bb == b and X != -(bb + 1) * hm)
                    w('| %d | %d | %d/%d | %d | %d = −(%d)·(%d) |\n'
                      % (b, n, n - nb, n, p0, X0, b + 1, hm0))
                else:
                    w('| %d | 0 | — | — | — |\n' % b)
            w('\n**Итого: %d full-пар, нарушений %d.**\n' % (pairs, len(bad)))
            w('\n## 4. Свидетели Lean (witness_hminus.lean, b=10)\n\n')
            w('p=7: X=−11 = −11·h_minus(7), h_minus=1; p=19: X=−11, h_minus=1; ')
            w('p=23: X=−33 = −11·3, h_minus=3 — воспроизведено: %s.\n'
              % ('да' if not wbad else str(wbad)))
            w('\n## 5. Регрессия на старый диапазон\n\n')
            if LIMIT >= 20000:
                ref_ok = True
                for b, ref in sorted(REF_20000_34.items()):
                    got = sum(1 for (p, bb, T, X, hm) in rows_all
                              if bb == b and p < 20000 and p % 4 == 3)
                    if got != ref:
                        ref_ok = False
                        w('- b=%d: %d != эталон %d (!)\n' % (b, got, ref))
                w('Сравнение с `multibase_report.md` (b ∈ {2..12,16,20}, p ≡ 3 mod 4,\n')
                w('p < 20000): совпадение по всем базам — %s.\n' % ('да' if ref_ok else 'НЕТ'))
            else:
                w('(лимит < 20000 — регрессия не проводилась)\n')
            w('\n## 6. Тайминги\n\n')
            w('- Полный проход (детекция full-пар + периоды + h_minus): %.1fs.\n' % (t2 - t1))
            w('- Общее время: %.1fs.\n' % (time.time() - t0))
            w('\n## 7. Примечания\n\n')
            w('- p = 3 исключён (как в num_verify.py): T = 2 вырожден; Σ(a/3)·a = −1 не делится на 3.\n')
            w('- Предыдущие скрипты (num_verify.py, num_verify_multibase.py) ограничивались\n')
            w('  p ≡ 3 (mod 4), p < 20000 и базами {2..12,16,20}: 3958 пар, 0 нарушений;\n')
            w('  данный прогон: p < 100000, b = 2..30, все классы p mod 4.\n')
            w('- Таблица всех full-пар: `%s_table.csv` (p,b,T,X,hminus,ok).\n' % OUT)
        print('Записано: %s, %s' % (tbl, rep), flush=True)
    print('полное время %.1fs' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
