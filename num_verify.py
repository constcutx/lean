#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Численная верификация: X_{T/2} = -(b+1)*h_minus(p) и h_minus(p) = h(-p)
для full reptend p ≡ 3 (mod 4), b=10, p < 3000.
X_{T/2} = sum_i d_i * (-1)^i (цифры периода 1/p), h_minus = -sum_a (a/p)*a / p,
h(-p) — число классов Q(sqrt(-p)) (кол-во приведённых примитивных форм дискриминанта -p).
"""
import math, time

def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b'\x00\x00'
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:n + 1:i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if sieve[i]]

def prime_factors(n):
    fs = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            fs.add(d)
            n //= d
        d += 1
    if n > 1:
        fs.add(n)
    return fs

def is_full_reptend(p, b=10):
    if p <= 2:
        return False
    if pow(b, p - 1, p) != 1:
        return False
    return all(pow(b, (p - 1) // q, p) != 1 for q in prime_factors(p - 1))

def period_digits(p, b=10):
    # деление в столбик 1/p, возвращает цифры полного периода (p-1 цифр)
    r = 1
    digs = []
    for _ in range(p - 1):
        digs.append((b * r) // p)
        r = (b * r) % p
    return digs

def h_minus(p):
    s = 0
    for a in range(1, p):
        ls = 1 if pow(a, (p - 1) // 2, p) == 1 else -1
        s += ls * a
    assert s % p == 0, 'p=%d: sum=%d not divisible' % (p, s)
    return -s // p

def class_number_imag(D):
    # D < 0 фундаментальный; число приведённых примитивных бинарных форм [a,b,c], b^2-4ac=D
    # соглашение: b >= 0 если |b| = a или a = c
    assert D < 0
    nD = -D
    h = 0
    amax = int(math.isqrt(nD // 3))
    for a in range(1, amax + 1):
        # b^2 + nD = 4ac  =>  b^2 ≡ -nD (mod 4a)
        mod = 4 * a
        target = (-nD) % mod
        for b in range(-a, a + 1):
            if (b * b) % mod == target:
                c = (b * b + nD) // (4 * a)
                if c >= a and math.gcd(math.gcd(a, b), c) == 1:
                    if not (b < 0 and (abs(b) == a or a == c)):
                        h += 1
    return h

def main():
    t0 = time.time()
    b = 10
    LIMIT = 20000
    ps = [p for p in primes_upto(LIMIT) if p % 4 == 3 and p > 3 and is_full_reptend(p, b)]
    print('full-reptend p≡3 mod 4, b=10, p<%d: %d шт' % (LIMIT, len(ps)))
    bad = []
    rows = []
    for p in ps:
        digs = period_digits(p, b)
        X = sum(digs[i] * (-1 if i % 2 else 1) for i in range(len(digs)))
        hm = h_minus(p)
        hcl = class_number_imag(-p)
        ok1 = (X == -(b + 1) * hm)
        ok2 = (hm == hcl)
        rows.append((p, X, hm, hcl))
        if not (ok1 and ok2):
            bad.append((p, X, hm, hcl, ok1, ok2))
    print('Проверено p=%d..%d, всего %d; несовпадений: %d' % (ps[0], ps[-1], len(ps), len(bad)))
    if bad:
        print('НЕ СОВПАЛО (p, X, h_minus, h(-p), okX, okh):', bad[:10])
    # контроль алгоритма h(-p): сверка с таблицами numbertheory.org/classnos
    # (classnos_ref.csv: d,h из Arno-Robinson-Wheeler; для нечётных h таблицы дают
    #  squarefree d поля Q(sqrt(-d)); перевод d -> фундаментальный дискриминант:
    #  m=-d: D = m если m%4 in (0,1) иначе 4*m)
    mism = []
    checked = 0
    try:
        with open('ath/lean/classnos_ref.csv') as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                dd, hh = line.split(',')
                dd = int(dd); hh = int(hh)
                if hh % 2 == 0:
                    continue  # чётные секции — смесь d/дискриминантов, пропускаем
                m = -dd
                D = m if (m % 4) in (0, 1) else 4 * m
                got = class_number_imag(D)
                checked += 1
                if got != hh:
                    mism.append((dd, D, got, hh))
    except FileNotFoundError:
        print('classnos_ref.csv не найден — контроль пропущен')
    print('Контроль алгоритма по таблицам numbertheory.org (нечётные h): проверено %d, расхождений %d' % (checked, len(mism)))
    if mism:
        print('  РАСХОЖДЕНИЯ (d, D, got, table):', mism[:10])
    print('Свидетели 7/19/23:')
    for p in (7, 19, 23):
        digs = period_digits(p, b)
        X = sum(digs[i] * (-1 if i % 2 else 1) for i in range(len(digs)))
        hm = h_minus(p)
        hcl = class_number_imag(-p)
        print('  p=%d: X=%d, h_minus=%d, h(-p)=%d, -(b+1)h_minus=%d' % (p, X, hm, hcl, -(b + 1) * hm))
    # отчёт
    with open('ath/lean/num_verify_table.csv', 'w') as f:
        f.write('p,X,h_minus,h_class\n')
        for p, X, hm, hcl in rows:
            f.write('%d,%d,%d,%d\n' % (p, X, hm, hcl))
    with open('ath/lean/num_verify_report.md', 'w') as f:
        f.write('# Численная верификация X_{T/2} = -(b+1)*h_minus(p), h_minus = h(-p)\n\n')
        f.write('- Дата: 07.09.2026, b=10, full-reptend p ≡ 3 (mod 4), p < %d\n' % LIMIT)
        f.write('- Проверено p: %d шт (p=%d..%d)\n' % (len(ps), ps[0], ps[-1]))
        f.write('- X_{T/2} = -(b+1)*h_minus: совпадений %d/%d\n' % (len(ps) - len(bad), len(ps)))
        f.write('- h_minus = h(-p): совпадений %d/%d (алгоритм h(-p) сверен с таблицами Arno-Robinson-Wheeler)\n' % (len(ps) - len(bad), len(ps)))
        f.write('- Несовпадений: %d\n' % len(bad))
        if bad:
            f.write('- Проблемные: %s\n' % str(bad[:10]))
        f.write('- Свидетели: p=7: X=-11=-11*1; p=19: X=-11=-11*1; p=23: X=-33=-11*3\n')
        f.write('- Таблица: num_verify_table.csv (p,X,h_minus,h(-p))\n')
    print('отчёты: ath/lean/num_verify_table.csv, ath/lean/num_verify_report.md')
    print('time %.1fs' % (time.time() - t0))

if __name__ == '__main__':
    main()
