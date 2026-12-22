#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Временный бенчмарк для задачи G1 (расширение до p<10^5, b=2..30)."""
import math, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from num_verify import primes_upto, h_minus, class_number_imag

t0 = time.time()
primes = [p for p in primes_upto(100000) if p > 3]
p34 = [p for p in primes if p % 4 == 3]
print('primes 3<p<1e5: %d, p34: %d (%.1fs)' % (len(primes), len(p34), time.time() - t0))

# кэш факторизации p-1
fac_cache = {}
def facs(p):
    f = fac_cache.get(p)
    if f is None:
        fs = set(); n = p - 1; d = 2
        while d * d <= n:
            while n % d == 0:
                fs.add(d); n //= d
            d += 1
        if n > 1:
            fs.add(n)
        f = frozenset(fs)
        fac_cache[p] = f
    return f

def is_fr(p, b):
    if pow(b, p - 1, p) != 1:
        return False
    return all(pow(b, (p - 1) // q, p) != 1 for q in facs(p))

t1 = time.time()
union = set()
for b in range(2, 31):
    tb = time.time()
    full = [p for p in p34 if math.gcd(b, p) == 1 and is_fr(p, b)]
    sm = sum(p - 1 for p in full)
    union.update(full)
    print('b=%2d: n=%4d  sum(p-1)=%11d  (%.2fs)' % (b, len(full), sm, time.time() - tb))
print('полный подсчёт: %.1fs, distinct p в union: %d' % (time.time() - t1, len(union)))

# тайминги тяжёлых функций
big = [p for p in p34 if p > 99000]
p_test = big[0]
print('p_test =', p_test)
t = time.time(); hm = h_minus(p_test); print('h_minus(pow) p~1e5: %.3fs -> %d' % (time.time() - t, hm))
t = time.time(); hc = class_number_imag(-p_test); print('class_number_imag p~1e5: %.3fs -> %d' % (time.time() - t, hc))
t = time.time()
r = 1; se = 0; so = 0
for _ in range((p_test - 1) // 2):
    q, r = divmod(10 * r, p_test); se += q
    q, r = divmod(10 * r, p_test); so += q
X = se - so
print('digit X loop b=10 p~1e5: %.3fs -> X=%d' % (time.time() - t, X))

# средний p в union (для оценки суммы по h_minus)
print('distinct=%d, sum(p-1) over union ~ %.0f' % (len(union), sum(p - 1 for p in union)))

# numpy?
try:
    import numpy
    print('numpy', numpy.__version__)
except ImportError:
    print('numpy НЕ доступен')
