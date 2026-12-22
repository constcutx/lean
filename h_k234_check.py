#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
h_k234_check.py  (M1, задача M2-3/M1) — РАСШИРЕНИЕ ARW (Arno–Robinson–Wheeler):
контроль h₋(p) = −(1/p)·Σ_{a=1}^{p−1} a·(a/p) (сумма Дирихле) и h(−4p)/h(−p).

Полные ветки:
  1. FULL  (p ≡ 3 mod 4,  p < LIMIT):  h₋(p) по сумме Дирихле
     против h(−p) = числу приведённых примитивных форм дискриминанта −p
     (собственный счёт, как G9/G10/num_verify), и против таблицы ARW
     (ath/lean/classnos_ref.csv, numbertheory.org/classnos) там, где p есть
     в таблице.  h(−p) для p ≡ 3 mod 4 всегда НЕЧЁТНО (теория родов:
     у дискриминанта −p один простой делитель), поэтому все записи ARW
     этой ветки лежат в нечётных секциях.
  2. HALF (p ≡ 5 mod 8,  p < LIMIT):  сумма Дирихле НЕ работает
     (p ≡ 1 mod 4: χ(−1) = +1 и Σ a·χ(a) = 0 — h₋ не определена как h(−p)).
     Считаем h(−4p) (классы форм дискриминанта −4p = класс. число поля
     ℚ(√−p)); сверка с ARW там, где p есть в таблице (p ≡ 1 mod 4 записи),
     и с корпусом G10 (m = (Re²+Im²)/2, Вашингтон 2h⁻(K₄)): подтверждение
     ОТСУТСТВИЯ простой формулы m = h(−4p)/2.

Формат classnos_ref.csv: строки '#N v,h'; v — значение, по которому
восстанавливается фундаментальный дискриминант D: m = −v, D = m если
m % 4 ∈ {0,1}, иначе D = 4m  (конвенция num_verify.py, прошла 506/506).
Для v = p:
  • p ≡ 3 (mod 4):  −p ≡ 1 (mod 4) ⇒ D = −p  ⇒ запись сравнивается с h₋(p);
  • p ≡ 1 (mod 4):  −p ≡ 3 (mod 4) ⇒ D = −4p ⇒ запись сравнивается с h(−4p).

Запуск:  python3.10 ath/lean/h_k234_check.py [LIMIT]
"""
import math
import re
import sys
import time
from pathlib import Path

BASE = Path(__file__).resolve().parent
LIMIT = 50000
if len(sys.argv) > 1:
    LIMIT = int(sys.argv[1])


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:n + 1:i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if sieve[i]]


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def h_dirichlet(p):
    """h₋(p) = −(1/p)·Σ_{a=1}^{p−1} a·(a/p)  — сумма Дирихле.
    Только p ≡ 3 (mod 4), p > 3 (для p = 3 нужен множитель w/2 = 3).
    Считаем по половине: Σ = Σ_{a≤(p−1)/2} (2a−p)·χ(a)."""
    s = 0
    half = (p - 1) // 2
    for a in range(1, half + 1):
        chi = 1 if pow(a, half, p) == 1 else -1
        s += (2 * a - p) * chi
    assert s % p == 0, "p=%d: s=%d не делится на p" % (p, s)
    return -s // p


def class_number_imag(D):
    """h(D): число приведённых примитивных бинарных форм [a,b,c],
    b²−4ac = D < 0 (фундаментальный). Соглашение: b ≥ 0 при |b| = a или a = c.
    (алгоритм num_verify.py: 506/506 против ARW)."""
    assert D < 0
    nD = -D
    h = 0
    amax = int(math.isqrt(nD // 3))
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


def load_arw():
    """(v, h, D) из classnos_ref.csv; D — фундаментальный дискриминант."""
    out = []
    for ln in (BASE / "classnos_ref.csv").read_text(encoding="utf-8").splitlines():
        ln = ln.strip()
        if not ln:
            continue
        a, b = ln.split(",")
        v, h = int(a), int(b)
        m = -v
        D = m if (m % 4) in (0, 1) else 4 * m
        out.append((v, h, D))
    return out


def main():
    t0 = time.time()
    out = []
    emit = out.append

    ps = primes_upto(LIMIT - 1)
    arw = load_arw()
    arw_by_v = {v: (h, D) for v, h, D in arw}
    emit("# h_k234_check.py  (M2-3/M1): h₋(p) vs h(−p) [p≡3 mod 4] и h(−4p) [p≡5 mod 8], p < %d" % LIMIT)
    emit("# classnos_ref.csv: %d записей, v max %d, секции h: %s" % (
        len(arw), max(v for v, _, _ in arw),
        sorted({h for _, h, _ in arw})))

    # ---- контроль самого счётчика форм на ВСЕХ записях ARW (нечётные h) ----
    bad = []
    for v, h, D in arw:
        if h % 2 == 1 and class_number_imag(D) != h:
            bad.append((v, D, class_number_imag(D), h))
    emit("# [0] контроль счётчика форм по ARW (нечётные h, как num_verify): "
         "%d записей, расхождений %d" % (sum(1 for _, h, _ in arw if h % 2 == 1), len(bad)))
    if bad:
        emit("#     РАСХОЖДЕНИЯ: %s" % bad[:10])

    # ============ 1) FULL: p ≡ 3 (mod 4) ============
    pfull = [p for p in ps if p % 4 == 3]
    t1 = time.time()
    m_full = []          # (p, h_dir, h_form)
    for p in pfull:
        hf = h_dirichlet(p) if p > 3 else 1
        m_full.append((p, hf, class_number_imag(-p)))
    bad1 = [r for r in m_full if r[1] != r[2]]
    emit("# [1] FULL p≡3 mod4, p<%d: %d простых; h₋(Дирихле) = h(−p)(формы): "
         "%d/%d" % (LIMIT, len(pfull), len(pfull) - len(bad1), len(pfull)))
    if bad1:
        emit("#     РАСХОЖДЕНИЯ h₋ vs формы: %s" % bad1[:10])

    # сверка с ARW: записи v = p, p ≡ 3 mod 4
    cmp_arw = []
    for p, hd, hf in m_full:
        if p in arw_by_v:
            htab = arw_by_v[p][0]
            cmp_arw.append((p, hd, htab, hd == htab))
    n_ok = sum(1 for _, _, _, ok in cmp_arw if ok)
    emit("# [1a] FULL vs ARW (classnos_ref, v=p≡3 mod4, p<%d): %d/%d совпало"
         % (LIMIT, n_ok, len(cmp_arw)))
    dis_arw = [r for r in cmp_arw if not r[3]]
    if dis_arw:
        emit("#     РАСХОЖДЕНИЯ vs ARW: %s" % dis_arw[:10])
    emit("#     max h₋(p) в FULL-ветке: p=%d h=%d" %
         max(((p, h) for p, h, _ in m_full), key=lambda t: t[1]))
    emit("#     время FULL: %.1f с" % (time.time() - t1))

    # ============ 2) HALF: p ≡ 5 (mod 8) ============
    phalf = [p for p in ps if p % 8 == 5]
    t2 = time.time()
    m_half = []          # (p, h4p, в ARW?)
    for p in phalf:
        h4 = class_number_imag(-4 * p)
        m_half.append((p, h4, arw_by_v.get(p)))
    emit("# [2] HALF p≡5 mod8, p<%d: %d простых; N приведённых форм = h(−4p); "
         "ARW-записей v=p≡1 mod4 в диапазоне: %d" % (
             LIMIT, len(phalf), sum(1 for v in arw_by_v if v % 4 == 1)))
    bad2 = [r for r in m_half if r[2] is not None and r[2][0] != r[1]]
    ok2 = sum(1 for r in m_half if r[2] is not None and r[2][0] == r[1])
    n2 = sum(1 for r in m_half if r[2] is not None)
    emit("# [2a] HALF vs ARW (v=p≡5 mod8): %d/%d совпало" % (ok2, n2))
    if bad2:
        emit("#     РАСХОЖДЕНИЯ: %s" % bad2)
    # p<300 таблица (якоря 13→2, 37→2 и т.п.)
    emit("# [2b] h(−4p) для half p < 300 (N форм; ARW-значение где есть):")
    for p, h4, aw in m_half:
        if p < 300:
            emit("#     p=%4d  h(−4p)=%3d   ARW: %s" % (p, h4, aw[0] if aw else "—"))
    emit("#     время HALF: %.1f с" % (time.time() - t2))

    # ============ 3) G10-корпус: m = (Re²+Im²)/2 vs h(−4p)/2 ============
    # parse half_numerator_wide_out*.txt: строки 'p T | X1 X2 | ReB ImB | h(−4p) | a b | m | g | ...'
    pat = re.compile(r"^\s*(\d+)\s+\d+\s*\|")
    corp = {}
    for fn in ("half_numerator_wide_out.txt", "half_numerator_wide_out_t3000.txt"):
        f = BASE / fn
        if not f.exists():
            continue
        for ln in f.read_text(encoding="utf-8").splitlines():
            mm = pat.match(ln)
            if not mm:
                continue
            parts = ln.split("|")
            if len(parts) < 6:
                continue
            try:
                toks2 = [int(x) for x in parts[2].split()]
                h4 = int(parts[3].split()[0])
                m = int(parts[5].split()[0])
                if len(toks2) < 2 or h4 < 1:
                    continue
            except (ValueError, IndexError):
                continue
            p = int(mm.group(1))
            corp.setdefault(p, (toks2[0], toks2[1], h4, m))
    emit("# [3] G10-корпус (union b=10 ∪ b=3, half p≡5 mod8): %d p" % len(corp))
    ev = []
    for p, (rb, ib, h4, m) in sorted(corp.items()):
        ev.append((p, rb, ib, h4, m, m * 2 == h4, m % 2 == 1))
    n_odd = sum(1 for r in ev if r[6])
    n_eq = sum(1 for r in ev if r[5])
    n_even_h = sum(1 for _, _, _, h4, _, _, _ in ev if h4 % 2 == 0)
    emit("#     m=(Re²+Im²)/2 НЕЧЁТНО: %d/%d;  h(−4p) чётно: %d/%d;  "
         "m = h(−4p)/2: %d/%d" % (n_odd, len(ev), n_even_h, len(ev), n_eq, len(ev)))
    eqp = [r[0] for r in ev if r[5]]
    emit("#     равенства m = h(−4p)/2 при p = %s" % eqp)
    # статистика отсутствия пропорции
    ratio = [h4 / (2.0 * m) for _, _, _, h4, m, _, _ in ev]
    dif = [h4 - 2 * m for _, _, _, h4, m, _, _ in ev]
    if ratio:
        emit("#     h(−4p)/(2m): min=%.3f max=%.3f;  h(−4p)−2m: min=%d max=%d" % (
            min(ratio), max(ratio), min(dif), max(dif)))
    # маленькие p, где h4/2 близко к m, но не равно (примеры)
    ex = sorted(ev, key=lambda r: abs(r[4] - r[3] / 2.0))[:6]
    emit("#     примеры (p, ReB, ImB, h(−4p), m, h(−4p)/2): " +
         ", ".join("(%d, %d, %d, %d, %d, %d)" % (p, a, b, h4, m, h4 // 2)
                   for p, a, b, h4, m, _, _ in ex))

    emit("# всего: %.1f с" % (time.time() - t0))
    print("\n".join(out))


if __name__ == "__main__":
    main()
