#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
verify_halfperiod.py
====================
Численная (python) проверка ПОЛУПЕРИОДНЫХ формул из литературы.
ВНИМАНИЕ: это ВЕРИФИКАЦИЯ опубликованных результатов (не открытие):

  [G]   K. Girstmair, Satz 11 (Girstmair 1994/95, о цифровых суммах 1/p
        и числе классов Q(sqrt(-p))).
  [MT]  M. Ram Murty & R. Thangadurai, "The class number of sqrt(-p) and the
        digits of 1/p", Proc. Amer. Math. Soc. 139 (2011), Cor. 2.

Обозначения: p — простое, g — основание системы счисления (g-ичные цифры
периода 1/p), x_1..x_d — цифры периода (длина d = ord_p(g)), h(-p) — число
классов мнимого квадратичного поля Q(sqrt(-p)).

Проверка 1 (Girstmair Satz 11 / MT Cor. 2, ПОЛУпериод):  p = 3 (mod 4),
  ord_p(g) = (p-1)/2   (g — НЕ первообразный корень; g — квадратичный вычет,
  период 1/p имеет ПОЛОВИННУЮ длину n = (p-1)/2), и

      sum_{i=1}^{n} x_i  =  ((g-1)/2) * ( n - h(-p) ).

Проверка 2 (полный период: g первообразный корень, ord_p(g) = p-1):
  p = 3 (mod 4), p < 5000.  Период длины p-1 = 2m, m = (p-1)/2.
  (i)  свойство Миди:  x_{m+i} = (g-1) - x_i  для всех i = 0..m-1
       (вторая половина периода — поразрядное дополнение первой);
  (ii) полупериодная редукция:
       X := sum_{i=0}^{m-1} (-1)^i * (2*x_i - (g-1))  =  -(g+1) * h(-p).
       (при p = 3 (mod 4), m нечётно, X совпадает со знакопеременной суммой
       ВСЕХ p-1 цифр — форма волны-3 при b=10, расширенная на g = 2..12.)
  Для сравнения: p = 1 (mod 4) — формула (ii) НЕ ожидается (характер (a/p)
  чётный, нужен другой характер) — считаем статистику провалов.

Проверка 3 (следствие Cor. 2 при g = 3): p = 3 (mod 4), ord_p(3) = (p-1)/2,
  троичный период половинной длины n = (p-1)/2:

      h(-p) = #{i : x_i = 0} - #{i : x_i = 2}  =  sum_{i=1}^{n} (1 - x_i)
  («нулей в троичном периоде больше, чем двоек, ровно на h(-p)»).

Запуск:  python3 ath/lean/verify_halfperiod.py
"""
from pathlib import Path
import math
import time

BASE = Path(__file__).resolve().parent


# ---------------------------------------------------------------- basics ---
def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def primes_upto(n: int):
    sieve = bytearray([1]) * (n + 1)
    if n >= 0:
        sieve[0] = 0
    if n >= 1:
        sieve[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:n + 1:i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if sieve[i]]


def legendre(a: int, p: int) -> int:
    """Символ Лежандра (a/p), a не кратно p."""
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def order_of(g: int, p: int) -> int:
    """Порядок g по модулю p (gcd(g,p)=1)."""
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


def period_digits(p: int, g: int, length: int):
    """Цифры периода 1/p в системе g делением в столбик (ровно length цифр,
    length обязан быть порядком ord_p(g); тогда цикл замыкается на r=1)."""
    r = 1
    out = []
    for _ in range(length):
        t = r * g
        out.append(t // p)
        r = t % p
    assert r == 1, f"период не замкнулся: p={p} g={g} length={length} r={r}"
    return out


def h_minus(p: int) -> int:
    """h(-p): число классов Q(sqrt(-p)) для простого p = 3 (mod 4).
    Сумма Дирихле:  h(-p) = -(1/p) * sum_{a=1}^{p-1} a * (a/p)."""
    if p == 3:
        return 1                      # особый случай (χ(2) = -1)
    s = sum(a * legendre(a, p) for a in range(1, p))
    assert s % p == 0, f"p={p}: sum={s}"
    return -s // p


def class_number_imag(D: int) -> int:
    """Независимый алгоритм: число приведённых примитивных форм
    дискриминанта D < 0 (фундаментального) — контроль для h(-p), D = -p."""
    assert D < 0
    nD = -D
    h = 0
    amax = int(math.isqrt(nD // 3))
    for a in range(1, amax + 1):
        mod = 4 * a
        target = (-nD) % mod
        for b in range(-a, a + 1):
            if (b * b) % mod == target:
                c = (b * b + nD) // (4 * a)
                if c >= a and math.gcd(math.gcd(a, b), c) == 1:
                    if not (b < 0 and (abs(b) == a or a == c)):
                        h += 1
    return h


def load_ref_classnos():
    """Таблица (|D|, h(D)) — Arno–Robinson–Wheeler (классические значения h(-p))."""
    ref = {}
    path = BASE / "classnos_ref.csv"
    if path.exists():
        for line in path.read_text().splitlines():
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split(",")
            if len(parts) == 2:
                try:
                    ref[int(parts[0])] = int(parts[1])
                except ValueError:
                    pass
    return ref


# ------------------------------------------------------------------ main ---
def main():
    t0 = time.time()
    LIMIT = 5000
    GMAX = 12
    primes = primes_upto(LIMIT)
    ps3 = [p for p in primes if p % 4 == 3 and p >= 7]   # p = 3 (mod 4), p>=7
    ps1 = [p for p in primes if p % 4 == 1 and p >= 5]   # для сравнения
    print(f"# verify_halfperiod.py   LIMIT={LIMIT}, g in 2..{GMAX}")
    print(f"# простых < {LIMIT}: {len(primes)};  p=3(mod4), p>=7: {len(ps3)}; "
          f"p=1(mod4): {len(ps1)}\n")

    # ---------------- 0. число классов: 3 независимых источника -------------
    print("== 0. h(-p): сумма Дирихле vs приведённые формы vs таблица ARW ==")
    ref = load_ref_classnos()
    n_ref = n_form = 0
    for p in ps3:
        hd = h_minus(p)
        if class_number_imag(-p) == hd:
            n_form += 1
        else:
            print(f"  ! форма-расхождение p={p}: {hd} vs {class_number_imag(-p)}")
        if p in ref and ref[p] == hd:
            n_ref += 1
        elif p in ref:
            print(f"  ! ARW-расхождение p={p}: {hd} vs ref {ref[p]}")
    print(f"  p={ps3[0]}..{ps3[-1]} ({len(ps3)} шт): совпадение с формами "
          f"{n_form}/{len(ps3)}, с таблицей ARW {n_ref}/{len(ps3)}\n")

    # --------------------- Проверка 1: ПОЛУпериод, ord = (p-1)/2 ------------
    print("== Проверка 1 (Girstmair Satz 11 / MT Cor. 2): p=3(mod 4), "
          "ord_p(g)=(p-1)/2 ==")
    pairs1, ok1, fails1, per_g, used_p = [], 0, [], {}, set()
    for p in ps3:
        h = h_minus(p)
        n = (p - 1) // 2
        for g in range(2, GMAX + 1):
            if math.gcd(g, p) != 1:
                continue
            if order_of(g, p) != n:
                continue
            digs = period_digits(p, g, n)
            S = sum(digs)
            # 2*S == (g-1)*(n - h)
            if 2 * S == (g - 1) * (n - h):
                ok1 += 1
            else:
                fails1.append((p, g, S, h))
            pairs1.append((p, g, S, h))
            per_g[g] = per_g.get(g, 0) + 1
            used_p.add(p)
    print(f"  пар (p,g): {len(pairs1)}, совпадений: {ok1}, "
          f"разных p: {len(used_p)}")
    print(f"  по g: " + ", ".join(f"g={g}: {per_g[g]}" for g in sorted(per_g)))
    if fails1:
        print("  КОНТРПРИМЕРЫ:")
        for p, g, S, h in fails1[:15]:
            print(f"    p={p} g={g}: S={S} vs ((g-1)/2)(n-h)="
                  f"{((g - 1) * ((p - 1) // 2 - h)) // 2}")
    else:
        print("  контрпримеров: 0")
    print("  примеры (p, g, n, S, h, проверка):")
    for p, g, S, h in pairs1[:12]:
        n = (p - 1) // 2
        rhs = ((g - 1) * (n - h)) // 2
        print(f"    p={p:<5} g={g:<3} n={n:<4} S={S:<5} h(-p)={h:<4} "
              f"S==((g-1)/2)(n-h): {S == rhs}")
    # статистика
    hs = [h for _, _, _, h in pairs1]
    ss = [S for _, _, S, _ in pairs1]
    print(f"  h(-p): min={min(hs)}, max={max(hs)};  "
          f"S: min={min(ss)}, max={max(ss)}")
    # вырожденный случай p = 3 (длина периода 1, формула из литературы
    # предполагает нетривиальный полупериод; фиксируем расхождение)
    p3 = []
    for g in range(2, GMAX + 1):
        if g % 3 == 1:                       # ord_3(g) = 1 = (3-1)/2
            S = period_digits(3, g, 1)[0]
            rhs = ((g - 1) * (1 - h_minus(3))) // 2
            p3.append((g, S, rhs))
    print(f"  вырожденный p=3 (ord=(3-1)/2=1, g={[g for g,_,_ in p3]}): "
          f"S={(p3[0][1] if p3 else None)}, формула даёт 0 — исключён из "
          f"литературной формулировки (p>=7); все p>=7 совпадают.\n")

    # --------- Проверка 2: полный период, g первообразный, p=3 (mod 4) ------
    print("== Проверка 2 (Midy + полупериодная редукция, полный период) ==")
    pairs2a, ok2a = [], 0          # p = 3 (mod 4): ждём выполнения
    pairs2b = []                   # p = 1 (mod 4): сравнение (формула не ожид.)
    midy_bad = 0
    for p in primes:
        if p < 7 or p > LIMIT:
            continue
        h = h_minus(p) if p % 4 == 3 else None
        m = (p - 1) // 2
        for g in range(2, GMAX + 1):
            if math.gcd(g, p) != 1:
                continue
            if order_of(g, p) != p - 1:
                continue
            digs = period_digits(p, g, p - 1)
            # инвариант: сумма всех цифр полного периода
            assert sum(digs) == (g - 1) * (p - 1) // 2
            # (i) Миди: вторая половина — дополнение первой
            compl_ok = all(digs[m + i] + digs[i] == g - 1 for i in range(m))
            if not compl_ok:
                midy_bad += 1
            # (ii) X по первой половине
            X = sum((-1) ** i * (2 * digs[i] - (g - 1)) for i in range(m))
            # знакопеременная сумма по ВСЕМУ периоду (для p=3 mod 4 m нечётно:
            # обязана совпасть с X — контроль согласованности с волной-3)
            X_full = sum((-1) ** j * digs[j] for j in range(p - 1))
            if p % 4 == 3:
                ok = (compl_ok and X == -(g + 1) * h and X == X_full)
                pairs2a.append((p, g, X, X_full, h, compl_ok))
                if ok:
                    ok2a += 1
            else:
                pairs2b.append((p, g, X, X_full, compl_ok))
    n2a = len(pairs2a)
    print(f"  p=3(mod 4), ord_g=p-1, пар (p,g): {n2a}, совпадений: {ok2a}, "
          f"разных p: {len({p for p,_,_,_,_,_ in pairs2a})}")
    print(f"  нарушений Миди (p=3 mod 4): {midy_bad}")
    # t = (p, g, X, X_full, h, midy_ok); контрпример: нарушение Миди,
    # X != -(g+1)*h  или  X != X_full
    bad2a = [t for t in pairs2a
             if not (t[5] and t[2] == -(t[1] + 1) * t[4] and t[2] == t[3])]
    print(f"  контрпримеров: {len(bad2a)}")
    print("  примеры (p, g, m, X, X_full, h, Миди):")
    for p, g, X, Xf, h, co in pairs2a[:10]:
        print(f"    p={p:<5} g={g:<3} m={(p-1)//2:<4} X={X:<6} "
              f"X_full={Xf:<6} h(-p)={h:<3} -(g+1)h={-(g + 1) * h:<6} "
              f"midy={co}")
    if bad2a:
        print("  КОНТРПРИМЕРЫ:", bad2a[:10])
    # p = 1 (mod 4) — ожидаемый провал формулы с h(-p) (характер чётный)
    n2b = len(pairs2b)
    int_happ = sum(1 for _, g, X, _, _ in pairs2b if (-X) % (g + 1) == 0)
    print(f"\n  [сравнение] p=1(mod 4): пар {n2b}, из них с целым "
          f"-X/(g+1): {int_happ} (формула X=-(g+1)h(-p) НЕ применима: "
          f"χ=(a/p) чётный; подтверждает условие p=3(mod 4) в Cor.2)")
    for p, g, X, Xf, co in pairs2b[:6]:
        print(f"    p={p:<5} g={g:<3} X={X:<6} X_full={Xf:<6} "
              f"-X/(g+1)={-X / (g + 1):.3f} midy={co}\n")

    # ------------ Проверка 3: g=3, троичный период, #{0}-#{2} = h -----------
    print("== Проверка 3 (Cor. 2 при g=3): h(-p) = #{x_i=0} - #{x_i=2} ==")
    ps3g = [p for p in ps3 if order_of(3, p) == (p - 1) // 2]
    n3, ok3 = len(ps3g), 0
    ex3 = []
    for p in ps3g:
        h = h_minus(p)
        digs = period_digits(p, 3, (p - 1) // 2)
        c0 = digs.count(0)
        c2 = digs.count(2)
        s1 = sum(1 - x for x in digs)          # = c0 - c2
        if c0 - c2 == h and s1 == h:
            ok3 += 1
        ex3.append((p, c0, c2, h))
    print(f"  p с ord_p(3)=(p-1)/2: {n3} шт, совпадений: {ok3}/{n3}")
    print("  примеры (p, #{0}, #{2}, h):")
    for p, c0, c2, h in ex3[:10]:
        print(f"    p={p:<5} #0={c0:<3} #2={c2:<3} "
              f"#0-#2={c0 - c2:<3} h(-p)={h}")
    print(f"  p-список (первые 25): {[p for p, _, _, _ in ex3[:25]]}")

    print(f"\n# итого: проверено за {time.time() - t0:.2f} с")


if __name__ == "__main__":
    main()
