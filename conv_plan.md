# conv_plan.md — ФАЗА 3: свёртка Эйзенштейна–Лерха. План формализации X_{T/2} = −(b+1)·h₋(p)

> Автор: res-d (субагент, разведка mathlib 07.09.2026). Источники:
> ath/docs/x_alt_theorem_proof.md (полное мат. доказательство), ath/docs/LEAN_TODO.md (§3, фаза 3),
> ath/lean/x_alt_finset.lean (стиль: ℕ/ℤ, Finset.range, sgn), mathlib @5aedf732… (Lean 4.34.0-rc2).
> Файл НЕ содержит Lean-кода: только план, сигнатуры mathlib (файл:строка) и оценки.

---

## 0. Постановка и целевая теорема

**Контекст.** p простое, p ≡ 3 (mod 4), b ≥ 2, gcd(b,p)=1, b — первообразный корень (mod p)
(full reptend: T := ord_p(b) = p−1). Период 1/p = 0.(d₀…d_{T−1}) задаётся длинным делением:
r_i := b^i mod p (r₀ = 1), d_i := ⌊b·r_i/p⌋ = (b·r_i)/p (Nat), r_{i+1} = (b·r_i) mod p.
X_{T/2} := Σ_{i<T} d_i·(−1)^i (знакопеременная сумма по ВСЕМУ периоду; «T/2» в имени — историческое).

**Ключевое наблюдение (упрощает план!):** в цепочке ниже редукция Миди (midy_reduce_k1, полупериод)
**не нужна**: X напрямую переписывается в свёртку через символ Лежандра (S2–S3), т.к. 13z
даёт (−1)^i = (r_i/p) на всём периоде. midy_reduce_k1 остаётся нужной для ФАЗЫ 2-версии утверждения
и как альтернативный контрольный путь (см. §4, Alt1).

**Обозначения (рекомендуемые, стиль x_alt_finset.lean: всё в ℤ, деления — Nat с кастом):**
```
ls (x : ℕ) : ℤ := legendreSym p (x : ℤ)        -- «χ(x)» на натуральных вычетах
r i := b ^ i % p                                 -- вычет; r : ℕ → ℕ
X  := ∑ i ∈ Finset.range (p - 1), ((b * r i / p : ℕ) : ℤ) * sgn i
E  := ∑ r ∈ Finset.Icc 1 (p - 1), ls r * ((b * r / p : ℕ) : ℤ)      -- свёртка (Eisenstein sum)
S  := ∑ r ∈ Finset.Icc 1 (p - 1), ls r * (r : ℤ)                    -- «сумма Дирихле» (без знака)
```

**Целевая теорема (рекомендуемая формулировка фазы 3):**
```
theorem x_alt_convolve (p b : ℕ) [Fact p.Prime] (hp : 7 ≤ p)
    (hb : 2 ≤ b) (hcop : Nat.Coprime b p)
    (hord : orderOf (b : ZMod p) = p - 1) :
    (p : ℤ) * (∑ i ∈ Finset.range (p - 1), ((b * (b ^ i % p) / p : ℕ) : ℤ) * sgn i)
      = (b + 1 : ℤ) * S := ...
-- и (форма с h₋, если фаза 1 дала h₋(p) : ℤ := -(S / p), см. NL14–NL15):
--   X = -(b + 1) * h₋ p
```
Замечания к формулировке:
- `hp : 7 ≤ p` исключает вырожденные p = 2, 3, 5. Для p = 3 сумма S = −1 **не делится** на p
  (классическая формула Дирихле −Σ(a/p)a = p·h(−p) верна лишь при p ≥ 7); для p = 5 (≡1 mod 4)
  S = 0, но удобнее единая гипотеза 7 ≤ p. p ≡ 3 (mod 4) алгебре **не требуется** (нужна только
  для классической интерпретации h₋ > 0 и для фазы 2/Миди); при желании добавить `hp4 : p % 4 = 3`
  без вреда.
- `hord` — гипотеза «b примитивный корень». См. риск R3: возможно удобнее формулировать на юните
  `(ZMod.unitOfCoprime p b hcop)` или через явную гипотезу неединичности степеней.
- Интерфейс с res-a (лемма 13z): нужен только один вход:
  **IN13z** : `∀ i, i < p - 1 → sgn i = ls (r i)` (13z на всём периоде).
  Из него выводится ls(b) = −1 (i=1 + ls(b%p)=ls(b)) — см. NL6.

---

## 1. ПОЛНАЯ МАТЕМАТИЧЕСКАЯ ЦЕПОЧКА (S1…S6)

Обозначение: [✔] доказано в x_alt_finset.lean; [res-a] даст res-a (13z); [NEW] — новая работа фазы 3.
Все равенства ниже — в ℤ (касты опущены). T := p−1, m := (p−1)/2.

**S1 [✔/def]. X = Σ_{i<T} ((b·r_i)/p)·sgn(i).**
  Разворачивание определений (d_i := (b·r_i)/p — часть определения X; шаг `rfl`/`simp`).

**S2 [res-a, IN13z]. X = Σ_{i<T} ls(r_i)·((b·r_i)/p : ℤ).**
  Замена sgn(i) = ls(r_i) внутри суммы (`Finset.sum_congr` + `rw [IN13z]`; порядок множителей —
  `mul_comm`). Если res-a сдаст 13z в другой форме — адаптер NL6 (сложность 1–2).

**S3 [NEW, NL7–NL10]. X = E.**
  Сумма по i заменяется суммой по вычетам r ∈ {1,…,p−1} = `Finset.Icc 1 (p−1)`:
  Σ_{i<T} F(r_i) = Σ_{r∈Icc 1 (p−1)} F(r) для F(x) := ls x·((b·x)/p : ℤ).
  Требует трёх фактов о последовательности r_i = b^i mod p:
  (а) r_i ∈ {1,…,p−1} для i < T (NL7: 1 ≤ r_i — из hcop: p ∤ b^i; r_i < p — `Nat.mod_lt`);
  (б) инъективность i ↦ r_i на {i < T} (NL8: из hord: b^i ≡ b^j (mod p), i,j < p−1 ⟹ i = j);
  (в) сюръективность на {1,…,p−1} (NL9: по мощности: инъекция конечных множеств равной
  мощности p−1 ⟹ биекция; `Finset.card_Icc`/`card_range` + `Finset.eq_of_subset_of_card_le`
  на образе).
  Сборка — NL10 (residue_reindex, общая для любой F : ℕ → ℤ).

**S4 [NEW, NL1–NL5, NL11–NL12]. Свёртка: p·E = (b+1)·S.**  ← ГЛАВНЫЙ ТРУД
  Математика (дословно из x_alt_theorem_proof.md, «доказательство свертки», случай k=1):
  для r ∈ {1,…,p−1}: p·⌊br/p⌋ = b·r − (br mod p) — точное равенство (NL1, из `Nat.div_add_mod`).
  Умножаем на ls(r), суммируем:
  ```
  p·E = b·S − Σ_{r∈Icc 1 (p−1)} ls(r)·((b·r) mod p : ℤ)            (S4a: NL1; S4b: линейность)
  ```
  Вторая сумма — перестановкой l := (b·r) mod p (биекция {1..p−1} → {1..p−1}, т.к. gcd(b,p)=1):
  r ≡ b⁻¹·l (mod p) ⟹ ls(r) = ls(b⁻¹)·ls(l) (мультипликативность + инвариантность ls к mod p),
  откуда (S4c = NL11, сердце свёртки):
  ```
  Σ_{r∈Icc} ls(r)·((b·r) mod p : ℤ) = ls(b⁻¹)·S = ls(b)·S        (S4d: NL4 — ls(b⁻¹)=ls(b), т.к.
                                                                ls(b)·ls(b⁻¹) = 1 и ls(b) = ±1)
  ```
  Наконец ls(b) = −1 (S4e = NL5; b — первообразный корень: если бы ls(b) = 1, то
  b^{(p−1)/2} = 1 и порядок делил бы (p−1)/2 < p−1 — противоречие с hord; ls(b) ∈ {±1}
  по `legendreSym.eq_one_or_neg_one`).
  Итог S4f (NL12): p·E = b·S − (−1)·S = (b+1)·S.  [ring]

**S5 [NEW, NL13–NL14]. Целостность: p ∣ S** (нужна только для формы с h₋; для p·X-формы не нужна).
  S ≡ 0 (mod p): каст S в ZMod p даёт Σ_{x : ZMod p} quadraticChar(ZMod p)(x)·x (мост через
  val-биекцию, NL13a) = 0 (NL13b: сумма χ(x)·x по конечному полю F_p, p ≥ 5: стандартный факт
  Σ_{x∈F_p} χ(x)·x = Σ_{x∈F_p} x²·… = 0; варианты док-ва см. §4, R4). Тогда
  `(S : ZMod p) = 0` + `ZMod.intCast_zmod_eq_zero_iff_dvd` ⟹ (p : ℤ) ∣ S (NL14).
  Замечание: p = 3 — единственное p ≡ 3 (mod 4), где это ложно (S = −1), отсюда hp : 7 ≤ p.

**S6 [NEW, NL15]. Сборка: X = −(b+1)·h₋(p).**
  Из S3+S4: p·X = (b+1)·S. Из фазы 1/определения h₋: p·h₋(p) = −S (NL15a; если h₋ := −(S/p)
  с Int-делением — нужна лемма точного деления `S = p·(S/p)`, следствие NL14).
  Тогда p·X = −(b+1)·p·h₋ ⟹ X = −(b+1)·h₋ (NL15b: сокращение на p ≠ 0 в ℤ).
  [Альтернатива, если интегральность застрянет: итоговая теорема в форме
  `(p : ℤ)·X = -(b+1)·S` — безусловна и публикуема как «структурная».]

**Итого по шагам:** S1 — тривиален; S2 — res-a (13z); S3 — 1 средняя лемма + 3 вспомогательные;
S4 — 1 тяжёлая (NL11/NL12) + 5 лёгких; S5 — 2 средние (только для h₋-формы); S6 — лёгкая сборка.
Суммарно ~12–15 новых лемм, пиковая сложность 4 из 5 (отдельных «5» нет; риск сосредоточен
в NL8/NL11 — см. §4).

---

## 2. НОВЫЕ ЛЕММЫ (имена, утверждения, сложность, порядок)

Рекомендуемый файл: `ath/lean/x_alt_convolve.lean` (НЕ создан — только рекомендация).
Общий контекст каждой: `(p b : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hcop : Nat.Coprime b p)…`.
Сложность: 1 = тривиально, 2 = 10–30 строк, 3 = 30–80, 4 = 80–200 строк / несколько подлемм.

| # | Имя (предложение) | Сложность | Зависит от | Нужен для |
|---|---|---|---|---|
| NL1 | `term_floor_mod_eq (r) : (p : ℤ) * ((b*r/p : ℕ) : ℤ) = (b*r : ℤ) - ((b*r % p : ℕ) : ℤ)` | 1 | core `Nat.div_add_mod` | S4a |
| NL2 | `ls_zero : ls 0 = 0` (следствие `legendreSym.at_zero`), + мост `sum_Icc_eq_range_of_zero`: `(∑ r ∈ Icc 1 (p-1), F r) = ∑ r ∈ range p, if r = 0 then 0 else F r` при F(0)=0 | 1–2 | core Finset | S3/S4 (выбор индексного множества) |
| NL3 | `ls_mod_nat (x) : ls (x % p) = ls x` (инвариантность χ к остатку; из `legendreSym.mod` (ℤ-версия) + касты) | 1 | Basic.lean:176 | S4c |
| NL4 | `ls_inv_eq (c) (hc : (b*c) % p = 1) : ls c = ls b` (χ(b)·χ(c) = χ(1) = 1; оба ±1 по `eq_one_or_neg_one`, нужны p∤b, p∤c) | 2 | NL3, `legendreSym.mul`, `eq_one_or_neg_one` | S4d |
| NL5 | `ls_base_neg : ls b = -1` (из hord; если ls(b) = 1 → b^{(p−1)/2} ≡ 1 → порядок | (p−1)/2) | 2 | `legendreSym.eq_pow`, orderOf-леммы (R3) | S4e |
| NL6 | `ls_sgn (i) (hi : i < p-1) : ls (r i) = sgn i` — адаптер/дубль 13z, если форма res-a не совпадёт (иначе не нужна) | 1–2 | IN13z | S2 |
| NL7 | `residue_mem (i) (hi : i < p-1) : 1 ≤ r i ∧ r i ≤ p - 1` (r i ≠ 0: p ∣ b^i → p ∣ b → противоречие с hcop; r i < p: `Nat.mod_lt`) | 2 | core Nat | S3a |
| NL8 | `residue_injOn : Set.InjOn r (Finset.range (p-1))` (b^i ≡ b^j mod p, i,j < p−1 ⟹ i = j через hord; WLOG-вычитание или ZMod-юниты) | 3 | hord, ZMod-леммы | S3б |
| NL9 | `residue_surj : ∀ r, 1 ≤ r → r ≤ p-1 → ∃ i < p-1, r i = r` (по мощности: образ = Icc; card-image/карточные леммы core) | 2–3 | NL7, NL8 | S3в |
| NL10 | `residue_reindex (F : ℕ → ℤ) : (∑ i ∈ range (p-1), F (r i)) = ∑ r ∈ Icc 1 (p-1), F r` (`Finset.sum_bij` или `sum_image` + NL9) | 2 | NL7–NL9 | S3 (X = E) |
| NL11 | `eisenstein_perm : (∑ r ∈ Icc 1 (p-1), ls r * ((b*r % p : ℕ) : ℤ)) = ls b * S` (биекция r ↦ (b·r)%p; inverse c := «b⁻¹ mod p»: существует по hcop — Bezout/`Nat.ModEq` или через ZMod; ls-распад через NL3+`legendreSym.mul`) | 4 | NL2–NL4, существование c (R2) | S4c |
| NL12 | `el_main : (p : ℤ) * E = (b+1 : ℤ) * S` (линейная сборка NL1 + NL11 + NL5) | 2 | NL1, NL5, NL11 | S4 |
| NL13 | `char_sum_lin_zero : (∑ x : ZMod p, ((quadraticChar (ZMod p) x : ℤ) : ZMod p) * x) = 0` | 3 | quadraticChar-факты, суммы по конечному полю | S5 |
| NL14 | `S_dvd_p : (p : ℤ) ∣ S` (каст S в ZMod p = 0 через val-мост NL13a + NL13b; `intCast_zmod_eq_zero_iff_dvd`) | 2–3 | NL13 | S5 |
| NL15 | `main_free : (p : ℤ) * X = (b+1 : ℤ) * S` (NL10+NL12) и `x_alt_hminus : X = -(b+1) * h₋ p` (если h₋ из фазы 1: ещё `hminus_mul : (p : ℤ) * h₋ p = -S`) | 1–2 | NL10, NL12, NL14 | финал |

**Порядок реализации (рекомендуемый):** батч-0: NL1, NL2, NL3 (независимы, comp 1) → батч-1: NL5, NL7,
проверка имён core-лемм (список §3, п.0) → батч-2: NL4, NL6 (если нужен), NL8 → батч-3: NL9, NL10 →
батч-4: NL11 (главный риск), NL12 → батч-5 (опционально, для h₋-формы): NL13, NL14, NL15.

---

## 3. РАЗВЕДКА MATHLIB — подтверждённые сигнатуры (файл:строка)

Базовый путь: `/Users/constcut/lean_test/.lake/packages/mathlib/Mathlib`.
ⓘ ВАЖНО: в этом toolchain (Lean 4.34.0-rc2, mathlib @5aedf732) часть «школьных» лемм Finset/Nat/Int
**определена в ядре** (core/toolchain), а не в дереве Mathlib (в дереве — только использования):
`Finset.sum_range_succ`, `Finset.sum_range_add`, `Finset.sum_bij`, `Nat.div_add_mod`, `Nat.mod_eq_of_lt`
и т.п. Их наличие подтверждается **(а)** сотнями использований в Mathlib и **(б)** нашей компиляцией
rc=0 в ath/lean/x_alt_finset.lean (использует `Finset.sum_range_add`, `Finset.sum_range_succ`,
`Finset.sum_add_distrib`, `geom_sum_mul`). Приводим строки-свидетельства.

### (i) Finset: суммы по range/Icc
| Имя | Где | Свидетельство |
|---|---|---|
| `Finset.sum_range_succ` | core | x_alt_finset.lean (norm_num [Finset.sum_range_succ]); Mathlib/Topology/EMetricSpace/BoundedVariation.lean:140,422; NumberTheory/ZetaValues.lean:59 |
| `Finset.sum_range_add` | core | x_alt_finset.lean (midy_reduce_k1, rc=0) |
| `Finset.sum_range_reflect` / `sum_range_sub` | core | Mathlib/…/Log/Deriv.lean:288 (имя-кандидат; проверить #check) |
| `Finset.sum_Icc_succ_top` | core | Mathlib/NumberTheory/Chebyshev.lean:552 |
| `Finset.sum_bij` | core | Mathlib/Order/Partition/Finpartition.lean:380; NumberTheory/GaussSum.lean:156; `Finset.sum_bij'` — Analysis/Convex/Combination.lean:600 |
| `Fintype.sum_bijective` | core | NumberTheory/GaussSum.lean:80,183; LegendreSymbol/AddCharacter.lean:244; DirichletCharacter/Orthogonality.lean:63 |
| `Finset.sum_image` / `Finset.sum_congr` / `sum_mul` / `Finset.mul_sum` / `Finset.sum_add_distrib` | core | GaussSum.lean:78,152,191 (образцы использования); x_alt_finset.lean (rc=0) |
| `Finset.card_Icc` / `card_range` / `eq_of_subset_of_card_le` | core | проверить #check в 1-й сессии (имена стандартные) |
| `geom_sum_mul` | core | x_alt_finset.lean sum_sgn_two_mul (rc=0) |

### (ii) ZMod: val/cast/конечность
Файл Data/ZMod/Basic.lean (если не указано иное):
- `ZMod.val_natCast (n a : ℕ) : (a : ZMod n).val = a % n` — :89
- `ZMod.val_natCast_of_lt {n a : ℕ} (h : a < n) : (a : ZMod n).val = a` — :95
- `ZMod.natCast_zmod_val {n} [NeZero n] (a : ZMod n) : (a.val : ZMod n) = a` — :205
- `ZMod.natCast_val [NeZero n] (i : ZMod n) : (i.val : R) = cast i` — :264
- `ZMod.natCast_eq_natCast_iff (a b c) : (a : ZMod c) = (b : ZMod c) ↔ a ≡ b [MOD c]` — :507
- `ZMod.natCast_eq_natCast_iff' (a b c) : … ↔ a % c = b % c` — :510
- `ZMod.intCast_zmod_eq_zero_iff_dvd (a : ℤ) (b : ℕ) : (a : ZMod b) = 0 ↔ (b : ℤ) ∣ a` — :513
- `ZMod.val_injective (n) [NeZero n] : Function.Injective (val : ZMod n → ℕ)` — :626
- `ZMod.val_cast_of_lt {n} {a : ℕ} (h : a < n) : (a : ZMod n).val = a` — :1009
- Data/ZMod/Defs.lean: `ZMod.val_intCast {n} [NeZero n] (x : ℤ)` — :53
- `Fintype (ZMod n)` (экземпляр ядра; card: `ZMod.card` — использование GaussSum.lean:391);
  `ZMod` — конечное поле при p простом (используется quadraticChar).
- ⚠️ `ZMod.unitOfCoprime` — В ДЕРЕВЕ НЕ НАЙДЕН (Data/ZMod/Coprime.lean, Defs.lean, Basic.lean —
  grep пуст). Если нужен юнит от b : ℕ — проверить имя/каталог ещё раз или строить
  `Units.mk0 (b : ZMod p) hb_ne_zero` (hb_ne_zero из hcop, NL7).

### (iii) legendreSym — NumberTheory/LegendreSymbol/Basic.lean (вся секция подтверждена чтением)
Контекст секции: `variable (p : ℕ) [Fact p.Prime]`, `legendreSym : ℤ → ℤ`.
- `def legendreSym (a : ℤ) : ℤ := quadraticChar (ZMod p) a` — :109 (применение: `legendreSym p a`)
- `theorem legendreSym.eq_pow (a : ℤ) : (legendreSym p a : ZMod p) = (a : ZMod p) ^ (p / 2)` — :116
- `theorem legendreSym.eq_one_or_neg_one {a : ℤ} (ha : (a : ZMod p) ≠ 0) : legendreSym p a = 1 ∨ legendreSym p a = -1` — :135
- `theorem legendreSym.eq_zero_iff (a : ℤ) : legendreSym p a = 0 ↔ (a : ZMod p) = 0` — :144
- `@[simp] theorem legendreSym.at_zero : legendreSym p 0 = 0` — :148; `at_one` — :151
- `protected theorem legendreSym.mul (a b : ℤ) : legendreSym p (a*b) = legendreSym p a * legendreSym p b` — :154
- `theorem legendreSym.sq_one {a} (ha : (a : ZMod p) ≠ 0) : legendreSym p a ^ 2 = 1` — :166
- `protected theorem legendreSym.mod (a : ℤ) : legendreSym p a = legendreSym p (a % p)` — :176
- `theorem legendreSym.eq_neg_one_iff {a : ℤ} : legendreSym p a = -1 ↔ ¬IsSquare (a : ZMod p)` — :190
- `theorem legendreSym.eq_one_iff {a : ℤ} (ha0) : legendreSym p a = 1 ↔ IsSquare (a : ZMod p)` — :180
- `theorem legendreSym.at_neg_one (hp : p ≠ 2) : legendreSym p (-1) = χ₄ p` — :274;
  `legendreSym.at_neg (hp) (a) : legendreSym p (-a) = χ₄ p * legendreSym p a` — :279
  (нужно лишь значение χ₄ при p % 4 = 3; предпочтительный обход без χ₄:
  `legendreSym.eq_neg_one_iff` + ZMod-факты ниже)
- Секция ZMod в том же файле: `ZMod.euler_criterion` — :62; `ZMod.pow_div_two_eq_neg_one_or_one` — :75;
  `ZMod.exists_sq_eq_neg_one_iff : IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3` — :285
  ⟹ при hp4 : p % 4 = 3: ls(−1) = −1 (для Alt1 и проверок). В основном пути S4 НЕ нужен ls(−1).

### (iv) quadraticChar и суммы Гаусса
- NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean:
  `def quadraticCharFun` — :45; `def quadraticChar : MulChar F ℤ` — :120 (контекст `[Field F] [Fintype F]`);
  `quadraticChar_eq_zero_iff` — :127; `quadraticChar_zero` — :130;
  `quadraticChar_one_iff_isSquare {a} (ha : a ≠ 0)` — :134;
  `quadraticChar_sq_one {a} (ha : a ≠ 0) : quadraticChar F a ^ 2 = 1` — :145;
  `quadraticChar_dichotomy {a} (ha : a ≠ 0)` — :149; `quadraticChar_eq_neg_one_iff_not_one` — :154;
  `quadraticChar_neg_one_iff_not_isSquare` — :159.
  `legendreSym` = quadraticChar(ZMod p) с кастом ℤ-аргумента ⟹ ортогональность/значения наследуются.
- NumberTheory/GaussSum.lean (файл ПЕРЕЕХАЛ из LegendreSymbol/QuadraticChar/):
  `def gaussSum (χ : MulChar R R') (ψ : AddChar R R') : R' := ∑ a, χ a * ψ a` — :72;
  `gaussSum_mulShift` — :76; `gaussSum_mulShift_eq` — :83; `star_gaussSum_eq` — :89;
  `gaussSum_one_one` — :108; `gaussSum_one_right` — :114; `gaussSum_one_left` — :126;
  `lemma gaussSum_mul (χ φ ψ) : gaussSum χ ψ * gaussSum φ ψ = ∑ t : R, ∑ x : R, χ x * φ (t - x) * ψ t` — :149;
  `gaussSum_mul_gaussSum_eq_card {χ} (hχ : χ ≠ 1) {ψ} (hψ : IsPrimitive ψ) : gaussSum χ ψ * gaussSum χ⁻¹ ψ⁻¹ = Fintype.card R` — :188;
  `gaussSum_sq {χ} (hχ₁ : χ ≠ 1) (hχ₂ : IsQuadratic χ) {ψ} (hψ : IsPrimitive ψ) : gaussSum χ ψ ^ 2 = χ (-1) * Fintype.card R` — :222;
  `theorem gaussSum_frob (χ ψ) : gaussSum χ ψ ^ p = gaussSum (χ ^ p) (ψ ^ p)` — :245;
  `MulChar.IsQuadratic.gaussSum_frob (hp : IsUnit (p : R)) … : gaussSum χ ψ ^ p = χ p * gaussSum χ ψ` — :254.
  MulChar: `sum_eq_zero_of_ne_one [IsDomain R'] (hχ : χ ≠ 1) : ∑ a, χ a = 0` — NumberTheory/MulChar/Basic.lean:607;
  `sum_one_eq_card_units` — :614; `inv_apply'` — :323.
- Импорт: `Mathlib.NumberTheory.GaussSum` (или весь Mathlib — как в x_alt_finset.lean).
  ⓘ В основном пути (S1–S6) суммы Гаусса НЕ нужны — только в Alt3 (§4).

### (v) floor/деление: Nat/Int
- `Nat.div_add_mod` — core; свидетельства: Mathlib/Order/Filter/AtTopBot/Finite.lean:92 (`rw [← Nat.div_add_mod]`),
  Data/Fin/Basic.lean:449 (`Nat.div_add_mod'`), Data/Nat/ModEq.lean:52.
- `Nat.mod_eq_of_lt` — core; Order/RelSeries.lean:546, PellMatiyasevic.lean:591,632.
- `Int.ediv_add_emod`/`emod_add_ediv` — в дереве Mathlib НЕ найдены (0 использований): в основном
  пути НЕ нужны (S4a работает целиком в ℕ: b·r = p·(b·r/p) + (b·r)%p, далее каст в ℤ).
  Для NL15 (если h₋ через Int.ediv) проверить в 1-й сессии: `Int.ediv_mul_cancel`, `Int.ediv_eq_of_eq_mul`
  или аналог в core (в Data/Int дерева их нет); запасной путь: NL14 + док-во `S = p·(S/p)` вручную
  через `Int.emod`/касты.
- Остаточная арифметика: `Nat.mul_mod`, `Nat.mod_mod`, `Nat.mod_eq_of_lt`, `Nat.ModEq`-машинерия
  (Data/Nat/ModEq.lean — использования в Mathlib), `Nat.Coprime` (Data/Nat/Coprime.lean),
  `Nat.Prime.dvd_of_dvd_pow` — стандартны.

### (vi) перестановки сумм
- `Finset.sum_bij` (7 аргументов: toFun, mem, inj, surj, eq) — см. (i); `Finset.sum_bij'` — комбинаторика.
- `Fintype.sum_bijective e e.bijective …` — NumberTheory/Ostrowski.lean:74 (образец применения);
  биекции умножения на юнит/элемент поля: `a.mulLeft_bijective` (a : Rˣ) — GaussSum.lean:80;
  `mulLeft_bijective₀ b hb` (поле, b ≠ 0) — GaussSum.lean:183; `AddGroup.addLeft_bijective` — AddCharacter.lean:244.
  Эти биекции — готовый инструмент для Alt2 (ZMod-перестановки).
- Для биекции r ↦ (b·r) mod p на {1..p−1} (NL11): прямой путь — `Finset.sum_bij` с обратным
  отображением l ↦ (c·l) mod p, c ≡ b⁻¹ (mod p); существование c — из hcop (Bezout в `Nat`:
  `Nat.Coprime` ⟹ ∃, точное имя проверить: кандидаты в Data/Nat/Coprime.lean / Data/Nat/ModEq.lean).

### (vii) порядок элемента (для hord, NL5, NL8)
- `orderOf`, `orderOf_dvd_iff_pow_eq_one`-семейство — GroupTheory/OrderOfElement.lean (имена-кандидаты
  проверить #check; в дереве — множество использований: `orderOf` в NumberTheory/MulChar/Basic.lean:205
  (`gaussSum_mul_gaussSum_pow_orderOf_sub_one` использует `orderOf`, `pow_orderOf_eq_one`)).
- Для NL8 удобнее работать в (ZMod p)ˣ (поле p-простое, b ≠ 0 ⟹ юнит): `Units.mk0`, степени юнита
  совпадают со степенями b в ZMod p.

---

## 4. РИСКИ И ОБХОДЫ

**R1 (главный). Биекции/перестановки по вычетам mod p (NL8–NL11).** Боль возьмёт на себя
(а) инъективность r_i на range (p−1) — требует сцепки ℕ-% с `orderOf`-теорией (сравнение степеней
в ZMod p: b^i = b^j ⟹ …), (б) существование c ≡ b⁻¹ и (в) доказательство того, что φ(r) = (b·r)%p
и ψ(l) = (c·l)%p взаимно обратны на {1..p−1} (цепочки `Nat.mul_mod`/`mod_mod`).
- Обход A (рекомендуется при застревании): **ZMod-гибрид** — все «модульные» биекции на уровне
  `ZMod p`: единица u := (b : ZMod p) (≠ 0 ⟹ юнит); биективность умножения — готовые
  `mulLeft_bijective`/`mulLeft_bijective₀`; сводимость ℕ-суммы к ZMod-сумме — мост через
  `ZMod.val` (val_natCast_of_lt: :95, natCast_zmod_val: :205, val_injective: :626) + `Fintype.sum_bijective`.
  ⌊⌋-части (зависящие от представителя) при этом остаются в ℕ: гибрид по суммам, не по слагаемым.
- Обход B: вынести перечисление в ГИПОТЕЗУ теоремы (h_res : r_i пробегает 1..p−1 биективно) —
  доказать свёртку (NL10–NL12) при гипотезе, сшивку с full-reptend отложить (правило остановки
  фазы 3: частичный результат ценен).
- Обход C (контрольный, без биекций): полупериодный путь — из midy_reduce_k1 (✔) + 13z:
  X = Σ_{i<m} ls(r_i)·(2d_i − (b−1)); слагаемое f(i) имеет период m (нужны: ls(p−r)=−ls(r),
  d_{i+m} = b−1−d_i) ⟹ 2X = Σ_{r=1}^{p−1}ls(r)(2⌊br/p⌋−(b−1)) = 2E (Σls = 0 по ортогональности).
  Эквивалентная сложность, биекция нужна на полупериоде — не проще; держать как проверку.

**R2. ⌊⌋ и касты Nat/ℤ.** (b·r)/p в ℕ; в ℤ-суммах — каст. Ошибки знаков/кастов — главный
источник правок. Меры: NL1 формулировать как ℤ-равенство сразу; после линейных шагов — `ring`/`norm_num`;
не вводить Int.ediv в основном пути (R-раздел (v)); для d_i = (b·r_i)/p не нужна отдельная лемма —
это определение.

**R3. orderOf/примитивность.** Гипотеза `hord : orderOf (b : ZMod p) = p - 1` на не-юните может
капризничать (orderOf-теоремы чаще для групп). Обходы: (i) формулировать на `(ZMod p)ˣ` через
`Units.mk0`; (ii) заменить на эквивалентную гипотезу «∀ j, 0 < j → j < p−1 → (b : ZMod p)^j ≠ 1»
(тогда NL5/NL8 доказываются в 5 строк; эквивалентность — отдельная comp-2 лемма); (iii) проверить
существование `ZMod.unitOfCoprime` (в дереве не найден — см. (ii) §3; возможно, переехал в core).

**R4. Целостность p | S (NL13/NL14).** Σ_{x∈F_p} quadraticChar(x)·x = 0 нужно доказывать в ZMod p.
Варианты: (а) через представление χ(x) = #{y | y²=x} − 1 и Σ_x x² = 0 (сумма степеней по полю,
p ≥ 5); (б) ортогональность MulChar (sum_eq_zero_of_ne_one :607) неприменима напрямую (есть вес x);
(в) **если застрянет** — отказаться от h₋-формы и публиковать `(p : ℤ)·X = -(b+1)·S`
(деление-free; p=3 при этом тоже работает — можно ослабить hp до 3 ≤ p). Замечание: p = 3 — точка
разрыва (S = −1), отсюда hp : 7 ≤ p в целевой формулировке с h₋.

**R5. Вырожденные p (2, 3, 5).** p = 2: sgn/χ-аргументы вырождаются (χ(−1) и пр.); p = 3: p ∤ S;
p = 5 (≡1 mod 4): S = 0 — работает, но классический h₋ = 0. Единая гипотеза `7 ≤ p` снимает всё.
Проверить, что [Fact p.Prime] + 7 ≤ p даёт p ≠ 2 автоматически для `eq_one_or_neg_one`-типа лемм
(нужно (b : ZMod p) ≠ 0: из hcop).

**R6. Имена core-лемм.** Finset.sum_range_*, sum_bij, Nat.div_add_mod, Nat.mod_eq_of_lt определены
в ядре (в дереве Mathlib отсутствуют определения — только использования). В первую сессию прогнать
#check-список (§3 (i), (v), (vii) — помеченные «проверить»). Расхождений в сигнатурах не ожидается
(все перечисленные используются в Mathlib в текущем виде).

**R7. Интерфейс res-a (13z).** Если 13z придёт в форме `(r_i/p) = (−1)^i` на полупериоде или в
ZMod-касте — адаптер NL6 (comp 1–2). Единственное жёсткое требование фазы 3: IN13z для ВСЕХ
i < p−1 в ℤ-форме `sgn i = ls (r i)`.

**R8. χ₄ (путь at_neg_one).** Для ls(−1) = −1 при p % 4 = 3 предпочтителен обход БЕЗ χ₄:
`legendreSym.eq_neg_one_iff` (:190) + `ZMod.exists_sq_eq_neg_one_iff` (:285). χ₄-значения (для Alt1)
искать в LegendreSymbol/ZModChar.lean или DirichletCharacter (не проверено — низкий приоритет).

---

## 5. ПЕРВЫЙ ШАГ ДЛЯ РЕАЛИЗАЦИИ

**Рекомендация: начать с «батча-0» инфраструктуры — три независимые леммы сложности 1,
общие для всех путей, плюс #check-прогон имён core:**

1. `#check`-прогон (10 мин): `Finset.sum_range_succ`, `Finset.sum_range_add`, `Finset.sum_bij`,
   `Nat.div_add_mod`, `Nat.mod_eq_of_lt`, `Nat.Coprime`-Bezout (∃ c : ℕ, (b·c) % p = 1 из hcop),
   `orderOf_dvd_iff_pow_eq_one` (или аналог), `ZMod.unitOfCoprime` (ожидаемо отсутствует — строить
   через `Units.mk0`).
2. **NL1 `term_floor_mod_eq`** (comp 1): единственная «содержательная» лемма, не зависящая ни от
   чего, кроме core: `(p : ℤ) * ((b * r / p : ℕ) : ℤ) = (b * r : ℤ) - ((b * r % p : ℕ) : ℤ)`
   (из `Nat.div_add_mod`, каст, ring). Разблокирует S4a — ядро свёртки.
3. **NL3 `ls_mod_nat`** (comp 1): инвариантность символа Лежандра к вычету (из
   `legendreSym.mod`, Basic.lean:176): нужна в NL4 и NL11.
4. **NL2-мост range↔Icc** (comp 1–2): фиксация индексного соглашения для E и S
   (рекомендуется `Finset.Icc 1 (p-1)` + χ(0)-обнуление при переходах через range p).

Сразу после них — NL5 (`ls b = -1`, comp 2) и NL8 (инъективность, comp 3): это разведка боем
двух главных рисков R3/R1 до того, как вкладываться в NL11.

---

## СТАТУС РЕАЛИЗАЦИИ (07.09, волна 2-3; дополнено res-β6 22:15)

### Сделано (волны 1–2, все файлы rc=0 на прогоне 21:08–21:47; см. ath/lean/COMPILE_STATUS.md)

| NL / шаг | Статус | Где |
|---|---|---|
| 13z (IN13z, ℤ-форма) | ✅ | x_alt_hminus.lean `z13`; **Int-версия** x_13z_int.lean `a2_z13_int` (sgn i = legendreSym p (r i)), `a2_form` (sgn i = legendreSym p ((b^i : ZMod p).val)), `a2_sgn_half_pm1`, `a2_z13_quadraticChar` |
| h₋-определение, целость | ✅ | x_alt_hminus.lean: `dirichletSum`, `hminus`, `a1_divisibility` ((p:ℤ) ∣ dirichletSum, p≥5), `a1_hminus_int`, ZMod-суммы (`a1_sum_range_zmod`, `a1_char_sum_mul_zero`, `a1_sum_char_zero`) |
| NL1 term_floor_mod_eq | ✅ | conv_batch0.lean `cb0_term_floor_mod_eq`; digits_rests.lean `dr_mul_div_eq_sub_mod_int` / `dr_div_add_mod` |
| NL2 ls_zero + мосты range↔Icc | ✅ | conv_batch0.lean (`cb0_ls_zero`, `cb0_sum_Icc_eq_range`); conv_batch1.lean (`cb1_sum_range_eq_sum_Icc`, `cb1_sum_Icc_eq_sum_range`, `cb1_sum_range_of_zero_eq_sum_Icc`) |
| NL3 ls_mod_nat | ✅ | conv_batch0.lean `cb0_ls_mod_nat`, `cb0_ls_mod_nat_ls` |
| NL5 ls_base_neg: χ(b) = −1 | ✅ | conv_batch1.lean `cb1_ls_base_neg` (+ `cb1_ls_base_neg_zmod`, `cb1_ls_base_neg_ls`, `cb1_odd_pow_half`, `cb1_pow_half_eq_neg_one`) |
| NL8 residue_injOn | ✅ | conv_batch1.lean `cb1_residue_injOn` (+ `cb1_zmod_pow_inj`, `cb1_mul_left_bijective`, `cb1_sum_univ_mul_left`) |
| NL6 ls_sgn (адаптер 13z) | ✅ не нужен | 13z сдан сразу в требуемой ℤ-форме (x_13z_int.lean) — отдельный адаптер не понадобился |
| NL13/NL14 (S5: целость p∣S) | ✅ | x_alt_hminus.lean (`a1_char_sum_mul_zero`, `a1_dirichletSum_zmod_zero`, `a1_divisibility`) — сделано раньше плана (для h₋-определения) |
| S3 в АБСТРАКТНОЙ МОДЕЛИ H1–H3 | ✅ | conv_s3.lean (207 строк): `s3_main` (X = E при гипотезах s3_longdiv/s3_z13/s3_bijection), `s3_sum_bij_rests`, `s3_summand_rewrite`, mul_comm-варианты `s3_main_mul_comm` |
| Вспомогательная арифметика | ✅ | digits_rests.lean (15 лемм: floor = Nat.div и пр.) |
| Численные свидетели | ✅ | witness_hminus.lean `wh_main7/19/23` (X = −11·hminus для p=7/19/23, b=10); num_verify.py/report/table — 434/434 для p<20000 |

### В работе (волна 3, ~21:55)
- **conv_s3_real.lean** (res-β2) — сшивка модели H1–H3 с конкретными r_i = b^i mod p:
  H2 уже есть (x_13z_int.lean), H1 — из digits_rests.lean/conv_batch0.lean; H3 требует
  досбора NL7 (1 ≤ r_i ≤ p−1, кирпичи в digits_rests: `dr_mod_lt`, `dr_mod_ne_zero_of_not_dvd`)
  и NL9 (сюръективность по мощности, поверх `cb1_residue_injOn`), затем NL10-конкретика
  (реиндексация sums по range (p−1) ↔ Icc 1 (p−1)).
- **conv_s4.lean** (res-β3) — шаг S4 (сердце свёртки): NL11 `eisenstein_perm`
  (Σ_{r∈Icc} ls r·((b·r)%p) = ls b · S; биекция r ↦ (b·r) mod p; кирпичи NL2–NL5 и
  биекции умножения готовы в conv_batch1) и NL12 `el_main` (p·E = (b+1)·S) — ЕДИНСТВЕННЫЙ
  полностью не тронутый блок NL-плана.
- witness_p7.lean (res-β1): discr = −7 + classNumber = 1 (integral_basis уже доказан);
  witness_p19.lean / witness_p23.lean (res-β4/β5): integral_basis + discr по образцу p=7.

### Осталось (волна 3 → волна 4)
- NL4 (внутри NL11), NL7, NL9, NL10-конкретика, NL11, NL12, NL15-общая сборка
  (частные wh_main7/19/23 уже есть; общая X = −(b+1)·h₋ — после S3-реал + S4 + S6).
- Общая теорема фазы 3: **x_alt_convolve.lean** (или финал conv_s4) — см. LEAN_TODO.md §4.2 (iv).
- Полный план волны 4 с оценками: LEAN_TODO.md §4.2 (пункты (i)–(vi)) — финалы p=7/19/23
  (classNumber), сшивка S3-реал+S4, x_alt_class_number.lean, аналитика (В).
