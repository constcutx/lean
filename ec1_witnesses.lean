/-
# ec1_witnesses.lean — витрины EC1: b^k = 2P² ± 1, паттерн T47, мост Рамануджан–Нагель
(LEANIFY §107, P3; агент A12-EC1; 2026-09-13; namespace Ec1Witnesses)

Машинно проверяемые витрины и частичные леммы линии EC1 проекта
(`ath/research/ec1_elliptic_curves.md`, `ath/research/FIN14_PELL_CLASSIFICATION.md`,
строка 107 плана LEANIFY, `ath/docs/LEANIFY_PLAN.md`).

## Что такое EC1
Уравнение `b^k = 2P² ± 1` (= целые точки суперэллиптических кривых y² = (x^k ∓ 1)/2)
связывает: ord_{P²}(b) и паттерн T47 (T = k для знака «+», T = 2k для знака «−»),
репьюниты Стёрмера R_k(b) = (b^k−1)/(b−1), уравнения Рамануджана–Нагеля x²+7 = 2ⁿ и
Пелля x² − 2y² = ±1. Два канонических нетривиальных свидетеля проекта:

  * **7² = 2·5² − 1 = 2·25 − 1** (знак «−», k = 2, P = 5) — пелль-свидетель,
    ⟺ Р–Н решение 5² + 7 = 2⁵ (`rn_5_5`, мост `bridge_5_5`);
  * **3⁵ = 2·11² + 1 = 2·121 + 1** (знак «+», k = 5, P = 11) — квадрат-репьюнит
    Стёрмера R₅(3) = 1+3+9+27+81 = 121 = 11², ⟺ Р–Н решение 11² + 7 = 2⁷
    (`rn_11_7`, мост `bridge_11_7`).

## Что формализовано здесь (безусловно, без sorry/axiom/native_decide)
1. Витрины EC1 (norm_num) и переиспользование `pell_witnesses.lean` (импорт
   `PellWitnesses.pell_7_5`, `pell_41_29`, `pell_239_169_sub`, `pell_1393_985_sub`);
2. **11³ = 1331 не представимо как 2P² ± 1** (обе ветви: 665 и 666 строго между
   25² и 26²; ни для какого P — тем более для простого);
3. Мост Р–Н ⇄ EC1: 5²+7 = 2⁵, 11²+7 = 2⁷ (общий `rn_bridge` + витрины всех 5 решений);
   конечная эмпирика `rn_small_check` (x ≤ 181, n ≤ 15 — ровно 5 решений; полнота — теорема
   Нагеля 1948, L4, не формализована);
4. **T47-конгруэнции**: b^k = 2P²+1 ⟹ b^k ≡ 1 (mod P²); b^k = 2P²−1 ⟹ b^k ≡ −1 (mod P²);
   следствия для T = ord_{P²}(b) (T | k для «+», T | 2k и T ∤ k для «−» при P ≥ 2);
   витрины T47: ord_{25}(7) = 4 = 2k, ord_{121}(3) = 5 = k (и Виферих-равенство 3¹⁰ ≡ 1 mod 121);
5. **Опровержение леммы в ошибочной записи**: ∀-утверждение «b^k = 2P²−1 (P>2 простое, k>1)
   ⟹ (b,k,P) = (3,5,11)» ЛОЖНО: контрпример — сам EC1-свидетель (7,2,5)
   (`not_ec1_minus_claim`); правильная форма знака — «+» (3⁵ = 2·11²+1);
6. k = 2, знак «+»: решений с простым P > 2 нет (`plus_sq_odd_prime_false`, элементарно);
7. **Частичная уникальность (3,5,11)**: если 2 ≤ b, 1 < k, P — простое > 2 и b^k = 2P²+1,
   то элементарно b = 3 и R_k(3) = P² (`plus_reduction` — сведение к репьюнитам Стёрмера);
   с конечной проверкой k ≤ 14 (3^k, P < 1600, `stoermer_check`) получаем безусловную
   теорему `ec1_plus_unique_small`: при k ≤ 14 единственное решение — (3,5,11).

## Что ПРИЗНАНО ГЛУБОКИМ (L4, цитаты, в Lean не формализуется)
* **Стёрмер 1897**: (xⁿ−1)/(x−1) = y², n ≥ 3 имеет только (x,n,y) = (3,5,11), (7,4,20).
  Именно этот результат (в форме «R_k(3) = P², k>12» и «(7,4,20)») закрывает
  БЕСКОНЕЧНУЮ часть уникальности (3,5,11) при k > 14 и пару (7,20) со знаком «−», k=4;
* **Нагель 1948**: x²+7 = 2ⁿ имеет ровно 5 решений (1,3),(3,4),(5,5),(11,7),(181,15) —
  полная полнота `rn_small_check`;
* **Люнгрен 1942/43** (Ljunggren, также Нагель–Люнгрен): x³+1 = 2y² ⟹ (x,y) = (1,1),(23,78);
  x²+1 = 2y⁴ ⟹ (x,y) = (239,13) — витрина 239 в pell_witnesses;
* **Cohn 1996** (Perfect Pell powers) и **Бюго–Миньотт–Сиксек 2006** (Лебег–Нагель,
  Bugeaud–Mignotte–Siksek, Compositio Math. 142) — конечность/классификация k ≥ 3;
* **Данные (не в Lean)**: Пелль x²−2y² = −1 до 10¹² — 48 решений, T ∈ {2,4} без исключений,
  Виферих b^{P−1} ≡ 1 (mod P²) — 0 нарушений; см. `ec1_elliptic_curves.md` §3.2, Г2/Г3.

Примечание к записи леммы: в брифе фигурировало «b^k = 2P²−1 … ⟹ (3,5,11)», но при
знаке «−» и k = 2 есть бесконечное пелль-семейство (7,2,5), (41,2,29), (8119,2,5741), …;
правильная формулировка уникальности — для знака «+» (3⁵ = 2·11²+1). Оба факта
отражены в коде (`not_ec1_minus_claim`, `ec1_plus_unique_small`).

Техника: norm_num / ring / nlinarith / omega / decide (kernel-level, без native_decide).
Реестры проекта не трогались.
Сборка (cwd = ath/lean):
  python3 m2_compile.py ec1_witnesses.lean --olean
-/

import Mathlib
import pell_witnesses

namespace Ec1Witnesses

-- ============================================================
-- §1. Витрины EC1 (числа)
-- ============================================================

/-- 🎯 EC1-витрина «−»: 7² = 2·5² − 1 = 2·25 − 1.
Переиспользует `PellWitnesses.pell_7_5` (7² + 1 = 2·5²) — свидетель пелль-цепочки. -/
theorem witness_7_5 : (7 : ℕ) ^ 2 = 2 * 5 ^ 2 - 1 := by
  have h := PellWitnesses.pell_7_5
  omega

/-- Та же витрина в записи «2·25 − 1». -/
theorem witness_7_25 : (7 : ℕ) ^ 2 = 2 * 25 - 1 := by norm_num

/-- ℤ-форма витрины (7,5): 7² − 2·5² = −1 (переиспользование `PellWitnesses`). -/
theorem witness_7_5_int : (7 : ℤ) ^ 2 - 2 * (5 : ℤ) ^ 2 = -1 :=
  PellWitnesses.pell_7_5_int

/-- 🎯 EC1-витрина «+»: 3⁵ = 2·11² + 1 = 2·121 + 1 (единственное нетривиальное, k > 1). -/
theorem witness_3_5_11 : (3 : ℕ) ^ 5 = 2 * 11 ^ 2 + 1 := by norm_num

/-- Та же витрина в записи «2·121 + 1». -/
theorem witness_3_121 : (3 : ℕ) ^ 5 = 2 * 121 + 1 := by norm_num

/-- ℤ-форма витрины (3,5,11). -/
theorem witness_3_5_11_int : (3 : ℤ) ^ 5 = 2 * (11 : ℤ) ^ 2 + 1 := by norm_num

/-- Квадрат-репьюнит Стёрмера: R₅(3) = 1 + 3 + 9 + 27 + 81 = 121 = 11². -/
theorem repunit_square_3_5 : 1 + 3 + 3 ^ 2 + 3 ^ 3 + 3 ^ 4 = 11 ^ 2 := by norm_num

/-- То же через обобщённый репьюнит: (3⁵ − 1)/2 = 11². -/
theorem repunit_square_3_5_div : (3 ^ 5 - 1) / 2 = 11 ^ 2 := by norm_num

/-- «−»-ветвь, k = 2, P = 29 (простое): 41² = 2·29² − 1 — второй пелль-свидетель
(переиспользование `PellWitnesses.pell_41_29`); к нему же применим Р–Н-мост. -/
theorem witness_41_2_29 : (41 : ℕ) ^ 2 = 2 * 29 ^ 2 - 1 := by
  have h := PellWitnesses.pell_41_29
  omega

/-- (239, 169): 239² = 2·169² − 1 — P = 169 НЕ простое (169 = 13²); ср. Ljunggren-витрину. -/
theorem witness_239_2_169 : (239 : ℕ) ^ 2 = 2 * 169 ^ 2 - 1 :=
  PellWitnesses.pell_239_169_sub

/-- (1393, 985): 1393² = 2·985² − 1 — P = 985 = 5·197 не простое. -/
theorem witness_1393_2_985 : (1393 : ℕ) ^ 2 = 2 * 985 ^ 2 - 1 :=
  PellWitnesses.pell_1393_985_sub

-- ============================================================
-- §2. 11³: проверка «= 2P² ± 1» — отрицательный ответ
-- ============================================================

/-- 🔍 **11³ = 1331 не представимо как 2P² ± 1 ни для какого P** (тем более простого):
«−»-ветвь требует P² = 666, «+»-ветвь — P² = 665, а 665 и 666 лежат строго между
25² = 625 и 26² = 676. (11 задействовано в EC1 иначе — как P в 3⁵ = 2·11²+1.) -/
theorem eleven_cube_not_ec1 :
    ¬ ∃ P : ℕ, (11 : ℕ) ^ 3 = 2 * P ^ 2 - 1 ∨ (11 : ℕ) ^ 3 = 2 * P ^ 2 + 1 := by
  rintro ⟨P, h | h⟩
  · have hP2 : P ^ 2 = 666 := by omega
    have h25 : (25 : ℕ) ^ 2 = 625 := by norm_num
    have h26 : (26 : ℕ) ^ 2 = 676 := by norm_num
    by_cases hle : P ≤ 25
    · have hple : P ^ 2 ≤ 25 ^ 2 := pow_le_pow_left' hle 2
      omega
    · have hge : 26 ^ 2 ≤ P ^ 2 := pow_le_pow_left' (by omega : 26 ≤ P) 2
      omega
  · have hP2 : P ^ 2 = 665 := by omega
    have h25 : (25 : ℕ) ^ 2 = 625 := by norm_num
    have h26 : (26 : ℕ) ^ 2 = 676 := by norm_num
    by_cases hle : P ≤ 25
    · have hple : P ^ 2 ≤ 25 ^ 2 := pow_le_pow_left' hle 2
      omega
    · have hge : 26 ^ 2 ≤ P ^ 2 := pow_le_pow_left' (by omega : 26 ≤ P) 2
      omega

/-- Следствие: 11³ не равно 2P²±1 и для простого P. -/
theorem eleven_cube_not_ec1_prime :
    ¬ ∃ P : ℕ, Nat.Prime P ∧ ((11 : ℕ) ^ 3 = 2 * P ^ 2 - 1 ∨ (11 : ℕ) ^ 3 = 2 * P ^ 2 + 1) := by
  rintro ⟨P, -, h⟩
  exact eleven_cube_not_ec1 ⟨P, h⟩

-- ============================================================
-- §3. Мост Рамануджан–Нагель ⇄ EC1
-- ============================================================

/-- Р–Н (5,5): 5² + 7 = 2⁵ = 32. -/
theorem rn_5_5 : (5 : ℕ) ^ 2 + 7 = 2 ^ 5 := by norm_num

/-- Р–Н (11,7): 11² + 7 = 2⁷ = 128. -/
theorem rn_11_7 : (11 : ℕ) ^ 2 + 7 = 2 ^ 7 := by norm_num

/-- Р–Н (1,3): 1² + 7 = 2³ (тривиальное решение, k = 1). -/
theorem rn_1_3 : (1 : ℕ) ^ 2 + 7 = 2 ^ 3 := by norm_num

/-- Р–Н (3,4): 3² + 7 = 2⁴ (тривиальное решение, k = 1). -/
theorem rn_3_4 : (3 : ℕ) ^ 2 + 7 = 2 ^ 4 := by norm_num

/-- Р–Н (181,15): 181² + 7 = 2¹⁵ (тривиальное решение, k = 1). -/
theorem rn_181_15 : (181 : ℕ) ^ 2 + 7 = 2 ^ 15 := by norm_num

/-- Общий мост: если x² + 7 = 2ⁿ (решение Р–Н), то 2·(2ⁿ − 7) = 2x² —
подстановка x² в EC1-форму «2x² ± 1». -/
theorem rn_bridge (x n : ℕ) (h : x ^ 2 + 7 = 2 ^ n) :
    2 * (2 ^ n - 7) = 2 * x ^ 2 := by
  omega

/-- 🎯 Мост для (5,5): 2·(2⁵ − 7) − 1 = 7² (EC1 «−», P = 5). -/
theorem bridge_5_5 : 2 * (2 ^ 5 - 7) - 1 = (7 : ℕ) ^ 2 := by norm_num

/-- 🎯 Мост для (11,7): 2·(2⁷ − 7) + 1 = 3⁵ (EC1 «+», P = 11). -/
theorem bridge_11_7 : 2 * (2 ^ 7 - 7) + 1 = (3 : ℕ) ^ 5 := by norm_num

set_option maxRecDepth 40000

/-- 🔍 Конечная эмпирика Р–Н: в диапазоне x ≤ 181, n ≤ 15 уравнение x² + 7 = 2ⁿ
имеет ровно 5 решений (1,3), (3,4), (5,5), (11,7), (181,15) — две последние пары
нетривиальны и дают EC1-витрины (5,5) и (11,7). Полная классификация (отсутствие
решений вне диапазона) — теорема Нагеля 1948 (L4, не формализована). -/
theorem rn_small_check :
    ∀ n : Fin 16, ∀ x : Fin 182, x.val ^ 2 + 7 = 2 ^ n.val →
      (x.val = 1 ∧ n.val = 3) ∨ (x.val = 3 ∧ n.val = 4) ∨ (x.val = 5 ∧ n.val = 5) ∨
      (x.val = 11 ∧ n.val = 7) ∨ (x.val = 181 ∧ n.val = 15) := by
  decide

-- ============================================================
-- §4. T47: конгруэнции mod P² и порядок ord_{P²}(b)
-- ============================================================

/-- T47 «+»: из b^k = 2P² + 1 следует b^k ≡ 1 (mod P²) (запись через `ZMod (P²)`). -/
theorem T47_plus {b P k : ℕ} (h : b ^ k = 2 * P ^ 2 + 1) :
    (b : ZMod (P ^ 2)) ^ k = 1 := by
  rw [← Nat.cast_pow, h]
  have hz : ((P ^ 2 : ℕ) : ZMod (P ^ 2)) = 0 := ZMod.natCast_self (P ^ 2)
  calc ((2 * P ^ 2 + 1 : ℕ) : ZMod (P ^ 2))
      = 2 * ((P ^ 2 : ℕ) : ZMod (P ^ 2)) + 1 := by push_cast; ring
    _ = 1 := by rw [hz]; norm_num

/-- T47 «−»: из b^k = 2P² − 1 следует b^k ≡ −1 (mod P²) (при P ≥ 2, чтобы 2P² − 1 ≥ 1). -/
theorem T47_minus {b P k : ℕ} (hP : 2 ≤ P) (h : b ^ k = 2 * P ^ 2 - 1) :
    (b : ZMod (P ^ 2)) ^ k = -1 := by
  have h2P : 2 ≤ 2 * P ^ 2 := by nlinarith
  have h1 : b ^ k + 1 = 2 * P ^ 2 := by omega
  have hcast : ((b ^ k : ℕ) : ZMod (P ^ 2)) + 1 = ((2 * P ^ 2 : ℕ) : ZMod (P ^ 2)) := by
    have hc : ((b ^ k + 1 : ℕ) : ZMod (P ^ 2)) = ((2 * P ^ 2 : ℕ) : ZMod (P ^ 2)) := by
      rw [h1]
    simpa using hc
  rw [Nat.cast_pow] at hcast
  have hz : ((2 * P ^ 2 : ℕ) : ZMod (P ^ 2)) = 0 := by
    have hz2 : ((P ^ 2 : ℕ) : ZMod (P ^ 2)) = 0 := ZMod.natCast_self (P ^ 2)
    calc ((2 * P ^ 2 : ℕ) : ZMod (P ^ 2))
        = 2 * ((P ^ 2 : ℕ) : ZMod (P ^ 2)) := by push_cast; ring
      _ = 0 := by rw [hz2]; norm_num
  rw [hz] at hcast
  exact eq_neg_of_add_eq_zero_left hcast

/-- T47 «+» ⟹ порядок T = ord_{P²}(b) делит k. -/
theorem T47_plus_orderOf {b P k : ℕ} (h : b ^ k = 2 * P ^ 2 + 1) :
    orderOf (b : ZMod (P ^ 2)) ∣ k := by
  rw [orderOf_dvd_iff_pow_eq_one]
  exact T47_plus h

/-- T47 «−» ⟹ T делит 2k и не делит k (P ≥ 2): b^{2k} = (−1)² = 1, а b^k = −1 ≠ 1. -/
theorem T47_minus_orderOf {b P k : ℕ} (hP : 2 ≤ P) (h : b ^ k = 2 * P ^ 2 - 1) :
    orderOf (b : ZMod (P ^ 2)) ∣ 2 * k ∧ ¬ orderOf (b : ZMod (P ^ 2)) ∣ k := by
  have hneg : (b : ZMod (P ^ 2)) ^ k = -1 := T47_minus hP h
  constructor
  · rw [orderOf_dvd_iff_pow_eq_one, show 2 * k = k + k by ring, pow_add, hneg]
    ring
  · intro hk
    rw [orderOf_dvd_iff_pow_eq_one] at hk
    have hzero : (2 : ZMod (P ^ 2)) = 0 := by
      have hone : (1 : ZMod (P ^ 2)) = -1 := hk.symm.trans hneg
      have h1 : (2 : ZMod (P ^ 2)) = (1 : ZMod (P ^ 2)) - (-1) := by ring
      rw [h1]
      nth_rewrite 1 [hone]
      ring
    have hdvd : P ^ 2 ∣ 2 := (CharP.cast_eq_zero_iff (ZMod (P ^ 2)) (P ^ 2) 2).mp hzero
    have hle : P ^ 2 ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    nlinarith [hP]

/-- Витрина T47 «−»: 7² = 2·5² − 1 ⟹ 7² ≡ −1 (mod 25). -/
theorem T47_witness_7_mod25 : (7 : ZMod (5 ^ 2)) ^ 2 = -1 :=
  T47_minus (by norm_num) (by norm_num : (7 : ℕ) ^ 2 = 2 * 5 ^ 2 - 1)

/-- Витрина T47 «+»: 3⁵ = 2·11² + 1 ⟹ 3⁵ ≡ 1 (mod 121). -/
theorem T47_witness_3_mod121 : (3 : ZMod (11 ^ 2)) ^ 5 = 1 :=
  T47_plus (by norm_num : (3 : ℕ) ^ 5 = 2 * 11 ^ 2 + 1)

/-- Виферих-форма витрины (3,5,11): 3¹⁰ ≡ 1 (mod 121) — 11 Виферих-простое по основанию 3
(11 − 1 = 10 = 2·5, T = 5 = k | P − 1). -/
theorem wieferich_11_base3 : (3 : ZMod (11 ^ 2)) ^ (11 - 1) = 1 := by decide

/-- 🎯 T47-витрина: ord_{25}(7) = 4 = 2k (знак «−», k = 2). -/
theorem order_7_mod25 : orderOf (7 : ZMod (5 ^ 2)) = 2 * 2 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 2 * 2)]
  constructor
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

/-- 🎯 T47-витрина: ord_{121}(3) = 5 = k (знак «+», k = 5). -/
theorem order_3_mod121 : orderOf (3 : ZMod (11 ^ 2)) = 5 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 5)]
  constructor
  · decide
  · intro m hm hm0
    interval_cases m <;> decide

/-- Согласованность: для свидетеля (7,2,5) T = ord_{25}(7) делит 2k = 4 и не делит k = 2. -/
theorem T47_orderOf_7_2_5 :
    orderOf (7 : ZMod (5 ^ 2)) ∣ 2 * 2 ∧ ¬ orderOf (7 : ZMod (5 ^ 2)) ∣ 2 :=
  T47_minus_orderOf (by norm_num) (by norm_num : (7 : ℕ) ^ 2 = 2 * 5 ^ 2 - 1)

/-- Согласованность: для свидетеля (3,5,11) T = ord_{121}(3) делит k = 5. -/
theorem T47_orderOf_3_5_11 : orderOf (3 : ZMod (11 ^ 2)) ∣ 5 :=
  T47_plus_orderOf (by norm_num : (3 : ℕ) ^ 5 = 2 * 11 ^ 2 + 1)

-- ============================================================
-- §5. Уникальность (3,5,11): опровержение ошибочной записи и частичная теорема
-- ============================================================

/-- ❌ **Лемма в записи «b^k = 2P²−1 … ⟹ (b,k,P) = (3,5,11)» ЛОЖНА**:
контрпример — сам EC1-свидетель (7,2,5) (7² = 2·5²−1, P = 5 простое, k = 2 > 1).
Семейство пелль-«−» (7,2,5), (41,2,29), (8119,2,5741), … бесконечно (единицы Z[√2]). -/
theorem not_ec1_minus_claim :
    ¬ (∀ b k P : ℕ, Nat.Prime P → 2 < P → 1 < k → b ^ k = 2 * P ^ 2 - 1 →
        (b, k, P) = (3, 5, 11)) := by
  intro H
  have h75 : (7 : ℕ) ^ 2 = 2 * 5 ^ 2 - 1 := by norm_num
  have hbad := H 7 2 5 (by norm_num) (by norm_num) (by norm_num) h75
  simp at hbad

/-- k = 2, знак «+»: b² = 2P² + 1 с простым нечётным P невозможно.
(Чётное b даёт чётное b²; нечётное b даёт b² ≡ 1 (mod 8), откуда 4 | P² и 2 | P.) -/
theorem plus_sq_odd_prime_false {b P : ℕ} (hP : Nat.Prime P) (hP2 : 2 < P)
    (h : b ^ 2 = 2 * P ^ 2 + 1) : False := by
  have hbodd : Odd b := by
    by_contra hcon
    have hev : Even b := Nat.not_odd_iff_even.mp hcon
    have hevk : Even (b ^ 2) := Nat.even_pow.mpr ⟨hev, by norm_num⟩
    have hodd : Odd (b ^ 2) := by
      rw [h]
      exact ⟨P ^ 2, by ring⟩
    exact Nat.not_even_iff_odd.mpr hodd hevk
  obtain ⟨c, hc⟩ := odd_iff_exists_bit1.mp hbodd
  rw [hc] at h
  have h4 : 2 * (c * (c + 1)) = P ^ 2 := by nlinarith [h]
  obtain ⟨t, ht⟩ := even_iff_exists_two_mul.mp (Nat.even_mul_succ_self c)
  have h4dvd : 4 ∣ P ^ 2 := ⟨t, by rw [← h4, ht]; ring⟩
  have h2dvd : 2 ∣ P ^ 2 := dvd_trans (by norm_num : 2 ∣ 4) h4dvd
  have h2P : 2 ∣ P := (show Nat.Prime 2 by norm_num).dvd_of_dvd_pow h2dvd
  rcases hP.eq_two_or_odd' with h2 | hodd
  · omega
  · exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2P)

/-- Элементарное сведение «+»-случая к репьюнитам Стёрмера: если 2 ≤ b, 1 < k,
P — простое > 2 и b^k = 2P²+1, то b = 3 и R_k(b) = (b^k−1)/(b−1) = P²,
т.е. квадрат-репьюнит (при b = 3: R_k(3) = P²).
Идея: b нечётно; b − 1 = 2m; из 2P² = (b−1)·R и m·R = P² (P простое) следует
m ∈ {1, P, P²}; m = P даёт b = 2P+1 и R ≥ b > P = R (противоречие размера),
m = P² даёт R = 1 < b (противоречие); остаётся m = 1, b = 3. -/
theorem plus_reduction {b k P : ℕ} (hb : 2 ≤ b) (hk : 1 < k) (hP : Nat.Prime P)
    (hP2 : 2 < P) (h : b ^ k = 2 * P ^ 2 + 1) :
    b = 3 ∧ (b ^ k - 1) / (b - 1) = P ^ 2 := by
  -- 1. b нечётно
  have hbodd : Odd b := by
    by_contra hcon
    have hev : Even b := Nat.not_odd_iff_even.mp hcon
    have hevk : Even (b ^ k) := Nat.even_pow.mpr ⟨hev, by omega⟩
    have hodd : Odd (b ^ k) := by
      rw [h]
      exact ⟨P ^ 2, by ring⟩
    exact Nat.not_even_iff_odd.mpr hodd hevk
  -- 2. b − 1 = 2m
  obtain ⟨c, hc⟩ := odd_iff_exists_bit1.mp hbodd
  obtain ⟨m, hm⟩ : ∃ m, b - 1 = 2 * m := ⟨c, by omega⟩
  -- 3. (b − 1) * R = b^k − 1 = 2P², откуда m * R = P²
  have hRmul : (b - 1) * ((b ^ k - 1) / (b - 1)) = b ^ k - 1 :=
    Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one b k)
  have hsub : b ^ k - 1 = 2 * P ^ 2 := by omega
  have hmR : m * ((b ^ k - 1) / (b - 1)) = P ^ 2 := by
    have h2 : 2 * (m * ((b ^ k - 1) / (b - 1))) = 2 * P ^ 2 := by
      calc 2 * (m * ((b ^ k - 1) / (b - 1)))
          = (2 * m) * ((b ^ k - 1) / (b - 1)) := by ring
        _ = (b - 1) * ((b ^ k - 1) / (b - 1)) := by rw [← hm]
        _ = b ^ k - 1 := hRmul
        _ = 2 * P ^ 2 := hsub
    nlinarith [h2]
  -- 4. нижняя оценка R ≥ b
  have hRb : b ≤ (b ^ k - 1) / (b - 1) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < b - 1)]
    have hbk : b ^ 2 ≤ b ^ k := pow_le_pow_right' (by omega : 1 ≤ b) (by omega : 2 ≤ k)
    have hmul : b * (b - 1) = b ^ 2 - b := by
      rw [Nat.mul_sub_left_distrib, mul_one, pow_two]
    rw [hmul]
    omega
  -- 5. m | P² ⟹ m = P^i, i ≤ 2; разбор случаев
  obtain ⟨i, _hi_le, hi_eq⟩ := (Nat.dvd_prime_pow hP).mp (show m ∣ P ^ 2 from ⟨_, hmR.symm⟩)
  by_cases hm1 : m = 1
  · refine ⟨by omega, ?_⟩
    rw [hm1, one_mul] at hmR
    exact hmR
  · have hi_ne : i ≠ 0 := fun hi0 => hm1 (by rw [hi_eq, hi0, pow_zero])
    have hi12 : i = 1 ∨ i = 2 := by omega
    rcases hi12 with hi1 | hi2
    · -- m = P: тогда b = 2P+1 и P = R ≥ b > P — противоречие
      have hmP : m = P := by rw [hi_eq, hi1, pow_one]
      rw [hmP] at hmR
      have hbP : b = 2 * P + 1 := by omega
      exfalso
      nlinarith [hmR, hRb, hbP, hP]
    · -- m = P²: тогда R = 1 < b ≤ R — противоречие
      have hmP2 : m = P ^ 2 := by rw [hi_eq, hi2]
      rw [hmP2] at hmR
      exfalso
      nlinarith [hmR, hRb, hP]

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- 🔍 Конечная проверка Стёрмера-базы b = 3: при k ≤ 14 и P < 1600 (а P² ≤ (3^14−1)/2,
так что P < 1600 покрывает все возможности) уравнение 3^k = 2P² + 1 с простым P > 2
имеет единственное решение k = 5, P = 11 (3⁵ = 243 = 2·121+1). Бесконечный случай k > 14 —
теорема Стёрмера 1897 о квадратах-репьюнитах (L4, не формализована). -/
theorem stoermer_check :
    ∀ k : Fin 15, ∀ P : Fin 1600, 3 ^ k.val = 2 * P.val ^ 2 + 1 → Nat.Prime P → 2 < P →
      k.val = 5 ∧ P.val = 11 := by
  decide
/-- 🎯 **Частичная теорема уникальности (3,5,11)**: если 2 ≤ b, 1 < k ≤ 14, P — простое > 2
и b^k = 2P² + 1, то (b,k,P) = (3,5,11). Использует сведение к репьюнитам
(`plus_reduction`) + конечную проверку `stoermer_check`; для k > 14 требуется теорема
Стёрмера 1897 (L4). -/
theorem ec1_plus_unique_small {b k P : ℕ} (hb : 2 ≤ b) (hk : 1 < k) (hk14 : k ≤ 14)
    (hP : Nat.Prime P) (hP2 : 2 < P) (h : b ^ k = 2 * P ^ 2 + 1) :
    (b, k, P) = (3, 5, 11) := by
  obtain ⟨hb3, hR⟩ := plus_reduction hb hk hP hP2 h
  subst hb3
  norm_num at hR
  have hPbound : P < 1600 := by
    have h1 : P ^ 2 ≤ (3 ^ 14 - 1) / 2 := by
      rw [← hR]
      exact Nat.div_le_div_right
        (Nat.sub_le_sub_right (pow_le_pow_right' (by norm_num : 1 ≤ 3) hk14) 1)
    have h2 : (3 ^ 14 - 1) / 2 < 1600 ^ 2 := by norm_num
    have h3 : P ^ 2 < 1600 ^ 2 := lt_of_le_of_lt h1 h2
    by_contra hcon
    rw [not_lt] at hcon
    have h4 : 1600 ^ 2 ≤ P ^ 2 := pow_le_pow_left' hcon 2
    omega
  have hcheck := stoermer_check ⟨k, by omega⟩ ⟨P, hPbound⟩ (by exact h) hP hP2
  obtain ⟨hk5, hP11⟩ := hcheck
  have hk5' : k = 5 := hk5
  have hP11' : P = 11 := hP11
  rw [hk5', hP11']

end Ec1Witnesses
