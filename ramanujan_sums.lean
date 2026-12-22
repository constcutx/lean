import Mathlib

-- ============================================================
-- ramanujan_sums.lean — СУММЫ РАМАНУДЖАНА c₉(n) И «ЦИФРЫ 142857»
-- (machine-checked витрина RAM-LEAN-CQ; namespace RamanujanSums)
--
-- МАТЕМАТИКА. Сумма Рамануджана (Ramanujan 1918)
--     c_q(n) = Σ_{1≤k≤q, gcd(k,q)=1} e^{2πi·k·n/q}.
-- Для q = 9 формула Клюйвера (Kluyver 1906)
--     c_q(n) = Σ_{d ∣ gcd(q,n)} d·μ(q/d)
-- даёт ЗАМКНУТУЮ ФОРМУ (доказано ниже, §4):
--     c₉(n) = 6·[9∣n] − 3·[3∣n] ∈ {6, −3, 0},
-- а именно c₉(n) = 6 ⇔ 9∣n; c₉(n) = −3 ⇔ 3∣n ∧ 9∤n; c₉(n) = 0 ⇔ 3∤n.
-- В частности (DR22): c₉(1..8) = [0,0,−3,0,0,−3,0,0], и
--     c₉(n) = 0  ⇔  n ∈ (ℤ/9)^× = {1,2,4,5,7,8}  (для 1 ≤ n ≤ 8).
--
-- «ЦИФРЫ 142857». Первый полный циклический десятичный период
--     1/7 = 0.(142857),  142857·7 = 999999.
-- Его шесть цифр {1,4,2,8,5,7} — это ровно множество {1,2,4,5,7,8}:
-- (а) ненулевые residues 1..8, не делящиеся на 3;
-- (б) единицы кольца ℤ/9 (взаимно простые с 9), # = φ(9) = 6;
-- (в) НУЛЕВОЕ МНОЖЕСТВО значений c₉(n), 1 ≤ n ≤ 8 (DR22);
-- (г) индексное множество исходного определения c₉ (суммирование по k с gcd(k,9)=1).
-- Это и есть «сближение с Рамунуджаном», проверяемое машиной: §2–§3.
--
-- КОНТЕКСТ ПРОЕКТА: ath/research/DR22_ramanujan.md (таблица c₉, нулевое
-- множество = (ℤ/9)^×, «индексное множество»), ath/research/ramanujan_sums_research.md
-- (T1 Клюйвер; M5: цифры 1/7 = нулевое множество c₉), ramanujan_sums_verification.md.
--
-- ДОКАЗАНО (0 sorry/axiom/native_decide/unsafe):
--   §2 витрины c₉: значения c₉(1)…c₉(9) (и c₉(0) = φ(9) = 6);
--      полная классификация: c₉ n = 0 ↔ ¬3∣n; c₉ n = −3 ↔ 3∣n ∧ ¬9∣n;
--      c₉ n = 6 ↔ 9∣n; c₉ n ≠ 0 ↔ 3∣n; c₉ n ∈ {6,−3,0};
--      таблица нулей: c₉ n = 0 ↔ n ∈ {1,2,4,5,7,8} при 1 ≤ n ≤ 8;
--      c₉ n = 0 ↔ Nat.Coprime n 9 при 1 ≤ n ≤ 8 (нули = единицы mod 9);
--      ненулевые в 1..8 ровно при n = 3, 6;
--   §3 витрины «142857»: 6 конъюнктов «цифра не делится на 3»;
--      list↔Finset соответствие [1,4,2,8,5,7] ↔ digitSet = {1,2,4,5,7,8};
--      digitSet = (Icc 1 8).filter (¬3∣·) = (Icc 1 8).filter (Coprime · 9);
--      все 6 цифр — единицы ℤ/9; card = 6 = φ(9);
--      вращения 142857·k (k = 1..6) — шесть циклических перестановок;
--      142857·7 = 999999, сумма цифр 27, знакопеременная сумма −11;
--   §4 формула Клюйвера для q = 9: определена cq q n = Σ_{d∣gcd(q,n)} d·μ(q/d)
--      через ArithmeticFunction.moebius (mathlib) и доказано СОГЛАСОВАНИЕ
--      ДВУХ ОПРЕДЕЛЕНИЙ: c9 n = cq 9 n (теорема c9_eq_cq), плюс классификация
--      значений cq 9 n (6 / −3 / 0) и витрина cq 9 1 = 0, cq 9 3 = −3, cq 9 9 = 6.
--
-- TODO (честно не формализовано, отложено):
--   (1) исходное определение Рамануджана через корни из единицы
--       c₉(n) = Σ_{k∈(ℤ/9)^×} e^{2πikn/9} и его равенство cq/c9 требуют
--       комплексного примитивного корня 9-й степени и тригонометрии
--       (суммы по парам ±1, ±2, ±4); в mathlib есть база (Complex.exp,
--       IsPrimitiveRoot), но это отдельная тяжёлая работа;
--   (2) тождество фон Штернека c_q(n) = μ(q/g)·φ(q)/φ(q/g), g = gcd(q,n)
--       (для q = 9 проверяется теми же случаями gcd ∈ {1,3,9});
--   (3) общий случай q ≠ 9 и аддитивно-мультипликативная теория c_q —
--       в mathlib сумм Рамануджана нет (на 2026-09: только RamanujanFormula
--       про модулярные формы, другое).
-- ============================================================

noncomputable section

open scoped BigOperators

namespace RamanujanSums

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- Сумма Рамануджана c₉ : ℕ → ℤ в замкнутой форме
`c₉(n) = 6·[9∣n] − 3·[3∣n]` (следствие формулы Клюйвера для q = 9, см. §4). -/
def c9 (n : ℕ) : ℤ := if 9 ∣ n then 6 else if 3 ∣ n then -3 else 0

/-- Шесть цифр периода 1/7 = 0.(142857) в порядке следования. -/
def digits142857 : List ℕ := [1, 4, 2, 8, 5, 7]

/-- Множество цифр циклического числа 142857 (в порядке возрастания); оно же
(ℤ/9)^× и нулевое множество c₉ на 1..8 (см. §3). -/
def digitSet : Finset ℕ := {1, 2, 4, 5, 7, 8}

-- ============================================================
-- §2. ВИТРИНЫ c₉, ТАБЛИЦА НУЛЕЙ, КЛАССИФИКАЦИЯ ЗНАЧЕНИЙ
-- ============================================================

theorem c9_one : c9 1 = 0 := by decide
theorem c9_two : c9 2 = 0 := by decide
theorem c9_three : c9 3 = -3 := by decide
theorem c9_four : c9 4 = 0 := by decide
theorem c9_five : c9 5 = 0 := by decide
theorem c9_six : c9 6 = -3 := by decide
theorem c9_seven : c9 7 = 0 := by decide
theorem c9_eight : c9 8 = 0 := by decide
theorem c9_nine : c9 9 = 6 := by decide

/-- c₉(0) = φ(9) = 6 (сумма по всем единицам ℤ/9). -/
theorem c9_zero : c9 0 = 6 := by decide

/-- Витрина одним утверждением: c₉(1..9) = [0,0,−3,0,0,−3,0,0,6]. -/
theorem c9_showcase :
    c9 1 = 0 ∧ c9 2 = 0 ∧ c9 3 = -3 ∧ c9 4 = 0 ∧ c9 5 = 0 ∧
      c9 6 = -3 ∧ c9 7 = 0 ∧ c9 8 = 0 ∧ c9 9 = 6 := by
  decide

/-- Полная классификация: c₉(n) = 0 ⇔ 3 ∤ n. -/
theorem c9_eq_zero_iff (n : ℕ) : c9 n = 0 ↔ ¬ 3 ∣ n := by
  unfold c9
  by_cases h9 : 9 ∣ n
  · have h3 : 3 ∣ n := (by decide : (3 : ℕ) ∣ 9).trans h9
    simp [h9, h3]
  · by_cases h3 : 3 ∣ n
    · simp [h9, h3]
    · simp [h9, h3]

/-- c₉(n) ≠ 0 ⇔ 3 ∣ n (дополнение к `c9_eq_zero_iff`). -/
theorem c9_ne_zero_iff (n : ℕ) : c9 n ≠ 0 ↔ 3 ∣ n := by
  simp only [ne_eq, c9_eq_zero_iff, not_not]

/-- c₉(n) = −3 ⇔ 3 ∣ n, но 9 ∤ n. -/
theorem c9_eq_neg_three_iff (n : ℕ) : c9 n = -3 ↔ 3 ∣ n ∧ ¬ 9 ∣ n := by
  unfold c9
  by_cases h9 : 9 ∣ n
  · have h3 : 3 ∣ n := (by decide : (3 : ℕ) ∣ 9).trans h9
    simp [h9, h3]
  · by_cases h3 : 3 ∣ n
    · simp [h9, h3]
    · simp [h9, h3]

/-- c₉(n) = 6 ⇔ 9 ∣ n (максимум, «полная сумма φ(9) = 6»). -/
theorem c9_eq_six_iff (n : ℕ) : c9 n = 6 ↔ 9 ∣ n := by
  unfold c9
  by_cases h9 : 9 ∣ n
  · simp [h9]
  · by_cases h3 : 3 ∣ n
    · simp [h9, h3]
    · simp [h9, h3]

/-- Область значений c₉: только 6, −3, 0. -/
theorem c9_eq_six_or_neg_three_or_zero (n : ℕ) :
    c9 n = 6 ∨ c9 n = -3 ∨ c9 n = 0 := by
  by_cases h9 : 9 ∣ n
  · exact Or.inl (by simp [c9, h9])
  · by_cases h3 : 3 ∣ n
    · exact Or.inr (Or.inl (by simp [c9, h9, h3]))
    · exact Or.inr (Or.inr (by simp [c9, h9, h3]))

/-- ТАБЛИЦА НУЛЕЙ (витрина): при 1 ≤ n ≤ 8
`c₉(n) = 0 ⇔ n ∈ {1,2,4,5,7,8}` — нули c₉ суть цифры 142857. -/
theorem c9_eq_zero_iff_mem (n : ℕ) (h1 : 1 ≤ n) (h8 : n ≤ 8) :
    c9 n = 0 ↔ n ∈ digitSet := by
  interval_cases n <;> decide

/-- Нули c₉ на 1..8 — ровно единицы ℤ/9 (машинная версия «нулевое множество
= (ℤ/9)^×», ср. DR22). -/
theorem c9_eq_zero_iff_coprime (n : ℕ) (h1 : 1 ≤ n) (h8 : n ≤ 8) :
    c9 n = 0 ↔ Nat.Coprime n 9 := by
  interval_cases n <;> decide

/-- Ненулевые значения c₉ в диапазоне 1..8 — ровно n = 3 и n = 6
(там c₉ = −3; значение 6 требует 9∣n и вне диапазона). -/
theorem c9_ne_zero_iff_mem (n : ℕ) (h1 : 1 ≤ n) (h8 : n ≤ 8) :
    c9 n ≠ 0 ↔ n = 3 ∨ n = 6 := by
  interval_cases n <;> decide

-- ============================================================
-- §3. ВИТРИНЫ «ЦИФРЫ 142857»: список, множество, единицы mod 9
-- ============================================================

/-- Витрина (6 конъюнктов): ни одна цифра 142857 не делится на 3. -/
theorem digits142857_not_dvd_three :
    ¬ 3 ∣ 1 ∧ ¬ 3 ∣ 4 ∧ ¬ 3 ∣ 2 ∧ ¬ 3 ∣ 8 ∧ ¬ 3 ∣ 5 ∧ ¬ 3 ∣ 7 := by
  decide

/-- В списке ровно 6 цифр. -/
theorem digits142857_length : digits142857.length = 6 := rfl

/-- Список цифр лежит в digitSet (сопоставление list → Finset). -/
theorem digits142857_mem_digitSet :
    1 ∈ digitSet ∧ 4 ∈ digitSet ∧ 2 ∈ digitSet ∧ 8 ∈ digitSet ∧
      5 ∈ digitSet ∧ 7 ∈ digitSet := by
  decide

/-- Обратное сопоставление (Finset → list): каждая цифра digitSet есть в списке. -/
theorem digitSet_mem_digits142857 :
    1 ∈ digits142857 ∧ 4 ∈ digits142857 ∧ 2 ∈ digits142857 ∧
      8 ∈ digits142857 ∧ 5 ∈ digits142857 ∧ 7 ∈ digits142857 := by
  decide

/-- Витрина: все шесть цифр — единицы ℤ/9 (взаимно просты с 9), 6 конъюнктов. -/
theorem digits142857_coprime_nine :
    Nat.Coprime 1 9 ∧ Nat.Coprime 4 9 ∧ Nat.Coprime 2 9 ∧
      Nat.Coprime 8 9 ∧ Nat.Coprime 5 9 ∧ Nat.Coprime 7 9 := by
  decide

/-- Все элементы digitSet — единицы ℤ/9. -/
theorem digitSet_coprime_nine : ∀ d ∈ digitSet, Nat.Coprime d 9 := by
  decide

/-- ЛЕММА О МНОЖЕСТВАХ: множество цифр = {n ∈ [1,8] : 3 ∤ n}. -/
theorem digitSet_filter_eq :
    (Finset.Icc 1 8).filter (fun n : ℕ => ¬ 3 ∣ n) = digitSet := by
  decide

/-- Равенство с определением через взаимную простоту: цифры 142857 — это
единицы ℤ/9 среди чисел 1..8. -/
theorem digitSet_eq_units :
    digitSet = (Finset.Icc 1 8).filter (fun n : ℕ => Nat.Coprime n 9) := by
  decide

/-- Поэлементная форма: при 1 ≤ n ≤ 8 «не делится на 3» ⇔ «n — цифра 142857». -/
theorem mem_digitSet_iff (n : ℕ) (h1 : 1 ≤ n) (h8 : n ≤ 8) :
    ¬ 3 ∣ n ↔ n ∈ digitSet := by
  interval_cases n <;> decide

/-- #цифр = 6 = φ(9) (#единиц ℤ/9). -/
theorem digitSet_card : digitSet.card = 6 := by
  decide

/-- φ(9) = 6 (totient mathlib) — численный стержень совпадения. -/
theorem totient_nine : Nat.totient 9 = 6 := by
  decide

/-- Витрина-арифметика циклического числа: 142857·7 = 999999. -/
theorem cyclic_seven : 142857 * 7 = 999999 := by
  norm_num

/-- 142857 = (10⁶ − 1)/7. -/
theorem cyclic_eq_div : 142857 = 999999 / 7 := by
  norm_num

/-- Шесть вращений 142857 — шесть циклических перестановок его цифр. -/
theorem rotations_142857 :
    142857 * 1 = 142857 ∧ 142857 * 2 = 285714 ∧ 142857 * 3 = 428571 ∧
      142857 * 4 = 571428 ∧ 142857 * 5 = 714285 ∧ 142857 * 6 = 857142 := by
  norm_num

/-- Сумма цифр 142857 равна 27. -/
theorem digit_sum_142857 : 1 + 4 + 2 + 8 + 5 + 7 = 27 := by
  norm_num

/-- Знакопеременная сумма цифр 142857 равна −11 (ср. §9 очерка: −11 для 1/7). -/
theorem alternating_sum_142857 : (1 : ℤ) - 4 + 2 - 8 + 5 - 7 = -11 := by
  norm_num

-- ============================================================
-- §4. ФОРМУЛА КЛЮЙВЕРА ДЛЯ q = 9: cq 9 n = c9 n
-- ============================================================

/-- Сумма Рамануджана c_q(n) в арифметическо-делённой форме Клюйвера (1906):
`cq q n = Σ_{d ∣ gcd(q,n)} d·μ(q/d)`, где μ — функция Мёбиуса mathlib
(`ArithmeticFunction.moebius`, значения в ℤ). При q = 9 даёт c9 (теорема
`c9_eq_cq`). -/
noncomputable def cq (q n : ℕ) : ℤ :=
  ∑ d ∈ (Nat.gcd q n).divisors, (d : ℤ) * ArithmeticFunction.moebius (q / d)

/-- μ(9) = 0 (9 = 3² не свободно от квадратов). -/
theorem moebius_nine : ArithmeticFunction.moebius 9 = 0 := by
  have h := ArithmeticFunction.moebius_apply_prime_pow (p := 3) (k := 2)
    (by norm_num : Nat.Prime 3) (by norm_num : (2 : ℕ) ≠ 0)
  rw [show (9 : ℕ) = 3 ^ 2 by norm_num]
  rw [h]
  norm_num

/-- μ(3) = −1 (простое). -/
theorem moebius_three : ArithmeticFunction.moebius 3 = -1 := by
  have h := ArithmeticFunction.moebius_apply_prime_pow (p := 3) (k := 1)
    (by norm_num : Nat.Prime 3) (by norm_num : (1 : ℕ) ≠ 0)
  rw [show (3 : ℕ) = 3 ^ 1 by norm_num]
  rw [h]
  norm_num

/-- Делители 9: {1, 3, 9}. -/
theorem divisors_nine : (Nat.divisors 9 : Finset ℕ) = {1, 3, 9} := by
  decide

/-- Делители 3: {1, 3}. -/
theorem divisors_three : (Nat.divisors 3 : Finset ℕ) = {1, 3} := by
  decide

/-- gcd(9, n) ∈ {1, 3, 9}: исчерпание случаев для q = 9 (gcd ∣ 9 = 3²,
а делители 9 — 1, 3, 9). -/
theorem gcd_nine_cases (n : ℕ) :
    Nat.gcd 9 n = 1 ∨ Nat.gcd 9 n = 3 ∨ Nat.gcd 9 n = 9 := by
  have hdvd : Nat.gcd 9 n ∣ (3 : ℕ) ^ 2 := by
    rw [show (3 : ℕ) ^ 2 = 9 by norm_num]
    exact Nat.gcd_dvd_left 9 n
  obtain ⟨k, hk2, hk⟩ :=
    (Nat.dvd_prime_pow (p := 3) (m := 2) (by norm_num : Nat.Prime 3)).mp hdvd
  interval_cases k
  · exact Or.inl (by norm_num [hk])
  · exact Or.inr (Or.inl (by norm_num [hk]))
  · exact Or.inr (Or.inr (by norm_num [hk]))

/-- Клюйвер при gcd = 1: cq 9 n = 1·μ(9/1) = μ(9) = 0. -/
theorem cq_nine_of_gcd_one (n : ℕ) (h : Nat.gcd 9 n = 1) : cq 9 n = 0 := by
  unfold cq
  rw [h]
  norm_num [Finset.sum_singleton, moebius_nine]

/-- Клюйвер при gcd = 3: cq 9 n = 1·μ(9) + 3·μ(3) = 0 − 3 = −3. -/
theorem cq_nine_of_gcd_three (n : ℕ) (h : Nat.gcd 9 n = 3) : cq 9 n = -3 := by
  unfold cq
  rw [h, divisors_three]
  norm_num [Finset.sum_insert, Finset.sum_singleton, moebius_nine, moebius_three,
    ArithmeticFunction.moebius_apply_one]

/-- Клюйвер при gcd = 9: cq 9 n = 1·μ(9) + 3·μ(3) + 9·μ(1) = 0 − 3 + 9 = 6. -/
theorem cq_nine_of_gcd_nine (n : ℕ) (h : Nat.gcd 9 n = 9) : cq 9 n = 6 := by
  unfold cq
  rw [h, divisors_nine]
  norm_num [Finset.sum_insert, Finset.sum_singleton, moebius_nine, moebius_three,
    ArithmeticFunction.moebius_apply_one]

/-- СОГЛАСОВАНИЕ ДВУХ ОПРЕДЕЛЕНИЙ c₉: делители-μ-сумма Клюйвера `cq 9 n`
совпадает с замкнутой формой `c9 n` (оба суть целочисленная сумма
Рамануджана c₉(n) = Σ_{k∈(ℤ/9)^×} e^{2πikn/9}). -/
theorem c9_eq_cq (n : ℕ) : c9 n = cq 9 n := by
  rcases gcd_nine_cases n with h | h | h
  · -- gcd = 1: 3 ∤ n, значит c9 n = 0 = cq 9 n
    have h3 : ¬ 3 ∣ n := by
      intro hd
      have hdvd : (3 : ℕ) ∣ Nat.gcd 9 n :=
        Nat.dvd_gcd (by norm_num : (3 : ℕ) ∣ 9) hd
      rw [h] at hdvd
      norm_num at hdvd
    have h9 : ¬ 9 ∣ n := fun hd => h3 ((by norm_num : (3 : ℕ) ∣ 9).trans hd)
    rw [cq_nine_of_gcd_one n h]
    simp [c9, h9, h3]
  · -- gcd = 3: 3 ∣ n, ¬ 9 ∣ n, значит c9 n = −3 = cq 9 n
    have h3 : 3 ∣ n := h ▸ Nat.gcd_dvd_right 9 n
    have h9 : ¬ 9 ∣ n := by
      intro hd
      have hg : Nat.gcd 9 n = 9 := Nat.gcd_eq_left hd
      rw [h] at hg
      norm_num at hg
    rw [cq_nine_of_gcd_three n h]
    simp [c9, h9, h3]
  · -- gcd = 9: 9 ∣ n, значит c9 n = 6 = cq 9 n
    have h9 : 9 ∣ n := Nat.gcd_eq_left_iff_dvd.mp h
    rw [cq_nine_of_gcd_nine n h]
    simp [c9, h9]

/-- Классификация cq 9 (Клюйвер): значение 6 ⇔ 9 ∣ n. -/
theorem cq_nine_eq_six_iff (n : ℕ) : cq 9 n = 6 ↔ 9 ∣ n := by
  rw [← c9_eq_cq]
  exact c9_eq_six_iff n

/-- Классификация cq 9: значение −3 ⇔ 3 ∣ n ∧ ¬9 ∣ n. -/
theorem cq_nine_eq_neg_three_iff (n : ℕ) : cq 9 n = -3 ↔ 3 ∣ n ∧ ¬ 9 ∣ n := by
  rw [← c9_eq_cq]
  exact c9_eq_neg_three_iff n

/-- Классификация cq 9: значение 0 ⇔ 3 ∤ n. -/
theorem cq_nine_eq_zero_iff (n : ℕ) : cq 9 n = 0 ↔ ¬ 3 ∣ n := by
  rw [← c9_eq_cq]
  exact c9_eq_zero_iff n

/-- Витрина Клюйвера на конкретных n: cq 9 1 = 0, cq 9 3 = −3, cq 9 9 = 6. -/
theorem cq_nine_showcase : cq 9 1 = 0 ∧ cq 9 3 = -3 ∧ cq 9 9 = 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← c9_eq_cq]; decide
  · rw [← c9_eq_cq]; decide
  · rw [← c9_eq_cq]; decide

end RamanujanSums
