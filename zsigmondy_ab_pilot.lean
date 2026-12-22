import Mathlib
import leftover_lean

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false

-- ============================================================
-- zsigmondy_ab_pilot.lean — ПИЛОТ общей (a,b)-Зигмонди: случай n = 2
-- (субагент ZIGMONDY-AB, 14.09.2026; mathlib @5aedf732; 0 sorry)
--
-- КОНТЕКСТ. Классическая теорема Зигмонди (Bang 1886 для b=1; Zsigmondy
-- 1892 для a^n − b^n; независимо Birkhoff–Vandiver 1904): для взаимно
-- простых a > b ≥ 1 и n ≥ 2 число a^n − b^n имеет примитивный простой
-- делитель (делит a^n − b^n, но не a^m − b^m при 1 ≤ m < n), КРОМЕ
-- исключений
--   (i)  n = 2 и a + b — степень двойки;
--   (ii) (a, b, n) = (2, 1, 6).
-- В mathlib @5aedf732 теорема отсутствует (есть активный draft-PR #28895
-- Yury Kudryashov — Mathlib.NumberTheory.Zsigmondy; разведка —
-- ath/research/zsigmondy_ab_recon.md). В проекте: полная Зигмонди-10
-- доказана (zsigmondy_full.lean, 0 sorry); общая (a,b)-версия — def-цель
-- Leftover.ZsigmondyGeneralGoal (leftover_lean.lean §1), не доказана.
--
-- ЧТО ДОКАЗАНО ЗДЕСЬ (0 sorry/axiom):
--   §1  элементарные леммы: нечётный простой делитель «не-степени-двойки»
--       (¬∃k, n = 2^k ⟹ ∃q простое, q | n, q ≠ 2) и q ∤ a−b при q | a+b
--       (q нечётное простое, gcd(a,b) = 1);
--   §2  СЛУЧАЙ n = 2 ТЕОРЕМЫ ЗИГМОНДИ ЦЕЛИКОМ, обе стороны:
--       (∃q, q простое ∧ PrimitiveDivisorAB a b 2 q) ⟺ a+b — НЕ степень
--       двойки (zsigmondy_n2_iff) — это в точности исключение (i);
--   §3  следствие: ZsigmondyGeneralGoal a b 2 при IsZsigmondyPair a b 2
--       (n = 2-кусок общей цели проекта закрыт полностью);
--   §4  исключение (ii): у 2^6 − 1 = 63 нет примитивного делителя
--       (no_primitive_two_one_six); витрины исключения (i): (3,1,2), (5,3,2)
--       — через общую теорему §2;
--   §5  витрины-свидетели (все проверки — ядро, norm_num):
--       (2,1,3) q=7; (2,1,4) q=5; (2,1,5) q=31; (2,1,8) q=17;
--       (2,1,9) q=73; (2,1,11) q=23; (3,1,3) q=13; (3,2,2) q=5;
--       (4,1,3) q=7; (5,2,2) q=7.
--
-- ОСТАТОК (n ≥ 3): циклотомическая машина — Φ_n(a,b) = b^{φ(n)}·Φ_n(a/b),
-- порядок a/b в (ZMod q)ˣ (q ∤ ab, q ∤ n), LTE, оценка снизу
-- Φ_n(a,b) ≥ (a−b)^{φ(n)}; план/оценка — в отчёте
-- ath/research/zsigmondy_ab_recon.md.
-- ============================================================

namespace ZsigAB

open Leftover

-- ============================================================
-- §1. ЭЛЕМЕНТАРНЫЕ ЛЕММЫ
-- ============================================================

/-- Если n ≠ 0 не является степенью двойки, у n есть нечётный простой
делитель. (Контрапозиция mathlib-леммы
Nat.eq_prime_pow_of_unique_prime_dvd: «все простые делители равны 2
⟹ n — степень двойки».) -/
theorem exists_odd_prime_dvd_of_not_pow_two {n : ℕ} (hn : n ≠ 0)
    (h : ¬ ∃ k, n = 2 ^ k) : ∃ q, q.Prime ∧ q ∣ n ∧ q ≠ 2 := by
  by_contra hc
  have huniq : ∀ {d : ℕ}, Nat.Prime d → d ∣ n → d = 2 := by
    intro d hd hdn
    by_contra hne
    exact hc ⟨d, hd, hdn, hne⟩
  exact h ⟨n.primeFactorsList.length,
    Nat.eq_prime_pow_of_unique_prime_dvd hn huniq⟩

/-- q нечётное простое, q | a+b, gcd(a,b)=1, b ≤ a ⟹ q ∤ a−b.
(Если q | a−b, то q | 2a и q | 2b; q ≠ 2 ⟹ q | a и q | b ⟹ q | gcd = 1.) -/
theorem not_dvd_sub_of_prime_dvd_add {a b q : ℕ} (hba : b ≤ a) (hq : q.Prime)
    (hqab : q ∣ a + b) (hq2 : q ≠ 2) (hcop : Nat.Coprime a b) : ¬ q ∣ a - b := by
  intro hsub
  have h2a : q ∣ 2 * a := by
    have h : q ∣ (a - b) + (a + b) := dvd_add hsub hqab
    have heq : (a - b) + (a + b) = 2 * a := by omega
    rwa [heq] at h
  have h2b : q ∣ 2 * b := by
    have h : q ∣ (a + b) - (a - b) := Nat.dvd_sub hqab hsub
    have heq : (a + b) - (a - b) = 2 * b := by omega
    rwa [heq] at h
  have hqa : q ∣ a := by
    rcases (hq.dvd_mul).mp h2a with h | h
    · have hq2' : q = 2 := by
        rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2
        · exact absurd h1 hq.ne_one
        · exact h2
      exact absurd hq2' hq2
    · exact h
  have hqb : q ∣ b := by
    rcases (hq.dvd_mul).mp h2b with h | h
    · have hq2' : q = 2 := by
        rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2
        · exact absurd h1 hq.ne_one
        · exact h2
      exact absurd hq2' hq2
    · exact h
  have hg : q ∣ Nat.gcd a b := Nat.dvd_gcd hqa hqb
  rw [hcop.gcd_eq_one] at hg
  exact hq.not_dvd_one hg

-- ============================================================
-- §2. СЛУЧАЙ n = 2 ТЕОРЕМЫ ЗИГМОНДИ (полностью)
-- ============================================================

/-- (⇐) q — нечётный простой делитель a+b, gcd(a,b) = 1 ⟹ q — примитивный
делитель a² − b². (q | (a+b)(a−b) = a²−b²; q ∤ a−b по §1; 1 ≤ m < 2 ⟹ m = 1.) -/
theorem primitive_divisor_n2_of_dvd_add {a b q : ℕ} (hba : b ≤ a) (hq : q.Prime)
    (hqab : q ∣ a + b) (hq2 : q ≠ 2) (hcop : Nat.Coprime a b) :
    PrimitiveDivisorAB a b 2 q := by
  constructor
  · have h : q ∣ (a + b) * (a - b) := dvd_mul_of_dvd_left hqab (a - b)
    rwa [← Nat.sq_sub_sq] at h
  · intro m hm1 hmlt hdiv
    have hm : m = 1 := by omega
    subst hm
    exact not_dvd_sub_of_prime_dvd_add hba hq hqab hq2 hcop (by simpa using hdiv)

/-- a+b — степень двойки, gcd(a,b) = 1 ⟹ 2 | a−b: a+b чётно ⟹ a, b одной
чётности; оба чётными быть не могут (gcd = 1); значит оба нечётны. -/
theorem two_dvd_sub_of_add_eq_pow_two {a b k : ℕ} (hb1 : 1 ≤ b) (hba : b < a)
    (_hcop : Nat.Coprime a b) (hk : a + b = 2 ^ k) : 2 ∣ a - b := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    norm_num at hk
    omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hpow : a + b = 2 ^ j * 2 := by rw [hk, pow_succ]
  have hs2 : 2 ∣ a + b := ⟨2 ^ j, by rw [hpow, mul_comm]⟩
  have hsmod : (a + b) % 2 = 0 := Nat.mod_eq_zero_of_dvd hs2
  have hmod : a % 2 = b % 2 := by
    rw [Nat.add_mod] at hsmod
    rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · rw [ha0, hb0]
    · exfalso
      rw [ha0, hb1, zero_add] at hsmod
      norm_num at hsmod
    · exfalso
      rw [ha1, hb0, add_zero] at hsmod
      norm_num at hsmod
    · rw [ha1, hb1]
  have hmodeq : b ≡ a [MOD 2] := by
    rw [Nat.ModEq]
    exact hmod.symm
  exact (Nat.modEq_iff_dvd' (show b ≤ a by omega)).mp hmodeq

/-- (⇒) a+b — степень двойки ⟹ примитивного делителя a²−b² НЕТ:
любой простой q | a²−b² либо делит a−b (не примитивный), либо делит
a+b = 2^k, т.е. q = 2 (и 2 | a−b). -/
theorem no_primitive_n2_of_pow_two {a b k : ℕ} (hb1 : 1 ≤ b) (hba : b < a)
    (hcop : Nat.Coprime a b) (hk : a + b = 2 ^ k) :
    ¬ ∃ q, q.Prime ∧ PrimitiveDivisorAB a b 2 q := by
  rintro ⟨q, hq, hdiv, hprim⟩
  have h2sub : 2 ∣ a - b := two_dvd_sub_of_add_eq_pow_two hb1 hba hcop hk
  have hqsub : ¬ q ∣ a - b := by
    have h1 := hprim 1 (by norm_num) (by norm_num)
    simpa using h1
  have hqprod : q ∣ (a + b) * (a - b) := by
    rw [← Nat.sq_sub_sq]
    exact hdiv
  rcases (hq.dvd_mul).mp hqprod with h | h
  · have hq2dvd : q ∣ 2 := by
      rw [hk] at h
      exact hq.dvd_of_dvd_pow h
    have hqeq2 : q = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hq2dvd with h1 | h2
      · exact absurd h1 hq.ne_one
      · exact h2
    subst hqeq2
    exact hqsub h2sub
  · exact hqsub h

/-- ⭐ СЛУЧАЙ n = 2 ТЕОРЕМЫ ЗИГМОНДИ (обе стороны): для взаимно простых
a > b ≥ 1 примитивный простой делитель a² − b² существует т. и т.т.,
когда a + b НЕ является степенью двойки. (Это исключение (i) классики;
2 не может быть примитивным делителем, т.к. a+b чётно ⟹ a, b одной
чётности ⟹ 2 | a−b.) -/
theorem zsigmondy_n2_iff {a b : ℕ} (hb1 : 1 ≤ b) (hba : b < a)
    (hcop : Nat.Coprime a b) :
    (∃ q, q.Prime ∧ PrimitiveDivisorAB a b 2 q) ↔ ¬ ∃ k, a + b = 2 ^ k := by
  constructor
  · rintro ⟨q, hq, hp⟩ ⟨k, hk⟩
    exact no_primitive_n2_of_pow_two (k := k) hb1 hba hcop hk ⟨q, hq, hp⟩
  · intro h
    rcases exists_odd_prime_dvd_of_not_pow_two (n := a + b) (by omega) h with
      ⟨q, hq, hqab, hq2⟩
    exact ⟨q, hq,
      primitive_divisor_n2_of_dvd_add (le_of_lt hba) hq hqab hq2 hcop⟩

-- ============================================================
-- §3. n = 2-КУСОК ОБЩЕЙ ЦЕЛИ ПРОЕКТА (Leftover.ZsigmondyGeneralGoal)
-- ============================================================

/-- Из IsZsigmondyPair a b 2 (условия + снятые исключения) следует общая
цель проекта для n = 2. -/
theorem zsigmondy_general_goal_n2 (a b : ℕ) (h : IsZsigmondyPair a b 2) :
    ZsigmondyGeneralGoal a b 2 := by
  rcases h with ⟨hb1, hba, hcop, _h2, hexc, _hexc2⟩
  intro _
  exact (zsigmondy_n2_iff hb1 hba hcop).mpr (fun hk => hexc ⟨rfl, hk⟩)

-- ============================================================
-- §4. ИСКЛЮЧЕНИЯ КЛАССИКИ
-- ============================================================

/-- Исключение (ii): у 2^6 − 1 = 63 = 3²·7 нет примитивного делителя
(любой простой q | 63 есть 3 или 7; 3 | 2²−1 и 7 | 2³−1). -/
theorem no_primitive_two_one_six :
    ¬ ∃ q, q.Prime ∧ PrimitiveDivisorAB 2 1 6 q := by
  rintro ⟨q, hq, hdiv, hprim⟩
  have h1 : q ∣ 63 := by
    norm_num at hdiv
    exact hdiv
  have h63 : (63 : ℕ) = 3 ^ 2 * 7 := by norm_num
  rw [h63] at h1
  rcases (hq.dvd_mul).mp h1 with h | h
  · have hq3 : q = 3 := by
      have hq3dvd : q ∣ 3 := hq.dvd_of_dvd_pow h
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hq3dvd with h1' | h3'
      · exact absurd h1' hq.ne_one
      · exact h3'
    subst hq3
    exact (hprim 2 (by norm_num) (by norm_num)) (by norm_num)
  · have hq7 : q = 7 := by
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp h with h1' | h7'
      · exact absurd h1' hq.ne_one
      · exact h7'
    subst hq7
    exact (hprim 3 (by norm_num) (by norm_num)) (by norm_num)

/-- Витрина исключения (i): (a,b) = (3,1), n = 2: a+b = 4 = 2²,
примитивного делителя 3²−1 = 8 нет. -/
theorem no_primitive_three_one_two :
    ¬ ∃ q, q.Prime ∧ PrimitiveDivisorAB 3 1 2 q :=
  no_primitive_n2_of_pow_two (a := 3) (b := 1) (k := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Витрина исключения (i): (a,b) = (5,3), n = 2: a+b = 8 = 2³,
примитивного делителя 5²−3² = 16 нет. -/
theorem no_primitive_five_three_two :
    ¬ ∃ q, q.Prime ∧ PrimitiveDivisorAB 5 3 2 q :=
  no_primitive_n2_of_pow_two (a := 5) (b := 3) (k := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

-- ============================================================
-- §5. ВИТРИНЫ-СВИДЕТЕЛИ ПРИМИТИВНЫХ ДЕЛИТЕЛЕЙ (малые (a,b,n))
-- ============================================================

/-- (2,1,3): q = 7 — примитивный делитель 2³−1 = 7 (Mersenne). -/
theorem witness_2_1_3 : ∃ q, q.Prime ∧ PrimitiveDivisorAB 2 1 3 q := by
  refine ⟨7, by norm_num, ?_⟩
  constructor
  · norm_num
  · intro m hm1 hmlt
    interval_cases m <;> norm_num

/-- (2,1,4): q = 5 (ord_5(2) = 4). -/
theorem witness_2_1_4 : ∃ q, q.Prime ∧ PrimitiveDivisorAB 2 1 4 q := by
  refine ⟨5, by norm_num, ?_⟩
  constructor
  · norm_num
  · intro m hm1 hmlt
    interval_cases m <;> norm_num

/-- (2,1,5): q = 31 (Mersenne). -/
theorem witness_2_1_5 : ∃ q, q.Prime ∧ PrimitiveDivisorAB 2 1 5 q := by
  refine ⟨31, by norm_num, ?_⟩
  constructor
  · norm_num
  · intro m hm1 hmlt
    interval_cases m <;> norm_num

/-- (2,1,8): q = 17 (ord_17(2) = 8). -/
theorem witness_2_1_8 : ∃ q, q.Prime ∧ PrimitiveDivisorAB 2 1 8 q := by
  refine ⟨17, by norm_num, ?_⟩
  constructor
  · norm_num
  · intro m hm1 hmlt
    interval_cases m <;> norm_num

/-- (2,1,9): q = 73 (ord_73(2) = 9). -/
theorem witness_2_1_9 : ∃ q, q.Prime ∧ PrimitiveDivisorAB 2 1 9 q := by
  refine ⟨73, by norm_num, ?_⟩
  constructor
  · norm_num
  · intro m hm1 hmlt
    interval_cases m <;> norm_num

/-- (2,1,11): q = 23 (ord_23(2) = 11; 2^11 − 1 = 2047 = 23·89). -/
theorem witness_2_1_11 : ∃ q, q.Prime ∧ PrimitiveDivisorAB 2 1 11 q := by
  refine ⟨23, by norm_num, ?_⟩
  constructor
  · norm_num
  · intro m hm1 hmlt
    interval_cases m <;> norm_num

/-- (3,1,3): q = 13 (3³ − 1 = 26 = 2·13). -/
theorem witness_3_1_3 : ∃ q, q.Prime ∧ PrimitiveDivisorAB 3 1 3 q := by
  refine ⟨13, by norm_num, ?_⟩
  constructor
  · norm_num
  · intro m hm1 hmlt
    interval_cases m <;> norm_num

/-- (3,2,2): q = 5 (3² − 2² = 5; a+b = 5 — не степень двойки). -/
theorem witness_3_2_2 : ∃ q, q.Prime ∧ PrimitiveDivisorAB 3 2 2 q := by
  refine ⟨5, by norm_num, ?_⟩
  constructor
  · norm_num
  · intro m hm1 hmlt
    interval_cases m <;> norm_num

/-- (4,1,3): q = 7 (4³ − 1 = 63 = 3²·7; 7 ∤ 4−1, 4²−1). -/
theorem witness_4_1_3 : ∃ q, q.Prime ∧ PrimitiveDivisorAB 4 1 3 q := by
  refine ⟨7, by norm_num, ?_⟩
  constructor
  · norm_num
  · intro m hm1 hmlt
    interval_cases m <;> norm_num

/-- (5,2,2): q = 7 (5² − 2² = 21 = 3·7; a+b = 7 — не степень двойки;
3 | 5−2 = 3 — не примитивный, 7 — примитивный). -/
theorem witness_5_2_2 : ∃ q, q.Prime ∧ PrimitiveDivisorAB 5 2 2 q := by
  refine ⟨7, by norm_num, ?_⟩
  constructor
  · norm_num
  · intro m hm1 hmlt
    interval_cases m <;> norm_num

-- ============================================================
-- ИТОГ: 0 sorry/axiom. Случай n = 2 общей (a,b)-теоремы Зигмонди закрыт
-- полностью (обе стороны + исключение (i)); исключение (ii) — отдельно;
-- 10 витрин-свидетелей. Остаток n ≥ 3 — циклотомический маршрут
-- (см. ath/research/zsigmondy_ab_recon.md).
-- ============================================================

end ZsigAB
