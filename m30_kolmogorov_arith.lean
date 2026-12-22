/-
  m30_kolmogorov_arith.lean — статья 06 «Algorithmic complexity of the cyclic number»
  (kolmogorov_complexity_en.tex): АРИФМЕТИЧЕСКИЕ части Theorem 1(b), Theorem 1(c)
  (условие H6) и границы числа цифр.

  ЧТО ФОРМАЛИЗОВАНО (namespace M30; без sorry/axiom):

  * Theorem 1(b) (Midy halving), арифметика:
      - `halving_factor`: A + B = bm − 1 ⟹ A·bm + B = (A+1)·(bm−1);
      - `mg_step`, `period_value_mul`: p · (значение цифр периода 1/p) = b^T − 1
        (телескоп по шагам длинного деления);
      - `mgA_add_mgB` (из MidyGeneral.mg_main_of_order), `mg_halving`, `mgA_lt_pow`;
      - `cyclic_halving`: (b^(2m)−1)/p = (A+1)(b^m−1) — в точности формула (b) статьи.

  * Theorem 1(c) (H6), арифметика:
      - `digit_lt_pow`, `digit_bounds_iff`, `digit_bounds_of_div`:
          при C·P = b^(P−1) − 1 (P,b ≥ 2): b^(P−2) ≤ C ↔ P < b;
      - `H6` (def) — арифметическая часть условия (H6) статьи;
      - `H6_eq_div`: P·C + 1 = b^(P−1) ⟹ C = (b^(P−1)−1)/P;
      - `H6_implies_unfolded`: P = ⌊log_b C⌋+2 и P·C+1 = b^(P−1) ⟹ b>P,
          b^(P−2) ≤ C < b^(P−1), C·P = b^(P−1)−1;
      - `true_pair_H6`: для настоящей пары (P,b) (P простое, b>P, ord_P(b)=P−1)
          C = (b^(P−1)−1)/P удовлетворяет всем четырём условиям H6.

  ЧЕГО ЗДЕСЬ НЕТ (NOT_FORMALIZABLE / вне формализации):
  * Theorem 1(a) и оценки K(C) = K(P,b) ± O(1) (Corollary 2):
      префиксная колмогоровская сложность K в Mathlib отсутствует — NOT_FORMALIZABLE;
  * Theorem 1(b), оценка K(C) ≤ (T/2)·log₂b + K(P,b)+O(1) — NOT_FORMALIZABLE;
  * Theorem 1(c), обратная часть («никакая другая пара не удовлетворяет H6»):
      в статье это численная проверка (Remark 3/verify), а не теорема; монотонность
      P ↦ (P·C+1)^{1/(P−1)} не формализована;
  * Remark 3 (линейная сложность ≤ (P+1)/2) — УЖЕ в lc_bound.lean:
      `linearComplexity_le_half`, `lc_bound_prime_form`, `lc_bound_prime_half_mod`,
      `lc_bound_any_even_T`, `lc_bound_prime_even_period` (здесь не дублируется).
-/

import Mathlib
import midy_general

open Finset
open scoped BigOperators

set_option linter.style.haveILetI false

namespace M30

-- ============================================================
-- §1. Чистая арифметика: halving и границы числа цифр
-- ============================================================

/-- Числовая часть Midy halving: если `A + B = bm − 1`, то
`A·bm + B = (A+1)·(bm−1)` (значение `A·bm + B` есть склейка половин `A | B`). -/
theorem halving_factor (A B bm : ℕ) (h : A + B = bm - 1) :
    A * bm + B = (A + 1) * (bm - 1) := by
  rcases Nat.eq_zero_or_pos bm with hbm | hbm
  · subst hbm
    simp at h ⊢
    omega
  · have hcast : (A : ℤ) * bm + B = ((A : ℤ) + 1) * ((bm : ℤ) - 1) := by
      have hz : (A : ℤ) + B = (bm : ℤ) - 1 := by
        have := congrArg (fun x : ℕ => (x : ℤ)) h
        rw [Nat.cast_add, Nat.cast_sub hbm] at this
        exact this
      nlinarith
    have hbm_cast : ((bm - 1 : ℕ) : ℤ) = (bm : ℤ) - 1 := Nat.cast_sub hbm
    have hcast' : ((A * bm + B : ℕ) : ℤ) = (((A + 1) * (bm - 1) : ℕ) : ℤ) := by
      push_cast
      rw [hbm_cast]
      exact hcast
    exact_mod_cast hcast'

/-- При `C·P = b^(P−1) − 1` (P, b ≥ 2) число `C` строго меньше `b^(P−1)`. -/
theorem digit_lt_pow {P b C : ℕ} (hP : 2 ≤ P) (hb : 2 ≤ b)
    (hPC : C * P = b ^ (P - 1) - 1) : C < b ^ (P - 1) := by
  have hb1 : 1 ≤ b ^ (P - 1) := Nat.one_le_pow _ _ (by omega)
  have hCP : C ≤ C * P := by
    simpa using Nat.mul_le_mul_left C (show 1 ≤ P by omega)
  omega

/-- Границы числа цифр: при `C·P = b^(P−1) − 1` (P, b ≥ 2)
`b^(P−2) ≤ C ↔ P < b` (левая граница равносильна «развёрнутой» форме b > P). -/
theorem digit_bounds_iff {P b C : ℕ} (hP : 2 ≤ P) (hb : 2 ≤ b)
    (hPC : C * P = b ^ (P - 1) - 1) :
    b ^ (P - 2) ≤ C ↔ P < b := by
  have hexp : b ^ (P - 1) = b ^ (P - 2) * b := by
    have : P - 1 = (P - 2) + 1 := by omega
    rw [this, pow_succ]
  have hpos : 0 < b ^ (P - 2) := Nat.pow_pos (by omega : 0 < b)
  have hb1 : 1 ≤ b ^ (P - 1) := Nat.one_le_pow _ _ (by omega)
  have hPC' : P * C = b ^ (P - 1) - 1 := by rw [← hPC, mul_comm]
  constructor
  · intro h
    have hmul : P * b ^ (P - 2) ≤ P * C := Nat.mul_le_mul_left P h
    have hlt : P * b ^ (P - 2) < b * b ^ (P - 2) := by
      rw [mul_comm b (b ^ (P - 2)), ← hexp]
      omega
    exact Nat.lt_of_mul_lt_mul_right hlt
  · intro hPb
    have hlt : P * b ^ (P - 2) < b ^ (P - 1) := by
      rw [hexp]
      simpa [mul_comm] using Nat.mul_lt_mul_of_pos_right hPb hpos
    have hle : P * b ^ (P - 2) ≤ P * C := by omega
    exact Nat.le_of_mul_le_mul_left hle (by omega : 0 < P)

/-- То же в форме с делением: при `P ∣ b^(P−1) − 1`
`b^(P−2) ≤ (b^(P−1)−1)/P ↔ P < b`. -/
theorem digit_bounds_of_div {P b : ℕ} (hP : 2 ≤ P) (hb : 2 ≤ b)
    (hdvd : P ∣ b ^ (P - 1) - 1) :
    b ^ (P - 2) ≤ (b ^ (P - 1) - 1) / P ↔ P < b := by
  have hPC : ((b ^ (P - 1) - 1) / P) * P = b ^ (P - 1) - 1 := by
    rw [mul_comm, Nat.mul_div_cancel' hdvd]
  exact digit_bounds_iff hP hb hPC

/-- Совмещённая форма границ числа цифр (как в статье):
при `C·P = b^(P−1) − 1` (P, b ≥ 2) выполнено
`b^(P−2) ≤ C < b^(P−1) ↔ P < b` (ровно P−1 цифр ⟺ b > P). -/
theorem digit_bounds_iff' {P b C : ℕ} (hP : 2 ≤ P) (hb : 2 ≤ b)
    (hPC : C * P = b ^ (P - 1) - 1) :
    (b ^ (P - 2) ≤ C ∧ C < b ^ (P - 1)) ↔ P < b := by
  constructor
  · intro h
    exact (digit_bounds_iff hP hb hPC).mp h.1
  · intro h
    exact ⟨(digit_bounds_iff hP hb hPC).mpr h, digit_lt_pow hP hb hPC⟩

/-- Совмещённая форма с делением: `P ∣ b^(P−1)−1`, P, b ≥ 2 ⟹
`b^(P−2) ≤ (b^(P−1)−1)/P < b^(P−1) ↔ P < b`. -/
theorem digit_bounds_iff_div' {P b : ℕ} (hP : 2 ≤ P) (hb : 2 ≤ b)
    (hdvd : P ∣ b ^ (P - 1) - 1) :
    (b ^ (P - 2) ≤ (b ^ (P - 1) - 1) / P ∧
        (b ^ (P - 1) - 1) / P < b ^ (P - 1)) ↔ P < b := by
  have hPC : ((b ^ (P - 1) - 1) / P) * P = b ^ (P - 1) - 1 := by
    rw [mul_comm, Nat.mul_div_cancel' hdvd]
  exact digit_bounds_iff' hP hb hPC

-- ============================================================
-- §2. Условие H6 (Theorem 1(c)): арифметические следствия
-- ============================================================

/-- Арифметическая часть условия (H6) статьи 06: пара `(P, b)` претендует на `C`.
(`Nat.log b C` — это `⌊log_b C⌋`.) -/
def H6 (C P b : ℕ) : Prop :=
  C % (b - 1) = 0 ∧
  P = Nat.log b C + 2 ∧
  (C * P + 1) % b = 0 ∧
  P * C + 1 = b ^ (P - 1)

/-- Из `P·C + 1 = b^(P−1)` следует `C = (b^(P−1)−1)/P`. -/
theorem H6_eq_div {C P b : ℕ} (hP : 0 < P) (h6 : P * C + 1 = b ^ (P - 1)) :
    C = (b ^ (P - 1) - 1) / P := by
  have hpc : P * C = b ^ (P - 1) - 1 := by omega
  rw [← hpc]
  exact (Nat.mul_div_cancel_left C hP).symm

/-- Главное арифметическое следствие условия H6:
если `P = ⌊log_b C⌋ + 2` и `P·C + 1 = b^(P−1)` (P, b ≥ 2), то
`b > P` (развёрнутая форма), `b^(P−2) ≤ C < b^(P−1)` (ровно P−1 цифр)
и `C·P = b^(P−1) − 1`. -/
theorem H6_implies_unfolded {C P b : ℕ} (hP : 2 ≤ P) (hb : 2 ≤ b)
    (hlog : P = Nat.log b C + 2) (h6 : P * C + 1 = b ^ (P - 1)) :
    b ^ (P - 2) ≤ C ∧ C < b ^ (P - 1) ∧ P < b ∧ C * P = b ^ (P - 1) - 1 := by
  have hlogeq : Nat.log b C = P - 2 := by omega
  have hpc : P * C = b ^ (P - 1) - 1 := by omega
  have hC0 : C ≠ 0 := by
    intro hC
    rw [hC, mul_zero, zero_add] at h6
    have hge2 : 2 ≤ b ^ (P - 1) := by
      have hexp : P - 1 = (P - 2) + 1 := by omega
      rw [hexp, pow_succ]
      have h1 : 1 ≤ b ^ (P - 2) := Nat.one_le_pow _ _ (by omega)
      calc 2 = 1 * 2 := by norm_num
        _ ≤ b ^ (P - 2) * b := Nat.mul_le_mul h1 hb
    omega
  have hlo : b ^ (P - 2) ≤ C := by
    have h := Nat.pow_log_le_self b hC0
    rwa [hlogeq] at h
  have hhi : C < b ^ (P - 1) := digit_lt_pow hP hb (by rw [mul_comm]; exact hpc)
  have hPb : P < b :=
    (digit_bounds_iff hP hb (by rw [mul_comm]; exact hpc)).mp hlo
  exact ⟨hlo, hhi, hPb, by rw [mul_comm]; exact hpc⟩

/-- Условие H6 целиком влечёт развёрнутую форму (`b > P`). -/
theorem H6_unfolded {C P b : ℕ} (hb : 2 ≤ b) (h : H6 C P b) :
    b ^ (P - 2) ≤ C ∧ C < b ^ (P - 1) ∧ P < b ∧ C * P = b ^ (P - 1) - 1 := by
  rcases h with ⟨_, hlog, _, h6⟩
  have hP : 2 ≤ P := by rw [hlog]; omega
  exact H6_implies_unfolded hP hb hlog h6

/-- Если `b^(P−1) % p = 1` (из `ord_p(b) = P−1`), то `p ∣ b^(P−1) − 1`. -/
lemma pow_mod_one_of_orderOf_sub_one {p b : ℕ} [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = p - 1) : b ^ (p - 1) % p = 1 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hZ : ((b ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast
    rw [← hord]
    exact pow_orderOf_eq_one (b : ZMod p)
  have h := (ZMod.natCast_eq_natCast_iff' (b ^ (p - 1)) 1 p).mp hZ
  simpa [Nat.mod_eq_of_lt hp1] using h

/-- **Theorem 1(c), прямая часть (H6 для настоящей пары).**
Пусть `p` — простое (p ≠ 2), `b ≥ 2`, `p < b` и `ord_p(b) = p − 1`.
Тогда `C = (b^(p−1)−1)/p` удовлетворяет всем четырём арифметическим условиям H6:
`C % (b−1) = 0`, `p = ⌊log_b C⌋+2`, `(C·p+1) % b = 0`, `p·C+1 = b^(p−1)`. -/
theorem true_pair_H6 (p b : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hb : 2 ≤ b)
    (hbP : p < b) (hord : orderOf (b : ZMod p) = p - 1) :
    H6 ((b ^ (p - 1) - 1) / p) p b := by
  have hpp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hpp.two_le
    omega
  have hmod : b ^ (p - 1) % p = 1 := pow_mod_one_of_orderOf_sub_one hord
  have hbpow1 : 1 ≤ b ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
  have hdvd : p ∣ b ^ (p - 1) - 1 := by
    have hdecomp := Nat.div_add_mod (b ^ (p - 1)) p
    rw [hmod] at hdecomp
    exact ⟨b ^ (p - 1) / p, by omega⟩
  have hpC : p * ((b ^ (p - 1) - 1) / p) = b ^ (p - 1) - 1 := Nat.mul_div_cancel' hdvd
  have hC : ((b ^ (p - 1) - 1) / p) * p = b ^ (p - 1) - 1 := by
    rw [mul_comm]; exact hpC
  have hpC1 : p * ((b ^ (p - 1) - 1) / p) + 1 = b ^ (p - 1) := by omega
  have hlo : b ^ (p - 2) ≤ (b ^ (p - 1) - 1) / p :=
    (digit_bounds_iff (by omega : 2 ≤ p) hb hC).mpr hbP
  have hhi : (b ^ (p - 1) - 1) / p < b ^ (p - 1) :=
    digit_lt_pow (by omega : 2 ≤ p) hb hC
  have hlog : Nat.log b ((b ^ (p - 1) - 1) / p) = p - 2 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow hlo
    have hexp : p - 1 = (p - 2) + 1 := by omega
    rw [← hexp]
    exact hhi
  have hpdvd : ¬ p ∣ b - 1 := by
    intro hd
    have hb_one : (b : ZMod p) = 1 := by
      have hsub : ((b - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (b - 1) p).mpr hd
      have hbeq : b = (b - 1) + 1 := by omega
      calc (b : ZMod p) = (((b - 1) + 1 : ℕ) : ZMod p) :=
            congrArg (fun x : ℕ => (x : ZMod p)) hbeq
        _ = ((b - 1 : ℕ) : ZMod p) + 1 := by push_cast; ring
        _ = 1 := by rw [hsub, zero_add]
    rw [hb_one] at hord
    rw [orderOf_one] at hord
    omega
  have hcop : Nat.Coprime p (b - 1) := hpp.coprime_iff_not_dvd.mpr hpdvd
  have hb1dvd : (b - 1) ∣ b ^ (p - 1) - 1 := by
    have h := Nat.sub_dvd_pow_sub_pow b 1 (p - 1)
    simpa using h
  have hb1dvd' : (b - 1) ∣ p * ((b ^ (p - 1) - 1) / p) := by
    rwa [hpC]
  have hCdvd : (b - 1) ∣ (b ^ (p - 1) - 1) / p :=
    hcop.symm.dvd_of_dvd_mul_left hb1dvd'
  have hmod1 : (b ^ (p - 1) - 1) / p % (b - 1) = 0 := Nat.mod_eq_zero_of_dvd hCdvd
  have hmod2 : (((b ^ (p - 1) - 1) / p) * p + 1) % b = 0 := by
    have hcp1 : ((b ^ (p - 1) - 1) / p) * p + 1 = b ^ (p - 1) := by
      rw [mul_comm]; exact hpC1
    rw [hcp1]
    have hexp : p - 1 = (p - 2) + 1 := by omega
    rw [hexp, pow_succ]
    exact Nat.mul_mod_left (b ^ (p - 2)) b
  refine ⟨hmod1, ?_, hmod2, hpC1⟩
  rw [hlog]
  omega

-- ============================================================
-- §3. Арифметика Midy halving (Theorem 1(b))
-- ============================================================

/-- `A` — число, записанное первой половиной периода (m цифр) дроби n/p в базе b. -/
def mgA (p b n m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, MidyGeneral.mg_d p b n i * b ^ (m - 1 - i)

/-- `B` — число, записанное второй половиной периода (m цифр). -/
def mgB (p b n m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, MidyGeneral.mg_d p b n (m + i) * b ^ (m - 1 - i)

/-- Значение всего 2m-значного периода: `A·b^m + B`. -/
def mgPeriodVal (p b n m : ℕ) : ℕ := mgA p b n m * b ^ m + mgB p b n m

/-- Шаг длинного деления: `p·d_i + r_{i+1} = b·r_i` (числитель n = 1). -/
lemma mg_step (p b i : ℕ) :
    p * MidyGeneral.mg_d p b 1 i + MidyGeneral.mg_r p b 1 (i + 1)
      = b * MidyGeneral.mg_r p b 1 i := by
  have h := Nat.div_add_mod (b * MidyGeneral.mg_r p b 1 i) p
  rw [← MidyGeneral.mg_rest_succ p b 1 i] at h
  simpa [MidyGeneral.mg_d] using h

/-- Сумма телескопа в ℤ: `Σ_{i<n} (f i − f (i+1)) = f 0 − f n`. -/
lemma sum_range_sub_int (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f i - f (i + 1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- **Значение периода**: если `b^T % p = 1` (p > 0), то
`p · Σ_{i<T} d_i·b^(T−1−i) = b^T − 1` — телескоп по шагам длинного деления.
То есть значение цифр периода 1/p равно `(b^T − 1)/p`. -/
theorem period_value_mul (p b T : ℕ) (hp : 0 < p) (hpow : b ^ T % p = 1) :
    (∑ i ∈ Finset.range T, MidyGeneral.mg_d p b 1 i * b ^ (T - 1 - i)) * p
      = b ^ T - 1 := by
  have hp2 : 2 ≤ p := by
    have hne1 : p ≠ 1 := by
      intro h
      rw [h, Nat.mod_one] at hpow
      omega
    omega
  have hr0 : MidyGeneral.mg_r p b 1 0 = 1 := by
    unfold MidyGeneral.mg_r
    simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hrT : MidyGeneral.mg_r p b 1 T = 1 := by
    unfold MidyGeneral.mg_r
    simpa using hpow
  have hterm : ∀ i ∈ Finset.range T,
      ((MidyGeneral.mg_r p b 1 i : ℤ) * (b : ℤ) ^ (T - i)
        - (MidyGeneral.mg_r p b 1 (i + 1) : ℤ) * (b : ℤ) ^ (T - (i + 1)))
      = (p : ℤ) * ((MidyGeneral.mg_d p b 1 i : ℤ) * (b : ℤ) ^ (T - 1 - i)) := by
    intro i hi
    have hiT : i < T := Finset.mem_range.mp hi
    have hstepZ : (p : ℤ) * (MidyGeneral.mg_d p b 1 i : ℤ)
        + (MidyGeneral.mg_r p b 1 (i + 1) : ℤ)
        = (b : ℤ) * (MidyGeneral.mg_r p b 1 i : ℤ) := by
      exact_mod_cast mg_step p b i
    have hexp : T - i = (T - 1 - i) + 1 := by omega
    have hexp2 : T - (i + 1) = T - 1 - i := by omega
    rw [hexp, hexp2, pow_succ]
    have hsub : (b : ℤ) * (MidyGeneral.mg_r p b 1 i : ℤ)
        - (MidyGeneral.mg_r p b 1 (i + 1) : ℤ)
        = (p : ℤ) * (MidyGeneral.mg_d p b 1 i : ℤ) := by linarith
    calc
      (MidyGeneral.mg_r p b 1 i : ℤ) * ((b : ℤ) ^ (T - 1 - i) * (b : ℤ))
          - (MidyGeneral.mg_r p b 1 (i + 1) : ℤ) * (b : ℤ) ^ (T - 1 - i)
          = ((b : ℤ) * (MidyGeneral.mg_r p b 1 i : ℤ)
              - (MidyGeneral.mg_r p b 1 (i + 1) : ℤ)) * (b : ℤ) ^ (T - 1 - i) := by ring
      _ = ((p : ℤ) * (MidyGeneral.mg_d p b 1 i : ℤ)) * (b : ℤ) ^ (T - 1 - i) := by rw [hsub]
      _ = (p : ℤ) * ((MidyGeneral.mg_d p b 1 i : ℤ) * (b : ℤ) ^ (T - 1 - i)) := by ring
  have hmainZ : (p : ℤ) * (∑ i ∈ Finset.range T,
      (MidyGeneral.mg_d p b 1 i : ℤ) * (b : ℤ) ^ (T - 1 - i)) = (b : ℤ) ^ T - 1 := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_congr rfl hterm]
    rw [sum_range_sub_int (fun i => (MidyGeneral.mg_r p b 1 i : ℤ) * (b : ℤ) ^ (T - i)) T]
    simp [hr0, hrT]
  have hnatZ : ((∑ i ∈ Finset.range T, MidyGeneral.mg_d p b 1 i * b ^ (T - 1 - i) : ℕ) : ℤ)
      * (p : ℤ) = (b : ℤ) ^ T - 1 := by
    push_cast
    rw [mul_comm]
    exact hmainZ
  have hbT1 : 1 ≤ b ^ T := by
    by_contra hlt
    have h0 : b ^ T = 0 := by omega
    rw [h0] at hpow
    simp at hpow
  have hnatZ' : (((∑ i ∈ Finset.range T, MidyGeneral.mg_d p b 1 i * b ^ (T - 1 - i)) * p : ℕ) : ℤ)
      = ((b ^ T - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_mul, hnatZ, Nat.cast_sub hbT1]
    push_cast
    ring
  exact_mod_cast hnatZ'

/-- Значение всего 2m-значного периода равно `mgA·b^m + mgB`. -/
lemma sum_period_eq (p b n m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), MidyGeneral.mg_d p b n i * b ^ (2 * m - 1 - i)
      = mgA p b n m * b ^ m + mgB p b n m := by
  have hsplit : (∑ i ∈ Finset.range (2 * m),
        MidyGeneral.mg_d p b n i * b ^ (2 * m - 1 - i))
      = (∑ i ∈ Finset.range m, MidyGeneral.mg_d p b n i * b ^ (2 * m - 1 - i))
        + ∑ i ∈ Finset.range m,
            MidyGeneral.mg_d p b n (m + i) * b ^ (2 * m - 1 - (m + i)) := by
    rw [show 2 * m = m + m by omega, Finset.sum_range_add]
  rw [hsplit, mgA, mgB]
  congr 1
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have him : i < m := Finset.mem_range.mp hi
    have hexp : 2 * m - 1 - i = m + (m - 1 - i) := by omega
    rw [hexp, pow_add]
    ring
  · apply Finset.sum_congr rfl
    intro i hi
    have him : i < m := Finset.mem_range.mp hi
    have hexp : 2 * m - 1 - (m + i) = m - 1 - i := by omega
    rw [hexp]

/-- `A + B = b^m − 1` для периода n/p длины 2m (из `MidyGeneral.mg_main_of_order`). -/
theorem mgA_add_mgB (p b n m : ℕ) [Fact p.Prime] (hb : 0 < b) (hm : 0 < m)
    (hT : orderOf (b : ZMod p) = 2 * m) (hn0 : 0 < n) (hnp : n < p) :
    mgA p b n m + mgB p b n m = b ^ m - 1 := by
  have hz := MidyGeneral.mg_main_of_order p b n m hb hm hT hn0 hnp
  have hbm1 : 1 ≤ b ^ m := Nat.one_le_pow m b (by omega)
  have hcast : ((mgA p b n m + mgB p b n m : ℕ) : ℤ) = ((b ^ m - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_sub hbm1]
    unfold mgA mgB
    push_cast
    rw [add_comm]
    exact hz
  exact_mod_cast hcast

/-- **Midy halving**: значение периода `A·b^m + B = (A+1)·(b^m−1)`
при `A + B = b^m − 1` (следствие `mgA_add_mgB`). -/
theorem mg_halving (p b n m : ℕ) [Fact p.Prime] (hb : 0 < b) (hm : 0 < m)
    (hT : orderOf (b : ZMod p) = 2 * m) (hn0 : 0 < n) (hnp : n < p) :
    mgA p b n m * b ^ m + mgB p b n m = (mgA p b n m + 1) * (b ^ m - 1) :=
  halving_factor (mgA p b n m) (mgB p b n m) (b ^ m)
    (mgA_add_mgB p b n m hb hm hT hn0 hnp)

/-- `0 ≤ A < b^m`: первая половина периода — m-значное число (меньше b^m). -/
theorem mgA_lt_pow (p b n m : ℕ) (hb : 0 < b) (hp : 0 < p) :
    mgA p b n m < b ^ m := by
  have hb1 : 1 ≤ b := by omega
  have hle : (mgA p b n m : ℤ) ≤ (b : ℤ) ^ m - 1 := by
    have hterm : ∀ i ∈ Finset.range m,
        (MidyGeneral.mg_d p b n i : ℤ) * (b : ℤ) ^ (m - 1 - i)
          ≤ ((b : ℤ) - 1) * (b : ℤ) ^ (m - 1 - i) := by
      intro i hi
      have hd : MidyGeneral.mg_d p b n i ≤ b - 1 := MidyGeneral.mg_digit_le p b n i hb hp
      have hcast : (MidyGeneral.mg_d p b n i : ℤ) ≤ (b : ℤ) - 1 := by
        have hc : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Nat.cast_sub hb1
        rw [← hc]
        exact_mod_cast hd
      exact mul_le_mul_of_nonneg_right hcast (pow_nonneg (by omega : (0 : ℤ) ≤ b) _)
    calc
      (mgA p b n m : ℤ) = ∑ i ∈ Finset.range m,
          (MidyGeneral.mg_d p b n i : ℤ) * (b : ℤ) ^ (m - 1 - i) := by
            rw [mgA]
            push_cast
            rfl
      _ ≤ ∑ i ∈ Finset.range m, ((b : ℤ) - 1) * (b : ℤ) ^ (m - 1 - i) :=
            Finset.sum_le_sum hterm
      _ = ((b : ℤ) - 1) * ∑ i ∈ Finset.range m, (b : ℤ) ^ (m - 1 - i) := by
            rw [Finset.mul_sum]
      _ = (b : ℤ) ^ m - 1 := MidyGeneral.mg_geom_desc b m
  have hbm : 1 ≤ b ^ m := Nat.one_le_pow m b hb1
  have hle' : mgA p b n m ≤ b ^ m - 1 := by
    have hcast : ((b ^ m - 1 : ℕ) : ℤ) = (b : ℤ) ^ m - 1 := by
      rw [Nat.cast_sub hbm]; push_cast; ring
    have h2 : (mgA p b n m : ℤ) ≤ ((b ^ m - 1 : ℕ) : ℤ) := by rwa [hcast]
    exact_mod_cast h2
  omega

/-- **Theorem 1(b), итоговая арифметическая форма.**
Для простого p, b > 0, m > 0 и `ord_p(b) = 2m`:
циклическое число `(b^(2m)−1)/p` равно `(A+1)(b^m−1)`, где `A` — число первой
половины периода; эквивалентно `mgPeriodVal = (A+1)(b^m−1)`. -/
theorem cyclic_halving (p b m : ℕ) [Fact p.Prime] (hb : 0 < b) (hm : 0 < m)
    (hT : orderOf (b : ZMod p) = 2 * m) :
    (b ^ (2 * m) - 1) / p = (mgA p b 1 m + 1) * (b ^ m - 1) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hpow : b ^ (2 * m) % p = 1 := by
    have hZ : ((b ^ (2 * m) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      push_cast
      rw [← hT]
      exact pow_orderOf_eq_one (b : ZMod p)
    have h := (ZMod.natCast_eq_natCast_iff' (b ^ (2 * m)) 1 p).mp hZ
    simpa [Nat.mod_eq_of_lt hp1] using h
  have hper := period_value_mul p b (2 * m) hp hpow
  have hsum := sum_period_eq p b 1 m
  have hval : mgPeriodVal p b 1 m * p = b ^ (2 * m) - 1 := by
    rw [mgPeriodVal, ← hsum]
    exact hper
  have hbpow1 : 1 ≤ b ^ (2 * m) := by
    by_contra hlt
    have h0 : b ^ (2 * m) = 0 := by omega
    rw [h0] at hpow
    simp at hpow
  have hdiv : (b ^ (2 * m) - 1) / p = mgPeriodVal p b 1 m := by
    rw [← hval]
    exact Nat.mul_div_cancel (mgPeriodVal p b 1 m) hp
  rw [hdiv, mgPeriodVal]
  exact mg_halving p b 1 m hb hm hT (by norm_num) hp1

/-- Циклическое число `(b^(2m)−1)/p` равно значению цифр периода `mgPeriodVal`. -/
theorem cyclic_eq_periodVal (p b m : ℕ) [Fact p.Prime] (hb : 0 < b) (hm : 0 < m)
    (hT : orderOf (b : ZMod p) = 2 * m) :
    (b ^ (2 * m) - 1) / p = mgPeriodVal p b 1 m := by
  rw [mgPeriodVal, cyclic_halving p b m hb hm hT]
  exact (mg_halving p b 1 m hb hm hT (by norm_num) (Fact.out : p.Prime).one_lt).symm

/-- **Theorem 1(b) с границей `0 ≤ A < b^{T/2}`**: обе части формулы (b) статьи. -/
theorem cyclic_halving_bounds (p b m : ℕ) [Fact p.Prime] (hb : 0 < b) (hm : 0 < m)
    (hT : orderOf (b : ZMod p) = 2 * m) :
    (b ^ (2 * m) - 1) / p = (mgA p b 1 m + 1) * (b ^ m - 1) ∧
      mgA p b 1 m < b ^ m :=
  ⟨cyclic_halving p b m hb hm hT,
    mgA_lt_pow p b 1 m hb (Fact.out : p.Prime).pos⟩

-- ============================================================
-- §4. Свидетели (статья, Remark 2: C(7,10) = 142857)
-- ============================================================

/-- Первая половина периода 1/7 в базе 10: `A = 142`. -/
example : mgA 7 10 1 3 = 142 := by decide

/-- `142857 = (142 + 1)(10^3 − 1)`: формула (b) статьи на C(7,10). -/
example : (10 ^ 6 - 1) / 7 = (142 + 1) * (10 ^ 3 - 1) := by norm_num

/-- Формула (b) статьи для C(7,10) через `cyclic_halving`. -/
example : (10 ^ 6 - 1) / 7 = (mgA 7 10 1 3 + 1) * (10 ^ 3 - 1) := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hord6 : orderOf (10 : ZMod 7) = 6 := by
    rw [orderOf_eq_iff (x := (10 : ZMod 7)) (n := 6) (by norm_num : 0 < 6)]
    constructor
    · decide +revert
    · intro k hk hk0
      interval_cases k <;> decide +revert
  have hord : orderOf (10 : ZMod 7) = 2 * 3 := by rw [hord6]
  exact cyclic_halving 7 10 3 (by norm_num) (by norm_num) hord

/-- H6 для настоящей пары `(P, b) = (7, 10)`: `C = 142857` удовлетворяет H6. -/
example : H6 ((10 ^ 6 - 1) / 7) 7 10 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hord6 : orderOf (10 : ZMod 7) = 6 := by
    rw [orderOf_eq_iff (x := (10 : ZMod 7)) (n := 6) (by norm_num : 0 < 6)]
    constructor
    · decide +revert
    · intro k hk hk0
      interval_cases k <;> decide +revert
  have hord : orderOf (10 : ZMod 7) = 7 - 1 := by rw [hord6]
  exact true_pair_H6 7 10 (by norm_num) (by norm_num) (by norm_num) hord

end M30
