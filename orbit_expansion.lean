import Mathlib
import orbit_classes

-- ============================================================
-- orbit_expansion.lean — РАЗЛОЖЕНИЕ ПЕРИОДА ДРОБИ n/p В РЯД (хвост теоремы B;
-- задача C2b, пул C2, машина M1). Полный период: p простое,
-- T = ord_p(b) = p−1 (full-reptend), 1 ≤ n < p. Остатки длинного деления
-- r_i = (n·b^i) % p (r_0 = n, r_T = n), цифры d_i = (b·r_i)/p = oc_d p b n i.
--
-- МАТЕМАТИКА. «Период n/p = D/(b^T−1)»: число D = (d_0..d_{T−1})_b =
-- Σ_{i<T} d_i·b^{T−1−i} (T-значная запись периода) удовлетворяет
--     p·D = n·(b^T − 1),
-- что доказывается ТЕЛЕСКОПОМ: из длинного деления b·r_i = d_i·p + r_{i+1}
-- (i < T) имеем p·d_i = b·r_i − r_{i+1}, и
--     p·D = Σ_{i<T} (b·r_i − r_{i+1})·b^{T−1−i}
--         = Σ_{i<T} (r_i·b^{T−i} − r_{i+1}·b^{T−(i+1)})      [телескоп]
--         = r_0·b^T − r_T = n·b^T − n = n·(b^T − 1)
-- (r_0 = n%p = n при n < p; r_T = (n·b^T)%p = n, т.к. b^T ≡ 1 (mod p) из
-- orderOf (b : ZMod p) = p−1). Отсюда в ℚ: n/p = D/(b^T−1) (знаменатель
-- b^T−1 ≠ 0 при базе b ≥ 2).
--
-- ФОРМАЛИЗОВАНО (rc=0, без sorry): namespace OrbitExpansion, префикс oe_.
-- Остатки/цифры oc_r/oc_d и ZMod-мосты (oc_rest_step, oc_bpow_mod_one,
-- oc_pow_order_eq_one, oc_zmod_mod_natCast) ИМПОРТИРОВАНЫ из orbit_classes.lean
-- (namespace OrbitClasses, rc=0) — самодостаточные копии там уже есть;
-- здесь (как и в witness_sumhalf.lean, импортирующем midy_general) они
-- используются напрямую:
--   * oe_D p b n — D = Σ_{i<T} (d_i : ℤ)·(b : ℤ)^{T−1−i} (T = p−1);
--   * oe_longdiv — длинное деление b·r_i = d_i·p + r_{i+1} (ℕ, копия
--     mg_digit_decomp/ос_rest_step);
--   * oe_r_zero/oe_r_T — r_0 = n, r_T = n;
--   * oe_tele/oe_tele_weights — телескоп сумм (ℤ);
--   * oe_period_num_int — p·D = n·(b^T−1) в ℤ (телескоп);
--   * oe_period_num — то же в ℚ: (p : ℚ)·(oe_D : ℚ) = (n : ℚ)·((b : ℚ)^T − 1);
--   * oe_expansion — ГЛАВНАЯ: (n : ℚ)/(p : ℚ) = (oe_D : ℚ)/((b : ℚ)^T − 1)
--     (деление в ℚ; требует базу 1 < b — иначе p = 2, b = 1 даёт знаменатель 0).
-- ============================================================

namespace OrbitExpansion

open scoped BigOperators
open OrbitClasses

-- ============================================================
-- 1. D — «период как T-значное число» (T = p−1): Σ d_i·b^{T−1−i} в ℤ.
-- (oc_r/oc_d — из orbit_classes.lean, OrbitClasses, rc=0.)
-- ============================================================

/-- D = Σ_{i<T} d_i·b^{T−1−i} (T = p−1): период дроби n/p, прочитанный
как T-значное число в базе b (цифры oc_d p b n i). -/
def oe_D (p b n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (p - 1), (oc_d p b n i : ℤ) * (b : ℤ) ^ ((p - 1) - 1 - i)

-- ============================================================
-- 2. ДЛИННОЕ ДЕЛЕНИЕ И КРАЕВЫЕ ОСТАТКИ (копия/адаптация r3_longdiv с
--    числителем n: oc_rest_step из orbit_classes + Nat.div_add_mod)
-- ============================================================

/-- Шаг остатков (копия ос_rest_step из orbit_classes, rc=0):
r_{i+1} = (b·r_i) % p. -/
theorem oe_r_succ (p b n i : ℕ) : oc_r p b n (i + 1) = (b * oc_r p b n i) % p := by
  exact (oc_rest_step p b n i).symm

/-- ДЛИННОЕ ДЕЛЕНИЕ: b·r_i = d_i·p + r_{i+1} для ВСЕХ i
(копия r3_longdiv (первая компонента), mg_digit_decomp: Nat.div_add_mod +
шаг остатков; гипотезы не нужны). -/
theorem oe_longdiv (p b n i : ℕ) :
    oc_d p b n i * p + oc_r p b n (i + 1) = b * oc_r p b n i := by
  have hd := Nat.div_add_mod (b * oc_r p b n i) p
  -- hd : (b·r_i)/p·p + (b·r_i)%p = b·r_i; oc_rest_step: (b·r_i)%p = r_{i+1}
  rw [oc_rest_step p b n i] at hd
  -- hd : ((b·r_i)/p)·p + r_{i+1} = b·r_i
  simpa [oc_d, Nat.mul_comm] using hd

/-- r_0 = n при n < p. -/
theorem oe_r_zero (p b n : ℕ) (hnp : n < p) : oc_r p b n 0 = n := by
  unfold oc_r
  simp [Nat.mod_eq_of_lt hnp]

/-- r_T = n (T = p−1): b^{p−1} ≡ 1 (mod p) ⟹ (n·b^{p−1})%p = n%p = n.
(ZMod-мост oc_bpow_mod_one из orbit_classes, rc=0.) -/
theorem oe_r_T (p b n : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = p - 1) (hnp : n < p) :
    oc_r p b n (p - 1) = n := by
  unfold oc_r
  have hbT1 : b ^ (p - 1) % p = 1 := oc_bpow_mod_one p b hord
  calc
    (n * b ^ (p - 1)) % p = ((n % p) * (b ^ (p - 1) % p)) % p := by rw [Nat.mul_mod]
    _ = ((n % p) * 1) % p := by rw [hbT1]
    _ = n % p := by simp
    _ = n := Nat.mod_eq_of_lt hnp

-- ============================================================
-- 3. ТЕЛЕСКОП СУММ (в ℤ)
-- ============================================================

/-- Базовый телескоп: Σ_{i<T} (f i − f (i+1)) = f 0 − f T. -/
theorem oe_tele (f : ℕ → ℤ) (T : ℕ) :
    (∑ i ∈ Finset.range T, (f i - f (i + 1))) = f 0 - f T := by
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Finset.sum_range_succ]
      rw [ih]
      ring

/-- Телескоп с весами: Σ_{i<T} (b·r_i − r_{i+1})·b^{T−1−i} = b^T·r_0 − r_T.
(почленно (b·r_i − r_{i+1})·b^{T−1−i} = r_i·b^{T−i} − r_{i+1}·b^{T−(i+1)} =
x_i − x_{i+1} при x_k = r_k·b^{T−k}, затем oe_tele). -/
theorem oe_tele_weights (b : ℤ) (r : ℕ → ℤ) (T : ℕ) :
    (∑ i ∈ Finset.range T, (b * r i - r (i + 1)) * b ^ (T - 1 - i))
      = b ^ T * r 0 - r T := by
  have hpair : ∀ i, i < T → (b * r i - r (i + 1)) * b ^ (T - 1 - i)
      = r i * b ^ (T - i) - r (i + 1) * b ^ (T - (i + 1)) := by
    intro i hi
    have hpow1 : b * b ^ (T - 1 - i) = b ^ (T - i) := by
      rw [← pow_succ']
      congr 1
      omega
    have hpow2 : b ^ (T - (i + 1)) = b ^ (T - 1 - i) := by
      congr 1
      omega
    calc
      (b * r i - r (i + 1)) * b ^ (T - 1 - i)
          = b * r i * b ^ (T - 1 - i) - r (i + 1) * b ^ (T - 1 - i) := by ring
      _ = r i * (b * b ^ (T - 1 - i)) - r (i + 1) * b ^ (T - (i + 1)) := by
          rw [hpow2]
          ring
      _ = r i * b ^ (T - i) - r (i + 1) * b ^ (T - (i + 1)) := by rw [hpow1]
  calc
    (∑ i ∈ Finset.range T, (b * r i - r (i + 1)) * b ^ (T - 1 - i))
        = ∑ i ∈ Finset.range T, (r i * b ^ (T - i) - r (i + 1) * b ^ (T - (i + 1))) := by
            exact Finset.sum_congr rfl (fun i hi => hpair i (Finset.mem_range.mp hi))
    _ = r 0 * b ^ (T - 0) - r T * b ^ (T - T) := by
            simpa using (oe_tele (fun k : ℕ => r k * b ^ (T - k)) T)
    _ = b ^ T * r 0 - r T := by
        have hT0 : T - 0 = T := by omega
        have hTT : T - T = 0 := by omega
        rw [hT0, hTT]
        simp
        ring

-- ============================================================
-- 4. ГЛАВНОЕ ТЕЛЕСКОПИРОВАНИЕ: p·D = n·(b^T − 1) (в ℤ)
-- ============================================================

/-- p·D = n·(b^{p−1} − 1) в ℤ: длинное деление (p·d_i = b·r_i − r_{i+1})
под суммой Σ d_i·b^{T−1−i} + oe_tele_weights (r_0 = n, r_T = n).
Гипотезы: p простое, b порядка p−1 (full-reptend), n < p. -/
theorem oe_period_num_int (p b n : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = p - 1) (hnp : n < p) :
    (p : ℤ) * oe_D p b n = (n : ℤ) * ((b : ℤ) ^ (p - 1) - 1) := by
  have hr0 : oc_r p b n 0 = n := oe_r_zero p b n hnp
  have hrT : oc_r p b n (p - 1) = n := oe_r_T p b n hord hnp
  calc
    (p : ℤ) * oe_D p b n
        = (p : ℤ) * (∑ i ∈ Finset.range (p - 1),
            (oc_d p b n i : ℤ) * (b : ℤ) ^ ((p - 1) - 1 - i)) := rfl
    _ = ∑ i ∈ Finset.range (p - 1), (p : ℤ) *
            ((oc_d p b n i : ℤ) * (b : ℤ) ^ ((p - 1) - 1 - i)) := by
            rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (p - 1),
            ((oc_d p b n i : ℤ) * (p : ℤ)) * (b : ℤ) ^ ((p - 1) - 1 - i) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
    _ = ∑ i ∈ Finset.range (p - 1),
            ((b : ℤ) * (oc_r p b n i : ℤ) - (oc_r p b n (i + 1) : ℤ))
              * (b : ℤ) ^ ((p - 1) - 1 - i) := by
            apply Finset.sum_congr rfl
            intro i hi
            have hz' : (oc_d p b n i : ℤ) * (p : ℤ)
                = (b : ℤ) * (oc_r p b n i : ℤ) - (oc_r p b n (i + 1) : ℤ) := by
              have hz := congrArg (fun x : ℕ => (x : ℤ)) (oe_longdiv p b n i)
              push_cast at hz
              omega
            rw [hz']
    _ = (b : ℤ) ^ (p - 1) * (oc_r p b n 0 : ℤ) - (oc_r p b n (p - 1) : ℤ) := by
            exact oe_tele_weights (b : ℤ) (fun k : ℕ => (oc_r p b n k : ℤ)) (p - 1)
    _ = (b : ℤ) ^ (p - 1) * (n : ℤ) - (n : ℤ) := by rw [hr0, hrT]
    _ = (n : ℤ) * ((b : ℤ) ^ (p - 1) - 1) := by ring

-- ============================================================
-- 5. ГЛАВНАЯ ТЕОРЕМА В ℚ: p·D = n·(b^T − 1) и n/p = D/(b^T−1)
-- ============================================================

/-- p·(D : ℚ) = n·((b : ℚ)^{p−1} − 1): из ℤ-версии oe_period_num_int
кастом в ℚ. Гипотезы: p простое, orderOf (b : ZMod p) = p−1, n ≠ 0, n < p
(полный период; n ≠ 0 — постановка задачи, в доказательстве не нужен). -/
theorem oe_period_num (p b n : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = p - 1) (_hn0 : n ≠ 0) (hnp : n < p) :
    (p : ℚ) * (oe_D p b n : ℚ) = (n : ℚ) * ((b : ℚ) ^ (p - 1) - 1) := by
  have hz := oe_period_num_int p b n hord hnp
  exact_mod_cast hz

/-- ГЛАВНАЯ (разложение): n/p = D/(b^{p−1}−1) в ℚ для full-reptend
(T = p−1 = orderOf (b : ZMod p)); D = oe_D p b n — период как T-значное
число. Из oe_period_num: p·D = n·(b^T−1) ⟹ делением на p·(b^T−1) (в ℚ).
Гипотеза 1 < b (база): исключает вырожденный b = 1, при котором
(b : ℚ)^T − 1 = 0 и равенство не имеет смысла (контрпример p = 2, b = 1);
для p ≥ 3 она следует из orderOf = p−1 (b ≠ 0, 1). -/
theorem oe_expansion (p b n : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = p - 1) (hn0 : n ≠ 0) (hnp : n < p)
    (hb : 1 < b) :
    (n : ℚ) / (p : ℚ) = (oe_D p b n : ℚ) / ((b : ℚ) ^ (p - 1) - 1) := by
  have hper := oe_period_num p b n hord hn0 hnp
  have hp0 : (p : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  have hbd : (b : ℚ) ^ (p - 1) ≠ 1 := by
    have hT1 : 1 ≤ p - 1 := by
      have h2p : 2 ≤ p := (Fact.out : p.Prime).two_le
      omega
    have hbT2 : 2 ≤ b ^ (p - 1) := by
      calc
        2 ≤ b := by omega
        _ ≤ b ^ (p - 1) := by
          simpa using (Nat.pow_le_pow_right (by omega : 1 ≤ b) hT1 : b ^ 1 ≤ b ^ (p - 1))
    have hbTne : b ^ (p - 1) ≠ 1 := by omega
    intro h1
    have h2 : ((b ^ (p - 1) : ℕ) : ℚ) = 1 := by
      rw [← Nat.cast_pow] at h1
      exact h1
    exact hbTne (Nat.cast_injective h2)
  field_simp [hp0, hbd]
  -- после field_simp: n·(b^T−1) = (p : ℚ)·D (с точностью до перестановки)
  simpa [mul_comm, mul_left_comm, mul_assoc] using hper.symm

end OrbitExpansion
