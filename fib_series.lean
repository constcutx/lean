import Mathlib

namespace FibSeries

open Filter
open scoped BigOperators Topology

/-- A crude rational growth bound for the Fibonacci numbers: `F n ≤ (5/3)^n`. -/
lemma fib_le_geom : ∀ n : ℕ, (Nat.fib n : ℚ) ≤ (5 / 3 : ℚ) ^ n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num
  | more n ih1 ih2 =>
      rw [Nat.fib_add_two, Nat.cast_add]
      have hsum : (Nat.fib n : ℚ) + (Nat.fib (n + 1) : ℚ) ≤
          (5 / 3 : ℚ) ^ n + (5 / 3 : ℚ) ^ (n + 1) := add_le_add ih1 ih2
      calc
        (Nat.fib n : ℚ) + (Nat.fib (n + 1) : ℚ)
            ≤ (5 / 3 : ℚ) ^ n + (5 / 3 : ℚ) ^ (n + 1) := hsum
        _ = (5 / 3 : ℚ) ^ n * (1 + 5 / 3) := by ring
        _ ≤ (5 / 3 : ℚ) ^ n * (5 / 3) ^ 2 := by
              gcongr
              norm_num
        _ = (5 / 3 : ℚ) ^ (n + 2) := by rw [pow_add]

lemma norm_fib_cast (n : ℕ) : ‖(Nat.fib n : ℚ)‖ = (Nat.fib n : ℝ) := by
  rw [← Rat.norm_cast_real (Nat.fib n : ℚ)]
  push_cast
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]

lemma norm_fib_mul_pow_le (x : ℚ) (hx : ‖x‖ ≤ (1 / 2 : ℝ)) (n : ℕ) :
    ‖(Nat.fib n : ℚ) * x ^ n‖ ≤ (5 / 6 : ℝ) ^ n := by
  rw [norm_mul, norm_pow, norm_fib_cast]
  have hfib : (Nat.fib n : ℝ) ≤ (5 / 3 : ℝ) ^ n := by
    have h := fib_le_geom n
    have h' : ((Nat.fib n : ℚ) : ℝ) ≤ (((5 / 3 : ℚ) ^ n : ℚ) : ℝ) :=
      (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    exact h'
  have hxpow : ‖x‖ ^ n ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_left₀ (norm_nonneg x) hx n
  calc
    (Nat.fib n : ℝ) * ‖x‖ ^ n ≤ (5 / 3 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by
      exact mul_le_mul hfib hxpow (pow_nonneg (norm_nonneg x) n) (by positivity)
    _ = (5 / 6 : ℝ) ^ n := by rw [← mul_pow]; norm_num

lemma summable_norm_fib_mul_pow_succ (x : ℚ) (hx : ‖x‖ ≤ (1 / 2 : ℝ)) :
    Summable (fun n : ℕ => ‖(Nat.fib n : ℚ) * x ^ (n + 1)‖) := by
  have hgeom : Summable (fun n : ℕ => (5 / 6 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_norm_bounded (g := fun n : ℕ => (5 / 6 : ℝ) ^ n) hgeom ?_
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have h := norm_fib_mul_pow_le x hx n
  calc
    ‖(Nat.fib n : ℚ) * x ^ (n + 1)‖
        = ‖(Nat.fib n : ℚ) * x ^ n * x‖ := by rw [pow_succ]; ring_nf
    _ = ‖(Nat.fib n : ℚ) * x ^ n‖ * ‖x‖ := by rw [norm_mul]
    _ ≤ (5 / 6 : ℝ) ^ n * (1 / 2 : ℝ) := by
          exact mul_le_mul h hx (norm_nonneg x) (by positivity)
    _ ≤ (5 / 6 : ℝ) ^ n := by
          have hnn : (0 : ℝ) ≤ (5 / 6) ^ n := pow_nonneg (by norm_num) n
          nlinarith

lemma tendsto_fib_mul_pow_zero (x : ℚ) (hx : ‖x‖ ≤ (1 / 2 : ℝ)) :
    Tendsto (fun n : ℕ => (Nat.fib n : ℚ) * x ^ n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hgeom : Tendsto (fun n : ℕ => (5 / 6 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact squeeze_zero (fun n => norm_nonneg _) (norm_fib_mul_pow_le x hx) hgeom

lemma tendsto_fib_mul_pow_succ_zero (x : ℚ) (hx : ‖x‖ ≤ (1 / 2 : ℝ)) :
    Tendsto (fun n : ℕ => (Nat.fib n : ℚ) * x ^ (n + 1)) atTop (𝓝 0) := by
  have h := (tendsto_fib_mul_pow_zero x hx).mul_const x
  simpa [pow_succ, mul_assoc] using h

/-- Generating function of Fibonacci numbers in `ℚ`, for `‖x‖ ≤ 1/2`:
`∑ F_n x^(n+1) = x² / (1 - x - x²)`. -/
lemma fib_geom_hasSum (x : ℚ) (hx : ‖x‖ ≤ (1 / 2 : ℝ))
    (hD : 1 - x - x ^ 2 ≠ 0) :
    HasSum (fun n : ℕ => (Nat.fib n : ℚ) * x ^ (n + 1))
      (x ^ 2 / (1 - x - x ^ 2)) := by
  have hnorm := summable_norm_fib_mul_pow_succ x hx
  rw [hasSum_iff_tendsto_nat_of_summable_norm hnorm]
  let S : ℕ → ℚ := fun n => ∑ i ∈ Finset.range n, (Nat.fib i : ℚ) * x ^ (i + 1)
  change Tendsto S atTop (𝓝 (x ^ 2 / (1 - x - x ^ 2)))
  have hident : ∀ m : ℕ, (1 - x - x ^ 2) * S (m + 1) =
      x ^ 2 - ((Nat.fib (m + 1) : ℚ) * x ^ (m + 2) +
        (Nat.fib m : ℚ) * x ^ (m + 3)) := by
    intro m
    induction m with
    | zero =>
        simp [S]
    | succ m ih =>
        have hS : S (m + 2) = S (m + 1) + (Nat.fib (m + 1) : ℚ) * x ^ (m + 2) := by
          simp [S, Finset.sum_range_succ]
        rw [hS, mul_add, ih, Nat.fib_add_two]
        push_cast
        have hx3 : x ^ (m + 3) = x ^ (m + 2) * x := by
          rw [show m + 3 = (m + 2) + 1 by omega, pow_succ]
        have hx4 : x ^ (m + 4) = x ^ (m + 2) * x ^ 2 := by
          rw [show m + 4 = (m + 2) + 2 by omega, pow_add]
        rw [hx3, hx4]
        ring
  have hb1 : Tendsto (fun m : ℕ => (Nat.fib (m + 1) : ℚ) * x ^ (m + 2))
      atTop (𝓝 0) := by
    have h := (Filter.tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_fib_mul_pow_succ_zero x hx)
    simpa using h
  have hb2 : Tendsto (fun m : ℕ => (Nat.fib m : ℚ) * x ^ (m + 3))
      atTop (𝓝 0) := by
    have h := (tendsto_fib_mul_pow_succ_zero x hx).mul_const (x ^ 2)
    have heq : (fun m : ℕ => ((Nat.fib m : ℚ) * x ^ (m + 1)) * x ^ 2)
        = fun m : ℕ => (Nat.fib m : ℚ) * x ^ (m + 3) := by
      funext m
      rw [mul_assoc, ← pow_add]
    rw [heq] at h
    simpa using h
  have hb : Tendsto (fun m : ℕ => (Nat.fib (m + 1) : ℚ) * x ^ (m + 2) +
        (Nat.fib m : ℚ) * x ^ (m + 3)) atTop (𝓝 0) := by
    simpa using hb1.add hb2
  have hT : Tendsto (fun m : ℕ => (1 - x - x ^ 2) * S (m + 1))
      atTop (𝓝 (x ^ 2)) := by
    have h := (tendsto_const_nhds (x := (x ^ 2 : ℚ))).sub hb
    have hfun : (fun m : ℕ => (1 - x - x ^ 2) * S (m + 1)) =
        fun m : ℕ => x ^ 2 - ((Nat.fib (m + 1) : ℚ) * x ^ (m + 2) +
          (Nat.fib m : ℚ) * x ^ (m + 3)) := by
      funext m
      exact hident m
    rw [hfun]
    simpa only [sub_zero] using h
  have hSshift : Tendsto (fun m : ℕ => S (m + 1)) atTop
      (𝓝 (x ^ 2 / (1 - x - x ^ 2))) := by
    have h := hT.const_mul (1 - x - x ^ 2)⁻¹
    have heq : (fun m : ℕ => (1 - x - x ^ 2)⁻¹ * ((1 - x - x ^ 2) * S (m + 1)))
        = fun m : ℕ => S (m + 1) := by
      funext m
      rw [← mul_assoc, inv_mul_cancel₀ hD, one_mul]
    rw [heq] at h
    have hlim : (1 - x - x ^ 2)⁻¹ * x ^ 2 = x ^ 2 / (1 - x - x ^ 2) := by
      rw [div_eq_mul_inv, mul_comm]
    rw [hlim] at h
    exact h
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hSshift

lemma norm_one_div_nat_le_half (b : ℕ) (hb : 2 ≤ b) :
    ‖(1 / (b : ℚ))‖ ≤ (1 / 2 : ℝ) := by
  rw [← Rat.norm_cast_real (1 / (b : ℚ))]
  have hxR : (((1 / (b : ℚ) : ℚ)) : ℝ) = 1 / (b : ℝ) := by
    simp
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  rw [hxR, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hbR

/-- `1/(b² − b − 1) = Σ F_n / b^(n+1)` for `b ≥ 2`. -/
theorem fib_series (b : ℕ) (hb : 2 ≤ b) :
    HasSum (fun n : ℕ => (Nat.fib n : ℚ) / (b : ℚ) ^ (n + 1))
      (1 / ((b : ℚ) ^ 2 - (b : ℚ) - 1)) := by
  let x : ℚ := 1 / (b : ℚ)
  have hbq : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
  have hbne : (b : ℚ) ≠ 0 := by linarith
  have hxnorm : ‖x‖ ≤ (1 / 2 : ℝ) := by
    simpa [x] using norm_one_div_nat_le_half b hb
  have hnumpos : (0 : ℚ) < (b : ℚ) ^ 2 - (b : ℚ) - 1 := by
    have h1 : (0 : ℚ) ≤ (b : ℚ) - 2 := by linarith
    have hthis : (b : ℚ) ^ 2 - (b : ℚ) - 1 = ((b : ℚ) - 2) * ((b : ℚ) + 1) + 1 := by ring
    rw [hthis]
    have h2 : (0 : ℚ) ≤ ((b : ℚ) - 2) * ((b : ℚ) + 1) :=
      mul_nonneg h1 (by linarith)
    linarith
  have hDexpr : 1 - x - x ^ 2 = ((b : ℚ) ^ 2 - (b : ℚ) - 1) / (b : ℚ) ^ 2 := by
    simp only [x]
    field_simp [hbne]
  have hD : 1 - x - x ^ 2 ≠ 0 := by
    rw [hDexpr]
    exact div_ne_zero (ne_of_gt hnumpos) (pow_ne_zero 2 hbne)
  have hterm : (fun n : ℕ => (Nat.fib n : ℚ) * x ^ (n + 1))
      = fun n : ℕ => (Nat.fib n : ℚ) / (b : ℚ) ^ (n + 1) := by
    funext n
    simp only [x, one_div, inv_pow]
    rw [div_eq_mul_inv]
  have hlim : x ^ 2 / (1 - x - x ^ 2) = 1 / ((b : ℚ) ^ 2 - (b : ℚ) - 1) := by
    rw [hDexpr]
    simp only [x, one_div, inv_pow]
    field_simp [hbne, ne_of_gt hnumpos]
  have h := fib_geom_hasSum x hxnorm hD
  rw [hterm, hlim] at h
  exact h

/-- Alternating Fibonacci generating function at `x = −1/b`:
`1/(b² + b − 1) = Σ F_n (2(n mod 2) − 1)/b^(n+1)` for `b ≥ 2`. -/
theorem fib_series_alt (b : ℕ) (hb : 2 ≤ b) :
    HasSum (fun n : ℕ => ((2 * (n % 2) - 1 : ℤ) : ℚ) * (Nat.fib n : ℚ) /
        (b : ℚ) ^ (n + 1)) (1 / ((b : ℚ) ^ 2 + (b : ℚ) - 1)) := by
  let y : ℚ := -(1 / (b : ℚ))
  have hbq : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
  have hbne : (b : ℚ) ≠ 0 := by linarith
  have hynorm : ‖y‖ ≤ (1 / 2 : ℝ) := by
    have hy : y = -(1 / (b : ℚ)) := rfl
    rw [hy, norm_neg]
    exact norm_one_div_nat_le_half b hb
  have hnumpos : (0 : ℚ) < (b : ℚ) ^ 2 + (b : ℚ) - 1 := by
    have hthis : (b : ℚ) ^ 2 + (b : ℚ) - 1 = ((b : ℚ) - 2) ^ 2 + 5 * ((b : ℚ) - 2) + 5 := by
      ring
    rw [hthis]
    have h1 : (0 : ℚ) ≤ (b : ℚ) - 2 := by linarith
    nlinarith [sq_nonneg ((b : ℚ) - 2)]
  have hDyexpr : 1 - y - y ^ 2 = ((b : ℚ) ^ 2 + (b : ℚ) - 1) / (b : ℚ) ^ 2 := by
    simp only [y]
    field_simp [hbne]
    ring
  have hDy : 1 - y - y ^ 2 ≠ 0 := by
    rw [hDyexpr]
    exact div_ne_zero (ne_of_gt hnumpos) (pow_ne_zero 2 hbne)
  have hsign : ∀ n : ℕ,
      ((2 * (n % 2) - 1 : ℤ) : ℚ) = - ((-1 : ℚ) ^ n) := by
    intro n
    have hmod : ((n : ℤ) % 2) = ((n % 2 : ℕ) : ℤ) := by
      exact (Int.natCast_mod n 2).symm
    rw [hmod]
    rw [neg_one_pow_eq_pow_mod_two (R := ℚ) n]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> norm_num
  have hterm : (fun n : ℕ => (Nat.fib n : ℚ) * y ^ (n + 1))
      = fun n : ℕ => ((2 * (n % 2) - 1 : ℤ) : ℚ) * (Nat.fib n : ℚ) /
          (b : ℚ) ^ (n + 1) := by
    funext n
    rw [hsign n]
    have hpow : y ^ (n + 1) = -((-1 : ℚ) ^ n) / (b : ℚ) ^ (n + 1) := by
      simp only [y]
      rw [neg_pow, one_div_pow, pow_succ]
      field_simp
    rw [hpow]
    ring
  have hlim : y ^ 2 / (1 - y - y ^ 2) = 1 / ((b : ℚ) ^ 2 + (b : ℚ) - 1) := by
    have hy2 : y ^ 2 = 1 / (b : ℚ) ^ 2 := by
      simp only [y]
      rw [neg_pow, one_div_pow]
      norm_num
    rw [hDyexpr, hy2]
    field_simp [hbne, ne_of_gt hnumpos]
  have h := fib_geom_hasSum y hynorm hDy
  rw [hterm, hlim] at h
  exact h

/-- Standard Fibonacci generating function at `x = 1/10`, yielding `1/89`. -/
theorem one_div_89 :
    HasSum (fun n : ℕ => (Nat.fib n : ℚ) / (10 : ℚ) ^ (n + 1)) (1 / 89 : ℚ) := by
  have h := fib_series 10 (by norm_num)
  norm_num at h
  exact h

/-- Alternating Fibonacci generating function at `x = −1/10`, yielding `1/109`. -/
theorem one_div_109 :
    HasSum (fun n : ℕ => ((2 * (n % 2) - 1 : ℤ) : ℚ) * (Nat.fib n : ℚ) /
        (10 : ℚ) ^ (n + 1)) (1 / 109 : ℚ) := by
  have h := fib_series_alt 10 (by norm_num)
  have hlim : (1 / (((10 : ℕ) : ℚ) ^ 2 + ((10 : ℕ) : ℚ) - 1)) = (1 / 109 : ℚ) := by
    norm_num
  rw [hlim] at h
  simpa using h

end FibSeries
