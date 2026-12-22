import Mathlib
import zsigmondy_bang10

open Polynomial MvPolynomial ZsigmondyBang7 ZsigmondyBang8 ZsigmondyBang9 ZsigmondyBang10

namespace Probe11

theorem eval_intCast_real (n : ℕ) (a b : ℤ) :
    ((MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) : ℤ) : ℝ)
      = MvPolynomial.eval ![(a : ℝ), (b : ℝ)] (cyclotomic₂ n ℝ) := by
  have h : (fun i : Fin 2 => (((![a, b] i : ℤ) : ℝ))) = ![(a : ℝ), (b : ℝ)] := by
    funext i
    fin_cases i <;> rfl
  simpa [h] using eval_map_cyclotomic₂ (Int.castRingHom ℝ) n ![a, b]

theorem sub_lt_real {n : ℕ} {a b : ℝ} (hn : 1 < n) (hab : b < a) (hb : 0 < b) :
    (a - b) ^ n.totient < MvPolynomial.eval ![a, b] (cyclotomic₂ n ℝ) := by
  have hb' : b ≠ 0 := ne_of_gt hb
  have hq : 1 < a / b := (one_lt_div hb).mpr hab
  calc (a - b) ^ n.totient
      = (a / b - 1) ^ n.totient * b ^ n.totient := by
        rw [← mul_pow, sub_mul, one_mul, div_mul_cancel₀ a hb']
    _ < (Polynomial.cyclotomic n ℝ).eval (a / b) * b ^ n.totient :=
        mul_lt_mul_of_pos_right (sub_one_pow_totient_lt_cyclotomic_eval (by omega) hq)
          (pow_pos hb _)
    _ = MvPolynomial.eval ![a, b] (cyclotomic₂ n ℝ) := (eval_cyclotomic₂ n a b hb').symm

theorem sub_le_real {n : ℕ} {a b : ℝ} (hab : b < a) (hb : 0 < b) :
    (a - b) ^ n.totient ≤ MvPolynomial.eval ![a, b] (cyclotomic₂ n ℝ) := by
  have hb' : b ≠ 0 := ne_of_gt hb
  have hq : 1 < a / b := (one_lt_div hb).mpr hab
  calc (a - b) ^ n.totient
      = (a / b - 1) ^ n.totient * b ^ n.totient := by
        rw [← mul_pow, sub_mul, one_mul, div_mul_cancel₀ a hb']
    _ ≤ (Polynomial.cyclotomic n ℝ).eval (a / b) * b ^ n.totient :=
        mul_le_mul_of_nonneg_right (sub_one_pow_totient_le_cyclotomic_eval hq n) (pow_pos hb _).le
    _ = MvPolynomial.eval ![a, b] (cyclotomic₂ n ℝ) := (eval_cyclotomic₂ n a b hb').symm

theorem add_lt_real {n : ℕ} {a b : ℝ} (hn : 2 < n) (hab : b < a) (hb : 0 < b) :
    MvPolynomial.eval ![a, b] (cyclotomic₂ n ℝ) < (a + b) ^ n.totient := by
  have hb' : b ≠ 0 := ne_of_gt hb
  have hq : 1 < a / b := (one_lt_div hb).mpr hab
  calc MvPolynomial.eval ![a, b] (cyclotomic₂ n ℝ)
      = (Polynomial.cyclotomic n ℝ).eval (a / b) * b ^ n.totient :=
        eval_cyclotomic₂ n a b hb'
    _ < (a / b + 1) ^ n.totient * b ^ n.totient :=
        mul_lt_mul_of_pos_right (cyclotomic_eval_lt_add_one_pow_totient (by omega) hq)
          (pow_pos hb _)
    _ = (a + b) ^ n.totient := by
        rw [← mul_pow]
        congr 1
        rw [add_mul, one_mul, div_mul_cancel₀ a hb']

theorem add_le_real {n : ℕ} {a b : ℝ} (hab : b < a) (hb : 0 < b) :
    MvPolynomial.eval ![a, b] (cyclotomic₂ n ℝ) ≤ (a + b) ^ n.totient := by
  rcases le_or_gt n 2 with h | h
  · interval_cases n
    · simp [cyclotomic₂_zero]
    · simp [cyclotomic₂_one]
      linarith [hb.le]
    · simp [cyclotomic₂_two]
  · exact (add_lt_real h hab hb).le

theorem sub_lt_int {n : ℕ} {a b : ℤ} (hn : 1 < n) (hab : b < a) (hb : 0 < b) :
    (a - b) ^ n.totient < MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) := by
  have hcast : ((a - b : ℤ) : ℝ) = (a : ℝ) - (b : ℝ) := by push_cast; ring
  have hab' : (b : ℝ) < (a : ℝ) := by exact_mod_cast hab
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hreal : (((a - b) ^ n.totient : ℤ) : ℝ)
      < ((MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) : ℤ) : ℝ) := by
    rw [Int.cast_pow, hcast, eval_intCast_real]
    convert sub_lt_real hn hab' hb'
  exact_mod_cast hreal

theorem sub_le_int {n : ℕ} {a b : ℤ} (hab : b < a) (hb : 0 < b) :
    (a - b) ^ n.totient ≤ MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) := by
  have hcast : ((a - b : ℤ) : ℝ) = (a : ℝ) - (b : ℝ) := by push_cast; ring
  have hab' : (b : ℝ) < (a : ℝ) := by exact_mod_cast hab
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hreal : (((a - b) ^ n.totient : ℤ) : ℝ)
      ≤ ((MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) : ℤ) : ℝ) := by
    rw [Int.cast_pow, hcast, eval_intCast_real]
    convert sub_le_real hab' hb'
  exact_mod_cast hreal

theorem add_lt_int {n : ℕ} {a b : ℤ} (hn : 2 < n) (hab : b < a) (hb : 0 < b) :
    MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) < (a + b) ^ n.totient := by
  have hcast : ((a + b : ℤ) : ℝ) = (a : ℝ) + (b : ℝ) := by push_cast; ring
  have hab' : (b : ℝ) < (a : ℝ) := by exact_mod_cast hab
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hreal : ((MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) : ℤ) : ℝ)
      < (((a + b) ^ n.totient : ℤ) : ℝ) := by
    rw [eval_intCast_real, Int.cast_pow, hcast]
    convert add_lt_real hn hab' hb'
  exact_mod_cast hreal

theorem add_le_int {n : ℕ} {a b : ℤ} (hab : b < a) (hb : 0 < b) :
    MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) ≤ (a + b) ^ n.totient := by
  have hcast : ((a + b : ℤ) : ℝ) = (a : ℝ) + (b : ℝ) := by push_cast; ring
  have hab' : (b : ℝ) < (a : ℝ) := by exact_mod_cast hab
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hreal : ((MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) : ℤ) : ℝ)
      ≤ (((a + b) ^ n.totient : ℤ) : ℝ) := by
    rw [eval_intCast_real, Int.cast_pow, hcast]
    convert add_le_real hab' hb'
  exact_mod_cast hreal

theorem pos_int {n : ℕ} {a b : ℤ} (hab : b < a) (hb : 0 < b) :
    0 < MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) :=
  lt_of_lt_of_le (pow_pos (by omega : (0 : ℤ) < a - b) _) (sub_le_int hab hb)

theorem one_lt_int {n : ℕ} {a b : ℤ} (hn : 1 < n) (hab : b < a) (hb : 0 < b) :
    1 < MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) :=
  calc (1 : ℤ) ≤ (a - b) ^ n.totient :=
        one_le_pow₀ (show (1 : ℤ) ≤ a - b by omega)
    _ < MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) := sub_lt_int hn hab hb

end Probe11
