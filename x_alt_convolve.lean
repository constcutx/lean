import Mathlib.Tactic.Ring

import conv_s3_real
import conv_s4
import x_alt_hminus

/-!
# x_alt_convolve.lean — ОБЩАЯ ТЕОРЕМА X_{T/2} = −(b+1)·h₋(p)  (волна 6-C, res-ζ2)

Сборка (см. x_alt_map.md §1a): общая теорема для полного периода T = p−1 числа 1/p:
  X := Σ_{i<p−1} sgn(i)·d_i  (sgn i = (−1)^i, d_i = (b·r_i)/p, r_i = b^i mod p)
равна  −(b+1)·h₋(p), где h₋(p) := −(1/p)·Σ_{a=0}^{p−1} (a/p)·a — «сумма Дирихле»
(для p ≡ 3 (mod 4), p ≥ 7 это целое число, равное числу классов ℚ(√−p)).

Цепочка источников (все rc=0, без sorry):
  S3 — ConvS3Real.r3_main (conv_s3_real.lean):  X = E (13z + длинное деление + биекция);
  S4 — ConvS4.s4_main_of_order (conv_s4.lean):  p·E = (b+1)·S (свёртка Эйзенштейна–Лерха);
  S5 — XAltHminus.a1_hminus_int (x_alt_hminus.lean): p ∣ S(p) при p ≥ 5.
Здесь — три моста-равенства между определениями и две calc-цепочки (S6).

Правило имён: только ПОЛНЫЕ имена (без open ConvS3Real/ConvS4/XAltHminus).
-/

noncomputable section

open scoped BigOperators

namespace XAltConvolve

-- ============================================================
-- МОСТЫ МЕЖДУ ОПРЕДЕЛЕНИЯМИ ИСТОЧНИКОВ
-- ============================================================

/-- B1: E в ConvS3Real равна E в ConvS4 (обе = Σ_{x∈Icc 1 (p−1)} (x/p)·⌊b·x/p⌋;
ConvS4.s4_ls — def-обёртка над legendreSym, ⌊⌋ записан одинаково). -/
theorem xac_bridge_E (p b : ℕ) [Fact p.Prime] : ConvS3Real.s3_E p b = ConvS4.s4_E p b := by
  unfold ConvS3Real.s3_E ConvS4.s4_E ConvS4.s4_ls
  rfl

/-- B2: S в ConvS4 равна dirichletSum в XAltHminus
(через ConvS4.s4_S_eq_range: S = Σ_{a∈range p} s4_ls p a·a; dirichletSum — та же сумма). -/
theorem xac_bridge_S (p : ℕ) [Fact p.Prime] : ConvS4.s4_S p = XAltHminus.dirichletSum p := by
  rw [ConvS4.s4_S_eq_range]
  unfold XAltHminus.dirichletSum
  apply Finset.sum_congr rfl
  intro a ha
  unfold ConvS4.s4_ls
  rfl

/-- B3: переписанная S5-лемма a1_hminus_int (x_alt_hminus.lean): при p ≥ 5
dirichletSum p = −(p:ℤ)·hminus p (hminus — «честное целое» частное). -/
theorem xac_hminus (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    XAltHminus.dirichletSum p = -(p : ℤ) * XAltHminus.hminus p := by
  rcases XAltHminus.a1_hminus_int p hp5 with ⟨h, hh, hd⟩
  simpa [hh] using hd

-- ============================================================
-- СБОРКА (S6): X = −(b+1)·h₋(p)
-- ============================================================

/-- S-форма (структурная): (p:ℤ)·X = ((b+1:ℕ):ℤ)·dirichletSum p.
Цепочка: r3_main (X = E) → мост E → s4_main_of_order (p·E = (b+1)·S) → мост S. -/
theorem xac_convolve_sum (p b : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = p - 1) :
    (p : ℤ) * ConvS3Real.s3_X p (ConvS3Real.r3_d p b)
      = ((b + 1 : ℕ) : ℤ) * XAltHminus.dirichletSum p := by
  calc
    (p : ℤ) * ConvS3Real.s3_X p (ConvS3Real.r3_d p b)
        = (p : ℤ) * ConvS3Real.s3_E p b := by rw [ConvS3Real.r3_main p b hp4 hcop hord]
    _ = (p : ℤ) * ConvS4.s4_E p b := by rw [xac_bridge_E p b]
    _ = ((b + 1 : ℕ) : ℤ) * ConvS4.s4_S p := ConvS4.s4_main_of_order p b hp7 hcop hord
    _ = ((b + 1 : ℕ) : ℤ) * XAltHminus.dirichletSum p := by rw [xac_bridge_S p]

/-- ОБЩАЯ ТЕОРЕМА: X = Σ_i sgn(i)·d_i (цифры полного периода 1/p при основании b,
b — первообразный корень по модулю p, p ≡ 3 (mod 4), p ≥ 7) равна −(b+1)·h₋(p).

Доказательство: из xac_convolve_sum и xac_hminus получаем (p:ℤ)·X = (p:ℤ)·(−(b+1)·h),
затем сокращаем на (p:ℤ) ≠ 0 (mul_left_cancel₀; p ≠ 0 так как p простое). -/
theorem xac_main (p b : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = p - 1) :
    ConvS3Real.s3_X p (ConvS3Real.r3_d p b) = -((b : ℤ) + 1) * XAltHminus.hminus p := by
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  have hds : XAltHminus.dirichletSum p = -(p : ℤ) * XAltHminus.hminus p := by
    exact xac_hminus p (by omega : 5 ≤ p)
  have hb1 : ((b + 1 : ℕ) : ℤ) = (b : ℤ) + 1 := by
    rw [Nat.cast_add]
    norm_num
  have hEq : (p : ℤ) * ConvS3Real.s3_X p (ConvS3Real.r3_d p b)
      = (p : ℤ) * (-((b : ℤ) + 1) * XAltHminus.hminus p) := by
    calc
      (p : ℤ) * ConvS3Real.s3_X p (ConvS3Real.r3_d p b)
          = ((b + 1 : ℕ) : ℤ) * XAltHminus.dirichletSum p :=
            xac_convolve_sum p b hp7 hp4 hcop hord
      _ = ((b + 1 : ℕ) : ℤ) * (-(p : ℤ) * XAltHminus.hminus p) := by rw [hds]
      _ = (p : ℤ) * (-((b : ℤ) + 1) * XAltHminus.hminus p) := by
            rw [hb1]
            ring
  exact mul_left_cancel₀ (a := (p : ℤ)) hpz hEq

end XAltConvolve
