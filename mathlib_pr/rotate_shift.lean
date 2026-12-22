/-
Copyright (c) 2026 WMW contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WMW contributors
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Cyclic shifts of base-`b` digits and multiplication modulo `b ^ T - 1`

For `1 < b` and `T ≥ 1`, write `cyclicShift b T x` for the number obtained from the
`T` low-order base-`b` digits of `x` by shifting them one place to the left and moving
the leading digit around to the end; on values this is

`cyclicShift b T x = (x % b ^ (T - 1)) * b + x / b ^ (T - 1)`.

The main observation is that this operation is multiplication by `b` in the ring
`ℤ / (b ^ T - 1) ℤ`:

* `cyclicShift b T x ≡ b * x [MOD b ^ T - 1]` for all `x` (`cyclicShift_modEq`),
  and more generally `(cyclicShift b T)^[k] x ≡ b ^ k * x [MOD b ^ T - 1]`.

Consequently, for a prime `p` with `p ∤ b` and `p * N = b ^ T - 1` (so that `N` is
the "cyclic number" of the decimal/base-`b` expansion of `1 / p` of period `T`),
shifting the digits of `k * N` realises multiplication of the index `k` by `b`
modulo `p`:

* `cyclicShift b T (k * N) = (b * k % p) * N` for `1 ≤ k ≤ p - 1`
  (`cyclicShift_mul_cyclic`).

The divisibility hypothesis `p * N = b ^ T - 1` can be derived from `T` being the
multiplicative order of `b` modulo `p` — i.e. the period of `1 / p` itself — which is
the form in which the result applies to the cyclic number `N = (b ^ T - 1) / p`
(`cyclicShift_mul_cyclic_of_orderOf`).

In base `10`, `p = 7`, `N = 142857` this is the classical multiplication table
`142857 * k`, `k = 1, …, 6`, of the cyclic number `1/7 = 0.(142857)`.

## Implementation notes

The statements are purely about `ℕ`-valued arithmetic of the digit *values*; the
passage to the actual base-`b` digit lists (`Nat.digits`) is not needed for the
results here (see the `TODO` at the end of the file).

## Tags

cyclic number, digit shift, repetend, Midy
-/

@[expose] public section

namespace Nat

-- ============================================================
-- §1. Definition and basic theory
-- ============================================================

/-- `cyclicShift b T x` is the left cyclic shift of the `T` low-order base-`b` digits
of `x`: if `x = q * b ^ (T - 1) + r` with `q < b`, then `cyclicShift b T x = r * b + q`
(the leading digit `q` moves to the end). For `T = 1` the map is the identity. -/
def cyclicShift (b T x : ℕ) : ℕ := (x % b ^ (T - 1)) * b + x / b ^ (T - 1)

/-- Key identity behind the whole file: with `q = x / b ^ (T - 1)` and
`r = x % b ^ (T - 1)`, one has `b * x = q * (b ^ T - 1) + cyclicShift b T x`, i.e.
`b * x ≡ cyclicShift b T x [MOD b ^ T - 1]`. -/
theorem cyclicShift_eq {b T x : ℕ} (hb : 1 ≤ b) (hT : 1 ≤ T) :
    b * x = (x / b ^ (T - 1)) * (b ^ T - 1) + cyclicShift b T x := by
  have hT' : T - 1 + 1 = T := Nat.sub_add_cancel hT
  have hpow : b ^ T = b ^ (T - 1) * b := by
    conv_lhs => rw [← hT']
    exact Nat.pow_succ b (T - 1)
  have hd : 0 < b ^ (T - 1) := by positivity
  have hb0 : 0 < b := by omega
  have hd10 : 1 ≤ b ^ (T - 1) * b := Nat.succ_le_of_lt (Nat.mul_pos hd hb0)
  have hm : (b ^ T - 1) + 1 = b ^ (T - 1) * b := by
    rw [hpow]
    exact Nat.sub_add_cancel hd10
  calc
    b * x
        = b * (x % b ^ (T - 1) + b ^ (T - 1) * (x / b ^ (T - 1))) := by
          rw [Nat.mod_add_div]
    _ = b * (x % b ^ (T - 1)) + (b ^ (T - 1) * b) * (x / b ^ (T - 1)) := by
          ring
    _ = b * (x % b ^ (T - 1)) + ((b ^ T - 1) + 1) * (x / b ^ (T - 1)) := by
          rw [← hm]
    _ = (x / b ^ (T - 1)) * (b ^ T - 1) + cyclicShift b T x := by
          rw [cyclicShift]
          ring

/-- A cyclic shift of a number with `x < b ^ T` stays in `[0, b ^ T)`. -/
theorem cyclicShift_lt {b T x : ℕ} (hb : 1 < b) (hT : 1 ≤ T) (hx : x < b ^ T) :
    cyclicShift b T x < b ^ T := by
  have hpow : b ^ T = b ^ (T - 1) * b := by
    conv_lhs => rw [← Nat.sub_add_cancel hT]
    exact Nat.pow_succ b (T - 1)
  have hd : 0 < b ^ (T - 1) := by positivity
  have hr : x % b ^ (T - 1) < b ^ (T - 1) := Nat.mod_lt x hd
  have hq : x / b ^ (T - 1) < b := Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hx)
  have hr' : x % b ^ (T - 1) ≤ b ^ (T - 1) - 1 := Nat.le_sub_one_of_lt hr
  have hq' : x / b ^ (T - 1) ≤ b - 1 := Nat.le_sub_one_of_lt hq
  have h1 : (x % b ^ (T - 1)) * b ≤ (b ^ (T - 1) - 1) * b := Nat.mul_le_mul_right b hr'
  have h2 : (x % b ^ (T - 1)) * b + x / b ^ (T - 1) ≤
      (b ^ (T - 1) - 1) * b + (b - 1) := add_le_add h1 hq'
  have h3 : (b ^ (T - 1) - 1) * b + (b - 1) = b ^ T - 1 := by
    rw [Nat.sub_mul, one_mul]
    set D : ℕ := b ^ (T - 1) * b with hD
    have hbD : b ≤ D := by
      rw [hD]
      exact Nat.le_mul_of_pos_left b hd
    have : D - b + (b - 1) = D - 1 := by omega
    simpa [hpow] using this
  calc cyclicShift b T x
      = (x % b ^ (T - 1)) * b + x / b ^ (T - 1) := rfl
    _ ≤ (b ^ (T - 1) - 1) * b + (b - 1) := h2
    _ = b ^ T - 1 := h3
    _ < b ^ T := Nat.sub_lt (by positivity) (by norm_num)

/-- **Main congruence**: a cyclic shift is multiplication by `b` modulo `b ^ T - 1`,
for arbitrary `x` and `T ≥ 1` (no bound on `x`). -/
theorem cyclicShift_modEq {b T : ℕ} (hb : 1 < b) (hT : 1 ≤ T) (x : ℕ) :
    cyclicShift b T x ≡ b * x [MOD b ^ T - 1] := by
  show cyclicShift b T x % (b ^ T - 1) = (b * x) % (b ^ T - 1)
  rw [cyclicShift_eq (by omega) hT]
  rw [Nat.mul_add_mod_self_right]

/-- Iterating the shift `k` times multiplies by `b ^ k` modulo `b ^ T - 1`. -/
theorem cyclicShift_iterate_modEq {b T : ℕ} (hb : 1 < b) (hT : 1 ≤ T) (x k : ℕ) :
    (cyclicShift b T)^[k] x ≡ b ^ k * x [MOD b ^ T - 1] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc cyclicShift b T ((cyclicShift b T)^[k] x)
          ≡ b * (cyclicShift b T)^[k] x [MOD b ^ T - 1] := cyclicShift_modEq hb hT _
        _ ≡ b * (b ^ k * x) [MOD b ^ T - 1] := Nat.ModEq.mul_left b ih
        _ ≡ b ^ (k + 1) * x [MOD b ^ T - 1] := by
            have h : b * (b ^ k * x) = b ^ (k + 1) * x := by
              rw [Nat.pow_succ]
              ring
            rw [h]

/-- The cyclic shift preserves residues modulo `b ^ T - 1`. -/
theorem cyclicShift_modEq_of_modEq {b T x y : ℕ} (hb : 1 < b) (hT : 1 ≤ T)
    (h : x ≡ y [MOD b ^ T - 1]) :
    cyclicShift b T x ≡ cyclicShift b T y [MOD b ^ T - 1] :=
  (cyclicShift_modEq hb hT x).trans
    ((Nat.ModEq.mul_left b h).trans (cyclicShift_modEq hb hT y).symm)

-- ============================================================
-- §2. Cyclic numbers: shifting `k * N` computes `b * k % p`
-- ============================================================

/-- **Multiplication of a cyclic number is a digit shift.** Let `p` be a prime with
`p ∤ b`, let `p * N = b ^ T - 1` (so `N` is the cyclic number of the base-`b` expansion
of `1 / p`, whose period `T` divides `p - 1`), and let `1 ≤ k ≤ p - 1`. Then

`cyclicShift b T (k * N) = (b * k % p) * N`:

shifting the digits of `k * N` realises the multiplication of the index `k` by `b`
in `ℤ / p ℤ`, which is the cycle behind the classical multiplication table of the
cyclic number. -/
theorem cyclicShift_mul_cyclic {b T p N k : ℕ} (hb : 1 < b) (hT : 1 ≤ T) (hN : 1 ≤ N)
    (hpN : p * N = b ^ T - 1) (hp : p.Prime) (hpb : ¬ p ∣ b)
    (hk1 : 1 ≤ k) (hk : k ≤ p - 1) :
    cyclicShift b T (k * N) = (b * k % p) * N := by
  have hp2 : 2 ≤ p := hp.two_le
  -- (a) x = k * N < b ^ T
  have hx : k * N < b ^ T := by
    have h1 : k * N ≤ (p - 1) * N := Nat.mul_le_mul_right N hk
    have h2 : (p - 1) * N = (b ^ T - 1) - N := by
      rw [Nat.mul_sub_right_distrib, Nat.one_mul, hpN]
    rw [h2] at h1
    have hpos : 0 < b ^ T := by positivity
    omega
  -- (b) r = b * k % p is nonzero
  have hr : b * k % p ≠ 0 := by
    intro h0
    have hdvd : p ∣ b * k := Nat.dvd_of_mod_eq_zero h0
    have hpk : p ∣ k := (hp.dvd_mul.mp hdvd).resolve_left hpb
    have hle : p ≤ k := Nat.le_of_dvd (by omega) hpk
    omega
  -- (c) b * (k * N) ≡ r * N [MOD b ^ T - 1]
  have hmod : b * (k * N) ≡ (b * k % p) * N [MOD b ^ T - 1] := by
    have hdiv : p * (b * k / p) + b * k % p = b * k := Nat.div_add_mod (b * k) p
    have heq : b * (k * N) = (b * k / p) * (b ^ T - 1) + (b * k % p) * N := by
      calc b * (k * N) = (b * k) * N := by ring
        _ = (p * (b * k / p) + b * k % p) * N := by rw [hdiv]
        _ = (b * k / p) * (p * N) + (b * k % p) * N := by ring
        _ = (b * k / p) * (b ^ T - 1) + (b * k % p) * N := by rw [hpN]
    show (b * (k * N)) % (b ^ T - 1) = ((b * k % p) * N) % (b ^ T - 1)
    rw [heq, Nat.mul_add_mod_self_right]
  have hmod' : cyclicShift b T (k * N) ≡ (b * k % p) * N [MOD b ^ T - 1] :=
    (cyclicShift_modEq hb hT (k * N)).trans hmod
  -- (d) r * N lies in the canonical range
  have hrN_lt : (b * k % p) * N < b ^ T - 1 := by
    have hrp : b * k % p < p := Nat.mod_lt (b * k) (by omega)
    have h1 : (b * k % p) * N ≤ (p - 1) * N := Nat.mul_le_mul_right N (by omega)
    have h2 : (p - 1) * N = (b ^ T - 1) - N := by
      rw [Nat.mul_sub_right_distrib, Nat.one_mul, hpN]
    rw [h2] at h1
    have h1T : 1 < b ^ T := Nat.one_lt_pow (by omega) (by omega)
    have hposm : 0 < b ^ T - 1 := Nat.sub_pos_of_lt h1T
    omega
  -- (e) canonical representative: the shift cannot be `b ^ T - 1`
  have hrot_lt : cyclicShift b T (k * N) < b ^ T := cyclicShift_lt hb hT hx
  have hrot_le : cyclicShift b T (k * N) ≤ b ^ T - 1 := by omega
  have hrN_pos : 0 < (b * k % p) * N := Nat.mul_pos (Nat.pos_of_ne_zero hr) hN
  have hkey : cyclicShift b T (k * N) % (b ^ T - 1) = (b * k % p) * N := by
    have h := hmod'
    unfold Nat.ModEq at h
    rwa [Nat.mod_eq_of_lt hrN_lt] at h
  have hrot_lt_m : cyclicShift b T (k * N) < b ^ T - 1 := by
    rcases Nat.lt_or_eq_of_le hrot_le with hlt | heq
    · exact hlt
    · exfalso
      have h0 : cyclicShift b T (k * N) % (b ^ T - 1) = 0 := by rw [heq, Nat.mod_self]
      rw [h0] at hkey
      exact hrN_pos.ne' hkey.symm
  exact (Nat.mod_eq_of_lt hrot_lt_m).symm.trans hkey

/-- **Cyclic numbers of `1 / p`.** Let `p` be a prime with `p ∤ b` and let `T` be the
multiplicative order of `b` modulo `p`, i.e. the period of `1 / p` in base `b`. Then
`N = (b ^ T - 1) / p` and for `1 ≤ k ≤ p - 1` one has

`cyclicShift b T (k * N) = (b * k % p) * N`:

shifting the digits of `k * N` realises multiplication of the index `k` by `b` modulo
`p`. This is `cyclicShift_mul_cyclic` with the divisibility hypothesis `p * N = b ^ T - 1`
derived from the order of `b`. -/
theorem cyclicShift_mul_cyclic_of_orderOf {b T p k : ℕ} (hb : 1 < b) (hp : p.Prime)
    (hpb : ¬ p ∣ b) (hord : orderOf (b : ZMod p) = T) (hk1 : 1 ≤ k) (hk : k ≤ p - 1) :
    cyclicShift b T (k * ((b ^ T - 1) / p)) = (b * k % p) * ((b ^ T - 1) / p) := by
  have hcop : Nat.Coprime b p := by
    rw [Nat.coprime_comm]
    exact (hp.coprime_iff_not_dvd).mpr hpb
  have hunit : IsUnit (b : ZMod p) := (ZMod.isUnit_iff_coprime b p).mpr hcop
  have hT : 1 ≤ T := by
    have hpos : 0 < orderOf (↑hunit.unit : ZMod p) := by
      rw [orderOf_units]
      exact orderOf_pos hunit.unit
    rwa [IsUnit.unit_spec, hord] at hpos
  have hmod : b ^ T ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp [Nat.cast_pow, ← hord]
  have h1b : 1 ≤ b ^ T := (Nat.one_lt_pow (by omega : T ≠ 0) hb).le
  have hdvd : p ∣ b ^ T - 1 := (Nat.modEq_iff_dvd' h1b).mp hmod.symm
  have hpN : p * ((b ^ T - 1) / p) = b ^ T - 1 := Nat.mul_div_cancel' hdvd
  have hN : 1 ≤ (b ^ T - 1) / p := by
    rcases Nat.eq_zero_or_pos ((b ^ T - 1) / p) with h0 | hpos
    · exfalso
      rw [h0, mul_zero] at hpN
      have hlt : 1 < b ^ T := Nat.one_lt_pow (by omega : T ≠ 0) hb
      have : 0 < b ^ T - 1 := Nat.sub_pos_of_lt hlt
      omega
    · exact hpos
  exact cyclicShift_mul_cyclic hb hT hN hpN hp hpb hk1 hk

-- ============================================================
-- §3. Base 10: the cyclic number `142857` of `1 / 7`
-- ============================================================

/-- `142857 = (10 ^ 6 - 1) / 7`, the repetend of `1 / 7 = 0.(142857)`. -/
theorem seven_N : (10 ^ 6 - 1) / 7 = 142857 := by norm_num

/-- `7 * 142857 = 10 ^ 6 - 1`: hypothesis `hpN` of `cyclicShift_mul_cyclic`. -/
theorem seven_mul_N : 7 * 142857 = 10 ^ 6 - 1 := by norm_num

/-- **Multiplication table of the cyclic number `142857` as a shift rule**:
for `1 ≤ k ≤ 6`, the left shift of the six digits of `k * 142857` is
`(10 * k % 7) * 142857` (the cycle `1 → 3 → 2 → 6 → 4 → 5 → 1`). -/
theorem cyclicShift_seven (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 6) :
    cyclicShift 10 6 (k * 142857) = (10 * k % 7) * 142857 :=
  cyclicShift_mul_cyclic (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num) hk1 hk

/-- Shift once: `142857 ↦ 428571 = 3 * 142857`. -/
example : cyclicShift 10 6 142857 = 428571 := by norm_num [cyclicShift]

/-- Shift twice: `428571 ↦ 285714 = 2 * 142857`. -/
example : cyclicShift 10 6 428571 = 285714 := by norm_num [cyclicShift]

/-- After six shifts the cycle closes: `714285 ↦ 142857`. -/
example : cyclicShift 10 6 714285 = 142857 := by norm_num [cyclicShift]

/-- `10 ^ 6 ≡ 1 [MOD 7]`: the period of `1 / 7` in base `10` divides `6`. -/
theorem ten_pow_six_mod_seven : 10 ^ 6 ≡ 1 [MOD 7] := by decide

/-- Minimality: no smaller positive power of `10` is `1` modulo `7`, so the period of
`1 / 7` is exactly `6` (which is why `T = 6` and `N = 142857` above): the
multiplicative order of `10` modulo `7` is `6`. -/
theorem ten_orderOf_seven : orderOf (10 : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  refine ⟨by decide, ?_⟩
  intro m hm h0m
  interval_cases m <;> decide

/-- The order form of the main theorem applied to `1 / 7`: for `1 ≤ k ≤ 6`, shifting
the digits of `k * 142857` multiplies the index `k` by `10` modulo `7` — the classical
multiplication table of the cyclic number `142857`. -/
example (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 6) :
    cyclicShift 10 6 (k * 142857) = (10 * k % 7) * 142857 := by
  rw [← seven_N]
  exact cyclicShift_mul_cyclic_of_orderOf (by norm_num) (by decide) (by norm_num)
    ten_orderOf_seven hk1 hk

end Nat

-- ============================================================
-- TODO (not part of this file)
-- ============================================================
-- * Digit layer: `Nat.digits b x` is a list, and one would like to show that
--   `cyclicShift b T` on values corresponds to `List.rotate` on the list of the `T`
--   low digits (for `x < b ^ T`). This is a standard but sizeable layer of list
--   arithmetic, orthogonal to the results above.
-- * Period layer: the order form of the main theorem
--   (`cyclicShift_mul_cyclic_of_orderOf`) now derives `p * N = b ^ T - 1` for
--   `N = (b ^ T - 1) / p` from `orderOf (b : ZMod p) = T`. Not yet formalised: the
--   shifts of `N` run through the numbers `k * N` with `k` in the cyclic subgroup
--   generated by `b` modulo `p` (all `k` when `b` is a primitive root, `T = p - 1`),
--   i.e. nondegeneracy/exhaustion of the repetend.
