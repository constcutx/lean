import Mathlib
import zsigmondy_bang11

-- API probe for component 12 (Ш5)

#check @Nat.even_or_odd
#check @Even
#check @Odd
#check @Int.not_even_iff_odd
#check @one_lt_pow₀
#check @le_self_pow₀
#check @isPrimePow_iff_unique_prime_dvd
#check @Nat.exists_prime_and_dvd
#check @MvPolynomial.eval_expand
#check @ZMod.orderOf_dvd_card_sub_one
#check @orderOf_dvd_of_pow_eq_one
#check @orderOf_pos_iff
#check @Int.natAbs_of_nonneg
#check @Int.natCast_dvd_natCast
#check @Nat.Prime.dvd_of_dvd_pow
#check @Nat.mem_primeFactors
#check @Nat.primeFactors
#check @geom_sum₂_mul
#check @Finset.dvd_prod_of_mem
#check @Finset.prod_eq_mul_prod_diff_singleton
#check @Finset.odd_sum
#check @Odd.sum
#check @Odd.pow
#check @Odd.mul
#check @Even.add_odd
#check @Odd.add_even
#check @Odd.add_odd
#check @IsGreatest
#check @padicValNat.prime_pow
#check @padicValInt.prime_pow
#check @padicValInt.of_nat
#check @padicValInt.self
#check @padicValInt_self
#check @Nat.prime_iff_prime_int
#check @IsUnit.orderOf_eq_one
#check @Int.ModEq.pow

open MvPolynomial

-- 1) x^2 = x in ZMod 2 via fin_cases?
example : ∀ x : ZMod 2, x ^ 2 = x := by
  intro x
  fin_cases x <;> rfl

-- 2) a^2 ≡ a mod 2 for a : ℤ, cast form
example (a : ℤ) : ((a ^ 2 : ℤ) : ZMod 2) = ((a : ℤ) : ZMod 2) := by
  push_cast
  have h : ∀ x : ZMod 2, x ^ 2 = x := by
    intro x
    fin_cases x <;> rfl
  exact h _

-- 3) eval_expand usage
example {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    MvPolynomial.eval ![(a : R), b] ((MvPolynomial.cyclotomic₂ n R).expand 2)
      = MvPolynomial.eval ![(a ^ 2 : R), b ^ 2] (MvPolynomial.cyclotomic₂ n R) := by
  rw [MvPolynomial.eval_expand]
  congr 1
  funext i
  fin_cases i <;> rfl

-- 4) ZMod cast eval identity from bang9
example (q n : ℕ) (x y : ℤ) :
    ((MvPolynomial.eval ![x, y] (MvPolynomial.cyclotomic₂ n ℤ) : ℤ) : ZMod q)
      = MvPolynomial.eval ![(x : ZMod q), (y : ZMod q)] (MvPolynomial.cyclotomic₂ n (ZMod q)) :=
  ZsigmondyBang9.intCast_cyclotomic₂_eval q n x y

-- 5) vector congruence mod 2
example (a : ℤ) :
    (fun i : Fin 2 => ((![a ^ 2, (1 : ℤ)] i : ℤ) : ZMod 2))
      = (fun i : Fin 2 => ((![a, (1 : ℤ)] i : ℤ) : ZMod 2)) := by
  funext i
  fin_cases i
  · push_cast
    have h : ∀ x : ZMod 2, x ^ 2 = x := by
      intro x
      fin_cases x <;> rfl
    exact h _
  · rfl

-- 6) Let's check the exact bang10/11 lemma signatures
#check @ZsigmondyBang10.eq_pow_padicValNat_mul_orderOf_of_dvd_eval_cyclotomic₂
#check @ZsigmondyBang10.padicValInt_cyclotomic₂_pow_mul_orderOf
#check @ZsigmondyBang10.dvd_iff_dvd_of_dvd_eval_cyclotomic₂
#check @ZsigmondyBang11.one_lt_eval_cyclotomic₂_int
#check @ZsigmondyBang11.two_pow_totient_le_eval_cyclotomic₂_int
#check @ZsigmondyBang11.eval_cyclotomic₂_lt_add_pow_totient_int
#check @ZsigmondyBang7.eval_cyclotomic₂_dvd
#check @ZsigmondyBang8.cyclotomic₂_mul_prime_of_dvd
#check @ZsigmondyBang8.cyclotomic₂_mul_prime_mul_cyclotomic₂_of_not_dvd
#check @ZsigmondyBang8.cyclotomic₂_two_pow_add_one
#check @ZsigmondyBang9.intCast_cyclotomic₂_eval
#check @ZsigmondyBang7.cyclotomic₂_one
#check @ZsigmondyBang7.eval_cyclotomic₂_one

-- 7) lt_of_lt_of_le style for Phi > 1
example (n : ℕ) (a : ℤ) (h1 : (1 : ℤ) < a - 1) (h2 : 0 < n.totient) :
    (1 : ℤ) < (a - 1) ^ n.totient := by
  exact one_lt_pow₀ h1 (by omega)

-- 8) Odd sum in finset
example (n : ℕ) (a b : ℤ) (ha : Odd a) (hb : Odd b) :
    Odd (∑ i ∈ Finset.range n, a ^ (n - 1 - i) * b ^ i) := by
  have h : ∀ i ∈ Finset.range n, Odd (a ^ (n - 1 - i) * b ^ i) := by
    intro i _
    exact (ha.pow).mul (hb.pow)
  -- try various names
  sorry

-- 9) strong induction pattern
example (P : ℕ → Prop) (h : ∀ n, (∀ m < n, P m) → P n) : ∀ n, P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih => exact h n ih

-- 10) Even destruct
example (n : ℕ) (h : Even n) : ∃ m, n = m + m := h

-- 11) mul_comm pattern for cyclotomic₂ (m*2) vs (2*m)
example {R : Type*} [CommRing R] (m : ℕ) :
    MvPolynomial.cyclotomic₂ (m * 2) R = MvPolynomial.cyclotomic₂ (2 * m) R := by
  rw [mul_comm]

-- 12) padicValInt of (p^β : ℕ) cast
example (p β : ℕ) [Fact p.Prime] :
    padicValInt p ((p : ℤ) ^ β) = β := by
  rw [← Int.natCast_pow, padicValInt.of_nat, padicValNat.prime_pow]

-- 13) order of unit in ZMod 2
example (a : ℤ) (ha : ¬ (2 : ℤ) ∣ a) : orderOf (a : ZMod 2) = 1 := by
  have h : IsUnit (a : ZMod 2) := by
    rw [ZMod.isUnit_iff_coprime]
    omega
  exact h.orderOf_eq_one

-- 14) Nat.pow bounds
example (v : ℕ) (h : 2 ^ v = (9 : ℕ)) : 1 < v := by
  rcases v with _ | _ | v
  · simp at h
  · simp at h
  · omega

-- 15) ZMod 2 nontrivial: (0 : ZMod 2) ≠ 1
example : (0 : ZMod 2) ≠ 1 := by
  norm_num
