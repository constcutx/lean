import WitnessP23
import Mathlib.Tactic

-- ============================================================================
-- p23_primes_tmp.lean : перечисление простых идеалов над (2) и (3) в 𝓞 K23,
-- «ручные» идеалы над (3) и классы Q3KD/Q3bKD в группе классов.
-- (Задача A2: classNumber K23 = 3; этот файл доказывает гипотезы
--  h2/h3/hQ3inv/hQ3b каркаса p23_final_tmp.lean.)
-- Всё доказано БЕЗ sorry/axiom/admit/unsafe.
-- ============================================================================

open scoped Polynomial NumberField Matrix nonZeroDivisors
open Polynomial

noncomputable section

namespace WitnessP23

-- ============================================================================
-- Общая классификация монических неприводимых делителей произведения двух
-- монических неприводимых многочленов над полем (используется для факторов
-- minpoly mod 2 и mod 3).
-- ============================================================================

private lemma monic_irred_mem_dvd {F : Type} [Field F] [DecidableEq F] {A B Q : F[X]}
    (hQm : Q ∈ (UniqueFactorizationMonoid.normalizedFactors (A * B)).toFinset)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (hA : Irreducible A) (hB : Irreducible B)
    (hAm : A.Monic) (hBm : B.Monic) :
    Q = A ∨ Q = B := by
  have hQms : Q ∈ UniqueFactorizationMonoid.normalizedFactors (A * B) :=
    Multiset.mem_toFinset.mp hQm
  have hfac := (Polynomial.mem_normalizedFactors_iff (R := F)
    (mul_ne_zero hA0 hB0)).mp hQms
  rcases hfac with ⟨hQirr, hQmon, hQdvd⟩
  have hQpri : Prime Q := (UniqueFactorizationMonoid.irreducible_iff_prime).mp hQirr
  rcases hQpri.dvd_or_dvd hQdvd with hQA | hQB
  · left
    exact Polynomial.eq_of_monic_of_associated hQmon hAm
      (associated_of_dvd_dvd hQA (hQirr.dvd_symm hA hQA))
  · right
    exact Polynomial.eq_of_monic_of_associated hQmon hBm
      (associated_of_dvd_dvd hQB (hQirr.dvd_symm hB hQB))

private lemma q2_classify {Q : (ZMod 2)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod 2)) (minpoly ℤ (omega23_int : 𝓞 K23)))).toFinset) :
    Q = q2a ∨ Q = q2b := by
  rw [minpolyZ_omega23, pZ23_mod2] at hQ
  exact monic_irred_mem_dvd (F := ZMod 2) (A := q2a) (B := q2b) hQ
    q2a_ne_zero q2b_ne_zero q2a_irreducible q2b_irreducible q2a_monic q2b_monic

private lemma q3_classify {Q : (ZMod 3)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod 3)) (minpoly ℤ (omega23_int : 𝓞 K23)))).toFinset) :
    Q = q3a ∨ Q = q3b := by
  rw [minpolyZ_omega23, pZ23_mod3] at hQ
  exact monic_irred_mem_dvd (F := ZMod 3) (A := q3a) (B := q3b) hQ
    q3a_ne_zero q3b_ne_zero q3a_irreducible q3b_irreducible q3a_monic q3b_monic

-- ============================================================================
-- РАЗДЕЛ A: перечисление простых идеалов над (2): только P2 = (2,ω) и
-- Pbar2 = (2,1−ω) (Kummer-Dedekind: факторы X и X+1 в (ZMod 2)[X]).
-- ============================================================================

/-- Перечисление простых над (2): гипотеза h2 каркаса. -/
lemma primesOver_two_eq (P : Ideal (𝓞 K23))
    (hP : P ∈ (Ideal.span ({(2 : ℤ)} : Set ℤ)).primesOver (𝓞 K23)) :
    P = P2 ∨ P = Pbar2 := by
  let S : Type := (Ideal.span ({(2 : ℤ)} : Set ℤ)).primesOver (𝓞 K23)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
    (θ := omega23_int) (p := 2) hp2
  let P' : S := ⟨P, hP⟩
  rcases h : e P' with ⟨Q, hQm⟩
  have hQclass : Q = q2a ∨ Q = q2b := q2_classify hQm
  rcases hQclass with hQa | hQb
  · left
    have hsub : P' = P2KD := by
      calc
        P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
        _ = e.symm ⟨q2a, q2a_mem_monicFactors⟩ := by
          apply congrArg (Equiv.symm e)
          exact h.trans (Subtype.ext hQa)
        _ = P2KD := rfl
    calc
      P = (P2KD : Ideal (𝓞 K23)) := by
        exact congrArg (fun x : S => (x : Ideal (𝓞 K23))) hsub
      _ = P2 := P2KD_eq_P2
  · right
    have hsub : P' = Pbar2KD := by
      calc
        P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
        _ = e.symm ⟨q2b, q2b_mem_monicFactors⟩ := by
          apply congrArg (Equiv.symm e)
          exact h.trans (Subtype.ext hQb)
        _ = Pbar2KD := rfl
    calc
      P = (Pbar2KD : Ideal (𝓞 K23)) := by
        exact congrArg (fun x : S => (x : Ideal (𝓞 K23))) hsub
      _ = Pbar2 := Pbar2KD_eq_Pbar2

-- ============================================================================
-- РАЗДЕЛ B: перечисление простых идеалов над (3): только Q3KD (фактор X) и
-- Q3bKD (фактор X−1) в (ZMod 3)[X].
-- ============================================================================

/-- Перечисление простых над (3): гипотеза h3 каркаса. -/
lemma primesOver_three_eq (P : Ideal (𝓞 K23))
    (hP : P ∈ (Ideal.span ({(3 : ℤ)} : Set ℤ)).primesOver (𝓞 K23)) :
    P = (Q3KD : Ideal (𝓞 K23)) ∨ P = (Q3bKD : Ideal (𝓞 K23)) := by
  let S : Type := (Ideal.span ({(3 : ℤ)} : Set ℤ)).primesOver (𝓞 K23)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
    (θ := omega23_int) (p := 3) hp3
  let P' : S := ⟨P, hP⟩
  rcases h : e P' with ⟨Q, hQm⟩
  have hQclass : Q = q3a ∨ Q = q3b := q3_classify hQm
  rcases hQclass with hQa | hQb
  · left
    have hsub : P' = Q3KD := by
      calc
        P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
        _ = e.symm ⟨q3a, q3a_mem_monicFactors⟩ := by
          apply congrArg (Equiv.symm e)
          exact h.trans (Subtype.ext hQa)
        _ = Q3KD := rfl
    exact congrArg (fun x : S => (x : Ideal (𝓞 K23))) hsub
  · right
    have hsub : P' = Q3bKD := by
      calc
        P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
        _ = e.symm ⟨q3b, q3b_mem_monicFactors⟩ := by
          apply congrArg (Equiv.symm e)
          exact h.trans (Subtype.ext hQb)
        _ = Q3bKD := rfl
    exact congrArg (fun x : S => (x : Ideal (𝓞 K23))) hsub

-- ============================================================================
-- РАЗДЕЛ C: «ручные» идеалы над (3): Q3 = (3,ω), Qbar3 = (3,1−ω) и их
-- совпадение с KD-идеалами Q3KD, Q3bKD.
-- ============================================================================

/-- Q3 = (3, ω) -/
noncomputable def Q3 : Ideal (𝓞 K23) :=
  Ideal.span ({(3 : 𝓞 K23), omega23_int} : Set (𝓞 K23))

/-- Qbar3 = (3, 1 - ω) -/
noncomputable def Qbar3 : Ideal (𝓞 K23) :=
  Ideal.span ({(3 : 𝓞 K23), (1 : 𝓞 K23) - omega23_int} : Set (𝓞 K23))

/-- KD-идеал над (3) для фактора X равен span {(3), ω} = Q3 -/
lemma Q3KD_eq_span : (Q3KD : Ideal (𝓞 K23)) =
    Ideal.span ({(3 : 𝓞 K23), omega23_int} : Set (𝓞 K23)) := by
  have hmem : (Polynomial.map (Int.castRingHom (ZMod 3)) (X : ℤ[X])) ∈
      RingOfIntegers.monicFactorsMod (omega23_int : 𝓞 K23) 3 := by
    simpa [q3a, Polynomial.map_X] using q3a_mem_monicFactors
  have hspan := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    (K := K23) (θ := omega23_int) (p := 3) hp3 (Q := (X : ℤ[X])) hmem
  have haeval : Polynomial.aeval (omega23_int : 𝓞 K23) (X : ℤ[X]) = omega23_int := by
    rw [Polynomial.aeval_def]
    simp
  have hpair : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
        (θ := omega23_int) (p := 3) hp3).symm ⟨q3a, q3a_mem_monicFactors⟩ =
      (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
        (θ := omega23_int) (p := 3) hp3).symm
        ⟨Polynomial.map (Int.castRingHom (ZMod 3)) (X : ℤ[X]), hmem⟩ := by
    congr 1
    apply Subtype.ext
    simp [q3a, Polynomial.map_X]
  change ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
      (θ := omega23_int) (p := 3) hp3).symm ⟨q3a, q3a_mem_monicFactors⟩ : Ideal (𝓞 K23)) =
    Ideal.span ({(3 : 𝓞 K23), omega23_int} : Set (𝓞 K23))
  rw [hpair, hspan, haeval]
  rfl

/-- Q3 = (Q3KD : Ideal (𝓞 K23)) -/
lemma Q3_eq_Q3KD : Q3 = (Q3KD : Ideal (𝓞 K23)) := by
  change Ideal.span ({(3 : 𝓞 K23), omega23_int} : Set (𝓞 K23)) = (Q3KD : Ideal (𝓞 K23))
  exact Q3KD_eq_span.symm

/-- span {(3), ω − 1} = span {(3), 1 − ω} = Qbar3 (генератор берётся с минусом) -/
lemma span_three_omega_sub_one_eq_Qbar3 :
    Ideal.span ({(3 : 𝓞 K23), omega23_int - 1} : Set (𝓞 K23)) = Qbar3 := by
  unfold Qbar3
  ext x
  constructor
  · intro hx
    rcases Ideal.mem_span_pair.mp hx with ⟨r, s, hrx⟩
    refine Ideal.mem_span_pair.mpr ⟨r, -s, ?_⟩
    rw [← hrx]
    ring
  · intro hx
    rcases Ideal.mem_span_pair.mp hx with ⟨r, s, hrx⟩
    refine Ideal.mem_span_pair.mpr ⟨r, -s, ?_⟩
    rw [← hrx]
    ring

/-- KD-идеал над (3) для фактора X−1 равен span {(3), ω − 1} -/
lemma Q3bKD_eq_span :
    (Q3bKD : Ideal (𝓞 K23)) =
      Ideal.span ({(3 : 𝓞 K23), omega23_int - 1} : Set (𝓞 K23)) := by
  have hmem : (Polynomial.map (Int.castRingHom (ZMod 3)) (X - 1 : ℤ[X])) ∈
      RingOfIntegers.monicFactorsMod (omega23_int : 𝓞 K23) 3 := by
    simpa [q3b, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one] using
      q3b_mem_monicFactors
  have hspan := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    (K := K23) (θ := omega23_int) (p := 3) hp3 (Q := (X - 1 : ℤ[X])) hmem
  have haeval : Polynomial.aeval (omega23_int : 𝓞 K23) (X - 1 : ℤ[X]) =
      omega23_int - 1 := by
    rw [Polynomial.aeval_def]
    simp
  have hpair : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
        (θ := omega23_int) (p := 3) hp3).symm ⟨q3b, q3b_mem_monicFactors⟩ =
      (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
        (θ := omega23_int) (p := 3) hp3).symm
        ⟨Polynomial.map (Int.castRingHom (ZMod 3)) (X - 1 : ℤ[X]), hmem⟩ := by
    congr 1
    apply Subtype.ext
    simp [q3b, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
  change ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
      (θ := omega23_int) (p := 3) hp3).symm ⟨q3b, q3b_mem_monicFactors⟩ : Ideal (𝓞 K23)) =
    Ideal.span ({(3 : 𝓞 K23), omega23_int - 1} : Set (𝓞 K23))
  rw [hpair, hspan, haeval]
  rfl

/-- Q3bKD = Qbar3 -/
lemma Q3bKD_eq_Qbar3 : (Q3bKD : Ideal (𝓞 K23)) = Qbar3 := by
  rw [Q3bKD_eq_span]
  exact span_three_omega_sub_one_eq_Qbar3

/-- Qbar3 = (Q3bKD : Ideal (𝓞 K23)) -/
lemma Qbar3_eq_Q3bKD : Qbar3 = (Q3bKD : Ideal (𝓞 K23)) := Q3bKD_eq_Qbar3.symm

-- ============================================================================
-- РАЗДЕЛ C1: ненулевость идеалов (члены моноида (Ideal (𝓞 K23))⁰).
-- ============================================================================

/-- (Q3KD : Ideal) ненулевой как элемент моноида ненулевых идеалов -/
lemma Q3KD_nz : (Q3KD : Ideal (𝓞 K23)) ∈ nonZeroDivisors (Ideal (𝓞 K23)) := by
  rw [← Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors]
  rw [Q3KD_norm]
  norm_num

/-- (Q3bKD : Ideal) ненулевой как элемент моноида ненулевых идеалов -/
lemma Q3bKD_nz : (Q3bKD : Ideal (𝓞 K23)) ∈ nonZeroDivisors (Ideal (𝓞 K23)) := by
  rw [← Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors]
  rw [Q3bKD_norm]
  norm_num

/-- Q3 ненулевой -/
lemma Q3_nz : (Q3 : Ideal (𝓞 K23)) ∈ nonZeroDivisors (Ideal (𝓞 K23)) := by
  rw [Q3_eq_Q3KD]
  exact Q3KD_nz

/-- Qbar3 ненулевой -/
lemma Qbar3_nz : (Qbar3 : Ideal (𝓞 K23)) ∈ nonZeroDivisors (Ideal (𝓞 K23)) := by
  rw [Qbar3_eq_Q3bKD]
  exact Q3bKD_nz

/-- ω ≠ 0 в 𝓞 K23 (иначе 0² − 0 + 6 = 0) -/
lemma omega23_int_ne_zero : omega23_int ≠ 0 := by
  intro hz
  have hK0 : (omega23_int : K23) = 0 := congrArg Subtype.val hz
  have hz' := omega23_sq_sub
  rw [← coe_omega23_int] at hz'
  rw [hK0] at hz'
  norm_num at hz'

/-- главный идеал (ω) ненулевой -/
lemma omega_span_nz :
    Ideal.span ({omega23_int} : Set (𝓞 K23)) ∈ nonZeroDivisors (Ideal (𝓞 K23)) := by
  rw [← Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors]
  intro hz
  have hbot : Ideal.span ({omega23_int} : Set (𝓞 K23)) = ⊥ :=
    Ideal.absNorm_eq_zero_iff.mp hz
  exact omega23_int_ne_zero (Ideal.span_singleton_eq_bot.mp hbot)

-- ============================================================================
-- РАЗДЕЛ C2: члены идеалов Q3, Qbar3 (для включений произведений).
-- ============================================================================

lemma three_mem_Q3 : (3 : 𝓞 K23) ∈ Q3 := by
  unfold Q3
  refine (Ideal.mem_span_pair.mpr ?_)
  exact ⟨1, 0, by simp⟩

lemma omega_mem_Q3 : omega23_int ∈ Q3 := by
  unfold Q3
  refine (Ideal.mem_span_pair.mpr ?_)
  exact ⟨0, 1, by simp⟩

lemma three_mem_Qbar3 : (3 : 𝓞 K23) ∈ Qbar3 := by
  unfold Qbar3
  refine (Ideal.mem_span_pair.mpr ?_)
  exact ⟨1, 0, by simp⟩

lemma one_sub_omega_mem_Qbar3 : (1 : 𝓞 K23) - omega23_int ∈ Qbar3 := by
  unfold Qbar3
  refine (Ideal.mem_span_pair.mpr ?_)
  exact ⟨0, 1, by simp⟩

-- ============================================================================
-- РАЗДЕЛ D1: P2 · Q3 = (ω).
-- Математика: (2,ω)·(3,ω): произведения генераторов 6, 2ω, 3ω, ω² — все
-- кратны ω (6 = ω(1−ω)), а ω = 3ω − 2ω ∈ P2·Q3.
-- ============================================================================

/-- 6 ∈ (ω) (так как ω·(1−ω) = 6) -/
lemma six_mem_span_omega : (6 : 𝓞 K23) ∈ Ideal.span ({omega23_int} : Set (𝓞 K23)) := by
  rw [Ideal.mem_span_singleton]
  refine ⟨(1 : 𝓞 K23) - omega23_int, ?_⟩
  rw [omega_mul_one_sub_omega]

/-- y ∈ Q3 → 2y ∈ (ω) (2(c·3 + d·ω) = c·6 + d·2ω) -/
lemma two_mul_Q3_le_span_omega (y : 𝓞 K23) (hy : y ∈ Q3) :
    (2 : 𝓞 K23) * y ∈ Ideal.span ({omega23_int} : Set (𝓞 K23)) := by
  rcases (Ideal.mem_span_pair.mp hy) with ⟨c, d, hyz⟩
  rw [← hyz]
  rw [mul_add]
  refine Ideal.add_mem _ ?_ ?_
  · rw [Ideal.mem_span_singleton]
    rcases (Ideal.mem_span_singleton.mp six_mem_span_omega) with ⟨t6, ht6⟩
    refine ⟨c * t6, ?_⟩
    calc
      (2 : 𝓞 K23) * (c * (3 : 𝓞 K23)) = c * (6 : 𝓞 K23) := by ring
      _ = c * (omega23_int * t6) := by rw [ht6]
      _ = omega23_int * (c * t6) := by ring
  · rw [Ideal.mem_span_singleton]
    refine ⟨d * (2 : 𝓞 K23), ?_⟩
    ring

/-- y ∈ Q3 → ω·y ∈ (ω) -/
lemma omega_mul_Q3_le_span_omega (y : 𝓞 K23) (hy : y ∈ Q3) :
    omega23_int * y ∈ Ideal.span ({omega23_int} : Set (𝓞 K23)) := by
  rcases (Ideal.mem_span_pair.mp hy) with ⟨c, d, hyz⟩
  rw [← hyz]
  rw [mul_add]
  refine Ideal.add_mem _ ?_ ?_
  · rw [Ideal.mem_span_singleton]
    refine ⟨c * (3 : 𝓞 K23), ?_⟩
    ring
  · rw [Ideal.mem_span_singleton]
    refine ⟨d * omega23_int, ?_⟩
    ring

/-- P2·Q3 ⊆ (ω) -/
lemma P2_mul_Q3_le_span_omega :
    P2 * Q3 ≤ Ideal.span ({omega23_int} : Set (𝓞 K23)) := by
  rw [Ideal.mul_le]
  intro x hx y hy
  rcases (Ideal.mem_span_pair.mp hx) with ⟨a, b, hxy⟩
  have h2y := two_mul_Q3_le_span_omega y hy
  have hωy := omega_mul_Q3_le_span_omega y hy
  have h1 : (a * (2 : 𝓞 K23)) * y ∈ Ideal.span ({omega23_int} : Set (𝓞 K23)) := by
    rw [mul_assoc]
    rcases (Ideal.mem_span_singleton.mp h2y) with ⟨t, ht⟩
    rw [ht]
    rw [Ideal.mem_span_singleton]
    exact ⟨a * t, by ring⟩
  have h2 : (b * omega23_int) * y ∈ Ideal.span ({omega23_int} : Set (𝓞 K23)) := by
    rw [mul_assoc]
    rcases (Ideal.mem_span_singleton.mp hωy) with ⟨t, ht⟩
    rw [ht]
    rw [Ideal.mem_span_singleton]
    exact ⟨b * t, by ring⟩
  have hxy' : x * y = (a * (2 : 𝓞 K23)) * y + (b * omega23_int) * y := by
    rw [← hxy]
    ring
  rw [hxy']
  exact Ideal.add_mem _ h1 h2

/-- ω ∈ P2·Q3: ω = ω·3 − 2·ω -/
lemma omega_mem_P2_mul_Q3 : omega23_int ∈ P2 * Q3 := by
  have h1 : omega23_int * (3 : 𝓞 K23) ∈ P2 * Q3 :=
    Ideal.mul_mem_mul omega_mem_P2 three_mem_Q3
  have h2 : (2 : 𝓞 K23) * omega23_int ∈ P2 * Q3 :=
    Ideal.mul_mem_mul two_mem_P2 omega_mem_Q3
  have hsum : omega23_int * (3 : 𝓞 K23) - (2 : 𝓞 K23) * omega23_int = omega23_int := by
    ring
  rw [← hsum]
  exact Ideal.sub_mem _ h1 h2

/-- (ω) ⊆ P2·Q3 -/
lemma span_omega_le_P2_mul_Q3 :
    Ideal.span ({omega23_int} : Set (𝓞 K23)) ≤ P2 * Q3 := by
  rw [Ideal.span_le]
  intro x hx
  have hxω : x = omega23_int := by simpa using hx
  rw [hxω]
  exact omega_mem_P2_mul_Q3

/-- P2 · Q3 = (ω) (равенство идеалов) -/
lemma P2_mul_Q3_eq_omega :
    P2 * Q3 = Ideal.span ({omega23_int} : Set (𝓞 K23)) :=
  le_antisymm P2_mul_Q3_le_span_omega span_omega_le_P2_mul_Q3

-- ============================================================================
-- РАЗДЕЛ D2: Q3 · Qbar3 = (3).
-- ============================================================================

/-- 3 ∈ Q3·Qbar3: 3 = 3(1−ω) + ω·3 -/
lemma three_mem_mul : (3 : 𝓞 K23) ∈ Q3 * Qbar3 := by
  have h1 : (3 : 𝓞 K23) * ((1 : 𝓞 K23) - omega23_int) ∈ Q3 * Qbar3 :=
    Ideal.mul_mem_mul three_mem_Q3 one_sub_omega_mem_Qbar3
  have h2 : omega23_int * (3 : 𝓞 K23) ∈ Q3 * Qbar3 :=
    Ideal.mul_mem_mul omega_mem_Q3 three_mem_Qbar3
  have hsum : (3 : 𝓞 K23) * ((1 : 𝓞 K23) - omega23_int) +
      omega23_int * (3 : 𝓞 K23) = (3 : 𝓞 K23) := by
    ring
  rw [← hsum]
  exact Ideal.add_mem _ h1 h2

/-- (3) ⊆ Q3·Qbar3 -/
lemma span_three_le_mul : Ideal.span ({(3 : 𝓞 K23)} : Set (𝓞 K23)) ≤ Q3 * Qbar3 := by
  rw [Ideal.span_le]
  intro x hx
  have hx3 : x = (3 : 𝓞 K23) := by simpa using hx
  rw [hx3]
  exact three_mem_mul

/-- y ∈ Qbar3 → ω·y ∈ (3): ω(c·3 + d(1−ω)) = c·3ω + d·6, 6 = 3·2 -/
lemma omega_mul_Qbar3_le_span_three (y : 𝓞 K23) (hy : y ∈ Qbar3) :
    omega23_int * y ∈ Ideal.span ({(3 : 𝓞 K23)} : Set (𝓞 K23)) := by
  rcases (Ideal.mem_span_pair.mp hy) with ⟨c, d, hyz⟩
  rw [← hyz]
  rw [mul_add]
  refine Ideal.add_mem _ ?_ ?_
  · rw [Ideal.mem_span_singleton]
    refine ⟨c * omega23_int, ?_⟩
    ring
  · rw [Ideal.mem_span_singleton]
    refine ⟨2 * d, ?_⟩
    calc
      omega23_int * (d * ((1 : 𝓞 K23) - omega23_int))
          = d * (omega23_int * ((1 : 𝓞 K23) - omega23_int)) := by ring
      _ = d * (6 : 𝓞 K23) := by rw [omega_mul_one_sub_omega]
      _ = (3 : 𝓞 K23) * (2 * d) := by ring

/-- Q3·Qbar3 ⊆ (3) -/
lemma Q3_mul_Qbar3_le_span_three :
    Q3 * Qbar3 ≤ Ideal.span ({(3 : 𝓞 K23)} : Set (𝓞 K23)) := by
  rw [Ideal.mul_le]
  intro x hx y hy
  rcases (Ideal.mem_span_pair.mp hx) with ⟨a, b, hxy⟩
  have h1 : (a * (3 : 𝓞 K23)) * y ∈ Ideal.span ({(3 : 𝓞 K23)} : Set (𝓞 K23)) := by
    rw [Ideal.mem_span_singleton]
    exact ⟨a * y, by ring⟩
  have h2 : (b * omega23_int) * y ∈ Ideal.span ({(3 : 𝓞 K23)} : Set (𝓞 K23)) := by
    rw [mul_assoc]
    rcases (Ideal.mem_span_singleton.mp (omega_mul_Qbar3_le_span_three y hy)) with ⟨t, ht⟩
    rw [ht]
    rw [Ideal.mem_span_singleton]
    exact ⟨b * t, by ring⟩
  have hxy' : x * y = (a * (3 : 𝓞 K23)) * y + (b * omega23_int) * y := by
    rw [← hxy]
    ring
  rw [hxy']
  exact Ideal.add_mem _ h1 h2

/-- Q3 · Qbar3 = (3) (равенство идеалов) -/
lemma Q3_mul_Qbar3_eq :
    Q3 * Qbar3 = Ideal.span ({(3 : 𝓞 K23)} : Set (𝓞 K23)) :=
  le_antisymm Q3_mul_Qbar3_le_span_three span_three_le_mul

/-- главный идеал (3) ненулевой -/
lemma three_span_nz :
    (Ideal.span ({(3 : 𝓞 K23)} : Set (𝓞 K23)) : Ideal (𝓞 K23)) ∈
      nonZeroDivisors (Ideal (𝓞 K23)) := by
  rw [← Q3_mul_Qbar3_eq]
  exact mul_mem Q3_nz Qbar3_nz

-- ============================================================================
-- РАЗДЕЛ D3: классы: [P2]·[Q3] = 1, [Q3] = [P2]⁻¹, [Q̄3]·[Q3] = 1,
-- [Q̄3] = [P2] (гипотезы hQ3inv и hQ3b каркаса).
-- ============================================================================

/-- произведение (P2)·(Q3) в моноиде ненулевых идеалов равно (ω) -/
lemma P2_mul_Q3_span_elem :
    (⟨P2, P2_mem_nonZeroDivisors⟩ : (Ideal (𝓞 K23))⁰) * ⟨Q3, Q3_nz⟩ =
      ⟨Ideal.span ({omega23_int} : Set (𝓞 K23)), omega_span_nz⟩ := by
  apply Subtype.ext
  change P2 * Q3 = Ideal.span ({omega23_int} : Set (𝓞 K23))
  exact P2_mul_Q3_eq_omega

/-- [P2]·[Q3] = 1 в группе классов (так как (ω) главный) -/
lemma mk0_P2_mul_Q3 :
    ClassGroup.mk0 ⟨P2, P2_mem_nonZeroDivisors⟩ * ClassGroup.mk0 ⟨Q3, Q3_nz⟩ = 1 := by
  rw [← map_mul]
  rw [P2_mul_Q3_span_elem]
  rw [ClassGroup.mk0_eq_one_iff (hI := omega_span_nz)]
  exact ⟨omega23_int, rfl⟩

/-- гипотеза hQ3inv: [Q3KD] = [P2]⁻¹ -/
lemma mk0_Q3_inv_P2 :
    ClassGroup.mk0 ⟨(Q3KD : Ideal (𝓞 K23)), Q3KD_nz⟩ =
      (ClassGroup.mk0 ⟨P2, P2_mem_nonZeroDivisors⟩)⁻¹ := by
  have hinv : (ClassGroup.mk0 ⟨P2, P2_mem_nonZeroDivisors⟩)⁻¹ =
      ClassGroup.mk0 ⟨Q3, Q3_nz⟩ := by
    exact (inv_eq_iff_mul_eq_one (a := ClassGroup.mk0 ⟨P2, P2_mem_nonZeroDivisors⟩)
      (b := ClassGroup.mk0 ⟨Q3, Q3_nz⟩)).mpr mk0_P2_mul_Q3
  calc
    ClassGroup.mk0 ⟨(Q3KD : Ideal (𝓞 K23)), Q3KD_nz⟩ = ClassGroup.mk0 ⟨Q3, Q3_nz⟩ := by
      apply congrArg ClassGroup.mk0
      apply Subtype.ext
      exact Q3_eq_Q3KD.symm
    _ = (ClassGroup.mk0 ⟨P2, P2_mem_nonZeroDivisors⟩)⁻¹ := hinv.symm

/-- произведение (Q3)·(Qbar3) в моноиде ненулевых идеалов равно (3) -/
lemma Q3_mul_Qbar3_span_elem :
    (⟨Q3, Q3_nz⟩ : (Ideal (𝓞 K23))⁰) * ⟨Qbar3, Qbar3_nz⟩ =
      ⟨Ideal.span ({(3 : 𝓞 K23)} : Set (𝓞 K23)), three_span_nz⟩ := by
  apply Subtype.ext
  change Q3 * Qbar3 = Ideal.span ({(3 : 𝓞 K23)} : Set (𝓞 K23))
  exact Q3_mul_Qbar3_eq

/-- [Q3]·[Qbar3] = 1 в группе классов (так как (3) главный) -/
lemma mk0_Q3_mul_Qbar3 :
    ClassGroup.mk0 ⟨Q3, Q3_nz⟩ * ClassGroup.mk0 ⟨Qbar3, Qbar3_nz⟩ = 1 := by
  rw [← map_mul]
  rw [Q3_mul_Qbar3_span_elem]
  rw [ClassGroup.mk0_eq_one_iff (hI := three_span_nz)]
  exact ⟨(3 : 𝓞 K23), rfl⟩

/-- [Qbar3] = [Q3]⁻¹ -/
lemma mk0_Qbar3_inv_Q3 :
    ClassGroup.mk0 ⟨Qbar3, Qbar3_nz⟩ = (ClassGroup.mk0 ⟨Q3, Q3_nz⟩)⁻¹ := by
  exact ((inv_eq_iff_mul_eq_one (a := ClassGroup.mk0 ⟨Q3, Q3_nz⟩)
    (b := ClassGroup.mk0 ⟨Qbar3, Qbar3_nz⟩)).mpr mk0_Q3_mul_Qbar3).symm

/-- [Q3KD]⁻¹ = [P2] -/
lemma mk0_Q3KD_inv_eq_c2 :
    (ClassGroup.mk0 ⟨(Q3KD : Ideal (𝓞 K23)), Q3KD_nz⟩)⁻¹ =
      ClassGroup.mk0 ⟨P2, P2_mem_nonZeroDivisors⟩ := by
  rw [mk0_Q3_inv_P2]
  exact inv_inv (G := ClassGroup (𝓞 K23))
    (a := (ClassGroup.mk0 ⟨P2, P2_mem_nonZeroDivisors⟩ : ClassGroup (𝓞 K23)))

/-- гипотеза hQ3b (сильная версия): [Q3bKD] = [P2] -/
lemma mk0_Q3b_eq_P2 :
    ClassGroup.mk0 ⟨(Q3bKD : Ideal (𝓞 K23)), Q3bKD_nz⟩ =
      ClassGroup.mk0 ⟨P2, P2_mem_nonZeroDivisors⟩ := by
  calc
    ClassGroup.mk0 ⟨(Q3bKD : Ideal (𝓞 K23)), Q3bKD_nz⟩ = ClassGroup.mk0 ⟨Qbar3, Qbar3_nz⟩ := by
      apply congrArg ClassGroup.mk0
      apply Subtype.ext
      exact Qbar3_eq_Q3bKD.symm
    _ = (ClassGroup.mk0 ⟨Q3, Q3_nz⟩)⁻¹ := mk0_Qbar3_inv_Q3
    _ = (ClassGroup.mk0 ⟨(Q3KD : Ideal (𝓞 K23)), Q3KD_nz⟩)⁻¹ := by
      have hEq : ClassGroup.mk0 ⟨Q3, Q3_nz⟩ =
          ClassGroup.mk0 ⟨(Q3KD : Ideal (𝓞 K23)), Q3KD_nz⟩ := by
        apply congrArg ClassGroup.mk0
        apply Subtype.ext
        exact Q3_eq_Q3KD
      rw [hEq]
    _ = ClassGroup.mk0 ⟨P2, P2_mem_nonZeroDivisors⟩ := mk0_Q3KD_inv_eq_c2

/-- гипотеза hQ3b в точной форме каркаса: [Q3bKD] = [P2] ∨ [Q3bKD] = [P2]⁻¹ -/
lemma mk0_Q3b_in_or_inv :
    ClassGroup.mk0 ⟨(Q3bKD : Ideal (𝓞 K23)), Q3bKD_nz⟩ =
        ClassGroup.mk0 ⟨P2, P2_mem_nonZeroDivisors⟩ ∨
      ClassGroup.mk0 ⟨(Q3bKD : Ideal (𝓞 K23)), Q3bKD_nz⟩ =
        (ClassGroup.mk0 ⟨P2, P2_mem_nonZeroDivisors⟩)⁻¹ := by
  exact Or.inl mk0_Q3b_eq_P2

end WitnessP23
