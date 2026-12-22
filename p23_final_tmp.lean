import WitnessP23
import Mathlib.Tactic

-- ============================================================================
-- p23_final_tmp.lean : финальный каркас теоремы A2 (class number K23 = 3)
-- Часть 1 (приоритет): классификация классов при «слабых» гипотезах малой
-- нормы + сборка с гипотезами перечисления простых идеалов.
-- Всё доказано БЕЗ sorry/axiom.
-- ============================================================================

open scoped Polynomial NumberField Matrix nonZeroDivisors
open Polynomial

noncomputable section

namespace WitnessP23

-- ============================================================================
-- РАЗДЕЛ A: свойства идеалов по их absNorm (без гипотез)
-- ============================================================================

/-- Если absNorm I = 1, то I = ⊤ (факторкольцо имеет 1 элемент). -/
lemma norm_one_eq_top {I : Ideal (𝓞 K23)} (h : Ideal.absNorm I = 1) : I = ⊤ := by
  exact (Ideal.absNorm_eq_one_iff).mp h

/-- Идеал с простой нормой q прост. -/
lemma isPrime_of_absNorm_eq {I : Ideal (𝓞 K23)} {q : ℕ} (hq : Nat.Prime q)
    (h : Ideal.absNorm I = q) : I.IsPrime := by
  rw [← Nat.irreducible_iff_nat_prime q] at hq
  exact Ideal.isPrime_of_irreducible_absNorm (by simpa [h] using hq)

/-- Идеал с простой нормой q лежит над (q). -/
lemma liesOver_of_absNorm_prime {I : Ideal (𝓞 K23)} {q : ℕ} (hq : Nat.Prime q)
    (h : Ideal.absNorm I = q) : I.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := by
  refine ⟨?_⟩
  rw [Ideal.under_def]
  have h' : Ideal.span ({(q : ℤ)} : Set ℤ) = Ideal.comap (algebraMap ℤ (𝓞 K23)) I := by
    have hsa := Ideal.span_singleton_absNorm (I := I) (by rwa [h] : Nat.Prime (Ideal.absNorm I))
    simpa [h] using hsa
  exact h'

/-- Идеал нормы q (q простое) принадлежит множеству простых идеалов над (q). -/
lemma mem_primesOver_of_absNorm_prime {I : Ideal (𝓞 K23)} {q : ℕ} (hq : Nat.Prime q)
    (h : Ideal.absNorm I = q) : I ∈ (Ideal.span ({(q : ℤ)} : Set ℤ)).primesOver (𝓞 K23) := by
  exact ⟨isPrime_of_absNorm_eq hq h, liesOver_of_absNorm_prime hq h⟩

/-- Класс идеала нормы 1 тривиален. -/
lemma mk0_eq_one_of_absNorm_eq_one (I : (Ideal (𝓞 K23))⁰)
    (h : Ideal.absNorm (I : Ideal (𝓞 K23)) = 1) : ClassGroup.mk0 I = 1 := by
  rw [ClassGroup.mk0_eq_one_iff (hI := I.2)]
  refine ⟨(1 : 𝓞 K23), ?_⟩
  rw [norm_one_eq_top h]
  simp

-- ============================================================================
-- РАЗДЕЛ B: ненулевые идеалы Q3KD/Q3bKD (норма 3) и классы-сокращения
-- ============================================================================

/-- Q3KD ненулевой как элемент моноида ненулевых идеалов -/
lemma Q3KD_mem_nonZeroDivisors :
    (Q3KD : Ideal (𝓞 K23)) ∈ nonZeroDivisors (Ideal (𝓞 K23)) := by
  rw [← Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors]
  rw [Q3KD_norm]
  norm_num

/-- Q3bKD ненулевой как элемент моноида ненулевых идеалов -/
lemma Q3bKD_mem_nonZeroDivisors :
    (Q3bKD : Ideal (𝓞 K23)) ∈ nonZeroDivisors (Ideal (𝓞 K23)) := by
  rw [← Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors]
  rw [Q3bKD_norm]
  norm_num

/-- Класс [P2] -/
abbrev c2 : ClassGroup (𝓞 K23) := ClassGroup.mk0 ⟨P2, P2_mem_nonZeroDivisors⟩

/-- Класс [P̄2] -/
abbrev cbar2 : ClassGroup (𝓞 K23) := ClassGroup.mk0 ⟨Pbar2, Pbar2_mem_nonZeroDivisors⟩

/-- Класс [Q3KD] -/
abbrev cQ3 : ClassGroup (𝓞 K23) := ClassGroup.mk0 ⟨Q3KD, Q3KD_mem_nonZeroDivisors⟩

/-- Класс [Q3bKD] -/
abbrev cQ3b : ClassGroup (𝓞 K23) := ClassGroup.mk0 ⟨Q3bKD, Q3bKD_mem_nonZeroDivisors⟩

/-- [P2]⁻¹ = [P̄2], так как [P2]·[P̄2] = 1 -/
lemma mk0_P2_inv_eq_mk0_Pbar2 : c2⁻¹ = cbar2 := by
  exact (inv_eq_iff_mul_eq_one (a := c2) (b := cbar2)).mpr mk0_P2_mul_Pbar2

/-- [P̄2] = [P2]⁻¹ -/
lemma mk0_Pbar2_eq_inv : cbar2 = c2⁻¹ := mk0_P2_inv_eq_mk0_Pbar2.symm

-- ============================================================================
-- РАЗДЕЛ C: классификация классов (каркас при гипотезах малой нормы)
-- ============================================================================

/-- Всякий класс равен 1, [P2] или [P2]⁻¹ — при гипотезах h2/h3/hQ3inv/hQ3b/hM.
    h2 : перечисление простых над (2); h3 : перечисление простых над (3);
    hQ3inv : [Q3KD] = [P2]⁻¹; hQ3b : [Q3bKD] ∈ {[P2], [P2]⁻¹};
    hM : каждый класс имеет представитель нормы < 4. -/
lemma class_eq_one_or_mk0P2_or_inv
    (h2 : ∀ I : Ideal (𝓞 K23),
      I ∈ (Ideal.span ({(2 : ℤ)} : Set ℤ)).primesOver (𝓞 K23) → I = P2 ∨ I = Pbar2)
    (h3 : ∀ J : Ideal (𝓞 K23),
      J ∈ (Ideal.span ({(3 : ℤ)} : Set ℤ)).primesOver (𝓞 K23) →
        J = (Q3KD : Ideal (𝓞 K23)) ∨ J = (Q3bKD : Ideal (𝓞 K23)))
    (hQ3inv : cQ3 = c2⁻¹)
    (hQ3b : cQ3b = c2 ∨ cQ3b = c2⁻¹)
    (hM : ∀ C : ClassGroup (𝓞 K23), ∃ I : (Ideal (𝓞 K23))⁰,
      ClassGroup.mk0 I = C ∧ Ideal.absNorm (I : Ideal (𝓞 K23)) < 4)
    (C : ClassGroup (𝓞 K23)) : C = 1 ∨ C = c2 ∨ C = c2⁻¹ := by
  rcases hM C with ⟨I, hCeq, hCnorm⟩
  let n : ℕ := Ideal.absNorm (I : Ideal (𝓞 K23))
  have hnlt : n < 4 := hCnorm
  have hn0 : n ≠ 0 := by
    exact (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors).mpr I.2
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
    omega
  rcases hcases with h0 | h1 | h2c | h3c
  · exfalso
    exact hn0 h0
  · left
    rw [← hCeq]
    exact mk0_eq_one_of_absNorm_eq_one I (by simpa [n] using h1)
  · -- absNorm I = 2: I простое над (2): по h2 идеал равен P2 или Pbar2
    have hIover : (I : Ideal (𝓞 K23)) ∈ (Ideal.span ({(2 : ℤ)} : Set ℤ)).primesOver (𝓞 K23) := by
      exact mem_primesOver_of_absNorm_prime (q := 2) (by norm_num : Nat.Prime 2) (by simpa [n] using h2c)
    rcases h2 (I : Ideal (𝓞 K23)) hIover with hIP2 | hIPbar2
    · right; left
      rw [← hCeq]
      have hIeq : I = ⟨P2, P2_mem_nonZeroDivisors⟩ := by
        apply Subtype.ext
        simpa using hIP2
      rw [hIeq]
    · right; right
      rw [← hCeq]
      have hIeq : I = ⟨Pbar2, Pbar2_mem_nonZeroDivisors⟩ := by
        apply Subtype.ext
        simpa using hIPbar2
      rw [hIeq]
      exact mk0_Pbar2_eq_inv
  · -- absNorm I = 3: I простое над (3): по h3 идеал равен Q3KD или Q3bKD
    have hIover : (I : Ideal (𝓞 K23)) ∈ (Ideal.span ({(3 : ℤ)} : Set ℤ)).primesOver (𝓞 K23) := by
      exact mem_primesOver_of_absNorm_prime (q := 3) (by norm_num : Nat.Prime 3) (by simpa [n] using h3c)
    rcases h3 (I : Ideal (𝓞 K23)) hIover with hIQ3 | hIQ3b
    · -- I = Q3KD, его класс равен c2⁻¹
      right; right
      rw [← hCeq]
      have hIeq : I = ⟨(Q3KD : Ideal (𝓞 K23)), Q3KD_mem_nonZeroDivisors⟩ := by
        apply Subtype.ext
        simpa using hIQ3
      rw [hIeq]
      exact hQ3inv
    · -- I = Q3bKD: по hQ3b его класс равен c2 или c2⁻¹
      rcases hQ3b with hb | hbinv
      · right; left
        rw [← hCeq]
        have hIeq : I = ⟨(Q3bKD : Ideal (𝓞 K23)), Q3bKD_mem_nonZeroDivisors⟩ := by
          apply Subtype.ext
          simpa using hIQ3b
        rw [hIeq]
        exact hb
      · right; right
        rw [← hCeq]
        have hIeq : I = ⟨(Q3bKD : Ideal (𝓞 K23)), Q3bKD_mem_nonZeroDivisors⟩ := by
          apply Subtype.ext
          simpa using hIQ3b
        rw [hIeq]
        exact hbinv

/-- Класс идеала нормы 2: при гипотезе перечисления h2 класс равен [P2] или [P2]⁻¹. -/
lemma class_of_ideal_norm_two
    (h2 : ∀ I : Ideal (𝓞 K23),
      I ∈ (Ideal.span ({(2 : ℤ)} : Set ℤ)).primesOver (𝓞 K23) → I = P2 ∨ I = Pbar2)
    {I : (Ideal (𝓞 K23))⁰} (hI2 : Ideal.absNorm (I : Ideal (𝓞 K23)) = 2) :
    ClassGroup.mk0 I = c2 ∨ ClassGroup.mk0 I = c2⁻¹ := by
  have hmem : (I : Ideal (𝓞 K23)) ∈ (Ideal.span ({(2 : ℤ)} : Set ℤ)).primesOver (𝓞 K23) := by
    exact mem_primesOver_of_absNorm_prime (q := 2) (by norm_num : Nat.Prime 2) hI2
  rcases h2 (I : Ideal (𝓞 K23)) hmem with hIP2 | hIPbar2
  · left
    apply congrArg (ClassGroup.mk0)
    apply Subtype.ext
    simpa using hIP2
  · right
    calc
      ClassGroup.mk0 I = ClassGroup.mk0 ⟨Pbar2, Pbar2_mem_nonZeroDivisors⟩ := by
        apply congrArg (ClassGroup.mk0)
        apply Subtype.ext
        simpa using hIPbar2
      _ = c2⁻¹ := mk0_P2_inv_eq_mk0_Pbar2.symm

/-- Класс идеала нормы 3: при гипотезах h3, hQ3inv, hQ3b класс равен [P2] или [P2]⁻¹. -/
lemma class_of_ideal_norm_three
    (h3 : ∀ J : Ideal (𝓞 K23),
      J ∈ (Ideal.span ({(3 : ℤ)} : Set ℤ)).primesOver (𝓞 K23) →
        J = (Q3KD : Ideal (𝓞 K23)) ∨ J = (Q3bKD : Ideal (𝓞 K23)))
    (hQ3inv : cQ3 = c2⁻¹)
    (hQ3b : cQ3b = c2 ∨ cQ3b = c2⁻¹)
    {I : (Ideal (𝓞 K23))⁰} (hI3 : Ideal.absNorm (I : Ideal (𝓞 K23)) = 3) :
    ClassGroup.mk0 I = c2 ∨ ClassGroup.mk0 I = c2⁻¹ := by
  have hmem : (I : Ideal (𝓞 K23)) ∈ (Ideal.span ({(3 : ℤ)} : Set ℤ)).primesOver (𝓞 K23) := by
    exact mem_primesOver_of_absNorm_prime (q := 3) (by norm_num : Nat.Prime 3) hI3
  rcases h3 (I : Ideal (𝓞 K23)) hmem with hIQ3 | hIQ3b
  · right
    calc
      ClassGroup.mk0 I = cQ3 := by
        apply congrArg (ClassGroup.mk0)
        apply Subtype.ext
        simpa using hIQ3
      _ = c2⁻¹ := hQ3inv
  · rcases hQ3b with hb | hbinv
    · left
      calc
        ClassGroup.mk0 I = cQ3b := by
          apply congrArg (ClassGroup.mk0)
          apply Subtype.ext
          simpa using hIQ3b
        _ = c2 := hb
    · right
      calc
        ClassGroup.mk0 I = cQ3b := by
          apply congrArg (ClassGroup.mk0)
          apply Subtype.ext
          simpa using hIQ3b
        _ = c2⁻¹ := hbinv

/-- Число классов ≤ 3 при гипотезах перечисления h2, h3 и малой нормы hM. -/
lemma card_le_three_of_primes
    (h2 : ∀ I : Ideal (𝓞 K23),
      I ∈ (Ideal.span ({(2 : ℤ)} : Set ℤ)).primesOver (𝓞 K23) → I = P2 ∨ I = Pbar2)
    (h3 : ∀ J : Ideal (𝓞 K23),
      J ∈ (Ideal.span ({(3 : ℤ)} : Set ℤ)).primesOver (𝓞 K23) →
        J = (Q3KD : Ideal (𝓞 K23)) ∨ J = (Q3bKD : Ideal (𝓞 K23)))
    (hQ3inv : cQ3 = c2⁻¹)
    (hQ3b : cQ3b = c2 ∨ cQ3b = c2⁻¹)
    (hM : ∀ C : ClassGroup (𝓞 K23), ∃ I : (Ideal (𝓞 K23))⁰,
      ClassGroup.mk0 I = C ∧ Ideal.absNorm (I : Ideal (𝓞 K23)) < 4) :
    Fintype.card (ClassGroup (𝓞 K23)) ≤ 3 := by
  let f : Fin 3 → ClassGroup (𝓞 K23) :=
    fun i => if i = 0 then (1 : ClassGroup (𝓞 K23)) else if i = 1 then c2 else c2⁻¹
  have hsurj : Function.Surjective f := by
    intro C
    rcases class_eq_one_or_mk0P2_or_inv h2 h3 hQ3inv hQ3b hM C with hC1 | hC2 | hCinv
    · refine ⟨0, ?_⟩
      simp [f, hC1]
    · refine ⟨1, ?_⟩
      simp [f, hC2]
    · refine ⟨2, ?_⟩
      simp [f, hCinv]
  simpa using (Fintype.card_le_of_surjective f hsurj)

-- ============================================================================
-- РАЗДЕЛ D: финальная теорема (каркас; hP2cube — гипотеза «[P2]³ = 1»)
-- ============================================================================

/-- classNumber K23 = 3 при гипотезах:
    h2, h3 — перечисления простых идеалов над 2 и 3;
    hQ3inv, hQ3b — классы идеалов над 3 лежат в {1, [P2], [P2]⁻¹};
    hM — слабая гипотеза Минковского (представитель нормы < 4);
    hP2cube — [P2]³ = 1 (порядок [P2] равен 3). -/
lemma classNumber_eq_three_of_hypotheses
    (h2 : ∀ I : Ideal (𝓞 K23),
      I ∈ (Ideal.span ({(2 : ℤ)} : Set ℤ)).primesOver (𝓞 K23) → I = P2 ∨ I = Pbar2)
    (h3 : ∀ J : Ideal (𝓞 K23),
      J ∈ (Ideal.span ({(3 : ℤ)} : Set ℤ)).primesOver (𝓞 K23) →
        J = (Q3KD : Ideal (𝓞 K23)) ∨ J = (Q3bKD : Ideal (𝓞 K23)))
    (hQ3inv : cQ3 = c2⁻¹)
    (hQ3b : cQ3b = c2 ∨ cQ3b = c2⁻¹)
    (hM : ∀ C : ClassGroup (𝓞 K23), ∃ I : (Ideal (𝓞 K23))⁰,
      ClassGroup.mk0 I = C ∧ Ideal.absNorm (I : Ideal (𝓞 K23)) < 4)
    (hP2cube : c2 ^ 3 = 1) : NumberField.classNumber K23 = 3 := by
  have hle3 : Fintype.card (ClassGroup (𝓞 K23)) ≤ 3 :=
    card_le_three_of_primes h2 h3 hQ3inv hQ3b hM
  have hord : orderOf c2 = 3 := by
    exact @orderOf_eq_prime (ClassGroup (𝓞 K23)) _ c2 3 ⟨by norm_num⟩ hP2cube mk0_P2_ne_one
  have hdvd : 3 ∣ Fintype.card (ClassGroup (𝓞 K23)) := by
    have hd : orderOf c2 ∣ Fintype.card (ClassGroup (𝓞 K23)) :=
      (orderOf_dvd_iff_pow_eq_one).mpr pow_card_eq_one
    rwa [hord] at hd
  have hge3 : 3 ≤ Fintype.card (ClassGroup (𝓞 K23)) := by
    exact Nat.le_of_dvd Fintype.card_pos hdvd
  have hcard : Fintype.card (ClassGroup (𝓞 K23)) = 3 := le_antisymm hle3 hge3
  unfold NumberField.classNumber
  exact hcard



-- ============================================================================
-- РАЗДЕЛ E (ЧАСТЬ 2, независимая): конкретная «малая норма» из Минковского.
-- Минковский-граница M K23 уже посчитана в witness_p23: M23 < 4, M23 > 0.
-- Здесь: связываем mathlib-лемму exists_ideal_in_class_of_norm_le с M23.
-- ============================================================================

/-- mathlib-выражение границы Минковского для K23 совпадает с M23. -/
lemma minkowski_bound_K23_eq_M23 :
    (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K23 *
        (((Module.finrank ℚ K23).factorial : ℝ) /
            (Module.finrank ℚ K23 : ℝ) ^ Module.finrank ℚ K23 *
          Real.sqrt |(NumberField.discr K23 : ℝ)|) = M23 := by
  rfl

/-- mathlib-граница Минковского для K23 меньше 4. -/
lemma minkowski_bound_K23_lt_four :
    (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K23 *
        (((Module.finrank ℚ K23).factorial : ℝ) /
            (Module.finrank ℚ K23 : ℝ) ^ Module.finrank ℚ K23 *
          Real.sqrt |(NumberField.discr K23 : ℝ)|) < 4 := by
  change M23 < 4
  exact M23_lt_four

/-- Каждый класс содержит идеал нормы < 4 (следствие Минковского: M K23 < 4).
    Это доказывает гипотезу hM без дополнительных предположений. -/
lemma exists_ideal_in_class_of_absNorm_lt_four (C : ClassGroup (𝓞 K23)) :
    ∃ I : (Ideal (𝓞 K23))⁰,
      ClassGroup.mk0 I = C ∧ Ideal.absNorm (I : Ideal (𝓞 K23)) < 4 := by
  rcases NumberField.exists_ideal_in_class_of_norm_le (K := K23) C with ⟨I, hI, hle⟩
  refine ⟨I, hI, ?_⟩
  have hlt : (Ideal.absNorm (I : Ideal (𝓞 K23)) : ℝ) < (4 : ℝ) := by
    exact lt_of_le_of_lt hle minkowski_bound_K23_lt_four
  exact (Nat.cast_lt.mp hlt)


/-- classNumber K23 = 3 без гипотезы Минковского (она доказана в разделе E):
    остаются только гипотезы перечисления h2, h3, классы Q3-идеалов и [P2]³ = 1. -/
lemma classNumber_eq_three_of_primes
    (h2 : ∀ I : Ideal (𝓞 K23),
      I ∈ (Ideal.span ({(2 : ℤ)} : Set ℤ)).primesOver (𝓞 K23) → I = P2 ∨ I = Pbar2)
    (h3 : ∀ J : Ideal (𝓞 K23),
      J ∈ (Ideal.span ({(3 : ℤ)} : Set ℤ)).primesOver (𝓞 K23) →
        J = (Q3KD : Ideal (𝓞 K23)) ∨ J = (Q3bKD : Ideal (𝓞 K23)))
    (hQ3inv : cQ3 = c2⁻¹)
    (hQ3b : cQ3b = c2 ∨ cQ3b = c2⁻¹)
    (hP2cube : c2 ^ 3 = 1) : NumberField.classNumber K23 = 3 :=
  classNumber_eq_three_of_hypotheses h2 h3 hQ3inv hQ3b
    exists_ideal_in_class_of_absNorm_lt_four hP2cube

end WitnessP23
