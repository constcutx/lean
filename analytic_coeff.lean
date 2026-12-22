import analytic_factor
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Tactic

/-!
# analytic_coeff.lean — блок W-D1/W-D2 для K11: ЛОКАЛЬНЫЕ КОЭФФИЦИЕНТНЫЕ ФАКТЫ
(namespace `AnalyticCoeff`)

Доказывает БЕЗУСЛОВНО (0 sorry/axiom/admit/unsafe) локальные значения
a_q(K11) = #{целые идеалы 𝓞 K11 нормы q} для q = 2, 3, 5, 7, 11:

  a_2 = 0 (инертно: χ₁₁(2) = −1), a_3 = 2 (расщепляется: χ = 1),
  a_5 = 2 (расщепляется), a_7 = 0 (инертно), a_11 = 1 (разветвлено: χ = 0),

через классификацию простых идеалов над (q) в 𝓞 K11 (Kummer–Dedekind:
`NumberField.Ideal.primesOverSpanEquivMonicFactorsMod` применённый к
θ = omega11_int, minpoly ℤ θ = X²−X+3, exponent θ = 1):

  mod 2:  X²−X+3 = X²+X+1 неприводим → один простой над (2), инерция 2;
  mod 3:  X·(X−1)                  → два простых над (3), инерция 1;
  mod 5:  (X−2)(X−4)               → два простых над (5), инерция 1;
  mod 7:  X²−X+3 неприводим        → один простой над (7), инерция 2;
  mod 11: (X−6)²                   → один простой над (11), инерция 1.

Инструменты подсчёта: идеал I с absNorm I = q (q простое) автоматически
простой (absNorm прост ⟹ I прост: `Ideal.isPrime_of_irreducible_absNorm`)
и лежит над (q) (`Ideal.span_singleton_absNorm`: (q) = I.comap ...), так что
{идеалы нормы q} ≅ {простые над (q) инерции 1}. Классификация (перечисление
простых над (q)) + нормы (inertiaDeg = natDegree фактора, `Ideal.pow_inertiaDeg`)
дают мощности: 0, 2, 2, 0, 1.

## Открытые цели (передаются дальше)

Полное коэффициентное тождество `AnalyticFactor.coeffIdentityK11`
(a_n(K11) = Σ_{d|n} χ₁₁(d) для всех n ≠ 0) требует ещё:
  (1) мультипликативность числа идеалов нормы n по взаимно простым множителям
      (разложение идеалов нормы mn на части норм m и n; в mathlib готовых лемм
      нет — см. §коэффициенты ниже);
  (2) формулы a_{q^k} = 1+χ(q)+…+χ(q)^k для простых степеней
      (в analytic_factor: `AnalyticFactor.localPowerCoeffGoal_K11`;
      свёрнуто сюда из локальных a_q значений для k = 1).
Сборка ζ_K11 = ζ·L(χ₁₁) из coeffIdentityK11 уже готова в analytic_factor:
`AnalyticFactor.zetaK11_eq_riemannZeta_mul_LFunction_of_coeff` и
`AnalyticFactor.zetaFactorGoal_K11_of_coeff`.
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

noncomputable section

open scoped BigOperators Polynomial NumberField
open Polynomial
open AnalyticGround AnalyticFactor

namespace AnalyticCoeff

-- =====================================================================
-- §0. KD-инфраструктура для K11: minpoly ℤ omega11_int = pZ11, exponent = 1
-- =====================================================================

/-- pZ11 = X²−X+3 : минимальный многочлен omega11_int над ℤ -/
abbrev pZ11 : ℤ[X] := X ^ 2 - X + (3 : ℤ[X])

lemma pZ11_natDegree : pZ11.natDegree = 2 := by
  unfold pZ11
  have hdegX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℤ)))
  have hdeglin : (-X + (3 : ℤ[X])).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (3 : ℤ[X]))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [show X ^ 2 - X + (3 : ℤ[X]) = X ^ 2 + (-X + (3 : ℤ[X])) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (3 : ℤ[X]))]
  · exact hdegX2
  · omega

lemma pZ11_monic : pZ11.Monic := by
  unfold Monic leadingCoeff
  rw [pZ11_natDegree]
  norm_num [pZ11, coeff_X_pow, coeff_X, coeff_C]

/-- aeval ω11 f11 = 0 в K11 (f11 — минимальный многочлен omega11 над ℚ) -/
lemma aeval_omega11_f11 : aeval omega11 f11 = 0 := by
  change (X ^ 2 - X + (3 : ℚ[X])).eval₂ (algebraMap ℚ K11) omega11 = 0
  rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_X]
  have h3 : (3 : ℚ[X]).eval₂ (algebraMap ℚ K11) omega11 = (3 : K11) := by
    simpa using (Polynomial.eval₂_natCast (R := ℚ) (S := K11)
      (f := (algebraMap ℚ K11 : ℚ →+* K11)) (x := omega11) (n := 3))
  rw [h3]
  exact omega11_sq_sub

/-- minpoly ℚ ω11 = f11 -/
lemma minpolyQ_omega11 : minpoly ℚ (omega11 : K11) = f11 := by
  exact (minpoly.eq_of_irreducible_of_monic (A := ℚ) (B := K11) (x := omega11) (p := f11)
    f11_irreducible aeval_omega11_f11 f11_monic).symm

/-- aeval θ pZ11 = 0 в кольце целых -/
lemma aeval_theta_pZ11 : Polynomial.aeval (omega11_int : 𝓞 K11) pZ11 = 0 := by
  have hsub : (omega11_int : 𝓞 K11) ^ 2 - omega11_int + (3 : 𝓞 K11) = 0 := by
    apply Subtype.ext
    norm_cast
    exact omega11_sq_sub
  simpa [pZ11, Polynomial.aeval_def] using hsub

/-- θ = omega11_int цел над ℤ -/
lemma isIntegral_theta11 : IsIntegral ℤ (omega11_int : 𝓞 K11) := by
  exact ⟨pZ11, pZ11_monic, aeval_theta_pZ11⟩

/-- minpoly ℤ omega11_int = pZ11 (целозамкнутость ℤ: minpoly ℚ = map minpoly ℤ) -/
lemma minpolyZ_omega11 : minpoly ℤ (omega11_int : 𝓞 K11) = pZ11 := by
  have hfl := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) (S := 𝓞 K11) ℚ K11
    (s := omega11_int) isIntegral_theta11
  have hmap : (minpoly ℤ (omega11_int : 𝓞 K11)).map (algebraMap ℤ ℚ) = f11 := by
    simpa [minpolyQ_omega11] using hfl.symm
  have hpZmap : pZ11.map (algebraMap ℤ ℚ) = f11 := by
    simp [pZ11, f11]
  have hmapeq : (minpoly ℤ (omega11_int : 𝓞 K11)).map (algebraMap ℤ ℚ) =
      pZ11.map (algebraMap ℤ ℚ) := by
    calc
      (minpoly ℤ (omega11_int : 𝓞 K11)).map (algebraMap ℤ ℚ) = f11 := hmap
      _ = pZ11.map (algebraMap ℤ ℚ) := hpZmap.symm
  exact (Polynomial.map_injective (algebraMap ℤ ℚ) (by
    intro a b hab
    exact Rat.intCast_injective (by simpa [algebraMap_int_eq] using hab)) hmapeq)

/-- каст ℤ → ℚ инъективен как кольцо -/
lemma alg_rat_int11 (z : ℤ) : algebraMap ℚ K11 (z : ℚ) = (z : K11) := by
  have hT : (algebraMap ℚ K11).comp (algebraMap ℤ ℚ) = algebraMap ℤ K11 := by
    apply RingHom.ext_int
  simpa using congrFun hT z

/-- ((k : 𝓞 K11) : K11) = (k : K11) -/
lemma coe_intCast_ringOfIntegers11 (k : ℤ) : ((k : 𝓞 K11) : K11) = (k : K11) := by
  rfl

/-- int_elem k = (k : 𝓞 K11) -/
lemma int_elem_eq_intCast11 (k : ℤ) : int_elem k = (k : 𝓞 K11) := by
  apply Subtype.ext
  change algebraMap ℚ K11 (k : ℚ) = ((k : 𝓞 K11) : K11)
  rw [coe_intCast_ringOfIntegers11]
  exact alg_rat_int11 k

/-- представление целого в 𝓞-терминах: x0 = int_elem a + int_elem b · omega11_int -/
lemma integral_basis11_internal (x0 : 𝓞 K11) : ∃ a b : ℤ,
    x0 = int_elem a + int_elem b * omega11_int := by
  rcases integral_basis11 x0 with ⟨a, b, hx⟩
  refine ⟨a, b, ?_⟩
  apply Subtype.ext
  change (x0 : K11) = (int_elem a : K11) + (int_elem b : K11) * omega11
  rw [hx]
  simp

/-- ℤ[omega11_int] = ⊤ -/
lemma adjoinZ_top_theta11 : Algebra.adjoin ℤ ({omega11_int} : Set (𝓞 K11)) = ⊤ := by
  apply Algebra.eq_top_iff.2
  intro x0
  rcases integral_basis11_internal x0 with ⟨a, b, hx⟩
  let S : Subalgebra ℤ (𝓞 K11) := Algebra.adjoin ℤ ({omega11_int} : Set (𝓞 K11))
  have hSt : omega11_int ∈ S := by
    exact Algebra.self_mem_adjoin_singleton (R := ℤ) (x := omega11_int)
  have hScalar (k : ℤ) : (k : 𝓞 K11) ∈ S := by
    simpa using (S.algebraMap_mem k)
  rw [hx, int_elem_eq_intCast11 a, int_elem_eq_intCast11 b]
  exact S.add_mem (hScalar a) (S.mul_mem (hScalar b) hSt)

/-- exponent ω11 = 1 -/
lemma exponent_omega11_one : RingOfIntegers.exponent (omega11_int : 𝓞 K11) = 1 := by
  exact (RingOfIntegers.exponent_eq_one_iff (θ := omega11_int)).mpr adjoinZ_top_theta11

lemma hp2 : ¬ (2 : ℕ) ∣ RingOfIntegers.exponent (omega11_int : 𝓞 K11) := by
  rw [exponent_omega11_one]
  norm_num

lemma hp3 : ¬ (3 : ℕ) ∣ RingOfIntegers.exponent (omega11_int : 𝓞 K11) := by
  rw [exponent_omega11_one]
  norm_num

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

lemma hp5 : ¬ (5 : ℕ) ∣ RingOfIntegers.exponent (omega11_int : 𝓞 K11) := by
  rw [exponent_omega11_one]
  norm_num

lemma hp7 : ¬ (7 : ℕ) ∣ RingOfIntegers.exponent (omega11_int : 𝓞 K11) := by
  rw [exponent_omega11_one]
  norm_num

lemma hp11 : ¬ (11 : ℕ) ∣ RingOfIntegers.exponent (omega11_int : 𝓞 K11) := by
  rw [exponent_omega11_one]
  norm_num

-- =====================================================================
-- §0b. Общие вспомогательные леммы (подсчёт, классификация факторов)
-- =====================================================================

/-- идеал нормы q (q простое) прост: absNorm q = простое ⟹ I прост
(`Ideal.isPrime_of_irreducible_absNorm`; Irreducible ↔ Nat.Prime на ℕ). -/
lemma isPrime_of_absNorm_prime (I : Ideal (𝓞 K11)) {q : ℕ} (hq : q.Prime)
    (hI : Ideal.absNorm I = q) : I.IsPrime := by
  refine Ideal.isPrime_of_irreducible_absNorm (I := I) ?_
  rw [hI]
  exact hq

/-- идеал нормы q (q простое) лежит над (q): span {(q : ℤ)} = I.comap ...
(`Ideal.span_singleton_absNorm`). -/
lemma mem_primesOver_of_absNorm_prime (I : Ideal (𝓞 K11)) {q : ℕ} (hq : q.Prime)
    (hI : Ideal.absNorm I = q) :
    I ∈ (Ideal.span ({(q : ℤ)} : Set ℤ)).primesOver (𝓞 K11) := by
  refine ⟨isPrime_of_absNorm_prime I hq hI, ?_⟩
  have hqprime : (Ideal.absNorm I).Prime := by rwa [hI]
  have hspan : Ideal.span ({(Ideal.absNorm I : ℤ)} : Set ℤ) = I.comap (algebraMap ℤ (𝓞 K11)) :=
    Ideal.span_singleton_absNorm hqprime
  refine ⟨?_⟩
  change Ideal.span ({(q : ℤ)} : Set ℤ) = I.comap (algebraMap ℤ (𝓞 K11))
  simpa [hI] using hspan

/-- Nat.card α = 2, если α имеет ровно два различных элемента, покрывающих всё. -/
lemma card_two_of_pair {α : Type*} {x y : α} (hxy : x ≠ y) (hcover : ∀ z : α, z = x ∨ z = y) :
    Nat.card α = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨x, y, hxy, ?_⟩
  ext z
  simp [hcover z]

/-- Nat.card α = 1, если α имеет единственный элемент. -/
lemma card_one_of_unique {α : Type*} {x : α} (hcover : ∀ y : α, y = x) :
    Nat.card α = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  exact ⟨x, hcover⟩

/-- Nat.card пустого типа = 0. -/
lemma natCard_eq_zero_of_isEmpty {α : Type*} (h : IsEmpty α) : Nat.card α = 0 := by
  letI : Fintype α := ⟨∅, by intro a; exact False.elim (h.false a)⟩
  rw [Nat.card_eq_fintype_card]
  rfl

/-- произведение линейных факторов: (X−Ca)(X−Cb) = X² − C(a+b)X + C(ab). -/
lemma mul_X_sub_C_X_sub_C {F : Type*} [Field F] (a b : F) :
    (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) := by
  rw [Polynomial.C_add, Polynomial.C_mul]
  ring

/-- map pZ11 : ℤ[X] → (ZMod q)[X] — буквальный перенос коэффициентов. -/
lemma pZ11_map {q : ℕ} :
    map (Int.castRingHom (ZMod q)) (X ^ 2 - X + (3 : ℤ[X])) =
      (X ^ 2 - X + (3 : (ZMod q)[X])) := by
  simp

/-- классификация: Q ∈ normalizedFactors (A·B), A, B неприводимы монические → Q = A ∨ Q = B. -/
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

/-- классификация: Q ∈ normalizedFactors A, A неприводим монический → Q = A. -/
private lemma monic_irred_eq_of_mem_normalizedFactors {F : Type} [Field F] [DecidableEq F]
    {A Q : F[X]} (hQm : Q ∈ (UniqueFactorizationMonoid.normalizedFactors A).toFinset)
    (hA : Irreducible A) (hAm : A.Monic) : Q = A := by
  have hQms : Q ∈ UniqueFactorizationMonoid.normalizedFactors A :=
    Multiset.mem_toFinset.mp hQm
  have hfac := (Polynomial.mem_normalizedFactors_iff (R := F) hA.ne_zero).mp hQms
  rcases hfac with ⟨hQirr, hQmon, hQdvd⟩
  exact Polynomial.eq_of_monic_of_associated hQmon hAm
    (associated_of_dvd_dvd hQdvd (hQirr.dvd_symm hA hQdvd))

-- =====================================================================
-- §1. q = 2: X²−X+3 mod 2 = X²+X+1 неприводим → один простой над (2),
-- инерция 2 → НЕТ идеалов нормы 2: a_2 = 0.
-- =====================================================================

/-- q2irr = X²+X+1 ∈ (ZMod 2)[X] -/
abbrev q2irr : (ZMod 2)[X] := X ^ 2 + X + C (1 : ZMod 2)

lemma q2irr_natDegree : (q2irr : (ZMod 2)[X]).natDegree = 2 := by
  rw [show q2irr = X ^ 2 + (X + C (1 : ZMod 2)) by
    unfold q2irr
    ring]
  have hdegX2 : (X ^ 2 : (ZMod 2)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod 2)))
  have hdeglin : (X + C (1 : ZMod 2)).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C (1 : ZMod 2))]
    · simp
    · simp
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := X + C (1 : ZMod 2))]
  · exact hdegX2
  · rw [hdeglin]
    norm_num

/-- q2irr не имеет корней в F₂ -/
lemma q2irr_no_root (x : ZMod 2) : q2irr.eval x ≠ 0 := by
  have hx : x = (x.val : ZMod 2) := (ZMod.natCast_zmod_val x).symm
  rw [hx]
  have hv : x.val < 2 := ZMod.val_lt x
  interval_cases x.val <;> simp [q2irr] <;> decide

lemma q2irr_irreducible : Irreducible (q2irr : (ZMod 2)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [q2irr_natDegree]
    norm_num
  · intro x hx
    exact q2irr_no_root x (IsRoot.def.mp hx)

lemma q2irr_coeff0 : q2irr.coeff 0 = (1 : ZMod 2) := by
  rw [show q2irr = X ^ 2 + X + C (1 : ZMod 2) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q2irr_coeff1 : q2irr.coeff 1 = (1 : ZMod 2) := by
  rw [show q2irr = X ^ 2 + X + C (1 : ZMod 2) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q2irr_coeff2 : q2irr.coeff 2 = (1 : ZMod 2) := by
  rw [show q2irr = X ^ 2 + X + C (1 : ZMod 2) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q2irr_monic : (q2irr : (ZMod 2)[X]).Monic := by
  unfold Monic leadingCoeff
  rw [q2irr_natDegree, q2irr_coeff2]

lemma q2irr_ne_zero : q2irr ≠ 0 := q2irr_monic.ne_zero

/-- pZ11 mod 2 = X²+X+1 -/
lemma pZ11_mod2 : map (Int.castRingHom (ZMod 2)) pZ11 = q2irr := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map]
  by_cases hn0 : n = 0
  · subst n
    rw [q2irr_coeff0]
    norm_num [pZ11, coeff_X_pow, coeff_X, coeff_C]
    decide
  by_cases hn1 : n = 1
  · subst n
    rw [q2irr_coeff1]
    norm_num [pZ11, coeff_X_pow, coeff_X, coeff_C]
    decide
  by_cases hn2 : n = 2
  · subst n
    rw [q2irr_coeff2]
    norm_num [pZ11, coeff_X_pow, coeff_X, coeff_C]
  · have hn : 3 ≤ n := by omega
    have hz1 : pZ11.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [pZ11_natDegree]; omega)
    have hz2 : q2irr.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [q2irr_natDegree]; omega)
    simp [hz1, hz2]

/-- q2irr ∈ monicFactorsMod ω11 2 -/
lemma q2irr_mem_monicFactors : q2irr ∈ RingOfIntegers.monicFactorsMod (omega11_int : 𝓞 K11) 2 := by
  change q2irr ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 2)) (minpoly ℤ (omega11_int : 𝓞 K11)))).toFinset
  rw [minpolyZ_omega11]
  rw [pZ11_mod2]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff q2irr_ne_zero]
  exact ⟨q2irr_irreducible, q2irr_monic, dvd_rfl⟩

/-- простой идеал над (2) (Kummer–Dedekind; единственный) -/
def P2KD : (Ideal.span ({(2 : ℤ)} : Set ℤ)).primesOver (𝓞 K11) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K11) (θ := omega11_int) (p := 2) hp2).symm
    ⟨q2irr, q2irr_mem_monicFactors⟩

private lemma q2_classify {Q : (ZMod 2)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod 2)) (minpoly ℤ (omega11_int : 𝓞 K11)))).toFinset) :
    Q = q2irr := by
  rw [minpolyZ_omega11, pZ11_mod2] at hQ
  exact monic_irred_eq_of_mem_normalizedFactors (A := q2irr) hQ q2irr_irreducible q2irr_monic

/-- классификация: любой простой над (2) равен P2KD -/
lemma primesOver_two_eq (P : Ideal (𝓞 K11))
    (hP : P ∈ (Ideal.span ({(2 : ℤ)} : Set ℤ)).primesOver (𝓞 K11)) :
    P = (P2KD : Ideal (𝓞 K11)) := by
  let S : Type := (Ideal.span ({(2 : ℤ)} : Set ℤ)).primesOver (𝓞 K11)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K11)
    (θ := omega11_int) (p := 2) hp2
  let P' : S := ⟨P, hP⟩
  rcases h : e P' with ⟨Q, hQm⟩
  have hQeq : Q = q2irr := q2_classify hQm
  have hsub : P' = P2KD := by
    calc
      P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
      _ = e.symm ⟨q2irr, q2irr_mem_monicFactors⟩ := by
        apply congrArg (Equiv.symm e)
        exact h.trans (Subtype.ext hQeq)
      _ = P2KD := rfl
  exact congrArg (fun x : S => (x : Ideal (𝓞 K11))) hsub

/-- инерция P2KD равна 2 (степень q2irr) -/
lemma P2KD_inertia : ((P2KD : Ideal (𝓞 K11)).inertiaDeg ℤ) = 2 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K11) (θ := omega11_int) (p := 2) hp2 (Q := q2irr) q2irr_mem_monicFactors
  rw [q2irr_natDegree] at h'
  simpa [P2KD] using h'

/-- absNorm P2KD = 2² = 4 -/
lemma P2KD_norm : Ideal.absNorm (P2KD : Ideal (𝓞 K11)) = 4 := by
  rw [← Ideal.pow_inertiaDeg (p := 2) (P := (P2KD : Ideal (𝓞 K11)))]
  rw [P2KD_inertia]
  norm_num

/-- нет идеалов нормы 2 в 𝓞 K11 (единственный простой над (2) имеет норму 4) -/
lemma no_ideal_norm_two : IsEmpty {I : Ideal (𝓞 K11) // Ideal.absNorm I = 2} := by
  refine ⟨fun I => ?_⟩
  rcases I with ⟨I, hI⟩
  have hov : I ∈ (Ideal.span ({(2 : ℤ)} : Set ℤ)).primesOver (𝓞 K11) :=
    mem_primesOver_of_absNorm_prime I (by norm_num) hI
  have hI2 : I = (P2KD : Ideal (𝓞 K11)) := primesOver_two_eq I hov
  rw [hI2] at hI
  rw [P2KD_norm] at hI
  norm_num at hI

/-- a_2(K11) = 0: χ₁₁(2) = −1 (2 инертно). -/
theorem aK_K11_two : aK K11 2 = 0 := by
  unfold aK
  exact natCard_eq_zero_of_isEmpty no_ideal_norm_two

/-- ζ-коэффициент: zetaCoeff K11 2 = 0. -/
theorem zetaCoeff_K11_two : zetaCoeff K11 2 = (0 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K11_two]
  norm_num

-- =====================================================================
-- §2. q = 3: X²−X+3 mod 3 = X·(X−1) → два простых над (3), инерция 1:
-- ровно два идеала нормы 3: a_3 = 2.
-- =====================================================================

/-- q3a = X, q3b = X−1 ∈ (ZMod 3)[X] -/
abbrev q3a : (ZMod 3)[X] := X

abbrev q3b : (ZMod 3)[X] := X - 1

lemma q3a_natDegree : q3a.natDegree = 1 := by
  rw [q3a]
  exact Polynomial.natDegree_X

lemma q3b_natDegree : q3b.natDegree = 1 := by
  rw [q3b]
  exact Polynomial.natDegree_X_sub_C (1 : ZMod 3)

lemma q3a_monic : q3a.Monic := by
  rw [q3a]
  exact Polynomial.monic_X

lemma q3b_monic : q3b.Monic := by
  rw [q3b]
  exact Polynomial.monic_X_sub_C (1 : ZMod 3)

lemma q3a_ne_zero : q3a ≠ 0 := q3a_monic.ne_zero

lemma q3b_ne_zero : q3b ≠ 0 := q3b_monic.ne_zero

lemma q3a_irreducible : Irreducible (q3a : (ZMod 3)[X]) := by
  rw [q3a]
  exact Polynomial.irreducible_X

lemma q3b_irreducible : Irreducible (q3b : (ZMod 3)[X]) := by
  rw [q3b]
  exact Polynomial.irreducible_X_sub_C (1 : ZMod 3)

lemma rhs3_coeff0 : (X ^ 2 - X : (ZMod 3)[X]).coeff 0 = 0 := by
  rw [Polynomial.coeff_sub, coeff_X_pow, coeff_X]
  simp

lemma rhs3_coeff1 : (X ^ 2 - X : (ZMod 3)[X]).coeff 1 = -1 := by
  rw [Polynomial.coeff_sub, coeff_X_pow, coeff_X]
  simp

lemma rhs3_coeff2 : (X ^ 2 - X : (ZMod 3)[X]).coeff 2 = 1 := by
  rw [Polynomial.coeff_sub, coeff_X_pow, coeff_X]
  simp

lemma rhs3_natDegree : (X ^ 2 - X : (ZMod 3)[X]).natDegree = 2 := by
  have hdegX2 : (X ^ 2 : (ZMod 3)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod 3)))
  rw [show X ^ 2 - X = X ^ 2 + (-X : (ZMod 3)[X]) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (-X : (ZMod 3)[X]))]
  · exact hdegX2
  · rw [hdegX2, Polynomial.natDegree_neg, Polynomial.natDegree_X]
    norm_num

/-- pZ11 mod 3 = X·(X−1) -/
lemma pZ11_mod3 : map (Int.castRingHom (ZMod 3)) pZ11 = q3a * q3b := by
  have hmul : q3a * q3b = X ^ 2 - X := by
    rw [q3a, q3b]
    ring
  rw [hmul]
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map]
  by_cases hn0 : n = 0
  · subst n
    rw [rhs3_coeff0]
    norm_num [pZ11, coeff_X_pow, coeff_X, coeff_C]
    decide
  by_cases hn1 : n = 1
  · subst n
    rw [rhs3_coeff1]
    norm_num [pZ11, coeff_X_pow, coeff_X, coeff_C]
    try decide
  by_cases hn2 : n = 2
  · subst n
    rw [rhs3_coeff2]
    norm_num [pZ11, coeff_X_pow, coeff_X, coeff_C]
  · have hn : 3 ≤ n := by omega
    have hz1 : pZ11.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [pZ11_natDegree]; omega)
    have hz2 : (X ^ 2 - X : (ZMod 3)[X]).coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [rhs3_natDegree]; omega)
    simp [hz1, hz2]

/-- q3a ∈ monicFactorsMod ω11 3 -/
lemma q3a_mem_monicFactors : q3a ∈ RingOfIntegers.monicFactorsMod (omega11_int : 𝓞 K11) 3 := by
  change q3a ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 3)) (minpoly ℤ (omega11_int : 𝓞 K11)))).toFinset
  rw [minpolyZ_omega11]
  rw [pZ11_mod3]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (mul_ne_zero q3a_ne_zero q3b_ne_zero)]
  exact ⟨q3a_irreducible, q3a_monic, ⟨q3b, rfl⟩⟩

/-- q3b ∈ monicFactorsMod ω11 3 -/
lemma q3b_mem_monicFactors : q3b ∈ RingOfIntegers.monicFactorsMod (omega11_int : 𝓞 K11) 3 := by
  change q3b ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 3)) (minpoly ℤ (omega11_int : 𝓞 K11)))).toFinset
  rw [minpolyZ_omega11]
  rw [pZ11_mod3]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (mul_ne_zero q3a_ne_zero q3b_ne_zero)]
  exact ⟨q3b_irreducible, q3b_monic, ⟨q3a, by rw [mul_comm]⟩⟩

/-- простые идеалы над (3): факторы X и X−1 -/
def P3aKD : (Ideal.span ({(3 : ℤ)} : Set ℤ)).primesOver (𝓞 K11) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K11) (θ := omega11_int) (p := 3) hp3).symm
    ⟨q3a, q3a_mem_monicFactors⟩

def P3bKD : (Ideal.span ({(3 : ℤ)} : Set ℤ)).primesOver (𝓞 K11) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K11) (θ := omega11_int) (p := 3) hp3).symm
    ⟨q3b, q3b_mem_monicFactors⟩

private lemma q3_classify {Q : (ZMod 3)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod 3)) (minpoly ℤ (omega11_int : 𝓞 K11)))).toFinset) :
    Q = q3a ∨ Q = q3b := by
  rw [minpolyZ_omega11, pZ11_mod3] at hQ
  exact monic_irred_mem_dvd (F := ZMod 3) (A := q3a) (B := q3b) hQ
    q3a_ne_zero q3b_ne_zero q3a_irreducible q3b_irreducible q3a_monic q3b_monic

/-- классификация: любой простой над (3) равен P3aKD или P3bKD -/
lemma primesOver_three_eq (P : Ideal (𝓞 K11))
    (hP : P ∈ (Ideal.span ({(3 : ℤ)} : Set ℤ)).primesOver (𝓞 K11)) :
    P = (P3aKD : Ideal (𝓞 K11)) ∨ P = (P3bKD : Ideal (𝓞 K11)) := by
  let S : Type := (Ideal.span ({(3 : ℤ)} : Set ℤ)).primesOver (𝓞 K11)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K11)
    (θ := omega11_int) (p := 3) hp3
  let P' : S := ⟨P, hP⟩
  rcases h : e P' with ⟨Q, hQm⟩
  have hQclass : Q = q3a ∨ Q = q3b := q3_classify hQm
  rcases hQclass with hQa | hQb
  · left
    have hsub : P' = P3aKD := by
      calc
        P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
        _ = e.symm ⟨q3a, q3a_mem_monicFactors⟩ := by
          apply congrArg (Equiv.symm e)
          exact h.trans (Subtype.ext hQa)
        _ = P3aKD := rfl
    exact congrArg (fun x : S => (x : Ideal (𝓞 K11))) hsub
  · right
    have hsub : P' = P3bKD := by
      calc
        P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
        _ = e.symm ⟨q3b, q3b_mem_monicFactors⟩ := by
          apply congrArg (Equiv.symm e)
          exact h.trans (Subtype.ext hQb)
        _ = P3bKD := rfl
    exact congrArg (fun x : S => (x : Ideal (𝓞 K11))) hsub

lemma P3aKD_inertia : ((P3aKD : Ideal (𝓞 K11)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K11) (θ := omega11_int) (p := 3) hp3 (Q := q3a) q3a_mem_monicFactors
  rw [q3a_natDegree] at h'
  simpa [P3aKD] using h'

lemma P3bKD_inertia : ((P3bKD : Ideal (𝓞 K11)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K11) (θ := omega11_int) (p := 3) hp3 (Q := q3b) q3b_mem_monicFactors
  rw [q3b_natDegree] at h'
  simpa [P3bKD] using h'

/-- absNorm P3aKD = 3 -/
lemma P3aKD_norm : Ideal.absNorm (P3aKD : Ideal (𝓞 K11)) = 3 := by
  rw [← Ideal.pow_inertiaDeg (p := 3) (P := (P3aKD : Ideal (𝓞 K11)))]
  rw [P3aKD_inertia]
  norm_num

/-- absNorm P3bKD = 3 -/
lemma P3bKD_norm : Ideal.absNorm (P3bKD : Ideal (𝓞 K11)) = 3 := by
  rw [← Ideal.pow_inertiaDeg (p := 3) (P := (P3bKD : Ideal (𝓞 K11)))]
  rw [P3bKD_inertia]
  norm_num

/-- элементы типа {идеалы нормы 3}, отвечающие двум простым над (3) -/
def I3a : {I : Ideal (𝓞 K11) // Ideal.absNorm I = 3} := ⟨(P3aKD : Ideal (𝓞 K11)), P3aKD_norm⟩

def I3b : {I : Ideal (𝓞 K11) // Ideal.absNorm I = 3} := ⟨(P3bKD : Ideal (𝓞 K11)), P3bKD_norm⟩

/-- P3aKD ≠ P3bKD (разные факторы X и X−1) -/
lemma P3aKD_ne_P3bKD : (P3aKD : Ideal (𝓞 K11)) ≠ (P3bKD : Ideal (𝓞 K11)) := by
  intro h
  let S : Type := (Ideal.span ({(3 : ℤ)} : Set ℤ)).primesOver (𝓞 K11)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K11)
    (θ := omega11_int) (p := 3) hp3
  have hEq : (e P3aKD).1 = (e P3bKD).1 := by
    -- h : P3aKD = P3bKD как идеалы: поднять до равенства элементов S
    have hS : (P3aKD : S) = P3bKD := by
      apply Subtype.ext
      exact h
    exact congrArg (fun x : S => (e x).1) hS
  have hfac : (q3a : (ZMod 3)[X]) = q3b := by
    simpa [P3aKD, P3bKD] using hEq
  have hcoeff := congrArg (fun p : (ZMod 3)[X] => p.coeff 0) hfac
  norm_num [q3a, q3b] at hcoeff

lemma I3a_ne_I3b : I3a ≠ I3b := by
  intro h
  exact P3aKD_ne_P3bKD (by simpa [I3a, I3b] using congrArg Subtype.val h)

/-- любой идеал нормы 3 равен I3a или I3b -/
lemma norm3_cover : ∀ I : {I : Ideal (𝓞 K11) // Ideal.absNorm I = 3},
    I = I3a ∨ I = I3b := by
  rintro ⟨I, hI⟩
  have hov : I ∈ (Ideal.span ({(3 : ℤ)} : Set ℤ)).primesOver (𝓞 K11) :=
    mem_primesOver_of_absNorm_prime I (by norm_num) hI
  rcases primesOver_three_eq I hov with h3a | h3b
  · left
    apply Subtype.ext
    change I = (P3aKD : Ideal (𝓞 K11))
    exact h3a
  · right
    apply Subtype.ext
    change I = (P3bKD : Ideal (𝓞 K11))
    exact h3b

/-- a_3(K11) = 2: χ₁₁(3) = 1 (3 расщепляется). -/
theorem aK_K11_three : aK K11 3 = 2 := by
  unfold aK
  exact card_two_of_pair (x := I3a) (y := I3b) I3a_ne_I3b norm3_cover

/-- ζ-коэффициент: zetaCoeff K11 3 = 2. -/
theorem zetaCoeff_K11_three : zetaCoeff K11 3 = (2 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K11_three]
  norm_num

-- =====================================================================
-- §3. q = 5: X²−X+3 mod 5 = (X−2)(X−4) → два простых над (5),
-- инерция 1: ровно два идеала нормы 5: a_5 = 2.
-- =====================================================================

/-- q5a = X−2, q5b = X−4 ∈ (ZMod 5)[X] -/
abbrev q5a : (ZMod 5)[X] := X - C (2 : ZMod 5)

abbrev q5b : (ZMod 5)[X] := X - C (4 : ZMod 5)

lemma q5a_natDegree : q5a.natDegree = 1 := by
  rw [q5a]
  exact Polynomial.natDegree_X_sub_C (2 : ZMod 5)

lemma q5b_natDegree : q5b.natDegree = 1 := by
  rw [q5b]
  exact Polynomial.natDegree_X_sub_C (4 : ZMod 5)

lemma q5a_monic : q5a.Monic := by
  rw [q5a]
  exact Polynomial.monic_X_sub_C (2 : ZMod 5)

lemma q5b_monic : q5b.Monic := by
  rw [q5b]
  exact Polynomial.monic_X_sub_C (4 : ZMod 5)

lemma q5a_ne_zero : q5a ≠ 0 := q5a_monic.ne_zero

lemma q5b_ne_zero : q5b ≠ 0 := q5b_monic.ne_zero

lemma q5a_irreducible : Irreducible (q5a : (ZMod 5)[X]) := by
  rw [q5a]
  exact Polynomial.irreducible_X_sub_C (2 : ZMod 5)

lemma q5b_irreducible : Irreducible (q5b : (ZMod 5)[X]) := by
  rw [q5b]
  exact Polynomial.irreducible_X_sub_C (4 : ZMod 5)

/-- (3 : (ZMod 5)[X]) = C 3 (как нат-каст) -/
lemma c5eq_cast : (C (3 : ZMod 5) : (ZMod 5)[X]) = (3 : (ZMod 5)[X]) := by
  rw [show (3 : ZMod 5) = ((3 : ℕ) : ZMod 5) by norm_num]
  rw [show (3 : (ZMod 5)[X]) = ((3 : ℕ) : (ZMod 5)[X]) by norm_num]
  exact Polynomial.C_eq_natCast (R := ZMod 5) (n := 3)

/-- pZ11 mod 5 = (X−2)(X−4) -/
lemma pZ11_mod5 : map (Int.castRingHom (ZMod 5)) pZ11 = q5a * q5b := by
  have hsum : (2 + 4 : ZMod 5) = 1 := by decide
  have hprod : (2 * 4 : ZMod 5) = 3 := by decide
  calc
    map (Int.castRingHom (ZMod 5)) pZ11
        = (X ^ 2 - X + (3 : (ZMod 5)[X])) := by
            simpa [pZ11] using (pZ11_map (q := 5))
    _ = X ^ 2 - X + C (3 : ZMod 5) := by
            exact congrArg (fun t : (ZMod 5)[X] => X ^ 2 - X + t) c5eq_cast.symm
    _ = X ^ 2 - C (1 : ZMod 5) * X + C (3 : ZMod 5) := by
            simp
    _ = X ^ 2 - C (2 + 4 : ZMod 5) * X + C ((2 * 4 : ZMod 5)) := by
            rw [← hsum, ← hprod]
    _ = q5a * q5b := by
            rw [q5a, q5b]
            exact (mul_X_sub_C_X_sub_C (2 : ZMod 5) (4 : ZMod 5)).symm

/-- q5a ∈ monicFactorsMod ω11 5 -/
lemma q5a_mem_monicFactors : q5a ∈ RingOfIntegers.monicFactorsMod (omega11_int : 𝓞 K11) 5 := by
  change q5a ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 5)) (minpoly ℤ (omega11_int : 𝓞 K11)))).toFinset
  rw [minpolyZ_omega11]
  rw [pZ11_mod5]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (mul_ne_zero q5a_ne_zero q5b_ne_zero)]
  exact ⟨q5a_irreducible, q5a_monic, ⟨q5b, rfl⟩⟩

/-- q5b ∈ monicFactorsMod ω11 5 -/
lemma q5b_mem_monicFactors : q5b ∈ RingOfIntegers.monicFactorsMod (omega11_int : 𝓞 K11) 5 := by
  change q5b ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 5)) (minpoly ℤ (omega11_int : 𝓞 K11)))).toFinset
  rw [minpolyZ_omega11]
  rw [pZ11_mod5]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (mul_ne_zero q5a_ne_zero q5b_ne_zero)]
  exact ⟨q5b_irreducible, q5b_monic, ⟨q5a, by rw [mul_comm]⟩⟩

/-- простые идеалы над (5): факторы X−2 и X−4 -/
def P5aKD : (Ideal.span ({(5 : ℤ)} : Set ℤ)).primesOver (𝓞 K11) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K11) (θ := omega11_int) (p := 5) hp5).symm
    ⟨q5a, q5a_mem_monicFactors⟩

def P5bKD : (Ideal.span ({(5 : ℤ)} : Set ℤ)).primesOver (𝓞 K11) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K11) (θ := omega11_int) (p := 5) hp5).symm
    ⟨q5b, q5b_mem_monicFactors⟩

private lemma q5_classify {Q : (ZMod 5)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod 5)) (minpoly ℤ (omega11_int : 𝓞 K11)))).toFinset) :
    Q = q5a ∨ Q = q5b := by
  rw [minpolyZ_omega11, pZ11_mod5] at hQ
  exact monic_irred_mem_dvd (F := ZMod 5) (A := q5a) (B := q5b) hQ
    q5a_ne_zero q5b_ne_zero q5a_irreducible q5b_irreducible q5a_monic q5b_monic

/-- классификация: любой простой над (5) равен P5aKD или P5bKD -/
lemma primesOver_five_eq (P : Ideal (𝓞 K11))
    (hP : P ∈ (Ideal.span ({(5 : ℤ)} : Set ℤ)).primesOver (𝓞 K11)) :
    P = (P5aKD : Ideal (𝓞 K11)) ∨ P = (P5bKD : Ideal (𝓞 K11)) := by
  let S : Type := (Ideal.span ({(5 : ℤ)} : Set ℤ)).primesOver (𝓞 K11)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K11)
    (θ := omega11_int) (p := 5) hp5
  let P' : S := ⟨P, hP⟩
  rcases h : e P' with ⟨Q, hQm⟩
  have hQclass : Q = q5a ∨ Q = q5b := q5_classify hQm
  rcases hQclass with hQa | hQb
  · left
    have hsub : P' = P5aKD := by
      calc
        P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
        _ = e.symm ⟨q5a, q5a_mem_monicFactors⟩ := by
          apply congrArg (Equiv.symm e)
          exact h.trans (Subtype.ext hQa)
        _ = P5aKD := rfl
    exact congrArg (fun x : S => (x : Ideal (𝓞 K11))) hsub
  · right
    have hsub : P' = P5bKD := by
      calc
        P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
        _ = e.symm ⟨q5b, q5b_mem_monicFactors⟩ := by
          apply congrArg (Equiv.symm e)
          exact h.trans (Subtype.ext hQb)
        _ = P5bKD := rfl
    exact congrArg (fun x : S => (x : Ideal (𝓞 K11))) hsub

lemma P5aKD_inertia : ((P5aKD : Ideal (𝓞 K11)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K11) (θ := omega11_int) (p := 5) hp5 (Q := q5a) q5a_mem_monicFactors
  rw [q5a_natDegree] at h'
  simpa [P5aKD] using h'

lemma P5bKD_inertia : ((P5bKD : Ideal (𝓞 K11)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K11) (θ := omega11_int) (p := 5) hp5 (Q := q5b) q5b_mem_monicFactors
  rw [q5b_natDegree] at h'
  simpa [P5bKD] using h'

/-- absNorm P5aKD = 5 -/
lemma P5aKD_norm : Ideal.absNorm (P5aKD : Ideal (𝓞 K11)) = 5 := by
  rw [← Ideal.pow_inertiaDeg (p := 5) (P := (P5aKD : Ideal (𝓞 K11)))]
  rw [P5aKD_inertia]
  norm_num

/-- absNorm P5bKD = 5 -/
lemma P5bKD_norm : Ideal.absNorm (P5bKD : Ideal (𝓞 K11)) = 5 := by
  rw [← Ideal.pow_inertiaDeg (p := 5) (P := (P5bKD : Ideal (𝓞 K11)))]
  rw [P5bKD_inertia]
  norm_num

/-- элементы типа {идеалы нормы 5} -/
def I5a : {I : Ideal (𝓞 K11) // Ideal.absNorm I = 5} := ⟨(P5aKD : Ideal (𝓞 K11)), P5aKD_norm⟩

def I5b : {I : Ideal (𝓞 K11) // Ideal.absNorm I = 5} := ⟨(P5bKD : Ideal (𝓞 K11)), P5bKD_norm⟩

/-- P5aKD ≠ P5bKD (разные факторы X−2 и X−4) -/
lemma P5aKD_ne_P5bKD : (P5aKD : Ideal (𝓞 K11)) ≠ (P5bKD : Ideal (𝓞 K11)) := by
  intro h
  let S : Type := (Ideal.span ({(5 : ℤ)} : Set ℤ)).primesOver (𝓞 K11)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K11)
    (θ := omega11_int) (p := 5) hp5
  have hEq : (e P5aKD).1 = (e P5bKD).1 := by
    have hS : (P5aKD : S) = P5bKD := by
      apply Subtype.ext
      exact h
    exact congrArg (fun x : S => (e x).1) hS
  have hfac : (q5a : (ZMod 5)[X]) = q5b := by
    simpa [P5aKD, P5bKD] using hEq
  have hcoeff := congrArg (fun p : (ZMod 5)[X] => p.coeff 0) hfac
  norm_num [q5a, q5b] at hcoeff
  exact (by decide : ¬ (2 : ZMod 5) = (4 : ZMod 5)) hcoeff

lemma I5a_ne_I5b : I5a ≠ I5b := by
  intro h
  exact P5aKD_ne_P5bKD (by simpa [I5a, I5b] using congrArg Subtype.val h)

/-- любой идеал нормы 5 равен I5a или I5b -/
lemma norm5_cover : ∀ I : {I : Ideal (𝓞 K11) // Ideal.absNorm I = 5},
    I = I5a ∨ I = I5b := by
  rintro ⟨I, hI⟩
  have hov : I ∈ (Ideal.span ({(5 : ℤ)} : Set ℤ)).primesOver (𝓞 K11) :=
    mem_primesOver_of_absNorm_prime I (by norm_num) hI
  rcases primesOver_five_eq I hov with h5a | h5b
  · left
    apply Subtype.ext
    change I = (P5aKD : Ideal (𝓞 K11))
    exact h5a
  · right
    apply Subtype.ext
    change I = (P5bKD : Ideal (𝓞 K11))
    exact h5b

/-- a_5(K11) = 2: χ₁₁(5) = 1 (5 расщепляется). -/
theorem aK_K11_five : aK K11 5 = 2 := by
  unfold aK
  exact card_two_of_pair (x := I5a) (y := I5b) I5a_ne_I5b norm5_cover

/-- ζ-коэффициент: zetaCoeff K11 5 = 2. -/
theorem zetaCoeff_K11_five : zetaCoeff K11 5 = (2 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K11_five]
  norm_num

-- =====================================================================
-- §4. q = 7: X²−X+3 mod 7 неприводим → один простой над (7),
-- инерция 2 → НЕТ идеалов нормы 7: a_7 = 0.
-- =====================================================================

/-- q7irr = X²−X+3 ∈ (ZMod 7)[X] -/
abbrev q7irr : (ZMod 7)[X] := X ^ 2 - X + C (3 : ZMod 7)

lemma q7irr_natDegree : (q7irr : (ZMod 7)[X]).natDegree = 2 := by
  rw [show q7irr = X ^ 2 + (-X + C (3 : ZMod 7)) by
    unfold q7irr
    ring]
  have hdegX2 : (X ^ 2 : (ZMod 7)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod 7)))
  have hdeglin : (-X + C (3 : ZMod 7)).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C (3 : ZMod 7))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + C (3 : ZMod 7))]
  · exact hdegX2
  · rw [hdeglin]
    norm_num

/-- q7irr не имеет корней в F₇ -/
lemma q7irr_no_root (x : ZMod 7) : q7irr.eval x ≠ 0 := by
  have hx : x = (x.val : ZMod 7) := (ZMod.natCast_zmod_val x).symm
  rw [hx]
  have hv : x.val < 7 := ZMod.val_lt x
  interval_cases x.val <;> simp [q7irr] <;> decide

lemma q7irr_irreducible : Irreducible (q7irr : (ZMod 7)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [q7irr_natDegree]
    norm_num
  · intro x hx
    exact q7irr_no_root x (IsRoot.def.mp hx)

lemma q7irr_coeff0 : q7irr.coeff 0 = (3 : ZMod 7) := by
  rw [show q7irr = X ^ 2 - X + C (3 : ZMod 7) by rfl]
  rw [Polynomial.coeff_add]
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q7irr_coeff1 : q7irr.coeff 1 = -1 := by
  rw [show q7irr = X ^ 2 - X + C (3 : ZMod 7) by rfl]
  rw [Polynomial.coeff_add]
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q7irr_coeff2 : q7irr.coeff 2 = (1 : ZMod 7) := by
  rw [show q7irr = X ^ 2 - X + C (3 : ZMod 7) by rfl]
  rw [Polynomial.coeff_add]
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q7irr_monic : (q7irr : (ZMod 7)[X]).Monic := by
  unfold Monic leadingCoeff
  rw [q7irr_natDegree, q7irr_coeff2]

lemma q7irr_ne_zero : q7irr ≠ 0 := q7irr_monic.ne_zero

/-- pZ11 mod 7 = X²−X+3 -/
lemma pZ11_mod7 : map (Int.castRingHom (ZMod 7)) pZ11 = q7irr := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map]
  by_cases hn0 : n = 0
  · subst n
    rw [q7irr_coeff0]
    norm_num [pZ11, coeff_X_pow, coeff_X, coeff_C]
  by_cases hn1 : n = 1
  · subst n
    rw [q7irr_coeff1]
    norm_num [pZ11, coeff_X_pow, coeff_X, coeff_C]
  by_cases hn2 : n = 2
  · subst n
    rw [q7irr_coeff2]
    norm_num [pZ11, coeff_X_pow, coeff_X, coeff_C]
  · have hn : 3 ≤ n := by omega
    have hz1 : pZ11.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [pZ11_natDegree]; omega)
    have hz2 : q7irr.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [q7irr_natDegree]; omega)
    simp [hz1, hz2]

/-- q7irr ∈ monicFactorsMod ω11 7 -/
lemma q7irr_mem_monicFactors : q7irr ∈ RingOfIntegers.monicFactorsMod (omega11_int : 𝓞 K11) 7 := by
  change q7irr ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 7)) (minpoly ℤ (omega11_int : 𝓞 K11)))).toFinset
  rw [minpolyZ_omega11]
  rw [pZ11_mod7]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff q7irr_ne_zero]
  exact ⟨q7irr_irreducible, q7irr_monic, dvd_rfl⟩

/-- простой идеал над (7) (Kummer–Dedekind; единственный) -/
def P7KD : (Ideal.span ({(7 : ℤ)} : Set ℤ)).primesOver (𝓞 K11) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K11) (θ := omega11_int) (p := 7) hp7).symm
    ⟨q7irr, q7irr_mem_monicFactors⟩

private lemma q7_classify {Q : (ZMod 7)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod 7)) (minpoly ℤ (omega11_int : 𝓞 K11)))).toFinset) :
    Q = q7irr := by
  rw [minpolyZ_omega11, pZ11_mod7] at hQ
  exact monic_irred_eq_of_mem_normalizedFactors (A := q7irr) hQ q7irr_irreducible q7irr_monic

/-- классификация: любой простой над (7) равен P7KD -/
lemma primesOver_seven_eq (P : Ideal (𝓞 K11))
    (hP : P ∈ (Ideal.span ({(7 : ℤ)} : Set ℤ)).primesOver (𝓞 K11)) :
    P = (P7KD : Ideal (𝓞 K11)) := by
  let S : Type := (Ideal.span ({(7 : ℤ)} : Set ℤ)).primesOver (𝓞 K11)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K11)
    (θ := omega11_int) (p := 7) hp7
  let P' : S := ⟨P, hP⟩
  rcases h : e P' with ⟨Q, hQm⟩
  have hQeq : Q = q7irr := q7_classify hQm
  have hsub : P' = P7KD := by
    calc
      P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
      _ = e.symm ⟨q7irr, q7irr_mem_monicFactors⟩ := by
        apply congrArg (Equiv.symm e)
        exact h.trans (Subtype.ext hQeq)
      _ = P7KD := rfl
  exact congrArg (fun x : S => (x : Ideal (𝓞 K11))) hsub

/-- инерция P7KD равна 2 (степень q7irr) -/
lemma P7KD_inertia : ((P7KD : Ideal (𝓞 K11)).inertiaDeg ℤ) = 2 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K11) (θ := omega11_int) (p := 7) hp7 (Q := q7irr) q7irr_mem_monicFactors
  rw [q7irr_natDegree] at h'
  simpa [P7KD] using h'

/-- absNorm P7KD = 7² = 49 -/
lemma P7KD_norm : Ideal.absNorm (P7KD : Ideal (𝓞 K11)) = 49 := by
  rw [← Ideal.pow_inertiaDeg (p := 7) (P := (P7KD : Ideal (𝓞 K11)))]
  rw [P7KD_inertia]
  norm_num

/-- нет идеалов нормы 7 в 𝓞 K11 (единственный простой над (7) имеет норму 49) -/
lemma no_ideal_norm_seven : IsEmpty {I : Ideal (𝓞 K11) // Ideal.absNorm I = 7} := by
  refine ⟨fun I => ?_⟩
  rcases I with ⟨I, hI⟩
  have hov : I ∈ (Ideal.span ({(7 : ℤ)} : Set ℤ)).primesOver (𝓞 K11) :=
    mem_primesOver_of_absNorm_prime I (by norm_num) hI
  have hI7 : I = (P7KD : Ideal (𝓞 K11)) := primesOver_seven_eq I hov
  rw [hI7] at hI
  rw [P7KD_norm] at hI
  norm_num at hI

/-- a_7(K11) = 0: χ₁₁(7) = −1 (7 инертно). -/
theorem aK_K11_seven : aK K11 7 = 0 := by
  unfold aK
  exact natCard_eq_zero_of_isEmpty no_ideal_norm_seven

/-- ζ-коэффициент: zetaCoeff K11 7 = 0. -/
theorem zetaCoeff_K11_seven : zetaCoeff K11 7 = (0 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K11_seven]
  norm_num

-- =====================================================================
-- §5. q = 11: X²−X+3 mod 11 = (X−6)² → один простой над (11) (разветвлён),
-- инерция 1: ровно один идеал нормы 11: a_11 = 1.
-- =====================================================================

/-- q11a = X−6 ∈ (ZMod 11)[X] -/
abbrev q11a : (ZMod 11)[X] := X - C (6 : ZMod 11)

lemma q11a_natDegree : q11a.natDegree = 1 := by
  rw [q11a]
  exact Polynomial.natDegree_X_sub_C (6 : ZMod 11)

lemma q11a_monic : q11a.Monic := by
  rw [q11a]
  exact Polynomial.monic_X_sub_C (6 : ZMod 11)

lemma q11a_ne_zero : q11a ≠ 0 := q11a_monic.ne_zero

lemma q11a_irreducible : Irreducible (q11a : (ZMod 11)[X]) := by
  rw [q11a]
  exact Polynomial.irreducible_X_sub_C (6 : ZMod 11)

/-- (3 : (ZMod 11)[X]) = C 3 (как нат-каст) -/
lemma c11eq_cast : (C (3 : ZMod 11) : (ZMod 11)[X]) = (3 : (ZMod 11)[X]) := by
  rw [show (3 : ZMod 11) = ((3 : ℕ) : ZMod 11) by norm_num]
  rw [show (3 : (ZMod 11)[X]) = ((3 : ℕ) : (ZMod 11)[X]) by norm_num]
  exact Polynomial.C_eq_natCast (R := ZMod 11) (n := 3)

/-- pZ11 mod 11 = (X−6)² -/
lemma pZ11_mod11 : map (Int.castRingHom (ZMod 11)) pZ11 = q11a * q11a := by
  have hsum : (6 + 6 : ZMod 11) = 1 := by decide
  have hprod : (6 * 6 : ZMod 11) = 3 := by decide
  calc
    map (Int.castRingHom (ZMod 11)) pZ11
        = (X ^ 2 - X + (3 : (ZMod 11)[X])) := by
            simpa [pZ11] using (pZ11_map (q := 11))
    _ = X ^ 2 - X + C (3 : ZMod 11) := by
            exact congrArg (fun t : (ZMod 11)[X] => X ^ 2 - X + t) c11eq_cast.symm
    _ = X ^ 2 - C (1 : ZMod 11) * X + C (3 : ZMod 11) := by
            simp
    _ = X ^ 2 - C (6 + 6 : ZMod 11) * X + C ((6 * 6 : ZMod 11)) := by
            rw [← hsum, ← hprod]
    _ = q11a * q11a := by
            rw [q11a]
            exact (mul_X_sub_C_X_sub_C (6 : ZMod 11) (6 : ZMod 11)).symm

/-- q11a ∈ monicFactorsMod ω11 11 -/
lemma q11a_mem_monicFactors : q11a ∈ RingOfIntegers.monicFactorsMod (omega11_int : 𝓞 K11) 11 := by
  change q11a ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 11)) (minpoly ℤ (omega11_int : 𝓞 K11)))).toFinset
  rw [minpolyZ_omega11]
  rw [pZ11_mod11]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (mul_ne_zero q11a_ne_zero q11a_ne_zero)]
  exact ⟨q11a_irreducible, q11a_monic, ⟨q11a, rfl⟩⟩

/-- простой идеал над (11) (Kummer–Dedekind; единственный, разветвлённый) -/
def P11KD : (Ideal.span ({(11 : ℤ)} : Set ℤ)).primesOver (𝓞 K11) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K11) (θ := omega11_int) (p := 11) hp11).symm
    ⟨q11a, q11a_mem_monicFactors⟩

private lemma q11_classify {Q : (ZMod 11)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod 11)) (minpoly ℤ (omega11_int : 𝓞 K11)))).toFinset) :
    Q = q11a := by
  rw [minpolyZ_omega11, pZ11_mod11] at hQ
  rcases monic_irred_mem_dvd (F := ZMod 11) (A := q11a) (B := q11a) hQ
    q11a_ne_zero q11a_ne_zero q11a_irreducible q11a_irreducible q11a_monic q11a_monic with
    h | h
  · exact h
  · exact h

/-- классификация: любой простой над (11) равен P11KD -/
lemma primesOver_eleven_eq (P : Ideal (𝓞 K11))
    (hP : P ∈ (Ideal.span ({(11 : ℤ)} : Set ℤ)).primesOver (𝓞 K11)) :
    P = (P11KD : Ideal (𝓞 K11)) := by
  let S : Type := (Ideal.span ({(11 : ℤ)} : Set ℤ)).primesOver (𝓞 K11)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K11)
    (θ := omega11_int) (p := 11) hp11
  let P' : S := ⟨P, hP⟩
  rcases h : e P' with ⟨Q, hQm⟩
  have hQeq : Q = q11a := q11_classify hQm
  have hsub : P' = P11KD := by
    calc
      P' = e.symm (e P') := (Equiv.symm_apply_apply e P').symm
      _ = e.symm ⟨q11a, q11a_mem_monicFactors⟩ := by
        apply congrArg (Equiv.symm e)
        exact h.trans (Subtype.ext hQeq)
      _ = P11KD := rfl
  exact congrArg (fun x : S => (x : Ideal (𝓞 K11))) hsub

/-- инерция P11KD равна 1 (степень q11a) -/
lemma P11KD_inertia : ((P11KD : Ideal (𝓞 K11)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K11) (θ := omega11_int) (p := 11) hp11 (Q := q11a) q11a_mem_monicFactors
  rw [q11a_natDegree] at h'
  simpa [P11KD] using h'

/-- absNorm P11KD = 11 -/
lemma P11KD_norm : Ideal.absNorm (P11KD : Ideal (𝓞 K11)) = 11 := by
  rw [← Ideal.pow_inertiaDeg (p := 11) (P := (P11KD : Ideal (𝓞 K11)))]
  rw [P11KD_inertia]
  norm_num

/-- элемент типа {идеалы нормы 11} -/
def I11 : {I : Ideal (𝓞 K11) // Ideal.absNorm I = 11} :=
  ⟨(P11KD : Ideal (𝓞 K11)), P11KD_norm⟩

/-- любой идеал нормы 11 равен I11 -/
lemma norm11_cover : ∀ I : {I : Ideal (𝓞 K11) // Ideal.absNorm I = 11},
    I = I11 := by
  rintro ⟨I, hI⟩
  have hov : I ∈ (Ideal.span ({(11 : ℤ)} : Set ℤ)).primesOver (𝓞 K11) :=
    mem_primesOver_of_absNorm_prime I (by norm_num) hI
  apply Subtype.ext
  change I = (P11KD : Ideal (𝓞 K11))
  exact primesOver_eleven_eq I hov

/-- a_11(K11) = 1: χ₁₁(11) = 0 (11 разветвлено). -/
theorem aK_K11_eleven : aK K11 11 = 1 := by
  unfold aK
  exact card_one_of_unique (x := I11) norm11_cover

/-- ζ-коэффициент: zetaCoeff K11 11 = 1. -/
theorem zetaCoeff_K11_eleven : zetaCoeff K11 11 = (1 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K11_eleven]
  norm_num

-- =====================================================================
-- §6. Сводка: локальные цели W-D1 (формы `AnalyticFactor.localCoeffGoal_K11`)
-- =====================================================================

/-- W-D1, q = 2: a_2 = 1 + χ₁₁(2) = 1 + (−1) = 0. -/
theorem localCoeffGoal_K11_two : localCoeffGoal_K11 2 := by
  intro hq
  rw [zetaCoeff_K11_two, chiNat11_two]
  ring

/-- W-D1, q = 3: a_3 = 1 + χ₁₁(3) = 1 + 1 = 2. -/
theorem localCoeffGoal_K11_three : localCoeffGoal_K11 3 := by
  intro hq
  rw [zetaCoeff_K11_three, chiNat11_three]
  ring

/-- W-D1, q = 5: a_5 = 1 + χ₁₁(5) = 1 + 1 = 2. -/
theorem localCoeffGoal_K11_five : localCoeffGoal_K11 5 := by
  intro hq
  rw [zetaCoeff_K11_five, chiNat11_five]
  ring

/-- W-D1, q = 7: a_7 = 1 + χ₁₁(7) = 1 + (−1) = 0. -/
theorem localCoeffGoal_K11_seven : localCoeffGoal_K11 7 := by
  intro hq
  rw [zetaCoeff_K11_seven, chiNat11_seven]
  ring

/-- W-D1, q = 11: a_11 = 1 + χ₁₁(11) = 1 + 0 = 1. -/
theorem localCoeffGoal_K11_eleven : localCoeffGoal_K11 11 := by
  intro hq
  rw [zetaCoeff_K11_eleven, chiNat11_eleven]
  ring

-- =====================================================================
-- §7. СТЕПЕННЫЕ ЛОКАЛЬНЫЕ ФАКТОРЫ: a_{q^k}(K11) (W-D2, простые степени)
-- =====================================================================
--
-- Математика: 𝓞 K11 — дедекиндово кольцо, потому идеалы разлагаются в
-- произведение простых (`UniqueFactorizationMonoid.normalizedFactors`,
-- `Ideal.prod_normalizedFactors_eq_self`). Для I с absNorm I = q^k каждый
-- простой делитель P лежит над (q): absNorm (P ∩ ℤ) — простое число, делящее
-- absNorm P | absNorm I = q^k (`liesOver_of_mem_nf_of_absNorm` ниже).
-- Классификация простых над q (§1–§5) + мультипликативность absNorm
-- (monoid-гомоморфизм, `absNorm_multiset_prod`) дают перечисление:
--   * инертные q = 2, 7 (один простой P, N(P) = q²): идеалы нормы q^{2j}:
--     ровно P^j (1 штука); нормы q^{2j+1}: нет (0 штук);
--   * разветвлённое q = 11 (один простой P, N(P) = q): идеалы нормы 11^k:
--     ровно P^k (1 штука) для ВСЕХ k;
--   * расщепляющиеся q = 3, 5 (два простых A, B, N(A) = N(B) = q):
--     идеалы нормы q² — A², AB, B² (3), нормы q³ — B³, AB², A²B, A³ (4) — §8.
--/
namespace PowerCoeff

/-- сокращение: normalizedFactors (UFD-разложение) целого идеала 𝓞 K11 -/
abbrev nf (I : Ideal (𝓞 K11)) : Multiset (Ideal (𝓞 K11)) :=
  UniqueFactorizationMonoid.normalizedFactors I

/-- произведение мультимножества одинаковых элементов — степень -/
lemma multiset_prod_eq_pow_card {α : Type*} [CommMonoid α] {M : Multiset α} {a : α}
    (ha : ∀ x ∈ M, x = a) : M.prod = a ^ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
      simp only [Multiset.prod_cons, Multiset.card_cons]
      rw [ih (fun y hy => ha y (by simp [hy]))]
      rw [ha x (by simp)]
      rw [pow_succ, mul_comm]

/-- мультипликативность absNorm на мультимножестве идеалов -/
lemma absNorm_multiset_prod (M : Multiset (Ideal (𝓞 K11))) :
    Ideal.absNorm M.prod = (M.map Ideal.absNorm).prod := by
  exact map_multiset_prod Ideal.absNorm M

/-- идеал ненулевой нормы отличен от ⊥ -/
lemma ne_bot_of_absNorm {I : Ideal (𝓞 K11)} {m : ℕ} (hm : m ≠ 0)
    (hI : Ideal.absNorm I = m) : I ≠ ⊥ := by
  intro h
  apply hm
  simpa [h] using hI.symm

/-- идеал нормы ≠ 1 отличен от ⊤ -/
lemma ne_top_of_absNorm {I : Ideal (𝓞 K11)} {m : ℕ} (hm : m ≠ 1)
    (hI : Ideal.absNorm I = m) : I ≠ ⊤ := by
  intro h
  apply hm
  simpa [h] using hI.symm

/-- 1 < q для простого q -/
lemma prime_one_lt {q : ℕ} (hq : q.Prime) : 1 < q :=
  lt_of_lt_of_le (by norm_num) (Nat.Prime.two_le hq)

/-- q² ≠ 1 для простого q -/
lemma pow_two_ne_one {q : ℕ} (hq : q.Prime) : q ^ 2 ≠ 1 := by
  intro h
  have hq2 : 2 ≤ q := Nat.Prime.two_le hq
  have hq4 : 4 ≤ q ^ 2 := by simpa [pow_two] using (Nat.mul_le_mul hq2 hq2)
  omega

/-- простой делитель идеала нормы q^k лежит над (q):
absNorm (P ∩ ℤ) — простое число, делящее absNorm P ∣ absNorm I = q^k,
значит равно q, и (по свойству "under") P.LiesOver (q). -/
lemma liesOver_of_mem_nf_of_absNorm {I : Ideal (𝓞 K11)} {q k : ℕ}
    (hq : q.Prime) (hI : Ideal.absNorm I = q ^ k) {P : Ideal (𝓞 K11)}
    (hPm : P ∈ nf I) :
    P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := by
  have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero k hq.ne_zero) hI
  have hP := (Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hPm
  have hP0 : P ≠ ⊥ := by
    intro hPbot
    exact hI0 (le_antisymm (by simpa [hPbot] using hP.2) bot_le)
  haveI : P.IsPrime := hP.1
  haveI : NeZero P := ⟨hP0⟩
  have hNP : Ideal.absNorm P ∣ q ^ k := by
    simpa [hI] using (Ideal.absNorm_dvd_absNorm_of_le (I := P) (J := I) hP.2)
  have hNu : Ideal.absNorm (P.under ℤ) ∣ q ^ k :=
    dvd_trans (Int.absNorm_under_dvd_absNorm (S := 𝓞 K11) P) hNP
  have huprime : (Ideal.absNorm (P.under ℤ)).Prime := Nat.absNorm_under_prime (P := P)
  have huq : Ideal.absNorm (P.under ℤ) ∣ q := huprime.dvd_of_dvd_pow hNu
  have hu : Ideal.absNorm (P.under ℤ) = q :=
    (Nat.prime_dvd_prime_iff_eq huprime hq).mp huq
  exact ⟨by
    calc
      (Ideal.span ({(q : ℤ)} : Set ℤ)) =
          (Ideal.span ({(Ideal.absNorm (P.under ℤ) : ℤ)} : Set ℤ)) := by
        exact congrArg (fun t : ℤ => (Ideal.span ({(t)} : Set ℤ)))
          (congrArg (fun n : ℕ => (n : ℤ)) hu.symm)
      _ = P.under ℤ := (Int.liesOver_span_absNorm P).over⟩

/-- базовое разложение: все простые делители I (нормы q^k) равны P, N(P) = q^d:
I = P^c с d·c = k (счёт норм на мультимножестве делителей). -/
lemma eq_pow_of_single_factor {I : Ideal (𝓞 K11)} {q d k : ℕ} (hq : 1 < q)
    (P : Ideal (𝓞 K11)) (hPnorm : Ideal.absNorm P = q ^ d)
    (hI : Ideal.absNorm I = q ^ k)
    (hPm : ∀ Q ∈ nf I, Q = P) : ∃ c : ℕ, d * c = k ∧ I = P ^ c := by
  have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero k (by omega)) hI
  let M := nf I
  have hprod : M.prod = I := Ideal.prod_normalizedFactors_eq_self hI0
  have hN : ∀ Q ∈ M, Ideal.absNorm Q = q ^ d := by
    intro Q hQm
    rw [hPm Q hQm]
    exact hPnorm
  have hNprod : (M.map Ideal.absNorm).prod = (q ^ d) ^ M.card := by
    rw [multiset_prod_eq_pow_card (M := M.map Ideal.absNorm) (a := q ^ d)]
    · rw [Multiset.card_map]
    · intro y hy
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hN x hx
  have hpow : q ^ (d * M.card) = q ^ k := by
    calc
      q ^ (d * M.card) = (q ^ d) ^ M.card := by rw [pow_mul]
      _ = (M.map Ideal.absNorm).prod := hNprod.symm
      _ = Ideal.absNorm M.prod := by rw [← absNorm_multiset_prod M]
      _ = Ideal.absNorm I := by rw [hprod]
      _ = q ^ k := hI
  have hdc : d * M.card = k := (pow_right_injective₀ (by omega : 0 < q) (by omega : q ≠ 1)) hpow
  refine ⟨M.card, hdc, ?_⟩
  calc
    I = M.prod := hprod.symm
    _ = P ^ M.card := multiset_prod_eq_pow_card (M := M) (a := P) (fun Q hQm => hPm Q hQm)

/-- разветвлённый случай: единственный простой P (N(P) = q) над (q):
всякий идеал нормы q^k равен P^k. -/
lemma ideal_eq_pow_ramified {q k : ℕ} (hq : 1 < q) (P : Ideal (𝓞 K11))
    (hPnorm : Ideal.absNorm P = q) {I : Ideal (𝓞 K11)}
    (hI : Ideal.absNorm I = q ^ k) (hPm : ∀ Q ∈ nf I, Q = P) : I = P ^ k := by
  have hPnorm1 : Ideal.absNorm P = q ^ 1 := by simpa using hPnorm
  rcases eq_pow_of_single_factor (q := q) (d := 1) (k := k) hq P hPnorm1 hI hPm with ⟨c, hc, hIeq⟩
  have hck : c = k := by omega
  rw [hck] at hIeq
  exact hIeq

/-- инертный случай (N(P) = q²), чётная степень: идеал нормы q^{2j} равен P^j. -/
lemma ideal_eq_pow_inert_even {q j : ℕ} (hq : 1 < q) (P : Ideal (𝓞 K11))
    (hPnorm : Ideal.absNorm P = q ^ 2) {I : Ideal (𝓞 K11)}
    (hI : Ideal.absNorm I = q ^ (2 * j)) (hPm : ∀ Q ∈ nf I, Q = P) : I = P ^ j := by
  rcases eq_pow_of_single_factor (q := q) (d := 2) (k := 2 * j) hq P hPnorm hI hPm with ⟨c, hc, hIeq⟩
  have hcj : c = j := by omega
  rw [hcj] at hIeq
  exact hIeq

/-- инертный случай, нечётная степень: идеалов нормы q^{2j+1} нет. -/
lemma no_ideal_inert_odd {q j : ℕ} (hq : 1 < q) (P : Ideal (𝓞 K11))
    (hPnorm : Ideal.absNorm P = q ^ 2) {I : Ideal (𝓞 K11)}
    (hI : Ideal.absNorm I = q ^ (2 * j + 1)) (hPm : ∀ Q ∈ nf I, Q = P) : False := by
  rcases eq_pow_of_single_factor (q := q) (d := 2) (k := 2 * j + 1) hq P hPnorm hI hPm with ⟨c, hc, _⟩
  omega

/-- инертное простое q (единственный простой P над (q), N(P) = q²):
ровно один идеал нормы q^{2j}: P^j. -/
theorem aK_inert_pow {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 K11))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 K11)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (j : ℕ) :
    aK K11 (q ^ (2 * j)) = 1 := by
  unfold aK
  let S := {I : Ideal (𝓞 K11) // Ideal.absNorm I = q ^ (2 * j)}
  let Ij : S := ⟨P ^ j, by
    rw [map_pow, hPnorm]
    rw [pow_mul]⟩
  have hcov : ∀ I : S, I = Ij := by
    rintro ⟨I, hI⟩
    apply Subtype.ext
    have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero (2 * j) hq.ne_zero) hI
    have hPm : ∀ Q ∈ nf I, Q = P := by
      intro Q hQm
      exact hPcover Q
        ((Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hQm).1
        (liesOver_of_mem_nf_of_absNorm hq hI hQm)
    exact ideal_eq_pow_inert_even (q := q) (j := j) (prime_one_lt hq) P hPnorm hI hPm
  exact card_one_of_unique (x := Ij) hcov

/-- инертное простое q: идеалов нормы q^{2j+1} нет. -/
theorem aK_inert_pow_odd {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 K11))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 K11)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (j : ℕ) :
    aK K11 (q ^ (2 * j + 1)) = 0 := by
  unfold aK
  have hEmpty : IsEmpty {I : Ideal (𝓞 K11) // Ideal.absNorm I = q ^ (2 * j + 1)} := by
    refine ⟨fun I => ?_⟩
    rcases I with ⟨I, hI⟩
    have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero (2 * j + 1) hq.ne_zero) hI
    have hPm : ∀ Q ∈ nf I, Q = P := by
      intro Q hQm
      exact hPcover Q
        ((Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hQm).1
        (liesOver_of_mem_nf_of_absNorm hq hI hQm)
    exact no_ideal_inert_odd (q := q) (j := j) (prime_one_lt hq) P hPnorm hI hPm
  exact natCard_eq_zero_of_isEmpty hEmpty

/-- разветвлённое простое q (единственный простой P над (q), N(P) = q):
ровно один идеал нормы q^k: P^k (для всех k). -/
theorem aK_ramified_pow {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 K11))
    (hPnorm : Ideal.absNorm P = q)
    (hPcover : ∀ (Q : Ideal (𝓞 K11)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (k : ℕ) :
    aK K11 (q ^ k) = 1 := by
  unfold aK
  let S := {I : Ideal (𝓞 K11) // Ideal.absNorm I = q ^ k}
  let Ik : S := ⟨P ^ k, by
    rw [map_pow, hPnorm]⟩
  have hcov : ∀ I : S, I = Ik := by
    rintro ⟨I, hI⟩
    apply Subtype.ext
    have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero k hq.ne_zero) hI
    have hPm : ∀ Q ∈ nf I, Q = P := by
      intro Q hQm
      exact hPcover Q
        ((Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hQm).1
        (liesOver_of_mem_nf_of_absNorm hq hI hQm)
    exact ideal_eq_pow_ramified (q := q) (k := k) (prime_one_lt hq) P hPnorm hI hPm
  exact card_one_of_unique (x := Ik) hcov

-- =====================================================================
-- §7a. Конкретизация: q = 2 и q = 7 (инертны), q = 11 (разветвлено)
-- =====================================================================

/-- a_{2^{2j}}(K11) = 1: 2 инертно, N(P2KD) = 4 = 2². -/
theorem aK_K11_two_pow_even (j : ℕ) : aK K11 (2 ^ (2 * j)) = 1 :=
  aK_inert_pow (q := 2) (P := (P2KD : Ideal (𝓞 K11))) (by norm_num)
    (by norm_num [P2KD_norm]) (fun Q hQp hQl => primesOver_two_eq Q ⟨hQp, hQl⟩) j

/-- a_{2^{2j+1}}(K11) = 0 -/
theorem aK_K11_two_pow_odd (j : ℕ) : aK K11 (2 ^ (2 * j + 1)) = 0 :=
  aK_inert_pow_odd (q := 2) (P := (P2KD : Ideal (𝓞 K11))) (by norm_num)
    (by norm_num [P2KD_norm]) (fun Q hQp hQl => primesOver_two_eq Q ⟨hQp, hQl⟩) j

/-- a_4(K11) = 1 (k = 2 чётно: P2KD нормы 4 — единственный идеал нормы 4). -/
theorem aK_K11_four : aK K11 4 = 1 := by
  have h := aK_K11_two_pow_even 1
  norm_num at h
  exact h

/-- a_8(K11) = 0 (k = 3 нечётно: нет идеалов нормы 8). -/
theorem aK_K11_eight : aK K11 8 = 0 := by
  have h := aK_K11_two_pow_odd 1
  norm_num at h
  exact h

/-- a_{7^{2j}}(K11) = 1: 7 инертно, N(P7KD) = 49 = 7². -/
theorem aK_K11_seven_pow_even (j : ℕ) : aK K11 (7 ^ (2 * j)) = 1 :=
  aK_inert_pow (q := 7) (P := (P7KD : Ideal (𝓞 K11))) (by norm_num)
    (by norm_num [P7KD_norm]) (fun Q hQp hQl => primesOver_seven_eq Q ⟨hQp, hQl⟩) j

/-- a_{7^{2j+1}}(K11) = 0 -/
theorem aK_K11_seven_pow_odd (j : ℕ) : aK K11 (7 ^ (2 * j + 1)) = 0 :=
  aK_inert_pow_odd (q := 7) (P := (P7KD : Ideal (𝓞 K11))) (by norm_num)
    (by norm_num [P7KD_norm]) (fun Q hQp hQl => primesOver_seven_eq Q ⟨hQp, hQl⟩) j

/-- a_49(K11) = 1 (7²: единственный идеал P7KD нормы 49). -/
theorem aK_K11_fortyNine : aK K11 49 = 1 := by
  have h := aK_K11_seven_pow_even 1
  norm_num at h
  exact h

/-- a_343(K11) = 0 (7³: нет идеалов). -/
theorem aK_K11_343 : aK K11 343 = 0 := by
  have h := aK_K11_seven_pow_odd 1
  norm_num at h
  exact h

/-- a_{11^k}(K11) = 1 для всех k: 11 разветвлено, N(P11KD) = 11. -/
theorem aK_K11_eleven_pow (k : ℕ) : aK K11 (11 ^ k) = 1 :=
  aK_ramified_pow (q := 11) (P := (P11KD : Ideal (𝓞 K11))) (by norm_num)
    (by norm_num [P11KD_norm]) (fun Q hQp hQl => primesOver_eleven_eq Q ⟨hQp, hQl⟩) k

/-- a_121(K11) = 1 (11²: единственный идеал P11KD² нормы 121). -/
theorem aK_K11_121 : aK K11 121 = 1 := by
  have h := aK_K11_eleven_pow 2
  norm_num at h
  exact h

-- =====================================================================
-- §7b. ζ-коэффициенты и цели W-D2 (`localPowerCoeffGoal_K11`) для 2, 7, 11
-- =====================================================================

/-- общая ζ-форма для инертного q: zetaCoeff K11 (q^k) = (1+(−1)^k)/2
(1 при чётном k — единственный идеал, 0 при нечётном). -/
theorem zetaCoeff_inert_pow {q : ℕ} (hq : q.Prime) (P : Ideal (𝓞 K11))
    (hPnorm : Ideal.absNorm P = q ^ 2)
    (hPcover : ∀ (Q : Ideal (𝓞 K11)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P) (k : ℕ) :
    zetaCoeff K11 (q ^ k) = (1 + (-1 : ℂ) ^ k) / 2 := by
  unfold zetaCoeff
  rcases Nat.even_or_odd k with h | h
  · rcases h with ⟨j, hj⟩
    have hk : k = 2 * j := by omega
    rw [hk]
    rw [aK_inert_pow hq P hPnorm hPcover j]
    norm_num
  · rcases h with ⟨j, hj⟩
    rw [hj]
    rw [aK_inert_pow_odd hq P hPnorm hPcover j]
    norm_num
    have h1 : (-1 : ℂ) ^ (2 * j) = 1 := by
      rw [pow_mul]
      norm_num
    have hneg : (-1 : ℂ) ^ (2 * j + 1) = -1 := by
      rw [pow_succ, h1]
      norm_num
    rw [hneg]
    norm_num

/-- ζ-коэффициенты для q = 2: zetaCoeff K11 (2^k) = (1+(−1)^k)/2. -/
theorem zetaCoeff_K11_two_pow (k : ℕ) :
    zetaCoeff K11 (2 ^ k) = (1 + (-1 : ℂ) ^ k) / 2 :=
  zetaCoeff_inert_pow (q := 2) (P := (P2KD : Ideal (𝓞 K11))) (by norm_num)
    (by norm_num [P2KD_norm]) (fun Q hQp hQl => primesOver_two_eq Q ⟨hQp, hQl⟩) k

/-- ζ-коэффициенты для q = 7. -/
theorem zetaCoeff_K11_seven_pow (k : ℕ) :
    zetaCoeff K11 (7 ^ k) = (1 + (-1 : ℂ) ^ k) / 2 :=
  zetaCoeff_inert_pow (q := 7) (P := (P7KD : Ideal (𝓞 K11))) (by norm_num)
    (by norm_num [P7KD_norm]) (fun Q hQp hQl => primesOver_seven_eq Q ⟨hQp, hQl⟩) k

/-- ζ-коэффициенты для q = 11: zetaCoeff K11 (11^k) = 1. -/
theorem zetaCoeff_K11_eleven_pow (k : ℕ) : zetaCoeff K11 (11 ^ k) = (1 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K11_eleven_pow k]
  norm_num

/-- W-D2 для q = 2 (инертно, χ₁₁(2) = −1): a_{2^k} = 1+(−1)+…+(−1)^k
(= (1+(−1)^k)/2 — сумма по делителям 2^k через Σ_{i=0}^k χ(2)^i). -/
theorem localPowerCoeffGoal_K11_two : localPowerCoeffGoal_K11 2 := by
  intro hq k
  rw [zetaCoeff_K11_two_pow]
  rw [chiNat11_two]
  exact (sum_negOne_pow_range k).symm

/-- W-D2 для q = 7 (инертно, χ₁₁(7) = −1). -/
theorem localPowerCoeffGoal_K11_seven : localPowerCoeffGoal_K11 7 := by
  intro hq k
  rw [zetaCoeff_K11_seven_pow]
  rw [chiNat11_seven]
  exact (sum_negOne_pow_range k).symm

/-- W-D2 для q = 11 (разветвлено, χ₁₁(11) = 0): a_{11^k} = 1+0+…+0 = 1. -/
theorem localPowerCoeffGoal_K11_eleven : localPowerCoeffGoal_K11 11 := by
  intro hq k
  rw [zetaCoeff_K11_eleven_pow]
  rw [chiNat11_eleven]
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp

-- =====================================================================
-- §8. Расщепляющиеся q = 3, 5: идеалы нормы q² и q³
-- =====================================================================
--
-- Над расщепляющимся q ровно два простых идеала A, B (нормы q); идеалы нормы
-- q^k — произведения A^i·B^{k-i}, i = 0..k: q²: B², AB, A² (3 штуки);
-- q³: B³, AB², A²B, A³ (4 штуки). Различия кандидатов — сокращениями в моноиде
-- идеалов (`mul_left_cancel₀`/`mul_right_cancel₀`) + `pow_eq_imp_eq` (A^m = B^m,
-- A, B простые ⟹ A = B: включение A^m ⊆ B и простота B дают A ⊆ B и обратно).
--/

/-- X^m ⊆ X для m ≥ 1 -/
lemma pow_ideal_le_self {X : Ideal (𝓞 K11)} {m : ℕ} (hm : 1 ≤ m) : X ^ m ≤ X := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hm0 : m = 0
      · subst m
        simpa
      · have hm1 : 1 ≤ m := by omega
        calc
          X ^ (m + 1) ≤ X ^ m := by
            rw [pow_succ]
            exact Ideal.mul_le_left (I := X ^ m) (J := X)
          _ ≤ X := ih hm1

/-- P простой, m ≥ 1, X^m ⊆ P ⟹ X ⊆ P -/
lemma prime_le_of_pow_le {P X : Ideal (𝓞 K11)} (hP : P.IsPrime) {m : ℕ} (hm : 1 ≤ m)
    (h : X ^ m ≤ P) : X ≤ P := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hm0 : m = 0
      · subst m
        simpa using h
      · have hm1 : 1 ≤ m := by omega
        have h' : X ^ m * X ≤ P := by
          simpa [pow_succ] using h
        rcases (hP.mul_le).mp h' with hXm | hX
        · exact ih hm1 hXm
        · exact hX

/-- A^m = B^m (m ≥ 1) для простых A, B ⟹ A = B (через A^m ⊆ B и B^m ⊆ A). -/
lemma pow_eq_imp_eq {A B : Ideal (𝓞 K11)} (hApr : A.IsPrime) (hBpr : B.IsPrime)
    {m : ℕ} (hm : 1 ≤ m) (h : A ^ m = B ^ m) : A = B := by
  have hAB : A ≤ B := by
    refine prime_le_of_pow_le (P := B) (X := A) hBpr hm ?_
    calc
      A ^ m = B ^ m := h
      _ ≤ B := pow_ideal_le_self hm
  have hBA : B ≤ A := by
    refine prime_le_of_pow_le (P := A) (X := B) hApr hm ?_
    calc
      B ^ m = A ^ m := h.symm
      _ ≤ A := pow_ideal_le_self hm
  exact le_antisymm hAB hBA

/-- кандидаты A^i·B^{k-i} (i < j ≤ k) попарно различны при A ≠ B -/
lemma cand_pow_ne {A B : Ideal (𝓞 K11)} {i j k : ℕ} (hij : i < j) (hjk : j ≤ k)
    (hA0 : A ≠ ⊥) (hB0 : B ≠ ⊥) (hAB : A ≠ B) (hApr : A.IsPrime) (hBpr : B.IsPrime) :
    A ^ i * B ^ (k - i) ≠ A ^ j * B ^ (k - j) := by
  intro h
  have h1 : B ^ (k - i) = B ^ (k - j) * B ^ (j - i) := by
    rw [← pow_add]
    congr 1
    omega
  have h2 : A ^ j = A ^ i * A ^ (j - i) := by
    rw [← pow_add]
    congr 1
    omega
  have hEq' : (A ^ i * B ^ (j - i)) * B ^ (k - j) = (A ^ i * A ^ (j - i)) * B ^ (k - j) := by
    calc
      (A ^ i * B ^ (j - i)) * B ^ (k - j) = A ^ i * (B ^ (j - i) * B ^ (k - j)) := by
        rw [mul_assoc]
      _ = A ^ i * (B ^ (k - j) * B ^ (j - i)) := by
        rw [mul_comm (B ^ (j - i)) (B ^ (k - j))]
      _ = A ^ i * B ^ (k - i) := by
        rw [← h1]
      _ = A ^ j * B ^ (k - j) := h
      _ = (A ^ i * A ^ (j - i)) * B ^ (k - j) := by
        rw [← h2]
  have h3 : A ^ i * B ^ (j - i) = A ^ i * A ^ (j - i) :=
    mul_right_cancel₀ (pow_ne_zero (k - j) hB0) hEq'
  have h4 : B ^ (j - i) = A ^ (j - i) := mul_left_cancel₀ (pow_ne_zero i hA0) h3
  exact hAB (pow_eq_imp_eq hApr hBpr (by omega) h4.symm)

/-- норма A^i·B^j при нормах A = B = q равна q^{i+j} -/
lemma absNorm_pow_mul {A B : Ideal (𝓞 K11)} {q i j : ℕ} (hAn : Ideal.absNorm A = q)
    (hBn : Ideal.absNorm B = q) : Ideal.absNorm (A ^ i * B ^ j) = q ^ (i + j) := by
  rw [map_mul, map_pow, map_pow, hAn, hBn]
  rw [← pow_add]

/-- расщеплённый q, k = 2: всякий идеал нормы q² — это A², A·B или B². -/
lemma eq_sq_candidates {I : Ideal (𝓞 K11)} {q : ℕ} (hq : 1 < q)
    (A B : Ideal (𝓞 K11)) (hAnorm : Ideal.absNorm A = q) (hBnorm : Ideal.absNorm B = q)
    (hI : Ideal.absNorm I = q ^ 2)
    (hM : ∀ Q ∈ nf I, Q = A ∨ Q = B) :
    I = A ^ 2 ∨ I = A * B ∨ I = B ^ 2 := by
  have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero 2 (by omega)) hI
  have hI1 : I ≠ ⊤ := ne_top_of_absNorm (by
    have hq2 : 2 ≤ q := by omega
    have hq4 : 4 ≤ q ^ 2 := by simpa [pow_two] using (Nat.mul_le_mul hq2 hq2)
    omega) hI
  let M := nf I
  have hprod : M.prod = I := Ideal.prod_normalizedFactors_eq_self hI0
  have hN : ∀ Q ∈ M, Ideal.absNorm Q = q := by
    intro Q hQm
    rcases hM Q hQm with hQa | hQb
    · rw [hQa]
      exact hAnorm
    · rw [hQb]
      exact hBnorm
  have hNprod : (M.map Ideal.absNorm).prod = q ^ M.card := by
    rw [multiset_prod_eq_pow_card (M := M.map Ideal.absNorm) (a := q)]
    · rw [Multiset.card_map]
    · intro y hy
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hN x hx
  have hpow : q ^ M.card = q ^ 2 := by
    calc
      q ^ M.card = (M.map Ideal.absNorm).prod := hNprod.symm
      _ = Ideal.absNorm M.prod := by rw [← absNorm_multiset_prod M]
      _ = Ideal.absNorm I := by rw [hprod]
      _ = q ^ 2 := hI
  have hcard : M.card = 2 := (pow_right_injective₀ (by omega : 0 < q) (by omega : q ≠ 1)) hpow
  rcases Multiset.card_eq_two.mp hcard with ⟨Q1, Q2, hM2⟩
  have hQ1 : Q1 = A ∨ Q1 = B := hM Q1 (by
    change Q1 ∈ M
    rw [hM2]
    simp)
  have hQ2 : Q2 = A ∨ Q2 = B := hM Q2 (by
    change Q2 ∈ M
    rw [hM2]
    simp)
  rcases hQ1 with hQ1a | hQ1b <;> rcases hQ2 with hQ2a | hQ2b
  · left
    calc
      I = M.prod := hprod.symm
      _ = ({Q1, Q2} : Multiset (Ideal (𝓞 K11))).prod := by rw [hM2]
      _ = Q1 * Q2 := by simp
      _ = A ^ 2 := by rw [hQ1a, hQ2a]; ring
  · right; left
    calc
      I = M.prod := hprod.symm
      _ = ({Q1, Q2} : Multiset (Ideal (𝓞 K11))).prod := by rw [hM2]
      _ = Q1 * Q2 := by simp
      _ = A * B := by rw [hQ1a, hQ2b]
  · right; left
    calc
      I = M.prod := hprod.symm
      _ = ({Q1, Q2} : Multiset (Ideal (𝓞 K11))).prod := by rw [hM2]
      _ = Q1 * Q2 := by simp
      _ = B * A := by rw [hQ1b, hQ2a]
      _ = A * B := by rw [mul_comm]
  · right; right
    calc
      I = M.prod := hprod.symm
      _ = ({Q1, Q2} : Multiset (Ideal (𝓞 K11))).prod := by rw [hM2]
      _ = Q1 * Q2 := by simp
      _ = B ^ 2 := by rw [hQ1b, hQ2b]; ring

/-- произведение трёх элементов из {A, B} — одна из четырёх степеней -/
private lemma mul3_cases {A B Q1 Q2 Q3 : Ideal (𝓞 K11)}
    (h1 : Q1 = A ∨ Q1 = B) (h2 : Q2 = A ∨ Q2 = B) (h3 : Q3 = A ∨ Q3 = B) :
    Q1 * Q2 * Q3 = B ^ 3 ∨ Q1 * Q2 * Q3 = A * B ^ 2 ∨
      Q1 * Q2 * Q3 = A ^ 2 * B ∨ Q1 * Q2 * Q3 = A ^ 3 := by
  rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b <;> rcases h3 with h3a | h3b
  · right; right; right
    rw [h1a, h2a, h3a]
    ring
  · right; right; left
    rw [h1a, h2a, h3b]
    ring
  · right; right; left
    rw [h1a, h2b, h3a]
    ring
  · right; left
    rw [h1a, h2b, h3b]
    ring
  · right; right; left
    rw [h1b, h2a, h3a]
    ring
  · right; left
    rw [h1b, h2a, h3b]
    ring
  · right; left
    rw [h1b, h2b, h3a]
    ring
  · left
    rw [h1b, h2b, h3b]
    ring

/-- расщеплённый q, k = 3: всякий идеал нормы q³ — это B³, A·B², A²·B или A³. -/
lemma eq_cube_candidates {I : Ideal (𝓞 K11)} {q : ℕ} (hq : 1 < q)
    (A B : Ideal (𝓞 K11)) (hAnorm : Ideal.absNorm A = q) (hBnorm : Ideal.absNorm B = q)
    (hI : Ideal.absNorm I = q ^ 3)
    (hM : ∀ Q ∈ nf I, Q = A ∨ Q = B) :
    I = B ^ 3 ∨ I = A * B ^ 2 ∨ I = A ^ 2 * B ∨ I = A ^ 3 := by
  have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero 3 (by omega)) hI
  let M := nf I
  have hprod : M.prod = I := Ideal.prod_normalizedFactors_eq_self hI0
  have hN : ∀ Q ∈ M, Ideal.absNorm Q = q := by
    intro Q hQm
    rcases hM Q hQm with hQa | hQb
    · rw [hQa]
      exact hAnorm
    · rw [hQb]
      exact hBnorm
  have hNprod : (M.map Ideal.absNorm).prod = q ^ M.card := by
    rw [multiset_prod_eq_pow_card (M := M.map Ideal.absNorm) (a := q)]
    · rw [Multiset.card_map]
    · intro y hy
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hN x hx
  have hpow : q ^ M.card = q ^ 3 := by
    calc
      q ^ M.card = (M.map Ideal.absNorm).prod := hNprod.symm
      _ = Ideal.absNorm M.prod := by rw [← absNorm_multiset_prod M]
      _ = Ideal.absNorm I := by rw [hprod]
      _ = q ^ 3 := hI
  have hcard : M.card = 3 := (pow_right_injective₀ (by omega : 0 < q) (by omega : q ≠ 1)) hpow
  rcases Multiset.card_eq_three.mp hcard with ⟨Q1, Q2, Q3, hM3⟩
  have hQ1 : Q1 = A ∨ Q1 = B := hM Q1 (by
    change Q1 ∈ M
    rw [hM3]
    simp)
  have hQ2 : Q2 = A ∨ Q2 = B := hM Q2 (by
    change Q2 ∈ M
    rw [hM3]
    simp)
  have hQ3 : Q3 = A ∨ Q3 = B := hM Q3 (by
    change Q3 ∈ M
    rw [hM3]
    simp)
  rcases mul3_cases hQ1 hQ2 hQ3 with hc | hc | hc | hc
  · left
    calc
      I = M.prod := hprod.symm
      _ = ({Q1, Q2, Q3} : Multiset (Ideal (𝓞 K11))).prod := by rw [hM3]
      _ = Q1 * (Q2 * Q3) := by simp
      _ = Q1 * Q2 * Q3 := by rw [mul_assoc]
      _ = B ^ 3 := hc
  · right; left
    calc
      I = M.prod := hprod.symm
      _ = ({Q1, Q2, Q3} : Multiset (Ideal (𝓞 K11))).prod := by rw [hM3]
      _ = Q1 * (Q2 * Q3) := by simp
      _ = Q1 * Q2 * Q3 := by rw [mul_assoc]
      _ = A * B ^ 2 := hc
  · right; right; left
    calc
      I = M.prod := hprod.symm
      _ = ({Q1, Q2, Q3} : Multiset (Ideal (𝓞 K11))).prod := by rw [hM3]
      _ = Q1 * (Q2 * Q3) := by simp
      _ = Q1 * Q2 * Q3 := by rw [mul_assoc]
      _ = A ^ 2 * B := hc
  · right; right; right
    calc
      I = M.prod := hprod.symm
      _ = ({Q1, Q2, Q3} : Multiset (Ideal (𝓞 K11))).prod := by rw [hM3]
      _ = Q1 * (Q2 * Q3) := by simp
      _ = Q1 * Q2 * Q3 := by rw [mul_assoc]
      _ = A ^ 3 := hc

/-- расщеплённое q: ровно три идеала нормы q²: B², A·B, A². -/
theorem aK_split_sq {q : ℕ} (hq : q.Prime) (A B : Ideal (𝓞 K11))
    (hAnorm : Ideal.absNorm A = q) (hBnorm : Ideal.absNorm B = q)
    (hAB : A ≠ B) (hApr : A.IsPrime) (hBpr : B.IsPrime)
    (hcover : ∀ (Q : Ideal (𝓞 K11)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = A ∨ Q = B) :
    aK K11 (q ^ 2) = 3 := by
  unfold aK
  classical
  let S := {I : Ideal (𝓞 K11) // Ideal.absNorm I = q ^ 2}
  letI : Fintype S := Set.Finite.fintype (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K11) (q ^ 2))
  let I0 : S := ⟨B ^ 2, by simpa using (absNorm_pow_mul hAnorm hBnorm (i := 0) (j := 2))⟩
  let I1 : S := ⟨A * B, by simpa using (absNorm_pow_mul hAnorm hBnorm (i := 1) (j := 1))⟩
  let I2 : S := ⟨A ^ 2, by simpa using (absNorm_pow_mul hAnorm hBnorm (i := 2) (j := 0))⟩
  have hA0 : A ≠ ⊥ := ne_bot_of_absNorm hq.ne_zero hAnorm
  have hB0 : B ≠ ⊥ := ne_bot_of_absNorm hq.ne_zero hBnorm
  have hd01 : I0 ≠ I1 := by
    intro h
    exact (cand_pow_ne (i := 0) (j := 1) (k := 2) (by omega) (by omega) hA0 hB0 hAB hApr hBpr)
      (by simpa [I0, I1, pow_zero, pow_one, one_mul] using congrArg Subtype.val h)
  have hd02 : I0 ≠ I2 := by
    intro h
    exact (cand_pow_ne (i := 0) (j := 2) (k := 2) (by omega) (by omega) hA0 hB0 hAB hApr hBpr)
      (by simpa [I0, I2, pow_zero, pow_one, one_mul] using congrArg Subtype.val h)
  have hd12 : I1 ≠ I2 := by
    intro h
    exact (cand_pow_ne (i := 1) (j := 2) (k := 2) (by omega) (by omega) hA0 hB0 hAB hApr hBpr)
      (by simpa [I1, I2, pow_zero, pow_one, one_mul] using congrArg Subtype.val h)
  have hcov : ∀ I : S, I = I0 ∨ I = I1 ∨ I = I2 := by
    rintro ⟨I, hI⟩
    have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero 2 hq.ne_zero) hI
    have hI1 : I ≠ ⊤ := ne_top_of_absNorm (pow_two_ne_one hq) hI
    have hPm : ∀ Q ∈ nf I, Q = A ∨ Q = B := by
      intro Q hQm
      exact hcover Q
        ((Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hQm).1
        (liesOver_of_mem_nf_of_absNorm hq hI hQm)
    have hc := eq_sq_candidates (q := q) (prime_one_lt hq) A B hAnorm hBnorm hI hPm
    rcases hc with hA2 | hAB | hB2
    · right; right
      apply Subtype.ext
      exact hA2
    · right; left
      apply Subtype.ext
      exact hAB
    · left
      apply Subtype.ext
      exact hB2
  have hcount : Nat.card S = 3 := by
    rw [Nat.card_eq_fintype_card]
    change (Finset.univ : Finset S).card = 3
    have huniv : (Finset.univ : Finset S) = {I0, I1, I2} := by
      ext w
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hcov w
    rw [huniv]
    simp [hd01, hd02, hd12]
  exact hcount

/-- расщеплённое q: ровно четыре идеала нормы q³: B³, A·B², A²·B, A³. -/
theorem aK_split_cube {q : ℕ} (hq : q.Prime) (A B : Ideal (𝓞 K11))
    (hAnorm : Ideal.absNorm A = q) (hBnorm : Ideal.absNorm B = q)
    (hAB : A ≠ B) (hApr : A.IsPrime) (hBpr : B.IsPrime)
    (hcover : ∀ (Q : Ideal (𝓞 K11)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = A ∨ Q = B) :
    aK K11 (q ^ 3) = 4 := by
  unfold aK
  classical
  let S := {I : Ideal (𝓞 K11) // Ideal.absNorm I = q ^ 3}
  letI : Fintype S := Set.Finite.fintype (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K11) (q ^ 3))
  let I0 : S := ⟨B ^ 3, by simpa using (absNorm_pow_mul hAnorm hBnorm (i := 0) (j := 3))⟩
  let I1 : S := ⟨A * B ^ 2, by simpa using (absNorm_pow_mul hAnorm hBnorm (i := 1) (j := 2))⟩
  let I2 : S := ⟨A ^ 2 * B, by simpa using (absNorm_pow_mul hAnorm hBnorm (i := 2) (j := 1))⟩
  let I3 : S := ⟨A ^ 3, by simpa using (absNorm_pow_mul hAnorm hBnorm (i := 3) (j := 0))⟩
  have hA0 : A ≠ ⊥ := ne_bot_of_absNorm hq.ne_zero hAnorm
  have hB0 : B ≠ ⊥ := ne_bot_of_absNorm hq.ne_zero hBnorm
  have hd01 : I0 ≠ I1 := by
    intro h
    exact (cand_pow_ne (i := 0) (j := 1) (k := 3) (by omega) (by omega) hA0 hB0 hAB hApr hBpr)
      (by simpa [I0, I1, pow_zero, pow_one, one_mul] using congrArg Subtype.val h)
  have hd02 : I0 ≠ I2 := by
    intro h
    exact (cand_pow_ne (i := 0) (j := 2) (k := 3) (by omega) (by omega) hA0 hB0 hAB hApr hBpr)
      (by simpa [I0, I2, pow_zero, pow_one, one_mul] using congrArg Subtype.val h)
  have hd03 : I0 ≠ I3 := by
    intro h
    exact (cand_pow_ne (i := 0) (j := 3) (k := 3) (by omega) (by omega) hA0 hB0 hAB hApr hBpr)
      (by simpa [I0, I3, pow_zero, pow_one, one_mul] using congrArg Subtype.val h)
  have hd12 : I1 ≠ I2 := by
    intro h
    exact (cand_pow_ne (i := 1) (j := 2) (k := 3) (by omega) (by omega) hA0 hB0 hAB hApr hBpr)
      (by simpa [I1, I2, pow_zero, pow_one, one_mul] using congrArg Subtype.val h)
  have hd13 : I1 ≠ I3 := by
    intro h
    exact (cand_pow_ne (i := 1) (j := 3) (k := 3) (by omega) (by omega) hA0 hB0 hAB hApr hBpr)
      (by simpa [I1, I3, pow_zero, pow_one, one_mul] using congrArg Subtype.val h)
  have hd23 : I2 ≠ I3 := by
    intro h
    exact (cand_pow_ne (i := 2) (j := 3) (k := 3) (by omega) (by omega) hA0 hB0 hAB hApr hBpr)
      (by simpa [I2, I3, pow_zero, pow_one, one_mul] using congrArg Subtype.val h)
  have hcov : ∀ I : S, I = I0 ∨ I = I1 ∨ I = I2 ∨ I = I3 := by
    rintro ⟨I, hI⟩
    have hI0 : I ≠ ⊥ := ne_bot_of_absNorm (pow_ne_zero 3 hq.ne_zero) hI
    have hPm : ∀ Q ∈ nf I, Q = A ∨ Q = B := by
      intro Q hQm
      exact hcover Q
        ((Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hQm).1
        (liesOver_of_mem_nf_of_absNorm hq hI hQm)
    have hc := eq_cube_candidates (q := q) (prime_one_lt hq) A B hAnorm hBnorm hI hPm
    rcases hc with hB3 | hAB2 | hA2B | hA3
    · left
      apply Subtype.ext
      exact hB3
    · right; left
      apply Subtype.ext
      exact hAB2
    · right; right; left
      apply Subtype.ext
      exact hA2B
    · right; right; right
      apply Subtype.ext
      exact hA3
  have hcount : Nat.card S = 4 := by
    rw [Nat.card_eq_fintype_card]
    change (Finset.univ : Finset S).card = 4
    have huniv : (Finset.univ : Finset S) = {I0, I1, I2, I3} := by
      ext w
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hcov w
    rw [huniv]
    simp [hd01, hd02, hd03, hd12, hd13, hd23]
  exact hcount

-- =====================================================================
-- §8a. Конкретизация: q = 3 (9 = 3, 27 = 4) и q = 5 (25 = 3)
-- =====================================================================

/-- IsPrime-свидетель для простого идеала над q из KD-классификации -/
lemma isPrime_of_primesOver {q : ℕ} (Q : (Ideal.span ({(q : ℤ)} : Set ℤ)).primesOver (𝓞 K11)) :
    (Q : Ideal (𝓞 K11)).IsPrime := Q.2.1

/-- a_9(K11) = 3: 3 расщепляется (3 = k+1 при k = 2): идеалы 9: P3a², (3), P3b². -/
theorem aK_K11_nine : aK K11 9 = 3 := by
  have h := aK_split_sq (q := 3) (A := (P3aKD : Ideal (𝓞 K11))) (B := (P3bKD : Ideal (𝓞 K11)))
    (by norm_num) P3aKD_norm P3bKD_norm P3aKD_ne_P3bKD
    (isPrime_of_primesOver P3aKD) (isPrime_of_primesOver P3bKD)
    (fun Q hQp hQl => primesOver_three_eq Q ⟨hQp, hQl⟩)
  norm_num at h
  exact h

/-- a_27(K11) = 4: идеалы нормы 27: P3a³, P3a²P3b, P3aP3b², P3b³. -/
theorem aK_K11_twentyseven : aK K11 27 = 4 := by
  have h := aK_split_cube (q := 3) (A := (P3aKD : Ideal (𝓞 K11))) (B := (P3bKD : Ideal (𝓞 K11)))
    (by norm_num) P3aKD_norm P3bKD_norm P3aKD_ne_P3bKD
    (isPrime_of_primesOver P3aKD) (isPrime_of_primesOver P3bKD)
    (fun Q hQp hQl => primesOver_three_eq Q ⟨hQp, hQl⟩)
  norm_num at h
  exact h

/-- a_25(K11) = 3: 5 расщепляется (k = 2). -/
theorem aK_K11_twentyfive : aK K11 25 = 3 := by
  have h := aK_split_sq (q := 5) (A := (P5aKD : Ideal (𝓞 K11))) (B := (P5bKD : Ideal (𝓞 K11)))
    (by norm_num) P5aKD_norm P5bKD_norm P5aKD_ne_P5bKD
    (isPrime_of_primesOver P5aKD) (isPrime_of_primesOver P5bKD)
    (fun Q hQp hQl => primesOver_five_eq Q ⟨hQp, hQl⟩)
  norm_num at h
  exact h

/-- ζ-коэффициент: zetaCoeff K11 9 = 3. -/
theorem zetaCoeff_K11_nine : zetaCoeff K11 9 = (3 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K11_nine]
  norm_num

/-- ζ-коэффициент: zetaCoeff K11 27 = 4. -/
theorem zetaCoeff_K11_twentyseven : zetaCoeff K11 27 = (4 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K11_twentyseven]
  norm_num

/-- ζ-коэффициент: zetaCoeff K11 25 = 3. -/
theorem zetaCoeff_K11_twentyfive : zetaCoeff K11 25 = (3 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K11_twentyfive]
  norm_num

/-- локальный степенной фактор при k = 2 для расщепляющегося q = 3:
a_9 = 1 + χ₁₁(3) + χ₁₁(3)² = 3. -/
theorem localPowerFactor_K11_9 : zetaCoeff K11 9 = 1 + chiNat 11 3 + chiNat 11 3 ^ 2 := by
  rw [zetaCoeff_K11_nine, chiNat11_three]
  norm_num

/-- локальный степенной фактор при k = 3 для расщепляющегося q = 3:
a_27 = 1 + χ₁₁(3) + χ₁₁(3)² + χ₁₁(3)³ = 4. -/
theorem localPowerFactor_K11_27 :
    zetaCoeff K11 27 = 1 + chiNat 11 3 + chiNat 11 3 ^ 2 + chiNat 11 3 ^ 3 := by
  rw [zetaCoeff_K11_twentyseven, chiNat11_three]
  norm_num

/-- локальный степенной фактор при k = 2 для расщепляющегося q = 5:
a_25 = 1 + χ₁₁(5) + χ₁₁(5)² = 3. -/
theorem localPowerFactor_K11_25 : zetaCoeff K11 25 = 1 + chiNat 11 5 + chiNat 11 5 ^ 2 := by
  rw [zetaCoeff_K11_twentyfive, chiNat11_five]
  norm_num

end PowerCoeff

-- =====================================================================
-- §9. ЗАВЕРШЕНИЕ W-D2 (последний кирпич): мультипликативность χ₁₁ и
-- ОБЩИЕ формулы a_{q^k} для расщепляющихся q = 3, 5 (namespace AnalyticCoeff)
-- =====================================================================
--
-- Новые БЕЗУСЛОВНЫЕ результаты этого блока:
--   * chiNat11_mul:          χ₁₁(mn) = χ₁₁(m)·χ₁₁(n) (полная мультипликативность);
--   * aK_split_pow:          расщепляющееся простое q: a_{q^k} = k+1 для ВСЕХ k
--                            (обобщение aK_split_sq/aK_split_cube, k = 2, 3);
--   * aK_K11_three_pow/five_pow: конкретизация для q = 3, 5;
--   * §10: aK_mul_of_coprime — мультипликативность a_n по взаимно простым.
-- Полная сборка coeffIdentityK11 (∀ n ≠ 0: a_n = Σ_{d | n} χ₁₁(d)) здесь
-- НЕ доведена: для произвольного n требуется классификация простых идеалов
-- над КАЖДЫМ рациональным простым p (расщепление/инерция p связаны с χ₁₁(p);
-- для p ∉ {2,3,5,7,11} это квадратичная взаимность — вне скоупа файла).

/-- полная мультипликативность χ₁₁: χ₁₁(mn) = χ₁₁(m)·χ₁₁(n) (квадратичный
характер — гомоморфизм с нулём: χ₁₁ обнуляется на кратных 11). -/
lemma chiNat11_mul (m n : ℕ) : chiNat 11 (m * n) = chiNat 11 m * chiNat 11 n := by
  simp only [chiNat, Nat.cast_mul]
  exact map_mul (AnalyticL.chi_p 11) (m : ZMod 11) (n : ZMod 11)

/-- мультимножество идеалов, все элементы которого равны A или B:
произведение = A^i·B^{(card−i)} для некоторого i ≤ card. -/
lemma multiset_prod_two_color {M : Multiset (Ideal (𝓞 K11))} {A B : Ideal (𝓞 K11)}
    (hM : ∀ Q ∈ M, Q = A ∨ Q = B) :
    ∃ i ≤ M.card, M.prod = A ^ i * B ^ (M.card - i) := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons Q s ih =>
      have hQs : Q = A ∨ Q = B := hM Q (by simp)
      have hcard : (Q ::ₘ s).card = s.card + 1 := by simp
      rcases hQs with hQA | hQB
      · rcases ih (fun y hy => hM y (by simp [hy])) with ⟨i, hi, hs⟩
        refine ⟨i + 1, ?_, ?_⟩
        · simp
          omega
        · have hE : s.card - i = (s.card + 1) - (i + 1) := by omega
          have ha : A * A ^ i = A ^ (i + 1) := (pow_succ' A i).symm
          calc
            (Q ::ₘ s).prod = Q * s.prod := by rw [Multiset.prod_cons]
            _ = A * (A ^ i * B ^ (s.card - i)) := by rw [hQA, hs]
            _ = A * A ^ i * B ^ (s.card - i) := by rw [mul_assoc]
            _ = A ^ (i + 1) * B ^ (s.card - i) := by rw [ha]
            _ = A ^ (i + 1) * B ^ ((s.card + 1) - (i + 1)) := by rw [hE]
            _ = A ^ (i + 1) * B ^ ((Q ::ₘ s).card - (i + 1)) := by rw [← hcard]
      · rcases ih (fun y hy => hM y (by simp [hy])) with ⟨i, hi, hs⟩
        refine ⟨i, ?_, ?_⟩
        · simp
          omega
        · have hE : (s.card - i) + 1 = (s.card + 1) - i := by omega
          have hb : B * B ^ (s.card - i) = B ^ ((s.card - i) + 1) :=
            (pow_succ' B (s.card - i)).symm
          calc
            (Q ::ₘ s).prod = Q * s.prod := by rw [Multiset.prod_cons]
            _ = B * (A ^ i * B ^ (s.card - i)) := by rw [hQB, hs]
            _ = A ^ i * (B * B ^ (s.card - i)) := by ac_rfl
            _ = A ^ i * B ^ ((s.card - i) + 1) := by rw [hb]
            _ = A ^ i * B ^ ((s.card + 1) - i) := by rw [hE]
            _ = A ^ i * B ^ ((Q ::ₘ s).card - i) := by rw [← hcard]

/-- расщеплённое q: идеал I нормы q^k с простыми делителями ⊆ {A, B}
равен A^i·B^{k−i} для некоторого i ≤ k (покрытие кандидатами). -/
lemma eq_pow_mul_candidates {I : Ideal (𝓞 K11)} {q k : ℕ} (hq : 1 < q)
    (A B : Ideal (𝓞 K11)) (hAnorm : Ideal.absNorm A = q) (hBnorm : Ideal.absNorm B = q)
    (hI : Ideal.absNorm I = q ^ k)
    (hM : ∀ Q ∈ PowerCoeff.nf I, Q = A ∨ Q = B) :
    ∃ i ≤ k, I = A ^ i * B ^ (k - i) := by
  by_cases hk0 : k = 0
  · subst k
    have hI1 : I = ⊤ := Ideal.absNorm_eq_one_iff.mp hI
    refine ⟨0, by simp, ?_⟩
    simp [hI1]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hI0 : I ≠ ⊥ := PowerCoeff.ne_bot_of_absNorm (pow_ne_zero k (by omega)) hI
    let M := PowerCoeff.nf I
    have hprod : M.prod = I := Ideal.prod_normalizedFactors_eq_self hI0
    rcases multiset_prod_two_color (M := M) (A := A) (B := B) hM with ⟨i, hi, hMprod⟩
    have hN : ∀ Q ∈ M, Ideal.absNorm Q = q := by
      intro Q hQm
      rcases hM Q hQm with hQA | hQB
      · rw [hQA]
        exact hAnorm
      · rw [hQB]
        exact hBnorm
    have hNprod : (M.map Ideal.absNorm).prod = q ^ M.card := by
      rw [PowerCoeff.multiset_prod_eq_pow_card (M := M.map Ideal.absNorm) (a := q)]
      · rw [Multiset.card_map]
      · intro y hy
        rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact hN x hx
    have hpow : q ^ M.card = q ^ k := by
      calc
        q ^ M.card = (M.map Ideal.absNorm).prod := hNprod.symm
        _ = Ideal.absNorm M.prod := by rw [← PowerCoeff.absNorm_multiset_prod M]
        _ = Ideal.absNorm I := by rw [hprod]
        _ = q ^ k := hI
    have hcard : M.card = k := (pow_right_injective₀ (by omega : 0 < q) (by omega : q ≠ 1)) hpow
    refine ⟨i, by omega, ?_⟩
    calc
      I = M.prod := hprod.symm
      _ = A ^ i * B ^ (M.card - i) := hMprod
      _ = A ^ i * B ^ (k - i) := by rw [hcard]

/-- расщеплённое простое q (два простых идеала A, B нормы q, A ≠ B):
ровно k+1 идеалов нормы q^k — A^i·B^{k−i}, i = 0..k. -/
theorem aK_split_pow {q : ℕ} (hq : q.Prime) (A B : Ideal (𝓞 K11))
    (hAnorm : Ideal.absNorm A = q) (hBnorm : Ideal.absNorm B = q)
    (hAB : A ≠ B) (hApr : A.IsPrime) (hBpr : B.IsPrime)
    (hcover : ∀ (Q : Ideal (𝓞 K11)), Q.IsPrime →
      Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = A ∨ Q = B) (k : ℕ) :
    aK K11 (q ^ k) = k + 1 := by
  unfold aK
  classical
  let S := {I : Ideal (𝓞 K11) // Ideal.absNorm I = q ^ k}
  have hA0 : A ≠ ⊥ := PowerCoeff.ne_bot_of_absNorm hq.ne_zero hAnorm
  have hB0 : B ≠ ⊥ := PowerCoeff.ne_bot_of_absNorm hq.ne_zero hBnorm
  let cand : Fin (k + 1) → S := fun i =>
    ⟨A ^ i.val * B ^ (k - i.val), by
      have hik : i.val ≤ k := Nat.le_of_lt_succ i.isLt
      calc
        Ideal.absNorm (A ^ i.val * B ^ (k - i.val)) = q ^ (i.val + (k - i.val)) :=
          PowerCoeff.absNorm_pow_mul hAnorm hBnorm (i := i.val) (j := (k - i.val))
        _ = q ^ k := by
          congr 1
          omega⟩
  have hcov : ∀ w : S, ∃ i : Fin (k + 1), w = cand i := by
    rintro ⟨I, hI⟩
    have hI0 : I ≠ ⊥ := PowerCoeff.ne_bot_of_absNorm (pow_ne_zero k hq.ne_zero) hI
    have hPm : ∀ Q ∈ PowerCoeff.nf I, Q = A ∨ Q = B := by
      intro Q hQm
      exact hcover Q
        ((Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hQm).1
        (PowerCoeff.liesOver_of_mem_nf_of_absNorm hq hI hQm)
    rcases eq_pow_mul_candidates (q := q) (k := k) (PowerCoeff.prime_one_lt hq) A B hAnorm
      hBnorm hI hPm with ⟨i, hik, hIeq⟩
    refine ⟨⟨i, by omega⟩, ?_⟩
    apply Subtype.ext
    exact hIeq
  have hcand_inj : Function.Injective cand := by
    intro i j hij
    by_contra hne
    have hvne : i.val ≠ j.val := by
      intro hv
      exact hne (Fin.ext hv)
    have hval : A ^ i.val * B ^ (k - i.val) = A ^ j.val * B ^ (k - j.val) := by
      exact congrArg Subtype.val hij
    have hik : i.val ≤ k := Nat.le_of_lt_succ i.isLt
    have hjk : j.val ≤ k := Nat.le_of_lt_succ j.isLt
    by_cases hlt : i.val < j.val
    · exact False.elim (PowerCoeff.cand_pow_ne (i := i.val) (j := j.val) (k := k) hlt hjk hA0
        hB0 hAB hApr hBpr hval)
    · have hgt : j.val < i.val := by omega
      exact False.elim (PowerCoeff.cand_pow_ne (i := j.val) (j := i.val) (k := k) hgt hik hA0
        hB0 hAB hApr hBpr hval.symm)
  let e : S ≃ Fin (k + 1) :=
    { toFun := fun w => Classical.choose (hcov w)
      invFun := cand
      left_inv := by
        intro w
        exact (Classical.choose_spec (hcov w)).symm
      right_inv := by
        intro i
        exact hcand_inj ((Classical.choose_spec (hcov (cand i))).symm) }
  calc
    aK K11 (q ^ k) = Nat.card S := by rfl
    _ = Nat.card (Fin (k + 1)) := Nat.card_congr e
    _ = k + 1 := by
      rw [Nat.card_eq_fintype_card]
      simp

/-- a_{3^k}(K11) = k+1: 3 расщепляется, χ₁₁(3) = 1 (общий k). -/
theorem aK_K11_three_pow (k : ℕ) : aK K11 (3 ^ k) = k + 1 :=
  aK_split_pow (q := 3) (A := (P3aKD : Ideal (𝓞 K11))) (B := (P3bKD : Ideal (𝓞 K11)))
    (by norm_num) P3aKD_norm P3bKD_norm P3aKD_ne_P3bKD
    (PowerCoeff.isPrime_of_primesOver P3aKD) (PowerCoeff.isPrime_of_primesOver P3bKD)
    (fun Q hQp hQl => primesOver_three_eq Q ⟨hQp, hQl⟩) k

/-- a_{5^k}(K11) = k+1: 5 расщепляется, χ₁₁(5) = 1 (общий k). -/
theorem aK_K11_five_pow (k : ℕ) : aK K11 (5 ^ k) = k + 1 :=
  aK_split_pow (q := 5) (A := (P5aKD : Ideal (𝓞 K11))) (B := (P5bKD : Ideal (𝓞 K11)))
    (by norm_num) P5aKD_norm P5bKD_norm P5aKD_ne_P5bKD
    (PowerCoeff.isPrime_of_primesOver P5aKD) (PowerCoeff.isPrime_of_primesOver P5bKD)
    (fun Q hQp hQl => primesOver_five_eq Q ⟨hQp, hQl⟩) k

/-- ζ-коэффициент: zetaCoeff K11 (3^k) = k+1. -/
theorem zetaCoeff_K11_three_pow (k : ℕ) : zetaCoeff K11 (3 ^ k) = (k + 1 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K11_three_pow]
  simp

/-- ζ-коэффициент: zetaCoeff K11 (5^k) = k+1. -/
theorem zetaCoeff_K11_five_pow (k : ℕ) : zetaCoeff K11 (5 ^ k) = (k + 1 : ℂ) := by
  unfold zetaCoeff
  rw [aK_K11_five_pow]
  simp

-- =====================================================================
-- §10. МУЛЬТИПЛИКАТИВНОСТЬ a_n: gcd(m,n) = 1 ⟹ a_{m·n} = a_m · a_n
-- =====================================================================
--
-- Биекция: идеал I нормы m·n однозначно расщепляется в J·K, где J —
-- произведение простых делителей P идеала I с под-простым u(P) := absNorm
-- (P ∩ ℤ) делящим m, а K — остальные (u(P) | n). Ключевые факты:
--   * u(P) — простое, u(P) | N(P) | N(I) = m·n, значит u(P) | m ∨ u(P) | n;
--   * N(P) = u(P)^{inertiaDeg} — степень под-простота: все простые
--     множители N(J) делят m (и N(J) | N(I) = m·n) ⟹ gcd(N(J), n) = 1;
--   * N(J)·N(K) = N(I) = m·n с N(J) | m, N(K) | n ⟹ N(J) = m, N(K) = n.
-- Обратно: (J, K) ↦ J·K; инъективность/сюръективность — разложением
-- normalizedFactors (J·K) = nf J + nf K и фильтрацией по u(P) | m.
-- Доказано БЕЗУСЛОВНО (0 sorry): `aK_mul_of_coprime` в конце параграфа.

/-- (P ∩ ℤ)-норма: натуральное простое число под простым идеалом P -/
abbrev underNum (P : Ideal (𝓞 K11)) : ℕ := Ideal.absNorm (P.under ℤ)

/-- u(P) простое для простого ненулевого P -/
lemma underNum_prime (P : Ideal (𝓞 K11)) [P.IsPrime] [NeZero P] : (underNum P).Prime := by
  simpa [underNum] using (Nat.absNorm_under_prime (P := P))

/-- u(P) | N(P) -/
lemma underNum_dvd_absNorm (P : Ideal (𝓞 K11)) : underNum P ∣ Ideal.absNorm P := by
  simpa [underNum] using (Int.absNorm_under_dvd_absNorm (S := 𝓞 K11) P)

/-- N(P) = u(P)^{inertiaDeg}: норма простого идеала — степень под-простота -/
lemma absNorm_eq_underNum_pow (P : Ideal (𝓞 K11)) [P.IsPrime] :
    Ideal.absNorm P = underNum P ^ P.inertiaDeg ℤ := by
  exact (Ideal.pow_inertiaDeg (p := underNum P) (P := P)).symm

/-- простое p делит произведение мультимножества натуральных чисел
⟹ делит один из сомножителей -/
lemma prime_dvd_multiset_prod {p : ℕ} (hp : p.Prime) {M : Multiset ℕ} (h : p ∣ M.prod) :
    ∃ a ∈ M, p ∣ a := by
  induction M using Multiset.induction_on with
  | empty => exact False.elim (hp.not_dvd_one (by simpa using h))
  | cons a s ih =>
      rw [Multiset.prod_cons] at h
      rcases hp.dvd_mul.mp h with hpa | hps
      · exact ⟨a, by simp, hpa⟩
      · rcases ih hps with ⟨b, hb, hpb⟩
        exact ⟨b, by simp [hb], hpb⟩

/-- фильтр по предикату, истинному на всех элементах, — всё мультимножество -/
lemma mset_filter_all {α : Type*} (p : α → Prop) [DecidablePred p] (s : Multiset α)
    (h : ∀ x ∈ s, p x) : s.filter p = s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      have hpa : p a := h a (by simp)
      simp [hpa, ih (fun x hx => h x (by simp [hx]))]

/-- фильтр по предикату, ложному на всех элементах, — пусто -/
lemma mset_filter_none {α : Type*} (p : α → Prop) [DecidablePred p] (s : Multiset α)
    (h : ∀ x ∈ s, ¬ p x) : s.filter p = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      have hpa : ¬ p a := h a (by simp)
      simp [hpa, ih (fun x hx => h x (by simp [hx]))]

/-- простой делитель P идеала I (I ≠ ⊥): u(P) | N(I) -/
lemma underNum_dvd_absNorm_of_mem_nf {I : Ideal (𝓞 K11)} (hI0 : I ≠ ⊥)
    {P : Ideal (𝓞 K11)} (hPm : P ∈ PowerCoeff.nf I) :
    underNum P ∣ Ideal.absNorm I := by
  have hP := (Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hPm
  exact dvd_trans (underNum_dvd_absNorm P)
    (Ideal.absNorm_dvd_absNorm_of_le (I := P) (J := I) hP.2)

/-- Q ∈ nf X (N(X) = n), gcd(m,n) = 1: u(Q) ∤ m (иначе u | m и u | n) -/
lemma underNum_not_dvd_of_mem_nf {m n : ℕ} (hn : n ≠ 0)
    {X : Ideal (𝓞 K11)} (hX : Ideal.absNorm X = n)
    {Q : Ideal (𝓞 K11)} (hQ : Q ∈ PowerCoeff.nf X) (hcop : Nat.Coprime m n) :
    ¬ underNum Q ∣ m := by
  intro hQm
  have hX0 : X ≠ ⊥ := PowerCoeff.ne_bot_of_absNorm hn hX
  have hQn0 : underNum Q ∣ Ideal.absNorm X := underNum_dvd_absNorm_of_mem_nf hX0 hQ
  have hQn : underNum Q ∣ n := by rwa [hX] at hQn0
  have hfull := (Ideal.mem_normalizedFactors_iff (I := X) hX0).mp hQ
  have hQ0 : Q ≠ ⊥ := by
    intro hQbot
    exact hX0 (le_antisymm (by simpa [hQbot] using hfull.2) bot_le)
  haveI : Q.IsPrime := hfull.1
  haveI : NeZero Q := ⟨hQ0⟩
  have hu : underNum Q ∣ Nat.gcd m n := Nat.dvd_gcd hQm hQn
  have hgcd : Nat.gcd m n = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
  rw [hgcd] at hu
  exact (underNum_prime Q).not_dvd_one hu

/-- простой делитель P идеала I (N(I) = m·n): u(P) | m или u(P) | n -/
lemma underNum_dvd_of_mem_nf {m n : ℕ} (hmn : m * n ≠ 0)
    {I : Ideal (𝓞 K11)} (hI : Ideal.absNorm I = m * n) {P : Ideal (𝓞 K11)}
    (hPm : P ∈ PowerCoeff.nf I) : underNum P ∣ m ∨ underNum P ∣ n := by
  have hI0 : I ≠ ⊥ := PowerCoeff.ne_bot_of_absNorm hmn hI
  have hfull := (Ideal.mem_normalizedFactors_iff (I := I) hI0).mp hPm
  have hP0 : P ≠ ⊥ := by
    intro hPbot
    exact hI0 (le_antisymm (by simpa [hPbot] using hfull.2) bot_le)
  haveI : P.IsPrime := hfull.1
  haveI : NeZero P := ⟨hP0⟩
  have hNu0 : underNum P ∣ Ideal.absNorm I := underNum_dvd_absNorm_of_mem_nf hI0 hPm
  have hNu : underNum P ∣ m * n := by rwa [hI] at hNu0
  exact (underNum_prime P).dvd_mul.mp hNu

/-- Ms ⊆ nf I, все u(Q) | a: p | N(Ms.prod) ⟹ p | a (p простое):
каждый N(Q) = u(Q)^f — степень под-простота. -/
lemma prime_dvd_absNorm_of_mem_nf {I : Ideal (𝓞 K11)} (hI0 : I ≠ ⊥)
    (a : ℕ) (Ms : Multiset (Ideal (𝓞 K11)))
    (hMs : ∀ Q ∈ Ms, Q ∈ PowerCoeff.nf I) (hQu : ∀ Q ∈ Ms, underNum Q ∣ a)
    {p : ℕ} (hp : p.Prime) (h : p ∣ Ideal.absNorm Ms.prod) : p ∣ a := by
  have hmap : p ∣ (Ms.map Ideal.absNorm).prod := by
    rwa [PowerCoeff.absNorm_multiset_prod Ms] at h
  rcases prime_dvd_multiset_prod hp hmap with ⟨x, hx, hpx⟩
  rcases Multiset.mem_map.mp hx with ⟨Q, hQ, rfl⟩
  have hQfull := (Ideal.mem_normalizedFactors_iff (I := I) hI0).mp (hMs Q hQ)
  have hQ0 : Q ≠ ⊥ := by
    intro hQbot
    exact hI0 (le_antisymm (by simpa [hQbot] using hQfull.2) bot_le)
  haveI : Q.IsPrime := hQfull.1
  haveI : NeZero Q := ⟨hQ0⟩
  have hNQ : Ideal.absNorm Q = underNum Q ^ Q.inertiaDeg ℤ := absNorm_eq_underNum_pow Q
  have hpu : p ∣ underNum Q := by
    rw [hNQ] at hpx
    exact hp.dvd_of_dvd_pow hpx
  exact dvd_trans hpu (hQu Q hQ)

/-- m-часть идеала I: произведение простых делителей с под-простым | m -/
def mPart (m : ℕ) (I : Ideal (𝓞 K11)) : Ideal (𝓞 K11) :=
  ((PowerCoeff.nf I).filter (fun P => underNum P ∣ m)).prod

/-- дополнение: простые делители с под-простым ∤ m (лежат над p | n) -/
def mPartComp (m : ℕ) (I : Ideal (𝓞 K11)) : Ideal (𝓞 K11) :=
  ((PowerCoeff.nf I).filter (fun P => ¬ underNum P ∣ m)).prod

/-- расщепление идеала нормы m·n (m, n взаимно просты): J·K = I с
N(J) = m, N(K) = n (J = m-часть, K = дополнение). -/
lemma mul_decomp {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n)
    (I : Ideal (𝓞 K11)) (hI : Ideal.absNorm I = m * n) :
    ∃ p : {J : Ideal (𝓞 K11) // Ideal.absNorm J = m} ×
          {K : Ideal (𝓞 K11) // Ideal.absNorm K = n}, p.1.1 * p.2.1 = I := by
  classical
  let J := mPart m I
  let K := mPartComp m I
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  have hI0 : I ≠ ⊥ := PowerCoeff.ne_bot_of_absNorm hmn hI
  have hJK : J * K = I := by
    unfold J K mPart mPartComp
    calc
      ((PowerCoeff.nf I).filter (fun P : Ideal (𝓞 K11) => underNum P ∣ m)).prod *
          ((PowerCoeff.nf I).filter (fun P : Ideal (𝓞 K11) => ¬ underNum P ∣ m)).prod
          = ((PowerCoeff.nf I).filter (fun P : Ideal (𝓞 K11) => underNum P ∣ m) +
              (PowerCoeff.nf I).filter (fun P : Ideal (𝓞 K11) => ¬ underNum P ∣ m)).prod := by
              rw [← Multiset.prod_add]
      _ = (PowerCoeff.nf I).prod := by rw [Multiset.filter_add_not]
      _ = I := Ideal.prod_normalizedFactors_eq_self hI0
  have hNJK : Ideal.absNorm J * Ideal.absNorm K = m * n := by
    calc
      Ideal.absNorm J * Ideal.absNorm K = Ideal.absNorm (J * K) := by rw [← map_mul]
      _ = Ideal.absNorm I := by rw [hJK]
      _ = m * n := hI
  -- простые множители N(J) делят m, N(K) — n:
  have hJfac : ∀ p : ℕ, p.Prime → p ∣ Ideal.absNorm J → p ∣ m := by
    intro p hp hpd
    refine prime_dvd_absNorm_of_mem_nf hI0 m
      ((PowerCoeff.nf I).filter (fun P : Ideal (𝓞 K11) => underNum P ∣ m)) ?_ ?_ hp ?_
    · intro Q hQ
      exact (Multiset.mem_filter.mp hQ).1
    · intro Q hQ
      exact (Multiset.mem_filter.mp hQ).2
    · simpa [J, mPart] using hpd
  have hKfac : ∀ p : ℕ, p.Prime → p ∣ Ideal.absNorm K → p ∣ n := by
    intro p hp hpd
    refine prime_dvd_absNorm_of_mem_nf hI0 n
      ((PowerCoeff.nf I).filter (fun P : Ideal (𝓞 K11) => ¬ underNum P ∣ m)) ?_ ?_ hp ?_
    · intro Q hQ
      exact (Multiset.mem_filter.mp hQ).1
    · intro Q hQ
      exact (underNum_dvd_of_mem_nf hmn hI (Multiset.mem_filter.mp hQ).1).resolve_left
        (Multiset.mem_filter.mp hQ).2
    · simpa [K, mPartComp] using hpd
  -- gcd(N(J), n) = 1 и gcd(N(K), m) = 1:
  have hJcop : Nat.Coprime (Ideal.absNorm J) n := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpd hpn
    have hpm := hJfac p hp hpd
    have hg : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm hpn
    have hgcd : Nat.gcd m n = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
    rw [hgcd] at hg
    exact hp.not_dvd_one hg
  have hKcop : Nat.Coprime (Ideal.absNorm K) m := by
    refine Nat.coprime_of_dvd ?_
    intro p hp hpd hpm
    have hpn := hKfac p hp hpd
    have hg : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm hpn
    have hgcd : Nat.gcd m n = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
    rw [hgcd] at hg
    exact hp.not_dvd_one hg
  -- N(J) | m, N(K) | n (нормы частей + взаимная простота):
  have hNJm : Ideal.absNorm J ∣ m := by
    exact (hJcop.dvd_mul_right).mp ⟨Ideal.absNorm K, hNJK.symm⟩
  have hNKn : Ideal.absNorm K ∣ n := by
    exact (hKcop.dvd_mul_left).mp ⟨Ideal.absNorm J, by simpa [mul_comm] using hNJK.symm⟩
  rcases hNJm with ⟨c1, hc1⟩
  rcases hNKn with ⟨c2, hc2⟩
  have hEq : Ideal.absNorm J * Ideal.absNorm K * (c1 * c2) =
      Ideal.absNorm J * Ideal.absNorm K := by
    calc
      Ideal.absNorm J * Ideal.absNorm K * (c1 * c2) = m * n := by
        rw [hc1, hc2]
        ring
      _ = Ideal.absNorm J * Ideal.absNorm K := hNJK.symm
  have hN0 : Ideal.absNorm J * Ideal.absNorm K ≠ 0 := by
    rw [hNJK]
    exact hmn
  have hcc : c1 * c2 = 1 := by
    exact mul_left_cancel₀ hN0 (by simpa using hEq)
  have hc1_1 : c1 = 1 := Nat.eq_one_of_dvd_one ⟨c2, hcc.symm⟩
  have hc2_1 : c2 = 1 := Nat.eq_one_of_dvd_one ⟨c1, by rw [mul_comm, hcc]⟩
  have hJm : Ideal.absNorm J = m := by
    rw [hc1_1] at hc1
    simpa using hc1.symm
  have hKn : Ideal.absNorm K = n := by
    rw [hc2_1] at hc2
    simpa using hc2.symm
  exact ⟨(⟨J, hJm⟩, ⟨K, hKn⟩), hJK⟩

/-- сокращение: J·K = J'·K' с нормами (m, n) и (m, n), m, n взаимно
просты ⟹ J = J' и K = K' (разложение normalizedFactors + фильтрация
по u(P) | m). -/
lemma ideal_eq_of_mul_eq {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : Nat.Coprime m n) {J K J' K' : Ideal (𝓞 K11)}
    (hJ : Ideal.absNorm J = m) (hK : Ideal.absNorm K = n)
    (hJ' : Ideal.absNorm J' = m) (hK' : Ideal.absNorm K' = n)
    (hmul : J * K = J' * K') : J = J' ∧ K = K' := by
  classical
  let p : Ideal (𝓞 K11) → Prop := fun P => underNum P ∣ m
  let q : Ideal (𝓞 K11) → Prop := fun P => ¬ underNum P ∣ m
  have hJ0 : J ≠ ⊥ := PowerCoeff.ne_bot_of_absNorm hm hJ
  have hK0 : K ≠ ⊥ := PowerCoeff.ne_bot_of_absNorm hn hK
  have hJ0' : J' ≠ ⊥ := PowerCoeff.ne_bot_of_absNorm hm hJ'
  have hK0' : K' ≠ ⊥ := PowerCoeff.ne_bot_of_absNorm hn hK'
  have hnfJK : PowerCoeff.nf (J * K) = PowerCoeff.nf J + PowerCoeff.nf K :=
    UniqueFactorizationMonoid.normalizedFactors_mul hJ0 hK0
  have hnfJ'K' : PowerCoeff.nf (J' * K') = PowerCoeff.nf J' + PowerCoeff.nf K' :=
    UniqueFactorizationMonoid.normalizedFactors_mul hJ0' hK0'
  have hsum : PowerCoeff.nf J + PowerCoeff.nf K =
      PowerCoeff.nf J' + PowerCoeff.nf K' := by
    rw [← hnfJK, ← hnfJ'K', hmul]
  -- фильтры p = (u | m):
  have hfilterJ : (PowerCoeff.nf J).filter p = PowerCoeff.nf J := by
    apply mset_filter_all
    intro Q hQ
    have hQd : underNum Q ∣ Ideal.absNorm J := underNum_dvd_absNorm_of_mem_nf hJ0 hQ
    simpa [p] using (by rwa [hJ] at hQd)
  have hfilterJ' : (PowerCoeff.nf J').filter p = PowerCoeff.nf J' := by
    apply mset_filter_all
    intro Q hQ
    have hQd : underNum Q ∣ Ideal.absNorm J' := underNum_dvd_absNorm_of_mem_nf hJ0' hQ
    simpa [p] using (by rwa [hJ'] at hQd)
  have hfilterK : (PowerCoeff.nf K).filter p = 0 := by
    apply mset_filter_none
    intro Q hQ
    simpa [p] using (underNum_not_dvd_of_mem_nf hn hK hQ hcop)
  have hfilterK' : (PowerCoeff.nf K').filter p = 0 := by
    apply mset_filter_none
    intro Q hQ
    simpa [p] using (underNum_not_dvd_of_mem_nf hn hK' hQ hcop)
  have hfm : (PowerCoeff.nf J + PowerCoeff.nf K).filter p =
      (PowerCoeff.nf J' + PowerCoeff.nf K').filter p := by
    rw [hsum]
  rw [Multiset.filter_add, Multiset.filter_add] at hfm
  rw [hfilterJ, hfilterK, hfilterJ', hfilterK'] at hfm
  have hnfJ : PowerCoeff.nf J = PowerCoeff.nf J' := by simpa using hfm
  have hJeq : J = J' := by
    calc
      J = (PowerCoeff.nf J).prod := (Ideal.prod_normalizedFactors_eq_self hJ0).symm
      _ = (PowerCoeff.nf J').prod := by rw [hnfJ]
      _ = J' := Ideal.prod_normalizedFactors_eq_self hJ0'
  -- фильтры q = ¬ (u | m):
  have hfilterJq : (PowerCoeff.nf J).filter q = 0 := by
    apply mset_filter_none
    intro Q hQ
    have hQd : underNum Q ∣ Ideal.absNorm J := underNum_dvd_absNorm_of_mem_nf hJ0 hQ
    have hQm : underNum Q ∣ m := by rwa [hJ] at hQd
    simpa [q] using (not_not.mpr hQm)
  have hfilterJ'q : (PowerCoeff.nf J').filter q = 0 := by
    apply mset_filter_none
    intro Q hQ
    have hQd : underNum Q ∣ Ideal.absNorm J' := underNum_dvd_absNorm_of_mem_nf hJ0' hQ
    have hQm : underNum Q ∣ m := by rwa [hJ'] at hQd
    simpa [q] using (not_not.mpr hQm)
  have hfilterKq : (PowerCoeff.nf K).filter q = PowerCoeff.nf K := by
    apply mset_filter_all
    intro Q hQ
    simpa [q] using (underNum_not_dvd_of_mem_nf hn hK hQ hcop)
  have hfilterK'q : (PowerCoeff.nf K').filter q = PowerCoeff.nf K' := by
    apply mset_filter_all
    intro Q hQ
    simpa [q] using (underNum_not_dvd_of_mem_nf hn hK' hQ hcop)
  have hfq : (PowerCoeff.nf J + PowerCoeff.nf K).filter q =
      (PowerCoeff.nf J' + PowerCoeff.nf K').filter q := by
    rw [hsum]
  rw [Multiset.filter_add, Multiset.filter_add] at hfq
  rw [hfilterJq, hfilterKq, hfilterJ'q, hfilterK'q] at hfq
  have hnfK : PowerCoeff.nf K = PowerCoeff.nf K' := by simpa using hfq
  have hKeeeq : K = K' := by
    calc
      K = (PowerCoeff.nf K).prod := (Ideal.prod_normalizedFactors_eq_self hK0).symm
      _ = (PowerCoeff.nf K').prod := by rw [hnfK]
      _ = K' := Ideal.prod_normalizedFactors_eq_self hK0'
  exact ⟨hJeq, hKeeeq⟩

/-- МУЛЬТИПЛИКАТИВНОСТЬ: gcd(m,n) = 1 ⟹ a_{m·n}(K11) = a_m·a_n -
число идеалов нормы m·n равно произведению чисел идеалов норм m и n. -/
theorem aK_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : Nat.Coprime m n) : aK K11 (m * n) = aK K11 m * aK K11 n := by
  unfold aK
  classical
  let S₁ := {I : Ideal (𝓞 K11) // Ideal.absNorm I = m * n}
  let S₂ := {I : Ideal (𝓞 K11) // Ideal.absNorm I = m}
  let S₃ := {I : Ideal (𝓞 K11) // Ideal.absNorm I = n}
  let inv : (S₂ × S₃) → S₁ := fun p =>
    ⟨p.1.1 * p.2.1, by
      calc
        Ideal.absNorm (p.1.1 * p.2.1) = Ideal.absNorm p.1.1 * Ideal.absNorm p.2.1 := by
          rw [map_mul]
        _ = m * n := by rw [p.1.2, p.2.2]⟩
  let e : S₁ ≃ S₂ × S₃ :=
    { toFun := fun I => Classical.choose (mul_decomp hm hn hcop I.1 I.2)
      invFun := inv
      left_inv := by
        intro I
        apply Subtype.ext
        exact (Classical.choose_spec (mul_decomp hm hn hcop I.1 I.2))
      right_inv := by
        intro p
        have hNp : Ideal.absNorm (p.1.1 * p.2.1) = m * n := by
          calc
            Ideal.absNorm (p.1.1 * p.2.1) = Ideal.absNorm p.1.1 * Ideal.absNorm p.2.1 := by
              rw [map_mul]
            _ = m * n := by rw [p.1.2, p.2.2]
        let q := Classical.choose (mul_decomp hm hn hcop (p.1.1 * p.2.1) hNp)
        have hqmul : q.1.1 * q.2.1 = p.1.1 * p.2.1 := by
          simpa [q] using (Classical.choose_spec (mul_decomp hm hn hcop (p.1.1 * p.2.1) hNp))
        apply Prod.ext
        · apply Subtype.ext
          exact (ideal_eq_of_mul_eq hm hn hcop q.1.2 q.2.2 p.1.2 p.2.2 hqmul).1
        · apply Subtype.ext
          exact (ideal_eq_of_mul_eq hm hn hcop q.1.2 q.2.2 p.1.2 p.2.2 hqmul).2 }
  change Nat.card S₁ = Nat.card S₂ * Nat.card S₃
  calc
    Nat.card S₁ = Nat.card (S₂ × S₃) := Nat.card_congr e
    _ = Nat.card S₂ * Nat.card S₃ := by rw [Nat.card_prod]

/-- W-D2, q = 3 (расщепляется, χ₁₁(3) = 1): a_{3^k} = Σ_{i=0}^k χ(3)^i = k+1. -/
theorem localPowerCoeffGoal_K11_three : localPowerCoeffGoal_K11 3 := by
  intro hq k
  rw [zetaCoeff_K11_three_pow, chiNat11_three]
  simp

/-- W-D2, q = 5 (расщепляется, χ₁₁(5) = 1): a_{5^k} = Σ_{i=0}^k χ(5)^i = k+1. -/
theorem localPowerCoeffGoal_K11_five : localPowerCoeffGoal_K11 5 := by
  intro hq k
  rw [zetaCoeff_K11_five_pow, chiNat11_five]
  simp

/-- W-D2 ЗАКРЫТ для всех q = 2, 3, 5, 7, 11: a_{q^k} = Σ_{i ≤ k} χ₁₁(q)^i
(2, 7 — инертны, 3, 5 — расщепляются, 11 — разветвлено; χ-значения §2). -/
theorem localPowerCoeffGoal_K11_all
    (q : ℕ) (hqmem : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11) :
    localPowerCoeffGoal_K11 q := by
  rcases hqmem with rfl | rfl | rfl | rfl | rfl
  · exact PowerCoeff.localPowerCoeffGoal_K11_two
  · exact localPowerCoeffGoal_K11_three
  · exact localPowerCoeffGoal_K11_five
  · exact PowerCoeff.localPowerCoeffGoal_K11_seven
  · exact PowerCoeff.localPowerCoeffGoal_K11_eleven

end AnalyticCoeff
