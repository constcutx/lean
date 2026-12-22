import quad_generic
import realq_l
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.Real.Irrational

/-!
# realq_l3.lean — REALQ-L2 (продолжение REALQ-LEAN): ПОЛЕВОЕ ЯДРО K₅ = ℚ(√5)

Следующий компонент плана `ath/research/realq_lean_report.md` §4 — **фаза 1**
(полевое ядро вещественного квадратичного поля), НОВЫЙ случай c = −1 в машинерии
`QuadGeneric` (там `fQ_irreducible_of_one_le` доказано только для c ≥ 1, где
1−4c < 0; при c = −1 дискриминант +5 > 0 и нужен рационально-корневой аргумент).

    K₅ = ℚ(√5) = AdjoinRoot (X²−X−1),  ω = φ = (1+√5)/2.

## Что ЗАКРЫТО в этом файле (0 sorry/axiom/admit/unsafe, namespace `RealqL3`)

§0. Поле: неприводимость X²−X−1 над ℚ (случай c = −1; через (2x−1)² = 5 и
    иррациональность √5 `Nat.Prime.irrational_sqrt`), `Field`/`NumberField`/
    `IsDedekindDomain (𝓞 K₅)`; ω² = ω+1, ω(1−ω) = −1, форма нормы
    N(a+bω) = a²+ab−b², Δ = 2ω−1 с Δ² = 5, автоморфизм σ: ω ↦ 1−ω.
§1. ℝ-модель: вложения `embedPhi` (ω ↦ φ) и `embedPhiConj` (ω ↦ 1−φ),
    различные; **minpoly ℚ φ = X²−X−1** (мост поле ↔ вещественная модель REALQ-L).
§2. **Все вложения K₅ → ℂ вещественны** (корни X²−X−1 в ℂ — только φ, 1−φ ∈ ℝ;
    star-аргумент через `AdjoinRoot.ringHom_ext`), ⟹ `IsTotallyReal K₅`,
    **r₁ = nrRealPlaces = 2, r₂ = nrComplexPlaces = 0** (закрывает п. r₁,r₂ фазы 1).
§3. След/дискриминант: tr 1 = 2, tr ω = 1, tr ω² = 3, discr ℚ-базиса (1,ω) = 5.
§4. **Спуск целости** (аналог `ParamGround`, но c = −1): координаты любого
    x ∈ 𝓞 K₅ в ℚ-базисе (1,ω) целые — через (v·δ)² = 5v², (v·δ)·δ = 5v и
    `QuadGeneric.int_of_prime_mul_sq_int` (p = 5).
§5. **𝓞 K₅ = ℤ[ω] = ℤ[φ]**: ℤ-базис (1,ω) (`obasis`), `finrank ℤ (𝓞 K₅) = 2`,
    **discr K₅ = 5**.
§6. БОНУС — фаза 2 плана: **h(5) = classNumber K₅ = 1** (Минковский: граница
    (2·(π/4)⁰·(2²/2!))² = 16 > |5|; `RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt`).
§7. Витрина `REALQ_L2_field_core` — конъюнкция всех инвариантов поля + вложение.

## Что ОСТАЛОСЬ (фазы 3–6; честно)

* фаза 3: юниты O^× = {±φⁿ}, rank 1, torsion 2, **regulator K₅ = ln φ**;
* фаза 4: ζ_{K₅} = ζ·L(χ₅) (Re s > 1);
* фазы 5a/5b: мост LFunction(χ₅,1) ↔ лог-синусная сторона (главный риск; 5a не
  закрыт и для мнимой линии) — НО элементарная сторона уже закрыта в `realq_l2.lean`;
* фаза 6: сборка через `NumberField.dedekindZeta_residue_def`.
-/

set_option maxHeartbeats 800000

noncomputable section

open Polynomial

open scoped NumberField

namespace RealqL3

-- =====================================================================
-- §0. Многочлен X²−X−1 и поле K₅ = AdjoinRoot (X²−X−1)
-- =====================================================================

/-- **Неприводимость X²−X−1 над ℚ** — НОВЫЙ случай c = −1 машинерии QuadGeneric
(`fQ_irreducible_of_one_le` работает лишь при 1 ≤ c; здесь 1−4c = +5 > 0).
Доказательство: у рационального корня x выполнено (2x−1)² = 5, но √5 иррационален. -/
theorem fQ_neg_one_irreducible : Irreducible (QuadGeneric.fQ (-1)) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [QuadGeneric.fQ_natDegree]
    norm_num
  · intro x hx
    have h0 := IsRoot.def.mp hx
    simp [QuadGeneric.fQ] at h0
    have hsq : (2 * x - 1) ^ 2 = (5 : ℚ) := by nlinarith
    have hsqR : (2 * (x : ℝ) - 1) ^ 2 = (5 : ℝ) := by exact_mod_cast hsq
    rw [← Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)] at hsqR
    have hne := (Nat.Prime.irrational_sqrt (show Nat.Prime 5 by norm_num)).ne_rat
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqR with h5 | h5
    · exact hne (2 * x - 1) (by push_cast; linarith)
    · exact hne (1 - 2 * x) (by push_cast; linarith)

instance fQ_neg_one_fact : Fact (Irreducible (QuadGeneric.fQ (-1))) :=
  ⟨fQ_neg_one_irreducible⟩

/-- K₅ = ℚ(√5) = AdjoinRoot (X²−X−1) (модель с ω = φ). -/
abbrev K5 : Type := QuadGeneric.QuadField (-1)

/-- ω = корень X²−X−1 (в ℝ-модели ω = φ). -/
abbrev omega : K5 := QuadGeneric.omega (-1)

example : Field K5 := inferInstance
example : NumberField K5 := inferInstance
example : IsDedekindDomain (𝓞 K5) := inferInstance

/-- ω² = ω + 1 (c = −1; у реальной модели φ² = φ+1). -/
lemma omega_sq' : omega ^ 2 = omega + 1 := by
  have h := QuadGeneric.omega_sq (-1)
  rw [h]
  simp

/-- Многочлен: ω² − ω − 1 = 0. -/
lemma omega_sq_sub' : omega ^ 2 - omega - 1 = 0 := by
  rw [omega_sq']
  ring

/-- Норма: ω·(1−ω) = −1 — ω — единица нормы −1 (как φ). -/
lemma omega_mul_conj' : omega * (1 - omega) = -1 := by
  have h := QuadGeneric.omega_mul_conj (-1)
  rw [h]
  simp

/-- Форма нормы при c = −1: N(a+bω) = (a+bω)(a+b(1−ω)) = a² + ab − b². -/
theorem norm_form_neg_one (a b : ℚ) :
    (algebraMap ℚ K5 a + algebraMap ℚ K5 b * omega) *
        (algebraMap ℚ K5 a + algebraMap ℚ K5 b * (1 - omega)) =
      algebraMap ℚ K5 (a ^ 2 + a * b - b ^ 2) := by
  have h := QuadGeneric.norm_form (-1) a b
  have hr : a ^ 2 + a * b + (-1) * b ^ 2 = a ^ 2 + a * b - b ^ 2 := by ring
  rw [hr] at h
  exact h

/-- Δ = 2ω−1: Δ² = 1−4c = 5 (при c = −1 «дискриминант под корнем» положителен —
в этом отличие вещественного случая от мнимого, где Δ² = −p). -/
lemma delta_sq_five : (2 * omega - 1) ^ 2 = algebraMap ℚ K5 5 := by
  have h := QuadGeneric.delta_sq (-1)
  rw [show (1 : ℚ) - 4 * (-1) = 5 by norm_num] at h
  exact h

/-- σ: автоморфизм K₅ с σ(ω) = 1−ω (сопряжение; c = −1). -/
abbrev sigmaRing : K5 →+* K5 := QuadGeneric.sigmaRing (-1)

@[simp] lemma sigmaRing_omega : sigmaRing omega = 1 - omega :=
  QuadGeneric.sigmaRing_omega (-1)

lemma sigmaRing_sq_omega : sigmaRing (sigmaRing omega) = omega :=
  QuadGeneric.sigmaRing_sq_omega (-1)

lemma sigmaRing_algebraMap (q : ℚ) : sigmaRing (algebraMap ℚ K5 q) = algebraMap ℚ K5 q :=
  QuadGeneric.sigmaRing_algebraMap (-1) q

/-- σ коммутирует с ℚ-скалярами. -/
lemma sigmaRing_smul (q : ℚ) (x : K5) : sigmaRing (q • x) = q • sigmaRing x := by
  simp only [Algebra.smul_def, map_mul]
  exact congrArg (fun t : K5 => t * sigmaRing x) (sigmaRing_algebraMap q)

/-- x − σ(x) = v·(2ω−1) для x = u + vω. -/
lemma sigma_sub_coord (u v : ℚ) :
    (u • (1 : K5) + v • omega) - sigmaRing (u • (1 : K5) + v • omega) =
      v • (2 * omega - 1) := by
  have hs : sigmaRing (u • (1 : K5) + v • omega) = u • (1 : K5) + v • (1 - omega) := by
    rw [map_add, sigmaRing_smul, sigmaRing_smul]
    rw [map_one, sigmaRing_omega]
  rw [hs]
  calc
    (u • (1 : K5) + v • omega) - (u • (1 : K5) + v • (1 - omega)) =
        v • omega - v • (1 - omega) := by abel
    _ = v • (omega - (1 - omega)) := by rw [← smul_sub]
    _ = v • (2 * omega - 1) := by congr 1; ring

-- =====================================================================
-- §1. ℝ-модель: вложения ω ↦ φ и ω ↦ 1−φ; minpoly φ = X²−X−1
-- =====================================================================

/-- Вложение K₅ → ℝ с ω ↦ φ = (1+√5)/2 (реальное место). -/
noncomputable def embedPhi : K5 →+* ℝ :=
  AdjoinRoot.lift (Rat.castHom ℝ) RealqL.phi (by
    have h : (QuadGeneric.fQ (-1)).eval₂ (Rat.castHom ℝ) RealqL.phi =
        RealqL.phi ^ 2 - RealqL.phi - 1 := by
      simp [QuadGeneric.fQ]
      ring
    rw [h]
    linarith [RealqL.phi_sq])

/-- embedPhi(ω) = φ — мост к вещественной модели REALQ-L (`RealqL.phi`). -/
lemma embedPhi_omega : embedPhi omega = RealqL.phi := by
  simp [embedPhi, QuadGeneric.omega]

/-- Второе вещественное вложение K₅ → ℝ: ω ↦ 1−φ (сопряжённое место). -/
noncomputable def embedPhiConj : K5 →+* ℝ :=
  AdjoinRoot.lift (Rat.castHom ℝ) (1 - RealqL.phi) (by
    have h : (QuadGeneric.fQ (-1)).eval₂ (Rat.castHom ℝ) (1 - RealqL.phi) =
        (1 - RealqL.phi) ^ 2 - (1 - RealqL.phi) - 1 := by
      simp [QuadGeneric.fQ]
      ring
    rw [h]
    nlinarith [RealqL.phi_sq])

lemma embedPhiConj_omega : embedPhiConj omega = 1 - RealqL.phi := by
  simp [embedPhiConj, QuadGeneric.omega]

/-- Два вещественных вложения различны (φ ≠ 1−φ, т.к. φ > 1). -/
theorem embedPhi_ne_embedPhiConj : embedPhi ≠ embedPhiConj := by
  intro h
  have hω := congrArg (fun f : K5 →+* ℝ => f omega) h
  rw [embedPhi_omega, embedPhiConj_omega] at hω
  linarith [RealqL.phi_gt_one]

/-- **minpoly ℚ φ = X²−X−1**: минимальный многочлен золотого сечения (мост
поле K₅ ↔ ℝ-модель; ср. `QuadGeneric.minpoly_omega`-инфраструктуру). -/
theorem minpoly_phi : minpoly ℚ RealqL.phi = QuadGeneric.fQ (-1) := by
  refine (minpoly.eq_of_irreducible_of_monic fQ_neg_one_irreducible ?_
    (QuadGeneric.fQ_monic (-1))).symm
  have h : Polynomial.aeval RealqL.phi (QuadGeneric.fQ (-1)) =
      RealqL.phi ^ 2 - RealqL.phi - 1 := by
    simp [QuadGeneric.fQ]
    ring
  rw [h]
  linarith [RealqL.phi_sq]

/-- φ² = φ+1 «через поле»: образ ω под embedPhi удовлетворяет уравнению ω² = ω+1. -/
theorem embedPhi_omega_sq : embedPhi omega ^ 2 = embedPhi omega + 1 := by
  rw [embedPhi_omega, RealqL.phi_sq]

-- =====================================================================
-- §2. Все вложения K₅ → ℂ вещественны ⟹ r₁ = 2, r₂ = 0
-- =====================================================================

/-- **Ключевой факт**: образ ω под любым вложением K₅ → ℂ — корень X²−X−1 в ℂ;
корни многочлена в ℂ суть φ, 1−φ ∈ ℝ (факторизация (z−φ)(z−(1−φ)) = z²−z−1);
значит φ(ω) вещественно, а тогда star полулинеен на AdjoinRoot: star φ = φ. -/
lemma all_embeddings_real (φ : K5 →+* ℂ) : NumberField.ComplexEmbedding.IsReal φ := by
  have hω : omega ^ 2 - omega - 1 = 0 := omega_sq_sub'
  have hz : φ omega ^ 2 - φ omega - 1 = 0 := by
    have := congrArg φ hω
    simpa using this
  have hs : (RealqL.phi : ℂ) + ((1 - RealqL.phi : ℝ) : ℂ) = 1 := by
    push_cast
    ring
  have hp : (RealqL.phi : ℂ) * ((1 - RealqL.phi : ℝ) : ℂ) = -1 := by
    rw [← Complex.ofReal_mul, RealqL.phi_norm]
    simp
  have hfac : (φ omega - (RealqL.phi : ℂ)) * (φ omega - ((1 - RealqL.phi : ℝ) : ℂ)) =
      φ omega ^ 2 - φ omega - 1 := by
    calc (φ omega - (RealqL.phi : ℂ)) * (φ omega - ((1 - RealqL.phi : ℝ) : ℂ))
        = φ omega ^ 2 - φ omega * ((RealqL.phi : ℂ) + ((1 - RealqL.phi : ℝ) : ℂ)) +
            (RealqL.phi : ℂ) * ((1 - RealqL.phi : ℝ) : ℂ) := by ring
      _ = φ omega ^ 2 - φ omega - 1 := by rw [hs, hp]; ring
  have hz' : (φ omega - (RealqL.phi : ℂ)) * (φ omega - ((1 - RealqL.phi : ℝ) : ℂ)) = 0 := by
    rw [hfac, hz]
  have hroot : φ omega = (RealqL.phi : ℂ) ∨ φ omega = ((1 - RealqL.phi : ℝ) : ℂ) := by
    rcases mul_eq_zero.mp hz' with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  show star φ = φ
  apply AdjoinRoot.ringHom_ext
  · exact RingHom.ext_rat _ _
  · rcases hroot with h | h
    · change star (φ omega) = φ omega
      rw [h]
      simp
    · change star (φ omega) = φ omega
      rw [h]
      simp

/-- K₅ вполне вещественно (r₂ = 0). -/
instance totallyReal_K5 : NumberField.IsTotallyReal K5 where
  isReal w := (NumberField.InfinitePlace.isReal_iff).mpr (all_embeddings_real w.embedding)

/-- r₂ = nrComplexPlaces K₅ = 0. -/
theorem nrComplexPlaces_K5 : NumberField.InfinitePlace.nrComplexPlaces K5 = 0 :=
  NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K5

/-- [K₅ : ℚ] = 2. -/
lemma finrank_K5 : Module.finrank ℚ K5 = 2 := by
  change Module.finrank ℚ (AdjoinRoot (QuadGeneric.fQ (-1))) = 2
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (K := ℚ) (f := QuadGeneric.fQ (-1))
    (QuadGeneric.fQ_ne_zero (-1)))]
  rw [AdjoinRoot.powerBasis_dim]
  exact QuadGeneric.fQ_natDegree (-1)

/-- r₁ = nrRealPlaces K₅ = 2. -/
theorem nrRealPlaces_K5 : NumberField.InfinitePlace.nrRealPlaces K5 = 2 := by
  have h := NumberField.IsTotallyReal.finrank (K := K5)
  rw [← h]
  exact finrank_K5

-- =====================================================================
-- §3. След и дискриминант ℚ-базиса (1, ω)
-- =====================================================================

/-- minpoly ℚ ω = X²−X−1. -/
lemma minpoly_omega : minpoly ℚ omega = QuadGeneric.fQ (-1) := by
  have hgen : omega = (AdjoinRoot.powerBasis (K := ℚ) (f := QuadGeneric.fQ (-1))
      (QuadGeneric.fQ_ne_zero (-1))).gen := by
    simp [QuadGeneric.omega]
  rw [hgen]
  exact AdjoinRoot.minpoly_powerBasis_gen_of_monic (K := ℚ) (f := QuadGeneric.fQ (-1))
    (QuadGeneric.fQ_monic (-1))

/-- tr 1 = 2. -/
lemma trace_one : Algebra.trace ℚ K5 (1 : K5) = 2 := by
  have h := Algebra.trace_algebraMap (R := ℚ) (S := K5) (x := (1 : ℚ))
  rw [show algebraMap ℚ K5 (1 : ℚ) = (1 : K5) by simp] at h
  rw [finrank_K5] at h
  norm_num at h
  exact h

/-- tr ω = 1 (не зависит от c). -/
lemma trace_omega : Algebra.trace ℚ K5 omega = 1 := by
  have hgen : (AdjoinRoot.powerBasis (K := ℚ) (f := QuadGeneric.fQ (-1))
      (QuadGeneric.fQ_ne_zero (-1))).gen = omega := by
    simp [QuadGeneric.omega]
  have ht := PowerBasis.trace_gen_eq_nextCoeff_minpoly (K := ℚ) (S := K5)
    (pb := AdjoinRoot.powerBasis (K := ℚ) (f := QuadGeneric.fQ (-1))
      (QuadGeneric.fQ_ne_zero (-1)))
  rw [hgen] at ht
  calc
    Algebra.trace ℚ K5 omega = -(minpoly ℚ omega).nextCoeff := ht
    _ = -(QuadGeneric.fQ (-1)).nextCoeff := by rw [minpoly_omega]
    _ = 1 := by rw [QuadGeneric.fQ_nextCoeff]; norm_num

/-- tr ω² = 1 − 2c = 3. -/
lemma trace_omega_sq : Algebra.trace ℚ K5 (omega ^ 2) = 3 := by
  have htr_c : Algebra.trace ℚ K5 (algebraMap ℚ K5 (-1)) = 2 * (-1) := by
    have h := Algebra.trace_algebraMap (R := ℚ) (S := K5) (x := (-1 : ℚ))
    rw [finrank_K5] at h
    simpa using h
  have h1 : Algebra.trace ℚ K5 (omega ^ 2) =
      Algebra.trace ℚ K5 omega - Algebra.trace ℚ K5 (algebraMap ℚ K5 (-1)) := by
    rw [QuadGeneric.omega_sq (-1)]
    exact (Algebra.trace ℚ K5).map_sub omega (algebraMap ℚ K5 (-1))
  rw [h1, trace_omega, htr_c]
  norm_num

/-- Дискриминант ℚ-базиса (1, ω) равен 1−4c = 5. -/
theorem discr_of_basis' (b : Module.Basis (Fin 2) ℚ K5) (hb0 : b 0 = 1) (hb1 : b 1 = omega) :
    Algebra.discr ℚ b = 5 := by
  have h00 : Algebra.trace ℚ K5 (b 0 * b 0) = 2 := by rw [hb0]; simpa using trace_one
  have h01 : Algebra.trace ℚ K5 (b 0 * b 1) = 1 := by rw [hb0, hb1]; simpa using trace_omega
  have h10 : Algebra.trace ℚ K5 (b 1 * b 0) = 1 := by rw [hb1, hb0]; simpa using trace_omega
  have h11 : Algebra.trace ℚ K5 (b 1 * b 1) = 3 := by
    rw [hb1]
    simpa [pow_two] using trace_omega_sq
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp [h00, h01, h10, h11]
  ring

-- =====================================================================
-- §4. Целость: спуск 𝓞 K₅ → ℤ (c = −1, p = 5)
-- =====================================================================

/-- fZ = X²−X−1 : ℤ[X]. -/
def fZ : ℤ[X] := X ^ 2 - X + C (-1)

lemma fZ_natDegree : fZ.natDegree = 2 := by
  unfold fZ
  have hdegX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℤ)))
  have hdeglin : (-X + C (-1) : ℤ[X]).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C (-1 : ℤ))]
    · simp [Polynomial.natDegree_neg]
    · rw [Polynomial.natDegree_C]
      norm_num
  rw [show (X ^ 2 - X + C (-1) : ℤ[X]) = X ^ 2 + (-X + C (-1)) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (-X + C (-1) : ℤ[X]))]
  · exact hdegX2
  · omega

lemma fZ_monic : fZ.Monic := by
  unfold Monic leadingCoeff
  rw [fZ_natDegree]
  simp [fZ, coeff_X_pow, coeff_X, Polynomial.coeff_one]

/-- ω цел над ℤ (корень монического X²−X−1 ∈ ℤ[X]). -/
lemma omega_isIntegral : IsIntegral ℤ (omega : K5) := by
  refine ⟨fZ, fZ_monic, ?_⟩
  have h2 : (omega : K5) ^ 2 - omega + (-1 : K5) = 0 := by
    have h' : (omega : K5) ^ 2 - omega - 1 = 0 := omega_sq_sub'
    rwa [sub_eq_add_neg (a := (omega : K5) ^ 2 - omega) (b := (1 : K5))] at h'
  have h : eval₂ (algebraMap ℤ K5) (omega : K5) fZ =
      (omega : K5) ^ 2 - omega + (-1 : K5) := by
    simp [fZ]
  rw [h]
  exact h2

/-- ω как элемент 𝓞 K₅. -/
def omega_int : 𝓞 K5 := ⟨omega, omega_isIntegral⟩

@[simp] lemma coe_omega_int : (omega_int : K5) = omega := rfl

lemma one_isIntegral : IsIntegral ℤ (1 : K5) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := K5) (x := (1 : ℤ)))

/-- 1 как элемент 𝓞 K₅. -/
def Oe0 : 𝓞 K5 := ⟨(1 : K5), one_isIntegral⟩

@[simp] lemma coe_Oe0 : (Oe0 : K5) = 1 := rfl

/-- Представление любого элемента K₅ в ℚ-базисе (1, ω). -/
lemma coord_two (z : K5) : ∃ u v : ℚ, z = u • (1 : K5) + v • omega := by
  let pb : PowerBasis ℚ K5 := AdjoinRoot.powerBasis (K := ℚ) (f := QuadGeneric.fQ (-1))
    (QuadGeneric.fQ_ne_zero (-1))
  have hdim : pb.dim = 2 := by
    change (AdjoinRoot.powerBasis (K := ℚ) (f := QuadGeneric.fQ (-1))
      (QuadGeneric.fQ_ne_zero (-1))).dim = 2
    rw [AdjoinRoot.powerBasis_dim]
    exact QuadGeneric.fQ_natDegree (-1)
  let e : Fin pb.dim ≃ Fin 2 := finCongr hdim
  let b : Module.Basis (Fin 2) ℚ K5 := pb.basis.reindex e
  have hb0 : b 0 = (1 : K5) := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (0 : Fin 2) = ⟨0, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow]
    simp
  have hb1 : b 1 = omega := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (1 : Fin 2) = ⟨1, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow, pow_one]
    change AdjoinRoot.root (QuadGeneric.fQ (-1)) = omega
    rfl
  refine ⟨b.repr z 0, b.repr z 1, ?_⟩
  calc
    z = ∑ i, b.repr z i • b i := (b.sum_repr z).symm
    _ = b.repr z 0 • b 0 + b.repr z 1 • b 1 := by rw [Fin.sum_univ_two]
    _ = b.repr z 0 • (1 : K5) + b.repr z 1 • omega := by rw [hb0, hb1]

/-- Рациональное число, целое над ℤ, — целое. -/
lemma rat_integer_of_isIntegral {x : ℚ} (hx : IsIntegral ℤ x) : ∃ n : ℤ, (n : ℚ) = x := by
  rcases hx with ⟨p, hp, hr⟩
  rcases exists_integer_of_is_root_of_monic (A := ℤ) (K := ℚ) hp hr with ⟨n, hn, _⟩
  exact ⟨n, by simpa using hn.symm⟩

/-- Спуск целости из K₅ в ℚ. -/
lemma isIntegral_rat_of_alg {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ K5 x)) :
    IsIntegral ℤ x := by
  have hInj : Function.Injective (algebraMap ℚ K5) := by
    intro a b hab
    by_contra hne
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hzero : algebraMap ℚ K5 (a - b) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hab
    have hone : (1 : K5) = 0 := by
      have h1 := congrArg (algebraMap ℚ K5) (mul_inv_cancel₀ hab')
      rw [map_mul, hzero, zero_mul] at h1
      simpa using h1.symm
    exact one_ne_zero hone
  rcases hx with ⟨q, hq, h0⟩
  refine ⟨q, hq, ?_⟩
  apply hInj
  rw [map_zero]
  have hT : (algebraMap ℚ K5).comp (algebraMap ℤ ℚ) = algebraMap ℤ K5 := by
    apply RingHom.ext_int
  have heq : algebraMap ℚ K5 (eval₂ (algebraMap ℤ ℚ) x q) =
      eval₂ (algebraMap ℤ K5) (algebraMap ℚ K5 x) q := by
    rw [Polynomial.hom_eval₂]
    rw [hT]
  rw [heq]
  simpa [aeval_def] using h0

/-- Рациональное из K₅, целое над ℤ, — целое. -/
lemma int_of_isIntegral_rat {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ K5 x)) :
    ∃ n : ℤ, (n : ℚ) = x :=
  rat_integer_of_isIntegral (isIntegral_rat_of_alg hx)

/-- Целое число цело над ℤ как рациональное. -/
lemma isIntegral_int_rat (k : ℤ) : IsIntegral ℤ (k : ℚ) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := k))

/-- Элемент 𝓞 K₅ для целого коэффициента. -/
def int_elem (k : ℤ) : 𝓞 K5 :=
  ⟨algebraMap ℚ K5 (k : ℚ), map_isIntegral_int (f := algebraMap ℚ K5) (isIntegral_int_rat k)⟩

@[simp] lemma coe_int_elem (k : ℤ) : (int_elem k : K5) = algebraMap ℚ K5 (k : ℚ) := rfl

/-- Образ целого под σ цел. -/
def sigma_int (y : 𝓞 K5) : 𝓞 K5 :=
  ⟨sigmaRing (y : K5), map_isIntegral_int (f := sigmaRing) y.2⟩

@[simp] lemma coe_sigma_int (y : 𝓞 K5) : (sigma_int y : K5) = sigmaRing (y : K5) := rfl

/-- (v·δ)² = 5·v², δ = 2ω−1 (рациональная форма). -/
lemma coord_sq_delta (v : ℚ) : (v • (2 * omega - 1)) ^ 2 = algebraMap ℚ K5 (5 * v ^ 2) := by
  rw [Algebra.smul_def]
  calc
    (algebraMap ℚ K5 v * (2 * omega - 1)) ^ 2 =
        (algebraMap ℚ K5 v) ^ 2 * (2 * omega - 1) ^ 2 := by ring
    _ = algebraMap ℚ K5 (v ^ 2) * algebraMap ℚ K5 5 := by
      rw [← map_pow, delta_sq_five]
    _ = algebraMap ℚ K5 (5 * v ^ 2) := by
      rw [← map_mul]
      congr 1
      ring

/-- (v·δ)·δ = 5·v. -/
lemma coord_mul_delta (v : ℚ) : (v • (2 * omega - 1)) * (2 * omega - 1) =
    algebraMap ℚ K5 (5 * v) := by
  rw [Algebra.smul_def]
  calc
    (algebraMap ℚ K5 v * (2 * omega - 1)) * (2 * omega - 1) =
        algebraMap ℚ K5 v * ((2 * omega - 1) * (2 * omega - 1)) := by rw [mul_assoc]
    _ = algebraMap ℚ K5 v * (2 * omega - 1) ^ 2 := by rw [← pow_two]
    _ = algebraMap ℚ K5 v * algebraMap ℚ K5 5 := by rw [delta_sq_five]
    _ = algebraMap ℚ K5 (5 * v) := by
      rw [← map_mul]
      congr 1
      ring

/-- Если x = u + vω ∈ 𝓞 K₅, то v ∈ ℤ (спуск через (v·δ)² = 5v², v·δ² = 5v
и простое p = 5; ср. `ParamGround.v_integer_of_integral`, но 1−4c = +5, знаки не сокращаются). -/
lemma v_integer_of_integral {x0 : 𝓞 K5} {u v : ℚ}
    (hz : (x0 : K5) = u • (1 : K5) + v • omega) : ∃ b : ℤ, (b : ℚ) = v := by
  let y0 : 𝓞 K5 := x0 - sigma_int x0
  let d0 : 𝓞 K5 := (2 : 𝓞 K5) * omega_int - 1
  have hy : (y0 : K5) = v • (2 * omega - 1) := by
    change (x0 : K5) - (sigma_int x0 : K5) = v • (2 * omega - 1)
    rw [coe_sigma_int, hz, sigma_sub_coord]
  have hsq : ((y0 * y0 : 𝓞 K5) : K5) = algebraMap ℚ K5 (5 * v ^ 2) := by
    change (y0 : K5) * (y0 : K5) = algebraMap ℚ K5 (5 * v ^ 2)
    rw [hy]
    simpa [pow_two] using coord_sq_delta v
  have hint1 : IsIntegral ℤ (algebraMap ℚ K5 (5 * v ^ 2)) := by
    rw [← hsq]
    exact (y0 * y0).2
  have hsq_int : ∃ n : ℤ, (n : ℚ) = (5 : ℚ) * v ^ 2 := int_of_isIntegral_rat hint1
  have hdv : ((y0 * d0 : 𝓞 K5) : K5) = algebraMap ℚ K5 (5 * v) := by
    change (y0 : K5) * (2 * omega - 1) = algebraMap ℚ K5 (5 * v)
    rw [hy]
    exact coord_mul_delta v
  have hint2 : IsIntegral ℤ (algebraMap ℚ K5 (5 * v)) := by
    rw [← hdv]
    exact (y0 * d0).2
  have hdv_int : ∃ n : ℤ, (n : ℚ) = (5 : ℚ) * v := int_of_isIntegral_rat hint2
  exact QuadGeneric.int_of_prime_mul_sq_int (show Nat.Prime 5 by norm_num) hdv_int hsq_int

/-- Если x = u + vω ∈ 𝓞 K₅ и v ∈ ℤ, то u ∈ ℤ. -/
lemma u_integer_of_integral {x0 : 𝓞 K5} {u v : ℚ} {k : ℤ}
    (hz : (x0 : K5) = u • (1 : K5) + v • omega) (hv : (k : ℚ) = v) :
    ∃ a : ℤ, (a : ℚ) = u := by
  let t0 : 𝓞 K5 := x0 - int_elem k * omega_int
  have ht : (t0 : K5) = algebraMap ℚ K5 u := by
    change (x0 : K5) - algebraMap ℚ K5 (k : ℚ) * omega = algebraMap ℚ K5 u
    rw [hz]
    have hkv : algebraMap ℚ K5 v = algebraMap ℚ K5 (k : ℚ) :=
      (congrArg (algebraMap ℚ K5) hv).symm
    have hz' : u • (1 : K5) + v • omega =
        algebraMap ℚ K5 u + algebraMap ℚ K5 v * omega := by
      rw [Algebra.smul_def, Algebra.smul_def, mul_one]
      rfl
    rw [hz', hkv, add_sub_cancel_right]
  have hint : IsIntegral ℤ (algebraMap ℚ K5 u) := by
    rw [← ht]
    exact t0.2
  rcases int_of_isIntegral_rat hint with ⟨a, ha⟩
  exact ⟨a, ha⟩

/-- (1, ω) ℤ-порождает 𝓞 K₅: каждый x = a + b·ω, a,b ∈ ℤ. -/
lemma integral_basis_coord (x0 : 𝓞 K5) : ∃ a b : ℤ,
    (x0 : K5) = algebraMap ℚ K5 (a : ℚ) + algebraMap ℚ K5 (b : ℚ) * omega := by
  rcases coord_two (x0 : K5) with ⟨u, v, hz⟩
  rcases v_integer_of_integral (x0 := x0) (u := u) (v := v) hz with ⟨b, hb⟩
  rcases u_integer_of_integral (x0 := x0) (u := u) (v := v) (k := b) hz hb with ⟨a, ha⟩
  refine ⟨a, b, ?_⟩
  rw [hz]
  have hz' : u • (1 : K5) + v • omega =
      algebraMap ℚ K5 u + algebraMap ℚ K5 v * omega := by
    rw [Algebra.smul_def, Algebra.smul_def, mul_one]
    rfl
  rw [hz', ← ha, ← hb]

-- =====================================================================
-- §5. ℤ-базис (1, ω) кольца 𝓞 K₅; discr K₅ = 5
-- =====================================================================

/-- ℤ-скаляр на 𝓞-элементе при вложении в K₅: n•x ↦ alg(n)·x. -/
lemma coe_zsmul (n : ℤ) (x : 𝓞 K5) :
    (((n : ℤ) • x : 𝓞 K5) : K5) = algebraMap ℚ K5 (n : ℚ) * (x : K5) := by
  have hx : IsIntegral ℤ (x : K5) := x.2
  change (((n : ℤ) • (x : 𝓞 K5) : 𝓞 K5) : K5) = algebraMap ℚ K5 (n : ℚ) * (x : K5)
  rw [Algebra.smul_def]
  change ((algebraMap ℤ (𝓞 K5) n * x : 𝓞 K5) : K5) = algebraMap ℚ K5 (n : ℚ) * (x : K5)
  rw [show (algebraMap ℤ (𝓞 K5) n * x : 𝓞 K5) =
      ⟨algebraMap ℤ K5 n * (x : K5), by
        exact IsIntegral.mul (isIntegral_algebraMap (R := ℤ) (A := K5) (x := n)) hx⟩ by rfl]
  change algebraMap ℤ K5 n * (x : K5) = algebraMap ℚ K5 (n : ℚ) * (x : K5)
  congr 1

/-- ℤ-скаляр на 1 при вложении. -/
lemma coe_zsmul_one (n : ℤ) :
    (((n : ℤ) • Oe0 : 𝓞 K5) : K5) = algebraMap ℚ K5 (n : ℚ) := by
  rw [coe_zsmul, coe_Oe0, mul_one]

/-- ℤ-скаляр на ω при вложении. -/
lemma coe_zsmul_omega (n : ℤ) :
    (((n : ℤ) • omega_int : 𝓞 K5) : K5) = algebraMap ℚ K5 (n : ℚ) * omega := by
  rw [coe_zsmul, coe_omega_int]

/-- ℤ- и ℚ-действия на K₅ согласованы. -/
lemma zsmul_eq_rat (n : ℤ) (x : K5) : (n : ℤ) • x = (n : ℚ) • x := by
  rw [Algebra.smul_def, Algebra.smul_def]
  congr 1

/-- Семейство векторов ℤ-базиса (1, ω) в 𝓞 K₅. -/
def bvec (i : Fin 2) : 𝓞 K5 := ![Oe0, omega_int] i

@[simp] lemma bvec_zero : bvec 0 = Oe0 := by simp [bvec]
@[simp] lemma bvec_one : bvec 1 = omega_int := by simp [bvec]

/-- ℚ-линейная независимость (1, ω) в K₅ (из PowerBasis `AdjoinRoot fQ (−1)`). -/
lemma linIndep_Q_one_omega :
    LinearIndependent ℚ (fun i : Fin 2 => ![((1 : K5)), omega] i) := by
  let pb : PowerBasis ℚ K5 := AdjoinRoot.powerBasis (K := ℚ)
    (f := QuadGeneric.fQ (-1)) (QuadGeneric.fQ_ne_zero (-1))
  have hdim : pb.dim = 2 := by
    change (AdjoinRoot.powerBasis (K := ℚ) (f := QuadGeneric.fQ (-1))
      (QuadGeneric.fQ_ne_zero (-1))).dim = 2
    rw [AdjoinRoot.powerBasis_dim]
    exact QuadGeneric.fQ_natDegree (-1)
  let e : Fin pb.dim ≃ Fin 2 := finCongr hdim
  let b : Module.Basis (Fin 2) ℚ K5 := pb.basis.reindex e
  have hb0 : b 0 = (1 : K5) := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (0 : Fin 2) = ⟨0, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow]
    simp
  have hb1 : b 1 = omega := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (1 : Fin 2) = ⟨1, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow, pow_one]
    change AdjoinRoot.root (QuadGeneric.fQ (-1)) = omega
    rfl
  have hfun : (fun i : Fin 2 => ![((1 : K5)), omega] i) = (fun i : Fin 2 => b i) := by
    funext i
    fin_cases i <;> simp [hb0, hb1]
  rw [hfun]
  exact b.linearIndependent

/-- ℚ-соотношение между 1 и ω тривиально. -/
lemma q_coord_eq_zero {u v : ℚ} (h : u • (1 : K5) + v • omega = 0) : u = 0 ∧ v = 0 := by
  have hsum : (∑ i ∈ (Finset.univ : Finset (Fin 2)),
      (fun i : Fin 2 => ![u, v] i) i •
        (fun i : Fin 2 => ![((1 : K5)), omega] i) i) = 0 := by
    rw [Fin.sum_univ_two]
    simpa using h
  have hLI : ∀ (s : Finset (Fin 2)) (g : Fin 2 → ℚ),
      (∑ i ∈ s, g i • (fun i : Fin 2 => ![((1 : K5)), omega] i) i) = 0 →
        ∀ i ∈ s, g i = 0 :=
    (linearIndependent_iff'.1 linIndep_Q_one_omega)
  let g : Fin 2 → ℚ := fun i => ![u, v] i
  have hg0 : g 0 = 0 := hLI Finset.univ g hsum 0 (by simp)
  have hg1 : g 1 = 0 := hLI Finset.univ g hsum 1 (by simp)
  exact ⟨by simpa [g] using hg0, by simpa [g] using hg1⟩

/-- ℤ-соотношение между 1 и ω тривиально. -/
lemma z_coord_eq_zero {a b : ℤ} (h : (a : ℤ) • (1 : K5) + (b : ℤ) • omega = 0) :
    a = 0 ∧ b = 0 := by
  have hQ : (a : ℚ) • (1 : K5) + (b : ℚ) • omega = 0 := by
    rw [← zsmul_eq_rat a (1 : K5), ← zsmul_eq_rat b omega]
    exact h
  rcases q_coord_eq_zero hQ with ⟨ha, hb⟩
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

/-- (Oe0, omega_int) ℤ-линейно независимы в 𝓞 K₅. -/
lemma linIndep_bvec : LinearIndependent ℤ bvec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have hzK : ((g 0 : ℤ) • (1 : K5) + (g 1 : ℤ) • omega) = 0 := by
    have hco := congrArg (fun t : 𝓞 K5 => (t : K5)) hg
    simpa [bvec, coe_Oe0, coe_omega_int] using hco
  rcases z_coord_eq_zero hzK with ⟨h0, h1⟩
  fin_cases i <;> assumption

/-- 𝓞 K₅ порождается (Oe0, omega_int) как ℤ-модуль. -/
lemma span_bvec_top : ⊤ ≤ Submodule.span ℤ (Set.range bvec) := by
  intro x _
  rcases integral_basis_coord x with ⟨a, b, hz⟩
  have hspan0 : (a : ℤ) • Oe0 ∈ Submodule.span ℤ (Set.range bvec) :=
    Submodule.smul_mem _ (a : ℤ) (Submodule.subset_span ⟨0, by simp [bvec]⟩)
  have hspan1 : (b : ℤ) • omega_int ∈ Submodule.span ℤ (Set.range bvec) :=
    Submodule.smul_mem _ (b : ℤ) (Submodule.subset_span ⟨1, by simp [bvec]⟩)
  have hsum : (a : ℤ) • Oe0 + (b : ℤ) • omega_int ∈
      Submodule.span ℤ (Set.range bvec) :=
    Submodule.add_mem _ hspan0 hspan1
  have hxeq : x = (a : ℤ) • Oe0 + (b : ℤ) • omega_int := by
    apply Subtype.ext
    calc
      (x : K5) = algebraMap ℚ K5 (a : ℚ) + algebraMap ℚ K5 (b : ℚ) * omega := hz
      _ = (((a : ℤ) • Oe0 : 𝓞 K5) : K5) + (((b : ℤ) • omega_int : 𝓞 K5) : K5) := by
        rw [coe_zsmul_one, coe_zsmul_omega]
      _ = (((a : ℤ) • Oe0 + (b : ℤ) • omega_int : 𝓞 K5) : K5) := by simp
  exact hxeq ▸ hsum

/-- **(1, ω) — ℤ-базис кольца целых 𝓞 K₅ = ℤ[ω] = ℤ[φ]** (закрытие цели
`𝓞 = ℤ[ω]` фазы 1 плана; аналог `ParamGround.ground_goal_obasis` для c = −1). -/
noncomputable def obasis : Module.Basis (Fin 2) ℤ (𝓞 K5) :=
  Module.Basis.mk linIndep_bvec span_bvec_top

@[simp] lemma coe_obasis_zero : ((obasis 0 : 𝓞 K5) : K5) = 1 := by
  simp [obasis, Module.Basis.mk_apply, bvec]

@[simp] lemma coe_obasis_one : ((obasis 1 : 𝓞 K5) : K5) = omega := by
  simp [obasis, Module.Basis.mk_apply, bvec]

/-- Следствие базиса: finrank ℤ (𝓞 K₅) = 2. -/
theorem finrank_ringOfIntegers : Module.finrank ℤ (𝓞 K5) = 2 := by
  rw [Module.finrank_eq_card_basis obasis]
  simp

/-- Если (1, ω) — ℤ-базис 𝓞, то discr K₅ = 1 − 4·(−1) = 5. -/
theorem discr_field_of_obasis' (b : Module.Basis (Fin 2) ℤ (𝓞 K5))
    (hb0 : (b 0 : K5) = 1) (hb1 : (b 1 : K5) = omega) :
    NumberField.discr K5 = 5 := by
  let bQ' : Module.Basis (Fin 2) ℚ K5 :=
    b.localizationLocalization ℚ (nonZeroDivisors ℤ) K5
  have hbQ0 : bQ' 0 = (1 : K5) := by simpa [bQ'] using hb0
  have hbQ1 : bQ' 1 = omega := by simpa [bQ'] using hb1
  have hdiscrQ : Algebra.discr ℚ bQ' = 5 := discr_of_basis' bQ' hbQ0 hbQ1
  have hdiscrZ : Algebra.discr ℤ b = (5 : ℤ) := by
    have hloc : (Algebra.discr ℤ b : ℚ) = Algebra.discr ℚ bQ' := by
      have h := Algebra.discr_localizationLocalization (R := ℤ) (Rₘ := ℚ) (Sₘ := K5)
        (M := nonZeroDivisors ℤ) b
      simpa [bQ'] using h.symm
    have hd : (Algebra.discr ℤ b : ℚ) = (5 : ℚ) := by rw [hloc, hdiscrQ]
    exact Rat.intCast_injective (by simpa using hd)
  exact (NumberField.discr_eq_discr K5 b).symm.trans hdiscrZ

/-- **discr K₅ = 5**. -/
theorem discr_K5 : NumberField.discr K5 = 5 :=
  discr_field_of_obasis' obasis coe_obasis_zero coe_obasis_one

-- =====================================================================
-- §6. БОНУС (фаза 2 плана): h(5) = classNumber K₅ = 1 (Минковский)
-- =====================================================================

/-- Граница Минковского выполнена: |discr K₅| = 5 < (2·(π/4)⁰·(2²/2!))² = 16. -/
theorem minkowski_bound_K5 :
    |NumberField.discr K5| <
      (2 * (Real.pi / 4) ^ NumberField.InfinitePlace.nrComplexPlaces K5 *
        ((Module.finrank ℚ K5) ^ (Module.finrank ℚ K5) /
          Nat.factorial (Module.finrank ℚ K5))) ^ 2 := by
  rw [discr_K5, nrComplexPlaces_K5, finrank_K5]
  norm_num

/-- 𝓞 K₅ — кольцо главных идеалов (Минковский). -/
theorem ringOfIntegers_PID_K5 : IsPrincipalIdealRing (𝓞 K5) :=
  RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt minkowski_bound_K5

/-- **h(5) = classNumber K₅ = 1** (безусловно). -/
theorem classNumber_K5 : NumberField.classNumber K5 = 1 :=
  (NumberField.classNumber_eq_one_iff).mpr ringOfIntegers_PID_K5

-- =====================================================================
-- §7. ВИТРИНА: полевые инварианты K₅ одной теоремой
-- =====================================================================

/-- **СВОДКА REALQ-L2 (фазы 1–2 плана)**: [K₅:ℚ] = 2, discr = 5, h(5) = 1,
r₁ = 2, r₂ = 0, 𝓞 K₅ = ℤ[ω] c ℤ-базисом (1, ω), и вещественное вложение ω ↦ φ
(мост к `RealqL.realqLGoal5`, где правая часть = 2·ln φ/√5). -/
theorem REALQ_L2_field_core :
    Module.finrank ℚ K5 = 2 ∧ NumberField.discr K5 = 5 ∧
      NumberField.classNumber K5 = 1 ∧
      NumberField.InfinitePlace.nrRealPlaces K5 = 2 ∧
      NumberField.InfinitePlace.nrComplexPlaces K5 = 0 ∧
      Module.finrank ℤ (𝓞 K5) = 2 ∧
      (∃ b : Module.Basis (Fin 2) ℤ (𝓞 K5), (b 0 : K5) = 1 ∧ (b 1 : K5) = omega) ∧
      (∃ f : K5 →+* ℝ, f omega = RealqL.phi) :=
  ⟨finrank_K5, discr_K5, classNumber_K5, nrRealPlaces_K5, nrComplexPlaces_K5,
    finrank_ringOfIntegers, ⟨obasis, coe_obasis_zero, coe_obasis_one⟩,
    ⟨embedPhi, embedPhi_omega⟩⟩

end RealqL3
