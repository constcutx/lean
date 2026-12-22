import realq_l3
import realq_l2
import Mathlib.NumberTheory.NumberField.Units.Regulator
import Mathlib.NumberTheory.NumberField.DedekindZeta

/-!
# realq_l4.lean — REALQ-L4: ЮНИТЫ, РЕГУЛЯТОР И ВЫЧЕТ ζ_{K₅} (фазы 3 и 6a плана)

Продолжение REALQ-L3 (полевое ядро K₅ = ℚ(√5), discr = 5, h(5) = 1).
Следующий компонент плана `ath/research/realq_lean_report.md` §4 — **фаза 3**:
классификация единиц O^× = {±φⁿ}, rank = 1, torsionOrder = 2, **regulator K₅ = ln φ**;
бонус — **фаза 6a**: безусловная формула вычета
`dedekindZeta_residue K₅ = 2·ln φ/√5` (геометрическая сторона формулы Дирихле;
остаётся аналитический мост ζ_{K₅} = ζ·L(χ₅) ⟹ L(1,χ₅) = 2·ln φ/√5).

## Что закрыто в этом файле (0 sorry/axiom/admit/unsafe, namespace `RealqL4`)

§1. **Единица φ в 𝓞 K₅**: `phiUnit : (𝓞 K₅)ˣ` (значение ω, обратная ω−1);
    места `wPhi`, `wConj` (значения на ω: φ и 1−φ), их различие,
    кардинальность мест = 2 и **дихотомия мест** (`w = wPhi ∨ w = wConj`).
§2. **Кручение**: `torsionOrder K₅ = 2` (из `mem_torsion` + вещественность:
    кручение — только ±1; новый кирпич вещественного случая).
§3. `rank K₅ = 1`.
§4. **Ключевая лемма о малых единицах**: единица x ∈ 𝓞 K₅ с
    1 ≤ σ₁(x) < φ равна 1 (координатный спуск + |N| = 1).
§5. **Классификация единиц**: ∀x, ∃n, x = ±φⁿ (`units_eq_pm_phi_zpow`);
    следствие — генерация: `closure {φ} ⊔ torsion = ⊤`.
§6. **ВИТРИНА — регулятор**: `regulator K₅ = ln φ`.
§7. **Фаза 6a**: `dedekindZeta_residue K₅ = 2·ln φ/√5` БЕЗУСЛОВНО.
§8. Витрины `REALQ_L3_units_regulator` и `REALQ_L4_residue_window`.
-/

set_option maxHeartbeats 1600000

noncomputable section

open RealqL3

open scoped NumberField

namespace RealqL4

-- =====================================================================
-- §0. Вспомогательные леммы
-- =====================================================================

/-- ‖(r : ℂ)‖ = |r|. -/
lemma norm_ofReal (r : ℝ) : ‖(r : ℂ)‖ = |r| := by
  have hpow : ‖(r : ℂ)‖ ^ 2 = |r| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_ofReal, sq_abs]
    ring
  nlinarith [hpow, norm_nonneg (r : ℂ), abs_nonneg r]

/-- embedPhi(algebraMap ℚ K₅ q) = q (согласие с ℚ). -/
@[simp] lemma embedPhi_ratCast (q : ℚ) : embedPhi (algebraMap ℚ K5 q) = (q : ℝ) :=
  RingHom.congr_fun (RingHom.ext_rat ((embedPhi.comp (algebraMap ℚ K5))) (algebraMap ℚ ℝ)) q

/-- embedPhiConj(algebraMap ℚ K₅ q) = q (согласие с ℚ). -/
@[simp] lemma embedPhiConj_ratCast (q : ℚ) :
    embedPhiConj (algebraMap ℚ K5 q) = (q : ℝ) :=
  RingHom.congr_fun (RingHom.ext_rat ((embedPhiConj.comp (algebraMap ℚ K5))) (algebraMap ℚ ℝ)) q

/-- embedPhi ∘ σ = embedPhiConj (сопряжение — второе вложение). -/
lemma embedPhi_comp_sigmaRing : embedPhi.comp sigmaRing = embedPhiConj := by
  apply AdjoinRoot.ringHom_ext
  · exact RingHom.ext_rat _ _
  · change embedPhi (sigmaRing omega) = embedPhiConj omega
    rw [sigmaRing_omega, embedPhiConj_omega, map_sub, map_one, embedPhi_omega]

/-- Точечная форма: embedPhi(σ x) = embedPhiConj x. -/
lemma embedPhi_sigmaRing (z : K5) : embedPhi (sigmaRing z) = embedPhiConj z :=
  RingHom.congr_fun embedPhi_comp_sigmaRing z

/-- Комплексное вложение, отвечающее ω ↦ φ (место wPhi). -/
noncomputable def embedPhiC : K5 →+* ℂ := Complex.ofRealHom.comp embedPhi

/-- Комплексное вложение, отвечающее ω ↦ 1−φ (место wConj). -/
noncomputable def embedPhiConjC : K5 →+* ℂ := Complex.ofRealHom.comp embedPhiConj

/-- Бесконечное место ω ↦ φ. -/
noncomputable def wPhi : NumberField.InfinitePlace K5 := NumberField.InfinitePlace.mk embedPhiC

/-- Бесконечное место ω ↦ 1−φ. -/
noncomputable def wConj : NumberField.InfinitePlace K5 :=
  NumberField.InfinitePlace.mk embedPhiConjC

@[simp] lemma wPhi_apply (z : K5) : wPhi z = ‖embedPhiC z‖ := rfl

@[simp] lemma wConj_apply (z : K5) : wConj z = ‖embedPhiConjC z‖ := rfl

lemma embedPhiC_omega : embedPhiC omega = (RealqL.phi : ℂ) := by
  change Complex.ofRealHom (embedPhi omega) = Complex.ofRealHom RealqL.phi
  rw [embedPhi_omega]

lemma embedPhiConjC_omega : embedPhiConjC omega = ((1 - RealqL.phi : ℝ) : ℂ) := by
  change Complex.ofRealHom (embedPhiConj omega) = Complex.ofRealHom (1 - RealqL.phi)
  rw [embedPhiConj_omega]

/-- wPhi(ω) = φ. -/
lemma wPhi_omega : wPhi omega = RealqL.phi := by
  show ‖embedPhiC omega‖ = RealqL.phi
  rw [embedPhiC_omega, norm_ofReal, abs_of_pos RealqL.phi_gt_zero]

/-- wConj(ω) = φ − 1. -/
lemma wConj_omega : wConj omega = RealqL.phi - 1 := by
  show ‖embedPhiConjC omega‖ = RealqL.phi - 1
  rw [embedPhiConjC_omega, norm_ofReal, abs_of_neg (by linarith [RealqL.phi_gt_one])]
  ring

/-- Два места различны. -/
lemma wPhi_ne_wConj : wPhi ≠ wConj := by
  intro h
  have h1 := congrArg (fun w : NumberField.InfinitePlace K5 => w omega) h
  rw [wPhi_omega, wConj_omega] at h1
  linarith [RealqL.phi_gt_one]

/-- Кардинальность бесконечных мест: 2. -/
theorem card_infinitePlace_K5 : Fintype.card (NumberField.InfinitePlace K5) = 2 := by
  simp [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    nrRealPlaces_K5, nrComplexPlaces_K5]

/-- **Дихотомия мест**: любое бесконечное место K₅ — это wPhi или wConj. -/
theorem infinitePlace_eq_phi_or_conj (w : NumberField.InfinitePlace K5) :
    w = wPhi ∨ w = wConj := by
  classical
  by_contra h
  push_neg at h
  obtain ⟨h1, h2⟩ := h
  have h3 : ({wPhi, wConj, w} : Finset (NumberField.InfinitePlace K5)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact fun hh => h2 hh.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨wPhi_ne_wConj, fun hh => h1 hh.symm⟩
  have hle := Finset.card_le_univ ({wPhi, wConj, w} : Finset (NumberField.InfinitePlace K5))
  rw [card_infinitePlace_K5] at hle
  omega

-- =====================================================================
-- §1. Единица φ = ω ∈ (𝓞 K₅)ˣ и гомоморфизм kappa
-- =====================================================================

/-- ω − 1 ∈ 𝓞 K₅ (целый элемент). -/
def winv : 𝓞 K5 := ⟨omega - 1, omega_isIntegral.sub isIntegral_one⟩

/-- **φ = ω как единица 𝓞 K₅** (норма −1: обратная — ω−1). -/
def phiUnit : (𝓞 K5)ˣ where
  val := omega_int
  inv := winv
  val_inv := by
    apply Subtype.ext
    show (omega : K5) * (omega - 1) = 1
    have h := omega_sq'
    calc omega * (omega - 1) = omega ^ 2 - omega := by ring
      _ = 1 := by rw [h]; ring
  inv_val := by
    apply Subtype.ext
    show (omega - 1) * (omega : K5) = 1
    have h := omega_sq'
    calc (omega - 1) * omega = omega ^ 2 - omega := by ring
      _ = 1 := by rw [h]; ring

/-- Коэрция единиц 𝓞 K₅ → K₅ как мономорфизм групп. -/
def kappa : (𝓞 K5)ˣ →* K5 :=
  ((algebraMap (𝓞 K5) K5).toMonoidHom).comp (Units.coeHom (𝓞 K5))

lemma coe_eq_kappa (u : (𝓞 K5)ˣ) : (algebraMap (𝓞 K5) K5) (u : 𝓞 K5) = kappa u := rfl

lemma kappa_injective : Function.Injective kappa := by
  intro u v h
  apply Units.ext
  apply Subtype.ext
  have h' : ((u : 𝓞 K5) : K5) = ((v : 𝓞 K5) : K5) := by
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact h
  exact h'

@[simp] lemma val_phiUnit : ((phiUnit : (𝓞 K5)ˣ) : 𝓞 K5) = omega_int := rfl

@[simp] lemma algebraMap_omega_int : (algebraMap (𝓞 K5) K5) omega_int = omega :=
  (NumberField.RingOfIntegers.coe_eq_algebraMap omega_int).symm.trans coe_omega_int

@[simp] lemma kappa_phiUnit : kappa phiUnit = omega := by
  rw [← coe_eq_kappa, val_phiUnit, algebraMap_omega_int]

lemma kappa_inv (u : (𝓞 K5)ˣ) : kappa u⁻¹ = (kappa u)⁻¹ := by
  have h : kappa u⁻¹ * kappa u = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  exact eq_inv_of_mul_eq_one_left h

lemma kappa_neg (u : (𝓞 K5)ˣ) : kappa (-u) = -kappa u := by
  rw [← coe_eq_kappa, ← coe_eq_kappa u, Units.val_neg, map_neg]

lemma kappa_ne_zero (u : (𝓞 K5)ˣ) : kappa u ≠ 0 := by
  intro h
  have hcontra : (1 : K5) = 0 := by
    calc (1 : K5) = kappa (u * u⁻¹) := by rw [mul_inv_cancel, map_one]
      _ = kappa u * kappa u⁻¹ := by rw [map_mul]
      _ = 0 := by rw [h, zero_mul]
  exact one_ne_zero hcontra

@[simp] lemma kappa_neg_one : kappa (-1 : (𝓞 K5)ˣ) = -1 := by
  show (algebraMap (𝓞 K5) K5) (((-1 : (𝓞 K5)ˣ) : 𝓞 K5)) = -1
  rw [Units.val_neg, Units.val_one, map_neg, map_one]

/-- Композиция embedPhi ∘ kappa как мультипликативный гомоморфизм (𝓞 K₅)ˣ →* ℝ. -/
def gamma : (𝓞 K5)ˣ →* ℝ := embedPhi.toMonoidHom.comp kappa

@[simp] lemma gamma_apply (u : (𝓞 K5)ˣ) : gamma u = embedPhi (kappa u) := rfl

lemma gamma_inv (u : (𝓞 K5)ˣ) : gamma u⁻¹ = (gamma u)⁻¹ := by
  have h : gamma u⁻¹ * gamma u = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  exact eq_inv_of_mul_eq_one_left h

@[simp] lemma gamma_phiUnit : gamma phiUnit = RealqL.phi := by
  rw [gamma_apply, kappa_phiUnit, embedPhi_omega]

-- =====================================================================
-- §2. Кручение: только ±1; torsionOrder = 2
-- =====================================================================

/-- Кручение = {±1}: вещественность K₅ убивает все корни из единицы, кроме ±1
(для чётной степени [K₅:ℚ] = 2 mathlib-лемма про нечётную степень неприменима). -/
theorem torsion_eq_one_or_neg_one (x : NumberField.Units.torsion K5) :
    ((x : NumberField.Units.torsion K5) : (𝓞 K5)ˣ) = 1 ∨
      ((x : NumberField.Units.torsion K5) : (𝓞 K5)ˣ) = -1 := by
  have hw : wPhi (kappa (x : (𝓞 K5)ˣ)) = 1 := by
    have hx := (NumberField.Units.mem_torsion K5).mp x.2 wPhi
    rw [coe_eq_kappa] at hx
    exact hx
  have habs : |embedPhi (kappa (x : (𝓞 K5)ˣ))| = 1 := by
    have hw' : ‖embedPhiC (kappa (x : (𝓞 K5)ˣ))‖ = 1 := hw
    have h1 : embedPhiC (kappa (x : (𝓞 K5)ˣ)) =
        ((embedPhi (kappa (x : (𝓞 K5)ˣ)) : ℝ) : ℂ) := rfl
    rw [h1, norm_ofReal] at hw'
    exact hw'
  have hs2 : embedPhi (kappa (x : (𝓞 K5)ˣ)) ^ 2 = 1 := by
    rw [← sq_abs, habs]
    norm_num
  rcases sq_eq_one_iff.mp hs2 with h | h
  · left
    have hk1 : kappa (x : (𝓞 K5)ˣ) = 1 := by
      apply embedPhi.injective
      rw [h]
      simp
    exact kappa_injective (by simpa using hk1)
  · right
    have hk1 : kappa (x : (𝓞 K5)ˣ) = -1 := by
      apply embedPhi.injective
      rw [h]
      simp
    exact kappa_injective (by simpa using hk1)

/-- **torsionOrder K₅ = 2**. -/
theorem torsionOrder_K5 : NumberField.Units.torsionOrder K5 = 2 := by
  classical
  letI : Fintype (NumberField.Units.torsion K5) := Fintype.ofFinite _
  rw [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card]
  refine Finset.card_eq_two.2 ⟨(1 : NumberField.Units.torsion K5),
    ⟨(-1 : (𝓞 K5)ˣ),
      show (-1 : (𝓞 K5)ˣ) ∈ NumberField.Units.torsion K5 from neg_one_mem_torsion⟩,
    ?_, Finset.ext fun x => ⟨fun _ => ?_, fun _ => Finset.mem_univ x⟩⟩
  · simp [← Subtype.coe_ne_coe]
  · rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
    exact torsion_eq_one_or_neg_one x

-- =====================================================================
-- §3. rank K₅ = 1
-- =====================================================================

theorem rank_K5 : NumberField.Units.rank K5 = 1 := by
  change Fintype.card (NumberField.InfinitePlace K5) - 1 = 1
  rw [card_infinitePlace_K5]

-- =====================================================================
-- §4. Ключевая лемма: нет единиц в [1, φ)
-- =====================================================================

/-- N(a + bω) = a² + ab − b² (координатная норма). -/
def coordNorm (a b : ℤ) : ℤ := a ^ 2 + a * b - b ^ 2

/-- kappa x · σ(kappa x) = alg(coordNorm a b) для x = a + bω. -/
lemma mul_sigmaRing_eq_alg_coordNorm {x : (𝓞 K5)ˣ} {a b : ℤ}
    (hx : kappa x = algebraMap ℚ K5 (a : ℚ) + algebraMap ℚ K5 (b : ℚ) * omega) :
    kappa x * sigmaRing (kappa x) = algebraMap ℚ K5 ((coordNorm a b : ℤ) : ℚ) := by
  have hσx : sigmaRing (kappa x) =
      algebraMap ℚ K5 (a : ℚ) + algebraMap ℚ K5 (b : ℚ) * (1 - omega) := by
    rw [hx, map_add, map_mul, sigmaRing_algebraMap, sigmaRing_algebraMap, sigmaRing_omega]
  rw [hσx, hx, norm_form_neg_one (a : ℚ) (b : ℚ)]
  congr 1
  rw [coordNorm]
  push_cast
  ring

/-- **|N(x)| = 1 для единицы** (спуск: x·σx = alg(N), w·σw = alg(Nw) для w = x⁻¹,
σ(xw) = 1 ⟹ N·Nw = 1 в ℤ). -/
lemma abs_coordNorm_eq_one {x : (𝓞 K5)ˣ} {a b : ℤ}
    (hx : kappa x = algebraMap ℚ K5 (a : ℚ) + algebraMap ℚ K5 (b : ℚ) * omega) :
    |coordNorm a b| = 1 := by
  obtain ⟨c, d, hw0⟩ := integral_basis_coord (x⁻¹ : (𝓞 K5)ˣ)
  have hw : kappa (x⁻¹ : (𝓞 K5)ˣ) =
      algebraMap ℚ K5 (c : ℚ) + algebraMap ℚ K5 (d : ℚ) * omega := by
    rw [← coe_eq_kappa]
    exact hw0
  have hNx := mul_sigmaRing_eq_alg_coordNorm hx
  have hNw := mul_sigmaRing_eq_alg_coordNorm hw
  have hxw : kappa x * kappa (x⁻¹ : (𝓞 K5)ˣ) = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have hσprod : sigmaRing (kappa x) * sigmaRing (kappa (x⁻¹ : (𝓞 K5)ˣ)) = 1 := by
    rw [← map_mul, hxw, map_one]
  have hprod : algebraMap ℚ K5 ((coordNorm a b : ℤ) : ℚ) *
      algebraMap ℚ K5 ((coordNorm c d : ℤ) : ℚ) = 1 := by
    rw [← hNx, ← hNw]
    calc (kappa x * sigmaRing (kappa x)) *
          (kappa (x⁻¹ : (𝓞 K5)ˣ) * sigmaRing (kappa (x⁻¹ : (𝓞 K5)ˣ)))
        = (kappa x * kappa (x⁻¹ : (𝓞 K5)ˣ)) *
          (sigmaRing (kappa x) * sigmaRing (kappa (x⁻¹ : (𝓞 K5)ˣ))) := by ring
      _ = 1 := by rw [hxw, hσprod, one_mul]
  have hQ : ((coordNorm a b : ℤ) : ℚ) * ((coordNorm c d : ℤ) : ℚ) = 1 := by
    apply (algebraMap ℚ K5).injective
    rw [map_mul, map_one]
    exact hprod
  have hZ : coordNorm a b * coordNorm c d = 1 := by
    have hQ' : (((coordNorm a b * coordNorm c d : ℤ)) : ℚ) = ((1 : ℤ) : ℚ) := by
      push_cast
      exact hQ
    exact_mod_cast hQ'
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hZ with h | h <;> rw [h] <;> norm_num

/-- **Ключевая лемма**: единица x ∈ 𝓞 K₅ с 1 ≤ σ₁(x) < φ равна 1. -/
theorem unit_eq_one_of_embedPhi_mem {x : (𝓞 K5)ˣ}
    (h1 : 1 ≤ embedPhi (kappa x)) (h2 : embedPhi (kappa x) < RealqL.phi) : x = 1 := by
  obtain ⟨a, b, hx0⟩ := integral_basis_coord (x : 𝓞 K5)
  have hx : kappa x = algebraMap ℚ K5 (a : ℚ) + algebraMap ℚ K5 (b : ℚ) * omega := by
    rw [← coe_eq_kappa]
    exact hx0
  have hxφ : embedPhi (kappa x) = (a : ℝ) + (b : ℝ) * RealqL.phi := by
    have h := congrArg embedPhi hx
    rw [map_add, map_mul, embedPhi_omega, embedPhi_ratCast, embedPhi_ratCast] at h
    push_cast at h
    exact h
  have hxψ : embedPhiConj (kappa x) = (a : ℝ) + (b : ℝ) * (1 - RealqL.phi) := by
    have h := congrArg embedPhiConj hx
    rw [map_add, map_mul, embedPhiConj_omega, embedPhiConj_ratCast, embedPhiConj_ratCast] at h
    push_cast at h
    exact h
  have hnorm := abs_coordNorm_eq_one (x := x) (a := a) (b := b) hx
  have hNabs : |((coordNorm a b : ℤ) : ℝ)| = 1 := by
    rw [← Int.cast_abs, hnorm]
    norm_num
  have hprod : embedPhi (kappa x) * embedPhiConj (kappa x) = ((coordNorm a b : ℤ) : ℝ) := by
    have h := congrArg embedPhi (mul_sigmaRing_eq_alg_coordNorm (x := x) hx)
    rw [map_mul, embedPhi_sigmaRing, embedPhi_ratCast] at h
    push_cast at h
    exact h
  have hxφ_pos : 0 < embedPhi (kappa x) := lt_of_lt_of_le zero_lt_one h1
  have hmul : embedPhi (kappa x) * |embedPhiConj (kappa x)| = 1 := by
    rw [← abs_of_pos hxφ_pos, ← abs_mul, hprod]
    exact hNabs
  have hψ_abs : |embedPhiConj (kappa x)| ≤ 1 := by
    calc |embedPhiConj (kappa x)| = 1 * |embedPhiConj (kappa x)| := (one_mul _).symm
      _ ≤ embedPhi (kappa x) * |embedPhiConj (kappa x)| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = 1 := hmul
  have hdiff : embedPhi (kappa x) - embedPhiConj (kappa x) =
      (b : ℝ) * (2 * RealqL.phi - 1) := by
    rw [hxφ, hxψ]
    ring
  have h2φ1_pos : 0 < 2 * RealqL.phi - 1 := by linarith [RealqL.phi_gt_one]
  have hdiff_nonneg : 0 ≤ embedPhi (kappa x) - embedPhiConj (kappa x) := by
    have hle := le_abs_self (embedPhiConj (kappa x))
    linarith [hψ_abs, h1]
  have hdiff_lt : embedPhi (kappa x) - embedPhiConj (kappa x) < 3 := by
    have hφ2 : RealqL.phi < 2 := by linarith [RealqL.phi_bounds.2]
    have hle := neg_abs_le (embedPhiConj (kappa x))
    linarith [h2, hψ_abs, hφ2]
  have hb_nonneg : 0 ≤ b := by
    by_contra hneg
    push_neg at hneg
    have h1' : (b : ℝ) < 0 := by exact_mod_cast hneg
    have : (b : ℝ) * (2 * RealqL.phi - 1) < 0 := mul_neg_of_neg_of_pos h1' h2φ1_pos
    linarith [hdiff, hdiff_nonneg]
  have hb_lt : b < 2 := by
    by_contra hge
    push_neg at hge
    have hge' : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hge
    have hφ1 : (1 : ℝ) < 2 * RealqL.phi - 1 := by linarith [RealqL.phi_gt_one]
    have : 3 < (b : ℝ) * (2 * RealqL.phi - 1) := by
      nlinarith [hge', hφ1, RealqL.phi_bounds.1]
    linarith [hdiff, hdiff_lt]
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases hb01 with hb | hb
  · have ha_eq : a = 1 := by
      have hxφ' : (a : ℝ) = embedPhi (kappa x) := by
        rw [hxφ, hb]
        push_cast
        ring
      have ha_ge : (1 : ℤ) ≤ a := by
        have : (1 : ℝ) ≤ (a : ℝ) := by linarith [hxφ', h1]
        exact_mod_cast this
      have ha_lt : a < 2 := by
        have : (a : ℝ) < 2 := by linarith [hxφ', h2, RealqL.phi_bounds.2]
        exact_mod_cast this
      omega
    apply kappa_injective
    rw [map_one, hx, hb, ha_eq]
    norm_num
  · exfalso
    have hxφ' : (a : ℝ) + RealqL.phi = embedPhi (kappa x) := by
      rw [hxφ, hb]
      push_cast
      ring
    have ha_lt : a < 0 := by
      have : (a : ℝ) < 0 := by linarith [hxφ', h2]
      exact_mod_cast this
    have ha_gt : (-1 : ℤ) < a := by
      have hφ2 : RealqL.phi < 2 := by linarith [RealqL.phi_bounds.2]
      have : (-1 : ℝ) < (a : ℝ) := by linarith [hxφ', h1, hφ2]
      exact_mod_cast this
    omega

-- =====================================================================
-- §5. Классификация единиц: x = ±φⁿ
-- =====================================================================

/-- Границы по floor: для s ≥ 1 найдётся n ≥ 0 с φⁿ ≤ s < φⁿ⁺¹. -/
theorem exists_phi_zpow_bounds {s : ℝ} (hs : 1 ≤ s) :
    ∃ n : ℤ, 0 ≤ n ∧ RealqL.phi ^ n ≤ s ∧ s < RealqL.phi ^ (n + 1) := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hlogφ : 0 < Real.log RealqL.phi := RealqL.log_phi_pos
  let n : ℤ := ⌊Real.log s / Real.log RealqL.phi⌋
  have hr_nonneg : 0 ≤ Real.log s / Real.log RealqL.phi :=
    div_nonneg (Real.log_nonneg hs) (le_of_lt hlogφ)
  have hn : 0 ≤ n := by
    change 0 ≤ ⌊Real.log s / Real.log RealqL.phi⌋
    rw [Int.floor_nonneg]
    exact hr_nonneg
  refine ⟨n, hn, ?_, ?_⟩
  · have hmul : (n : ℝ) * Real.log RealqL.phi ≤ Real.log s :=
      (le_div_iff₀ hlogφ).mp (Int.floor_le _)
    apply (Real.log_le_log_iff (zpow_pos RealqL.phi_gt_zero n) hs0).mp
    rw [Real.log_zpow]
    exact hmul
  · have hfloor : Real.log s / Real.log RealqL.phi < (n : ℝ) + 1 :=
      Int.lt_floor_add_one (Real.log s / Real.log RealqL.phi)
    have hmul : Real.log s < ((n : ℝ) + 1) * Real.log RealqL.phi :=
      (div_lt_iff₀ hlogφ).mp hfloor
    apply (Real.log_lt_log_iff hs0 (zpow_pos RealqL.phi_gt_zero (n + 1))).mp
    rw [Real.log_zpow]
    have : ((n + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [this]
    exact hmul

/-- Единица с σ₁ ≥ 1 — степень φ. -/
theorem pos_unit_ge_one_eq_phi_zpow {x : (𝓞 K5)ˣ} (h1 : 1 ≤ embedPhi (kappa x)) :
    ∃ n : ℤ, x = phiUnit ^ n := by
  obtain ⟨n, hn0, hlo, hhi⟩ := exists_phi_zpow_bounds h1
  let k : ℕ := n.toNat
  have hk : (k : ℤ) = n := Int.toNat_of_nonneg hn0
  have hlo' : RealqL.phi ^ k ≤ embedPhi (kappa x) := by
    rw [← hk] at hlo
    rwa [zpow_natCast] at hlo
  have hhi' : embedPhi (kappa x) < RealqL.phi ^ (k + 1) := by
    have hk1 : ((k + 1 : ℕ) : ℤ) = n + 1 := by
      push_cast
      rw [hk]
    rw [← hk1] at hhi
    rwa [zpow_natCast] at hhi
  let y : (𝓞 K5)ˣ := x * (phiUnit ^ k)⁻¹
  have hpow : 0 < RealqL.phi ^ k := pow_pos RealqL.phi_gt_zero k
  have hyφ : embedPhi (kappa y) = embedPhi (kappa x) / RealqL.phi ^ k := by
    show gamma y = gamma x / RealqL.phi ^ k
    show gamma (x * (phiUnit ^ k)⁻¹) = gamma x / RealqL.phi ^ k
    rw [map_mul, gamma_inv, map_pow, gamma_phiUnit, div_eq_mul_inv]
  have hy1 : 1 ≤ embedPhi (kappa y) := by
    rw [hyφ, le_div_iff₀ hpow]
    simpa using hlo'
  have hy2 : embedPhi (kappa y) < RealqL.phi := by
    rw [hyφ, div_lt_iff₀ hpow]
    have hφk : RealqL.phi * RealqL.phi ^ k = RealqL.phi ^ (k + 1) := by
      rw [pow_succ]; ring
    rw [hφk]
    exact hhi'
  have hy : y = 1 := unit_eq_one_of_embedPhi_mem hy1 hy2
  refine ⟨n, ?_⟩
  have h2 : (x * (phiUnit ^ k)⁻¹) * phiUnit ^ k = phiUnit ^ k := by
    have h2' : y * phiUnit ^ k = phiUnit ^ k := by rw [hy, one_mul]
    simpa [y] using h2'
  rw [mul_assoc, inv_mul_cancel, mul_one] at h2
  rw [← hk]
  exact h2

/-- Положительная единица — степень φ. -/
theorem pos_unit_eq_phi_zpow {x : (𝓞 K5)ˣ} (hs : 0 < embedPhi (kappa x)) :
    ∃ n : ℤ, x = phiUnit ^ n := by
  by_cases h1 : 1 ≤ embedPhi (kappa x)
  · exact pos_unit_ge_one_eq_phi_zpow h1
  · have hslt : embedPhi (kappa x) < 1 := not_le.mp h1
    have hinv : embedPhi (kappa (x⁻¹ : (𝓞 K5)ˣ)) = (embedPhi (kappa x))⁻¹ := by
      show gamma (x⁻¹ : (𝓞 K5)ˣ) = (gamma x)⁻¹
      exact gamma_inv x
    have hxinv : 1 ≤ embedPhi (kappa (x⁻¹ : (𝓞 K5)ˣ)) := by
      rw [hinv]
      exact le_of_lt ((one_lt_inv₀ hs).2 hslt)
    obtain ⟨m, hm⟩ := pos_unit_ge_one_eq_phi_zpow hxinv
    refine ⟨-m, ?_⟩
    rw [zpow_neg, ← hm]
    simp

/-- **КЛАССИФИКАЦИЯ ЕДИНИЦ**: каждая единица 𝓞 K₅ — это ±φⁿ. -/
theorem units_eq_pm_phi_zpow (x : (𝓞 K5)ˣ) :
    ∃ n : ℤ, x = phiUnit ^ n ∨ x = -(phiUnit ^ n) := by
  have hne : embedPhi (kappa x) ≠ 0 := by
    intro h
    exact kappa_ne_zero x (embedPhi.injective (by simpa using h))
  by_cases hs : 0 < embedPhi (kappa x)
  · obtain ⟨n, hn⟩ := pos_unit_eq_phi_zpow hs
    exact ⟨n, Or.inl hn⟩
  · have hlt0 : embedPhi (kappa x) < 0 := lt_of_le_of_ne (not_lt.mp hs) hne
    have hpos' : 0 < embedPhi (kappa (-x : (𝓞 K5)ˣ)) := by
      rw [kappa_neg, map_neg]
      exact neg_pos.mpr hlt0
    obtain ⟨n, hn⟩ := pos_unit_eq_phi_zpow hpos'
    refine ⟨n, Or.inr ?_⟩
    rw [← hn]
    exact (neg_neg x).symm

-- =====================================================================
-- §6. Регулятор: R = ln φ
-- =====================================================================

/-- Постоянное семейство [φ] (индексы Fin (rank K₅)). -/
noncomputable def phiFamily : Fin (NumberField.Units.rank K5) → (𝓞 K5)ˣ :=
  fun _ => phiUnit

/-- φ генерирует юниты вместе с кручением. -/
theorem closure_phiUnit_sup_torsion_top :
    Subgroup.closure (Set.range phiFamily) ⊔ NumberField.Units.torsion K5 = ⊤ := by
  apply le_antisymm le_top
  intro x _
  rcases units_eq_pm_phi_zpow x with ⟨n, hx | hx⟩
  · rw [hx]
    apply Subgroup.mem_sup_left
    apply Subgroup.zpow_mem
    apply Subgroup.subset_closure
    exact ⟨⟨0, by rw [rank_K5]; norm_num⟩, rfl⟩
  · rw [hx]
    have hneg : -(phiUnit ^ n) = (-1 : (𝓞 K5)ˣ) * phiUnit ^ n := by simp
    rw [hneg]
    apply Subgroup.mul_mem _
    · apply Subgroup.mem_sup_right
      exact neg_one_mem_torsion
    · apply Subgroup.mem_sup_left
      apply Subgroup.zpow_mem
      apply Subgroup.subset_closure
      exact ⟨⟨0, by rw [rank_K5]; norm_num⟩, rfl⟩

@[simp] lemma wPhi_phiUnit : wPhi (kappa phiUnit) = RealqL.phi := by
  rw [kappa_phiUnit, wPhi_omega]

/-- Мест 2, ранг 1 — тип индекса семейства регулятора непуст. -/
lemma rank_K5_pos : 0 < NumberField.Units.rank K5 := by
  rw [rank_K5]; norm_num

/-- Минимальная единица генерирует регулятор: regOfFamily [φ] = regulator K₅. -/
theorem regulator_eq_regOfFamily_phiUnit :
    NumberField.Units.regulator K5 = NumberField.Units.regOfFamily phiFamily := by
  have hdiv := NumberField.Units.regOfFamily_div_regulator (K := K5) phiFamily
  rw [closure_phiUnit_sup_torsion_top, Subgroup.index_top, Nat.cast_one] at hdiv
  exact ((div_eq_one_iff_eq (NumberField.Units.regulator_ne_zero K5)).mp hdiv).symm

/-- Явное det-вычисление регулятора семейства [φ]: |log(1−φ)| = log φ. -/
theorem regOfFamily_phiUnit_eq_log :
    NumberField.Units.regOfFamily phiFamily = Real.log RealqL.phi := by
  classical
  have hcardW : Fintype.card {w : NumberField.InfinitePlace K5 // w ≠ wConj} = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨⟨wPhi, wPhi_ne_wConj⟩, ?_⟩
    intro y
    apply Subtype.ext
    rcases infinitePlace_eq_phi_or_conj y.1 with h | h
    · exact h
    · exact absurd h y.2
  have hcardF : Fintype.card (Fin (NumberField.Units.rank K5)) = 1 := by
    rw [rank_K5]; simp
  let e : {w : NumberField.InfinitePlace K5 // w ≠ wConj} ≃
      Fin (NumberField.Units.rank K5) :=
    Fintype.equivOfCardEq (by rw [hcardW, hcardF])
  let k : {w : NumberField.InfinitePlace K5 // w ≠ wConj} := ⟨wPhi, wPhi_ne_wConj⟩
  rw [NumberField.Units.regOfFamily_eq_det phiFamily wConj e,
    Matrix.det_eq_elem_of_card_eq_one hcardW k]
  simp only [Matrix.of_apply, k, phiFamily]
  rw [coe_eq_kappa, kappa_phiUnit]
  change |(NumberField.InfinitePlace.mult wPhi : ℝ) * Real.log (wPhi omega)| =
    Real.log RealqL.phi
  rw [wPhi_omega]
  have hm : (NumberField.InfinitePlace.mult wPhi : ℝ) = 1 := by
    rw [NumberField.IsTotallyReal.mult_eq]
    norm_num
  rw [hm, one_mul, abs_of_pos RealqL.log_phi_pos]

/-- **ВИТРИНА — РЕГУЛЯТОР K₅**: R(K₅) = ln φ. -/
theorem regulator_K5 : NumberField.Units.regulator K5 = Real.log RealqL.phi :=
  regulator_eq_regOfFamily_phiUnit.trans regOfFamily_phiUnit_eq_log

/-- Certified окно регулятора: 0.48121182 < R < 0.48121183. -/
theorem regulator_K5_bounds :
    48121182 / 10 ^ 8 < NumberField.Units.regulator K5 ∧
      NumberField.Units.regulator K5 < 48121183 / 10 ^ 8 := by
  rw [regulator_K5]
  exact RealqL2.log_phi_bounds

-- =====================================================================
-- §7. Фаза 6a: вычет ζ_{K₅} БЕЗУСЛОВНО = 2·ln φ/√5
-- =====================================================================

/-- **Формула вычета для K₅**: Res ζ_{K₅} = 2·ln φ/√5 — безусловно. -/
theorem dedekindZeta_residue_K5 :
    NumberField.dedekindZeta_residue K5 = 2 * Real.log RealqL.phi / Real.sqrt 5 := by
  rw [NumberField.dedekindZeta_residue_def]
  rw [nrRealPlaces_K5, nrComplexPlaces_K5, classNumber_K5, torsionOrder_K5, regulator_K5,
    discr_K5]
  norm_num
  have h5 : (Real.sqrt 5 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos (by norm_num))
  field_simp
  ring

-- =====================================================================
-- §8. ВИТРИНЫ
-- =====================================================================

/-- **СВОДКА REALQ-L4 (фазы 3 + 6a)**: rank = 1, torsionOrder = 2,
regulator = ln φ (с certified окном), классификация единиц ±φⁿ,
генерация юнитов и безусловная формула вычета Res ζ_{K₅} = 2·ln φ/√5. -/
theorem REALQ_L3_units_regulator :
    NumberField.Units.rank K5 = 1 ∧
      NumberField.Units.torsionOrder K5 = 2 ∧
      NumberField.Units.regulator K5 = Real.log RealqL.phi ∧
      (48121182 / 10 ^ 8 < NumberField.Units.regulator K5 ∧
        NumberField.Units.regulator K5 < 48121183 / 10 ^ 8) ∧
      (∀ x : (𝓞 K5)ˣ, ∃ n : ℤ, x = phiUnit ^ n ∨ x = -(phiUnit ^ n)) ∧
      Subgroup.closure (Set.range phiFamily) ⊔ NumberField.Units.torsion K5 = ⊤ ∧
      NumberField.dedekindZeta_residue K5 = 2 * Real.log RealqL.phi / Real.sqrt 5 :=
  ⟨rank_K5, torsionOrder_K5, regulator_K5, regulator_K5_bounds, units_eq_pm_phi_zpow,
    closure_phiUnit_sup_torsion_top, dedekindZeta_residue_K5⟩

/-- Вторая витрина: R = ln φ и Res = 2 ln φ/√5 плюс certified окно 0.43040893…95. -/
theorem REALQ_L4_residue_window :
    (NumberField.Units.regulator K5 = Real.log RealqL.phi) ∧
      (NumberField.dedekindZeta_residue K5 = 2 * Real.log RealqL.phi / Real.sqrt 5) ∧
      (43040893 / 10 ^ 8 < 2 * Real.log RealqL.phi / Real.sqrt 5 ∧
        2 * Real.log RealqL.phi / Real.sqrt 5 < 43040895 / 10 ^ 8) :=
  ⟨regulator_K5, dedekindZeta_residue_K5, RealqL2.logSine_rhs_bounds⟩

#print axioms REALQ_L3_units_regulator
#print axioms regulator_K5
#print axioms units_eq_pm_phi_zpow
#print axioms dedekindZeta_residue_K5

end RealqL4
