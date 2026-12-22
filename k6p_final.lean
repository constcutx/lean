import k6p_identity
import k6p_basis_close
import k2p_final
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# k6p_final.lean — 🏆 ФИНАЛ K6p-КОНВЕЙЕРА: h(−6p) = h(−24p) = classNumber ℚ(√−6p)
(namespace `K6pFinal`; mathlib @5aedf732; 0 sorry/axiom/admit/unsafe)

ЗАМЫКАНИЕ конвейера K6p = ℚ(√−6p) (дискриминант D = −24p = 4·(−6p), −6p ≡ 2 mod 4,
p ≡ 3 mod 4, p ≠ 3):

  🏆 `main_theorem_K6p`: (classNumber (K6P p) : ℂ) = h(−24p) = −S6/(24p),
     S6 = Σ_{a < 24p} χ_{−24p}(a)·a;  χ_{−24p} = χ₄·χ₈·(·/3)·(·/p) = χ₈'·χ₃·χ_p.

Характер χ_{−24p} = χ_{−8} ⊗ χ₃ ⊗ χ_p реализован как `MulChar (ZMod (24p)) ℂ`
(CRT 24p ≅ 24 × p; 24 ≅ 8 × 3): `chi24C` = χ₈' ⊗ χ₃ на ZMod 24 (χ₈' = χ₄·χ₈ — уже
в mathlib), `chi6pM` = chi24C ⊗ χ_p. Все χ-кирпичи закрыты без гипотез:
инверсия (unit + три не-unit ветви: 2|n — сдвиг 12p; 3|n — орбита 8p с Σχ₃ = 0;
p|n — орбита 24 с Σχ_p = 0), τ(χ_{24p}) = i√(24p) (CRT-мультипликативность
`gaussSum_crt`, перекрёстные множители: χ_{−24}(11) = −1, χ_{−24p}(p+24) = 1).

Сборка: ζ_{K6p} = ζ·L(χ_{−24p}) (из закрытого `K6pIdentity.coeff_identity_K6p_proved`)
⟹ L(1,χ) = π·h/√(24p); формула Дирихле (каркас `GlueM.glue_m_formula`) + Абель-мост
(`K5pFinal.lfunction_bridge_M`) ⟹ сравнение.

Компиляция (cwd = ath/lean):
  python3 ath/lean/m2_compile.py k6p_final --olean --timeout 1800
-/

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators Real Topology NumberField LSeries.notation
open Finset Filter
open Complex
open K6pGround

namespace K6pFinal

-- =====================================================================
-- §0. ℂ-ХАРАКТЕРЫ: χ₈' = χ₄·χ₈ (mod 8), chi24C = χ₈'⊗χ₃ (mod 24),
--     chi6pM = chi24C⊗χ_p (mod 24p) — CRT-конструкция
-- =====================================================================

/-- ℂ-лифт `ZMod.χ₈' = χ₄·χ₈ = χ_{−8}` (mathlib; аналог `K2pFinal.chi8C` для χ₈). -/
noncomputable def chi8mC : MulChar (ZMod 8) ℂ where
  toFun x := ((ZMod.χ₈' x : ℤ) : ℂ)
  map_one' := by norm_num
  map_mul' := by
    intro x y
    rw [map_mul]
    push_cast
    ring
  map_nonunit' := by
    intro x hx
    rw [MulChar.map_nonunit ZMod.χ₈' hx]
    norm_num

/-- χ₈' квадратичен (значения 0, ±1). -/
lemma chi8mC_isQuadratic : MulChar.IsQuadratic chi8mC := by
  intro x
  rcases ZMod.isQuadratic_χ₈' x with h | h | h
  · exact Or.inl (by show ((ZMod.χ₈' x : ℤ) : ℂ) = 0; rw [h]; norm_num)
  · exact Or.inr (Or.inl (by show ((ZMod.χ₈' x : ℤ) : ℂ) = 1; rw [h]; norm_num))
  · exact Or.inr (Or.inr (by show ((ZMod.χ₈' x : ℤ) : ℂ) = -1; rw [h]; norm_num))

/-- **Сдвиг χ₈'**: χ₈'(x + 4) = −χ₈'(x) (для чётных x обе части нулевые) —
ядро не-unit ветви 2 | n. -/
lemma chi8mC_add_four (x : ZMod 8) : chi8mC (x + 4) = -chi8mC x := by
  have h : (ZMod.χ₈' (x + 4) : ℤ) = -(ZMod.χ₈' x : ℤ) :=
    (by decide : ∀ y : ZMod 8, (ZMod.χ₈' (y + 4) : ℤ) = -(ZMod.χ₈' y : ℤ)) x
  show ((ZMod.χ₈' (x + 4) : ℤ) : ℂ) = -((ZMod.χ₈' x : ℤ) : ℂ)
  rw [h]
  push_cast
  ring

/-- χ₈'(−1) = −1 (нечётность χ_{−8}). -/
lemma chi8mC_neg_one : chi8mC (-1 : ZMod 8) = -1 := by
  have h3 : (-1 : ZMod 8) = ((7 : ℕ) : ZMod 8) := by decide
  show ((ZMod.χ₈' (-1 : ZMod 8) : ℤ) : ℂ) = -1
  rw [h3]
  have h : ZMod.χ₈' ((7 : ℕ) : ZMod 8) = -1 := by decide
  rw [h]
  norm_num

/-- Значение chi8mC в нат-точке (для всех n; в т.ч. чётных — обе стороны 0). -/
lemma chi8mC_natCast (n : ℕ) :
    chi8mC ((n : ℕ) : ZMod 8) = ((ZMod.χ₈' (n : ℤ) : ℤ) : ℂ) := by
  exact congrArg (fun (z : ZMod 8) => ((ZMod.χ₈' z : ℤ) : ℂ))
    (show ((n : ℕ) : ZMod 8) = ((n : ℤ) : ZMod 8) by push_cast; rfl)

/-- 8 и 3 взаимно просты. -/
private lemma coprime_eight_three : Nat.Coprime 8 3 := by decide

/-- CRT-произведение ψ₈ ⊗ ψ₃ стандартных аддитивных характеров на `ZMod 24`. -/
noncomputable def psiCRT83 : AddChar (ZMod 24) ℂ :=
  (ZMod.stdAddChar (N := 8)).compAddMonoidHom (OctalSpike.crtFst coprime_eight_three).toAddMonoidHom *
    (ZMod.stdAddChar (N := 3)).compAddMonoidHom (OctalSpike.crtSnd coprime_eight_three).toAddMonoidHom

/-- ψ₂₄ = χ₈' ⊗ χ₃ на ZMod 24 (CRT 8×3) — «χ_{−24}» как MulChar. -/
noncomputable def chi24C : MulChar (ZMod 24) ℂ :=
  OctalSpike.pull chi8mC (OctalSpike.crtFst coprime_eight_three).toMonoidHom *
    OctalSpike.pull (OctalSpike.chiP 3) (OctalSpike.crtSnd coprime_eight_three).toMonoidHom

lemma psiCRT83_def : psiCRT83 =
    (ZMod.stdAddChar (N := 8)).compAddMonoidHom (OctalSpike.crtFst coprime_eight_three).toAddMonoidHom *
      (ZMod.stdAddChar (N := 3)).compAddMonoidHom (OctalSpike.crtSnd coprime_eight_three).toAddMonoidHom :=
  rfl

lemma chi24C_def : chi24C =
    OctalSpike.pull chi8mC (OctalSpike.crtFst coprime_eight_three).toMonoidHom *
      OctalSpike.pull (OctalSpike.chiP 3) (OctalSpike.crtSnd coprime_eight_three).toMonoidHom :=
  rfl

lemma chi24C_isQuadratic : MulChar.IsQuadratic chi24C :=
  OctalSpike.IsQuadratic.mul'
    (OctalSpike.pull_isQuadratic chi8mC_isQuadratic _)
    (OctalSpike.pull_isQuadratic (OctalSpike.chiP_isQuadratic 3) _)

lemma chi24C_sq_one : chi24C ^ 2 = 1 :=
  MulChar.IsQuadratic.sq_eq_one chi24C_isQuadratic

/-- Значение chi24C в нат-точке (для всех n: единицы — CRT-значения,
не-единицы — 0 с обеих сторон). -/
lemma chi24C_natCast (n : ℕ) :
    chi24C ((n : ℕ) : ZMod 24) =
      chi8mC ((n : ℕ) : ZMod 8) * OctalSpike.chiP 3 ((n : ℕ) : ZMod 3) := by
  by_cases hu : IsUnit ((n : ℕ) : ZMod 24)
  · rw [chi24C_def, MulChar.coeToFun_mul, Pi.mul_apply,
      OctalSpike.pull_apply_of_isUnit _ _ hu, OctalSpike.pull_apply_of_isUnit _ _ hu]
    change chi8mC (OctalSpike.crtFst coprime_eight_three ((n : ℕ) : ZMod 24)) *
        OctalSpike.chiP 3 (OctalSpike.crtSnd coprime_eight_three ((n : ℕ) : ZMod 24)) =
      chi8mC ((n : ℕ) : ZMod 8) * OctalSpike.chiP 3 ((n : ℕ) : ZMod 3)
    rw [OctalSpike.crtFst_natCast, OctalSpike.crtSnd_natCast]
  · rw [MulChar.map_nonunit chi24C hu]
    have hnc : ¬ Nat.Coprime n 24 := fun hc =>
      hu ((ZMod.isUnit_iff_coprime n 24).mpr hc)
    have hd : 2 ∣ n ∨ 3 ∣ n := by
      by_contra hcon
      push_neg at hcon
      apply hnc
      have h2 : Nat.Coprime n 2 :=
        ((Nat.Prime.coprime_iff_not_dvd (p := 2) (n := n) (by norm_num)).mpr hcon.1).symm
      have h3 : Nat.Coprime n 3 :=
        ((Nat.Prime.coprime_iff_not_dvd (p := 3) (n := n) (by norm_num)).mpr hcon.2).symm
      have h8 : Nat.Coprime n 8 := by
        have hh := h2.pow_right 3
        simpa using hh
      exact (Nat.coprime_mul_iff_right).mpr ⟨h8, h3⟩
    rcases hd with h2dvd | h3dvd
    · have hnu : ¬ IsUnit ((n : ℕ) : ZMod 8) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hc
        have h1 : (2 : ℕ) = 1 := Nat.eq_one_of_dvd_coprimes hc h2dvd (by norm_num : 2 ∣ 8)
        norm_num at h1
      rw [MulChar.map_nonunit chi8mC hnu, zero_mul]
    · have hnu : ¬ IsUnit ((n : ℕ) : ZMod 3) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hc
        have h1 : (3 : ℕ) = 1 := Nat.eq_one_of_dvd_coprimes hc h3dvd (by norm_num : 3 ∣ 3)
        norm_num at h1
      rw [MulChar.map_nonunit (OctalSpike.chiP 3) hnu, mul_zero]

/-- χ_{−24}: `chi24C` на единице-классе; значение χ_{−24}(11) = −1
(перекрёстный множитель шага (8,3)). -/
lemma chi24C_eleven : chi24C ((11 : ℕ) : ZMod 24) = -1 := by
  rw [chi24C_natCast]
  have h8 : chi8mC ((11 : ℕ) : ZMod 8) = 1 := by
    show ((ZMod.χ₈' ((11 : ℕ) : ZMod 8) : ℤ) : ℂ) = 1
    have hc : ((11 : ℕ) : ZMod 8) = ((3 : ℕ) : ZMod 8) := by decide
    rw [hc]
    have h : ZMod.χ₈' ((3 : ℕ) : ZMod 8) = 1 := by decide
    rw [h]
    norm_num
  have h3 : OctalSpike.chiP 3 ((11 : ℕ) : ZMod 3) = -1 := by
    have hc : ((11 : ℕ) : ZMod 3) = ((2 : ℕ) : ZMod 3) := by decide
    rw [hc]
    exact OctalSpike.chiP_three_two
  rw [h8, h3]
  norm_num

/-- 24 взаимно просто с p (p ≡ 3 mod 4, p ≠ 3). -/
lemma coprime_twentyfour_mul {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) (hp3' : p ≠ 3) :
    Nat.Coprime 24 p := by
  have hp2 : p ≠ 2 := by omega
  have h2 : Nat.Coprime p 2 :=
    (Nat.Prime.coprime_iff_not_dvd (p := p) (n := 2) (Fact.out : p.Prime)).mpr
      (fun hd => by
        have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
        have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
        exact hp2 (le_antisymm hle hge))
  have h3 : Nat.Coprime p 3 :=
    (Nat.Prime.coprime_iff_not_dvd (p := p) (n := 3) (Fact.out : p.Prime)).mpr
      (fun hd => by
        have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hd
        have hge : 3 ≤ p := K6pGround.p_ge_three_of_mod_four hp3
        exact hp3' (le_antisymm hle hge))
  have h8 : Nat.Coprime p 8 := by
    have hh := h2.pow_right 3
    simpa using hh
  rw [Nat.coprime_comm, show (24 : ℕ) = 8 * 3 by norm_num]
  exact (Nat.coprime_mul_iff_right).mpr ⟨h8, h3⟩

/-- CRT-произведение ψ₂₄ ⊗ ψ_p на `ZMod (24p)`. -/
noncomputable def psiCRT24p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    AddChar (ZMod (24 * p)) ℂ :=
  (ZMod.stdAddChar (N := 24)).compAddMonoidHom
      (OctalSpike.crtFst (coprime_twentyfour_mul (p := p) (Fact.out : p % 4 = 3) hp3')).toAddMonoidHom *
    (ZMod.stdAddChar (N := p)).compAddMonoidHom
      (OctalSpike.crtSnd (coprime_twentyfour_mul (p := p) (Fact.out : p % 4 = 3) hp3')).toAddMonoidHom

/-- χ_{−24p} = χ_{−24} ⊗ χ_p на ZMod (24p) — характер Кронекера (−24p/·). -/
noncomputable def chi6pM (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    MulChar (ZMod (24 * p)) ℂ :=
  OctalSpike.pull chi24C
      (OctalSpike.crtFst (coprime_twentyfour_mul (p := p) (Fact.out : p % 4 = 3) hp3')).toMonoidHom *
    OctalSpike.pull (OctalSpike.chiP p)
      (OctalSpike.crtSnd (coprime_twentyfour_mul (p := p) (Fact.out : p % 4 = 3) hp3')).toMonoidHom

lemma chi6pM_def (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) : chi6pM p hp3' =
    OctalSpike.pull chi24C
        (OctalSpike.crtFst (coprime_twentyfour_mul (p := p) (Fact.out : p % 4 = 3) hp3')).toMonoidHom *
      OctalSpike.pull (OctalSpike.chiP p)
        (OctalSpike.crtSnd (coprime_twentyfour_mul (p := p) (Fact.out : p % 4 = 3) hp3')).toMonoidHom :=
  rfl

lemma chi6pM_isQuadratic (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    (chi6pM p hp3').IsQuadratic :=
  OctalSpike.IsQuadratic.mul'
    (OctalSpike.pull_isQuadratic chi24C_isQuadratic _)
    (OctalSpike.pull_isQuadratic (OctalSpike.chiP_isQuadratic p) _)

lemma chi6pM_sq_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    (chi6pM p hp3') ^ 2 = 1 :=
  MulChar.IsQuadratic.sq_eq_one (chi6pM_isQuadratic p hp3')

/-- **Значение chi6pM в нат-точке**: chi6pM(n) = χ₈'(n mod 8)·χ₃(n mod 3)·χ_p(n mod p)
(для единиц — по CRT; для не-единиц обе стороны зануляются). -/
lemma chi6pM_natCast (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) (n : ℕ) :
    chi6pM p hp3' ((n : ℕ) : ZMod (24 * p)) =
      chi8mC ((n : ℕ) : ZMod 8) * OctalSpike.chiP 3 ((n : ℕ) : ZMod 3) *
        OctalSpike.chiP p ((n : ℕ) : ZMod p) := by
  by_cases hu : IsUnit ((n : ℕ) : ZMod (24 * p))
  · rw [chi6pM_def, MulChar.coeToFun_mul, Pi.mul_apply,
      OctalSpike.pull_apply_of_isUnit _ _ hu, OctalSpike.pull_apply_of_isUnit _ _ hu]
    change chi24C (OctalSpike.crtFst (coprime_twentyfour_mul (Fact.out : p % 4 = 3) hp3')
        ((n : ℕ) : ZMod (24 * p))) *
      OctalSpike.chiP p (OctalSpike.crtSnd (coprime_twentyfour_mul (Fact.out : p % 4 = 3) hp3')
        ((n : ℕ) : ZMod (24 * p))) =
      chi8mC ((n : ℕ) : ZMod 8) * OctalSpike.chiP 3 ((n : ℕ) : ZMod 3) *
        OctalSpike.chiP p ((n : ℕ) : ZMod p)
    rw [OctalSpike.crtFst_natCast, OctalSpike.crtSnd_natCast, chi24C_natCast]
  · rw [MulChar.map_nonunit (chi6pM p hp3') hu]
    have hnc : ¬ Nat.Coprime n (24 * p) := fun hc =>
      hu ((ZMod.isUnit_iff_coprime n (24 * p)).mpr hc)
    have hd : 2 ∣ n ∨ 3 ∣ n ∨ p ∣ n := by
      by_contra hcon
      push_neg at hcon
      apply hnc
      have h2 : Nat.Coprime n 2 :=
        ((Nat.Prime.coprime_iff_not_dvd (p := 2) (n := n) (by norm_num)).mpr hcon.1).symm
      have h3 : Nat.Coprime n 3 :=
        ((Nat.Prime.coprime_iff_not_dvd (p := 3) (n := n) (by norm_num)).mpr hcon.2.1).symm
      have hp : Nat.Coprime n p :=
        ((Nat.Prime.coprime_iff_not_dvd (p := p) (n := n) (Fact.out : p.Prime)).mpr
          hcon.2.2).symm
      have h8 : Nat.Coprime n 8 := by
        have hh := h2.pow_right 3
        simpa using hh
      have h24 : Nat.Coprime n 24 := (Nat.coprime_mul_iff_right).mpr ⟨h8, h3⟩
      exact (Nat.coprime_mul_iff_right).mpr ⟨h24, hp⟩
    rcases hd with h2dvd | h3dvd | hpdvd
    · have hnu : ¬ IsUnit ((n : ℕ) : ZMod 8) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hc
        have h1 : (2 : ℕ) = 1 := Nat.eq_one_of_dvd_coprimes hc h2dvd (by norm_num : 2 ∣ 8)
        norm_num at h1
      rw [MulChar.map_nonunit chi8mC hnu, zero_mul, zero_mul]
    · have hnu : ¬ IsUnit ((n : ℕ) : ZMod 3) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hc
        have h1 : (3 : ℕ) = 1 := Nat.eq_one_of_dvd_coprimes hc h3dvd (by norm_num : 3 ∣ 3)
        norm_num at h1
      rw [MulChar.map_nonunit (OctalSpike.chiP 3) hnu, mul_zero, zero_mul]
    · have hnu : ¬ IsUnit ((n : ℕ) : ZMod p) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hc
        have h1 : p = 1 := Nat.eq_one_of_dvd_coprimes hc hpdvd (dvd_refl p)
        have hp4 := (Fact.out : p % 4 = 3)
        omega
      rw [MulChar.map_nonunit (OctalSpike.chiP p) hnu, mul_zero]

/-- chi6pC через χ₈'·χ₃·χ_p (точная факторизация при любом m — разложение
χ₄·χ₈ = χ₈' через `χ₈'_int_eq_χ₄_mul_χ₈`). -/
lemma chi6pC_eq_factors (p : ℕ) [Fact p.Prime] (m : ℕ) :
    K6pIdentity.chi6pC p m =
      chi8mC ((m : ℕ) : ZMod 8) * OctalSpike.chiP 3 ((m : ℕ) : ZMod 3) *
        OctalSpike.chiP p ((m : ℕ) : ZMod p) := by
  unfold K6pIdentity.chi6pC K6pGround.chi6p
  rw [chi8mC_natCast, ZMod.χ₈'_int_eq_χ₄_mul_χ₈,
    OctalSpike.chiP_natCast_eq_legendreSym 3 m,
    OctalSpike.chiP_natCast_eq_legendreSym p m]
  push_cast
  ring

/-- **МОСТ**: ℂ-версия χ_{−24p} (`chi6pC` из k6p_identity) совпадает со значением
`chi6pM` на классе n — для ВСЕХ n. -/
theorem chi6pC_eq_chi6pM (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3)
    (n : ℕ) :
    K6pIdentity.chi6pC p n = chi6pM p hp3' ((n : ℕ) : ZMod (24 * p)) :=
  (chi6pC_eq_factors p n).trans (chi6pM_natCast p hp3' n).symm

/-- χ_{−24}(−1) = +1 (чётность χ_{−24}: (−1)(+1)(−1)). -/
lemma chi24C_neg_one : chi24C (-1 : ZMod 24) = 1 := by
  let u : (ZMod 24)ˣ := ⟨-1, -1, by ring, by ring⟩
  have hu : (u : ZMod 24) = -1 := rfl
  rw [← hu, chi24C_def, MulChar.coeToFun_mul, Pi.mul_apply,
    OctalSpike.pull_apply_of_isUnit _ _ u.isUnit,
    OctalSpike.pull_apply_of_isUnit _ _ u.isUnit]
  have h1 : OctalSpike.crtFst coprime_eight_three (u : ZMod 24) = -1 := by
    rw [hu]
    simpa using map_neg (OctalSpike.crtFst coprime_eight_three) (1 : ZMod 24)
  have h2 : OctalSpike.crtSnd coprime_eight_three (u : ZMod 24) = -1 := by
    rw [hu]
    simpa using map_neg (OctalSpike.crtSnd coprime_eight_three) (1 : ZMod 24)
  change chi8mC (OctalSpike.crtFst coprime_eight_three (u : ZMod 24)) *
      OctalSpike.chiP 3 (OctalSpike.crtSnd coprime_eight_three (u : ZMod 24)) = 1
  rw [h1, h2, chi8mC_neg_one,
    show OctalSpike.chiP 3 (-1 : ZMod 3) = -1 from AnalyticL.chi_p_neg_one 3 (by norm_num)]
  ring

/-- χ_{−24p}(−1) = −1 (нечётность: χ₈'(−1)·χ₃(−1)·χ_p(−1) = (−1)(−1)(−1) = −1). -/
theorem chi6pM_neg_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    chi6pM p hp3' (-1 : ZMod (24 * p)) = -1 := by
  let u : (ZMod (24 * p))ˣ := ⟨-1, -1, by ring, by ring⟩
  have hu : (u : ZMod (24 * p)) = -1 := rfl
  rw [← hu, chi6pM_def, MulChar.coeToFun_mul, Pi.mul_apply,
    OctalSpike.pull_apply_of_isUnit _ _ u.isUnit,
    OctalSpike.pull_apply_of_isUnit _ _ u.isUnit]
  have h1 : OctalSpike.crtFst (coprime_twentyfour_mul (Fact.out : p % 4 = 3) hp3')
      (u : ZMod (24 * p)) = -1 := by
    rw [hu]
    simpa using map_neg (OctalSpike.crtFst (coprime_twentyfour_mul (Fact.out : p % 4 = 3) hp3'))
      (1 : ZMod (24 * p))
  have h2 : OctalSpike.crtSnd (coprime_twentyfour_mul (Fact.out : p % 4 = 3) hp3')
      (u : ZMod (24 * p)) = -1 := by
    rw [hu]
    simpa using map_neg (OctalSpike.crtSnd (coprime_twentyfour_mul (Fact.out : p % 4 = 3) hp3'))
      (1 : ZMod (24 * p))
  change chi24C (OctalSpike.crtFst (coprime_twentyfour_mul (Fact.out : p % 4 = 3) hp3')
      (u : ZMod (24 * p))) *
    OctalSpike.chiP p (OctalSpike.crtSnd (coprime_twentyfour_mul (Fact.out : p % 4 = 3) hp3')
      (u : ZMod (24 * p))) = -1
  rw [h1, h2, chi24C_neg_one,
    show OctalSpike.chiP p (-1 : ZMod p) = -1 from
      AnalyticL.chi_p_neg_one p (Fact.out : p % 4 = 3)]
  ring

/-- Нетривиальность χ_{−24p} (χ(−1) = −1 ≠ 1). -/
theorem chi6pM_nontrivial (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    ∃ b : ZMod (24 * p), IsUnit b ∧ chi6pM p hp3' b ≠ 1 := by
  refine ⟨-1, ?_, ?_⟩
  · exact ⟨⟨-1, -1, by ring, by ring⟩, rfl⟩
  · rw [chi6pM_neg_one p hp3']
    norm_num

/-- χ_{−24p} ≠ 1 (как характер). -/
theorem chi6pM_ne_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    chi6pM p hp3' ≠ 1 := by
  intro hcon
  have hb := (chi6pM_nontrivial p hp3').choose_spec
  have hval : chi6pM p hp3' (chi6pM_nontrivial p hp3').choose = 1 := by
    have h1 := congrArg (fun (f : MulChar (ZMod (24 * p)) ℂ) =>
      f (chi6pM_nontrivial p hp3').choose) hcon
    simpa [MulChar.one_apply hb.1] using h1
  exact hb.2 hval

-- =====================================================================
-- §1. ХАРАКТЕРНАЯ АРИФМЕТИКА: факторизация chi6pC, сдвиги, орбитальные суммы
-- =====================================================================

/-- chi6pC(m + 12p) = −chi6pC(m): χ₈'-множитель сдвигается на 4 (флип),
χ₃/χ_p-множители периодичны (3, p | 12p). -/
lemma chi6pC_add_twelve_p (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (m : ℕ) :
    K6pIdentity.chi6pC p (m + 12 * p) = -K6pIdentity.chi6pC p m := by
  rw [chi6pC_eq_factors, chi6pC_eq_factors]
  have h8 : (((m + 12 * p : ℕ)) : ZMod 8) = ((m : ℕ) : ZMod 8) + 4 := by
    rw [Nat.cast_add]
    congr 1
    refine (ZMod.natCast_eq_natCast_iff (12 * p) 4 8).mpr ?_
    show (12 * p) % 8 = 4 % 8
    obtain ⟨k, rfl⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
    have h12 : 12 * (2 * k + 1) = 12 + 8 * (3 * k) := by ring
    rw [h12, Nat.add_mul_mod_self_left]
  have h3 : (((m + 12 * p : ℕ)) : ZMod 3) = ((m : ℕ) : ZMod 3) := by
    rw [Nat.cast_add]
    have hz : ((12 * p : ℕ) : ZMod 3) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact ⟨4 * p, by ring⟩
    rw [hz, add_zero]
  have hp : (((m + 12 * p : ℕ)) : ZMod p) = ((m : ℕ) : ZMod p) := by
    rw [Nat.cast_add]
    have hz : ((12 * p : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact ⟨12, by ring⟩
    rw [hz, add_zero]
  rw [h8, h3, hp, chi8mC_add_four]
  ring

/-- Σ_{j<3} χ₃(x + j·c) = 0 при c ≠ 0 (сдвиг — биекция ZMod 3, Σχ₃ = 0). -/
private lemma sum_range_chiP_three_shift (x c : ZMod 3) (hc : c ≠ 0) :
    (∑ j ∈ Finset.range 3, OctalSpike.chiP 3 (x + (j : ZMod 3) * c)) = 0 := by
  rw [GlueM.sum_range_eq_sum_zmod 3 (fun z : ZMod 3 => OctalSpike.chiP 3 (x + z * c))]
  have hinj : Function.Injective (fun z : ZMod 3 => x + z * c) := by
    intro a b hab
    exact mul_right_cancel₀ hc (add_left_cancel hab)
  let e : ZMod 3 ≃ ZMod 3 :=
    Equiv.ofBijective _ ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have h1 : (∑ z : ZMod 3, OctalSpike.chiP 3 (x + z * c)) =
      ∑ z : ZMod 3, OctalSpike.chiP 3 (e z) := by
    apply Finset.sum_congr rfl
    intro z _
    rfl
  rw [h1, Equiv.sum_comp]
  exact GlueM.sum_chi_zero 3 ⟨ZMod.unitOfCoprime 2 (by decide), by
    rw [ZMod.coe_unitOfCoprime]
    show OctalSpike.chiP 3 ((2 : ℕ) : ZMod 3) ≠ 1
    rw [OctalSpike.chiP_three_two]
    norm_num⟩

/-- Σ_{j<p} χ_p(y + j·c) = 0 при c ≠ 0 (сдвиг — биекция ZMod p, Σχ_p = 0). -/
private lemma sum_range_chiP_p_shift (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3)
    (y c : ZMod p) (hc : c ≠ 0) :
    (∑ j ∈ Finset.range p, OctalSpike.chiP p (y + (j : ZMod p) * c)) = 0 := by
  rw [GlueM.sum_range_eq_sum_zmod p (fun z : ZMod p => OctalSpike.chiP p (y + z * c))]
  have hinj : Function.Injective (fun z : ZMod p => y + z * c) := by
    intro a b hab
    exact mul_right_cancel₀ hc (add_left_cancel hab)
  let e : ZMod p ≃ ZMod p :=
    Equiv.ofBijective _ ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have h1 : (∑ z : ZMod p, OctalSpike.chiP p (y + z * c)) =
      ∑ z : ZMod p, OctalSpike.chiP p (e z) := by
    apply Finset.sum_congr rfl
    intro z _
    rfl
  rw [h1, Equiv.sum_comp]
  exact GlueM.sum_chiP_p_zero p hp3

/-- Σ_{j<3} chi6pC(m + j·8p) = 0 (χ₃-орбита). -/
lemma chi6pC_sum_range_three (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) (m : ℕ) :
    (∑ j ∈ Finset.range 3, K6pIdentity.chi6pC p (m + j * (8 * p))) = 0 := by
  have hdecomp : ∀ j : ℕ, K6pIdentity.chi6pC p (m + j * (8 * p)) =
      chi8mC ((m : ℕ) : ZMod 8) * OctalSpike.chiP p ((m : ℕ) : ZMod p) *
        OctalSpike.chiP 3 (((m + j * (8 * p) : ℕ)) : ZMod 3) := by
    intro j
    rw [chi6pC_eq_factors]
    have h8 : (((m + j * (8 * p) : ℕ)) : ZMod 8) = ((m : ℕ) : ZMod 8) := by
      rw [Nat.cast_add]
      have hz : ((j * (8 * p) : ℕ) : ZMod 8) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact ⟨j * p, by ring⟩
      rw [hz, add_zero]
    have hp : (((m + j * (8 * p) : ℕ)) : ZMod p) = ((m : ℕ) : ZMod p) := by
      rw [Nat.cast_add]
      have hz : ((j * (8 * p) : ℕ) : ZMod p) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact ⟨j * 8, by ring⟩
      rw [hz, add_zero]
    rw [h8, hp]
    ring
  have hc : ((8 * p : ℕ) : ZMod 3) ≠ 0 := by
    intro hd
    rw [ZMod.natCast_eq_zero_iff] at hd
    rcases (show Nat.Prime 3 by norm_num).dvd_mul.mp hd with h8d | hpd
    · exact (by norm_num : ¬ (3 : ℕ) ∣ 8) h8d
    · exact hp3' ((Nat.Prime.dvd_iff_eq (Fact.out : p.Prime) (by norm_num : (3 : ℕ) ≠ 1)).mp hpd)
  have hsum0 : (∑ j ∈ Finset.range 3, OctalSpike.chiP 3 (((m + j * (8 * p) : ℕ)) : ZMod 3)) = 0 := by
    rw [show (∑ j ∈ Finset.range 3, OctalSpike.chiP 3 (((m + j * (8 * p) : ℕ)) : ZMod 3)) =
        ∑ j ∈ Finset.range 3, OctalSpike.chiP 3 (((m : ℕ) : ZMod 3) + (j : ZMod 3) * ((8 * p : ℕ) : ZMod 3)) by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      push_cast
      ring]
    exact sum_range_chiP_three_shift _ _ hc
  calc (∑ j ∈ Finset.range 3, K6pIdentity.chi6pC p (m + j * (8 * p)))
      = ∑ j ∈ Finset.range 3, (chi8mC ((m : ℕ) : ZMod 8) * OctalSpike.chiP p ((m : ℕ) : ZMod p) *
          OctalSpike.chiP 3 (((m + j * (8 * p) : ℕ)) : ZMod 3)) :=
        Finset.sum_congr rfl (fun j _ => hdecomp j)
    _ = (chi8mC ((m : ℕ) : ZMod 8) * OctalSpike.chiP p ((m : ℕ) : ZMod p)) *
          (∑ j ∈ Finset.range 3, OctalSpike.chiP 3 (((m + j * (8 * p) : ℕ)) : ZMod 3)) := by
        rw [Finset.mul_sum]
    _ = (chi8mC ((m : ℕ) : ZMod 8) * OctalSpike.chiP p ((m : ℕ) : ZMod p)) * 0 := by
        rw [hsum0]
    _ = 0 := by ring

/-- Σ_{j<p} chi6pC(m + j·24) = 0 (χ_p-орбита). -/
lemma chi6pC_sum_range_p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) (m : ℕ) :
    (∑ j ∈ Finset.range p, K6pIdentity.chi6pC p (m + j * 24)) = 0 := by
  have hp2 : p ≠ 2 := K6pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)
  have hdecomp : ∀ j : ℕ, K6pIdentity.chi6pC p (m + j * 24) =
      chi8mC ((m : ℕ) : ZMod 8) * OctalSpike.chiP 3 ((m : ℕ) : ZMod 3) *
        OctalSpike.chiP p (((m + j * 24 : ℕ)) : ZMod p) := by
    intro j
    rw [chi6pC_eq_factors]
    have h8 : (((m + j * 24 : ℕ)) : ZMod 8) = ((m : ℕ) : ZMod 8) := by
      rw [Nat.cast_add]
      have hz : ((j * 24 : ℕ) : ZMod 8) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact ⟨j * 3, by ring⟩
      rw [hz, add_zero]
    have h3 : (((m + j * 24 : ℕ)) : ZMod 3) = ((m : ℕ) : ZMod 3) := by
      rw [Nat.cast_add]
      have hz : ((j * 24 : ℕ) : ZMod 3) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact ⟨j * 8, by ring⟩
      rw [hz, add_zero]
    rw [h8, h3]
  have hc : ((24 : ℕ) : ZMod p) ≠ 0 := by
    intro hd
    rw [ZMod.natCast_eq_zero_iff] at hd
    have hd' : p ∣ 8 * 3 := by simpa [show (8 * 3 : ℕ) = 24 by norm_num] using hd
    rcases (Fact.out : p.Prime).dvd_mul.mp hd' with h8d | h3d
    · have h2d : p ∣ 2 := (Fact.out : p.Prime).dvd_of_dvd_pow (m := 2) (n := 3) (by
        simpa [show (2 ^ 3 : ℕ) = 8 by norm_num] using h8d)
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2d
      have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
      exact hp2 (le_antisymm hle hge)
    · have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) h3d
      have hge : 3 ≤ p := K6pGround.p_ge_three_of_mod_four (Fact.out : p % 4 = 3)
      exact hp3' (le_antisymm hle hge)
  have hsum0 : (∑ j ∈ Finset.range p, OctalSpike.chiP p (((m + j * 24 : ℕ)) : ZMod p)) = 0 := by
    rw [show (∑ j ∈ Finset.range p, OctalSpike.chiP p (((m + j * 24 : ℕ)) : ZMod p)) =
        ∑ j ∈ Finset.range p, OctalSpike.chiP p (((m : ℕ) : ZMod p) + (j : ZMod p) * ((24 : ℕ) : ZMod p)) by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      push_cast
      ring]
    exact sum_range_chiP_p_shift p (Fact.out : p % 4 = 3) _ _ hc
  calc (∑ j ∈ Finset.range p, K6pIdentity.chi6pC p (m + j * 24))
      = ∑ j ∈ Finset.range p, (chi8mC ((m : ℕ) : ZMod 8) * OctalSpike.chiP 3 ((m : ℕ) : ZMod 3) *
          OctalSpike.chiP p (((m + j * 24 : ℕ)) : ZMod p)) :=
        Finset.sum_congr rfl (fun j _ => hdecomp j)
    _ = (chi8mC ((m : ℕ) : ZMod 8) * OctalSpike.chiP 3 ((m : ℕ) : ZMod 3)) *
          (∑ j ∈ Finset.range p, OctalSpike.chiP p (((m + j * 24 : ℕ)) : ZMod p)) := by
        rw [Finset.mul_sum]
    _ = (chi8mC ((m : ℕ) : ZMod 8) * OctalSpike.chiP 3 ((m : ℕ) : ZMod 3)) * 0 := by
        rw [hsum0]
    _ = 0 := by ring

-- =====================================================================
-- §2. ИНВЕРСИЯ: unit-случай (GlueM) + не-unit (2|n — сдвиг 12p,
--     3|n — орбита 8p, p|n — орбита 24)
-- =====================================================================

/-- **Не-unit инверсия**: Σ_a χ(a)·ζ_{24p}^{(a·n).val} = 0 = χ(n)·τ при ¬IsUnit n. -/
theorem chi6pM_inversion_nonunit (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) {n : ZMod (24 * p)} (hn : ¬ IsUnit n) :
    (∑ a : ZMod (24 * p), chi6pM p hp3' a * GlueM.zeta (24 * p) ^ (a * n).val) = 0 := by
  have hncop : ¬ Nat.Coprime n.val (24 * p) := fun hc =>
    hn (by
      rw [← ZMod.natCast_zmod_val n]
      exact (ZMod.isUnit_iff_coprime n.val (24 * p)).mpr hc)
  have hdisj : 2 ∣ n.val ∨ 3 ∣ n.val ∨ p ∣ n.val := by
    by_contra hcon
    push_neg at hcon
    apply hncop
    have h2 : Nat.Coprime n.val 2 :=
      ((Nat.Prime.coprime_iff_not_dvd (p := 2) (n := n.val) (by norm_num)).mpr hcon.1).symm
    have h3 : Nat.Coprime n.val 3 :=
      ((Nat.Prime.coprime_iff_not_dvd (p := 3) (n := n.val) (by norm_num)).mpr hcon.2.1).symm
    have hp : Nat.Coprime n.val p :=
      ((Nat.Prime.coprime_iff_not_dvd (p := p) (n := n.val) (Fact.out : p.Prime)).mpr
        hcon.2.2).symm
    have h8 : Nat.Coprime n.val 8 := by
      have hh := h2.pow_right 3
      simpa using hh
    have h24 : Nat.Coprime n.val 24 := (Nat.coprime_mul_iff_right).mpr ⟨h8, h3⟩
    exact (Nat.coprime_mul_iff_right).mpr ⟨h24, hp⟩
  rcases hdisj with h2dvd | h3dvd | hpdvd
  · -- 2 | n.val: сдвиг на 12p флипует χ (χ₈'(x+4) = −χ₈'(x)) и не меняет ζ
    obtain ⟨s, hs⟩ := h2dvd
    set F : ZMod (24 * p) → ℂ := fun a =>
      chi6pM p hp3' a * GlueM.zeta (24 * p) ^ (a * n).val with hF
    have hper : ∀ a : ZMod (24 * p),
        (a + ((12 * p : ℕ) : ZMod (24 * p))) * n = a * n := by
      intro a
      rw [add_mul]
      have hzero : (((12 * p : ℕ)) : ZMod (24 * p)) * n = 0 := by
        rw [← ZMod.natCast_zmod_val n, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hs]
        exact ⟨s, by ring⟩
      rw [hzero, add_zero]
    have hchi : ∀ a : ZMod (24 * p),
        chi6pM p hp3' (a + ((12 * p : ℕ) : ZMod (24 * p))) = -chi6pM p hp3' a := by
      intro a
      have ha : a = ((a.val : ℕ) : ZMod (24 * p)) := (ZMod.natCast_zmod_val a).symm
      conv_lhs => rw [ha]
      conv_rhs => rw [ha]
      rw [show (((a.val : ℕ) : ZMod (24 * p)) + ((12 * p : ℕ) : ZMod (24 * p))) =
          ((a.val + 12 * p : ℕ) : ZMod (24 * p)) by rw [Nat.cast_add]]
      rw [← chi6pC_eq_chi6pM p hp3' (a.val + 12 * p), ← chi6pC_eq_chi6pM p hp3' a.val]
      exact chi6pC_add_twelve_p p (Fact.out : p % 4 = 3) a.val
    have hstep : (∑ a : ZMod (24 * p), F a) =
        ∑ a : ZMod (24 * p), F (a + ((12 * p : ℕ) : ZMod (24 * p))) := by
      simpa using (Equiv.sum_comp (Equiv.addRight (((12 * p : ℕ)) : ZMod (24 * p))) F).symm
    have hneg : (∑ a : ZMod (24 * p), F (a + ((12 * p : ℕ) : ZMod (24 * p)))) =
        -(∑ a : ZMod (24 * p), F a) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a _
      dsimp [F]
      rw [hchi a, hper a]
      ring
    have hSS : (∑ a : ZMod (24 * p), F a) = -(∑ a : ZMod (24 * p), F a) := hstep.trans hneg
    have h2' : (∑ a : ZMod (24 * p), F a) + (∑ a : ZMod (24 * p), F a) = 0 := by
      nth_rewrite 2 [hSS]
      ring
    exact (add_self_eq_zero).mp h2'
  · -- 3 | n.val: орбита {a, a + 8p, a + 16p}, Σχ₃ по орбите = 0
    obtain ⟨s, hs⟩ := h3dvd
    set F : ZMod (24 * p) → ℂ := fun a =>
      chi6pM p hp3' a * GlueM.zeta (24 * p) ^ (a * n).val with hF
    have hshift : ∀ (j : ℕ) (a : ZMod (24 * p)),
        (a + ((j * (8 * p) : ℕ) : ZMod (24 * p))) * n = a * n := by
      intro j a
      rw [add_mul]
      have hzero : (((j * (8 * p) : ℕ)) : ZMod (24 * p)) * n = 0 := by
        rw [← ZMod.natCast_zmod_val n, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hs]
        exact ⟨j * s, by ring⟩
      rw [hzero, add_zero]
    have hchi : ∀ (j : ℕ) (a : ZMod (24 * p)),
        chi6pM p hp3' (a + ((j * (8 * p) : ℕ) : ZMod (24 * p))) =
          K6pIdentity.chi6pC p (a.val + j * (8 * p)) := by
      intro j a
      conv_lhs => rw [← ZMod.natCast_zmod_val a]
      rw [show (((a.val : ℕ) : ZMod (24 * p)) + ((j * (8 * p) : ℕ) : ZMod (24 * p))) =
          ((a.val + j * (8 * p) : ℕ) : ZMod (24 * p)) by rw [Nat.cast_add]]
      exact (chi6pC_eq_chi6pM p hp3' (a.val + j * (8 * p))).symm
    have hinner : ∀ a : ZMod (24 * p),
        (∑ j ∈ Finset.range 3, F (a + ((j * (8 * p) : ℕ) : ZMod (24 * p)))) = 0 := by
      intro a
      have hzeta : ∀ j ∈ Finset.range 3,
          GlueM.zeta (24 * p) ^ ((a + ((j * (8 * p) : ℕ) : ZMod (24 * p))) * n).val =
            GlueM.zeta (24 * p) ^ (a * n).val := by
        intro j _
        rw [hshift j a]
      calc ∑ j ∈ Finset.range 3, F (a + ((j * (8 * p) : ℕ) : ZMod (24 * p)))
          = ∑ j ∈ Finset.range 3, K6pIdentity.chi6pC p (a.val + j * (8 * p)) *
              GlueM.zeta (24 * p) ^ (a * n).val := by
            apply Finset.sum_congr rfl
            intro j hj
            dsimp [F]
            rw [hchi j a, hzeta j hj]
        _ = (∑ j ∈ Finset.range 3, K6pIdentity.chi6pC p (a.val + j * (8 * p))) *
              GlueM.zeta (24 * p) ^ (a * n).val := by
            rw [Finset.sum_mul]
        _ = 0 := by rw [chi6pC_sum_range_three p hp3' a.val, zero_mul]
    have hS : ∀ j : ℕ,
        (∑ a : ZMod (24 * p), F (a + ((j * (8 * p) : ℕ) : ZMod (24 * p)))) =
          ∑ a : ZMod (24 * p), F a := by
      intro j
      exact Equiv.sum_comp (Equiv.addRight (((j * (8 * p) : ℕ)) : ZMod (24 * p))) F
    have hT1 : (∑ a : ZMod (24 * p),
        ∑ j ∈ Finset.range 3, F (a + ((j * (8 * p) : ℕ) : ZMod (24 * p)))) = 0 :=
      Finset.sum_eq_zero (fun a _ => hinner a)
    have hT2 : (∑ j ∈ Finset.range 3,
        ∑ a : ZMod (24 * p), F (a + ((j * (8 * p) : ℕ) : ZMod (24 * p)))) = 0 := by
      rw [← Finset.sum_comm]
      exact hT1
    have hsum3 : (∑ j ∈ Finset.range 3,
        ∑ a : ZMod (24 * p), F (a + ((j * (8 * p) : ℕ) : ZMod (24 * p)))) =
          3 * (∑ a : ZMod (24 * p), F a) := by
      have h1 : (∑ j ∈ Finset.range 3,
          ∑ a : ZMod (24 * p), F (a + ((j * (8 * p) : ℕ) : ZMod (24 * p)))) =
            ∑ j ∈ Finset.range 3, (∑ a : ZMod (24 * p), F a) :=
        Finset.sum_congr rfl (fun j _ => hS j)
      rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_num
    rw [hsum3] at hT2
    exact (mul_eq_zero.mp hT2).resolve_left (by norm_num)
  · -- p | n.val: орбита {a + j·24 : j < p}, Σχ_p по орбите = 0
    obtain ⟨s, hs⟩ := hpdvd
    set F : ZMod (24 * p) → ℂ := fun a =>
      chi6pM p hp3' a * GlueM.zeta (24 * p) ^ (a * n).val with hF
    have hshift : ∀ (j : ℕ) (a : ZMod (24 * p)),
        (a + ((j * 24 : ℕ) : ZMod (24 * p))) * n = a * n := by
      intro j a
      rw [add_mul]
      have hzero : (((j * 24 : ℕ)) : ZMod (24 * p)) * n = 0 := by
        rw [← ZMod.natCast_zmod_val n, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hs]
        exact ⟨j * s, by ring⟩
      rw [hzero, add_zero]
    have hchi : ∀ (j : ℕ) (a : ZMod (24 * p)),
        chi6pM p hp3' (a + ((j * 24 : ℕ) : ZMod (24 * p))) =
          K6pIdentity.chi6pC p (a.val + j * 24) := by
      intro j a
      conv_lhs => rw [← ZMod.natCast_zmod_val a]
      rw [show (((a.val : ℕ) : ZMod (24 * p)) + ((j * 24 : ℕ) : ZMod (24 * p))) =
          ((a.val + j * 24 : ℕ) : ZMod (24 * p)) by rw [Nat.cast_add]]
      exact (chi6pC_eq_chi6pM p hp3' (a.val + j * 24)).symm
    have hinner : ∀ a : ZMod (24 * p),
        (∑ j ∈ Finset.range p, F (a + ((j * 24 : ℕ) : ZMod (24 * p)))) = 0 := by
      intro a
      have hzeta : ∀ j ∈ Finset.range p,
          GlueM.zeta (24 * p) ^ ((a + ((j * 24 : ℕ) : ZMod (24 * p))) * n).val =
            GlueM.zeta (24 * p) ^ (a * n).val := by
        intro j _
        rw [hshift j a]
      calc ∑ j ∈ Finset.range p, F (a + ((j * 24 : ℕ) : ZMod (24 * p)))
          = ∑ j ∈ Finset.range p, K6pIdentity.chi6pC p (a.val + j * 24) *
              GlueM.zeta (24 * p) ^ (a * n).val := by
            apply Finset.sum_congr rfl
            intro j hj
            dsimp [F]
            rw [hchi j a, hzeta j hj]
        _ = (∑ j ∈ Finset.range p, K6pIdentity.chi6pC p (a.val + j * 24)) *
              GlueM.zeta (24 * p) ^ (a * n).val := by
            rw [Finset.sum_mul]
        _ = 0 := by rw [chi6pC_sum_range_p p hp3' a.val, zero_mul]
    have hS : ∀ j : ℕ,
        (∑ a : ZMod (24 * p), F (a + ((j * 24 : ℕ) : ZMod (24 * p)))) =
          ∑ a : ZMod (24 * p), F a := by
      intro j
      exact Equiv.sum_comp (Equiv.addRight (((j * 24 : ℕ)) : ZMod (24 * p))) F
    have hT1 : (∑ a : ZMod (24 * p),
        ∑ j ∈ Finset.range p, F (a + ((j * 24 : ℕ) : ZMod (24 * p)))) = 0 :=
      Finset.sum_eq_zero (fun a _ => hinner a)
    have hT2 : (∑ j ∈ Finset.range p,
        ∑ a : ZMod (24 * p), F (a + ((j * 24 : ℕ) : ZMod (24 * p)))) = 0 := by
      rw [← Finset.sum_comm]
      exact hT1
    have hsumP : (∑ j ∈ Finset.range p,
        ∑ a : ZMod (24 * p), F (a + ((j * 24 : ℕ) : ZMod (24 * p)))) =
          (p : ℂ) * (∑ a : ZMod (24 * p), F a) := by
      have h1 : (∑ j ∈ Finset.range p,
          ∑ a : ZMod (24 * p), F (a + ((j * 24 : ℕ) : ZMod (24 * p)))) =
            ∑ j ∈ Finset.range p, (∑ a : ZMod (24 * p), F a) :=
        Finset.sum_congr rfl (fun j _ => hS j)
      rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsumP] at hT2
    exact (mul_eq_zero.mp hT2).resolve_left (by
      exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0)

/-- **ПОЛНАЯ ИНВЕРСИЯ для χ_{−24p}** (все n): Σ_a χ(a)·ζ^{a·n} = χ(n)·τ. -/
theorem chi6pM_inversion (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3)
    (n : ZMod (24 * p)) :
    (∑ a : ZMod (24 * p), chi6pM p hp3' a * GlueM.zeta (24 * p) ^ (a * n).val) =
      chi6pM p hp3' n * GlueM.gaussTau (24 * p) (chi6pM p hp3') := by
  by_cases hn : IsUnit n
  · exact GlueM.chi_sum_fourier_eq_of_isUnit (24 * p) (chi6pM_sq_one p hp3') hn
  · rw [chi6pM_inversion_nonunit p hp3' hn, MulChar.map_nonunit _ hn, zero_mul]

-- =====================================================================
-- §3. τ(χ_{−24p}) = i·√(24p): двухшаговый CRT (8,3) и (24,p) + mulShift
-- =====================================================================

/-- Явная арифметика: ζ₈ + ζ₈³ − ζ₈⁵ − ζ₈⁷ = i·√8 = τ(χ₈'). -/
lemma tau8m_arith :
    GlueM.zeta 8 + GlueM.zeta 8 ^ 3 - GlueM.zeta 8 ^ 5 - GlueM.zeta 8 ^ 7 =
      Complex.I * ((Real.sqrt 8 : ℝ) : ℂ) := by
  have hI : (1 + Complex.I) * (1 + Complex.I) = 2 * Complex.I := by
    have h2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc (1 + Complex.I) * (1 + Complex.I) = 1 + 2 * Complex.I + Complex.I * Complex.I := by ring
      _ = 1 + 2 * Complex.I + (-1) := by rw [h2]
      _ = 2 * Complex.I := by ring
  rw [K2pFinal.zeta8_cube, K2pFinal.zeta8_five, K2pFinal.zeta8_seven, K2pFinal.zeta8_eq,
    K2pFinal.sqrt8_eq]
  calc ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) +
        Complex.I * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I)) -
        -(((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I)) -
        -(Complex.I * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I)))
      = 2 * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((1 + Complex.I) * (1 + Complex.I)) := by ring
    _ = 2 * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (2 * Complex.I) := by rw [hI]
    _ = Complex.I * (4 * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) := by ring

/-- **τ(χ_{−8}) = i·√8** — прямое вычисление по 8 членам. -/
theorem tau_chi8m : gaussSum chi8mC (ZMod.stdAddChar (N := 8)) =
    Complex.I * ((Real.sqrt 8 : ℝ) : ℂ) := by
  rw [← GlueM.gaussTauM_eq_gaussSum]
  unfold GlueM.gaussTau
  rw [← GlueM.sum_range_eq_sum_zmod 8 (fun a : ZMod 8 => chi8mC a * GlueM.zeta 8 ^ a.val)]
  have hval : (∑ i ∈ Finset.range 8,
        chi8mC ((i : ℕ) : ZMod 8) * GlueM.zeta 8 ^ (((i : ℕ) : ZMod 8)).val) =
      ∑ i ∈ Finset.range 8, chi8mC ((i : ℕ) : ZMod 8) * GlueM.zeta 8 ^ i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
  rw [hval]
  have h0 : chi8mC ((0 : ℕ) : ZMod 8) = 0 := by
    have hh : ZMod.χ₈' ((0 : ℕ) : ZMod 8) = 0 := by decide
    show ((ZMod.χ₈' ((0 : ℕ) : ZMod 8) : ℤ) : ℂ) = 0
    rw [hh]
    norm_num
  have h1 : chi8mC ((1 : ℕ) : ZMod 8) = 1 := by
    have hh : ZMod.χ₈' ((1 : ℕ) : ZMod 8) = 1 := by decide
    show ((ZMod.χ₈' ((1 : ℕ) : ZMod 8) : ℤ) : ℂ) = 1
    rw [hh]
    norm_num
  have h2 : chi8mC ((2 : ℕ) : ZMod 8) = 0 := by
    have hh : ZMod.χ₈' ((2 : ℕ) : ZMod 8) = 0 := by decide
    show ((ZMod.χ₈' ((2 : ℕ) : ZMod 8) : ℤ) : ℂ) = 0
    rw [hh]
    norm_num
  have h3 : chi8mC ((3 : ℕ) : ZMod 8) = 1 := by
    have hh : ZMod.χ₈' ((3 : ℕ) : ZMod 8) = 1 := by decide
    show ((ZMod.χ₈' ((3 : ℕ) : ZMod 8) : ℤ) : ℂ) = 1
    rw [hh]
    norm_num
  have h4 : chi8mC ((4 : ℕ) : ZMod 8) = 0 := by
    have hh : ZMod.χ₈' ((4 : ℕ) : ZMod 8) = 0 := by decide
    show ((ZMod.χ₈' ((4 : ℕ) : ZMod 8) : ℤ) : ℂ) = 0
    rw [hh]
    norm_num
  have h5 : chi8mC ((5 : ℕ) : ZMod 8) = -1 := by
    have hh : ZMod.χ₈' ((5 : ℕ) : ZMod 8) = -1 := by decide
    show ((ZMod.χ₈' ((5 : ℕ) : ZMod 8) : ℤ) : ℂ) = -1
    rw [hh]
    norm_num
  have h6 : chi8mC ((6 : ℕ) : ZMod 8) = 0 := by
    have hh : ZMod.χ₈' ((6 : ℕ) : ZMod 8) = 0 := by decide
    show ((ZMod.χ₈' ((6 : ℕ) : ZMod 8) : ℤ) : ℂ) = 0
    rw [hh]
    norm_num
  have h7 : chi8mC ((7 : ℕ) : ZMod 8) = -1 := by
    have hh : ZMod.χ₈' ((7 : ℕ) : ZMod 8) = -1 := by decide
    show ((ZMod.χ₈' ((7 : ℕ) : ZMod 8) : ℤ) : ℂ) = -1
    rw [hh]
    norm_num
  have hexp : (∑ i ∈ Finset.range 8, chi8mC ((i : ℕ) : ZMod 8) * GlueM.zeta 8 ^ i) =
      chi8mC ((0 : ℕ) : ZMod 8) * GlueM.zeta 8 ^ (0 : ℕ) +
      chi8mC ((1 : ℕ) : ZMod 8) * GlueM.zeta 8 ^ (1 : ℕ) +
      chi8mC ((2 : ℕ) : ZMod 8) * GlueM.zeta 8 ^ (2 : ℕ) +
      chi8mC ((3 : ℕ) : ZMod 8) * GlueM.zeta 8 ^ (3 : ℕ) +
      chi8mC ((4 : ℕ) : ZMod 8) * GlueM.zeta 8 ^ (4 : ℕ) +
      chi8mC ((5 : ℕ) : ZMod 8) * GlueM.zeta 8 ^ (5 : ℕ) +
      chi8mC ((6 : ℕ) : ZMod 8) * GlueM.zeta 8 ^ (6 : ℕ) +
      chi8mC ((7 : ℕ) : ZMod 8) * GlueM.zeta 8 ^ (7 : ℕ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hexp, h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [zero_mul, one_mul, neg_mul, zero_add, add_zero, pow_one]
  exact tau8m_arith

/-- τ(χ_p) = i·√p (p ≡ 3 mod 4) — уже доказанный проектный знаковый результат. -/
theorem tau_chiP (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    gaussSum (OctalSpike.chiP p) (ZMod.stdAddChar (N := p)) =
      Complex.I * ((Real.sqrt p : ℝ) : ℂ) := by
  rw [← OctalSpike.tau_eq_gaussSum p]
  exact GaussSignTheta2.signGoal_threeModFour p hp3

theorem tau_chiP_three :
    gaussSum (OctalSpike.chiP 3) (ZMod.stdAddChar (N := 3)) =
      Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) :=
  tau_chiP 3 (by norm_num)

/-- Значение ψ₂₄(11). -/
lemma stdAddChar_eleven_24 :
    (ZMod.stdAddChar (N := 24)) ((11 : ℕ) : ZMod 24) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 11 / 24) := by
  rw [show ((11 : ℕ) : ZMod 24) = ((11 : ℤ) : ZMod 24) by simp,
    ZMod.stdAddChar_coe (N := 24) (j := 11)]
  norm_num

/-- **ψ₈ ⊗ ψ₃ = ψ₂₄·сдвиг(11)**: 1/8 + 1/3 = 11/24. -/
theorem psiCRT83_eq_mulShift :
    psiCRT83 = (ZMod.stdAddChar (N := 24)).mulShift ((11 : ℕ) : ZMod 24) := by
  apply OctalSpike.addChar_ext_one
  rw [AddChar.mulShift_apply, mul_one]
  show (ZMod.stdAddChar (N := 8)) (OctalSpike.crtFst coprime_eight_three (1 : ZMod 24)) *
      (ZMod.stdAddChar (N := 3)) (OctalSpike.crtSnd coprime_eight_three (1 : ZMod 24)) =
    (ZMod.stdAddChar (N := 24)) ((11 : ℕ) : ZMod 24)
  rw [show (OctalSpike.crtFst coprime_eight_three) (1 : ZMod 24) = (1 : ZMod 8) from map_one _,
    show (OctalSpike.crtSnd coprime_eight_three) (1 : ZMod 24) = (1 : ZMod 3) from map_one _,
    OctalSpike.stdAddChar_one 8, OctalSpike.stdAddChar_one 3, stdAddChar_eleven_24,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- CRT-мультипликативность τ для chi24C: τ(χ₈'⊗χ₃) = τ(χ₈')·τ(χ₃). -/
lemma gaussSum_chi24C_psiCRT83 :
    gaussSum chi24C psiCRT83 = gaussSum chi8mC (ZMod.stdAddChar (N := 8)) *
      gaussSum (OctalSpike.chiP 3) (ZMod.stdAddChar (N := 3)) := by
  have h := OctalSpike.gaussSum_crt coprime_eight_three chi8mC (OctalSpike.chiP 3)
    (ZMod.stdAddChar (N := 8)) (ZMod.stdAddChar (N := 3))
  simpa only [chi24C_def, psiCRT83_def] using h

/-- **τ(χ_{−24}) = √24** (два шага: CRT(8,3) + mulShift(11), перекрёстный
множитель χ_{−24}(11) = −1). -/
theorem tau_chi24C : gaussSum chi24C (ZMod.stdAddChar (N := 24)) =
    ((Real.sqrt 24 : ℝ) : ℂ) := by
  have hcrt := gaussSum_chi24C_psiCRT83
  rw [tau_chi8m, tau_chiP_three] at hcrt
  let u : (ZMod 24)ˣ := ZMod.unitOfCoprime 11 (by decide : Nat.Coprime 11 24)
  have hu : (u : ZMod 24) = ((11 : ℕ) : ZMod 24) := ZMod.coe_unitOfCoprime 11 _
  have hψu : psiCRT83 = (ZMod.stdAddChar (N := 24)).mulShift (u : ZMod 24) := by
    rw [psiCRT83_eq_mulShift, hu]
  have hmul := gaussSum_mulShift_eq chi24C (ZMod.stdAddChar (N := 24)) u
  rw [← hψu, hcrt] at hmul
  have hquad : chi24C⁻¹ = chi24C := MulChar.IsQuadratic.inv chi24C_isQuadratic
  have hval : chi24C (u : ZMod 24) = -1 := by
    rw [hu]
    exact chi24C_eleven
  rw [hquad, hval] at hmul
  have hprod : Complex.I * ((Real.sqrt 8 : ℝ) : ℂ) * (Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) =
      -((Real.sqrt 24 : ℝ) : ℂ) := by
    have hsqrt : ((Real.sqrt 24 : ℝ) : ℂ) = (Real.sqrt 8 : ℂ) * (Real.sqrt 3 : ℂ) := by
      rw [show (24 : ℝ) = 8 * 3 by norm_num, Real.sqrt_mul (by norm_num), Complex.ofReal_mul]
    rw [hsqrt]
    calc Complex.I * (Real.sqrt 8 : ℂ) * (Complex.I * (Real.sqrt 3 : ℂ))
        = (Complex.I * Complex.I) * ((Real.sqrt 8 : ℂ) * (Real.sqrt 3 : ℂ)) := by ring
      _ = -((Real.sqrt 8 : ℂ) * (Real.sqrt 3 : ℂ)) := by rw [Complex.I_mul_I]; ring
  rw [hprod] at hmul
  have h' : (-1 : ℂ) * gaussSum chi24C (ZMod.stdAddChar (N := 24)) =
      -((Real.sqrt 24 : ℝ) : ℂ) := hmul.symm
  rw [neg_one_mul] at h'
  exact neg_inj.mp h'

/-- Значение ψ_{24p}(p+24). -/
lemma stdAddChar_p_add_24 (p : ℕ) [NeZero (24 * p)] :
    (ZMod.stdAddChar (N := 24 * p)) (((p + 24 : ℕ)) : ZMod (24 * p)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((p : ℂ) + 24) / ((24 * p : ℕ) : ℂ)) := by
  rw [show (((p + 24 : ℕ)) : ZMod (24 * p)) = ((((p + 24 : ℕ) : ℤ)) : ZMod (24 * p)) by simp,
    ZMod.stdAddChar_coe (N := 24 * p) (j := (((p + 24 : ℕ) : ℤ)))]
  congr 1
  push_cast
  ring

/-- **ψ₂₄ ⊗ ψ_p = ψ_{24p}·сдвиг(p+24)**: 1/24 + 1/p = (p+24)/(24p). -/
theorem psiCRT24p_eq_mulShift (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    psiCRT24p p hp3' =
      (ZMod.stdAddChar (N := 24 * p)).mulShift (((p + 24 : ℕ)) : ZMod (24 * p)) := by
  apply OctalSpike.addChar_ext_one
  rw [AddChar.mulShift_apply, mul_one]
  show (ZMod.stdAddChar (N := 24))
        (OctalSpike.crtFst (coprime_twentyfour_mul (Fact.out : p % 4 = 3) hp3') (1 : ZMod (24 * p))) *
      (ZMod.stdAddChar (N := p))
        (OctalSpike.crtSnd (coprime_twentyfour_mul (Fact.out : p % 4 = 3) hp3') (1 : ZMod (24 * p))) =
    (ZMod.stdAddChar (N := 24 * p)) (((p + 24 : ℕ)) : ZMod (24 * p))
  rw [show (OctalSpike.crtFst (coprime_twentyfour_mul (Fact.out : p % 4 = 3) hp3'))
        (1 : ZMod (24 * p)) = (1 : ZMod 24) from map_one _,
    show (OctalSpike.crtSnd (coprime_twentyfour_mul (Fact.out : p % 4 = 3) hp3'))
        (1 : ZMod (24 * p)) = (1 : ZMod p) from map_one _,
    OctalSpike.stdAddChar_one 24, OctalSpike.stdAddChar_one p,
    stdAddChar_p_add_24 p, ← Complex.exp_add]
  congr 1
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp [hp0]

/-- CRT-мультипликативность τ для chi6pM: τ(chi24C⊗χ_p) = τ(chi24C)·τ(χ_p). -/
lemma gaussSum_chi6pM_psiCRT24p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) :
    gaussSum (chi6pM p hp3') (psiCRT24p p hp3') =
      gaussSum chi24C (ZMod.stdAddChar (N := 24)) *
        gaussSum (OctalSpike.chiP p) (ZMod.stdAddChar (N := p)) := by
  have h := OctalSpike.gaussSum_crt (coprime_twentyfour_mul (Fact.out : p % 4 = 3) hp3')
    chi24C (OctalSpike.chiP p) (ZMod.stdAddChar (N := 24)) (ZMod.stdAddChar (N := p))
  simpa only [chi6pM_def, psiCRT24p] using h

/-- Произведение символов Лежандра: (2/p)² = 1 и (3/p)·(p/3) = −1 (p ≡ 3 mod 4). -/
private lemma legendre_helpers (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p % 4 = 3)
    (hp3' : p ≠ 3) :
    legendreSym p 2 * legendreSym p 2 = 1 ∧
      legendreSym 3 p * legendreSym p 3 = -1 := by
  constructor
  · rw [← pow_two]
    exact legendreSym.sq_one (p := p) (a := 2) (by
      intro h
      have hd : (p : ℤ) ∣ (2 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h
      have hd' : p ∣ 2 := Int.natCast_dvd_natCast.mp hd
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd'
      have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
      exact hp2 (le_antisymm hle hge))
  · have hqr : legendreSym 3 p = -legendreSym p 3 :=
      legendreSym.quadratic_reciprocity_three_mod_four (p := p) (q := 3) hp3 (by norm_num)
    have hsq : legendreSym p 3 * legendreSym p 3 = 1 := by
      rw [← pow_two]
      exact legendreSym.sq_one (p := p) (a := 3) (by
        intro h
        have hd : (p : ℤ) ∣ (3 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp h
        have hd' : p ∣ 3 := Int.natCast_dvd_natCast.mp hd
        have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hd'
        have hge : 3 ≤ p := by omega
        exact hp3' (le_antisymm hle hge))
    calc legendreSym 3 p * legendreSym p 3 = (-legendreSym p 3) * legendreSym p 3 := by
          rw [hqr]
      _ = -(legendreSym p 3 * legendreSym p 3) := by ring
      _ = -1 := by rw [hsq]

/-- Приведение аргумента Лежандра по делимости: (a + D / r) = (a / r) при r | D. -/
private lemma legendreSym_add_of_dvd {r : ℕ} [Fact r.Prime] (a D : ℤ) (h : (r : ℤ) ∣ D) :
    legendreSym r (a + D) = legendreSym r a := by
  have hc : ((a + D : ℤ) : ZMod r) = (a : ZMod r) := by
    push_cast
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd D r).mpr h, add_zero]
  change quadraticChar (ZMod r) ((a + D : ℤ) : ZMod r) =
    quadraticChar (ZMod r) ((a : ℤ) : ZMod r)
  rw [hc]

/-- **Перекрёстный множитель** χ_{−24p}(p + 24) = 1. -/
lemma chi6p_shift_cross (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    K6pGround.chi6p p ((p + 24 : ℕ) : ℤ) = 1 := by
  have hp2 : p ≠ 2 := K6pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)
  have hp43 : p % 4 = 3 := Fact.out
  obtain ⟨ha2, hbc⟩ := legendre_helpers p hp2 (Fact.out : p % 4 = 3) hp3'
  have h4 : ZMod.χ₄ ((p + 24 : ℕ) : ℤ) = -1 := by
    rw [show (((p + 24 : ℕ) : ℤ) : ZMod 4) = ((p + 24 : ℕ) : ZMod 4) by push_cast; rfl]
    apply ZMod.χ₄_nat_three_mod_four
    have hp4 := (Fact.out : p % 4 = 3)
    omega
  have h8 : ZMod.χ₈ ((p + 24 : ℕ) : ℤ) = legendreSym p 2 := by
    rw [show (((p + 24 : ℕ) : ℤ) : ZMod 8) = ((p + 24 : ℕ) : ZMod 8) by push_cast; rfl]
    rw [ZMod.χ₈_nat_mod_eight (p + 24)]
    rw [show (p + 24) % 8 = p % 8 by omega]
    rw [← ZMod.χ₈_nat_mod_eight p]
    exact (legendreSym.at_two (p := p) hp2).symm
  have h3 : legendreSym 3 ((p + 24 : ℕ) : ℤ) = legendreSym 3 p := by
    have h := legendreSym_add_of_dvd (r := 3) (p : ℤ) (24 : ℤ) (by norm_num)
    rw [show (((p + 24 : ℕ)) : ℤ) = (p : ℤ) + 24 by push_cast; ring]
    exact h
  have hp24 : legendreSym p ((p + 24 : ℕ) : ℤ) = legendreSym p 24 := by
    have h := legendreSym_add_of_dvd (r := p) (24 : ℤ) (p : ℤ) (dvd_refl (p : ℤ))
    rw [show (((p + 24 : ℕ)) : ℤ) = (24 : ℤ) + p by push_cast; ring]
    exact h
  unfold K6pGround.chi6p
  rw [h4, h8, h3, hp24]
  have hexp : legendreSym p (24 : ℤ) = legendreSym p 2 ^ 3 * legendreSym p 3 := by
    rw [show (24 : ℤ) = 2 * 2 * 2 * 3 by norm_num, legendreSym.mul, legendreSym.mul,
      legendreSym.mul]
    ring
  rw [hexp]
  calc (-1) * legendreSym p 2 * legendreSym 3 p * (legendreSym p 2 ^ 3 * legendreSym p 3)
      = -((legendreSym p 2 * legendreSym p 2) * (legendreSym p 2 * legendreSym p 2)) *
          (legendreSym 3 p * legendreSym p 3) := by ring
    _ = 1 := by rw [ha2, hbc]; ring

/-- **h_tau для 24p**: τ(χ_{−24p}) = i·√(24p) — без гипотез (CRT(24,p) + mulShift,
перекрёстный множитель = 1). -/
theorem gaussTauM_chi6p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    GlueM.gaussTau (24 * p) (chi6pM p hp3') =
      Complex.I * ((Real.sqrt (((24 * p : ℕ)) : ℝ)) : ℂ) := by
  rw [GlueM.gaussTauM_eq_gaussSum]
  have hcrt := gaussSum_chi6pM_psiCRT24p p hp3'
  rw [tau_chi24C, tau_chiP p (Fact.out : p % 4 = 3)] at hcrt
  let u : (ZMod (24 * p))ˣ :=
    ZMod.unitOfCoprime (p + 24) (by
      have h24p := coprime_twentyfour_mul (Fact.out : p % 4 = 3) hp3'
      have h1 : (p + 24).Coprime 24 :=
        ((Nat.coprime_add_self_right (m := 24) (n := p)).mpr h24p).symm
      have h2 : (p + 24).Coprime p := by
        have hh : (24 + p).Coprime p := (Nat.coprime_add_self_left (m := 24) (n := p)).mpr h24p
        simpa only [show 24 + p = p + 24 from Nat.add_comm 24 p] using hh
      exact (Nat.coprime_mul_iff_right).mpr ⟨h1, h2⟩)
  have hu : (u : ZMod (24 * p)) = (((p + 24 : ℕ)) : ZMod (24 * p)) :=
    ZMod.coe_unitOfCoprime (p + 24) _
  have hψu : psiCRT24p p hp3' = (ZMod.stdAddChar (N := 24 * p)).mulShift (u : ZMod (24 * p)) := by
    rw [psiCRT24p_eq_mulShift p hp3', hu]
  have hmul := gaussSum_mulShift_eq (chi6pM p hp3') (ZMod.stdAddChar (N := 24 * p)) u
  rw [← hψu, hcrt] at hmul
  have hquad : (chi6pM p hp3')⁻¹ = chi6pM p hp3' :=
    MulChar.IsQuadratic.inv (chi6pM_isQuadratic p hp3')
  have hval : chi6pM p hp3' (u : ZMod (24 * p)) = 1 := by
    rw [hu, ← chi6pC_eq_chi6pM p hp3' (p + 24)]
    unfold K6pIdentity.chi6pC
    rw [chi6p_shift_cross p hp3']
    norm_num
  rw [hquad, hval, one_mul] at hmul
  -- hmul : (√24)*(i√p) = gaussSum ...; привести к i√(24p)
  have hprod : ((Real.sqrt 24 : ℝ) : ℂ) * (Complex.I * ((Real.sqrt p : ℝ) : ℂ)) =
      Complex.I * ((Real.sqrt (((24 * p : ℕ)) : ℝ)) : ℂ) := by
    rw [show (((24 * p : ℕ)) : ℝ) = (24 : ℝ) * (p : ℝ) by push_cast; ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24), Complex.ofReal_mul]
    ring
  rw [hprod] at hmul
  exact hmul.symm

-- =====================================================================
-- §4. АНАЛИТИЧЕСКАЯ СБОРКА: формула Дирихле (каркас GlueM) + безусловность
-- =====================================================================

instance instNeZeroTwentyfourMul (p : ℕ) [Fact p.Prime] : NeZero (24 * p) :=
  ⟨Nat.mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero⟩

/-- def-цель: ряд Σ χ_{−24p}(k+1)/(k+1) сходится к l1DirichletValue (24p) χ_{−24p}. -/
def glueGoalK6p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) : Prop :=
  ∃ L1 : ℂ,
    HasSum (fun k : ℕ => GlueM.l1Term (24 * p) (chi6pM p hp3') k) L1
      (SummationFilter.conditional ℕ) ∧
    L1 = GlueM.l1DirichletValue (24 * p) (chi6pM p hp3')

/-- hL1: сходимость ряда Σ χ_{−24p}(k+1)/(k+1) (generic-M признак Дирихле). -/
theorem hL1_hasSum_chi6pM (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    ∃ L1 : ℂ, HasSum (fun k : ℕ => GlueM.l1Term (24 * p) (chi6pM p hp3') k) L1
      (SummationFilter.conditional ℕ) := by
  refine K5pFinal.hasSum_l1_general (24 * p) ?_ (chi6pM_nontrivial p hp3')
  have := Nat.Prime.two_le (Fact.out : p.Prime)
  omega

/-- **ФОРМУЛА ДИРИХЛЕ ДЛЯ χ_{−24p} (ряд-форма, БЕЗУСЛОВНО)** — замыкание
`glueGoalK6p`: ряд сходится к −π·S6/(24p·√(24p)). -/
theorem glueGoalK6p_closed (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    glueGoalK6p p hp3' := by
  obtain ⟨L1, hL1⟩ := hL1_hasSum_chi6pM p hp3'
  refine ⟨L1, hL1, ?_⟩
  have hM1 : 1 < 24 * p := by
    have := Nat.Prime.two_le (Fact.out : p.Prime)
    omega
  exact GlueM.glue_m_formula (24 * p) hM1 (chi6pM_neg_one p hp3') (chi6pM_sq_one p hp3')
    (fun a ha1 haM => K5pFinal.h_fourier_general (24 * p) ha1 haM)
    (chi6pM_inversion p hp3') (gaussTauM_chi6p p hp3') hL1

-- =====================================================================
-- §5. (G6) ζ-ФАКТОРИЗАЦИЯ: ζ_{K6p}(s) = ζ(s)·L(s, χ_{−24p}) при Re s > 1
-- =====================================================================

/-- **(G6) для K6p**: ζ_{K6p}(s) = ζ(s)·L(s, χ_{−24p}) при Re s > 1 — из ЗАКРЫТОГО
коэффициентного тождества `K6pIdentity.coeff_identity_K6p_proved` (generic-M
аналитический фактор-кирпич `K5pFinal.zeta_factor_general`). -/
theorem zeta_factor_K6p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta (K6P p) s =
        riemannZeta s * DirichletCharacter.LFunction (chi6pM p hp3') s := by
  intro s hs
  refine K5pFinal.zeta_factor_general (24 * p) (chi6pM p hp3') ?_ hs
  intro n hn
  rw [K6pIdentity.coeff_identity_K6p_proved p hp3' n hn]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [← chi6pC_eq_chi6pM p hp3' d]
  rfl

-- =====================================================================
-- §6. ГЕОМЕТРИЯ K6p: ℚ-базис (1, ω), N = a² + 6p·b²; единицы = ±1;
--     torsionOrder = 2; r1 = 0, r2 = 1; regulator = 1; discr = −24p
-- =====================================================================

section Geometry

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] [Fact (p ≠ 3)]

/-- ℚ-базис (1, ω) поля K6p (локализация ℤ-базиса 𝓞; p ≠ 3). -/
noncomputable def qB : Module.Basis (Fin 2) ℚ (K6P p) :=
  (K6pBasisClose.obasis (p := p)).localizationLocalization ℚ (nonZeroDivisors ℤ) (K6P p)

@[simp] lemma qB_zero : qB (p := p) 0 = (1 : K6P p) := by
  simpa [qB] using (K6pBasisClose.coe_obasis_zero (p := p))

@[simp] lemma qB_one : qB (p := p) 1 = omegaK6 p := by
  simpa [qB] using (K6pBasisClose.coe_obasis_one (p := p))

/-- координаты в ℚ-базисе (1, ω): z = u + v·ω ⟹ (u, v). -/
lemma qB_repr_coord {z : K6P p} {u v : ℚ}
    (hz : z = u • (1 : K6P p) + v • omegaK6 p) :
    qB.repr z 0 = u ∧ qB.repr z 1 = v := by
  let c : Fin 2 →₀ ℚ := Finsupp.single 0 u + Finsupp.single 1 v
  have hrepr : qB.repr z = c := by
    calc
      qB.repr z = qB.repr (u • (1 : K6P p) + v • omegaK6 p) := by rw [hz]
      _ = u • qB.repr (1 : K6P p) + v • qB.repr (omegaK6 p) := by
        rw [map_add, map_smul, map_smul]
      _ = u • Finsupp.single 0 (1 : ℚ) + v • Finsupp.single 1 (1 : ℚ) := by
        rw [show qB.repr (1 : K6P p) = Finsupp.single 0 (1 : ℚ) by
          rw [← qB_zero (p := p)]
          exact qB.repr_self 0]
        rw [show qB.repr (omegaK6 p) = Finsupp.single 1 (1 : ℚ) by
          rw [show omegaK6 p = qB 1 by exact (qB_one (p := p)).symm]
          exact qB.repr_self 1]
      _ = c := by
        rw [Finsupp.smul_single, Finsupp.smul_single]
        simp [c, smul_eq_mul]
  constructor
  · rw [hrepr]
    simp [c]
  · rw [hrepr]
    simp [c]

/-- alg-форма координат = smul-форма. -/
lemma alg_coord_smul (a b : ℚ) :
    algebraMap ℚ (K6P p) a + algebraMap ℚ (K6P p) b * omegaK6 p =
      a • (1 : K6P p) + b • omegaK6 p := by
  rw [Algebra.smul_def, Algebra.smul_def]
  simp

/-- ω² = −6p (рациональная форма). -/
lemma omegaK6_sq_map : omegaK6 p ^ 2 = -(algebraMap ℚ (K6P p) (6 * (p : ℚ))) := by
  calc omegaK6 p ^ 2 = algebraMap ℚ (K6P p) (-(6 * (p : ℚ))) := K6pGround.omegaK6_sq p
    _ = -(algebraMap ℚ (K6P p) (6 * (p : ℚ))) := map_neg _ _

/-- (u + v·ω)·ω = −6p·v + u·ω (координатное умножение на ω). -/
lemma mul_omega_coord (u v : ℚ) :
    (algebraMap ℚ (K6P p) u + algebraMap ℚ (K6P p) v * omegaK6 p) * omegaK6 p =
      algebraMap ℚ (K6P p) (-(6 * (p : ℚ) * v)) +
        algebraMap ℚ (K6P p) u * omegaK6 p := by
  calc
    (algebraMap ℚ (K6P p) u + algebraMap ℚ (K6P p) v * omegaK6 p) * omegaK6 p
        = algebraMap ℚ (K6P p) u * omegaK6 p +
            algebraMap ℚ (K6P p) v * (omegaK6 p ^ 2) := by ring
    _ = algebraMap ℚ (K6P p) u * omegaK6 p + algebraMap ℚ (K6P p) v *
        (-(algebraMap ℚ (K6P p) (6 * (p : ℚ)))) := by rw [omegaK6_sq_map]
    _ = algebraMap ℚ (K6P p) (-(6 * (p : ℚ) * v)) +
        algebraMap ℚ (K6P p) u * omegaK6 p := by
        have hm : algebraMap ℚ (K6P p) v * algebraMap ℚ (K6P p) (6 * (p : ℚ)) =
            algebraMap ℚ (K6P p) (6 * (p : ℚ) * v) := by
          rw [← map_mul]
          congr 1
          ring
        rw [mul_neg, hm, map_neg]
        ring

/-- Норма элемента x = a + b·ω: N(x) = a² + 6p·b². -/
lemma unit_norm_quad {x : (𝓞 (K6P p))ˣ} {a b : ℤ}
    (hab : (x : K6P p) = algebraMap ℚ (K6P p) (a : ℚ) +
      algebraMap ℚ (K6P p) (b : ℚ) * omegaK6 p) :
    Algebra.norm ℚ (x : K6P p) = (a : ℚ) ^ 2 + (6 * (p : ℚ)) * (b : ℚ) ^ 2 := by
  rw [Algebra.norm_eq_matrix_det qB]
  have hsmul : (x : K6P p) = (a : ℚ) • (1 : K6P p) + (b : ℚ) • omegaK6 p := by
    calc
      (x : K6P p) = algebraMap ℚ (K6P p) (a : ℚ) +
          algebraMap ℚ (K6P p) (b : ℚ) * omegaK6 p := hab
      _ = (a : ℚ) • (1 : K6P p) + (b : ℚ) • omegaK6 p :=
            alg_coord_smul (p := p) (a : ℚ) (b : ℚ)
  have hmul : (x : K6P p) * omegaK6 p =
      algebraMap ℚ (K6P p) (-(6 * (p : ℚ) * (b : ℚ))) +
        algebraMap ℚ (K6P p) (a : ℚ) * omegaK6 p := by
    rw [hab]
    exact mul_omega_coord (p := p) (a : ℚ) (b : ℚ)
  have hrx : qB.repr (x : K6P p) 0 = (a : ℚ) ∧ qB.repr (x : K6P p) 1 = (b : ℚ) :=
    qB_repr_coord hsmul
  have hrm : qB.repr ((x : K6P p) * omegaK6 p) 0 = -(6 * (p : ℚ) * (b : ℚ)) ∧
      qB.repr ((x : K6P p) * omegaK6 p) 1 = (a : ℚ) := by
    have hsm : (x : K6P p) * omegaK6 p =
        (-(6 * (p : ℚ) * (b : ℚ))) • (1 : K6P p) + (a : ℚ) • omegaK6 p :=
      hmul.trans (alg_coord_smul (p := p) (-(6 * (p : ℚ) * (b : ℚ))) (a : ℚ))
    exact qB_repr_coord hsm
  have hM : Algebra.leftMulMatrix qB (x : K6P p) =
      !![(a : ℚ), -(6 * (p : ℚ) * (b : ℚ)); (b : ℚ), (a : ℚ)] := by
    ext i j <;> fin_cases i <;> fin_cases j
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hrx.1]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hrm.1]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hrx.2]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hrm.2]
  rw [hM]
  simp [Matrix.det_fin_two]
  ring

/-- КАЖДАЯ единица 𝓞 K6p равна ±1: |N(x)| = 1, N = a²+6p·b² ≥ 0 ⟹ N = 1;
4N = (2a)² + 24p·b² = 4 и 24p ≥ 168 > 4 ⟹ b = 0, a² = 1. -/
theorem unit_eq_one_or_neg_one (x : (𝓞 (K6P p))ˣ) : x = 1 ∨ x = -1 := by
  classical
  rcases K6pGround.integral_basis_coord (p := p) (x : 𝓞 (K6P p)) (Fact.out : p ≠ 3) with
    ⟨a, b, hab0⟩
  have hab : (x : K6P p) = algebraMap ℚ (K6P p) (a : ℚ) +
      algebraMap ℚ (K6P p) (b : ℚ) * omegaK6 p := by
    simpa using hab0
  have hN : Algebra.norm ℚ (x : K6P p) =
      (a : ℚ) ^ 2 + (6 * (p : ℚ)) * (b : ℚ) ^ 2 := unit_norm_quad (p := p) hab
  have hnorm1 : |Algebra.norm ℚ (x : K6P p)| = 1 := by
    simpa using (NumberField.Units.norm (K := K6P p) x)
  have hnonneg : 0 ≤ (a : ℚ) ^ 2 + (6 * (p : ℚ)) * (b : ℚ) ^ 2 := by
    have hp0 : (0 : ℚ) ≤ 6 * (p : ℚ) := by positivity
    nlinarith [sq_nonneg (a : ℚ), sq_nonneg (b : ℚ)]
  have hquad : (a : ℚ) ^ 2 + (6 * (p : ℚ)) * (b : ℚ) ^ 2 = 1 := by
    rw [hN] at hnorm1
    rwa [abs_of_nonneg hnonneg] at hnorm1
  have h4 : (2 * (a : ℚ)) ^ 2 + ((24 * p : ℕ) : ℚ) * (b : ℚ) ^ 2 = 4 := by
    have h4' : (4 : ℚ) * ((a : ℚ) ^ 2 + (6 * (p : ℚ)) * (b : ℚ) ^ 2) =
        (2 * (a : ℚ)) ^ 2 + ((24 * p : ℕ) : ℚ) * (b : ℚ) ^ 2 := by
      push_cast
      ring
    rw [← h4', hquad]
    norm_num
  have hb : b = 0 := by
    by_contra hb0
    have hcases : (1 : ℤ) ≤ b ∨ b ≤ -1 := by omega
    have hb2 : (1 : ℚ) ≤ (b : ℚ) ^ 2 := by
      rcases hcases with hbpos | hbneg
      · have hbq : (1 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hbpos
        nlinarith [sq_nonneg ((b : ℚ) - 1)]
      · have hbq : (b : ℚ) ≤ -1 := by exact_mod_cast hbneg
        nlinarith [sq_nonneg ((b : ℚ) + 1)]
    have hle : ((24 * p : ℕ) : ℚ) * (b : ℚ) ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg (2 * (a : ℚ)), h4]
    have hpbig : (4 : ℚ) < ((24 * p : ℕ) : ℚ) := by
      have hp7 : 7 ≤ p := by
        have h4p := (Fact.out : p % 4 = 3)
        have h3p := (Fact.out : p ≠ 3)
        omega
      exact_mod_cast (by omega : 4 < 24 * p)
    nlinarith
  subst b
  have ha2 : (a : ℚ) ^ 2 = 1 := by
    simpa using hquad
  rcases (sq_eq_one_iff.mp ha2) with ha | ha
  · left
    have hxK : (x : K6P p) = 1 := by
      have h1 : a = 1 := by exact_mod_cast ha
      rw [h1] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)
  · right
    have hxK : (x : K6P p) = -1 := by
      have h1 : a = -1 := by exact_mod_cast ha
      rw [h1] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)

/-- torsion-элементы K6p: только ±1. -/
lemma torsion_eq_one_or_neg_one (x : NumberField.Units.torsion (K6P p)) :
    (x : (𝓞 (K6P p))ˣ) = 1 ∨ (x : (𝓞 (K6P p))ˣ) = -1 :=
  unit_eq_one_or_neg_one x.1

/-- torsionOrder K6p = 2 (единицы = ±1). -/
theorem torsionOrder_eq_two :
    NumberField.Units.torsionOrder (K6P p) = 2 := by
  classical
  letI : Fintype (NumberField.Units.torsion (K6P p)) := Fintype.ofFinite _
  rw [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card]
  refine (Finset.card_eq_two.2
    ⟨1, ⟨-1, ?mem⟩, ?hne, Finset.ext (fun x ↦ ⟨fun _ ↦ ?memIn, fun _ ↦ Finset.mem_univ _⟩)⟩)
  · rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, by ext <;> norm_num⟩
  · simp [← Subtype.coe_ne_coe]
  · rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
    exact torsion_eq_one_or_neg_one x

/-- гомоморфизм в ℝ сохраняет целые числа. -/
lemma ringHom_intCast_K6 (ρ : K6P p →+* ℝ) (n : ℤ) : ρ (n : K6P p) = (n : ℝ) := by
  simpa using congrArg (fun f : ℤ →+* ℝ => f n)
    (RingHom.ext_int (ρ.comp (Int.castRingHom (K6P p))) (Int.castRingHom ℝ))

/-- нет вещественных вложений K6p: ω² = −6p < 0. -/
lemma no_real_embedding_K6 (φ : K6P p →+* ℂ)
    (hφ : NumberField.ComplexEmbedding.IsReal φ) : False := by
  let ρ : K6P p →+* ℝ := hφ.embedding
  have hpos : 0 ≤ ρ (omegaK6 p ^ 2) := by
    rw [map_pow]
    exact sq_nonneg (ρ (omegaK6 p))
  have hEq : omegaK6 p ^ 2 = -(((6 * p : ℕ)) : K6P p) := by
    calc omegaK6 p ^ 2 = algebraMap ℚ (K6P p) (-(6 * (p : ℚ))) := K6pGround.omegaK6_sq p
      _ = algebraMap ℚ (K6P p) (-((6 * p : ℕ) : ℚ)) := by
            congr 1
            rw [show (6 * (p : ℚ)) = ((6 * p : ℕ) : ℚ) by push_cast; ring]
      _ = -(((6 * p : ℕ)) : K6P p) := by
            show algebraMap ℚ (K6P p) (-((6 * p : ℕ) : ℚ)) = -(((6 * p : ℕ)) : K6P p)
            rw [map_neg]
            exact congrArg Neg.neg (K6pGround.natCast_eq_ratCast p (6 * p))
  have hρp : ρ (((6 * p : ℕ)) : K6P p) = (((6 * p : ℕ)) : ℝ) := by
    calc
      ρ (((6 * p : ℕ)) : K6P p) = ρ ((((6 * p : ℕ) : ℤ) : K6P p)) := by simp
      _ = ((((6 * p : ℕ) : ℤ)) : ℝ) := ringHom_intCast_K6 (p := p) ρ ((6 * p : ℕ) : ℤ)
      _ = (((6 * p : ℕ)) : ℝ) := by simp
  have hneg : ρ (omegaK6 p ^ 2) = -((((6 * p : ℕ)) : ℝ)) := by
    rw [hEq, map_neg, hρp]
  have hp0 : 0 < (((6 * p : ℕ)) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by norm_num) (Nat.Prime.pos (Fact.out : p.Prime))
  linarith

/-- вещественных бесконечных мест нет: nrRealPlaces = 0. -/
lemma nrRealPlaces_zero_K6 : NumberField.InfinitePlace.nrRealPlaces (K6P p) = 0 := by
  classical
  haveI : IsEmpty {φ : K6P p →+* ℂ // NumberField.ComplexEmbedding.IsReal φ} :=
    ⟨fun ⟨φ, hφ⟩ => no_real_embedding_K6 φ hφ⟩
  rw [← NumberField.InfinitePlace.card_real_embeddings (K := K6P p)]
  rw [Fintype.card_eq_zero_iff]
  infer_instance

/-- ровно одно комплексное место: nrComplexPlaces = 1. -/
lemma nrComplexPlaces_one_K6 : NumberField.InfinitePlace.nrComplexPlaces (K6P p) = 1 := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K6P p)
  rw [nrRealPlaces_zero_K6 (p := p), K6pGround.finrank_K6P (p := p)] at h
  omega

/-- регулятор K6p = 1 (одно бесконечное место ⟹ rank = 0). -/
theorem regulator_eq_one_K6 : NumberField.Units.regulator (K6P p) = 1 := by
  classical
  have hcard : Fintype.card (NumberField.InfinitePlace (K6P p)) = 1 := by
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    rw [nrRealPlaces_zero_K6 (p := p), nrComplexPlaces_one_K6 (p := p)]
  let e0 : NumberField.InfinitePlace (K6P p) ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
  let w' : NumberField.InfinitePlace (K6P p) := e0.symm 0
  have hw : ∀ w : NumberField.InfinitePlace (K6P p), w = w' := by
    intro w
    apply e0.injective
    have hlt1 : (e0 w).val < 1 := (e0 w).isLt
    have hlt2 : (e0 w').val < 1 := (e0 w').isLt
    apply Fin.ext
    omega
  haveI : IsEmpty {w : NumberField.InfinitePlace (K6P p) // w ≠ w'} := by
    refine ⟨fun x => ?_⟩
    exact x.2 (hw x.1)
  have hrank : NumberField.Units.rank (K6P p) = 0 := by
    change Fintype.card (NumberField.InfinitePlace (K6P p)) - 1 = 0
    rw [hcard]
  haveI : IsEmpty (Fin (NumberField.Units.rank (K6P p))) := by
    rw [hrank]
    exact ⟨fun i => (Nat.not_lt_zero i.val) i.isLt⟩
  let e : {w : NumberField.InfinitePlace (K6P p) // w ≠ w'} ≃
      Fin (NumberField.Units.rank (K6P p)) := Equiv.equivOfIsEmpty _ _
  rw [NumberField.Units.regulator_eq_det (K := K6P p) w' e]
  simp

/-- discr K6p = −24p (закрыто в `K6pBasisClose`). -/
theorem discr_eq_neg_twentyfour :
    NumberField.discr (K6P p) = -(((24 * p : ℕ)) : ℤ) :=
  K6pBasisClose.discr_K6P (p := p) (Fact.out : p ≠ 3)

end Geometry

-- =====================================================================
-- §7. residue ζ_{K6p} И СПЕЦИАЛЬНОЕ ЗНАЧЕНИЕ L(1, χ_{−24p}) = π·h/√(24p)
-- =====================================================================

section SpecialValue

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] [Fact (p ≠ 3)]

/-- (а) residue ζ_{K6p} = π·h(K6p)/√(24p). -/
theorem residue_K6p (htor : NumberField.Units.torsionOrder (K6P p) = 2)
    (hreg : NumberField.Units.regulator (K6P p) = 1)
    (hr0 : NumberField.InfinitePlace.nrRealPlaces (K6P p) = 0)
    (hr1 : NumberField.InfinitePlace.nrComplexPlaces (K6P p) = 1) :
    NumberField.dedekindZeta_residue (K6P p) =
      (Real.pi * (NumberField.classNumber (K6P p) : ℝ)) / Real.sqrt (((24 * p : ℕ)) : ℝ) := by
  rw [NumberField.dedekindZeta_residue_def]
  rw [hr0, hr1, hreg, htor]
  have hdiscr_abs : |(NumberField.discr (K6P p) : ℝ)| = (((24 * p : ℕ)) : ℝ) := by
    rw [discr_eq_neg_twentyfour (p := p), Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hdiscr_abs]
  have hsqrt : Real.sqrt (((24 * p : ℕ)) : ℝ) ≠ 0 := by
    apply (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (Nat.mul_pos (by norm_num) (Nat.Prime.pos (Fact.out : p.Prime))))).ne'
  norm_num
  field_simp [hsqrt]

/-- (G7) **СПЕЦИАЛЬНОЕ ЗНАЧЕНИЕ для K6p**: при факторизации ζ_{K6p} = ζ·L(χ_{−24p})
на Re s > 1 и геометрии: L(1, χ_{−24p}) = π·h(K6p)/√(24p). -/
theorem special_value_K6p (hp3' : p ≠ 3)
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta (K6P p) s =
      riemannZeta s * DirichletCharacter.LFunction (chi6pM p hp3') s)
    (htor : NumberField.Units.torsionOrder (K6P p) = 2)
    (hreg : NumberField.Units.regulator (K6P p) = 1)
    (hr0 : NumberField.InfinitePlace.nrRealPlaces (K6P p) = 0)
    (hr1 : NumberField.InfinitePlace.nrComplexPlaces (K6P p) = 1) :
    DirichletCharacter.LFunction (chi6pM p hp3') 1 =
      (Real.pi : ℂ) * (NumberField.classNumber (K6P p) : ℂ) /
        (Real.sqrt (((24 * p : ℕ)) : ℝ) : ℂ) := by
  classical
  have hχ1 : chi6pM p hp3' ≠ 1 := chi6pM_ne_one p hp3'
  have hdiff : DifferentiableAt ℂ (DirichletCharacter.LFunction (chi6pM p hp3')) 1 :=
    DirichletCharacter.differentiableAt_LFunction (chi6pM p hp3') 1 (Or.inr hχ1)
  have hLnhds : Tendsto (DirichletCharacter.LFunction (chi6pM p hp3'))
      (𝓝 (1 : ℂ)) (𝓝 (DirichletCharacter.LFunction (chi6pM p hp3') 1)) :=
    hdiff.continuousAt.tendsto
  have hLreal : Tendsto (fun s : ℝ =>
        DirichletCharacter.LFunction (chi6pM p hp3') (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (chi6pM p hp3') 1)) :=
    hLnhds.comp HurwitzS1.tendsto_ofReal_nhdsGT_one
  have hz : Tendsto (fun s : ℝ => (((s : ℂ) - 1) * riemannZeta (s : ℂ)))
      (𝓝[>] (1 : ℝ)) (𝓝 1) :=
    riemannZeta_residue_one.comp HurwitzS1.tendsto_ofReal_nhdsGT_one_ne
  have hmul : Tendsto (fun s : ℝ =>
        (((s : ℂ) - 1) * riemannZeta (s : ℂ)) *
          DirichletCharacter.LFunction (chi6pM p hp3') (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (chi6pM p hp3') 1)) := by
    simpa using (hz.mul hLreal)
  have heq : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ((s : ℂ) - 1) * NumberField.dedekindZeta (K6P p) (s : ℂ) =
        ((s : ℂ) - 1) * riemannZeta (s : ℂ) *
          DirichletCharacter.LFunction (chi6pM p hp3') (s : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsre : 1 < (s : ℂ).re := by simpa using hs
    rw [hfac (s : ℂ) hsre]
    ring
  have hresT : Tendsto (fun s : ℝ =>
        ((s : ℂ) - 1) * NumberField.dedekindZeta (K6P p) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 ((NumberField.dedekindZeta_residue (K6P p) : ℝ) : ℂ)) := by
    simpa using (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT (K6P p))
  have hres_eq : ((NumberField.dedekindZeta_residue (K6P p) : ℝ) : ℂ) =
      DirichletCharacter.LFunction (chi6pM p hp3') 1 :=
    tendsto_nhds_unique (hresT.congr' heq) hmul
  rw [residue_K6p (p := p) htor hreg hr0 hr1] at hres_eq
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] at hres_eq
  exact hres_eq.symm

end SpecialValue

-- =====================================================================
-- §8. АБЕЛЬ-МОСТ: L(1, χ_{−24p}) = сумма условного ряда Σ χ(n)/n
-- =====================================================================

/-- **МОСТ для χ_{−24p}**: L(1, χ_{−24p}) = сумма ряда Дирихле (generic-M). -/
theorem lfunction_bridge_chi6p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3)
    {L1 : ℂ}
    (hL1 : HasSum (fun k : ℕ => GlueM.l1Term (24 * p) (chi6pM p hp3') k) L1
      (SummationFilter.conditional ℕ)) :
    DirichletCharacter.LFunction (chi6pM p hp3') 1 = L1 :=
  K5pFinal.lfunction_bridge_M (M := 24 * p)
    (by have := Nat.Prime.two_le (Fact.out : p.Prime); omega)
    (chi6pM_nontrivial p hp3') hL1

-- =====================================================================
-- §9. h(−24p) В ФОРМЕ ДИРИХЛЕ И 🏆 ГЛАВНАЯ ТЕОРЕМА
-- =====================================================================

/-- h(−24p) = −S6/(24p) — форма Дирихле (аналог `GlueM.hMinus5P`). -/
def hMinus6P (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) : ℂ :=
  -(GlueM.Ssum (24 * p) (chi6pM p hp3')) / ((24 * p : ℕ) : ℂ)

/-- S6 = Σ_{a mod 24p} χ_{−24p}(a)·a как ℤ-сумма (мост к `K6pGround.chi6p`). -/
theorem Ssum_chi6p_eq_zsum (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    GlueM.Ssum (24 * p) (chi6pM p hp3') =
      ((∑ i ∈ Finset.range (24 * p), K6pGround.chi6p p (i : ℤ) * (i : ℤ) : ℤ) : ℂ) := by
  unfold GlueM.Ssum
  rw [← GlueM.sum_range_eq_sum_zmod (24 * p)
    (fun a => chi6pM p hp3' a * (a.val : ℂ))]
  have hcast : ((∑ i ∈ Finset.range (24 * p),
      K6pGround.chi6p p (i : ℤ) * (i : ℤ) : ℤ) : ℂ) =
      ∑ i ∈ Finset.range (24 * p),
        ((K6pGround.chi6p p (i : ℤ) * (i : ℤ) : ℤ) : ℂ) := by
    simpa using (map_sum (Int.castRingHom ℂ)
      (fun i : ℕ => K6pGround.chi6p p (i : ℤ) * (i : ℤ)) (Finset.range (24 * p)))
  rw [hcast]
  apply Finset.sum_congr rfl
  intro i hi
  have hlt : i < 24 * p := Finset.mem_range.mp hi
  rw [show ((i : ℕ) : ZMod (24 * p)).val = i by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]]
  rw [← chi6pC_eq_chi6pM p hp3' i]
  unfold K6pIdentity.chi6pC
  push_cast
  ring

/-- связка с h(−24p): l1DirichletValue = π·hMinus6P/√(24p). -/
theorem l1DirichletValue_chi6p_eq_pi_hminus (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) :
    GlueM.l1DirichletValue (24 * p) (chi6pM p hp3') =
      (Real.pi : ℂ) * hMinus6P p hp3' / (Real.sqrt (((24 * p : ℕ)) : ℝ) : ℂ) := by
  unfold GlueM.l1DirichletValue hMinus6P
  have hM0 : ((24 * p : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (by norm_num : (24 : ℕ) ≠ 0) (Fact.out : p.Prime).ne_zero
  have hs0 : (Real.sqrt ((24 * p : ℕ) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    apply ne_of_gt
    apply Real.sqrt_pos.mpr
    exact_mod_cast Nat.mul_pos (by norm_num : (0 : ℕ) < 24) (Nat.Prime.pos (Fact.out : p.Prime))
  field_simp [hM0, hs0]

/-- 🏆🏆 **ФИНАЛ K6p**: для любого простого p ≡ 3 (mod 4), p ≠ 3 (т.е. p ≥ 7):
classNumber ℚ(√−6p) = h(−24p) = −S6/(24p), S6 = Σ_{a < 24p} χ_{−24p}(a)·a. -/
theorem main_theorem_K6p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    (NumberField.classNumber (K6P p) : ℂ) = hMinus6P p hp3' := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  obtain ⟨L1, hL1, hval⟩ := glueGoalK6p_closed p hp3'
  have hAbel : DirichletCharacter.LFunction (chi6pM p hp3') 1 = L1 :=
    lfunction_bridge_chi6p p hp3' hL1
  have hspec : DirichletCharacter.LFunction (chi6pM p hp3') 1 =
      (Real.pi : ℂ) * (NumberField.classNumber (K6P p) : ℂ) /
        (Real.sqrt (((24 * p : ℕ)) : ℝ) : ℂ) :=
    special_value_K6p (p := p) hp3' (zeta_factor_K6p p hp3')
      (torsionOrder_eq_two (p := p))
      (regulator_eq_one_K6 (p := p)) (nrRealPlaces_zero_K6 (p := p))
      (nrComplexPlaces_one_K6 (p := p))
  have hval' : L1 = (Real.pi : ℂ) * hMinus6P p hp3' /
      (Real.sqrt (((24 * p : ℕ)) : ℝ) : ℂ) := by
    rw [hval]
    exact l1DirichletValue_chi6p_eq_pi_hminus p hp3'
  have heq : (Real.pi : ℂ) * (NumberField.classNumber (K6P p) : ℂ) /
        (Real.sqrt (((24 * p : ℕ)) : ℝ) : ℂ) =
      (Real.pi : ℂ) * hMinus6P p hp3' /
        (Real.sqrt (((24 * p : ℕ)) : ℝ) : ℂ) := by
    rw [← hspec, hAbel, hval']
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : (Real.sqrt (((24 * p : ℕ)) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (Nat.mul_pos (by norm_num) (Nat.Prime.pos (Fact.out : p.Prime))))).ne'
  field_simp [hpi, hs] at heq
  exact heq

/-- 🏆 Главная теорема в ЯВНОЙ S6-форме: (classNumber (K6P p) : ℂ) = −S6/(24p). -/
theorem main_theorem_K6p_Ssum (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    (NumberField.classNumber (K6P p) : ℂ) =
      -(GlueM.Ssum (24 * p) (chi6pM p hp3')) / ((24 * p : ℕ) : ℂ) :=
  main_theorem_K6p p hp3'

-- =====================================================================
-- §10. ЧИСЛЕННЫЕ ВИТРИНЫ p = 7, 11, 19: S6 = −672, −2112, −3648 ⟹ h = 4, 8, 8
-- =====================================================================

section Numeric

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩

set_option maxRecDepth 12000 in
/-- ВИТРИНА p = 7: S6 = Σ_{a<168} χ_{−24·7}(a)·a = −672 (ядро Lean). -/
theorem ssum_seven : (∑ i ∈ Finset.range (24 * 7),
    K6pGround.chi6p 7 (i : ℤ) * (i : ℤ)) = -672 := by decide

/-- ВИТРИНА p = 7: h(−168) = −(−672)/168 = 4. -/
theorem hMinus6P_seven : hMinus6P 7 (by norm_num) = 4 := by
  have hp3' : (7 : ℕ) ≠ 3 := by norm_num
  unfold hMinus6P
  rw [Ssum_chi6p_eq_zsum 7 hp3', ssum_seven]
  norm_num

/-- ВИТРИНА p = 7: classNumber ℚ(√−42) = 4 (h(−168) = 4). -/
theorem classNumber_K6P_seven : (NumberField.classNumber (K6P 7) : ℂ) = 4 := by
  rw [main_theorem_K6p (p := 7) (by norm_num)]
  have hbridge : hMinus6P 7 (by norm_num : (7 : ℕ) ≠ 3) = hMinus6P 7 (by norm_num) :=
    congrArg (fun hp => hMinus6P 7 hp) (Subsingleton.elim _ _)
  rw [hbridge, hMinus6P_seven]

set_option maxRecDepth 12000 in
/-- ВИТРИНА p = 11: S6 = Σ_{a<264} χ_{−24·11}(a)·a = −2112 (ядро Lean). -/
theorem ssum_eleven : (∑ i ∈ Finset.range (24 * 11),
    K6pGround.chi6p 11 (i : ℤ) * (i : ℤ)) = -2112 := by decide

/-- ВИТРИНА p = 11: h(−264) = −(−2112)/264 = 8. -/
theorem hMinus6P_eleven : hMinus6P 11 (by norm_num) = 8 := by
  have hp3' : (11 : ℕ) ≠ 3 := by norm_num
  unfold hMinus6P
  rw [Ssum_chi6p_eq_zsum 11 hp3', ssum_eleven]
  norm_num

/-- ВИТРИНА p = 11: classNumber ℚ(√−66) = 8 (h(−264) = 8). -/
theorem classNumber_K6P_eleven : (NumberField.classNumber (K6P 11) : ℂ) = 8 := by
  rw [main_theorem_K6p (p := 11) (by norm_num)]
  have hbridge : hMinus6P 11 (by norm_num : (11 : ℕ) ≠ 3) = hMinus6P 11 (by norm_num) :=
    congrArg (fun hp => hMinus6P 11 hp) (Subsingleton.elim _ _)
  rw [hbridge, hMinus6P_eleven]

set_option maxRecDepth 12000 in
/-- ВИТРИНА p = 19: S6 = Σ_{a<456} χ_{−24·19}(a)·a = −3648 (ядро Lean). -/
theorem ssum_nineteen : (∑ i ∈ Finset.range (24 * 19),
    K6pGround.chi6p 19 (i : ℤ) * (i : ℤ)) = -3648 := by decide

/-- ВИТРИНА p = 19: h(−456) = −(−3648)/456 = 8. -/
theorem hMinus6P_nineteen : hMinus6P 19 (by norm_num) = 8 := by
  have hp3' : (19 : ℕ) ≠ 3 := by norm_num
  unfold hMinus6P
  rw [Ssum_chi6p_eq_zsum 19 hp3', ssum_nineteen]
  norm_num

/-- ВИТРИНА p = 19: classNumber ℚ(√−114) = 8 (h(−456) = 8). -/
theorem classNumber_K6P_nineteen : (NumberField.classNumber (K6P 19) : ℂ) = 8 := by
  rw [main_theorem_K6p (p := 19) (by norm_num)]
  have hbridge : hMinus6P 19 (by norm_num : (19 : ℕ) ≠ 3) = hMinus6P 19 (by norm_num) :=
    congrArg (fun hp => hMinus6P 19 hp) (Subsingleton.elim _ _)
  rw [hbridge, hMinus6P_nineteen]

end Numeric

-- =====================================================================
-- АУДИТ ЗАВИСИМОСТЕЙ (ожидаемо — только аксиомы Lean/mathlib)
-- =====================================================================
#print axioms K6pFinal.main_theorem_K6p
#print axioms K6pFinal.glueGoalK6p_closed
#print axioms K6pFinal.gaussTauM_chi6p
#print axioms K6pFinal.chi6pM_inversion
#print axioms K6pFinal.tau_chi24C
#print axioms K6pFinal.zeta_factor_K6p
#print axioms K6pFinal.special_value_K6p
#print axioms K6pFinal.lfunction_bridge_chi6p
#print axioms K6pFinal.classNumber_K6P_seven
#print axioms K6pFinal.classNumber_K6P_eleven
#print axioms K6pFinal.classNumber_K6P_nineteen

end K6pFinal
