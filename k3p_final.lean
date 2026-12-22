import k3p_identity
import k3p_basis_close
import k5p_final
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# k3p_final.lean — 🏆 ФИНАЛ K3p-КОНВЕЙЕРА: h(−3p) = h(−12p) = classNumber ℚ(√−3p)
(namespace `K3pFinal`; mathlib @5aedf732; 0 sorry/axiom/admit/unsafe/native_decide)

ЗАМЫКАНИЕ конвейера K3p = ℚ(√−3p) (дискриминант D = −12p = 4·(−3p), −3p ≡ 3 mod 4,
p ≡ 3 mod 4, p ≠ 3):

  🏆 `main_theorem_K3p`: (classNumber (K3P p) : ℂ) = h(−3p) = −S3/(12p),
     S3 = Σ_{a < 12p} χ_{−12p}(a)·a;  χ_{−12p} = χ₄·(·/3)·(·/p) = `K3pGround.chi3p`.

Характер χ_{−12p} реализован как `MulChar (ZMod (12p)) ℂ` (CRT 12p ≅ 12 × p;
12 ≅ 4 × 3): `chi12C` = χ₄ ⊗ χ₃ на ZMod 12, `chi3pM` = chi12C ⊗ χ_p. Все χ-кирпичи
закрыты без гипотез: инверсия (unit + три не-unit ветви: 2|n — сдвиг 6p;
3|n — орбита 4p с Σχ₃ = 0; p|n — орбита 12 с Σχ_p = 0), τ(χ_{12p}) = i√(12p)
(CRT-мультипликативность `gaussSum_crt`, перекрёстные множители: χ_{−12}(7) = −1,
χ_{−12p}(p+12) = 1).

Сборка: ζ_{K3p} = ζ·L(χ_{−12p}) (из закрытого `K3pIdentity.coeff_identity_K3p_proved`)
⟹ L(1,χ) = π·h/√(12p); формула Дирихле (каркас `GlueM.glue_m_formula`) + Абель-мост
(`K5pFinal.lfunction_bridge_M`) ⟹ сравнение.

Витрины (ядро Lean, `decide`): p = 7, 11, 19, 71:
h(−84) = 4, h(−132) = 4, h(−228) = 4, h(−852) = 8.

Остаток конвейера — `k3p_full_close`: `K3pGround.main_goal` (ℚ-форма для всех p ≠ 3).

Компиляция (cwd = ath/lean):
  python3 ath/lean/m2_compile.py k3p_final --olean --timeout 1800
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
open K3pGround

namespace K3pFinal

-- =====================================================================
-- §0. ℂ-ХАРАКТЕРЫ: χ₄ (mod 4), chi12C = χ₄⊗χ₃ (mod 12),
--     chi3pM = chi12C⊗χ_p (mod 12p) — CRT-конструкция
-- =====================================================================

/-- ℂ-лифт `ZMod.χ₄` (mathlib; аналог `K6pFinal.chi8mC` для χ₈'). -/
noncomputable def chi4C : MulChar (ZMod 4) ℂ where
  toFun x := ((ZMod.χ₄ x : ℤ) : ℂ)
  map_one' := by norm_num
  map_mul' := by
    intro x y
    rw [map_mul]
    push_cast
    ring
  map_nonunit' := by
    intro x hx
    rw [MulChar.map_nonunit ZMod.χ₄ hx]
    norm_num

/-- χ₄ квадратичен (значения 0, ±1). -/
lemma chi4C_isQuadratic : MulChar.IsQuadratic chi4C := by
  intro x
  rcases ZMod.isQuadratic_χ₄ x with h | h | h
  · exact Or.inl (by show ((ZMod.χ₄ x : ℤ) : ℂ) = 0; rw [h]; norm_num)
  · exact Or.inr (Or.inl (by show ((ZMod.χ₄ x : ℤ) : ℂ) = 1; rw [h]; norm_num))
  · exact Or.inr (Or.inr (by show ((ZMod.χ₄ x : ℤ) : ℂ) = -1; rw [h]; norm_num))

/-- **Сдвиг χ₄**: χ₄(x + 2) = −χ₄(x) (для чётных x обе части нулевые) —
ядро не-unit ветви 2 | n. -/
lemma chi4C_add_two (x : ZMod 4) : chi4C (x + 2) = -chi4C x := by
  have h : (ZMod.χ₄ (x + 2) : ℤ) = -(ZMod.χ₄ x : ℤ) :=
    (by decide : ∀ y : ZMod 4, (ZMod.χ₄ (y + 2) : ℤ) = -(ZMod.χ₄ y : ℤ)) x
  show ((ZMod.χ₄ (x + 2) : ℤ) : ℂ) = -((ZMod.χ₄ x : ℤ) : ℂ)
  rw [h]
  push_cast
  ring

/-- χ₄(−1) = −1 (нечётность χ₄). -/
lemma chi4C_neg_one : chi4C (-1 : ZMod 4) = -1 := by
  have h3 : (-1 : ZMod 4) = ((3 : ℕ) : ZMod 4) := by decide
  show ((ZMod.χ₄ (-1 : ZMod 4) : ℤ) : ℂ) = -1
  rw [h3]
  have h : ZMod.χ₄ ((3 : ℕ) : ZMod 4) = -1 := by decide
  rw [h]
  norm_num

/-- Значение chi4C в нат-точке (для всех n; в т.ч. чётных — обе стороны 0). -/
lemma chi4C_natCast (n : ℕ) :
    chi4C ((n : ℕ) : ZMod 4) = ((ZMod.χ₄ (n : ℤ) : ℤ) : ℂ) := by
  exact congrArg (fun (z : ZMod 4) => ((ZMod.χ₄ z : ℤ) : ℂ))
    (show ((n : ℕ) : ZMod 4) = ((n : ℤ) : ZMod 4) by push_cast; rfl)

/-- 4 и 3 взаимно просты. -/
private lemma coprime_four_three : Nat.Coprime 4 3 := by decide

/-- CRT-произведение ψ₄ ⊗ ψ₃ стандартных аддитивных характеров на `ZMod 12`. -/
noncomputable def psiCRT43 : AddChar (ZMod 12) ℂ :=
  (ZMod.stdAddChar (N := 4)).compAddMonoidHom (OctalSpike.crtFst coprime_four_three).toAddMonoidHom *
    (ZMod.stdAddChar (N := 3)).compAddMonoidHom (OctalSpike.crtSnd coprime_four_three).toAddMonoidHom

/-- ψ₁₂ = χ₄ ⊗ χ₃ на ZMod 12 (CRT 4×3) — «χ_{−12}» как MulChar. -/
noncomputable def chi12C : MulChar (ZMod 12) ℂ :=
  OctalSpike.pull chi4C (OctalSpike.crtFst coprime_four_three).toMonoidHom *
    OctalSpike.pull (OctalSpike.chiP 3) (OctalSpike.crtSnd coprime_four_three).toMonoidHom

lemma psiCRT43_def : psiCRT43 =
    (ZMod.stdAddChar (N := 4)).compAddMonoidHom (OctalSpike.crtFst coprime_four_three).toAddMonoidHom *
      (ZMod.stdAddChar (N := 3)).compAddMonoidHom (OctalSpike.crtSnd coprime_four_three).toAddMonoidHom :=
  rfl

lemma chi12C_def : chi12C =
    OctalSpike.pull chi4C (OctalSpike.crtFst coprime_four_three).toMonoidHom *
      OctalSpike.pull (OctalSpike.chiP 3) (OctalSpike.crtSnd coprime_four_three).toMonoidHom :=
  rfl

lemma chi12C_isQuadratic : MulChar.IsQuadratic chi12C :=
  OctalSpike.IsQuadratic.mul'
    (OctalSpike.pull_isQuadratic chi4C_isQuadratic _)
    (OctalSpike.pull_isQuadratic (OctalSpike.chiP_isQuadratic 3) _)

lemma chi12C_sq_one : chi12C ^ 2 = 1 :=
  MulChar.IsQuadratic.sq_eq_one chi12C_isQuadratic

/-- Значение chi12C в нат-точке (для всех n: единицы — CRT-значения,
не-единицы — 0 с обеих сторон). -/
lemma chi12C_natCast (n : ℕ) :
    chi12C ((n : ℕ) : ZMod 12) =
      chi4C ((n : ℕ) : ZMod 4) * OctalSpike.chiP 3 ((n : ℕ) : ZMod 3) := by
  by_cases hu : IsUnit ((n : ℕ) : ZMod 12)
  · rw [chi12C_def, MulChar.coeToFun_mul, Pi.mul_apply,
      OctalSpike.pull_apply_of_isUnit _ _ hu, OctalSpike.pull_apply_of_isUnit _ _ hu]
    change chi4C (OctalSpike.crtFst coprime_four_three ((n : ℕ) : ZMod 12)) *
        OctalSpike.chiP 3 (OctalSpike.crtSnd coprime_four_three ((n : ℕ) : ZMod 12)) =
      chi4C ((n : ℕ) : ZMod 4) * OctalSpike.chiP 3 ((n : ℕ) : ZMod 3)
    rw [OctalSpike.crtFst_natCast, OctalSpike.crtSnd_natCast]
  · rw [MulChar.map_nonunit chi12C hu]
    have hnc : ¬ Nat.Coprime n 12 := fun hc =>
      hu ((ZMod.isUnit_iff_coprime n 12).mpr hc)
    have hd : 2 ∣ n ∨ 3 ∣ n := by
      by_contra hcon
      push Not at hcon
      apply hnc
      have h2 : Nat.Coprime n 2 :=
        ((Nat.Prime.coprime_iff_not_dvd (p := 2) (n := n) (by norm_num)).mpr hcon.1).symm
      have h3 : Nat.Coprime n 3 :=
        ((Nat.Prime.coprime_iff_not_dvd (p := 3) (n := n) (by norm_num)).mpr hcon.2).symm
      have h4 : Nat.Coprime n 4 := by
        have hh := h2.pow_right 2
        simpa using hh
      exact (Nat.coprime_mul_iff_right).mpr ⟨h4, h3⟩
    rcases hd with h2dvd | h3dvd
    · have hnu : ¬ IsUnit ((n : ℕ) : ZMod 4) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hc
        have h1 : (2 : ℕ) = 1 := Nat.eq_one_of_dvd_coprimes hc h2dvd (by norm_num : 2 ∣ 4)
        norm_num at h1
      rw [MulChar.map_nonunit chi4C hnu, zero_mul]
    · have hnu : ¬ IsUnit ((n : ℕ) : ZMod 3) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hc
        have h1 : (3 : ℕ) = 1 := Nat.eq_one_of_dvd_coprimes hc h3dvd (by norm_num : 3 ∣ 3)
        norm_num at h1
      rw [MulChar.map_nonunit (OctalSpike.chiP 3) hnu, mul_zero]

/-- χ_{−12}: `chi12C` на единице-классе; значение χ_{−12}(7) = −1
(перекрёстный множитель шага (4,3): 1/4 + 1/3 = 7/12). -/
lemma chi12C_seven : chi12C ((7 : ℕ) : ZMod 12) = -1 := by
  rw [chi12C_natCast]
  have h4 : chi4C ((7 : ℕ) : ZMod 4) = -1 := by
    have hh : ZMod.χ₄ ((7 : ℕ) : ZMod 4) = -1 := by decide
    show ((ZMod.χ₄ ((7 : ℕ) : ZMod 4) : ℤ) : ℂ) = -1
    rw [hh]
    norm_num
  have h3 : OctalSpike.chiP 3 ((7 : ℕ) : ZMod 3) = 1 := by
    rw [OctalSpike.chiP_natCast_eq_legendreSym 3 7]
    have hh : legendreSym 3 ((7 : ℕ) : ℤ) = 1 := by decide
    rw [hh]
    norm_num
  rw [h4, h3]
  ring

/-- 12 взаимно просто с p (p ≡ 3 mod 4, p ≠ 3; 12 = 4·3). -/
lemma coprime_twelve_mul {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) (hp3' : p ≠ 3) :
    Nat.Coprime 12 p := by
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
        have hge : 3 ≤ p := K3pGround.p_ge_three_of_mod_four hp3
        exact hp3' (le_antisymm hle hge))
  have h4 : Nat.Coprime p 4 := by
    have hh := h2.pow_right 2
    simpa using hh
  rw [Nat.coprime_comm, show (12 : ℕ) = 4 * 3 by norm_num]
  exact (Nat.coprime_mul_iff_right).mpr ⟨h4, h3⟩

/-- CRT-произведение ψ₁₂ ⊗ ψ_p на `ZMod (12p)`. -/
noncomputable def psiCRT12p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    AddChar (ZMod (12 * p)) ℂ :=
  (ZMod.stdAddChar (N := 12)).compAddMonoidHom
      (OctalSpike.crtFst (coprime_twelve_mul (p := p) (Fact.out : p % 4 = 3) hp3')).toAddMonoidHom *
    (ZMod.stdAddChar (N := p)).compAddMonoidHom
      (OctalSpike.crtSnd (coprime_twelve_mul (p := p) (Fact.out : p % 4 = 3) hp3')).toAddMonoidHom

/-- χ_{−12p} = χ_{−12} ⊗ χ_p на ZMod (12p) — характер Кронекера (−12p/·). -/
noncomputable def chi3pM (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    MulChar (ZMod (12 * p)) ℂ :=
  OctalSpike.pull chi12C
      (OctalSpike.crtFst (coprime_twelve_mul (p := p) (Fact.out : p % 4 = 3) hp3')).toMonoidHom *
    OctalSpike.pull (OctalSpike.chiP p)
      (OctalSpike.crtSnd (coprime_twelve_mul (p := p) (Fact.out : p % 4 = 3) hp3')).toMonoidHom

lemma chi3pM_def (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) : chi3pM p hp3' =
    OctalSpike.pull chi12C
        (OctalSpike.crtFst (coprime_twelve_mul (p := p) (Fact.out : p % 4 = 3) hp3')).toMonoidHom *
      OctalSpike.pull (OctalSpike.chiP p)
        (OctalSpike.crtSnd (coprime_twelve_mul (p := p) (Fact.out : p % 4 = 3) hp3')).toMonoidHom :=
  rfl

lemma chi3pM_isQuadratic (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    (chi3pM p hp3').IsQuadratic :=
  OctalSpike.IsQuadratic.mul'
    (OctalSpike.pull_isQuadratic chi12C_isQuadratic _)
    (OctalSpike.pull_isQuadratic (OctalSpike.chiP_isQuadratic p) _)

lemma chi3pM_sq_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    (chi3pM p hp3') ^ 2 = 1 :=
  MulChar.IsQuadratic.sq_eq_one (chi3pM_isQuadratic p hp3')

/-- **Значение chi3pM в нат-точке**: chi3pM(n) = χ₄(n mod 4)·χ₃(n mod 3)·χ_p(n mod p)
(для единиц — по CRT; для не-единиц обе стороны зануляются). -/
lemma chi3pM_natCast (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) (n : ℕ) :
    chi3pM p hp3' ((n : ℕ) : ZMod (12 * p)) =
      chi4C ((n : ℕ) : ZMod 4) * OctalSpike.chiP 3 ((n : ℕ) : ZMod 3) *
        OctalSpike.chiP p ((n : ℕ) : ZMod p) := by
  by_cases hu : IsUnit ((n : ℕ) : ZMod (12 * p))
  · rw [chi3pM_def, MulChar.coeToFun_mul, Pi.mul_apply,
      OctalSpike.pull_apply_of_isUnit _ _ hu, OctalSpike.pull_apply_of_isUnit _ _ hu]
    change chi12C (OctalSpike.crtFst (coprime_twelve_mul (Fact.out : p % 4 = 3) hp3')
        ((n : ℕ) : ZMod (12 * p))) *
      OctalSpike.chiP p (OctalSpike.crtSnd (coprime_twelve_mul (Fact.out : p % 4 = 3) hp3')
        ((n : ℕ) : ZMod (12 * p))) =
      chi4C ((n : ℕ) : ZMod 4) * OctalSpike.chiP 3 ((n : ℕ) : ZMod 3) *
        OctalSpike.chiP p ((n : ℕ) : ZMod p)
    rw [OctalSpike.crtFst_natCast, OctalSpike.crtSnd_natCast, chi12C_natCast]
  · rw [MulChar.map_nonunit (chi3pM p hp3') hu]
    have hnc : ¬ Nat.Coprime n (12 * p) := fun hc =>
      hu ((ZMod.isUnit_iff_coprime n (12 * p)).mpr hc)
    have hd : 2 ∣ n ∨ 3 ∣ n ∨ p ∣ n := by
      by_contra hcon
      push Not at hcon
      apply hnc
      have h2 : Nat.Coprime n 2 :=
        ((Nat.Prime.coprime_iff_not_dvd (p := 2) (n := n) (by norm_num)).mpr hcon.1).symm
      have h3 : Nat.Coprime n 3 :=
        ((Nat.Prime.coprime_iff_not_dvd (p := 3) (n := n) (by norm_num)).mpr hcon.2.1).symm
      have hp : Nat.Coprime n p :=
        ((Nat.Prime.coprime_iff_not_dvd (p := p) (n := n) (Fact.out : p.Prime)).mpr
          hcon.2.2).symm
      have h4 : Nat.Coprime n 4 := by
        have hh := h2.pow_right 2
        simpa using hh
      have h12 : Nat.Coprime n 12 := (Nat.coprime_mul_iff_right).mpr ⟨h4, h3⟩
      exact (Nat.coprime_mul_iff_right).mpr ⟨h12, hp⟩
    rcases hd with h2dvd | h3dvd | hpdvd
    · have hnu : ¬ IsUnit ((n : ℕ) : ZMod 4) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hc
        have h1 : (2 : ℕ) = 1 := Nat.eq_one_of_dvd_coprimes hc h2dvd (by norm_num : 2 ∣ 4)
        norm_num at h1
      rw [MulChar.map_nonunit chi4C hnu, zero_mul, zero_mul]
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

/-- chi3pC через χ₄·χ₃·χ_p (точная факторизация при любом m). -/
lemma chi3pC_eq_factors (p : ℕ) [Fact p.Prime] (m : ℕ) :
    K3pIdentity.chi3pC p m =
      chi4C ((m : ℕ) : ZMod 4) * OctalSpike.chiP 3 ((m : ℕ) : ZMod 3) *
        OctalSpike.chiP p ((m : ℕ) : ZMod p) := by
  unfold K3pIdentity.chi3pC K3pGround.chi3p
  rw [chi4C_natCast, OctalSpike.chiP_natCast_eq_legendreSym 3 m,
    OctalSpike.chiP_natCast_eq_legendreSym p m]
  push_cast
  ring

/-- **МОСТ**: ℂ-версия χ_{−12p} (`chi3pC` из k3p_identity) совпадает со значением
`chi3pM` на классе n — для ВСЕХ n. -/
theorem chi3pC_eq_chi3pM (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3)
    (n : ℕ) :
    K3pIdentity.chi3pC p n = chi3pM p hp3' ((n : ℕ) : ZMod (12 * p)) :=
  (chi3pC_eq_factors p n).trans (chi3pM_natCast p hp3' n).symm

/-- χ_{−12}(−1) = +1 (чётность χ_{−12}: (−1)(−1)). -/
lemma chi12C_neg_one : chi12C (-1 : ZMod 12) = 1 := by
  let u : (ZMod 12)ˣ := ⟨-1, -1, by ring, by ring⟩
  have hu : (u : ZMod 12) = -1 := rfl
  rw [← hu, chi12C_def, MulChar.coeToFun_mul, Pi.mul_apply,
    OctalSpike.pull_apply_of_isUnit _ _ u.isUnit,
    OctalSpike.pull_apply_of_isUnit _ _ u.isUnit]
  have h1 : OctalSpike.crtFst coprime_four_three (u : ZMod 12) = -1 := by
    rw [hu]
    simpa using map_neg (OctalSpike.crtFst coprime_four_three) (1 : ZMod 12)
  have h2 : OctalSpike.crtSnd coprime_four_three (u : ZMod 12) = -1 := by
    rw [hu]
    simpa using map_neg (OctalSpike.crtSnd coprime_four_three) (1 : ZMod 12)
  change chi4C (OctalSpike.crtFst coprime_four_three (u : ZMod 12)) *
      OctalSpike.chiP 3 (OctalSpike.crtSnd coprime_four_three (u : ZMod 12)) = 1
  rw [h1, h2, chi4C_neg_one,
    show OctalSpike.chiP 3 (-1 : ZMod 3) = -1 from AnalyticL.chi_p_neg_one 3 (by norm_num)]
  ring

/-- χ_{−12p}(−1) = −1 (нечётность: χ₄(−1)·χ₃(−1)·χ_p(−1) = (−1)(−1)(−1) = −1). -/
theorem chi3pM_neg_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    chi3pM p hp3' (-1 : ZMod (12 * p)) = -1 := by
  let u : (ZMod (12 * p))ˣ := ⟨-1, -1, by ring, by ring⟩
  have hu : (u : ZMod (12 * p)) = -1 := rfl
  rw [← hu, chi3pM_def, MulChar.coeToFun_mul, Pi.mul_apply,
    OctalSpike.pull_apply_of_isUnit _ _ u.isUnit,
    OctalSpike.pull_apply_of_isUnit _ _ u.isUnit]
  have h1 : OctalSpike.crtFst (coprime_twelve_mul (Fact.out : p % 4 = 3) hp3')
      (u : ZMod (12 * p)) = -1 := by
    rw [hu]
    simpa using map_neg (OctalSpike.crtFst (coprime_twelve_mul (Fact.out : p % 4 = 3) hp3'))
      (1 : ZMod (12 * p))
  have h2 : OctalSpike.crtSnd (coprime_twelve_mul (Fact.out : p % 4 = 3) hp3')
      (u : ZMod (12 * p)) = -1 := by
    rw [hu]
    simpa using map_neg (OctalSpike.crtSnd (coprime_twelve_mul (Fact.out : p % 4 = 3) hp3'))
      (1 : ZMod (12 * p))
  change chi12C (OctalSpike.crtFst (coprime_twelve_mul (Fact.out : p % 4 = 3) hp3')
      (u : ZMod (12 * p))) *
    OctalSpike.chiP p (OctalSpike.crtSnd (coprime_twelve_mul (Fact.out : p % 4 = 3) hp3')
      (u : ZMod (12 * p))) = -1
  rw [h1, h2, chi12C_neg_one,
    show OctalSpike.chiP p (-1 : ZMod p) = -1 from
      AnalyticL.chi_p_neg_one p (Fact.out : p % 4 = 3)]
  ring

/-- Нетривиальность χ_{−12p} (χ(−1) = −1 ≠ 1). -/
theorem chi3pM_nontrivial (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    ∃ b : ZMod (12 * p), IsUnit b ∧ chi3pM p hp3' b ≠ 1 := by
  refine ⟨-1, ?_, ?_⟩
  · exact ⟨⟨-1, -1, by ring, by ring⟩, rfl⟩
  · rw [chi3pM_neg_one p hp3']
    norm_num

/-- χ_{−12p} ≠ 1 (как характер). -/
theorem chi3pM_ne_one (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    chi3pM p hp3' ≠ 1 := by
  intro hcon
  have hb := (chi3pM_nontrivial p hp3').choose_spec
  have hval : chi3pM p hp3' (chi3pM_nontrivial p hp3').choose = 1 := by
    have h1 := congrArg (fun (f : MulChar (ZMod (12 * p)) ℂ) =>
      f (chi3pM_nontrivial p hp3').choose) hcon
    simpa [MulChar.one_apply hb.1] using h1
  exact hb.2 hval

-- =====================================================================
-- §1. ХАРАКТЕРНАЯ АРИФМЕТИКА: факторизация chi3pC, сдвиги, орбитальные суммы
-- =====================================================================

/-- chi3pC(m + 6p) = −chi3pC(m): χ₄-множитель сдвигается на 2 (флип),
χ₃/χ_p-множители периодичны (3, p | 6p). -/
lemma chi3pC_add_six_p (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (m : ℕ) :
    K3pIdentity.chi3pC p (m + 6 * p) = -K3pIdentity.chi3pC p m := by
  rw [chi3pC_eq_factors, chi3pC_eq_factors]
  have h4 : (((m + 6 * p : ℕ)) : ZMod 4) = ((m : ℕ) : ZMod 4) + 2 := by
    rw [Nat.cast_add]
    congr 1
    refine (ZMod.natCast_eq_natCast_iff (6 * p) 2 4).mpr ?_
    show (6 * p) % 4 = 2 % 4
    obtain ⟨k, rfl⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
    have h6 : 6 * (2 * k + 1) = 6 + 4 * (3 * k) := by ring
    rw [h6, Nat.add_mul_mod_self_left]
  have h3 : (((m + 6 * p : ℕ)) : ZMod 3) = ((m : ℕ) : ZMod 3) := by
    rw [Nat.cast_add]
    have hz : ((6 * p : ℕ) : ZMod 3) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact ⟨2 * p, by ring⟩
    rw [hz, add_zero]
  have hp : (((m + 6 * p : ℕ)) : ZMod p) = ((m : ℕ) : ZMod p) := by
    rw [Nat.cast_add]
    have hz : ((6 * p : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact ⟨6, by ring⟩
    rw [hz, add_zero]
  rw [h4, h3, hp, chi4C_add_two]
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

/-- Σ_{j<3} chi3pC(m + j·4p) = 0 (χ₃-орбита; 12p/3 = 4p). -/
lemma chi3pC_sum_range_three (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) (m : ℕ) :
    (∑ j ∈ Finset.range 3, K3pIdentity.chi3pC p (m + j * (4 * p))) = 0 := by
  have hdecomp : ∀ j : ℕ, K3pIdentity.chi3pC p (m + j * (4 * p)) =
      chi4C ((m : ℕ) : ZMod 4) * OctalSpike.chiP p ((m : ℕ) : ZMod p) *
        OctalSpike.chiP 3 (((m + j * (4 * p) : ℕ)) : ZMod 3) := by
    intro j
    rw [chi3pC_eq_factors]
    have h4 : (((m + j * (4 * p) : ℕ)) : ZMod 4) = ((m : ℕ) : ZMod 4) := by
      rw [Nat.cast_add]
      have hz : ((j * (4 * p) : ℕ) : ZMod 4) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact ⟨j * p, by ring⟩
      rw [hz, add_zero]
    have hp : (((m + j * (4 * p) : ℕ)) : ZMod p) = ((m : ℕ) : ZMod p) := by
      rw [Nat.cast_add]
      have hz : ((j * (4 * p) : ℕ) : ZMod p) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact ⟨j * 4, by ring⟩
      rw [hz, add_zero]
    rw [h4, hp]
    ring
  have hc : ((4 * p : ℕ) : ZMod 3) ≠ 0 := by
    intro hd
    rw [ZMod.natCast_eq_zero_iff] at hd
    rcases (show Nat.Prime 3 by norm_num).dvd_mul.mp hd with h4d | hpd
    · exact (by norm_num : ¬ (3 : ℕ) ∣ 4) h4d
    · exact hp3' ((Nat.Prime.dvd_iff_eq (Fact.out : p.Prime) (by norm_num : (3 : ℕ) ≠ 1)).mp hpd)
  have hsum0 : (∑ j ∈ Finset.range 3,
      OctalSpike.chiP 3 (((m + j * (4 * p) : ℕ)) : ZMod 3)) = 0 := by
    rw [show (∑ j ∈ Finset.range 3, OctalSpike.chiP 3 (((m + j * (4 * p) : ℕ)) : ZMod 3)) =
        ∑ j ∈ Finset.range 3, OctalSpike.chiP 3 (((m : ℕ) : ZMod 3) + (j : ZMod 3) * ((4 * p : ℕ) : ZMod 3)) by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      push_cast
      ring]
    exact sum_range_chiP_three_shift _ _ hc
  calc (∑ j ∈ Finset.range 3, K3pIdentity.chi3pC p (m + j * (4 * p)))
      = ∑ j ∈ Finset.range 3, (chi4C ((m : ℕ) : ZMod 4) * OctalSpike.chiP p ((m : ℕ) : ZMod p) *
          OctalSpike.chiP 3 (((m + j * (4 * p) : ℕ)) : ZMod 3)) :=
        Finset.sum_congr rfl (fun j _ => hdecomp j)
    _ = (chi4C ((m : ℕ) : ZMod 4) * OctalSpike.chiP p ((m : ℕ) : ZMod p)) *
          (∑ j ∈ Finset.range 3, OctalSpike.chiP 3 (((m + j * (4 * p) : ℕ)) : ZMod 3)) := by
        rw [Finset.mul_sum]
    _ = (chi4C ((m : ℕ) : ZMod 4) * OctalSpike.chiP p ((m : ℕ) : ZMod p)) * 0 := by
        rw [hsum0]
    _ = 0 := by ring

/-- Σ_{j<p} chi3pC(m + j·12) = 0 (χ_p-орбита). -/
lemma chi3pC_sum_range_p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) (m : ℕ) :
    (∑ j ∈ Finset.range p, K3pIdentity.chi3pC p (m + j * 12)) = 0 := by
  have hp2 : p ≠ 2 := K3pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)
  have hdecomp : ∀ j : ℕ, K3pIdentity.chi3pC p (m + j * 12) =
      chi4C ((m : ℕ) : ZMod 4) * OctalSpike.chiP 3 ((m : ℕ) : ZMod 3) *
        OctalSpike.chiP p (((m + j * 12 : ℕ)) : ZMod p) := by
    intro j
    rw [chi3pC_eq_factors]
    have h4 : (((m + j * 12 : ℕ)) : ZMod 4) = ((m : ℕ) : ZMod 4) := by
      rw [Nat.cast_add]
      have hz : ((j * 12 : ℕ) : ZMod 4) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact ⟨j * 3, by ring⟩
      rw [hz, add_zero]
    have h3 : (((m + j * 12 : ℕ)) : ZMod 3) = ((m : ℕ) : ZMod 3) := by
      rw [Nat.cast_add]
      have hz : ((j * 12 : ℕ) : ZMod 3) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact ⟨j * 4, by ring⟩
      rw [hz, add_zero]
    rw [h4, h3]
  have hc : ((12 : ℕ) : ZMod p) ≠ 0 := by
    intro hd
    rw [ZMod.natCast_eq_zero_iff] at hd
    have hd' : p ∣ 4 * 3 := by simpa [show (4 * 3 : ℕ) = 12 by norm_num] using hd
    rcases (Fact.out : p.Prime).dvd_mul.mp hd' with h4d | h3d
    · have h2d : p ∣ 2 := (Fact.out : p.Prime).dvd_of_dvd_pow (m := 2) (n := 2) (by
        simpa [show (2 ^ 2 : ℕ) = 4 by norm_num] using h4d)
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2d
      have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
      exact hp2 (le_antisymm hle hge)
    · have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) h3d
      have hge : 3 ≤ p := K3pGround.p_ge_three_of_mod_four (Fact.out : p % 4 = 3)
      exact hp3' (le_antisymm hle hge)
  have hsum0 : (∑ j ∈ Finset.range p, OctalSpike.chiP p (((m + j * 12 : ℕ)) : ZMod p)) = 0 := by
    rw [show (∑ j ∈ Finset.range p, OctalSpike.chiP p (((m + j * 12 : ℕ)) : ZMod p)) =
        ∑ j ∈ Finset.range p, OctalSpike.chiP p (((m : ℕ) : ZMod p) + (j : ZMod p) * ((12 : ℕ) : ZMod p)) by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      push_cast
      ring]
    exact sum_range_chiP_p_shift p (Fact.out : p % 4 = 3) _ _ hc
  calc (∑ j ∈ Finset.range p, K3pIdentity.chi3pC p (m + j * 12))
      = ∑ j ∈ Finset.range p, (chi4C ((m : ℕ) : ZMod 4) * OctalSpike.chiP 3 ((m : ℕ) : ZMod 3) *
          OctalSpike.chiP p (((m + j * 12 : ℕ)) : ZMod p)) :=
        Finset.sum_congr rfl (fun j _ => hdecomp j)
    _ = (chi4C ((m : ℕ) : ZMod 4) * OctalSpike.chiP 3 ((m : ℕ) : ZMod 3)) *
          (∑ j ∈ Finset.range p, OctalSpike.chiP p (((m + j * 12 : ℕ)) : ZMod p)) := by
        rw [Finset.mul_sum]
    _ = (chi4C ((m : ℕ) : ZMod 4) * OctalSpike.chiP 3 ((m : ℕ) : ZMod 3)) * 0 := by
        rw [hsum0]
    _ = 0 := by ring

-- =====================================================================
-- §2. ИНВЕРСИЯ: unit-случай (GlueM) + не-unit (2|n — сдвиг 6p,
--     3|n — орбита 4p, p|n — орбита 12)
-- =====================================================================

/-- **Не-unit инверсия**: Σ_a χ(a)·ζ_{12p}^{(a·n).val} = 0 = χ(n)·τ при ¬IsUnit n. -/
theorem chi3pM_inversion_nonunit (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) {n : ZMod (12 * p)} (hn : ¬ IsUnit n) :
    (∑ a : ZMod (12 * p), chi3pM p hp3' a * GlueM.zeta (12 * p) ^ (a * n).val) = 0 := by
  have hncop : ¬ Nat.Coprime n.val (12 * p) := fun hc =>
    hn (by
      rw [← ZMod.natCast_zmod_val n]
      exact (ZMod.isUnit_iff_coprime n.val (12 * p)).mpr hc)
  have hdisj : 2 ∣ n.val ∨ 3 ∣ n.val ∨ p ∣ n.val := by
    by_contra hcon
    push Not at hcon
    apply hncop
    have h2 : Nat.Coprime n.val 2 :=
      ((Nat.Prime.coprime_iff_not_dvd (p := 2) (n := n.val) (by norm_num)).mpr hcon.1).symm
    have h3 : Nat.Coprime n.val 3 :=
      ((Nat.Prime.coprime_iff_not_dvd (p := 3) (n := n.val) (by norm_num)).mpr hcon.2.1).symm
    have hp : Nat.Coprime n.val p :=
      ((Nat.Prime.coprime_iff_not_dvd (p := p) (n := n.val) (Fact.out : p.Prime)).mpr
        hcon.2.2).symm
    have h4 : Nat.Coprime n.val 4 := by
      have hh := h2.pow_right 2
      simpa using hh
    have h12 : Nat.Coprime n.val 12 := (Nat.coprime_mul_iff_right).mpr ⟨h4, h3⟩
    exact (Nat.coprime_mul_iff_right).mpr ⟨h12, hp⟩
  rcases hdisj with h2dvd | h3dvd | hpdvd
  · -- 2 | n.val: сдвиг на 6p флипует χ (χ₄(x+2) = −χ₄(x)) и не меняет ζ
    obtain ⟨s, hs⟩ := h2dvd
    set F : ZMod (12 * p) → ℂ := fun a =>
      chi3pM p hp3' a * GlueM.zeta (12 * p) ^ (a * n).val with hF
    have hper : ∀ a : ZMod (12 * p),
        (a + ((6 * p : ℕ) : ZMod (12 * p))) * n = a * n := by
      intro a
      rw [add_mul]
      have hzero : (((6 * p : ℕ)) : ZMod (12 * p)) * n = 0 := by
        rw [← ZMod.natCast_zmod_val n, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hs]
        exact ⟨s, by ring⟩
      rw [hzero, add_zero]
    have hchi : ∀ a : ZMod (12 * p),
        chi3pM p hp3' (a + ((6 * p : ℕ) : ZMod (12 * p))) = -chi3pM p hp3' a := by
      intro a
      have ha : a = ((a.val : ℕ) : ZMod (12 * p)) := (ZMod.natCast_zmod_val a).symm
      conv_lhs => rw [ha]
      conv_rhs => rw [ha]
      rw [show (((a.val : ℕ) : ZMod (12 * p)) + ((6 * p : ℕ) : ZMod (12 * p))) =
          ((a.val + 6 * p : ℕ) : ZMod (12 * p)) by rw [Nat.cast_add]]
      rw [← chi3pC_eq_chi3pM p hp3' (a.val + 6 * p), ← chi3pC_eq_chi3pM p hp3' a.val]
      exact chi3pC_add_six_p p (Fact.out : p % 4 = 3) a.val
    have hstep : (∑ a : ZMod (12 * p), F a) =
        ∑ a : ZMod (12 * p), F (a + ((6 * p : ℕ) : ZMod (12 * p))) := by
      simpa using (Equiv.sum_comp (Equiv.addRight (((6 * p : ℕ)) : ZMod (12 * p))) F).symm
    have hneg : (∑ a : ZMod (12 * p), F (a + ((6 * p : ℕ) : ZMod (12 * p)))) =
        -(∑ a : ZMod (12 * p), F a) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a _
      dsimp [F]
      rw [hchi a, hper a]
      ring
    have hSS : (∑ a : ZMod (12 * p), F a) = -(∑ a : ZMod (12 * p), F a) := hstep.trans hneg
    have h2' : (∑ a : ZMod (12 * p), F a) + (∑ a : ZMod (12 * p), F a) = 0 := by
      nth_rewrite 2 [hSS]
      ring
    exact (add_self_eq_zero).mp h2'
  · -- 3 | n.val: орбита {a, a + 4p, a + 8p}, Σχ₃ по орбите = 0
    obtain ⟨s, hs⟩ := h3dvd
    set F : ZMod (12 * p) → ℂ := fun a =>
      chi3pM p hp3' a * GlueM.zeta (12 * p) ^ (a * n).val with hF
    have hshift : ∀ (j : ℕ) (a : ZMod (12 * p)),
        (a + ((j * (4 * p) : ℕ) : ZMod (12 * p))) * n = a * n := by
      intro j a
      rw [add_mul]
      have hzero : (((j * (4 * p) : ℕ)) : ZMod (12 * p)) * n = 0 := by
        rw [← ZMod.natCast_zmod_val n, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hs]
        exact ⟨j * s, by ring⟩
      rw [hzero, add_zero]
    have hchi : ∀ (j : ℕ) (a : ZMod (12 * p)),
        chi3pM p hp3' (a + ((j * (4 * p) : ℕ) : ZMod (12 * p))) =
          K3pIdentity.chi3pC p (a.val + j * (4 * p)) := by
      intro j a
      conv_lhs => rw [← ZMod.natCast_zmod_val a]
      rw [show (((a.val : ℕ) : ZMod (12 * p)) + ((j * (4 * p) : ℕ) : ZMod (12 * p))) =
          ((a.val + j * (4 * p) : ℕ) : ZMod (12 * p)) by rw [Nat.cast_add]]
      exact (chi3pC_eq_chi3pM p hp3' (a.val + j * (4 * p))).symm
    have hinner : ∀ a : ZMod (12 * p),
        (∑ j ∈ Finset.range 3, F (a + ((j * (4 * p) : ℕ) : ZMod (12 * p)))) = 0 := by
      intro a
      have hzeta : ∀ j ∈ Finset.range 3,
          GlueM.zeta (12 * p) ^ ((a + ((j * (4 * p) : ℕ) : ZMod (12 * p))) * n).val =
            GlueM.zeta (12 * p) ^ (a * n).val := by
        intro j _
        rw [hshift j a]
      calc ∑ j ∈ Finset.range 3, F (a + ((j * (4 * p) : ℕ) : ZMod (12 * p)))
          = ∑ j ∈ Finset.range 3, K3pIdentity.chi3pC p (a.val + j * (4 * p)) *
              GlueM.zeta (12 * p) ^ (a * n).val := by
            apply Finset.sum_congr rfl
            intro j hj
            dsimp [F]
            rw [hchi j a, hzeta j hj]
        _ = (∑ j ∈ Finset.range 3, K3pIdentity.chi3pC p (a.val + j * (4 * p))) *
              GlueM.zeta (12 * p) ^ (a * n).val := by
            rw [Finset.sum_mul]
        _ = 0 := by rw [chi3pC_sum_range_three p hp3' a.val, zero_mul]
    have hS : ∀ j : ℕ,
        (∑ a : ZMod (12 * p), F (a + ((j * (4 * p) : ℕ) : ZMod (12 * p)))) =
          ∑ a : ZMod (12 * p), F a := by
      intro j
      exact Equiv.sum_comp (Equiv.addRight (((j * (4 * p) : ℕ)) : ZMod (12 * p))) F
    have hT1 : (∑ a : ZMod (12 * p),
        ∑ j ∈ Finset.range 3, F (a + ((j * (4 * p) : ℕ) : ZMod (12 * p)))) = 0 :=
      Finset.sum_eq_zero (fun a _ => hinner a)
    have hT2 : (∑ j ∈ Finset.range 3,
        ∑ a : ZMod (12 * p), F (a + ((j * (4 * p) : ℕ) : ZMod (12 * p)))) = 0 := by
      rw [← Finset.sum_comm]
      exact hT1
    have hsum3 : (∑ j ∈ Finset.range 3,
        ∑ a : ZMod (12 * p), F (a + ((j * (4 * p) : ℕ) : ZMod (12 * p)))) =
          3 * (∑ a : ZMod (12 * p), F a) := by
      have h1 : (∑ j ∈ Finset.range 3,
          ∑ a : ZMod (12 * p), F (a + ((j * (4 * p) : ℕ) : ZMod (12 * p)))) =
            ∑ j ∈ Finset.range 3, (∑ a : ZMod (12 * p), F a) :=
        Finset.sum_congr rfl (fun j _ => hS j)
      rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_num
    rw [hsum3] at hT2
    exact (mul_eq_zero.mp hT2).resolve_left (by norm_num)
  · -- p | n.val: орбита {a + j·12 : j < p}, Σχ_p по орбите = 0
    obtain ⟨s, hs⟩ := hpdvd
    set F : ZMod (12 * p) → ℂ := fun a =>
      chi3pM p hp3' a * GlueM.zeta (12 * p) ^ (a * n).val with hF
    have hshift : ∀ (j : ℕ) (a : ZMod (12 * p)),
        (a + ((j * 12 : ℕ) : ZMod (12 * p))) * n = a * n := by
      intro j a
      rw [add_mul]
      have hzero : (((j * 12 : ℕ)) : ZMod (12 * p)) * n = 0 := by
        rw [← ZMod.natCast_zmod_val n, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hs]
        exact ⟨j * s, by ring⟩
      rw [hzero, add_zero]
    have hchi : ∀ (j : ℕ) (a : ZMod (12 * p)),
        chi3pM p hp3' (a + ((j * 12 : ℕ) : ZMod (12 * p))) =
          K3pIdentity.chi3pC p (a.val + j * 12) := by
      intro j a
      conv_lhs => rw [← ZMod.natCast_zmod_val a]
      rw [show (((a.val : ℕ) : ZMod (12 * p)) + ((j * 12 : ℕ) : ZMod (12 * p))) =
          ((a.val + j * 12 : ℕ) : ZMod (12 * p)) by rw [Nat.cast_add]]
      exact (chi3pC_eq_chi3pM p hp3' (a.val + j * 12)).symm
    have hinner : ∀ a : ZMod (12 * p),
        (∑ j ∈ Finset.range p, F (a + ((j * 12 : ℕ) : ZMod (12 * p)))) = 0 := by
      intro a
      have hzeta : ∀ j ∈ Finset.range p,
          GlueM.zeta (12 * p) ^ ((a + ((j * 12 : ℕ) : ZMod (12 * p))) * n).val =
            GlueM.zeta (12 * p) ^ (a * n).val := by
        intro j _
        rw [hshift j a]
      calc ∑ j ∈ Finset.range p, F (a + ((j * 12 : ℕ) : ZMod (12 * p)))
          = ∑ j ∈ Finset.range p, K3pIdentity.chi3pC p (a.val + j * 12) *
              GlueM.zeta (12 * p) ^ (a * n).val := by
            apply Finset.sum_congr rfl
            intro j hj
            dsimp [F]
            rw [hchi j a, hzeta j hj]
        _ = (∑ j ∈ Finset.range p, K3pIdentity.chi3pC p (a.val + j * 12)) *
              GlueM.zeta (12 * p) ^ (a * n).val := by
            rw [Finset.sum_mul]
        _ = 0 := by rw [chi3pC_sum_range_p p hp3' a.val, zero_mul]
    have hS : ∀ j : ℕ,
        (∑ a : ZMod (12 * p), F (a + ((j * 12 : ℕ) : ZMod (12 * p)))) =
          ∑ a : ZMod (12 * p), F a := by
      intro j
      exact Equiv.sum_comp (Equiv.addRight (((j * 12 : ℕ)) : ZMod (12 * p))) F
    have hT1 : (∑ a : ZMod (12 * p),
        ∑ j ∈ Finset.range p, F (a + ((j * 12 : ℕ) : ZMod (12 * p)))) = 0 :=
      Finset.sum_eq_zero (fun a _ => hinner a)
    have hT2 : (∑ j ∈ Finset.range p,
        ∑ a : ZMod (12 * p), F (a + ((j * 12 : ℕ) : ZMod (12 * p)))) = 0 := by
      rw [← Finset.sum_comm]
      exact hT1
    have hsumP : (∑ j ∈ Finset.range p,
        ∑ a : ZMod (12 * p), F (a + ((j * 12 : ℕ) : ZMod (12 * p)))) =
          (p : ℂ) * (∑ a : ZMod (12 * p), F a) := by
      have h1 : (∑ j ∈ Finset.range p,
          ∑ a : ZMod (12 * p), F (a + ((j * 12 : ℕ) : ZMod (12 * p)))) =
            ∑ j ∈ Finset.range p, (∑ a : ZMod (12 * p), F a) :=
        Finset.sum_congr rfl (fun j _ => hS j)
      rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsumP] at hT2
    exact (mul_eq_zero.mp hT2).resolve_left (by
      exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0)

/-- **ПОЛНАЯ ИНВЕРСИЯ для χ_{−12p}** (все n): Σ_a χ(a)·ζ^{a·n} = χ(n)·τ. -/
theorem chi3pM_inversion (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3)
    (n : ZMod (12 * p)) :
    (∑ a : ZMod (12 * p), chi3pM p hp3' a * GlueM.zeta (12 * p) ^ (a * n).val) =
      chi3pM p hp3' n * GlueM.gaussTau (12 * p) (chi3pM p hp3') := by
  by_cases hn : IsUnit n
  · exact GlueM.chi_sum_fourier_eq_of_isUnit (12 * p) (chi3pM_sq_one p hp3') hn
  · rw [chi3pM_inversion_nonunit p hp3' hn, MulChar.map_nonunit _ hn, zero_mul]

-- =====================================================================
-- §3. τ(χ_{−12p}) = i·√(12p): двухшаговый CRT (4,3) и (12,p) + mulShift
-- =====================================================================

/-- ζ₄ = e^{2πi/4} = i. -/
private lemma zeta4_eq : GlueM.zeta 4 = Complex.I := by
  have harg : ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) / (((4 : ℕ) : ℂ)) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold GlueM.zeta
  rw [harg]
  rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- Явная арифметика: ζ₄ + (−ζ₄³) = 2i = τ(χ₄). -/
private lemma tau4_arith :
    GlueM.zeta 4 + -(GlueM.zeta 4 ^ 3) = Complex.I * ((Real.sqrt 4 : ℝ) : ℂ) := by
  have hcube : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    rw [show (Complex.I : ℂ) ^ 3 = Complex.I * Complex.I * Complex.I by ring]
    rw [Complex.I_mul_I]
    ring
  have h4 : ((Real.sqrt 4 : ℝ) : ℂ) = 2 := by
    have h : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h]
    norm_num
  calc GlueM.zeta 4 + -(GlueM.zeta 4 ^ 3) = Complex.I + -(Complex.I ^ 3) := by rw [zeta4_eq]
    _ = Complex.I * ((Real.sqrt 4 : ℝ) : ℂ) := by rw [hcube, h4]; ring

/-- **τ(χ₄) = 2i = i·√4** — прямое вычисление по 4 членам. -/
theorem tau_chi4 : gaussSum chi4C (ZMod.stdAddChar (N := 4)) =
    Complex.I * ((Real.sqrt 4 : ℝ) : ℂ) := by
  rw [← GlueM.gaussTauM_eq_gaussSum]
  unfold GlueM.gaussTau
  rw [← GlueM.sum_range_eq_sum_zmod 4 (fun a : ZMod 4 => chi4C a * GlueM.zeta 4 ^ a.val)]
  have hval : (∑ i ∈ Finset.range 4,
        chi4C ((i : ℕ) : ZMod 4) * GlueM.zeta 4 ^ (((i : ℕ) : ZMod 4)).val) =
      ∑ i ∈ Finset.range 4, chi4C ((i : ℕ) : ZMod 4) * GlueM.zeta 4 ^ i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
  rw [hval]
  have h0 : chi4C ((0 : ℕ) : ZMod 4) = 0 := by
    have hh : ZMod.χ₄ ((0 : ℕ) : ZMod 4) = 0 := by decide
    show ((ZMod.χ₄ ((0 : ℕ) : ZMod 4) : ℤ) : ℂ) = 0
    rw [hh]
    norm_num
  have h1 : chi4C ((1 : ℕ) : ZMod 4) = 1 := by
    have hh : ZMod.χ₄ ((1 : ℕ) : ZMod 4) = 1 := by decide
    show ((ZMod.χ₄ ((1 : ℕ) : ZMod 4) : ℤ) : ℂ) = 1
    rw [hh]
    norm_num
  have h2 : chi4C ((2 : ℕ) : ZMod 4) = 0 := by
    have hh : ZMod.χ₄ ((2 : ℕ) : ZMod 4) = 0 := by decide
    show ((ZMod.χ₄ ((2 : ℕ) : ZMod 4) : ℤ) : ℂ) = 0
    rw [hh]
    norm_num
  have h3 : chi4C ((3 : ℕ) : ZMod 4) = -1 := by
    have hh : ZMod.χ₄ ((3 : ℕ) : ZMod 4) = -1 := by decide
    show ((ZMod.χ₄ ((3 : ℕ) : ZMod 4) : ℤ) : ℂ) = -1
    rw [hh]
    norm_num
  have hexp : (∑ i ∈ Finset.range 4, chi4C ((i : ℕ) : ZMod 4) * GlueM.zeta 4 ^ i) =
      chi4C ((0 : ℕ) : ZMod 4) * GlueM.zeta 4 ^ (0 : ℕ) +
      chi4C ((1 : ℕ) : ZMod 4) * GlueM.zeta 4 ^ (1 : ℕ) +
      chi4C ((2 : ℕ) : ZMod 4) * GlueM.zeta 4 ^ (2 : ℕ) +
      chi4C ((3 : ℕ) : ZMod 4) * GlueM.zeta 4 ^ (3 : ℕ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hexp, h0, h1, h2, h3]
  simp only [zero_mul, one_mul, neg_mul, zero_add, add_zero, pow_one]
  simpa using tau4_arith

/-- τ(χ_p) = i·√p (p ≡ 3 mod 4) — проектный знаковый результат. -/
theorem tau_chiP (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    gaussSum (OctalSpike.chiP p) (ZMod.stdAddChar (N := p)) =
      Complex.I * ((Real.sqrt p : ℝ) : ℂ) := by
  rw [← OctalSpike.tau_eq_gaussSum p]
  exact GaussSignTheta2.signGoal_threeModFour p hp3

/-- τ(χ₃) = i·√3 (частный случай; «слой тройки»). -/
theorem tau_chiP_three :
    gaussSum (OctalSpike.chiP 3) (ZMod.stdAddChar (N := 3)) =
      Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) :=
  tau_chiP 3 (by norm_num)

/-- Значение ψ₁₂(7). -/
lemma stdAddChar_seven_12 :
    (ZMod.stdAddChar (N := 12)) ((7 : ℕ) : ZMod 12) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 7 / 12) := by
  rw [show ((7 : ℕ) : ZMod 12) = ((7 : ℤ) : ZMod 12) by simp,
    ZMod.stdAddChar_coe (N := 12) (j := 7)]
  norm_num

/-- **ψ₄ ⊗ ψ₃ = ψ₁₂·сдвиг(7)**: 1/4 + 1/3 = 7/12. -/
theorem psiCRT43_eq_mulShift :
    psiCRT43 = (ZMod.stdAddChar (N := 12)).mulShift ((7 : ℕ) : ZMod 12) := by
  apply OctalSpike.addChar_ext_one
  rw [AddChar.mulShift_apply, mul_one]
  show (ZMod.stdAddChar (N := 4)) (OctalSpike.crtFst coprime_four_three (1 : ZMod 12)) *
      (ZMod.stdAddChar (N := 3)) (OctalSpike.crtSnd coprime_four_three (1 : ZMod 12)) =
    (ZMod.stdAddChar (N := 12)) ((7 : ℕ) : ZMod 12)
  rw [show (OctalSpike.crtFst coprime_four_three) (1 : ZMod 12) = (1 : ZMod 4) from map_one _,
    show (OctalSpike.crtSnd coprime_four_three) (1 : ZMod 12) = (1 : ZMod 3) from map_one _,
    OctalSpike.stdAddChar_one 4, OctalSpike.stdAddChar_one 3, stdAddChar_seven_12,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- CRT-мультипликативность τ для chi12C: τ(χ₄⊗χ₃) = τ(χ₄)·τ(χ₃). -/
lemma gaussSum_chi12C_psiCRT43 :
    gaussSum chi12C psiCRT43 = gaussSum chi4C (ZMod.stdAddChar (N := 4)) *
      gaussSum (OctalSpike.chiP 3) (ZMod.stdAddChar (N := 3)) := by
  have h := OctalSpike.gaussSum_crt coprime_four_three chi4C (OctalSpike.chiP 3)
    (ZMod.stdAddChar (N := 4)) (ZMod.stdAddChar (N := 3))
  simpa only [chi12C_def, psiCRT43_def] using h

/-- **τ(χ_{−12}) = √12** (два шага: CRT(4,3) + mulShift(7), перекрёстный
множитель χ_{−12}(7) = −1). -/
theorem tau_chi12C : gaussSum chi12C (ZMod.stdAddChar (N := 12)) =
    ((Real.sqrt 12 : ℝ) : ℂ) := by
  have hcrt := gaussSum_chi12C_psiCRT43
  rw [tau_chi4, tau_chiP_three] at hcrt
  let u : (ZMod 12)ˣ := ZMod.unitOfCoprime 7 (by decide : Nat.Coprime 7 12)
  have hu : (u : ZMod 12) = ((7 : ℕ) : ZMod 12) := ZMod.coe_unitOfCoprime 7 _
  have hψu : psiCRT43 = (ZMod.stdAddChar (N := 12)).mulShift (u : ZMod 12) := by
    rw [psiCRT43_eq_mulShift, hu]
  have hmul := gaussSum_mulShift_eq chi12C (ZMod.stdAddChar (N := 12)) u
  rw [← hψu, hcrt] at hmul
  have hquad : chi12C⁻¹ = chi12C := MulChar.IsQuadratic.inv chi12C_isQuadratic
  have hval : chi12C (u : ZMod 12) = -1 := by
    rw [hu]
    exact chi12C_seven
  rw [hquad, hval] at hmul
  have hprod : Complex.I * ((Real.sqrt 4 : ℝ) : ℂ) * (Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) =
      -(((Real.sqrt 12 : ℝ)) : ℂ) := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
      rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
    calc Complex.I * ((Real.sqrt 4 : ℝ) : ℂ) * (Complex.I * ((Real.sqrt 3 : ℝ) : ℂ))
        = ((Real.sqrt 4 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * (Complex.I * Complex.I) := by ring
      _ = -(((Real.sqrt 4 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)) := by
            rw [Complex.I_mul_I]
            ring
      _ = -(((Real.sqrt 12 : ℝ)) : ℂ) := by
            rw [← Complex.ofReal_mul, h4, ← h12]
  rw [hprod] at hmul
  have h' : (-1 : ℂ) * gaussSum chi12C (ZMod.stdAddChar (N := 12)) =
      -(((Real.sqrt 12 : ℝ)) : ℂ) := hmul.symm
  rw [neg_one_mul] at h'
  exact neg_inj.mp h'

/-- Значение ψ_{12p}(p+12). -/
lemma stdAddChar_p_add_12 (p : ℕ) [NeZero (12 * p)] :
    (ZMod.stdAddChar (N := 12 * p)) (((p + 12 : ℕ)) : ZMod (12 * p)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((p : ℂ) + 12) / ((12 * p : ℕ) : ℂ)) := by
  rw [show (((p + 12 : ℕ)) : ZMod (12 * p)) = ((((p + 12 : ℕ) : ℤ)) : ZMod (12 * p)) by simp,
    ZMod.stdAddChar_coe (N := 12 * p) (j := (((p + 12 : ℕ) : ℤ)))]
  congr 1
  push_cast
  ring

/-- **ψ₁₂ ⊗ ψ_p = ψ_{12p}·сдвиг(p+12)**: 1/12 + 1/p = (p+12)/(12p). -/
theorem psiCRT12p_eq_mulShift (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    psiCRT12p p hp3' =
      (ZMod.stdAddChar (N := 12 * p)).mulShift (((p + 12 : ℕ)) : ZMod (12 * p)) := by
  apply OctalSpike.addChar_ext_one
  rw [AddChar.mulShift_apply, mul_one]
  show (ZMod.stdAddChar (N := 12))
        (OctalSpike.crtFst (coprime_twelve_mul (Fact.out : p % 4 = 3) hp3') (1 : ZMod (12 * p))) *
      (ZMod.stdAddChar (N := p))
        (OctalSpike.crtSnd (coprime_twelve_mul (Fact.out : p % 4 = 3) hp3') (1 : ZMod (12 * p))) =
    (ZMod.stdAddChar (N := 12 * p)) (((p + 12 : ℕ)) : ZMod (12 * p))
  rw [show (OctalSpike.crtFst (coprime_twelve_mul (Fact.out : p % 4 = 3) hp3'))
        (1 : ZMod (12 * p)) = (1 : ZMod 12) from map_one _,
    show (OctalSpike.crtSnd (coprime_twelve_mul (Fact.out : p % 4 = 3) hp3'))
        (1 : ZMod (12 * p)) = (1 : ZMod p) from map_one _,
    OctalSpike.stdAddChar_one 12, OctalSpike.stdAddChar_one p,
    stdAddChar_p_add_12 p, ← Complex.exp_add]
  congr 1
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp [hp0]

/-- CRT-мультипликативность τ для chi3pM: τ(chi12C⊗χ_p) = τ(chi12C)·τ(χ_p). -/
lemma gaussSum_chi3pM_psiCRT12p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) :
    gaussSum (chi3pM p hp3') (psiCRT12p p hp3') =
      gaussSum chi12C (ZMod.stdAddChar (N := 12)) *
        gaussSum (OctalSpike.chiP p) (ZMod.stdAddChar (N := p)) := by
  have h := OctalSpike.gaussSum_crt (coprime_twelve_mul (Fact.out : p % 4 = 3) hp3')
    chi12C (OctalSpike.chiP p) (ZMod.stdAddChar (N := 12)) (ZMod.stdAddChar (N := p))
  simpa only [chi3pM_def, psiCRT12p] using h

/-- (3/p)·(p/3) = −1 (p ≡ 3 mod 4, p ≠ 3). -/
private lemma legendre_three_cross (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (hp3' : p ≠ 3) :
    legendreSym 3 p * legendreSym p 3 = -1 := by
  have hqr : legendreSym 3 p = -legendreSym p 3 :=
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

/-- **Перекрёстный множитель** χ_{−12p}(p + 12) = 1. -/
lemma chi3p_shift_cross (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    K3pGround.chi3p p ((p + 12 : ℕ) : ℤ) = 1 := by
  have hp2 : p ≠ 2 := K3pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)
  have hbc := legendre_three_cross p (Fact.out : p % 4 = 3) hp3'
  have h4 : ZMod.χ₄ ((p + 12 : ℕ) : ℤ) = -1 := by
    rw [show (((p + 12 : ℕ) : ℤ) : ZMod 4) = ((p + 12 : ℕ) : ZMod 4) by push_cast; rfl]
    apply ZMod.χ₄_nat_three_mod_four
    have hp4 := (Fact.out : p % 4 = 3)
    omega
  have h3 : legendreSym 3 ((p + 12 : ℕ) : ℤ) = legendreSym 3 p := by
    have h := legendreSym_add_of_dvd (r := 3) (p : ℤ) (12 : ℤ) (by norm_num)
    rw [show (((p + 12 : ℕ)) : ℤ) = (p : ℤ) + 12 by push_cast; ring]
    exact h
  have hp12 : legendreSym p ((p + 12 : ℕ) : ℤ) = legendreSym p 12 := by
    have h := legendreSym_add_of_dvd (r := p) (12 : ℤ) (p : ℤ) (dvd_refl (p : ℤ))
    rw [show (((p + 12 : ℕ)) : ℤ) = (12 : ℤ) + p by push_cast; ring]
    exact h
  unfold K3pGround.chi3p
  rw [h4, h3, hp12]
  have hexp : legendreSym p (12 : ℤ) = legendreSym p 4 * legendreSym p 3 := by
    rw [show (12 : ℤ) = 4 * 3 by norm_num, legendreSym.mul]
  have h4p : legendreSym p (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    exact legendreSym.sq_one' (p := p) (a := 2) (by
      intro h
      have hd : (p : ℤ) ∣ (2 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h
      have hd' : p ∣ 2 := Int.natCast_dvd_natCast.mp hd
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd'
      have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
      exact hp2 (le_antisymm hle hge))
  rw [hexp, h4p]
  calc (-1) * legendreSym 3 p * (1 * legendreSym p 3)
      = -(legendreSym 3 p * legendreSym p 3) := by ring
    _ = 1 := by rw [hbc]; ring

/-- **h_tau для 12p**: τ(χ_{−12p}) = i·√(12p) — без гипотез (CRT(12,p) + mulShift,
перекрёстный множитель = 1). -/
theorem gaussTauM_chi3p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    GlueM.gaussTau (12 * p) (chi3pM p hp3') =
      Complex.I * ((Real.sqrt (((12 * p : ℕ)) : ℝ)) : ℂ) := by
  rw [GlueM.gaussTauM_eq_gaussSum]
  have hcrt := gaussSum_chi3pM_psiCRT12p p hp3'
  rw [tau_chi12C, tau_chiP p (Fact.out : p % 4 = 3)] at hcrt
  let u : (ZMod (12 * p))ˣ :=
    ZMod.unitOfCoprime (p + 12) (by
      have h12p := coprime_twelve_mul (Fact.out : p % 4 = 3) hp3'
      have h1 : (p + 12).Coprime 12 :=
        ((Nat.coprime_add_self_right (m := 12) (n := p)).mpr h12p).symm
      have h2 : (p + 12).Coprime p := by
        have hh : (12 + p).Coprime p := (Nat.coprime_add_self_left (m := 12) (n := p)).mpr h12p
        simpa only [show 12 + p = p + 12 from Nat.add_comm 12 p] using hh
      exact (Nat.coprime_mul_iff_right).mpr ⟨h1, h2⟩)
  have hu : (u : ZMod (12 * p)) = (((p + 12 : ℕ)) : ZMod (12 * p)) :=
    ZMod.coe_unitOfCoprime (p + 12) _
  have hψu : psiCRT12p p hp3' = (ZMod.stdAddChar (N := 12 * p)).mulShift (u : ZMod (12 * p)) := by
    rw [psiCRT12p_eq_mulShift p hp3', hu]
  have hmul := gaussSum_mulShift_eq (chi3pM p hp3') (ZMod.stdAddChar (N := 12 * p)) u
  rw [← hψu, hcrt] at hmul
  have hquad : (chi3pM p hp3')⁻¹ = chi3pM p hp3' :=
    MulChar.IsQuadratic.inv (chi3pM_isQuadratic p hp3')
  have hval : chi3pM p hp3' (u : ZMod (12 * p)) = 1 := by
    rw [hu, ← chi3pC_eq_chi3pM p hp3' (p + 12)]
    unfold K3pIdentity.chi3pC
    rw [chi3p_shift_cross p hp3']
    norm_num
  rw [hquad, hval, one_mul] at hmul
  have hprod : ((Real.sqrt 12 : ℝ) : ℂ) * (Complex.I * ((Real.sqrt p : ℝ) : ℂ)) =
      Complex.I * ((Real.sqrt (((12 * p : ℕ)) : ℝ)) : ℂ) := by
    rw [show (((12 * p : ℕ)) : ℝ) = (12 : ℝ) * (p : ℝ) by push_cast; ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12), Complex.ofReal_mul]
    ring
  rw [hprod] at hmul
  exact hmul.symm

-- =====================================================================
-- §4. АНАЛИТИЧЕСКАЯ СБОРКА: формула Дирихле (каркас GlueM) + безусловность
-- =====================================================================

instance instNeZeroTwelveMul (p : ℕ) [Fact p.Prime] : NeZero (12 * p) :=
  ⟨Nat.mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero⟩

/-- def-цель: ряд Σ χ_{−12p}(k+1)/(k+1) сходится к l1DirichletValue (12p) χ_{−12p}. -/
def glueGoalK3p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) : Prop :=
  ∃ L1 : ℂ,
    HasSum (fun k : ℕ => GlueM.l1Term (12 * p) (chi3pM p hp3') k) L1
      (SummationFilter.conditional ℕ) ∧
    L1 = GlueM.l1DirichletValue (12 * p) (chi3pM p hp3')

/-- hL1: сходимость ряда Σ χ_{−12p}(k+1)/(k+1) (generic-M признак Дирихле). -/
theorem hL1_hasSum_chi3pM (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    ∃ L1 : ℂ, HasSum (fun k : ℕ => GlueM.l1Term (12 * p) (chi3pM p hp3') k) L1
      (SummationFilter.conditional ℕ) := by
  refine K5pFinal.hasSum_l1_general (12 * p) ?_ (chi3pM_nontrivial p hp3')
  have := Nat.Prime.two_le (Fact.out : p.Prime)
  omega

/-- **ФОРМУЛА ДИРИХЛЕ ДЛЯ χ_{−12p} (ряд-форма, БЕЗУСЛОВНО)** — замыкание
`glueGoalK3p`: ряд сходится к −π·S3/(12p·√(12p)). -/
theorem glueGoalK3p_closed (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    glueGoalK3p p hp3' := by
  obtain ⟨L1, hL1⟩ := hL1_hasSum_chi3pM p hp3'
  refine ⟨L1, hL1, ?_⟩
  have hM1 : 1 < 12 * p := by
    have := Nat.Prime.two_le (Fact.out : p.Prime)
    omega
  exact GlueM.glue_m_formula (12 * p) hM1 (chi3pM_neg_one p hp3') (chi3pM_sq_one p hp3')
    (fun a ha1 haM => K5pFinal.h_fourier_general (12 * p) ha1 haM)
    (chi3pM_inversion p hp3') (gaussTauM_chi3p p hp3') hL1

-- =====================================================================
-- §5. (G6) ζ-ФАКТОРИЗАЦИЯ: ζ_{K3p}(s) = ζ(s)·L(s, χ_{−12p}) при Re s > 1
-- =====================================================================

/-- **(G6) для K3p**: ζ_{K3p}(s) = ζ(s)·L(s, χ_{−12p}) при Re s > 1 — из ЗАКРЫТОГО
коэффициентного тождества `K3pIdentity.coeff_identity_K3p_proved` (generic-M
аналитический фактор-кирпич `K5pFinal.zeta_factor_general`). -/
theorem zeta_factor_K3p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta (K3P p) s =
        riemannZeta s * DirichletCharacter.LFunction (chi3pM p hp3') s := by
  intro s hs
  refine K5pFinal.zeta_factor_general (12 * p) (chi3pM p hp3') ?_ hs
  intro n hn
  rw [K3pIdentity.coeff_identity_K3p_proved p hp3' n hn]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [← chi3pC_eq_chi3pM p hp3' d]
  rfl

-- =====================================================================
-- §6. ГЕОМЕТРИЯ K3p: ℚ-базис (1, ω), N = a² + 3p·b²; единицы = ±1;
--     torsionOrder = 2; r1 = 0, r2 = 1; regulator = 1; discr = −12p
-- =====================================================================

section Geometry

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] [Fact (p ≠ 3)]

/-- ℚ-базис (1, ω) поля K3p (локализация ℤ-базиса 𝓞; p ≠ 3). -/
noncomputable def qB : Module.Basis (Fin 2) ℚ (K3P p) :=
  (K3pBasisClose.obasis (p := p)).localizationLocalization ℚ (nonZeroDivisors ℤ) (K3P p)

@[simp] lemma qB_zero : qB (p := p) 0 = (1 : K3P p) := by
  simpa [qB] using (K3pBasisClose.coe_obasis_zero (p := p))

@[simp] lemma qB_one : qB (p := p) 1 = omegaK3 p := by
  simpa [qB] using (K3pBasisClose.coe_obasis_one (p := p))

/-- координаты в ℚ-базисе (1, ω): z = u + v·ω ⟹ (u, v). -/
lemma qB_repr_coord {z : K3P p} {u v : ℚ}
    (hz : z = u • (1 : K3P p) + v • omegaK3 p) :
    qB.repr z 0 = u ∧ qB.repr z 1 = v := by
  let c : Fin 2 →₀ ℚ := Finsupp.single 0 u + Finsupp.single 1 v
  have hrepr : qB.repr z = c := by
    calc
      qB.repr z = qB.repr (u • (1 : K3P p) + v • omegaK3 p) := by rw [hz]
      _ = u • qB.repr (1 : K3P p) + v • qB.repr (omegaK3 p) := by
        rw [map_add, map_smul, map_smul]
      _ = u • Finsupp.single 0 (1 : ℚ) + v • Finsupp.single 1 (1 : ℚ) := by
        rw [show qB.repr (1 : K3P p) = Finsupp.single 0 (1 : ℚ) by
          rw [← qB_zero (p := p)]
          exact qB.repr_self 0]
        rw [show qB.repr (omegaK3 p) = Finsupp.single 1 (1 : ℚ) by
          rw [show omegaK3 p = qB 1 by exact (qB_one (p := p)).symm]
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
    algebraMap ℚ (K3P p) a + algebraMap ℚ (K3P p) b * omegaK3 p =
      a • (1 : K3P p) + b • omegaK3 p := by
  rw [Algebra.smul_def, Algebra.smul_def]
  simp

/-- ω² = −3p (рациональная форма). -/
lemma omegaK3_sq_map : omegaK3 p ^ 2 = -(algebraMap ℚ (K3P p) (3 * (p : ℚ))) := by
  calc omegaK3 p ^ 2 = algebraMap ℚ (K3P p) (-(3 * (p : ℚ))) := K3pGround.omegaK3_sq p
    _ = -(algebraMap ℚ (K3P p) (3 * (p : ℚ))) := map_neg _ _

/-- (u + v·ω)·ω = −3p·v + u·ω (координатное умножение на ω). -/
lemma mul_omega_coord (u v : ℚ) :
    (algebraMap ℚ (K3P p) u + algebraMap ℚ (K3P p) v * omegaK3 p) * omegaK3 p =
      algebraMap ℚ (K3P p) (-(3 * (p : ℚ) * v)) +
        algebraMap ℚ (K3P p) u * omegaK3 p := by
  calc
    (algebraMap ℚ (K3P p) u + algebraMap ℚ (K3P p) v * omegaK3 p) * omegaK3 p
        = algebraMap ℚ (K3P p) u * omegaK3 p +
            algebraMap ℚ (K3P p) v * (omegaK3 p ^ 2) := by ring
    _ = algebraMap ℚ (K3P p) u * omegaK3 p + algebraMap ℚ (K3P p) v *
        (-(algebraMap ℚ (K3P p) (3 * (p : ℚ)))) := by rw [omegaK3_sq_map]
    _ = algebraMap ℚ (K3P p) (-(3 * (p : ℚ) * v)) +
        algebraMap ℚ (K3P p) u * omegaK3 p := by
        have hm : algebraMap ℚ (K3P p) v * algebraMap ℚ (K3P p) (3 * (p : ℚ)) =
            algebraMap ℚ (K3P p) (3 * (p : ℚ) * v) := by
          rw [← map_mul]
          congr 1
          ring
        rw [mul_neg, hm, map_neg]
        ring

/-- Норма элемента x = a + b·ω: N(x) = a² + 3p·b². -/
lemma unit_norm_quad {x : (𝓞 (K3P p))ˣ} {a b : ℤ}
    (hab : (x : K3P p) = algebraMap ℚ (K3P p) (a : ℚ) +
      algebraMap ℚ (K3P p) (b : ℚ) * omegaK3 p) :
    Algebra.norm ℚ (x : K3P p) = (a : ℚ) ^ 2 + (3 * (p : ℚ)) * (b : ℚ) ^ 2 := by
  rw [Algebra.norm_eq_matrix_det qB]
  have hsmul : (x : K3P p) = (a : ℚ) • (1 : K3P p) + (b : ℚ) • omegaK3 p := by
    calc
      (x : K3P p) = algebraMap ℚ (K3P p) (a : ℚ) +
          algebraMap ℚ (K3P p) (b : ℚ) * omegaK3 p := hab
      _ = (a : ℚ) • (1 : K3P p) + (b : ℚ) • omegaK3 p :=
            alg_coord_smul (p := p) (a : ℚ) (b : ℚ)
  have hmul : (x : K3P p) * omegaK3 p =
      algebraMap ℚ (K3P p) (-(3 * (p : ℚ) * (b : ℚ))) +
        algebraMap ℚ (K3P p) (a : ℚ) * omegaK3 p := by
    rw [hab]
    exact mul_omega_coord (p := p) (a : ℚ) (b : ℚ)
  have hrx : qB.repr (x : K3P p) 0 = (a : ℚ) ∧ qB.repr (x : K3P p) 1 = (b : ℚ) :=
    qB_repr_coord hsmul
  have hrm : qB.repr ((x : K3P p) * omegaK3 p) 0 = -(3 * (p : ℚ) * (b : ℚ)) ∧
      qB.repr ((x : K3P p) * omegaK3 p) 1 = (a : ℚ) := by
    have hsm : (x : K3P p) * omegaK3 p =
        (-(3 * (p : ℚ) * (b : ℚ))) • (1 : K3P p) + (a : ℚ) • omegaK3 p :=
      hmul.trans (alg_coord_smul (p := p) (-(3 * (p : ℚ) * (b : ℚ))) (a : ℚ))
    exact qB_repr_coord hsm
  have hM : Algebra.leftMulMatrix qB (x : K3P p) =
      !![(a : ℚ), -(3 * (p : ℚ) * (b : ℚ)); (b : ℚ), (a : ℚ)] := by
    ext i j <;> fin_cases i <;> fin_cases j
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hrx.1]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hrm.1]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hrx.2]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hrm.2]
  rw [hM]
  simp [Matrix.det_fin_two]
  ring

/-- КАЖДАЯ единица 𝓞 K3p равна ±1: |N(x)| = 1, N = a²+3p·b² ≥ 0 ⟹ N = 1;
4N = (2a)² + 12p·b² = 4 и 12p ≥ 84 > 4 ⟹ b = 0, a² = 1. -/
theorem unit_eq_one_or_neg_one (x : (𝓞 (K3P p))ˣ) : x = 1 ∨ x = -1 := by
  classical
  rcases K3pGround.integral_basis_coord (p := p) (x : 𝓞 (K3P p)) (Fact.out : p ≠ 3) with
    ⟨a, b, hab0⟩
  have hab : (x : K3P p) = algebraMap ℚ (K3P p) (a : ℚ) +
      algebraMap ℚ (K3P p) (b : ℚ) * omegaK3 p := by
    simpa using hab0
  have hN : Algebra.norm ℚ (x : K3P p) =
      (a : ℚ) ^ 2 + (3 * (p : ℚ)) * (b : ℚ) ^ 2 := unit_norm_quad (p := p) hab
  have hnorm1 : |Algebra.norm ℚ (x : K3P p)| = 1 := by
    simpa using (NumberField.Units.norm (K := K3P p) x)
  have hnonneg : 0 ≤ (a : ℚ) ^ 2 + (3 * (p : ℚ)) * (b : ℚ) ^ 2 := by
    have hp0 : (0 : ℚ) ≤ 3 * (p : ℚ) := by positivity
    nlinarith [sq_nonneg (a : ℚ), sq_nonneg (b : ℚ)]
  have hquad : (a : ℚ) ^ 2 + (3 * (p : ℚ)) * (b : ℚ) ^ 2 = 1 := by
    rw [hN] at hnorm1
    rwa [abs_of_nonneg hnonneg] at hnorm1
  have h4 : (2 * (a : ℚ)) ^ 2 + ((12 * p : ℕ) : ℚ) * (b : ℚ) ^ 2 = 4 := by
    have h4' : (4 : ℚ) * ((a : ℚ) ^ 2 + (3 * (p : ℚ)) * (b : ℚ) ^ 2) =
        (2 * (a : ℚ)) ^ 2 + ((12 * p : ℕ) : ℚ) * (b : ℚ) ^ 2 := by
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
    have hle : ((12 * p : ℕ) : ℚ) * (b : ℚ) ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg (2 * (a : ℚ)), h4]
    have hpbig : (4 : ℚ) < ((12 * p : ℕ) : ℚ) := by
      have hp7 : 7 ≤ p := by
        have h4p := (Fact.out : p % 4 = 3)
        have h3p := (Fact.out : p ≠ 3)
        omega
      exact_mod_cast (by omega : 4 < 12 * p)
    nlinarith
  subst b
  have ha2 : (a : ℚ) ^ 2 = 1 := by
    simpa using hquad
  rcases (sq_eq_one_iff.mp ha2) with ha | ha
  · left
    have hxK : (x : K3P p) = 1 := by
      have h1 : a = 1 := by exact_mod_cast ha
      rw [h1] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)
  · right
    have hxK : (x : K3P p) = -1 := by
      have h1 : a = -1 := by exact_mod_cast ha
      rw [h1] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)

/-- torsion-элементы K3p: только ±1. -/
lemma torsion_eq_one_or_neg_one (x : NumberField.Units.torsion (K3P p)) :
    (x : (𝓞 (K3P p))ˣ) = 1 ∨ (x : (𝓞 (K3P p))ˣ) = -1 :=
  unit_eq_one_or_neg_one x.1

/-- torsionOrder K3p = 2 (единицы = ±1). -/
theorem torsionOrder_eq_two :
    NumberField.Units.torsionOrder (K3P p) = 2 := by
  classical
  letI : Fintype (NumberField.Units.torsion (K3P p)) := Fintype.ofFinite _
  rw [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card]
  refine (Finset.card_eq_two.2
    ⟨1, ⟨-1, ?mem⟩, ?hne, Finset.ext (fun x ↦ ⟨fun _ ↦ ?memIn, fun _ ↦ Finset.mem_univ _⟩)⟩)
  · rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, by ext <;> norm_num⟩
  · simp [← Subtype.coe_ne_coe]
  · rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
    exact torsion_eq_one_or_neg_one x

/-- гомоморфизм в ℝ сохраняет целые числа. -/
lemma ringHom_intCast_K3 (ρ : K3P p →+* ℝ) (n : ℤ) : ρ (n : K3P p) = (n : ℝ) := by
  simpa using congrArg (fun f : ℤ →+* ℝ => f n)
    (RingHom.ext_int (ρ.comp (Int.castRingHom (K3P p))) (Int.castRingHom ℝ))

/-- нет вещественных вложений K3p: ω² = −3p < 0. -/
lemma no_real_embedding_K3 (φ : K3P p →+* ℂ)
    (hφ : NumberField.ComplexEmbedding.IsReal φ) : False := by
  let ρ : K3P p →+* ℝ := hφ.embedding
  have hpos : 0 ≤ ρ (omegaK3 p ^ 2) := by
    rw [map_pow]
    exact sq_nonneg (ρ (omegaK3 p))
  have hEq : omegaK3 p ^ 2 = -(((3 * p : ℕ)) : K3P p) := by
    calc omegaK3 p ^ 2 = algebraMap ℚ (K3P p) (-(3 * (p : ℚ))) := K3pGround.omegaK3_sq p
      _ = algebraMap ℚ (K3P p) (-((3 * p : ℕ) : ℚ)) := by
            congr 1
            rw [show (3 * (p : ℚ)) = ((3 * p : ℕ) : ℚ) by push_cast; ring]
      _ = -(((3 * p : ℕ)) : K3P p) := by
            show algebraMap ℚ (K3P p) (-((3 * p : ℕ) : ℚ)) = -(((3 * p : ℕ)) : K3P p)
            rw [map_neg]
            exact congrArg Neg.neg (K3pGround.natCast_eq_ratCast p (3 * p))
  have hρp : ρ (((3 * p : ℕ)) : K3P p) = (((3 * p : ℕ)) : ℝ) := by
    calc
      ρ (((3 * p : ℕ)) : K3P p) = ρ ((((3 * p : ℕ) : ℤ) : K3P p)) := by simp
      _ = ((((3 * p : ℕ) : ℤ)) : ℝ) := ringHom_intCast_K3 (p := p) ρ ((3 * p : ℕ) : ℤ)
      _ = (((3 * p : ℕ)) : ℝ) := by simp
  have hneg : ρ (omegaK3 p ^ 2) = -((((3 * p : ℕ)) : ℝ)) := by
    rw [hEq, map_neg, hρp]
  have hp0 : 0 < (((3 * p : ℕ)) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by norm_num) (Nat.Prime.pos (Fact.out : p.Prime))
  linarith

/-- вещественных бесконечных мест нет: nrRealPlaces = 0. -/
lemma nrRealPlaces_zero_K3 : NumberField.InfinitePlace.nrRealPlaces (K3P p) = 0 := by
  classical
  haveI : IsEmpty {φ : K3P p →+* ℂ // NumberField.ComplexEmbedding.IsReal φ} :=
    ⟨fun ⟨φ, hφ⟩ => no_real_embedding_K3 φ hφ⟩
  rw [← NumberField.InfinitePlace.card_real_embeddings (K := K3P p)]
  rw [Fintype.card_eq_zero_iff]
  infer_instance

/-- ровно одно комплексное место: nrComplexPlaces = 1. -/
lemma nrComplexPlaces_one_K3 : NumberField.InfinitePlace.nrComplexPlaces (K3P p) = 1 := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K3P p)
  rw [nrRealPlaces_zero_K3 (p := p), K3pGround.finrank_K3P (p := p)] at h
  omega

/-- регулятор K3p = 1 (одно бесконечное место ⟹ rank = 0). -/
theorem regulator_eq_one_K3 : NumberField.Units.regulator (K3P p) = 1 := by
  classical
  have hcard : Fintype.card (NumberField.InfinitePlace (K3P p)) = 1 := by
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    rw [nrRealPlaces_zero_K3 (p := p), nrComplexPlaces_one_K3 (p := p)]
  let e0 : NumberField.InfinitePlace (K3P p) ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
  let w' : NumberField.InfinitePlace (K3P p) := e0.symm 0
  have hw : ∀ w : NumberField.InfinitePlace (K3P p), w = w' := by
    intro w
    apply e0.injective
    have hlt1 : (e0 w).val < 1 := (e0 w).isLt
    have hlt2 : (e0 w').val < 1 := (e0 w').isLt
    apply Fin.ext
    omega
  haveI : IsEmpty {w : NumberField.InfinitePlace (K3P p) // w ≠ w'} := by
    refine ⟨fun x => ?_⟩
    exact x.2 (hw x.1)
  have hrank : NumberField.Units.rank (K3P p) = 0 := by
    change Fintype.card (NumberField.InfinitePlace (K3P p)) - 1 = 0
    rw [hcard]
  haveI : IsEmpty (Fin (NumberField.Units.rank (K3P p))) := by
    rw [hrank]
    exact ⟨fun i => (Nat.not_lt_zero i.val) i.isLt⟩
  let e : {w : NumberField.InfinitePlace (K3P p) // w ≠ w'} ≃
      Fin (NumberField.Units.rank (K3P p)) := Equiv.equivOfIsEmpty _ _
  rw [NumberField.Units.regulator_eq_det (K := K3P p) w' e]
  simp

/-- discr K3p = −12p (закрыто в `K3pBasisClose`). -/
theorem discr_eq_neg_twelve :
    NumberField.discr (K3P p) = -(((12 * p : ℕ)) : ℤ) :=
  K3pBasisClose.discr_K3P (p := p) (Fact.out : p ≠ 3)

end Geometry

-- =====================================================================
-- §7. residue ζ_{K3p} И СПЕЦИАЛЬНОЕ ЗНАЧЕНИЕ L(1, χ_{−12p}) = π·h/√(12p)
-- =====================================================================

section SpecialValue

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] [Fact (p ≠ 3)]

/-- (а) residue ζ_{K3p} = π·h(K3p)/√(12p). -/
theorem residue_K3p (htor : NumberField.Units.torsionOrder (K3P p) = 2)
    (hreg : NumberField.Units.regulator (K3P p) = 1)
    (hr0 : NumberField.InfinitePlace.nrRealPlaces (K3P p) = 0)
    (hr1 : NumberField.InfinitePlace.nrComplexPlaces (K3P p) = 1) :
    NumberField.dedekindZeta_residue (K3P p) =
      (Real.pi * (NumberField.classNumber (K3P p) : ℝ)) / Real.sqrt (((12 * p : ℕ)) : ℝ) := by
  rw [NumberField.dedekindZeta_residue_def]
  rw [hr0, hr1, hreg, htor]
  have hdiscr_abs : |(NumberField.discr (K3P p) : ℝ)| = (((12 * p : ℕ)) : ℝ) := by
    rw [discr_eq_neg_twelve (p := p), Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hdiscr_abs]
  have hsqrt : Real.sqrt (((12 * p : ℕ)) : ℝ) ≠ 0 := by
    apply (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (Nat.mul_pos (by norm_num) (Nat.Prime.pos (Fact.out : p.Prime))))).ne'
  norm_num
  field_simp [hsqrt]

/-- (G7) **СПЕЦИАЛЬНОЕ ЗНАЧЕНИЕ для K3p**: при факторизации ζ_{K3p} = ζ·L(χ_{−12p})
на Re s > 1 и геометрии: L(1, χ_{−12p}) = π·h(K3p)/√(12p). -/
theorem special_value_K3p (hp3' : p ≠ 3)
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta (K3P p) s =
      riemannZeta s * DirichletCharacter.LFunction (chi3pM p hp3') s)
    (htor : NumberField.Units.torsionOrder (K3P p) = 2)
    (hreg : NumberField.Units.regulator (K3P p) = 1)
    (hr0 : NumberField.InfinitePlace.nrRealPlaces (K3P p) = 0)
    (hr1 : NumberField.InfinitePlace.nrComplexPlaces (K3P p) = 1) :
    DirichletCharacter.LFunction (chi3pM p hp3') 1 =
      (Real.pi : ℂ) * (NumberField.classNumber (K3P p) : ℂ) /
        (Real.sqrt (((12 * p : ℕ)) : ℝ) : ℂ) := by
  classical
  have hχ1 : chi3pM p hp3' ≠ 1 := chi3pM_ne_one p hp3'
  have hdiff : DifferentiableAt ℂ (DirichletCharacter.LFunction (chi3pM p hp3')) 1 :=
    DirichletCharacter.differentiableAt_LFunction (chi3pM p hp3') 1 (Or.inr hχ1)
  have hLnhds : Tendsto (DirichletCharacter.LFunction (chi3pM p hp3'))
      (𝓝 (1 : ℂ)) (𝓝 (DirichletCharacter.LFunction (chi3pM p hp3') 1)) :=
    hdiff.continuousAt.tendsto
  have hLreal : Tendsto (fun s : ℝ =>
        DirichletCharacter.LFunction (chi3pM p hp3') (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (chi3pM p hp3') 1)) :=
    hLnhds.comp HurwitzS1.tendsto_ofReal_nhdsGT_one
  have hz : Tendsto (fun s : ℝ => (((s : ℂ) - 1) * riemannZeta (s : ℂ)))
      (𝓝[>] (1 : ℝ)) (𝓝 1) :=
    riemannZeta_residue_one.comp HurwitzS1.tendsto_ofReal_nhdsGT_one_ne
  have hmul : Tendsto (fun s : ℝ =>
        (((s : ℂ) - 1) * riemannZeta (s : ℂ)) *
          DirichletCharacter.LFunction (chi3pM p hp3') (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (chi3pM p hp3') 1)) := by
    simpa using (hz.mul hLreal)
  have heq : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ((s : ℂ) - 1) * NumberField.dedekindZeta (K3P p) (s : ℂ) =
        ((s : ℂ) - 1) * riemannZeta (s : ℂ) *
          DirichletCharacter.LFunction (chi3pM p hp3') (s : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsre : 1 < (s : ℂ).re := by simpa using hs
    rw [hfac (s : ℂ) hsre]
    ring
  have hresT : Tendsto (fun s : ℝ =>
        ((s : ℂ) - 1) * NumberField.dedekindZeta (K3P p) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 ((NumberField.dedekindZeta_residue (K3P p) : ℝ) : ℂ)) := by
    simpa using (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT (K3P p))
  have hres_eq : ((NumberField.dedekindZeta_residue (K3P p) : ℝ) : ℂ) =
      DirichletCharacter.LFunction (chi3pM p hp3') 1 :=
    tendsto_nhds_unique (hresT.congr' heq) hmul
  rw [residue_K3p (p := p) htor hreg hr0 hr1] at hres_eq
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] at hres_eq
  exact hres_eq.symm

end SpecialValue

-- =====================================================================
-- §8. АБЕЛЬ-МОСТ: L(1, χ_{−12p}) = сумма условного ряда Σ χ(n)/n
-- =====================================================================

/-- **МОСТ для χ_{−12p}**: L(1, χ_{−12p}) = сумма ряда Дирихле (generic-M). -/
theorem lfunction_bridge_chi3p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3)
    {L1 : ℂ}
    (hL1 : HasSum (fun k : ℕ => GlueM.l1Term (12 * p) (chi3pM p hp3') k) L1
      (SummationFilter.conditional ℕ)) :
    DirichletCharacter.LFunction (chi3pM p hp3') 1 = L1 :=
  K5pFinal.lfunction_bridge_M (M := 12 * p)
    (by have := Nat.Prime.two_le (Fact.out : p.Prime); omega)
    (chi3pM_nontrivial p hp3') hL1

-- =====================================================================
-- §9. h(−3p) В ФОРМЕ ДИРИХЛЕ И 🏆 ГЛАВНАЯ ТЕОРЕМА
-- =====================================================================

/-- h(−3p) = −S3/(12p) — форма Дирихле (аналог `GlueM.hMinus5P`). -/
def hMinus3P (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) : ℂ :=
  -(GlueM.Ssum (12 * p) (chi3pM p hp3')) / ((12 * p : ℕ) : ℂ)

/-- S3 = Σ_{a mod 12p} χ_{−12p}(a)·a как ℤ-сумма (мост к `K3pGround.chi3p`). -/
theorem Ssum_chi3p_eq_zsum (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    GlueM.Ssum (12 * p) (chi3pM p hp3') =
      ((∑ i ∈ Finset.range (12 * p), K3pGround.chi3p p (i : ℤ) * (i : ℤ) : ℤ) : ℂ) := by
  unfold GlueM.Ssum
  rw [← GlueM.sum_range_eq_sum_zmod (12 * p)
    (fun a => chi3pM p hp3' a * (a.val : ℂ))]
  have hcast : ((∑ i ∈ Finset.range (12 * p),
      K3pGround.chi3p p (i : ℤ) * (i : ℤ) : ℤ) : ℂ) =
      ∑ i ∈ Finset.range (12 * p),
        ((K3pGround.chi3p p (i : ℤ) * (i : ℤ) : ℤ) : ℂ) := by
    simpa using (map_sum (Int.castRingHom ℂ)
      (fun i : ℕ => K3pGround.chi3p p (i : ℤ) * (i : ℤ)) (Finset.range (12 * p)))
  rw [hcast]
  apply Finset.sum_congr rfl
  intro i hi
  have hlt : i < 12 * p := Finset.mem_range.mp hi
  rw [show ((i : ℕ) : ZMod (12 * p)).val = i by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]]
  rw [← chi3pC_eq_chi3pM p hp3' i]
  unfold K3pIdentity.chi3pC
  push_cast
  ring

/-- связка с h(−3p): l1DirichletValue = π·hMinus3P/√(12p). -/
theorem l1DirichletValue_chi3p_eq_pi_hminus (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) :
    GlueM.l1DirichletValue (12 * p) (chi3pM p hp3') =
      (Real.pi : ℂ) * hMinus3P p hp3' / (Real.sqrt (((12 * p : ℕ)) : ℝ) : ℂ) := by
  unfold GlueM.l1DirichletValue hMinus3P
  have hM0 : ((12 * p : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (by norm_num : (12 : ℕ) ≠ 0) (Fact.out : p.Prime).ne_zero
  have hs0 : (Real.sqrt ((12 * p : ℕ) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    apply ne_of_gt
    apply Real.sqrt_pos.mpr
    exact_mod_cast Nat.mul_pos (by norm_num : (0 : ℕ) < 12) (Nat.Prime.pos (Fact.out : p.Prime))
  field_simp [hM0, hs0]

/-- 🏆🏆 **ФИНАЛ K3p**: для любого простого p ≡ 3 (mod 4), p ≠ 3 (т.е. p ≥ 7):
classNumber ℚ(√−3p) = h(−3p) = −S3/(12p), S3 = Σ_{a < 12p} χ_{−12p}(a)·a. -/
theorem main_theorem_K3p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    (NumberField.classNumber (K3P p) : ℂ) = hMinus3P p hp3' := by
  haveI : Fact (p ≠ 3) := ⟨hp3'⟩
  obtain ⟨L1, hL1, hval⟩ := glueGoalK3p_closed p hp3'
  have hAbel : DirichletCharacter.LFunction (chi3pM p hp3') 1 = L1 :=
    lfunction_bridge_chi3p p hp3' hL1
  have hspec : DirichletCharacter.LFunction (chi3pM p hp3') 1 =
      (Real.pi : ℂ) * (NumberField.classNumber (K3P p) : ℂ) /
        (Real.sqrt (((12 * p : ℕ)) : ℝ) : ℂ) :=
    special_value_K3p (p := p) hp3' (zeta_factor_K3p p hp3')
      (torsionOrder_eq_two (p := p))
      (regulator_eq_one_K3 (p := p)) (nrRealPlaces_zero_K3 (p := p))
      (nrComplexPlaces_one_K3 (p := p))
  have hval' : L1 = (Real.pi : ℂ) * hMinus3P p hp3' /
      (Real.sqrt (((12 * p : ℕ)) : ℝ) : ℂ) := by
    rw [hval]
    exact l1DirichletValue_chi3p_eq_pi_hminus p hp3'
  have heq : (Real.pi : ℂ) * (NumberField.classNumber (K3P p) : ℂ) /
        (Real.sqrt (((12 * p : ℕ)) : ℝ) : ℂ) =
      (Real.pi : ℂ) * hMinus3P p hp3' /
        (Real.sqrt (((12 * p : ℕ)) : ℝ) : ℂ) := by
    rw [← hspec, hAbel, hval']
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : (Real.sqrt (((12 * p : ℕ)) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (Nat.mul_pos (by norm_num) (Nat.Prime.pos (Fact.out : p.Prime))))).ne'
  field_simp [hpi, hs] at heq
  exact heq

/-- 🏆 Главная теорема в ЯВНОЙ S3-форме: (classNumber (K3P p) : ℂ) = −S3/(12p). -/
theorem main_theorem_K3p_Ssum (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp3' : p ≠ 3) :
    (NumberField.classNumber (K3P p) : ℂ) =
      -(GlueM.Ssum (12 * p) (chi3pM p hp3')) / ((12 * p : ℕ) : ℂ) :=
  main_theorem_K3p p hp3'

-- =====================================================================
-- §10. ЧИСЛЕННЫЕ ВИТРИНЫ p = 7, 11, 19, 71:
--      S3 = −336, −528, −912, −6816 ⟹ h = 4, 4, 4, 8
-- =====================================================================

section Numeric

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (71 % 4 = 3) := ⟨by norm_num⟩

set_option maxRecDepth 12000 in
/-- ВИТРИНА p = 7: S3 = Σ_{a<84} χ_{−84}(a)·a = −336 (ядро Lean). -/
theorem ssum_seven : (∑ i ∈ Finset.range (12 * 7),
    K3pGround.chi3p 7 (i : ℤ) * (i : ℤ)) = -336 := by decide

/-- ВИТРИНА p = 7: h(−84) = −(−336)/84 = 4. -/
theorem hMinus3P_seven : hMinus3P 7 (by norm_num) = 4 := by
  have hp3' : (7 : ℕ) ≠ 3 := by norm_num
  unfold hMinus3P
  rw [Ssum_chi3p_eq_zsum 7 hp3', ssum_seven]
  norm_num

/-- ВИТРИНА p = 7: classNumber ℚ(√−21) = 4 (h(−84) = 4). -/
theorem classNumber_K3P_seven : (NumberField.classNumber (K3P 7) : ℂ) = 4 := by
  rw [main_theorem_K3p (p := 7) (by norm_num)]
  have hbridge : hMinus3P 7 (by norm_num : (7 : ℕ) ≠ 3) = hMinus3P 7 (by norm_num) :=
    congrArg (fun hp => hMinus3P 7 hp) (Subsingleton.elim _ _)
  rw [hbridge, hMinus3P_seven]

set_option maxRecDepth 12000 in
/-- ВИТРИНА p = 11: S3 = Σ_{a<132} χ_{−132}(a)·a = −528 (ядро Lean). -/
theorem ssum_eleven : (∑ i ∈ Finset.range (12 * 11),
    K3pGround.chi3p 11 (i : ℤ) * (i : ℤ)) = -528 := by decide

/-- ВИТРИНА p = 11: h(−132) = −(−528)/132 = 4. -/
theorem hMinus3P_eleven : hMinus3P 11 (by norm_num) = 4 := by
  have hp3' : (11 : ℕ) ≠ 3 := by norm_num
  unfold hMinus3P
  rw [Ssum_chi3p_eq_zsum 11 hp3', ssum_eleven]
  norm_num

/-- ВИТРИНА p = 11: classNumber ℚ(√−33) = 4 (h(−132) = 4). -/
theorem classNumber_K3P_eleven : (NumberField.classNumber (K3P 11) : ℂ) = 4 := by
  rw [main_theorem_K3p (p := 11) (by norm_num)]
  have hbridge : hMinus3P 11 (by norm_num : (11 : ℕ) ≠ 3) = hMinus3P 11 (by norm_num) :=
    congrArg (fun hp => hMinus3P 11 hp) (Subsingleton.elim _ _)
  rw [hbridge, hMinus3P_eleven]

set_option maxRecDepth 12000 in
/-- ВИТРИНА p = 19: S3 = Σ_{a<228} χ_{−228}(a)·a = −912 (ядро Lean). -/
theorem ssum_nineteen : (∑ i ∈ Finset.range (12 * 19),
    K3pGround.chi3p 19 (i : ℤ) * (i : ℤ)) = -912 := by decide

/-- ВИТРИНА p = 19: h(−228) = −(−912)/228 = 4. -/
theorem hMinus3P_nineteen : hMinus3P 19 (by norm_num) = 4 := by
  have hp3' : (19 : ℕ) ≠ 3 := by norm_num
  unfold hMinus3P
  rw [Ssum_chi3p_eq_zsum 19 hp3', ssum_nineteen]
  norm_num

/-- ВИТРИНА p = 19: classNumber ℚ(√−57) = 4 (h(−228) = 4). -/
theorem classNumber_K3P_nineteen : (NumberField.classNumber (K3P 19) : ℂ) = 4 := by
  rw [main_theorem_K3p (p := 19) (by norm_num)]
  have hbridge : hMinus3P 19 (by norm_num : (19 : ℕ) ≠ 3) = hMinus3P 19 (by norm_num) :=
    congrArg (fun hp => hMinus3P 19 hp) (Subsingleton.elim _ _)
  rw [hbridge, hMinus3P_nineteen]

set_option maxRecDepth 12000 in
/-- ВИТРИНА p = 71: S3 = Σ_{a<852} χ_{−852}(a)·a = −6816 (ядро Lean). -/
theorem ssum_seventy_one : (∑ i ∈ Finset.range (12 * 71),
    K3pGround.chi3p 71 (i : ℤ) * (i : ℤ)) = -6816 := by decide

/-- ВИТРИНА p = 71: h(−852) = −(−6816)/852 = 8. -/
theorem hMinus3P_seventy_one : hMinus3P 71 (by norm_num) = 8 := by
  have hp3' : (71 : ℕ) ≠ 3 := by norm_num
  unfold hMinus3P
  rw [Ssum_chi3p_eq_zsum 71 hp3', ssum_seventy_one]
  norm_num

/-- ВИТРИНА p = 71: classNumber ℚ(√−213) = 8 (h(−852) = 8). -/
theorem classNumber_K3P_seventy_one : (NumberField.classNumber (K3P 71) : ℂ) = 8 := by
  rw [main_theorem_K3p (p := 71) (by norm_num)]
  have hbridge : hMinus3P 71 (by norm_num : (71 : ℕ) ≠ 3) = hMinus3P 71 (by norm_num) :=
    congrArg (fun hp => hMinus3P 71 hp) (Subsingleton.elim _ _)
  rw [hbridge, hMinus3P_seventy_one]

end Numeric

-- =====================================================================
-- АУДИТ ЗАВИСИМОСТЕЙ (ожидаемо — только аксиомы Lean/mathlib)
-- =====================================================================
#print axioms K3pFinal.main_theorem_K3p
#print axioms K3pFinal.main_theorem_K3p_Ssum
#print axioms K3pFinal.glueGoalK3p_closed
#print axioms K3pFinal.gaussTauM_chi3p
#print axioms K3pFinal.chi3pM_inversion
#print axioms K3pFinal.tau_chi12C
#print axioms K3pFinal.tau_chi4
#print axioms K3pFinal.zeta_factor_K3p
#print axioms K3pFinal.special_value_K3p
#print axioms K3pFinal.lfunction_bridge_chi3p
#print axioms K3pFinal.classNumber_K3P_seven
#print axioms K3pFinal.classNumber_K3P_eleven
#print axioms K3pFinal.classNumber_K3P_nineteen
#print axioms K3pFinal.classNumber_K3P_seventy_one

end K3pFinal
