import k2p_identity
import k2p_basis_close
import glue_m
import lfunction_bridge
import k5p_final

/-!
# k2p_final.lean — 🏆 ФИНАЛ K2p-КОНВЕЙЕРА: h(−2p) = classNumber ℚ(√−2p)
(namespace `K2pFinal`; mathlib @5aedf732; 0 sorry/axiom/admit/unsafe)

ЗАМЫКАНИЕ конвейера K2p = ℚ(√−2p) ДЛЯ ВСЕХ простых p ≡ 3 (mod 4)
(в частности p = 3: h(−24) = 2; p = 7: h(−56) = 4):

  🏆 `main_theorem_K2p`: (classNumber (K2P p) : ℂ) = h(−2p) = −S2/(8p),
     S2 = Σ_{a mod 8p} χ_{−8p}(a)·a;  χ_{−8p} = χ₈·χ_p.

⚠️ ГЛАВНОЕ МАТЕМАТИЧЕСКОЕ НАБЛЮДЕНИЕ (снимает «чётность-риск» плана):
характер χ_{−8p} = χ₈·χ_p НЕЧЁТЕН, а не чётен! Именно χ₈(−1) = 1, но
χ_p(−1) = (−1/p) = −1 при p ≡ 3 (mod 4), поэтому

    χ_{−8p}(−1) = χ₈(−1)·χ_p(−1) = −1   (`chi2pM_neg_one` ниже),

т.е. log|sin|-пары сокращаются РОВНО как в нечётном K5p-случае
(`GlueM.sum_chi_logTerm_zero`, `sum_chi_linear`, `sum_chi_fourierLimit_eq`
применимы дословно). Чётным является только парциальный множитель χ₈; его
вклад — собственный Gauss sum τ(χ₈) = √8 (`tau_chi8`), вычисленный здесь
явно через ζ₈ = e^{2πi/8} = (√2/2)(1+i). Механика glue_m переиспользуется
целиком: модуль-нейтральный каркас `GlueM` + generic-M леммы `K5pFinal.h_fourier_general`,
`K5pFinal.hasSum_l1_general`, Абель-мост (`K5pFinal.lfunction_bridge_M`) и
фактор-кирпич `K5pFinal.zeta_factor_general` — ПЕРЕИСПОЛЬЗОВАНЫ ИМПОРТОМ
(`import k5p_final`); χ-специфичные кирпичи доказаны здесь.

СОДЕРЖАНИЕ:
* §0 мосты χ_{−8p}: `chi8C` (ℂ-форма χ₈), `chi2pM` = χ₈⊗χ_p как
  `MulChar (ZMod (8p)) ℂ` (CRT-подъём), значения, НЕЧЁТНОСТЬ, квадратичность,
  мост к `K2pIdentity.chi2pC` (значения Лежандра);
* §1 ζ-механика 8p: ζ₈ = (√2/2)(1+i), ζ₈² = i, ζ_{8p}^p = ζ₈, показатель
  при p | n (порт `GlueM.zeta_pow_val_pDvd` на 8);
* §2 инверсия: unit-случай — `GlueM.chi_sum_fourier_eq_of_isUnit`; не-unit:
  p | n — CRT-факторизация и Σχ_p = 0; 2 | n — НОВЫЙ механизм СДВИГА
  a ↦ a + 4p (χ₈(x+4) = −χ₈(x), 4p·n = 0), дающий S = −S ⟹ S = 0;
* §3 τ(χ_{8p}) = i√(8p): τ(χ₈)·τ(χ_p) = √8·(i√p) через CRT-мультипликативность
  гауссовых сумм (`OctalSpike.gaussSum_crt`) и сдвиг ψ₈⊗ψ_p = ψ_{8p}·(p+8),
  перекрёстный множитель χ₈(p)·(8/p) = [(2/p)]² = 1 (`legendreSym.at_two`);
* §4 план замыкания + def-цель `glueGoalK2p`;
* §5 замыкание glue: формула Дирихле в ряд-форме для χ_{−8p} БЕЗ гипотез
  (`glueGoalK2p_closed`: h_fourier/hL1 — generic-M порты `K5pFinal`);
* §6 мост значений `chi2pC_eq_chi2pM` (chi2p = χ₈·(·/p) ↔ CRT-подъём на 8p);
* §7 ζ-факторизация (G6): ζ_{K2p}(s) = ζ(s)·L(s,χ_{−8p}) при Re s > 1
  (из закрытого `K2pIdentity.coeff_identity_K2p_proved`);
* §8 геометрия K2p: (1,ω) ℚ-базис, норма a² + 2p·b², единицы = ±1,
  torsionOrder = 2, r₁ = 0, r₂ = 1, регулятор = 1, discr = −8p;
* §9 residue = πh/√(8p) и специальное значение L(1,χ_{−8p}) = π·h/√(8p);
* §10 Абель-мост: L(1,χ_{−8p}) = сумма ряда Σχ(n)/n (generic-M `K5pFinal`);
* §11 h(−2p) в форме Дирихле `hMinus2P` + S2-мост `Ssum_chi2p_eq_zsum`;
* §12 🏆 `main_theorem_K2p` (+ явная S2-форма `main_theorem_K2p_Ssum`);
* §13 витрины p = 3, 7, 19 (S2 = −48, −224, −912; h = 2, 4, 6 — в ядре Lean);
* АУДИТ: `#print axioms` (только propext/Classical.choice/Quot.sound).

Сборка (cwd = ath/lean):
  env LEAN_PATH=/home/cc/src/wmw/ath/lean /home/cc/.elan/bin/lake env lean -R . k2p_final.lean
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

namespace K2pFinal

-- =====================================================================
-- §0. МОСТЫ χ_{−8p} = χ₈·χ_p: ℂ-форма χ₈, CRT-подъём, значения, нечётность
-- =====================================================================

/-- ℂ-версия χ₈ (mathlib `ZMod.χ₈ : MulChar (ZMod 8) ℤ`, перенос значений). -/
noncomputable def chi8C : MulChar (ZMod 8) ℂ where
  toFun x := ((ZMod.χ₈ x : ℤ) : ℂ)
  map_one' := by norm_num
  map_mul' := by
    intro x y
    rw [map_mul]
    push_cast
    ring
  map_nonunit' := by
    intro x hx
    rw [MulChar.map_nonunit ZMod.χ₈ hx]
    norm_num

/-- χ₈ квадратичен (значения 0, ±1): перенос `isQuadratic_χ₈` в ℂ. -/
lemma chi8C_isQuadratic : MulChar.IsQuadratic chi8C := by
  intro x
  rcases ZMod.isQuadratic_χ₈ x with h | h | h
  · exact Or.inl (by show ((ZMod.χ₈ x : ℤ) : ℂ) = 0; rw [h]; norm_num)
  · exact Or.inr (Or.inl (by show ((ZMod.χ₈ x : ℤ) : ℂ) = 1; rw [h]; norm_num))
  · exact Or.inr (Or.inr (by show ((ZMod.χ₈ x : ℤ) : ℂ) = -1; rw [h]; norm_num))

/-- **Ключевой сдвиг χ₈**: χ₈(x + 4) = −χ₈(x) (4-сдвиг переворачивает знак;
для чётных x обе части нулевые). Ядро нового механизма не-unit инверсии. -/
lemma chi8C_add_four (x : ZMod 8) : chi8C (x + 4) = -chi8C x := by
  have h : (ZMod.χ₈ (x + 4) : ℤ) = -(ZMod.χ₈ x : ℤ) :=
    (by decide : ∀ y : ZMod 8, (ZMod.χ₈ (y + 4) : ℤ) = -(ZMod.χ₈ y : ℤ)) x
  show ((ZMod.χ₈ (x + 4) : ℤ) : ℂ) = -((ZMod.χ₈ x : ℤ) : ℂ)
  rw [h]
  push_cast
  ring

/-- 8 взаимно просто с простым p ≠ 2. -/
lemma coprime_eight_of_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : Nat.Coprime 8 p := by
  have h2 : Nat.Coprime 2 p :=
    (Nat.Prime.coprime_iff_not_dvd (p := 2) (n := p) (by norm_num)).mpr fun hd =>
      hp2 ((Nat.Prime.dvd_iff_eq (Fact.out : p.Prime) (by norm_num)).mp hd)
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
  exact h2.pow_left 3

/-- 8·p ≠ 0 при простом p. -/
instance instNeZeroEightMul (p : ℕ) [Fact p.Prime] : NeZero (8 * p) :=
  ⟨Nat.mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero⟩

/-- χ_{−8p} = χ₈ ⊗ χ_p — характер Кронекера (−8p/·) на `ZMod (8p)`. -/
noncomputable def chi2pM (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 8 p) :
    MulChar (ZMod (8 * p)) ℂ :=
  OctalSpike.pull chi8C (OctalSpike.crtFst h).toMonoidHom *
    OctalSpike.pull (OctalSpike.chiP p) (OctalSpike.crtSnd h).toMonoidHom

/-- χ_{8p} в точках CRT-разложения: χ(e.symm (x,y)) = χ₈(x)·χ_p(y). -/
lemma chi2pM_crt_apply (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 8 p)
    (x : ZMod 8 × ZMod p) :
    chi2pM p h ((ZMod.chineseRemainder h).toEquiv.symm x) = chi8C x.1 * OctalSpike.chiP p x.2 := by
  classical
  let e := (ZMod.chineseRemainder h).toEquiv
  have hunit : ∀ x : ZMod 8 × ZMod p, IsUnit (e.symm x) ↔ IsUnit x := by
    intro x
    constructor
    · intro hx
      have h2 : IsUnit ((ZMod.chineseRemainder h) (e.symm x)) :=
        hx.map (ZMod.chineseRemainder h).toRingHom.toMonoidHom
      rwa [show (ZMod.chineseRemainder h) (e.symm x) = x from Equiv.apply_symm_apply e x] at h2
    · intro hx
      exact hx.map (ZMod.chineseRemainder h).symm.toRingHom.toMonoidHom
  have hfst : OctalSpike.crtFst h (e.symm x) = x.1 := by
    show RingHom.fst (ZMod 8) (ZMod p) ((ZMod.chineseRemainder h) (e.symm x)) = x.1
    rw [show (ZMod.chineseRemainder h) (e.symm x) = x from Equiv.apply_symm_apply e x]
    rfl
  have hsnd : OctalSpike.crtSnd h (e.symm x) = x.2 := by
    show RingHom.snd (ZMod 8) (ZMod p) ((ZMod.chineseRemainder h) (e.symm x)) = x.2
    rw [show (ZMod.chineseRemainder h) (e.symm x) = x from Equiv.apply_symm_apply e x]
    rfl
  rw [chi2pM, MulChar.coeToFun_mul, Pi.mul_apply]
  by_cases h1 : IsUnit x.1
  · by_cases h2 : IsUnit x.2
    · have hx : IsUnit (e.symm x) := (hunit x).mpr (Prod.isUnit_iff.mpr ⟨h1, h2⟩)
      rw [OctalSpike.pull_apply_of_isUnit _ _ hx, OctalSpike.pull_apply_of_isUnit _ _ hx]
      change chi8C (OctalSpike.crtFst h (e.symm x)) *
          OctalSpike.chiP p (OctalSpike.crtSnd h (e.symm x)) = chi8C x.1 * OctalSpike.chiP p x.2
      rw [hfst, hsnd]
    · have hx : ¬ IsUnit (e.symm x) := fun hh => h2 (Prod.isUnit_iff.mp ((hunit x).mp hh)).2
      rw [OctalSpike.pull_apply_of_not_isUnit _ _ hx]
      rw [OctalSpike.pull_apply_of_not_isUnit _ _ hx]
      rw [MulChar.map_nonunit (OctalSpike.chiP p) h2]
      ring
  · have hx : ¬ IsUnit (e.symm x) := fun hh => h1 (Prod.isUnit_iff.mp ((hunit x).mp hh)).1
    rw [OctalSpike.pull_apply_of_not_isUnit _ _ hx]
    rw [OctalSpike.pull_apply_of_not_isUnit _ _ hx]
    rw [MulChar.map_nonunit chi8C h1]
    ring

/-- χ_{8p} на произвольном a: χ(a) = χ₈(crtFst a)·χ_p(crtSnd a) (все a, включая
не-единицы: тогда один из множителей зануляется). -/
lemma chi2pM_apply_crt (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 8 p) (a : ZMod (8 * p)) :
    chi2pM p h a = chi8C (OctalSpike.crtFst h a) * OctalSpike.chiP p (OctalSpike.crtSnd h a) := by
  by_cases ha : IsUnit a
  · rw [chi2pM, MulChar.coeToFun_mul, Pi.mul_apply,
      OctalSpike.pull_apply_of_isUnit _ _ ha, OctalSpike.pull_apply_of_isUnit _ _ ha]
    rfl
  · have h0 : chi2pM p h a = 0 := MulChar.map_nonunit _ ha
    rw [h0]
    by_cases hx : IsUnit (OctalSpike.crtFst h a)
    · have hy : ¬ IsUnit (OctalSpike.crtSnd h a) := by
        intro hyy
        apply ha
        have hpair : IsUnit (OctalSpike.crtFst h a, OctalSpike.crtSnd h a) :=
          Prod.isUnit_iff.mpr ⟨hx, hyy⟩
        have he : (ZMod.chineseRemainder h) a =
            (OctalSpike.crtFst h a, OctalSpike.crtSnd h a) := rfl
        have h2 : IsUnit ((ZMod.chineseRemainder h) a) := by rwa [he]
        have h3 : IsUnit ((ZMod.chineseRemainder h).symm ((ZMod.chineseRemainder h) a)) :=
          h2.map (ZMod.chineseRemainder h).symm.toRingHom.toMonoidHom
        rwa [RingEquiv.symm_apply_apply] at h3
      rw [MulChar.map_nonunit (OctalSpike.chiP p) hy, mul_zero]
    · rw [MulChar.map_nonunit chi8C hx, zero_mul]

/-- χ_{8p} на единицах: χ₈(crtFst u)·χ_p(crtSnd u). -/
lemma chi2pM_apply_of_isUnit (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 8 p)
    (u : (ZMod (8 * p))ˣ) :
    chi2pM p h (u : ZMod (8 * p)) =
      chi8C (OctalSpike.crtFst h (u : ZMod (8 * p))) *
        OctalSpike.chiP p (OctalSpike.crtSnd h (u : ZMod (8 * p))) :=
  chi2pM_apply_crt p h (u : ZMod (8 * p))

/-- χ_{8p} в нат-точке a, взаимной с 8p: χ₈(a)·χ_p(a). -/
theorem chi2pM_natCast_of_coprime (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 8 p) (a : ℕ)
    (ha : Nat.Coprime a (8 * p)) :
    chi2pM p h ((a : ℕ) : ZMod (8 * p)) =
      chi8C ((a : ℕ) : ZMod 8) * OctalSpike.chiP p ((a : ℕ) : ZMod p) := by
  let u : (ZMod (8 * p))ˣ := ZMod.unitOfCoprime a ha
  have hu : (u : ZMod (8 * p)) = ((a : ℕ) : ZMod (8 * p)) := ZMod.coe_unitOfCoprime a ha
  rw [← hu, chi2pM_apply_of_isUnit p h u]
  rw [hu, OctalSpike.crtFst_natCast, OctalSpike.crtSnd_natCast]

/-- Значение crtSnd на паре: (crtSnd h (e.symm (x,y))).val = y.val. -/
lemma crtSnd_symm_val (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 8 p)
    (x : ZMod 8 × ZMod p) :
    (OctalSpike.crtSnd h ((ZMod.chineseRemainder h).toEquiv.symm x)).val = x.2.val := by
  let e := (ZMod.chineseRemainder h).toEquiv
  have hsnd : OctalSpike.crtSnd h (e.symm x) = x.2 := by
    show RingHom.snd (ZMod 8) (ZMod p) ((ZMod.chineseRemainder h) (e.symm x)) = x.2
    rw [show (ZMod.chineseRemainder h) (e.symm x) = x from Equiv.apply_symm_apply e x]
    rfl
  rw [show (ZMod.chineseRemainder h).toEquiv.symm x = e.symm x from rfl, hsnd]

/-- Значение crtFst на паре: (crtFst h (e.symm (x,y))).val = x.val. -/
lemma crtFst_symm_val (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 8 p)
    (x : ZMod 8 × ZMod p) :
    (OctalSpike.crtFst h ((ZMod.chineseRemainder h).toEquiv.symm x)).val = x.1.val := by
  let e := (ZMod.chineseRemainder h).toEquiv
  have hfst : OctalSpike.crtFst h (e.symm x) = x.1 := by
    show RingHom.fst (ZMod 8) (ZMod p) ((ZMod.chineseRemainder h) (e.symm x)) = x.1
    rw [show (ZMod.chineseRemainder h) (e.symm x) = x from Equiv.apply_symm_apply e x]
    rfl
  rw [show (ZMod.chineseRemainder h).toEquiv.symm x = e.symm x from rfl, hfst]

/-- **НЕЧЁТНОСТЬ χ_{−8p}**: χ_{−8p}(−1) = χ₈(−1)·χ_p(−1) = 1·(−1) = −1.
Это ключевое отличие от «чётного» χ₈: полный характер χ_{−8p} нечётен, и
glue-механика нечётного случая применима без изменений. -/
theorem chi2pM_neg_one (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (h : Nat.Coprime 8 p) :
    chi2pM p h (-1 : ZMod (8 * p)) = -1 := by
  let u : (ZMod (8 * p))ˣ := ⟨-1, -1, by ring, by ring⟩
  have hu : (u : ZMod (8 * p)) = -1 := rfl
  have hL : chi2pM p h (u : ZMod (8 * p)) = -1 := by
    rw [chi2pM_apply_of_isUnit p h u]
    have h1 : OctalSpike.crtFst h (u : ZMod (8 * p)) = -1 := by
      rw [hu]
      simpa using map_neg (OctalSpike.crtFst h) (1 : ZMod (8 * p))
    have h2 : OctalSpike.crtSnd h (u : ZMod (8 * p)) = -1 := by
      rw [hu]
      simpa using map_neg (OctalSpike.crtSnd h) (1 : ZMod (8 * p))
    rw [h1, h2]
    have h8 : chi8C (-1 : ZMod 8) = 1 := by
      have hh : ZMod.χ₈ (-1 : ZMod 8) = 1 := by decide
      show ((ZMod.χ₈ (-1 : ZMod 8) : ℤ) : ℂ) = 1
      rw [hh]
      norm_num
    rw [h8]
    show (1 : ℂ) * AnalyticL.chi_p p (-1 : ZMod p) = -1
    rw [AnalyticL.chi_p_neg_one p hp3]
    ring
  simpa [hu] using hL

/-- χ_{8p} квадратичен (произведение квадратичных χ₈ и χ_p вдоль CRT). -/
lemma chi2pM_isQuadratic (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 8 p) :
    (chi2pM p h).IsQuadratic :=
  OctalSpike.IsQuadratic.mul'
    (OctalSpike.pull_isQuadratic chi8C_isQuadratic _)
    (OctalSpike.pull_isQuadratic (OctalSpike.chiP_isQuadratic p) _)

/-- χ_{8p}² = 1 (квадратичность). -/
lemma chi2pM_sq_one (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 8 p) :
    (chi2pM p h) ^ 2 = 1 :=
  MulChar.IsQuadratic.sq_eq_one (chi2pM_isQuadratic p h)

/-- Нетривиальность χ_{8p} (p ≡ 3 mod 4): χ(−1) = −1 ≠ 1. -/
theorem chi2pM_nontrivial (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (h : Nat.Coprime 8 p) :
    ∃ b : ZMod (8 * p), IsUnit b ∧ chi2pM p h b ≠ 1 := by
  refine ⟨-1, ?_, ?_⟩
  · refine ⟨⟨-1, -1, by ring, by ring⟩, rfl⟩
  · rw [chi2pM_neg_one p hp3 h]
    norm_num

/-- χ_{8p} ≠ 1 (как характер). -/
theorem chi2pM_ne_one (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (h : Nat.Coprime 8 p) :
    chi2pM p h ≠ 1 := by
  intro hcon
  have hb := (chi2pM_nontrivial p hp3 h).choose_spec
  have hval : chi2pM p h (chi2pM_nontrivial p hp3 h).choose = 1 := by
    have h1 := congrArg (fun (f : MulChar (ZMod (8 * p)) ℂ) =>
      f (chi2pM_nontrivial p hp3 h).choose) hcon
    simpa [MulChar.one_apply hb.1] using h1
  exact hb.2 hval

/-- **Сдвиг на 4p**: χ_{8p}(a + 4p) = −χ_{8p}(a) — потому что
4p ≡ 4 (mod 8) (p нечётно) и 4p ≡ 0 (mod p), т.е. χ₈-координата сдвигается на 4
(χ₈(x+4) = −χ₈(x)), а χ_p-координата не меняется. -/
lemma chi2pM_add_four_p (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (h : Nat.Coprime 8 p)
    (a : ZMod (8 * p)) :
    chi2pM p h (a + ((4 * p : ℕ) : ZMod (8 * p))) = -chi2pM p h a := by
  have hp2 : p % 2 = 1 := K2pGround.p_odd_of_mod_four hp3
  have h4p8 : (((4 * p : ℕ)) : ZMod 8) = 4 := by
    refine (ZMod.natCast_eq_natCast_iff (4 * p) 4 8).mpr ?_
    show (4 * p) % 8 = 4 % 8
    obtain ⟨k, rfl⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
    have h4 : 4 * (2 * k + 1) = 4 + 8 * k := by ring
    rw [h4, Nat.add_mul_mod_self_left]
  have h4pp : (((4 * p : ℕ)) : ZMod p) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
  rw [chi2pM_apply_crt, chi2pM_apply_crt]
  have hfst_a : OctalSpike.crtFst h (a + ((4 * p : ℕ) : ZMod (8 * p))) =
      OctalSpike.crtFst h a + OctalSpike.crtFst h (((4 * p : ℕ)) : ZMod (8 * p)) :=
    map_add _ _ _
  have hsnd_a : OctalSpike.crtSnd h (a + ((4 * p : ℕ) : ZMod (8 * p))) =
      OctalSpike.crtSnd h a + OctalSpike.crtSnd h (((4 * p : ℕ)) : ZMod (8 * p)) :=
    map_add _ _ _
  rw [hfst_a, hsnd_a, OctalSpike.crtFst_natCast, OctalSpike.crtSnd_natCast, h4p8, h4pp,
    add_zero, chi8C_add_four]
  ring

-- =====================================================================
-- §1. ζ-МЕХАНИКА 8p: ζ₈ = (√2/2)(1+i), ζ₈² = i, ζ_{8p}^p = ζ₈
-- =====================================================================

/-- ζ₈ = e^{2πi/8} = e^{iπ/4} = (√2/2)·(1+i). -/
lemma zeta8_eq : GlueM.zeta 8 = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
  have harg : ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) / (((8 : ℕ) : ℂ)) =
      ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold GlueM.zeta
  rw [harg]
  rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

/-- ζ₈² = i (ключ к явному вычислению τ(χ₈)). -/
lemma zeta8_sq : GlueM.zeta 8 ^ 2 = Complex.I := by
  have hc : (Real.sqrt 2 / 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hcC : (((Real.sqrt 2 / 2 : ℝ)) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_pow, hc]
    norm_num
  have hI2 : Complex.I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
  rw [zeta8_eq, mul_pow, hcC]
  ring_nf
  rw [hI2]
  ring

/-- ζ₈³ = i·ζ₈. -/
lemma zeta8_cube : GlueM.zeta 8 ^ 3 = Complex.I * GlueM.zeta 8 := by
  rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, zeta8_sq, pow_one]

/-- ζ₈⁵ = −ζ₈. -/
lemma zeta8_five : GlueM.zeta 8 ^ 5 = -GlueM.zeta 8 := by
  have hI2 : Complex.I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
  rw [show (5 : ℕ) = 2 * 2 + 1 by norm_num, pow_add, pow_mul, zeta8_sq, pow_one]
  rw [hI2]
  ring

/-- ζ₈⁷ = −i·ζ₈. -/
lemma zeta8_seven : GlueM.zeta 8 ^ 7 = -(Complex.I * GlueM.zeta 8) := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    have hI2 : Complex.I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
    rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, pow_one, hI2]
    ring
  rw [show (7 : ℕ) = 2 * 3 + 1 by norm_num, pow_add, pow_mul, zeta8_sq, pow_one, hI3]
  ring

/-- √8 = 4·(√2/2). -/
lemma sqrt8_eq : ((Real.sqrt 8 : ℝ) : ℂ) = 4 * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
  push_cast
  ring

/-- Явная арифметика четырёх ненулевых членов τ(χ₈): ζ₈ − ζ₈³ − ζ₈⁵ + ζ₈⁷ = √8. -/
lemma tau8_arith : GlueM.zeta 8 - GlueM.zeta 8 ^ 3 - GlueM.zeta 8 ^ 5 +
    GlueM.zeta 8 ^ 7 = ((Real.sqrt 8 : ℝ) : ℂ) := by
  have hIc : (1 + Complex.I) * (1 - Complex.I) = 2 := by
    calc (1 + Complex.I) * (1 - Complex.I) = 1 - Complex.I * Complex.I := by ring
      _ = 1 - (-1) := by rw [Complex.I_mul_I]
      _ = 2 := by norm_num
  rw [zeta8_cube, zeta8_five, zeta8_seven, zeta8_eq, sqrt8_eq]
  calc ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) -
        Complex.I * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I)) -
        -(((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I)) +
        -(Complex.I * (((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I)))
      = 2 * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((1 + Complex.I) * (1 - Complex.I)) := by ring
    _ = 2 * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * 2 := by rw [hIc]
    _ = 4 * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by ring

/-- val crtFst: (crtFst h a).val = a.val % 8. -/
lemma crtFst_val (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 8 p) (a : ZMod (8 * p)) :
    (OctalSpike.crtFst h a).val = a.val % 8 := by
  have h1 : OctalSpike.crtFst h (((a.val : ℕ) : ZMod (8 * p))) = ((a.val : ℕ) : ZMod 8) :=
    OctalSpike.crtFst_natCast h a.val
  rw [ZMod.natCast_zmod_val a] at h1
  rw [h1, ZMod.val_natCast]

/-- val crtSnd: (crtSnd h a).val = a.val % p. -/
lemma crtSnd_val (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 8 p) (a : ZMod (8 * p)) :
    (OctalSpike.crtSnd h a).val = a.val % p := by
  have h1 : OctalSpike.crtSnd h (((a.val : ℕ) : ZMod (8 * p))) = ((a.val : ℕ) : ZMod p) :=
    OctalSpike.crtSnd_natCast h a.val
  rw [ZMod.natCast_zmod_val a] at h1
  rw [h1, ZMod.val_natCast]

/-- **Случай p | n.val**: ζ_{8p}^{a·(p·s)} = ζ₈^{s·(crtFst a).val}
(порт `GlueM.zeta_pow_val_pDvd` с 5 ↦ 8; s < 8). -/
lemma zeta_pow_val_pDvd_K2p (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 8 p)
    (a : ZMod (8 * p)) (s : ℕ) (hs : s < 8) :
    GlueM.zeta (8 * p) ^ (a * ((p * s : ℕ) : ZMod (8 * p))).val =
      GlueM.zeta 8 ^ (s * (OctalSpike.crtFst h a).val) := by
  have hsp : p * s < 8 * p := by
    have h1 : s ≤ 7 := by omega
    calc p * s ≤ p * 7 := Nat.mul_le_mul_left p h1
      _ < 8 * p := by
            rw [show p * 7 = 7 * p from Nat.mul_comm p 7]
            exact Nat.mul_lt_mul_of_pos_right (by norm_num : 7 < 8)
              (Nat.Prime.pos (Fact.out : p.Prime))
  have h1 : (a * ((p * s : ℕ) : ZMod (8 * p))).val = (a.val * (p * s)) % (8 * p) := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hsp]
  have h2 : (a.val * (p * s)) % (8 * p) = p * ((a.val * s) % 8) := by
    have hstep : (a.val * (p * s)) % (p * 8) = p * ((a.val * s) % 8) := by
      rw [show a.val * (p * s) = p * (a.val * s) by ring]
      exact Nat.mul_mod_mul_left p (a.val * s) 8
    rwa [← Nat.mul_comm 8 p] at hstep
  have h3raw : (a.val * s) % 8 = (s * (a.val % 8)) % 8 := by
    conv_lhs => rw [Nat.mul_mod, Nat.mod_eq_of_lt hs, mul_comm]
  have h3 : GlueM.zeta 8 ^ (a.val * s) = GlueM.zeta 8 ^ (s * (a.val % 8)) := by
    calc
      GlueM.zeta 8 ^ (a.val * s) = GlueM.zeta 8 ^ ((a.val * s) % 8) :=
        (GlueM.zeta_pow_mod 8 (a.val * s)).symm
      _ = GlueM.zeta 8 ^ ((s * (a.val % 8)) % 8) := by rw [h3raw]
      _ = GlueM.zeta 8 ^ (s * (a.val % 8)) := GlueM.zeta_pow_mod 8 (s * (a.val % 8))
  have hz8 : GlueM.zeta (8 * p) ^ p = GlueM.zeta 8 := GlueM.zeta_mul_pow 8 p
  calc
    GlueM.zeta (8 * p) ^ (a * ((p * s : ℕ) : ZMod (8 * p))).val
        = GlueM.zeta (8 * p) ^ ((a.val * (p * s)) % (8 * p)) := by rw [h1]
    _ = GlueM.zeta (8 * p) ^ (p * ((a.val * s) % 8)) := by rw [h2]
    _ = (GlueM.zeta (8 * p) ^ p) ^ ((a.val * s) % 8) := by rw [pow_mul]
    _ = (GlueM.zeta 8) ^ ((a.val * s) % 8) := by rw [hz8]
    _ = GlueM.zeta 8 ^ (a.val * s) := GlueM.zeta_pow_mod 8 (a.val * s)
    _ = GlueM.zeta 8 ^ (s * (a.val % 8)) := h3
    _ = GlueM.zeta 8 ^ (s * (OctalSpike.crtFst h a).val) := by rw [crtFst_val p h a]

-- =====================================================================
-- §2. ИНВЕРСИЯ (не-unit случай): p | n и 2 | n
-- =====================================================================

/-- **Не-unit случай инверсии для χ_{8p}**: если n не единица (2 | n.val или
p | n.val), то Σ_a χ_{8p}(a)·ζ_{8p}^{(a·n).val} = 0 = χ_{8p}(n)·τ.
Два случая:
* p | n.val: CRT-факторизация, ζ-часть зависит от x = crtFst a, сумма по y
  даёт Σχ_p(y) = 0;
* 2 | n.val (n = 2s): НОВЫЙ механизм сдвига a ↦ a + 4p, где 4p·n = 0 в ZMod (8p),
  а χ₈-координата меняет знак (χ₈(x+4) = −χ₈(x)); сумма S равна −S, значит 0. -/
theorem chi2pM_inversion_nonunit (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3)
    (h : Nat.Coprime 8 p) {n : ZMod (8 * p)} (hn : ¬ IsUnit n) :
    (∑ a : ZMod (8 * p), chi2pM p h a * GlueM.zeta (8 * p) ^ (a * n).val) = 0 := by
  have hdisj : 2 ∣ n.val ∨ p ∣ n.val := by
    by_contra hcon
    push_neg at hcon
    have h2 : Nat.Coprime n.val 2 :=
      ((Nat.Prime.coprime_iff_not_dvd (p := 2) (n := n.val) (by norm_num)).mpr hcon.1).symm
    have h8c : Nat.Coprime n.val 8 := by
      have hh := h2.pow_right 3
      simpa using hh
    have hpc : Nat.Coprime n.val p :=
      ((Nat.Prime.coprime_iff_not_dvd (p := p) (n := n.val) (Fact.out : p.Prime)).mpr
        hcon.2).symm
    have hcop : Nat.Coprime n.val (8 * p) := (Nat.coprime_mul_iff_right).mpr ⟨h8c, hpc⟩
    have hu : IsUnit n := by
      have hh := (ZMod.isUnit_iff_coprime n.val (8 * p)).mpr hcop
      simpa [ZMod.natCast_zmod_val] using hh
    exact hn hu
  rcases hdisj with h2dvd | hpdvd
  · -- СЛУЧАЙ 2 | n.val: сдвиг a ↦ a + 4p
    obtain ⟨s, hs⟩ := h2dvd
    have hn_eq : n = ((2 * s : ℕ) : ZMod (8 * p)) := by
      rw [← hs]
      exact (ZMod.natCast_zmod_val n).symm
    rw [hn_eq]
    set F : ZMod (8 * p) → ℂ := fun a =>
      chi2pM p h a * GlueM.zeta (8 * p) ^ (a * ((2 * s : ℕ) : ZMod (8 * p))).val with hF
    have hper : ∀ x : ZMod (8 * p),
        (x + ((4 * p : ℕ) : ZMod (8 * p))) * ((2 * s : ℕ) : ZMod (8 * p)) =
          x * ((2 * s : ℕ) : ZMod (8 * p)) := by
      intro x
      rw [add_mul]
      have hzero : (((4 * p : ℕ)) : ZMod (8 * p)) * ((2 * s : ℕ) : ZMod (8 * p)) = 0 := by
        rw [← Nat.cast_mul, show (4 * p) * (2 * s) = (8 * p) * s by ring, Nat.cast_mul,
          ZMod.natCast_self, zero_mul]
      rw [hzero, add_zero]
    have hstep : (∑ a : ZMod (8 * p), F a) =
        ∑ a : ZMod (8 * p), F (a + ((4 * p : ℕ) : ZMod (8 * p))) := by
      simpa using (Equiv.sum_comp (Equiv.addRight (((4 * p : ℕ)) : ZMod (8 * p))) F).symm
    have hneg : (∑ a : ZMod (8 * p), F (a + ((4 * p : ℕ) : ZMod (8 * p)))) =
        -(∑ a : ZMod (8 * p), F a) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a _
      dsimp [F]
      rw [chi2pM_add_four_p p hp3 h a, hper a, neg_mul]
    have hSS : (∑ a : ZMod (8 * p), F a) = -(∑ a : ZMod (8 * p), F a) := hstep.trans hneg
    have hzero2 : (∑ a : ZMod (8 * p), F a) = 0 := by
      have h2' : (∑ a : ZMod (8 * p), F a) + (∑ a : ZMod (8 * p), F a) = 0 := by
        nth_rewrite 2 [hSS]
        ring
      exact (add_self_eq_zero).mp h2'
    exact hzero2
  · -- СЛУЧАЙ p | n.val: CRT-факторизация
    obtain ⟨s, hs⟩ := hpdvd
    have hslt : s < 8 := by
      have hv : p * s < 8 * p := by
        rw [← hs]
        exact ZMod.val_lt n
      have hv' : p * s < p * 8 := by rwa [mul_comm 8 p] at hv
      exact Nat.lt_of_mul_lt_mul_left hv'
    have hn_eq : n = ((p * s : ℕ) : ZMod (8 * p)) := by
      rw [← hs]
      exact (ZMod.natCast_zmod_val n).symm
    rw [hn_eq]
    let e : ZMod (8 * p) ≃ ZMod 8 × ZMod p := (ZMod.chineseRemainder h).toEquiv
    have hre : (∑ a : ZMod (8 * p),
          chi2pM p h a * GlueM.zeta (8 * p) ^ (a * ((p * s : ℕ) : ZMod (8 * p))).val) =
        ∑ x : ZMod 8, ∑ y : ZMod p,
          chi2pM p h (e.symm (x, y)) *
            GlueM.zeta (8 * p) ^ ((e.symm (x, y) * ((p * s : ℕ) : ZMod (8 * p))).val) := by
      rw [← Equiv.sum_comp e.symm (fun a : ZMod (8 * p) =>
        chi2pM p h a * GlueM.zeta (8 * p) ^ (a * ((p * s : ℕ) : ZMod (8 * p))).val)]
      rw [Fintype.sum_prod_type]
    rw [hre]
    have hterm : ∀ (x : ZMod 8) (y : ZMod p),
        chi2pM p h (e.symm (x, y)) *
            GlueM.zeta (8 * p) ^ ((e.symm (x, y) * ((p * s : ℕ) : ZMod (8 * p))).val) =
          (chi8C x * GlueM.zeta 8 ^ (s * x.val)) * OctalSpike.chiP p y := by
      intro x y
      have h1 : chi2pM p h (e.symm (x, y)) = chi8C x * OctalSpike.chiP p y := by
        have hh := chi2pM_crt_apply p h (x, y)
        rwa [show (ZMod.chineseRemainder h).toEquiv.symm (x, y) = e.symm (x, y) from rfl] at hh
      rw [h1]
      have h2 := zeta_pow_val_pDvd_K2p p h (e.symm (x, y)) s hslt
      have h3 : (OctalSpike.crtFst h (e.symm (x, y))).val = x.val := by
        have hh := crtFst_symm_val p h (x, y)
        rwa [show (ZMod.chineseRemainder h).toEquiv.symm (x, y) = e.symm (x, y) from rfl] at hh
      rw [h2, h3]
      ring
    calc
      (∑ x : ZMod 8, ∑ y : ZMod p,
          chi2pM p h (e.symm (x, y)) *
            GlueM.zeta (8 * p) ^ ((e.symm (x, y) * ((p * s : ℕ) : ZMod (8 * p))).val))
          = ∑ x : ZMod 8, ∑ y : ZMod p,
              (chi8C x * GlueM.zeta 8 ^ (s * x.val)) * OctalSpike.chiP p y := by
            apply Finset.sum_congr rfl
            intro x _
            apply Finset.sum_congr rfl
            intro y _
            exact hterm x y
      _ = ∑ x : ZMod 8, (chi8C x * GlueM.zeta 8 ^ (s * x.val)) *
            (∑ y : ZMod p, OctalSpike.chiP p y) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.mul_sum]
      _ = (∑ x : ZMod 8, chi8C x * GlueM.zeta 8 ^ (s * x.val)) *
            (∑ y : ZMod p, OctalSpike.chiP p y) := by
            rw [Finset.sum_mul]
      _ = 0 := by rw [GlueM.sum_chiP_p_zero p hp3, mul_zero]

/-- **ПОЛНАЯ ИНВЕРСИЯ для χ_{8p}** (все n : ZMod (8p), без гипотез):
Σ_a χ_{8p}(a)·ζ_{8p}^{(a·n).val} = χ_{8p}(n)·τ(χ_{8p}). -/
theorem chi2pM_inversion (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (h : Nat.Coprime 8 p)
    (n : ZMod (8 * p)) :
    (∑ a : ZMod (8 * p), chi2pM p h a * GlueM.zeta (8 * p) ^ (a * n).val) =
      chi2pM p h n * GlueM.gaussTau (8 * p) (chi2pM p h) := by
  by_cases hn : IsUnit n
  · exact GlueM.chi_sum_fourier_eq_of_isUnit (8 * p) (chi2pM_sq_one p h) hn
  · rw [chi2pM_inversion_nonunit p hp3 h hn, MulChar.map_nonunit _ hn, zero_mul]

-- =====================================================================
-- §3. τ(χ_{8p}) = i√(8p): τ(χ₈) = √8, CRT-мультипликативность, сдвиг
-- =====================================================================

/-- **τ(χ₈) = √8** — ПРЯМОЕ вычисление: четыре ненулевых члена
ζ₈ − ζ₈³ − ζ₈⁵ + ζ₈⁷ (см. `tau8_arith`). -/
theorem tau_chi8 : gaussSum chi8C (ZMod.stdAddChar (N := 8)) = ((Real.sqrt 8 : ℝ) : ℂ) := by
  have hgt : gaussSum chi8C (ZMod.stdAddChar (N := 8)) =
      ∑ a : ZMod 8, chi8C a * GlueM.zeta 8 ^ a.val := by
    rw [← GlueM.gaussTauM_eq_gaussSum]
    unfold GlueM.gaussTau
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [GlueM.zeta_pow_val_eq_stdAddChar]
  rw [hgt]
  rw [← GlueM.sum_range_eq_sum_zmod 8
    (fun a : ZMod 8 => chi8C a * GlueM.zeta 8 ^ a.val)]
  have hval : (∑ i ∈ Finset.range 8,
        chi8C ((i : ℕ) : ZMod 8) * GlueM.zeta 8 ^ (((i : ℕ) : ZMod 8)).val) =
      ∑ i ∈ Finset.range 8, chi8C ((i : ℕ) : ZMod 8) * GlueM.zeta 8 ^ i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
  rw [hval]
  have h0 : chi8C ((0 : ℕ) : ZMod 8) = 0 := by
    have hh : ZMod.χ₈ ((0 : ℕ) : ZMod 8) = 0 := by decide
    show ((ZMod.χ₈ ((0 : ℕ) : ZMod 8) : ℤ) : ℂ) = 0
    rw [hh]
    norm_num
  have h1 : chi8C ((1 : ℕ) : ZMod 8) = 1 := by
    have hh : ZMod.χ₈ ((1 : ℕ) : ZMod 8) = 1 := by decide
    show ((ZMod.χ₈ ((1 : ℕ) : ZMod 8) : ℤ) : ℂ) = 1
    rw [hh]
    norm_num
  have h2 : chi8C ((2 : ℕ) : ZMod 8) = 0 := by
    have hh : ZMod.χ₈ ((2 : ℕ) : ZMod 8) = 0 := by decide
    show ((ZMod.χ₈ ((2 : ℕ) : ZMod 8) : ℤ) : ℂ) = 0
    rw [hh]
    norm_num
  have h3 : chi8C ((3 : ℕ) : ZMod 8) = -1 := by
    have hh : ZMod.χ₈ ((3 : ℕ) : ZMod 8) = -1 := by decide
    show ((ZMod.χ₈ ((3 : ℕ) : ZMod 8) : ℤ) : ℂ) = -1
    rw [hh]
    norm_num
  have h4 : chi8C ((4 : ℕ) : ZMod 8) = 0 := by
    have hh : ZMod.χ₈ ((4 : ℕ) : ZMod 8) = 0 := by decide
    show ((ZMod.χ₈ ((4 : ℕ) : ZMod 8) : ℤ) : ℂ) = 0
    rw [hh]
    norm_num
  have h5 : chi8C ((5 : ℕ) : ZMod 8) = -1 := by
    have hh : ZMod.χ₈ ((5 : ℕ) : ZMod 8) = -1 := by decide
    show ((ZMod.χ₈ ((5 : ℕ) : ZMod 8) : ℤ) : ℂ) = -1
    rw [hh]
    norm_num
  have h6 : chi8C ((6 : ℕ) : ZMod 8) = 0 := by
    have hh : ZMod.χ₈ ((6 : ℕ) : ZMod 8) = 0 := by decide
    show ((ZMod.χ₈ ((6 : ℕ) : ZMod 8) : ℤ) : ℂ) = 0
    rw [hh]
    norm_num
  have h7 : chi8C ((7 : ℕ) : ZMod 8) = 1 := by
    have hh : ZMod.χ₈ ((7 : ℕ) : ZMod 8) = 1 := by decide
    show ((ZMod.χ₈ ((7 : ℕ) : ZMod 8) : ℤ) : ℂ) = 1
    rw [hh]
    norm_num
  have hexp : (∑ i ∈ Finset.range 8, chi8C ((i : ℕ) : ZMod 8) * GlueM.zeta 8 ^ i) =
      chi8C ((0 : ℕ) : ZMod 8) * GlueM.zeta 8 ^ (0 : ℕ) +
      chi8C ((1 : ℕ) : ZMod 8) * GlueM.zeta 8 ^ (1 : ℕ) +
      chi8C ((2 : ℕ) : ZMod 8) * GlueM.zeta 8 ^ (2 : ℕ) +
      chi8C ((3 : ℕ) : ZMod 8) * GlueM.zeta 8 ^ (3 : ℕ) +
      chi8C ((4 : ℕ) : ZMod 8) * GlueM.zeta 8 ^ (4 : ℕ) +
      chi8C ((5 : ℕ) : ZMod 8) * GlueM.zeta 8 ^ (5 : ℕ) +
      chi8C ((6 : ℕ) : ZMod 8) * GlueM.zeta 8 ^ (6 : ℕ) +
      chi8C ((7 : ℕ) : ZMod 8) * GlueM.zeta 8 ^ (7 : ℕ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hexp, h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [zero_mul, one_mul, neg_mul, zero_add, add_zero, pow_one]
  exact tau8_arith

/-- (p+8) взаимно просто с 8p, если 8 и p взаимно просты. -/
lemma coprime_add_eight_mul {p : ℕ} (h : Nat.Coprime 8 p) :
    Nat.Coprime (p + 8) (8 * p) := by
  have h1 : (p + 8).Coprime 8 :=
    ((Nat.coprime_add_self_right (m := 8) (n := p)).mpr h).symm
  have h2 : (p + 8).Coprime p := by
    have hh : (8 + p).Coprime p := (Nat.coprime_add_self_left (m := 8) (n := p)).mpr h
    simpa only [show 8 + p = p + 8 from Nat.add_comm 8 p] using hh
  exact (Nat.coprime_mul_iff_right (k := p + 8) (m := 8) (n := p)).mpr ⟨h1, h2⟩

/-- CRT-произведение стандартных аддитивных характеров ψ₈ ⊗ ψ_p на `ZMod (8p)`. -/
noncomputable def psiCRT8p (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 8 p) :
    AddChar (ZMod (8 * p)) ℂ :=
  (ZMod.stdAddChar (N := 8)).compAddMonoidHom (OctalSpike.crtFst h).toAddMonoidHom *
    (ZMod.stdAddChar (N := p)).compAddMonoidHom (OctalSpike.crtSnd h).toAddMonoidHom

/-- Значение ψ_{8p} в точке (p+8). -/
lemma stdAddChar_eight_add_eight (p : ℕ) [NeZero (8 * p)] :
    (ZMod.stdAddChar (N := 8 * p)) (((p + 8 : ℕ)) : ZMod (8 * p)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((p : ℂ) + 8) / ((8 * p : ℕ) : ℂ)) := by
  rw [show (((p + 8 : ℕ)) : ZMod (8 * p)) = ((↑(p + 8) : ℤ) : ZMod (8 * p)) by simp,
    ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- **ψ₈ ⊗ ψ_p = ψ_{8p}·(p+8)**: 1/8 + 1/p = (p+8)/(8p) — сдвиг стандартного
характера (обобщение `OctalSpike.psiCRT_general` с 5 ↦ 8). -/
theorem psiCRT8p_eq_mulShift (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 8 p) :
    psiCRT8p p h =
      (ZMod.stdAddChar (N := 8 * p)).mulShift (((p + 8 : ℕ)) : ZMod (8 * p)) := by
  apply OctalSpike.addChar_ext_one
  rw [AddChar.mulShift_apply, mul_one]
  show (ZMod.stdAddChar (N := 8)) (OctalSpike.crtFst h (1 : ZMod (8 * p))) *
      (ZMod.stdAddChar (N := p)) (OctalSpike.crtSnd h (1 : ZMod (8 * p))) =
    (ZMod.stdAddChar (N := 8 * p)) (((p + 8 : ℕ)) : ZMod (8 * p))
  rw [show (OctalSpike.crtFst h) (1 : ZMod (8 * p)) = (1 : ZMod 8) from map_one _,
    show (OctalSpike.crtSnd h) (1 : ZMod (8 * p)) = (1 : ZMod p) from map_one _,
    OctalSpike.stdAddChar_one 8, OctalSpike.stdAddChar_one p, stdAddChar_eight_add_eight p,
    ← Complex.exp_add]
  congr 1
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp [hp0]

/-- **Перекрёстный множитель**: χ_{8p}(p+8) = χ₈(p)·χ_p(8) = [(2/p)]·[(8/p)] = 1
(при p ≡ 3 mod 4; используется `legendreSym.at_two`: (2/p) = χ₈(p), и
(8/p) = (4/p)·(2/p) = (2/p)). -/
lemma chi2pM_apply_add_eight (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3)
    (h : Nat.Coprime 8 p) :
    chi2pM p h (((p + 8 : ℕ)) : ZMod (8 * p)) = 1 := by
  have hcop : Nat.Coprime (p + 8) (8 * p) := coprime_add_eight_mul h
  rw [← ZMod.coe_unitOfCoprime (p + 8) hcop]
  rw [chi2pM_apply_of_isUnit p h (ZMod.unitOfCoprime (p + 8) hcop)]
  simp only [ZMod.coe_unitOfCoprime, OctalSpike.crtFst_natCast, OctalSpike.crtSnd_natCast]
  rw [show (((p + 8 : ℕ)) : ZMod 8) = ((p : ℕ) : ZMod 8) by
        rw [Nat.cast_add, show (((8 : ℕ)) : ZMod 8) = 0 from ZMod.natCast_self 8, add_zero],
      show (((p + 8 : ℕ)) : ZMod p) = ((8 : ℕ) : ZMod p) by
        rw [Nat.cast_add, show (((p : ℕ)) : ZMod p) = 0 from ZMod.natCast_self p, zero_add]]
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four hp3
  have h2 : chi8C ((p : ℕ) : ZMod 8) = ((legendreSym p 2 : ℤ) : ℂ) := by
    show ((ZMod.χ₈ ((p : ℕ) : ZMod 8) : ℤ) : ℂ) = ((legendreSym p 2 : ℤ) : ℂ)
    rw [← legendreSym.at_two hp2]
  rw [h2, OctalSpike.chiP_natCast_eq_legendreSym p 8]
  have hsq : legendreSym p (2 : ℤ) ^ 2 = 1 := by
    refine legendreSym.sq_one p (a := (2 : ℤ)) ?_
    intro hz
    have hdvd : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 : ℤ) p).mp hz
    have hdvdn : p ∣ 2 := Int.natCast_dvd_natCast.mp hdvd
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvdn
    have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
    exact hp2 (le_antisymm hle hge)
  have h8v : legendreSym p (((8 : ℕ)) : ℤ) = legendreSym p (2 : ℤ) := by
    have hsq2 : legendreSym p (2 : ℤ) * legendreSym p (2 : ℤ) = 1 := by
      rw [← pow_two]
      exact hsq
    rw [show (((8 : ℕ)) : ℤ) = 2 * 2 * 2 by norm_num, legendreSym.mul, legendreSym.mul,
      hsq2, one_mul]
  rw [h8v]
  have hsqC : (((legendreSym p (2 : ℤ)) : ℤ) : ℂ) ^ 2 = 1 := by
    rw [← Int.cast_pow, hsq]
    norm_num
  simpa [pow_two] using hsqC

/-- **Мультипликативность гауссовых сумм в применении к χ_{8p}**:
gaussSum χ_{8p} (ψ₈⊗ψ_p) = τ(χ₈)·τ(χ_p) = √8·(i√p) (CRT, m = 8, n = p). -/
theorem gaussSum_chi2pM_psiCRT (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3)
    (h : Nat.Coprime 8 p) :
    gaussSum (chi2pM p h) (psiCRT8p p h) =
      ((Real.sqrt 8 : ℝ) : ℂ) * (Complex.I * (Real.sqrt p : ℂ)) := by
  have hcrt := OctalSpike.gaussSum_crt h chi8C (OctalSpike.chiP p)
    (ZMod.stdAddChar (N := 8)) (ZMod.stdAddChar (N := p))
  have htau_p : GaussSums.tau p = gaussSum (OctalSpike.chiP p) (ZMod.stdAddChar (N := p)) := rfl
  rw [tau_chi8, ← htau_p, GaussSignTheta2.signGoal_threeModFour p hp3] at hcrt
  simpa [chi2pM, psiCRT8p] using hcrt

/-- **h_tau для 8p**: τ(χ_{−8p}) = i·√(8p) — БЕЗ гипотез (порт
`GlueM.gaussTauM_chi5p` на чётный композит 8p; перекрёстный множитель = 1). -/
theorem gaussTauM_chi2p (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (h : Nat.Coprime 8 p) :
    GlueM.gaussTau (8 * p) (chi2pM p h) =
      Complex.I * (Real.sqrt (((8 * p : ℕ)) : ℝ) : ℂ) := by
  rw [GlueM.gaussTauM_eq_gaussSum]
  let u : (ZMod (8 * p))ˣ := ZMod.unitOfCoprime (p + 8) (coprime_add_eight_mul h)
  have hu : ((u : ZMod (8 * p))) = (((p + 8 : ℕ)) : ZMod (8 * p)) :=
    ZMod.coe_unitOfCoprime (p + 8) _
  have hψu : psiCRT8p p h = (ZMod.stdAddChar (N := 8 * p)).mulShift (u : ZMod (8 * p)) := by
    rw [psiCRT8p_eq_mulShift p h, hu]
  have hmul := gaussSum_mulShift_eq (chi2pM p h) (ZMod.stdAddChar (N := 8 * p)) u
  rw [← hψu, gaussSum_chi2pM_psiCRT p hp3 h] at hmul
  have hquad : (chi2pM p h)⁻¹ = chi2pM p h := MulChar.IsQuadratic.inv (chi2pM_isQuadratic p h)
  have hval : chi2pM p h (u : ZMod (8 * p)) = 1 := by
    rw [hu]
    exact chi2pM_apply_add_eight p hp3 h
  rw [hquad, hval, one_mul] at hmul
  rw [← hmul]
  have hsqrt : ((Real.sqrt (((8 * p : ℕ)) : ℝ)) : ℂ) =
      (Real.sqrt 8 : ℂ) * (Real.sqrt p : ℂ) := by
    rw [show (((8 * p : ℕ)) : ℝ) = (8 : ℝ) * (p : ℝ) by push_cast; ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8), Complex.ofReal_mul]
  rw [hsqrt]
  ring

-- =====================================================================
-- §4. ОСТАТОК (def-цель) И ПЛАН ЗАМЫКАНИЯ
-- =====================================================================
--
-- КЛЮЧЕВОЙ ВЫВОД для родителя: механизм glue ДЛЯ χ_{−8p} РАБОТАЕТ БЕЗ
-- ИЗМЕНЕНИЙ — потому что χ_{−8p} НЕЧЁТЕН (χ₈(−1) = 1, но χ_p(−1) = −1,
-- см. `chi2pM_neg_one`), и log|sin|-пары сокращаются ровно как в K5p.
-- Все χ-специфичные кирпичи каркаса `GlueM.glue_m_formula` для M = 8p
-- УЖЕ ЗАКРЫТЫ ЗДЕСЬ (0 sorry):
--   * hχneg : χ_{8p}(−1) = −1        — `chi2pM_neg_one`;
--   * hq    : χ_{8p}² = 1             — `chi2pM_sq_one`;
--   * h_inv : инверсия (все n)        — `chi2pM_inversion` (unit-случай —
--     `GlueM.chi_sum_fourier_eq_of_isUnit`; не-unit: p | n — CRT + Σχ_p = 0,
--     2 | n — НОВЫЙ СДВИГ a ↦ a + 4p: 4p·n = 0, χ₈(x+4) = −χ₈(x) ⟹ S = −S = 0);
--   * h_tau : τ(χ_{8p}) = i√(8p)      — `gaussTauM_chi2p` (через τ(χ₈) = √8,
--     CRT-мультипликативность `OctalSpike.gaussSum_crt` и перекрёстный
--     множитель χ₈(p)·(8/p) = [(2/p)]² = 1).
--
-- СБОРКА ВЫПОЛНЕНА НИЖЕ (§5–§13; гипотезы каркаса — модуль-нейтральны):
--   (1) `h_fourier` — дословная копия `K5pFinal.h_fourier_general` (generic-M,
--       ~55 строк: ζ_M^M = 1, `FourierSeries.tendsto_sum_zpow_div_neg_log`);
--   (2) `hasSum_l1_general` — копия §2 k5p_final (~100 строк: периодичность
--       частичных сумм + признак Дирихле) с нетривиальностью `chi2pM_ne_one`;
--   (3) `GlueM.glue_m_formula (8p)` с `chi2pM_inversion`/`gaussTauM_chi2p`;
--   (4) мост значений `chi2pC_eq_chi2pM` (chi2p = χ₈·legendreSym ↔ chi2pM:
--       `legendreSym.at_two` + `OctalSpike.chiP_natCast_eq_legendreSym`) ⟹
--       `K2pIdentity.coeff_identity_K2p_proved` даёт ζ-факторизацию
--       ζ_{K2p} = ζ·L(χ_{−8p}) (копия `K5pFinal.zeta_factor_general`);
--   (5) геометрия K2p (порт k5p_final §6 с ω² = −2p, N(a+bω) = a² + 2p·b²,
--       единицы = ±1); residue = πh/√(8p); Абель-мост (копия §8 k5p_final);
--   (6) 🏆 main: (classNumber (K2P p) : ℂ) = −S2/(8p), S2 = Σ_{a<8p} χ_{−8p}(a)·a
--       (численно: p = 3 → 2, p = 7 → 4, p = 19 → 6; S2 = −48, −224, −912).
--
-- def-цель замыкания аналитического слоя (ряд-форма формулы Дирихле), к которой
-- сведётся (1)–(3):

/-- def-цель: ряд Σ χ_{8p}(k+1)/(k+1) сходится к l1DirichletValue (8p) χ_{8p} =
−π·S2/(8p·√(8p)). Все χ-кирпичи hχneg/hq/h_inv/h_tau закрыты выше; остаётся
сборка через `GlueM.glue_m_formula` + h_fourier + hL1 (см. план §4). -/
def glueGoalK2p (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 8 p) : Prop :=
  ∃ L1 : ℂ,
    HasSum (fun k : ℕ => GlueM.l1Term (8 * p) (chi2pM p h) k) L1
      (SummationFilter.conditional ℕ) ∧
    L1 = GlueM.l1DirichletValue (8 * p) (chi2pM p h)

open K2pGround

-- =====================================================================
-- §5. ЗАКРЫТИЕ АНАЛИТИЧЕСКОГО СЛОЯ: формула Дирихле для χ_{−8p}
-- =====================================================================
--
-- Механика `GlueM.glue_m_formula` МОДУЛЬ-НЕЙТРАЛЬНА (generic-M), поэтому сборка —
-- прямое применение к M = 8p: все χ-специфичные кирпичи закрыты в §0–§3
-- (hχneg = `chi2pM_neg_one`, hq = `chi2pM_sq_one`, h_inv = `chi2pM_inversion`,
-- h_tau = `gaussTauM_chi2p`), а h_fourier/hL1 — generic-M порты из `K5pFinal`
-- (`K5pFinal.h_fourier_general`, `K5pFinal.hasSum_l1_general`), доказанные там
-- БЕЗ гипотез о характере (переиспользуются импортом, не копией).

/-- hL1: сходимость ряда Σ χ_{−8p}(k+1)/(k+1) (признак Дирихле; нетривиальность —
`chi2pM_nontrivial`; generic-M порт `K5pFinal.hasSum_l1_general`). -/
theorem hL1_hasSum_chi2pM (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (h : Nat.Coprime 8 p) :
    ∃ L1 : ℂ, HasSum (fun k : ℕ => GlueM.l1Term (8 * p) (chi2pM p h) k) L1
      (SummationFilter.conditional ℕ) := by
  refine K5pFinal.hasSum_l1_general (8 * p) ?_ (chi2pM_nontrivial p hp3 h)
  have := Nat.Prime.two_le (Fact.out : p.Prime)
  omega

/-- **ФОРМУЛА ДИРИХЛЕ ДЛЯ χ_{−8p} (ряд-форма, БЕЗУСЛОВНО)** — замыкание
`glueGoalK2p`: ряд Σ χ_{−8p}(k+1)/(k+1) сходится к `l1DirichletValue (8p) χ_{8p}`
= −π·S2/(8p·√(8p)). -/
theorem glueGoalK2p_closed (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (h : Nat.Coprime 8 p) :
    glueGoalK2p p h := by
  obtain ⟨L1, hL1⟩ := hL1_hasSum_chi2pM p hp3 h
  refine ⟨L1, hL1, ?_⟩
  have hM1 : 1 < 8 * p := by
    have := Nat.Prime.two_le (Fact.out : p.Prime)
    omega
  exact GlueM.glue_m_formula (8 * p) hM1 (chi2pM_neg_one p hp3 h) (chi2pM_sq_one p h)
    (fun a ha1 haM => K5pFinal.h_fourier_general (8 * p) ha1 haM)
    (chi2pM_inversion p hp3 h) (gaussTauM_chi2p p hp3 h) hL1

-- =====================================================================
-- §6. МОСТ ЗНАЧЕНИЙ: chi2pC = chi2pM (χ_{−8p} = χ₈·χ_p ↔ CRT-подъём на 8p)
-- =====================================================================

/-- χ₈ на классе n: chi8C(n mod 8) = ((χ₈ n : ℤ) : ℂ) — мост каста ℕ → ℤ → ZMod 8. -/
lemma chi8C_natCast_eq (n : ℕ) :
    chi8C ((n : ℕ) : ZMod 8) = ((ZMod.χ₈ (n : ℤ) : ℤ) : ℂ) := by
  show ((ZMod.χ₈ ((n : ℕ) : ZMod 8) : ℤ) : ℂ) = ((ZMod.χ₈ (n : ℤ) : ℤ) : ℂ)
  have h : ((n : ℤ) : ZMod 8) = ((n : ℕ) : ZMod 8) := by push_cast; rfl
  rw [h]

/-- **Мост значений**: `K2pIdentity.chi2pC p n = (chi2p p (n:ℤ) : ℂ)` совпадает со
значением `chi2pM p h` на классе `n : ZMod (8p)` — для ВСЕХ n (нули дают 0 с
обеих сторон: χ₈(even) = 0 или p | n). -/
theorem chi2pC_eq_chi2pM (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) :
    K2pIdentity.chi2pC p n = chi2pM p (coprime_eight_of_ne_two hp2) ((n : ℕ) : ZMod (8 * p)) := by
  by_cases hu : IsUnit ((n : ℕ) : ZMod (8 * p))
  · have hcop : Nat.Coprime n (8 * p) := (ZMod.isUnit_iff_coprime n (8 * p)).mp hu
    rw [chi2pM_natCast_of_coprime p (coprime_eight_of_ne_two hp2) n hcop]
    unfold K2pIdentity.chi2pC K2pGround.chi2p
    rw [chi8C_natCast_eq n,
      show OctalSpike.chiP p ((n : ℕ) : ZMod p) = (legendreSym p (n : ℤ) : ℂ) from
        AnalyticFactor.chiNat_eq_legendreSym p n]
    push_cast
    ring
  · rw [MulChar.map_nonunit _ hu]
    unfold K2pIdentity.chi2pC K2pGround.chi2p
    have hncop : ¬ Nat.Coprime n (8 * p) :=
      fun h => hu ((ZMod.isUnit_iff_coprime n (8 * p)).mpr h)
    have hdvd : 2 ∣ n ∨ p ∣ n := by
      by_contra hcon
      push_neg at hcon
      have h2 : Nat.Coprime n 2 :=
        ((Nat.Prime.coprime_iff_not_dvd (p := 2) (n := n) (by norm_num)).mpr hcon.1).symm
      have h8c : Nat.Coprime n 8 := by
        have hh := h2.pow_right 3
        simpa using hh
      have hpc : Nat.Coprime n p :=
        ((Nat.Prime.coprime_iff_not_dvd (p := p) (n := n) (Fact.out : p.Prime)).mpr
          hcon.2).symm
      exact hncop ((Nat.coprime_mul_iff_right).mpr ⟨h8c, hpc⟩)
    have hzero : ZMod.χ₈ (n : ℤ) * legendreSym p (n : ℤ) = 0 := by
      rcases hdvd with h2dvd | hpdvd
      · obtain ⟨k, hk⟩ := h2dvd
        have h8zero : ZMod.χ₈ ((n : ℤ) : ZMod 8) = 0 := by
          rw [hk]
          push_cast
          rw [map_mul]
          have htwo : ZMod.χ₈ (2 : ZMod 8) = 0 := by decide
          rw [htwo, zero_mul]
        rw [h8zero, zero_mul]
      · have h0 : ((n : ℤ) : ZMod p) = 0 := by
          rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]
          exact hpdvd
        rw [(legendreSym.eq_zero_iff (p := p) (n : ℤ)).mpr h0, mul_zero]
    rw [hzero]
    norm_num

-- =====================================================================
-- §7. (G6) ζ-ФАКТОРИЗАЦИЯ: ζ_{K2p}(s) = ζ(s)·L(s, χ_{−8p}) при Re s > 1
-- =====================================================================

/-- **(G6) для K2p**: ζ_{K2p}(s) = ζ(s)·L(s, χ_{−8p}) при Re s > 1 — из ЗАКРЫТОГО
коэффициентного тождества `K2pIdentity.coeff_identity_K2p_proved` (generic-M
аналитический фактор-кирпич `K5pFinal.zeta_factor_general`). -/
theorem zeta_factor_K2p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp2 : p ≠ 2) :
    ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta (K2P p) s =
        riemannZeta s * DirichletCharacter.LFunction (chi2pM p (coprime_eight_of_ne_two hp2)) s := by
  intro s hs
  refine K5pFinal.zeta_factor_general (8 * p) (chi2pM p (coprime_eight_of_ne_two hp2)) ?_ hs
  intro n hn
  rw [K2pIdentity.coeff_identity_K2p_proved p n hn]
  exact Finset.sum_congr rfl (fun d _ => chi2pC_eq_chi2pM p hp2 d)

-- =====================================================================
-- §8. ГЕОМЕТРИЯ K2p: ℚ-базис (1, ω), N(a+bω) = a² + 2p·b²; единицы = ±1;
--     torsionOrder = 2; места (r1 = 0, r2 = 1); regulator = 1; discr = −8p
-- =====================================================================

section Geometry

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ℚ-базис (1, ω) поля K2p (локализация ℤ-базиса 𝓞). -/
noncomputable def qB : Module.Basis (Fin 2) ℚ (K2P p) :=
  (K2pBasisClose.obasis (p := p)).localizationLocalization ℚ (nonZeroDivisors ℤ) (K2P p)

@[simp] lemma qB_zero : qB (p := p) 0 = (1 : K2P p) := by
  simpa [qB] using (K2pBasisClose.coe_obasis_zero (p := p))

@[simp] lemma qB_one : qB (p := p) 1 = omegaK2 p := by
  simpa [qB] using (K2pBasisClose.coe_obasis_one (p := p))

/-- координаты в ℚ-базисе (1, ω): z = u + v·ω ⟹ (u, v). -/
lemma qB_repr_coord {z : K2P p} {u v : ℚ}
    (hz : z = u • (1 : K2P p) + v • omegaK2 p) :
    qB.repr z 0 = u ∧ qB.repr z 1 = v := by
  let c : Fin 2 →₀ ℚ := Finsupp.single 0 u + Finsupp.single 1 v
  have hrepr : qB.repr z = c := by
    calc
      qB.repr z = qB.repr (u • (1 : K2P p) + v • omegaK2 p) := by rw [hz]
      _ = u • qB.repr (1 : K2P p) + v • qB.repr (omegaK2 p) := by
        rw [map_add, map_smul, map_smul]
      _ = u • Finsupp.single 0 (1 : ℚ) + v • Finsupp.single 1 (1 : ℚ) := by
        rw [show qB.repr (1 : K2P p) = Finsupp.single 0 (1 : ℚ) by
          rw [← qB_zero (p := p)]
          exact qB.repr_self 0]
        rw [show qB.repr (omegaK2 p) = Finsupp.single 1 (1 : ℚ) by
          rw [show omegaK2 p = qB 1 by exact (qB_one (p := p)).symm]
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
    algebraMap ℚ (K2P p) a + algebraMap ℚ (K2P p) b * omegaK2 p =
      a • (1 : K2P p) + b • omegaK2 p := by
  rw [Algebra.smul_def, Algebra.smul_def]
  simp

/-- ω² = −2p (рациональная форма). -/
lemma omegaK2_sq_map : omegaK2 p ^ 2 = -(algebraMap ℚ (K2P p) (2 * (p : ℚ))) := by
  simpa using K2pGround.omegaK2_sq p

/-- (u + v·ω)·ω = −2p·v + u·ω (координатное умножение на ω). -/
lemma mul_omega_coord (u v : ℚ) :
    (algebraMap ℚ (K2P p) u + algebraMap ℚ (K2P p) v * omegaK2 p) * omegaK2 p =
      algebraMap ℚ (K2P p) (-(2 * (p : ℚ) * v)) +
        algebraMap ℚ (K2P p) u * omegaK2 p := by
  calc
    (algebraMap ℚ (K2P p) u + algebraMap ℚ (K2P p) v * omegaK2 p) * omegaK2 p
        = algebraMap ℚ (K2P p) u * omegaK2 p +
            algebraMap ℚ (K2P p) v * (omegaK2 p ^ 2) := by ring
    _ = algebraMap ℚ (K2P p) u * omegaK2 p + algebraMap ℚ (K2P p) v *
        (-(algebraMap ℚ (K2P p) (2 * (p : ℚ)))) := by rw [omegaK2_sq_map]
    _ = algebraMap ℚ (K2P p) (-(2 * (p : ℚ) * v)) +
        algebraMap ℚ (K2P p) u * omegaK2 p := by
        have hm : algebraMap ℚ (K2P p) v * algebraMap ℚ (K2P p) (2 * (p : ℚ)) =
            algebraMap ℚ (K2P p) (2 * (p : ℚ) * v) := by
          rw [← map_mul]
          congr 1
          ring
        rw [mul_neg, hm, map_neg]
        ring

/-- Норма элемента x = a + b·ω: N(x) = a² + 2p·b² (детерминант матрицы левого
умножения в ℚ-базисе (1, ω); ср. K5p: N = a² + ab + c5·b²). -/
lemma unit_norm_quad {x : (𝓞 (K2P p))ˣ} {a b : ℤ}
    (hab : (x : K2P p) = algebraMap ℚ (K2P p) (a : ℚ) +
      algebraMap ℚ (K2P p) (b : ℚ) * omegaK2 p) :
    Algebra.norm ℚ (x : K2P p) = (a : ℚ) ^ 2 + (2 * (p : ℚ)) * (b : ℚ) ^ 2 := by
  rw [Algebra.norm_eq_matrix_det qB]
  have hsmul : (x : K2P p) = (a : ℚ) • (1 : K2P p) + (b : ℚ) • omegaK2 p := by
    calc
      (x : K2P p) = algebraMap ℚ (K2P p) (a : ℚ) +
          algebraMap ℚ (K2P p) (b : ℚ) * omegaK2 p := hab
      _ = (a : ℚ) • (1 : K2P p) + (b : ℚ) • omegaK2 p :=
            alg_coord_smul (p := p) (a : ℚ) (b : ℚ)
  have hmul : (x : K2P p) * omegaK2 p =
      algebraMap ℚ (K2P p) (-(2 * (p : ℚ) * (b : ℚ))) +
        algebraMap ℚ (K2P p) (a : ℚ) * omegaK2 p := by
    rw [hab]
    exact mul_omega_coord (p := p) (a : ℚ) (b : ℚ)
  have hrx : qB.repr (x : K2P p) 0 = (a : ℚ) ∧ qB.repr (x : K2P p) 1 = (b : ℚ) :=
    qB_repr_coord hsmul
  have hrm : qB.repr ((x : K2P p) * omegaK2 p) 0 = -(2 * (p : ℚ) * (b : ℚ)) ∧
      qB.repr ((x : K2P p) * omegaK2 p) 1 = (a : ℚ) := by
    have hsm : (x : K2P p) * omegaK2 p =
        (-(2 * (p : ℚ) * (b : ℚ))) • (1 : K2P p) + (a : ℚ) • omegaK2 p :=
      hmul.trans (alg_coord_smul (p := p) (-(2 * (p : ℚ) * (b : ℚ))) (a : ℚ))
    exact qB_repr_coord hsm
  have hM : Algebra.leftMulMatrix qB (x : K2P p) =
      !![(a : ℚ), -(2 * (p : ℚ) * (b : ℚ)); (b : ℚ), (a : ℚ)] := by
    ext i j <;> fin_cases i <;> fin_cases j
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hrx.1]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hrm.1]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hrx.2]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hrm.2]
  rw [hM]
  simp [Matrix.det_fin_two]
  ring

/-- КАЖДАЯ единица 𝓞 K2p равна ±1: |N(x)| = 1 и N = a²+2p·b² ≥ 0 ⟹ N = 1;
4N = (2a)² + 8p·b² = 4 и 8p ≥ 16 ⟹ b = 0, a² = 1. -/
theorem unit_eq_one_or_neg_one (x : (𝓞 (K2P p))ˣ) : x = 1 ∨ x = -1 := by
  classical
  rcases K2pGround.integral_basis_coord (p := p) (x : 𝓞 (K2P p)) with ⟨a, b, hab0⟩
  have hab : (x : K2P p) = algebraMap ℚ (K2P p) (a : ℚ) +
      algebraMap ℚ (K2P p) (b : ℚ) * omegaK2 p := by
    simpa using hab0
  have hN : Algebra.norm ℚ (x : K2P p) =
      (a : ℚ) ^ 2 + (2 * (p : ℚ)) * (b : ℚ) ^ 2 := unit_norm_quad (p := p) hab
  have hnorm1 : |Algebra.norm ℚ (x : K2P p)| = 1 := by
    simpa using (NumberField.Units.norm (K := K2P p) x)
  have hnonneg : 0 ≤ (a : ℚ) ^ 2 + (2 * (p : ℚ)) * (b : ℚ) ^ 2 := by
    have hp0 : (0 : ℚ) ≤ 2 * (p : ℚ) := by positivity
    nlinarith [sq_nonneg (a : ℚ), sq_nonneg (b : ℚ)]
  have hquad : (a : ℚ) ^ 2 + (2 * (p : ℚ)) * (b : ℚ) ^ 2 = 1 := by
    rw [hN] at hnorm1
    rwa [abs_of_nonneg hnonneg] at hnorm1
  have h4 : (2 * (a : ℚ)) ^ 2 + ((8 * p : ℕ) : ℚ) * (b : ℚ) ^ 2 = 4 := by
    have h4' : (4 : ℚ) * ((a : ℚ) ^ 2 + (2 * (p : ℚ)) * (b : ℚ) ^ 2) =
        (2 * (a : ℚ)) ^ 2 + ((8 * p : ℕ) : ℚ) * (b : ℚ) ^ 2 := by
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
    have hle : ((8 * p : ℕ) : ℚ) * (b : ℚ) ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg (2 * (a : ℚ)), h4]
    have hp16 : (16 : ℚ) ≤ ((8 * p : ℕ) : ℚ) := by
      have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      exact_mod_cast (by omega : 16 ≤ 8 * p)
    nlinarith
  subst b
  have ha2 : (a : ℚ) ^ 2 = 1 := by
    simpa using hquad
  rcases (sq_eq_one_iff.mp ha2) with ha | ha
  · left
    have hxK : (x : K2P p) = 1 := by
      have h1 : a = 1 := by exact_mod_cast ha
      rw [h1] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)
  · right
    have hxK : (x : K2P p) = -1 := by
      have h1 : a = -1 := by exact_mod_cast ha
      rw [h1] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)

/-- torsion-элементы K2p: только ±1. -/
lemma torsion_eq_one_or_neg_one (x : NumberField.Units.torsion (K2P p)) :
    (x : (𝓞 (K2P p))ˣ) = 1 ∨ (x : (𝓞 (K2P p))ˣ) = -1 :=
  unit_eq_one_or_neg_one x.1

/-- torsionOrder K2p = 2 (единицы = ±1; структура как в mathlib
`Units.torsionOrder_eq_two_of_odd_finrank`). -/
theorem torsionOrder_eq_two :
    NumberField.Units.torsionOrder (K2P p) = 2 := by
  classical
  letI : Fintype (NumberField.Units.torsion (K2P p)) := Fintype.ofFinite _
  rw [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card]
  refine (Finset.card_eq_two.2
    ⟨1, ⟨-1, ?mem⟩, ?hne, Finset.ext (fun x ↦ ⟨fun _ ↦ ?memIn, fun _ ↦ Finset.mem_univ _⟩)⟩)
  · rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, by ext <;> norm_num⟩
  · simp [← Subtype.coe_ne_coe]
  · rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
    exact torsion_eq_one_or_neg_one x

/-- гомоморфизм в ℝ сохраняет целые числа. -/
lemma ringHom_intCast_K2 (ρ : K2P p →+* ℝ) (n : ℤ) : ρ (n : K2P p) = (n : ℝ) := by
  simpa using congrArg (fun f : ℤ →+* ℝ => f n)
    (RingHom.ext_int (ρ.comp (Int.castRingHom (K2P p))) (Int.castRingHom ℝ))

/-- нет вещественных вложений K2p: (2ω)² = −8p < 0. -/
lemma no_real_embedding_K2 (φ : K2P p →+* ℂ)
    (hφ : NumberField.ComplexEmbedding.IsReal φ) : False := by
  let ρ : K2P p →+* ℝ := hφ.embedding
  have hpos : 0 ≤ ρ ((2 * omegaK2 p) ^ 2) := by
    rw [map_pow]
    exact sq_nonneg (ρ (2 * omegaK2 p))
  have hsq : omegaK2 p ^ 2 = -(((2 * p : ℕ)) : K2P p) := by
    rw [eq_neg_iff_add_eq_zero]
    exact K2pGround.omegaK2_sq_add_nat p
  have h8p : (((8 * p : ℕ)) : K2P p) = 4 * (((2 * p : ℕ)) : K2P p) := by
    rw [show (8 * p : ℕ) = 4 * (2 * p) by ring, Nat.cast_mul, Nat.cast_ofNat]
  have hEq : (2 * omegaK2 p) ^ 2 = -(((8 * p : ℕ)) : K2P p) := by
    calc
      (2 * omegaK2 p) ^ 2 = 4 * omegaK2 p ^ 2 := by ring
      _ = 4 * (-(((2 * p : ℕ)) : K2P p)) := by rw [hsq]
      _ = -(4 * (((2 * p : ℕ)) : K2P p)) := by rw [mul_neg]
      _ = -(((8 * p : ℕ)) : K2P p) := by rw [← h8p]
  have hρp : ρ (((8 * p : ℕ)) : K2P p) = (((8 * p : ℕ)) : ℝ) := by
    calc
      ρ (((8 * p : ℕ)) : K2P p) = ρ ((((8 * p : ℕ) : ℤ) : K2P p)) := by simp
      _ = ((((8 * p : ℕ) : ℤ)) : ℝ) := ringHom_intCast_K2 (p := p) ρ ((8 * p : ℕ) : ℤ)
      _ = (((8 * p : ℕ)) : ℝ) := by simp
  have hneg : ρ ((2 * omegaK2 p) ^ 2) = -((((8 * p : ℕ)) : ℝ)) := by
    rw [hEq, map_neg, hρp]
  have hp0 : 0 < (((8 * p : ℕ)) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by norm_num) (Nat.Prime.pos (Fact.out : p.Prime))
  linarith

/-- вещественных бесконечных мест нет: nrRealPlaces = 0. -/
lemma nrRealPlaces_zero_K2 : NumberField.InfinitePlace.nrRealPlaces (K2P p) = 0 := by
  classical
  haveI : IsEmpty {φ : K2P p →+* ℂ // NumberField.ComplexEmbedding.IsReal φ} :=
    ⟨fun ⟨φ, hφ⟩ => no_real_embedding_K2 φ hφ⟩
  rw [← NumberField.InfinitePlace.card_real_embeddings (K := K2P p)]
  rw [Fintype.card_eq_zero_iff]
  infer_instance

/-- ровно одно комплексное место: nrComplexPlaces = 1
(0 + 2·r₂ = [K2p : ℚ] = 2). -/
lemma nrComplexPlaces_one_K2 : NumberField.InfinitePlace.nrComplexPlaces (K2P p) = 1 := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K2P p)
  rw [nrRealPlaces_zero_K2 (p := p), K2pGround.finrank_K2P (p := p)] at h
  omega

/-- регулятор K2p = 1: одно бесконечное место ⟹ rank = 0; матрица регулятора
индексирована пустым типом, детерминант = 1. -/
theorem regulator_eq_one_K2 : NumberField.Units.regulator (K2P p) = 1 := by
  classical
  have hcard : Fintype.card (NumberField.InfinitePlace (K2P p)) = 1 := by
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    rw [nrRealPlaces_zero_K2 (p := p), nrComplexPlaces_one_K2 (p := p)]
  let e0 : NumberField.InfinitePlace (K2P p) ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
  let w' : NumberField.InfinitePlace (K2P p) := e0.symm 0
  have hw : ∀ w : NumberField.InfinitePlace (K2P p), w = w' := by
    intro w
    apply e0.injective
    have hlt1 : (e0 w).val < 1 := (e0 w).isLt
    have hlt2 : (e0 w').val < 1 := (e0 w').isLt
    apply Fin.ext
    omega
  haveI : IsEmpty {w : NumberField.InfinitePlace (K2P p) // w ≠ w'} := by
    refine ⟨fun x => ?_⟩
    exact x.2 (hw x.1)
  have hrank : NumberField.Units.rank (K2P p) = 0 := by
    change Fintype.card (NumberField.InfinitePlace (K2P p)) - 1 = 0
    rw [hcard]
  haveI : IsEmpty (Fin (NumberField.Units.rank (K2P p))) := by
    rw [hrank]
    exact ⟨fun i => (Nat.not_lt_zero i.val) i.isLt⟩
  let e : {w : NumberField.InfinitePlace (K2P p) // w ≠ w'} ≃
      Fin (NumberField.Units.rank (K2P p)) := Equiv.equivOfIsEmpty _ _
  rw [NumberField.Units.regulator_eq_det (K := K2P p) w' e]
  simp

/-- discr K2p = −8p (закрыто в `K2pBasisClose`). -/
theorem discr_eq_neg_eight_mul :
    NumberField.discr (K2P p) = -(((8 * p : ℕ)) : ℤ) :=
  K2pBasisClose.discr_K2P (p := p)

end Geometry

-- =====================================================================
-- §9. residue ζ_{K2p} И СПЕЦИАЛЬНОЕ ЗНАЧЕНИЕ L(1, χ_{−8p}) = π·h/√(8p)
-- =====================================================================

section SpecialValue

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- (а) residue ζ_{K2p} = π·h(K2p)/√(8p) при геометрических данных
(torsionOrder = 2, regulator = 1, r1 = 0, r2 = 1; discr = −8p — теорема). -/
theorem residue_K2p (htor : NumberField.Units.torsionOrder (K2P p) = 2)
    (hreg : NumberField.Units.regulator (K2P p) = 1)
    (hr0 : NumberField.InfinitePlace.nrRealPlaces (K2P p) = 0)
    (hr1 : NumberField.InfinitePlace.nrComplexPlaces (K2P p) = 1) :
    NumberField.dedekindZeta_residue (K2P p) =
      (Real.pi * (NumberField.classNumber (K2P p) : ℝ)) / Real.sqrt (((8 * p : ℕ)) : ℝ) := by
  rw [NumberField.dedekindZeta_residue_def]
  rw [hr0, hr1, hreg, htor]
  have hdiscr_abs : |(NumberField.discr (K2P p) : ℝ)| = (((8 * p : ℕ)) : ℝ) := by
    rw [discr_eq_neg_eight_mul (p := p), Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hdiscr_abs]
  have hsqrt : Real.sqrt (((8 * p : ℕ)) : ℝ) ≠ 0 := by
    apply (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (Nat.mul_pos (by norm_num) (Nat.Prime.pos (Fact.out : p.Prime))))).ne'
  norm_num
  field_simp [hsqrt]

/-- (G7) **СПЕЦИАЛЬНОЕ ЗНАЧЕНИЕ для K2p**: при факторизации
ζ_{K2p} = ζ·L(χ_{−8p}) на Re s > 1 и геометрии:
L(1, χ_{−8p}) = π·h(K2p)/√(8p) (умножение пределов s → 1⁺). -/
theorem special_value_K2p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp2 : p ≠ 2)
    (hfac : ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta (K2P p) s =
      riemannZeta s * DirichletCharacter.LFunction (chi2pM p (coprime_eight_of_ne_two hp2)) s)
    (htor : NumberField.Units.torsionOrder (K2P p) = 2)
    (hreg : NumberField.Units.regulator (K2P p) = 1)
    (hr0 : NumberField.InfinitePlace.nrRealPlaces (K2P p) = 0)
    (hr1 : NumberField.InfinitePlace.nrComplexPlaces (K2P p) = 1) :
    DirichletCharacter.LFunction (chi2pM p (coprime_eight_of_ne_two hp2)) 1 =
      (Real.pi : ℂ) * (NumberField.classNumber (K2P p) : ℂ) /
        (Real.sqrt (((8 * p : ℕ)) : ℝ) : ℂ) := by
  classical
  have hχ1 : chi2pM p (coprime_eight_of_ne_two hp2) ≠ 1 :=
    chi2pM_ne_one p (Fact.out : p % 4 = 3) (coprime_eight_of_ne_two hp2)
  have hdiff : DifferentiableAt ℂ
      (DirichletCharacter.LFunction (chi2pM p (coprime_eight_of_ne_two hp2))) 1 :=
    DirichletCharacter.differentiableAt_LFunction (chi2pM p (coprime_eight_of_ne_two hp2)) 1
      (Or.inr hχ1)
  have hLnhds : Tendsto (DirichletCharacter.LFunction (chi2pM p (coprime_eight_of_ne_two hp2)))
      (𝓝 (1 : ℂ)) (𝓝 (DirichletCharacter.LFunction (chi2pM p (coprime_eight_of_ne_two hp2)) 1)) :=
    hdiff.continuousAt.tendsto
  have hLreal : Tendsto (fun s : ℝ =>
        DirichletCharacter.LFunction (chi2pM p (coprime_eight_of_ne_two hp2)) (s : ℂ))
      (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (chi2pM p (coprime_eight_of_ne_two hp2)) 1)) :=
    hLnhds.comp HurwitzS1.tendsto_ofReal_nhdsGT_one
  have hz : Tendsto (fun s : ℝ => (((s : ℂ) - 1) * riemannZeta (s : ℂ)))
      (𝓝[>] (1 : ℝ)) (𝓝 1) :=
    riemannZeta_residue_one.comp HurwitzS1.tendsto_ofReal_nhdsGT_one_ne
  have hmul : Tendsto (fun s : ℝ =>
        (((s : ℂ) - 1) * riemannZeta (s : ℂ)) *
          DirichletCharacter.LFunction (chi2pM p (coprime_eight_of_ne_two hp2)) (s : ℂ))
      (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (chi2pM p (coprime_eight_of_ne_two hp2)) 1)) := by
    simpa using (hz.mul hLreal)
  have heq : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ((s : ℂ) - 1) * NumberField.dedekindZeta (K2P p) (s : ℂ) =
        ((s : ℂ) - 1) * riemannZeta (s : ℂ) *
          DirichletCharacter.LFunction (chi2pM p (coprime_eight_of_ne_two hp2)) (s : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsre : 1 < (s : ℂ).re := by simpa using hs
    rw [hfac (s : ℂ) hsre]
    ring
  have hresT : Tendsto (fun s : ℝ =>
        ((s : ℂ) - 1) * NumberField.dedekindZeta (K2P p) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 ((NumberField.dedekindZeta_residue (K2P p) : ℝ) : ℂ)) := by
    simpa using (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT (K2P p))
  have hres_eq : ((NumberField.dedekindZeta_residue (K2P p) : ℝ) : ℂ) =
      DirichletCharacter.LFunction (chi2pM p (coprime_eight_of_ne_two hp2)) 1 :=
    tendsto_nhds_unique (hresT.congr' heq) hmul
  rw [residue_K2p (p := p) htor hreg hr0 hr1] at hres_eq
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] at hres_eq
  exact hres_eq.symm

end SpecialValue

-- =====================================================================
-- §10. АБЕЛЬ-МОСТ: L(1, χ_{−8p}) = сумма условного ряда Σ χ(n)/n
-- =====================================================================

/-- **МОСТ для χ_{−8p}**: L(1, χ_{−8p}) = сумма ряда Дирихле (безусловно;
generic-M Абель-мост `K5pFinal.lfunction_bridge_M`). -/
theorem lfunction_bridge_chi2p (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3)
    (h : Nat.Coprime 8 p) {L1 : ℂ}
    (hL1 : HasSum (fun k : ℕ => GlueM.l1Term (8 * p) (chi2pM p h) k) L1
      (SummationFilter.conditional ℕ)) :
    DirichletCharacter.LFunction (chi2pM p h) 1 = L1 :=
  K5pFinal.lfunction_bridge_M (M := 8 * p)
    (by have := Nat.Prime.two_le (Fact.out : p.Prime); omega)
    (chi2pM_nontrivial p hp3 h) hL1

-- =====================================================================
-- §11. h(−2p) В ФОРМЕ ДИРИХЛЕ: h := −S2/(8p), S2 = Σ_{a mod 8p} χ_{−8p}(a)·a
-- =====================================================================

/-- h(−2p) = −S2/(8p) — форма Дирихле для числа классов ℚ(√−2p) (аналог
`GlueM.hMinus5P`; S2 = `GlueM.Ssum (8p) (chi2pM p h)`). -/
def hMinus2P (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : ℂ :=
  -(GlueM.Ssum (8 * p) (chi2pM p (coprime_eight_of_ne_two hp2))) / ((8 * p : ℕ) : ℂ)

/-- S2 = Σ_{a mod 8p} χ_{−8p}(a)·a как ℤ-сумма (мост к `K2pGround.chi2p`). -/
theorem Ssum_chi2p_eq_zsum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    GlueM.Ssum (8 * p) (chi2pM p (coprime_eight_of_ne_two hp2)) =
      ((∑ i ∈ Finset.range (8 * p), K2pGround.chi2p p (i : ℤ) * (i : ℤ) : ℤ) : ℂ) := by
  unfold GlueM.Ssum
  rw [← GlueM.sum_range_eq_sum_zmod (8 * p)
    (fun a => chi2pM p (coprime_eight_of_ne_two hp2) a * (a.val : ℂ))]
  have hcast : ((∑ i ∈ Finset.range (8 * p), K2pGround.chi2p p (i : ℤ) * (i : ℤ) : ℤ) : ℂ) =
      ∑ i ∈ Finset.range (8 * p),
        ((K2pGround.chi2p p (i : ℤ) * (i : ℤ) : ℤ) : ℂ) := by
    simpa using (map_sum (Int.castRingHom ℂ)
      (fun i : ℕ => K2pGround.chi2p p (i : ℤ) * (i : ℤ)) (Finset.range (8 * p)))
  rw [hcast]
  apply Finset.sum_congr rfl
  intro i hi
  have hlt : i < 8 * p := Finset.mem_range.mp hi
  rw [show ((i : ℕ) : ZMod (8 * p)).val = i by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]]
  rw [← chi2pC_eq_chi2pM p hp2 i]
  unfold K2pIdentity.chi2pC
  push_cast
  ring

/-- связка с h(−2p): l1DirichletValue = π·hMinus2P/√(8p). -/
theorem l1DirichletValue_chi2p_eq_pi_hminus (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    GlueM.l1DirichletValue (8 * p) (chi2pM p (coprime_eight_of_ne_two hp2)) =
      (Real.pi : ℂ) * hMinus2P p hp2 / (Real.sqrt (((8 * p : ℕ)) : ℝ) : ℂ) := by
  unfold GlueM.l1DirichletValue hMinus2P
  have hM0 : ((8 * p : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (by norm_num : (8 : ℕ) ≠ 0) (Fact.out : p.Prime).ne_zero
  have hs0 : (Real.sqrt ((8 * p : ℕ) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    apply ne_of_gt
    apply Real.sqrt_pos.mpr
    exact_mod_cast Nat.mul_pos (by norm_num : (0 : ℕ) < 8) (Nat.Prime.pos (Fact.out : p.Prime))
  field_simp [hM0, hs0]

-- =====================================================================
-- §12. 🏆 ГЛАВНАЯ ТЕОРЕМА: classNumber (K2P p) = h(−2p) = −S2/(8p)
-- =====================================================================

/-- 🏆🏆 **ФИНАЛ K2p**: для ЛЮБОГО простого p ≡ 3 (mod 4) (в частности p = 3:
h(−24) = 2; p = 7: h(−56) = 4; p = 19: h(−152) = 6):
classNumber ℚ(√−2p) = h(−2p) = −S2/(8p), S2 = Σ_{a mod 8p} χ_{−8p}(a)·a.

Путь: ζ_{K2p} = ζ·L(χ_{−8p}) (§7, из закрытого коэффици. тождества k2p_identity)
⟹ special value L(1,χ) = π·h/√(8p) (§9); формула Дирихле ряд-формы (§5) +
Абель-мост (§10) дают L(1,χ) = −π·S2/(8p√(8p)) ⟹ сравнение. -/
theorem main_theorem_K2p (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    (NumberField.classNumber (K2P p) : ℂ) =
      hMinus2P p (K2pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3)) := by
  have hp3 : p % 4 = 3 := Fact.out
  have hp2 : p ≠ 2 := K2pGround.p_ne_two_of_mod_four hp3
  have h : Nat.Coprime 8 p := coprime_eight_of_ne_two hp2
  obtain ⟨L1, hL1, hval⟩ := glueGoalK2p_closed p hp3 h
  have hAbel : DirichletCharacter.LFunction (chi2pM p h) 1 = L1 :=
    lfunction_bridge_chi2p p hp3 h hL1
  have hspec : DirichletCharacter.LFunction (chi2pM p h) 1 =
      (Real.pi : ℂ) * (NumberField.classNumber (K2P p) : ℂ) /
        (Real.sqrt (((8 * p : ℕ)) : ℝ) : ℂ) :=
    special_value_K2p p hp2 (zeta_factor_K2p p hp2)
      (torsionOrder_eq_two (p := p))
      (regulator_eq_one_K2 (p := p)) (nrRealPlaces_zero_K2 (p := p))
      (nrComplexPlaces_one_K2 (p := p))
  have hval' : L1 = (Real.pi : ℂ) * hMinus2P p hp2 /
      (Real.sqrt (((8 * p : ℕ)) : ℝ) : ℂ) := by
    rw [hval]
    exact l1DirichletValue_chi2p_eq_pi_hminus p hp2
  have heq : (Real.pi : ℂ) * (NumberField.classNumber (K2P p) : ℂ) /
        (Real.sqrt (((8 * p : ℕ)) : ℝ) : ℂ) =
      (Real.pi : ℂ) * hMinus2P p hp2 /
        (Real.sqrt (((8 * p : ℕ)) : ℝ) : ℂ) := by
    rw [← hspec, hAbel, hval']
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : (Real.sqrt (((8 * p : ℕ)) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (Nat.mul_pos (by norm_num) (Nat.Prime.pos (Fact.out : p.Prime))))).ne'
  field_simp [hpi, hs] at heq
  exact heq

/-- 🏆 Главная теорема в ЯВНОЙ S2-форме: (classNumber (K2P p) : ℂ) = −S2/(8p). -/
theorem main_theorem_K2p_Ssum (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    (NumberField.classNumber (K2P p) : ℂ) =
      -(GlueM.Ssum (8 * p) (chi2pM p (coprime_eight_of_ne_two
          (K2pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3))))) /
        ((8 * p : ℕ) : ℂ) :=
  main_theorem_K2p p

-- =====================================================================
-- §13. ЧИСЛЕННЫЕ ВИТРИНЫ p = 3, 7, 19: S2 = −48, −224, −912 ⟹ h = 2, 4, 6
--      (правые части S2 посчитаны ЯДРОМ Lean, левые даёт §12)
-- =====================================================================

section Numeric

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : Fact (3 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩

/-- ВИТРИНА p = 3: S2 = Σ_{a<24} χ_{−24}(a)·a = −48 (ядро Lean). -/
theorem ssum_three : (∑ i ∈ Finset.range (8 * 3),
    K2pGround.chi2p 3 (i : ℤ) * (i : ℤ)) = -48 := by decide

/-- ВИТРИНА p = 3: h(−24) = −(−48)/24 = 2. -/
theorem hMinus2P_three : hMinus2P 3 (by norm_num) = 2 := by
  have hp2 : (3 : ℕ) ≠ 2 := by norm_num
  unfold hMinus2P
  rw [Ssum_chi2p_eq_zsum 3 hp2, ssum_three]
  norm_num

/-- ВИТРИНА p = 3: classNumber ℚ(√−6) = 2 (h(−24) = 2). -/
theorem classNumber_K2P_three : (NumberField.classNumber (K2P 3) : ℂ) = 2 := by
  rw [main_theorem_K2p (p := 3)]
  have hbridge : hMinus2P 3 (p_ne_two_of_mod_four (Fact.out : 3 % 4 = 3)) =
      hMinus2P 3 (by norm_num) :=
    congrArg (fun (hp2 : (3 : ℕ) ≠ 2) => hMinus2P 3 hp2) (Subsingleton.elim _ _)
  rw [hbridge]
  exact hMinus2P_three

/-- ВИТРИНА p = 7: S2 = Σ_{a<56} χ_{−56}(a)·a = −224 (ядро Lean). -/
theorem ssum_seven : (∑ i ∈ Finset.range (8 * 7),
    K2pGround.chi2p 7 (i : ℤ) * (i : ℤ)) = -224 := by decide

/-- ВИТРИНА p = 7: h(−56) = −(−224)/56 = 4. -/
theorem hMinus2P_seven : hMinus2P 7 (by norm_num) = 4 := by
  have hp2 : (7 : ℕ) ≠ 2 := by norm_num
  unfold hMinus2P
  rw [Ssum_chi2p_eq_zsum 7 hp2, ssum_seven]
  norm_num

/-- ВИТРИНА p = 7: classNumber ℚ(√−14) = 4 (h(−56) = h(−14) = 4). -/
theorem classNumber_K2P_seven : (NumberField.classNumber (K2P 7) : ℂ) = 4 := by
  rw [main_theorem_K2p (p := 7)]
  have hbridge : hMinus2P 7 (p_ne_two_of_mod_four (Fact.out : 7 % 4 = 3)) =
      hMinus2P 7 (by norm_num) :=
    congrArg (fun (hp2 : (7 : ℕ) ≠ 2) => hMinus2P 7 hp2) (Subsingleton.elim _ _)
  rw [hbridge]
  exact hMinus2P_seven

set_option maxRecDepth 12000 in
/-- ВИТРИНА p = 19: S2 = Σ_{a<152} χ_{−152}(a)·a = −912 (ядро Lean). -/
theorem ssum_nineteen : (∑ i ∈ Finset.range (8 * 19),
    K2pGround.chi2p 19 (i : ℤ) * (i : ℤ)) = -912 := by decide

/-- ВИТРИНА p = 19: h(−152) = −(−912)/152 = 6. -/
theorem hMinus2P_nineteen : hMinus2P 19 (by norm_num) = 6 := by
  have hp2 : (19 : ℕ) ≠ 2 := by norm_num
  unfold hMinus2P
  rw [Ssum_chi2p_eq_zsum 19 hp2, ssum_nineteen]
  norm_num

/-- ВИТРИНА p = 19: classNumber ℚ(√−38) = 6 (h(−152) = 6). -/
theorem classNumber_K2P_nineteen : (NumberField.classNumber (K2P 19) : ℂ) = 6 := by
  rw [main_theorem_K2p (p := 19)]
  have hbridge : hMinus2P 19 (p_ne_two_of_mod_four (Fact.out : 19 % 4 = 3)) =
      hMinus2P 19 (by norm_num) :=
    congrArg (fun (hp2 : (19 : ℕ) ≠ 2) => hMinus2P 19 hp2) (Subsingleton.elim _ _)
  rw [hbridge]
  exact hMinus2P_nineteen

/-- ДВОЙНАЯ СВЕРКА p = 7: χ_{−56}(3) = χ₈(3)·(3/7) = (−1)·(−1) = 1, а из S2-витрины
Σ χ(a)·a ≡ Σ_{a ≡ 3 mod 4}... — прямой численный контроль значения характера. -/
example : chi2pM 7 (coprime_eight_of_ne_two (p := 7) (by norm_num))
    ((3 : ℕ) : ZMod (8 * 7)) = 1 := by
  rw [← chi2pC_eq_chi2pM 7 (by norm_num) 3]
  unfold K2pIdentity.chi2pC
  norm_num [K2pGround.chi2p]

end Numeric

-- =====================================================================
-- АУДИТ ЗАВИСИМОСТЕЙ (ожидаемо — только аксиомы Lean/mathlib)
-- =====================================================================
#print axioms K2pFinal.chi2pM_neg_one
#print axioms K2pFinal.chi2pM_inversion
#print axioms K2pFinal.gaussTauM_chi2p
#print axioms K2pFinal.glueGoalK2p_closed
#print axioms K2pFinal.zeta_factor_K2p
#print axioms K2pFinal.torsionOrder_eq_two
#print axioms K2pFinal.regulator_eq_one_K2
#print axioms K2pFinal.special_value_K2p
#print axioms K2pFinal.lfunction_bridge_chi2p
#print axioms K2pFinal.main_theorem_K2p
#print axioms K2pFinal.classNumber_K2P_three
#print axioms K2pFinal.classNumber_K2P_seven
#print axioms K2pFinal.classNumber_K2P_nineteen

end K2pFinal
