import glue_l1_assembly
import octal_spike
import quad_generic
import fourier_bridge

/-!
# glue_m.lean — GLUEM: аналитический слой для СОСТАВНОГО модуля M = 5p
(namespace `GlueM`; 0 sorry/axiom/admit/unsafe)

Цель (план `OCTAL_CONDUIT_PLAN.md` §2.3(2), «порт Fourier/Abel на составной модуль»):
формула Дирихле для характера Кронекера χ_{−5p} = χ₅ ⊗ χ_p (модуль `M = 5p`):

  L(1, χ_{−5p}) = −π·S5/(5p·√(5p)),   S5 = Σ_{a mod 5p} χ_{−5p}(a)·a,

и, в перспективе, `classNumber ℚ(√−5p) = −S5/(5p)` (связка — `k5p_final`, вне файла).

## §A. АРХИТЕКТУРА: что в `glue_l1_assembly` МОДУЛЬ-СПЕЦИФИЧНО, а что нет

Разбор механизма `glue_l1_assembly` (χ-машинерия для простого p):

1. **Модуль-нейтрально** (переносится на любой `ZMod M`, M > 0, и любой χ):
   * `zeta_pow_p`/`zeta_pow_mod` (ζ = e^{2πi/M}, ζ^M = 1) — только деление на M;
   * `chi_zero`, `sum_chi_zero`, `sq_eq_one_of_quad` — из аксиом `MulChar`
     (для составного модуля суммируем по единицам через биекцию умножения на
     `u : (ZMod M)ˣ`; см. `unitMulEquiv`);
   * пары `(a, −a)`: `val_neg`/`sin_val_neg` (`sin(π(M−a)/M) = sin(πa/M)`),
     `logTerm_neg`, `sum_chi_logTerm_zero` (χ(−1) = −1 ⟹ log-пары сокращаются);
   * `sum_chi_linear`: Σ_a χ(a)·(1/2 − a.val/M) = −S/M (только Σχ = 0);
   * `sum_chi_fourierLimit_eq`: Σ_a χ(a)·fourierLimit M a.val = −iπS/M;
   * HasSum-склейка (`fourier_weighted_series`, `tau_inv_weight`, `glue-каркас`);
   * Абель-мост `lfunction_bridge` — нейтрален по модулю (там p не используется
     вне `HL1.chiNat`); перенос на M = 5p требует лишь повторения его §0–§5.
2. **Модуль-специфично ровно одно место — ИНВЕРСИЯ** (Фурье-инверсия
   Σ_a χ(a)·ζ^{a·n} = χ(n)·τ(χ) при ВСЕХ n, включая НЕ-единицы). В простом p-случае
   не-единица только n = 0 (`ZMod p` — поле). В составном M = 5p есть n ≠ 0 с
   5 | n.val или p | n.val — здесь наивная подстановка a ↦ a·n⁻¹ невозможна.
   В этом файле инверсия для χ_{−5p} ДОКАЗАНА (полностью, без гипотез):
   * общий unit-случай `chi_sum_fourier_eq_of_isUnit` (подстановка на `(ZMod M)ˣ`);
   * не-unit случай `chi5p_inversion_nonunit` — CRT-факторизация
     `ZMod (5p) ≃ ZMod 5 × ZMod p` и сокращение Σ_{x mod 5} χ₅(x) = 0
     (или Σ_y χ_p(y) = 0) — ключевые леммы `zeta_pow_val_fiveDvd`/`zeta_pow_val_pDvd`
     и `chi5p_crt_apply`.
3. **Знак гауссовой суммы τ(χ_{5p}) = i√(5p) — ГОТОВ** (`OctalSpike.tau_chi5p_general`
   через `QuadGeneric.gaussSum_crt_stdAddChar`); мост `gaussTauM_chi5p` замыкает
   кирпич `h_tau` каркаса БЕЗ гипотез (в отличие от `GlueL1.glue_l1_formula`).
4. **Безусловность (ЗАКРЫТО в §11 этого файла)**: кирпичи h_fourier/hL1
   портированы модуль-нейтрально — `h_fourier_general` (порт `FourierBridge`,
   `[NeZero M]`, 1 ≤ a < M) и `hasSum_l1_general` (порт `HL1`: периодичность
   частичных сумм χ + признак Дирихле); формула Дирихле закрыта без гипотез:
   `glue_m_formula_chi5p_unconditional` (+ `glueGoalM_closed`). Каркасные
   версии с гипотезами (`glue_m_formula`, `glue_m_formula_chi5p`) оставлены
   для совместимости. Вне файла остаётся только
   `classNumber ℚ(√−5p) = −S5/(5p)` — мост `k5p_final` (residue/special-value;
   ср. `param_final.hminus_eq_classNumber_param`).

## §B. ЧИСЛЕННЫЕ ВИТРИНЫ (python, p = 7; см. резюме задачи)

α = χ_{−35}(a) = (a/5)·(a/7): a=1..34:
  1,−1,1,1,0,−1,0,−1,1,0,1,1,1,0,0,1,1,−1,−1,0,0,−1,−1,−1,0,−1,1,0,1,0,−1,−1,1,−1.
  α(−1) = α(34) = −1 (χ нечётен); Σ_{a=1}^{34} α(a)·a = −70, h = −S/35 = 2 = h(−35) ✓;
  τ(χ_{−35}) = i·√35 (численно), π·h/√35 = 1.0620521… = частичные суммы Σχ(n)/n ✓.

## §C. СОСТАВ ФАЙЛА

* §1 def-ы (`zeta`, `gaussTau`, `Ssum`, `fourierTerm`, `fourierLimit`, `logTerm`,
  `l1Term`, `fourierWeight`, `l1DirichletValue`, `hMinus5P`);
* §2 ζ-степени (модуль-нейтральные); §3 единицы/χ-машинерия; §4 пары (a, −a);
* §5 свёртка Σχ·fourierLimit; §6 инверсия (unit-случай — общий; не-unit — для χ_{5p});
* §7 конкретика χ_{5p}: нечётность, Σχ = 0 (по ZMod и по range), сдвиги,
  CRT-разложение; §8 мост τ; §9 сборка (каркас + инстанс χ_{5p}); §10 витрины p = 7;
* §11 ЗАКРЫТИЕ: h_fourier/hL1 (модуль-нейтральные порты) + безусловная формула
  `glue_m_formula_chi5p_unconditional`, `glueGoalM_closed`.

Сборка (cwd = ath/lean):
  LEAN_PATH=/home/cc/src/wmw/ath/lean /home/cc/.elan/bin/lake env lean -R . glue_m.lean
-/

noncomputable section

open scoped BigOperators Real
open Finset

namespace GlueM

-- =====================================================================
-- §1. ОПРЕДЕЛЕНИЯ (модуль M — произвольный, с NeZero M)
-- =====================================================================

/-- ζ_M = e^{2πi/M}. -/
def zeta (M : ℕ) : ℂ :=
  Complex.exp (((2 : ℂ) * (Real.pi : ℂ) * Complex.I) / (M : ℂ))

/-- τ(χ) = Σ_{a mod M} χ(a)·ζ_M^{a.val} (гауссова сумма в ζ-форме). -/
def gaussTau (M : ℕ) [NeZero M] (χ : MulChar (ZMod M) ℂ) : ℂ :=
  ∑ a : ZMod M, χ a * zeta M ^ a.val

/-- S(χ) = Σ_{a mod M} χ(a)·a.val. -/
def Ssum (M : ℕ) [NeZero M] (χ : MulChar (ZMod M) ℂ) : ℂ :=
  ∑ a : ZMod M, χ a * (a.val : ℂ)

/-- член Фурье-ряда: ζ_M^{a·(k+1)}/(k+1). -/
def fourierTerm (M a k : ℕ) : ℂ :=
  zeta M ^ (a * (k + 1)) / ((k + 1 : ℕ) : ℂ)

/-- Фурье-предел: −log(2·sin(πa/M)) + i·π·(1/2 − a/M). -/
def fourierLimit (M a : ℕ) : ℂ :=
  -((Real.log (2 * Real.sin ((Real.pi * (a : ℝ)) / (M : ℝ)))) : ℂ) +
    Complex.I * ((Real.pi : ℂ) * ((1 : ℂ) / 2 - (a : ℂ) / (M : ℂ)))

/-- log-часть: −log(2·sin(π·a.val/M)) (в ℂ). -/
def logTerm (M : ℕ) (a : ZMod M) : ℂ :=
  -((Real.log (2 * Real.sin ((Real.pi * (a.val : ℝ)) / (M : ℝ)))) : ℂ)

/-- член ряда L(1,χ): χ(k+1)/(k+1) (n = k+1 как элемент ZMod M). -/
def l1Term (M : ℕ) (χ : MulChar (ZMod M) ℂ) (k : ℕ) : ℂ :=
  χ (((k + 1 : ℕ) : ZMod M)) / ((k + 1 : ℕ) : ℂ)

/-- Σ_a χ(a)·fourierLimit M a.val = −iπS/M (собранное значение). -/
def fourierWeight (M : ℕ) [NeZero M] (χ : MulChar (ZMod M) ℂ) : ℂ :=
  -(Complex.I * ((Real.pi : ℂ) * Ssum M χ) / (M : ℂ))

/-- ЦЕЛЬ: L(1,χ) = −π·S/(M·√M) (формула Дирихле для модуля M). -/
def l1DirichletValue (M : ℕ) [NeZero M] (χ : MulChar (ZMod M) ℂ) : ℂ :=
  -(Real.pi : ℂ) * Ssum M χ / ((M : ℂ) * (Real.sqrt (M : ℝ) : ℂ))

/-- χ_{5p} = χ₅ ⊗ χ_p — характер Кронекера χ_{−5p} (модуль 5p), p ≠ 5. -/
def chi5pM (p : ℕ) [Fact p.Prime] (hp5 : p ≠ 5) : MulChar (ZMod (5 * p)) ℂ :=
  OctalSpike.chi5p p (OctalSpike.coprime_five_of_ne_five hp5)

/-- h(−5p) в форме Дирихле: h := −S5/(5p) (ср. `AnalyticL.hminusDirichlet`). -/
def hMinus5P (p : ℕ) [Fact p.Prime] (hp5 : p ≠ 5) : ℂ :=
  -(Ssum (5 * p) (chi5pM p hp5)) / ((5 * p : ℕ) : ℂ)

/-- def-цель замыкания аналитического слоя (аналог `glueGoal` для 5p): ряд
Σ χ_{5p}(k+1)/(k+1) сходится к l1DirichletValue (5p) χ_{5p}. -/
def glueGoalM (p : ℕ) [Fact p.Prime] (hp5 : p ≠ 5) : Prop :=
  ∃ L1 : ℂ, HasSum (fun k : ℕ => l1Term (5 * p) (chi5pM p hp5) k) L1
      (SummationFilter.conditional ℕ) ∧ L1 = l1DirichletValue (5 * p) (chi5pM p hp5)

/-- 5·p ≠ 0 при простом p (нужно для ZMod.val-лемм). -/
instance instNeZeroFiveMul (p : ℕ) [Fact p.Prime] : NeZero (5 * p) :=
  ⟨Nat.mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero⟩

-- =====================================================================
-- §2. ζ-СТЕПЕНИ: ζ_M^M = 1, редукция показателей
-- =====================================================================

/-- ζ_M^M = 1. -/
lemma zeta_pow_M (M : ℕ) [NeZero M] : zeta M ^ M = 1 := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  rw [show ((M : ℕ) : ℂ) * (((2 : ℂ) * (Real.pi : ℂ) * Complex.I) / (M : ℂ)) =
      (2 : ℂ) * (Real.pi : ℂ) * Complex.I by
    rw [mul_comm]
    exact div_mul_cancel₀ _ (by exact_mod_cast (NeZero.ne M))]
  exact Complex.exp_two_pi_mul_I

/-- ζ_M^{n % M} = ζ_M^n. -/
lemma zeta_pow_mod (M : ℕ) [NeZero M] (n : ℕ) : zeta M ^ (n % M) = zeta M ^ n := by
  calc
    zeta M ^ (n % M) = zeta M ^ (n % M) * 1 := by rw [mul_one]
    _ = zeta M ^ (n % M) * (zeta M ^ M) ^ (n / M) := by rw [zeta_pow_M M, one_pow]
    _ = zeta M ^ (n % M) * zeta M ^ (M * (n / M)) := by rw [pow_mul]
    _ = zeta M ^ (n % M + M * (n / M)) := by rw [← pow_add]
    _ = zeta M ^ n := by rw [Nat.mod_add_div]

/-- ζ_M^{(a·(n : ZMod M)).val} = ζ_M^{a.val·n}: показатель редуцируется по модулю M. -/
lemma zeta_pow_val_mul (M : ℕ) [NeZero M] (a : ZMod M) (n : ℕ) :
    zeta M ^ (a * (n : ZMod M)).val = zeta M ^ (a.val * n) := by
  have h1 : (a * (n : ZMod M)).val = (a.val * (n % M)) % M := by
    rw [ZMod.val_mul, ZMod.val_natCast]
  have h2 : (a.val * n) % M = (a.val * (n % M)) % M :=
    Nat.ModEq.mul_left a.val (Nat.mod_modEq n M).symm
  calc
    zeta M ^ (a * (n : ZMod M)).val
        = zeta M ^ ((a.val * (n % M)) % M) := by rw [h1]
    _ = zeta M ^ ((a.val * n) % M) := by rw [h2]
    _ = zeta M ^ (a.val * n) := zeta_pow_mod M (a.val * n)

/-- ζ_{m·n}^n = ζ_m (нужен переход 5p ↔ p·5). -/
lemma zeta_mul_pow (m n : ℕ) [NeZero m] [NeZero n] : zeta (m * n) ^ n = zeta m := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  push_cast
  push_cast
  field_simp

-- =====================================================================
-- §3. ЕДИНИЦЫ ZMod M И χ-МАШИНЕРИЯ (модуль-нейтрально)
-- =====================================================================

/-- Умножение на единицу `u : (ZMod M)ˣ` — перестановка `ZMod M`. -/
def unitMulEquiv (M : ℕ) (u : (ZMod M)ˣ) : ZMod M ≃ ZMod M where
  toFun a := (u : ZMod M) * a
  invFun a := (↑u⁻¹ : ZMod M) * a
  left_inv a := by
    show (↑u⁻¹ : ZMod M) * ((u : ZMod M) * a) = a
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv a := by
    show (u : ZMod M) * ((↑u⁻¹ : ZMod M) * a) = a
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

@[simp] lemma unitMulEquiv_apply (M : ℕ) (u : (ZMod M)ˣ) (a : ZMod M) :
    unitMulEquiv M u a = (u : ZMod M) * a := rfl

/-- 0 не единица в ZMod M при 1 < M. -/
lemma not_isUnit_zero (M : ℕ) (hM : 1 < M) : ¬ IsUnit (0 : ZMod M) := by
  rintro ⟨u, hu⟩
  have h10 : (1 : ZMod M) = 0 := by
    calc (1 : ZMod M) = ↑(u * u⁻¹) := by simp
      _ = (u : ZMod M) * ↑u⁻¹ := by rw [Units.val_mul]
      _ = 0 := by rw [hu, zero_mul]
  have hdvd : M ∣ 1 := by
    have h : ((1 : ℕ) : ZMod M) = 0 := by simpa using h10
    exact (ZMod.natCast_eq_zero_iff 1 M).mp h
  exact Nat.not_dvd_of_pos_of_lt (by norm_num) hM hdvd

/-- χ(0) = 0 при 1 < M. -/
lemma chi_zero (M : ℕ) (hM : 1 < M) (χ : MulChar (ZMod M) ℂ) : χ 0 = 0 :=
  MulChar.map_nonunit χ (not_isUnit_zero M hM)

/-- χ(a)² = 1 на единицах при χ² = 1. -/
lemma sq_eq_one_of_quad (M : ℕ) {χ : MulChar (ZMod M) ℂ}
    (hq : χ ^ 2 = 1) (a : ZMod M) (ha : IsUnit a) : χ a * χ a = 1 := by
  have h := DFunLike.congr_fun hq a
  rw [pow_two] at h
  simpa [MulChar.one_apply ha] using h

/-- χ(−1) = −1 ⟹ есть единица u с χ(u) ≠ 1 (берём u = −1). -/
lemma exists_unit_ne_one_of_chi_neg_one (M : ℕ) {χ : MulChar (ZMod M) ℂ}
    (hχneg : χ (-1 : ZMod M) = -1) :
    ∃ u : (ZMod M)ˣ, χ (u : ZMod M) ≠ 1 := by
  refine ⟨⟨-1, -1, by ring, by ring⟩, ?_⟩
  change χ (-1 : ZMod M) ≠ 1
  intro h1
  rw [h1] at hχneg
  norm_num at hχneg

/-- Σ_{a : ZMod M} χ(a) = 0 для нетривиального χ (биекция a ↦ u·a на единице u). -/
lemma sum_chi_zero (M : ℕ) [NeZero M] {χ : MulChar (ZMod M) ℂ}
    (hχu : ∃ u : (ZMod M)ˣ, χ (u : ZMod M) ≠ 1) : (∑ a : ZMod M, χ a) = 0 := by
  classical
  rcases hχu with ⟨u, hu⟩
  let S : ℂ := ∑ a : ZMod M, χ a
  have hperm : S = ∑ a : ZMod M, χ ((u : ZMod M) * a) := by
    have hsum : (∑ a : ZMod M, χ ((u : ZMod M) * a)) = ∑ a : ZMod M, χ a := by
      simpa using (Equiv.sum_comp (unitMulEquiv M u) χ)
    simpa [S] using hsum.symm
  have hmap : (∑ a : ZMod M, χ ((u : ZMod M) * a)) =
      ∑ a : ZMod M, χ (u : ZMod M) * χ a := by
    apply Finset.sum_congr rfl
    intro a _
    exact map_mul χ (u : ZMod M) a
  have hfac : S = χ (u : ZMod M) * S := by
    calc
      S = ∑ a : ZMod M, χ ((u : ZMod M) * a) := hperm
      _ = ∑ a : ZMod M, χ (u : ZMod M) * χ a := hmap
      _ = χ (u : ZMod M) * (∑ a : ZMod M, χ a) := by rw [Finset.mul_sum]
      _ = χ (u : ZMod M) * S := by simp [S]
  have hlin : S * (1 - χ (u : ZMod M)) = 0 := by
    calc
      S * (1 - χ (u : ZMod M)) = S - S * χ (u : ZMod M) := by ring
      _ = S - χ (u : ZMod M) * S := by rw [mul_comm]
      _ = S - S := by rw [← hfac]
      _ = 0 := by ring
  have hb1 : (1 : ℂ) - χ (u : ZMod M) ≠ 0 := sub_ne_zero.mpr hu.symm
  have hS : S = 0 := (mul_eq_zero.mp hlin).resolve_right hb1
  simpa [S] using hS

/-- Тривиальная «floor»-сумма: Σ_a χ(a)·⌊a.val/M⌋ = 0 (при a.val < M). -/
lemma sum_chi_floor_zero (M : ℕ) [NeZero M] (χ : MulChar (ZMod M) ℂ) :
    (∑ a : ZMod M, χ a * ((a.val / M : ℕ) : ℂ)) = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  rw [Nat.div_eq_of_lt (ZMod.val_lt a)]
  simp

-- =====================================================================
-- §4. val-АРИФМЕТИКА ПАРЫ (a, −a) И log-СОКРАЩЕНИЕ (модуль-нейтрально)
-- =====================================================================

/-- (−a).val = (M − a.val) % M. -/
lemma val_neg (M : ℕ) [NeZero M] (a : ZMod M) : (-a).val = (M - a.val) % M := by
  have hv : a.val < M := ZMod.val_lt a
  have hsum : a + (((M - a.val) : ℕ) : ZMod M) = 0 := by
    nth_rewrite 1 [← ZMod.natCast_zmod_val a]
    rw [← Nat.cast_add]
    rw [show a.val + (M - a.val) = M by omega]
    exact ZMod.natCast_self M
  have hEqEl : (-a : ZMod M) = (((M - a.val) : ℕ) : ZMod M) :=
    neg_eq_iff_add_eq_zero.mpr hsum
  rw [hEqEl]
  exact ZMod.val_natCast M (M - a.val)

/-- При a ≠ 0: (−a).val = M − a.val. -/
lemma val_neg_of_ne_zero (M : ℕ) [NeZero M] {a : ZMod M} (ha : a ≠ 0) :
    (-a).val = M - a.val := by
  have hM2 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hav : a.val ≠ 0 := by
    intro hz
    exact ha ((ZMod.val_eq_zero a).mp hz)
  have hpos : 0 < a.val := Nat.pos_of_ne_zero hav
  rw [val_neg M a, Nat.mod_eq_of_lt]
  omega

/-- sin-симметрия: sin(π·(−a).val/M) = sin(π·a.val/M). -/
lemma sin_val_neg (M : ℕ) [NeZero M] (a : ZMod M) :
    Real.sin ((Real.pi * ((-a).val : ℝ)) / (M : ℝ)) =
      Real.sin ((Real.pi * (a.val : ℝ)) / (M : ℝ)) := by
  by_cases ha : a = 0
  · subst a
    simp
  · have hval : (-a).val = M - a.val := val_neg_of_ne_zero M ha
    have hle : a.val ≤ M := le_of_lt (ZMod.val_lt a)
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    calc
      Real.sin ((Real.pi * ((-a).val : ℝ)) / (M : ℝ))
          = Real.sin ((Real.pi * ((M : ℝ) - (a.val : ℝ))) / (M : ℝ)) := by
              rw [hval, Nat.cast_sub hle]
      _ = Real.sin (Real.pi - Real.pi * (a.val : ℝ) / (M : ℝ)) := by
              have harg : (Real.pi * ((M : ℝ) - (a.val : ℝ))) / (M : ℝ) =
                  Real.pi - Real.pi * (a.val : ℝ) / (M : ℝ) := by
                field_simp [hM0]
              rw [harg]
      _ = Real.sin ((Real.pi * (a.val : ℝ)) / (M : ℝ)) := by
              exact Real.sin_pi_sub (Real.pi * (a.val : ℝ) / (M : ℝ))

/-- logTerm чётно-симметричен. -/
lemma logTerm_neg (M : ℕ) [NeZero M] (a : ZMod M) : logTerm M (-a) = logTerm M a := by
  unfold logTerm
  rw [sin_val_neg M a]

/-- Σ_a χ(a)·(−log(2 sin(πa/M))) = 0 при χ(−1) = −1. -/
lemma sum_chi_logTerm_zero (M : ℕ) [NeZero M] {χ : MulChar (ZMod M) ℂ}
    (hχneg : χ (-1 : ZMod M) = -1) : (∑ a : ZMod M, χ a * logTerm M a) = 0 := by
  classical
  let g : ZMod M → ℂ := fun a => χ a * logTerm M a
  have hterm (a : ZMod M) : g (-a) = -g a := by
    have hχ : χ (-a) = -χ a := by
      calc
        χ (-a) = χ ((-1 : ZMod M) * a) := (congrArg χ (neg_one_mul a)).symm
        _ = χ (-1 : ZMod M) * χ a := map_mul χ (-1 : ZMod M) a
        _ = -χ a := by rw [hχneg]; simp
    have hl : logTerm M (-a) = logTerm M a := logTerm_neg M a
    dsimp [g]
    rw [hχ, hl]
    ring
  have hsum : (∑ a : ZMod M, g a) + (∑ a : ZMod M, g a) = 0 := by
    calc
      (∑ a : ZMod M, g a) + (∑ a : ZMod M, g a)
          = (∑ a : ZMod M, g a) + (∑ a : ZMod M, g (-a)) := by
              exact congrArg (fun t : ℂ => (∑ a : ZMod M, g a) + t)
                (Equiv.sum_comp (Equiv.neg (ZMod M)) g).symm
      _ = ∑ a : ZMod M, (g a + g (-a)) := by
              exact (Finset.sum_add_distrib (f := g) (g := fun a : ZMod M => g (-a))).symm
      _ = ∑ a : ZMod M, 0 := by
              apply Finset.sum_congr rfl
              intro a _
              rw [hterm a]
              ring
      _ = 0 := by simp
  have htwo : (2 : ℂ) * (∑ a : ZMod M, g a) = 0 := by
    rw [two_mul]
    exact hsum
  have hg0 : (∑ a : ZMod M, g a) = 0 := (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  simpa [g] using hg0

-- =====================================================================
-- §5. СВЁРТКА Σ_a χ(a)·fourierLimit (чистая χ-алгебра, модуль-нейтрально)
-- =====================================================================

/-- Σ_a χ(a)·(1/2 − a.val/M) = −S/M (Σχ = 0). -/
lemma sum_chi_linear (M : ℕ) [NeZero M] {χ : MulChar (ZMod M) ℂ}
    (hχneg : χ (-1 : ZMod M) = -1) :
    (∑ a : ZMod M, χ a * ((1 : ℂ) / 2 - (a.val : ℂ) / (M : ℂ))) =
      -(Ssum M χ) / (M : ℂ) := by
  classical
  have hz : (∑ a : ZMod M, χ a * ((1 : ℂ) / 2)) = 0 := by
    calc
      (∑ a : ZMod M, χ a * ((1 : ℂ) / 2)) = (∑ a : ZMod M, χ a) * ((1 : ℂ) / 2) := by
        rw [← Finset.sum_mul]
      _ = 0 := by
        rw [sum_chi_zero M (exists_unit_ne_one_of_chi_neg_one M hχneg)]
        simp
  have h2 : (∑ a : ZMod M, χ a * ((a.val : ℂ) / (M : ℂ))) = Ssum M χ / (M : ℂ) := by
    calc
      (∑ a : ZMod M, χ a * ((a.val : ℂ) / (M : ℂ)))
          = ∑ a : ZMod M, (χ a * (a.val : ℂ)) / (M : ℂ) := by
              apply Finset.sum_congr rfl
              intro a _
              rw [div_eq_mul_inv]
              ring
      _ = (∑ a : ZMod M, χ a * (a.val : ℂ)) / (M : ℂ) := by rw [← Finset.sum_div]
      _ = Ssum M χ / (M : ℂ) := by rw [Ssum]
  calc
    (∑ a : ZMod M, χ a * ((1 : ℂ) / 2 - (a.val : ℂ) / (M : ℂ)))
        = ∑ a : ZMod M, (χ a * ((1 : ℂ) / 2) - χ a * ((a.val : ℂ) / (M : ℂ))) := by
            apply Finset.sum_congr rfl
            intro a _
            ring
    _ = (∑ a : ZMod M, χ a * ((1 : ℂ) / 2)) -
        ∑ a : ZMod M, χ a * ((a.val : ℂ) / (M : ℂ)) := by
            rw [Finset.sum_sub_distrib]
    _ = 0 - Ssum M χ / (M : ℂ) := by rw [hz, h2]
    _ = -(Ssum M χ) / (M : ℂ) := by rw [zero_sub, ← neg_div]

/-- Σ_a χ(a)·fourierLimit M a.val = fourierWeight M χ. -/
lemma sum_chi_fourierLimit_eq (M : ℕ) [NeZero M] {χ : MulChar (ZMod M) ℂ}
    (hχneg : χ (-1 : ZMod M) = -1) :
    (∑ a : ZMod M, χ a * fourierLimit M a.val) = fourierWeight M χ := by
  classical
  have hlin2 : (∑ a : ZMod M,
        χ a * (Complex.I * ((Real.pi : ℂ) * ((1 : ℂ) / 2 - (a.val : ℂ) / (M : ℂ))))) =
      Complex.I * ((Real.pi : ℂ) *
        (∑ a : ZMod M, χ a * ((1 : ℂ) / 2 - (a.val : ℂ) / (M : ℂ)))) := by
    calc
      (∑ a : ZMod M, χ a * (Complex.I * ((Real.pi : ℂ) *
            ((1 : ℂ) / 2 - (a.val : ℂ) / (M : ℂ)))))
          = ∑ a : ZMod M, (Complex.I * (Real.pi : ℂ)) *
              (χ a * ((1 : ℂ) / 2 - (a.val : ℂ) / (M : ℂ))) := by
              apply Finset.sum_congr rfl
              intro a _
              ring
      _ = (Complex.I * (Real.pi : ℂ)) *
            (∑ a : ZMod M, χ a * ((1 : ℂ) / 2 - (a.val : ℂ) / (M : ℂ))) := by
              rw [Finset.mul_sum]
      _ = Complex.I * ((Real.pi : ℂ) *
            (∑ a : ZMod M, χ a * ((1 : ℂ) / 2 - (a.val : ℂ) / (M : ℂ)))) := by ring
  calc
    (∑ a : ZMod M, χ a * fourierLimit M a.val)
        = ∑ a : ZMod M,
            (χ a * logTerm M a + χ a * (Complex.I * ((Real.pi : ℂ) *
              ((1 : ℂ) / 2 - (a.val : ℂ) / (M : ℂ))))) := by
            apply Finset.sum_congr rfl
            intro a _
            unfold fourierLimit logTerm
            ring
    _ = (∑ a : ZMod M, χ a * logTerm M a) +
        ∑ a : ZMod M, χ a * (Complex.I * ((Real.pi : ℂ) *
          ((1 : ℂ) / 2 - (a.val : ℂ) / (M : ℂ)))) := by
            rw [Finset.sum_add_distrib]
    _ = ∑ a : ZMod M, χ a * (Complex.I * ((Real.pi : ℂ) *
          ((1 : ℂ) / 2 - (a.val : ℂ) / (M : ℂ)))) := by
            rw [sum_chi_logTerm_zero M hχneg, zero_add]
    _ = Complex.I * ((Real.pi : ℂ) *
        (∑ a : ZMod M, χ a * ((1 : ℂ) / 2 - (a.val : ℂ) / (M : ℂ)))) := hlin2
    _ = Complex.I * ((Real.pi : ℂ) * (-(Ssum M χ) / (M : ℂ))) := by
            rw [sum_chi_linear M hχneg]
    _ = fourierWeight M χ := by
            unfold fourierWeight
            ring

-- =====================================================================
-- §6. ИНВЕРСИЯ: unit-случай (общий), не-unit — для χ_{5p}
-- =====================================================================

/-- **Фурье-инверсия для единицы n**: Σ_a χ(a)·ζ^{a·n} = χ(n)·τ  (χ² = 1). -/
lemma chi_sum_fourier_eq_of_isUnit (M : ℕ) [NeZero M] {χ : MulChar (ZMod M) ℂ}
    (hq : χ ^ 2 = 1) {n : ZMod M} (hn : IsUnit n) :
    (∑ a : ZMod M, χ a * zeta M ^ (a * n).val) = χ n * gaussTau M χ := by
  classical
  rcases hn with ⟨u, hu⟩
  let c : ZMod M := ↑u⁻¹
  have hcn : c * n = 1 := by
    rw [← hu]
    show ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * (u : ZMod M) = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hcan : ∀ a : ZMod M, (unitMulEquiv M u⁻¹) a * n = a := by
    intro a
    rw [unitMulEquiv_apply, mul_assoc, mul_comm a n, ← mul_assoc, hcn, one_mul]
  have hre : (∑ a : ZMod M, χ a * zeta M ^ (a * n).val) =
      ∑ a : ZMod M, χ ((unitMulEquiv M u⁻¹) a) * zeta M ^ a.val := by
    rw [← Equiv.sum_comp (unitMulEquiv M u⁻¹)
      (fun b : ZMod M => χ b * zeta M ^ (b * n).val)]
    apply Finset.sum_congr rfl
    intro a _
    rw [hcan a]
  have hsplit : (∑ a : ZMod M, χ ((unitMulEquiv M u⁻¹) a) * zeta M ^ a.val) =
      χ c * gaussTau M χ := by
    have hmap : (∑ a : ZMod M, χ ((unitMulEquiv M u⁻¹) a) * zeta M ^ a.val) =
        ∑ a : ZMod M, (χ c * χ a) * zeta M ^ a.val := by
      apply Finset.sum_congr rfl
      intro a _
      rw [unitMulEquiv_apply, map_mul]
    rw [hmap]
    calc
      (∑ a : ZMod M, (χ c * χ a) * zeta M ^ a.val)
          = ∑ a : ZMod M, χ c * (χ a * zeta M ^ a.val) := by
              apply Finset.sum_congr rfl
              intro a _
              ring
      _ = χ c * ∑ a : ZMod M, χ a * zeta M ^ a.val := by rw [Finset.mul_sum]
      _ = χ c * gaussTau M χ := by rw [gaussTau]
  have hmul : χ n * χ c = 1 := by
    calc
      χ n * χ c = χ (n * c) := (map_mul χ n c).symm
      _ = χ 1 := by rw [show n * c = 1 by rw [mul_comm]; exact hcn]
      _ = 1 := map_one χ
  have hsqn : χ n * χ n = 1 := sq_eq_one_of_quad M hq n ⟨u, hu⟩
  calc
    (∑ a : ZMod M, χ a * zeta M ^ (a * n).val)
        = ∑ a : ZMod M, χ ((unitMulEquiv M u⁻¹) a) * zeta M ^ a.val := hre
    _ = χ c * gaussTau M χ := hsplit
    _ = (χ n)⁻¹ * gaussTau M χ := by
          rw [show χ c = (χ n)⁻¹ from (inv_eq_of_mul_eq_one_right hmul).symm]
    _ = χ n * gaussTau M χ := by
          rw [show (χ n)⁻¹ = χ n from inv_eq_of_mul_eq_one_right hsqn]

-- ---------------------------------------------------------------------
-- §6b. CRT-разложение χ_{5p} и его значения (мост chiP 5 × chiP p)
-- ---------------------------------------------------------------------

/-- χ_{5p} в точках CRT-разложения: χ(e.symm (x,y)) = χ₅(x)·χ_p(y). -/
lemma chi5p_crt_apply (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 5 p) (x : ZMod 5 × ZMod p) :
    OctalSpike.chi5p p h ((ZMod.chineseRemainder h).toEquiv.symm x) =
      OctalSpike.chiP 5 x.1 * OctalSpike.chiP p x.2 := by
  classical
  let e := (ZMod.chineseRemainder h).toEquiv
  have hunit : ∀ x : ZMod 5 × ZMod p, IsUnit (e.symm x) ↔ IsUnit x := by
    intro x
    constructor
    · intro hx
      have h2 : IsUnit ((ZMod.chineseRemainder h) (e.symm x)) :=
        hx.map (ZMod.chineseRemainder h).toRingHom.toMonoidHom
      rwa [show (ZMod.chineseRemainder h) (e.symm x) = x from Equiv.apply_symm_apply e x] at h2
    · intro hx
      exact hx.map (ZMod.chineseRemainder h).symm.toRingHom.toMonoidHom
  have hfst : OctalSpike.crtFst h (e.symm x) = x.1 := by
    show RingHom.fst (ZMod 5) (ZMod p) ((ZMod.chineseRemainder h) (e.symm x)) = x.1
    rw [show (ZMod.chineseRemainder h) (e.symm x) = x from Equiv.apply_symm_apply e x]
    rfl
  have hsnd : OctalSpike.crtSnd h (e.symm x) = x.2 := by
    show RingHom.snd (ZMod 5) (ZMod p) ((ZMod.chineseRemainder h) (e.symm x)) = x.2
    rw [show (ZMod.chineseRemainder h) (e.symm x) = x from Equiv.apply_symm_apply e x]
    rfl
  rw [OctalSpike.chi5p, MulChar.coeToFun_mul, Pi.mul_apply]
  by_cases h1 : IsUnit x.1
  · by_cases h2 : IsUnit x.2
    · have hx : IsUnit (e.symm x) := (hunit x).mpr (Prod.isUnit_iff.mpr ⟨h1, h2⟩)
      rw [OctalSpike.pull_apply_of_isUnit _ _ hx, OctalSpike.pull_apply_of_isUnit _ _ hx]
      change OctalSpike.chiP 5 (OctalSpike.crtFst h (e.symm x)) *
          OctalSpike.chiP p (OctalSpike.crtSnd h (e.symm x)) =
        OctalSpike.chiP 5 x.1 * OctalSpike.chiP p x.2
      rw [hfst, hsnd]
    · have hx : ¬ IsUnit (e.symm x) := fun hh => h2 (Prod.isUnit_iff.mp ((hunit x).mp hh)).2
      rw [OctalSpike.pull_apply_of_not_isUnit _ _ hx]
      rw [OctalSpike.pull_apply_of_not_isUnit _ _ hx]
      rw [MulChar.map_nonunit (OctalSpike.chiP p) h2]
      ring
  · have hx : ¬ IsUnit (e.symm x) := fun hh => h1 (Prod.isUnit_iff.mp ((hunit x).mp hh)).1
    rw [OctalSpike.pull_apply_of_not_isUnit _ _ hx]
    rw [OctalSpike.pull_apply_of_not_isUnit _ _ hx]
    rw [MulChar.map_nonunit (OctalSpike.chiP 5) h1]
    ring

/-- Значение crtSnd на паре: (crtSnd h (e.symm (x,y))).val = y.val. -/
lemma crtSnd_symm_val (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 5 p)
    (x : ZMod 5 × ZMod p) :
    (OctalSpike.crtSnd h ((ZMod.chineseRemainder h).toEquiv.symm x)).val = x.2.val := by
  let e := (ZMod.chineseRemainder h).toEquiv
  have hsnd : OctalSpike.crtSnd h (e.symm x) = x.2 := by
    show RingHom.snd (ZMod 5) (ZMod p) ((ZMod.chineseRemainder h) (e.symm x)) = x.2
    rw [show (ZMod.chineseRemainder h) (e.symm x) = x from Equiv.apply_symm_apply e x]
    rfl
  rw [show (ZMod.chineseRemainder h).toEquiv.symm x = e.symm x from rfl, hsnd]

/-- Значение crtFst на паре: (crtFst h (e.symm (x,y))).val = x.val. -/
lemma crtFst_symm_val (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 5 p)
    (x : ZMod 5 × ZMod p) :
    (OctalSpike.crtFst h ((ZMod.chineseRemainder h).toEquiv.symm x)).val = x.1.val := by
  let e := (ZMod.chineseRemainder h).toEquiv
  have hfst : OctalSpike.crtFst h (e.symm x) = x.1 := by
    show RingHom.fst (ZMod 5) (ZMod p) ((ZMod.chineseRemainder h) (e.symm x)) = x.1
    rw [show (ZMod.chineseRemainder h) (e.symm x) = x from Equiv.apply_symm_apply e x]
    rfl
  rw [show (ZMod.chineseRemainder h).toEquiv.symm x = e.symm x from rfl, hfst]

/-- val crtFst: (crtFst h a).val = a.val % 5. -/
lemma crtFst_val (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 5 p) (a : ZMod (5 * p)) :
    (OctalSpike.crtFst h a).val = a.val % 5 := by
  have h1 : OctalSpike.crtFst h (((a.val : ℕ) : ZMod (5 * p))) = ((a.val : ℕ) : ZMod 5) :=
    map_natCast (OctalSpike.crtFst h) a.val
  rw [ZMod.natCast_zmod_val a] at h1
  rw [h1, ZMod.val_natCast]

/-- val crtSnd: (crtSnd h a).val = a.val % p. -/
lemma crtSnd_val (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 5 p) (a : ZMod (5 * p)) :
    (OctalSpike.crtSnd h a).val = a.val % p := by
  have h1 : OctalSpike.crtSnd h (((a.val : ℕ) : ZMod (5 * p))) = ((a.val : ℕ) : ZMod p) :=
    map_natCast (OctalSpike.crtSnd h) a.val
  rw [ZMod.natCast_zmod_val a] at h1
  rw [h1, ZMod.val_natCast]

-- ---------------------------------------------------------------------
-- §6c. Не-unit инверсия: явная арифметика ζ-показателей
-- ---------------------------------------------------------------------

/-- Случай 5 | n.val (n = 5s): ζ_{5p}^{a·(5s)} = ζ_p^{s·(crtSnd a).val}. -/
lemma zeta_pow_val_fiveDvd (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 5 p)
    (a : ZMod (5 * p)) (s : ℕ) (hs : s < p) :
    zeta (5 * p) ^ (a * ((5 * s : ℕ) : ZMod (5 * p))).val =
      zeta p ^ (s * (OctalSpike.crtSnd h a).val) := by
  have hs5 : 5 * s < 5 * p := by
    have := Nat.mul_lt_mul_of_pos_left hs (by norm_num : (0 : ℕ) < 5)
    simpa [Nat.mul_comm] using this
  have h1 : (a * ((5 * s : ℕ) : ZMod (5 * p))).val = (a.val * (5 * s)) % (5 * p) := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hs5]
  have h2 : (a.val * (5 * s)) % (5 * p) = 5 * ((a.val * s) % p) := by
    rw [show a.val * (5 * s) = 5 * (a.val * s) by ring]
    exact Nat.mul_mod_mul_left 5 (a.val * s) p
  have h3raw : (a.val * s) % p = (s * (a.val % p)) % p := by
    conv_lhs => rw [show a.val * s = s * a.val by ring, Nat.mul_mod, Nat.mod_eq_of_lt hs]
  have hz5 : zeta (5 * p) ^ 5 = zeta p := by
    rw [show 5 * p = p * 5 from Nat.mul_comm 5 p]
    exact zeta_mul_pow p 5
  have h3 : zeta p ^ (a.val * s) = zeta p ^ (s * (a.val % p)) := by
    calc
      zeta p ^ (a.val * s) = zeta p ^ ((a.val * s) % p) :=
        (zeta_pow_mod p (a.val * s)).symm
      _ = zeta p ^ ((s * (a.val % p)) % p) := by rw [h3raw]
      _ = zeta p ^ (s * (a.val % p)) := zeta_pow_mod p (s * (a.val % p))
  calc
    zeta (5 * p) ^ (a * ((5 * s : ℕ) : ZMod (5 * p))).val
        = zeta (5 * p) ^ ((a.val * (5 * s)) % (5 * p)) := by rw [h1]
    _ = zeta (5 * p) ^ (5 * ((a.val * s) % p)) := by rw [h2]
    _ = (zeta (5 * p) ^ 5) ^ ((a.val * s) % p) := by rw [pow_mul]
    _ = (zeta p) ^ ((a.val * s) % p) := by rw [hz5]
    _ = zeta p ^ (a.val * s) := zeta_pow_mod p (a.val * s)
    _ = zeta p ^ (s * (a.val % p)) := h3
    _ = zeta p ^ (s * (OctalSpike.crtSnd h a).val) := by rw [crtSnd_val p h a]

/-- Случай p | n.val (n = ps): ζ_{5p}^{a·(ps)} = ζ₅^{s·(crtFst a).val}. -/
lemma zeta_pow_val_pDvd (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 5 p)
    (a : ZMod (5 * p)) (s : ℕ) (hs : s < 5) :
    zeta (5 * p) ^ (a * ((p * s : ℕ) : ZMod (5 * p))).val =
      zeta 5 ^ (s * (OctalSpike.crtFst h a).val) := by
  have hsp : p * s < 5 * p := by
    have h1 : s ≤ 4 := by omega
    calc p * s ≤ p * 4 := Nat.mul_le_mul_left p h1
      _ < 5 * p := by
            rw [show p * 4 = 4 * p from Nat.mul_comm p 4]
            exact Nat.mul_lt_mul_of_pos_right (by norm_num : 4 < 5)
              (Nat.Prime.pos (Fact.out : p.Prime))
  have h1 : (a * ((p * s : ℕ) : ZMod (5 * p))).val = (a.val * (p * s)) % (5 * p) := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hsp]
  have h2 : (a.val * (p * s)) % (5 * p) = p * ((a.val * s) % 5) := by
    have hstep : (a.val * (p * s)) % (p * 5) = p * ((a.val * s) % 5) := by
      rw [show a.val * (p * s) = p * (a.val * s) by ring]
      exact Nat.mul_mod_mul_left p (a.val * s) 5
    rwa [← Nat.mul_comm 5 p] at hstep
  have h3raw : (a.val * s) % 5 = (s * (a.val % 5)) % 5 := by
    conv_lhs => rw [Nat.mul_mod, Nat.mod_eq_of_lt hs, mul_comm]
  have h3 : zeta 5 ^ (a.val * s) = zeta 5 ^ (s * (a.val % 5)) := by
    calc
      zeta 5 ^ (a.val * s) = zeta 5 ^ ((a.val * s) % 5) :=
        (zeta_pow_mod 5 (a.val * s)).symm
      _ = zeta 5 ^ ((s * (a.val % 5)) % 5) := by rw [h3raw]
      _ = zeta 5 ^ (s * (a.val % 5)) := zeta_pow_mod 5 (s * (a.val % 5))
  calc
    zeta (5 * p) ^ (a * ((p * s : ℕ) : ZMod (5 * p))).val
        = zeta (5 * p) ^ ((a.val * (p * s)) % (5 * p)) := by rw [h1]
    _ = zeta (5 * p) ^ (p * ((a.val * s) % 5)) := by rw [h2]
    _ = (zeta (5 * p) ^ p) ^ ((a.val * s) % 5) := by rw [pow_mul]
    _ = (zeta 5) ^ ((a.val * s) % 5) := by rw [zeta_mul_pow 5 p]
    _ = zeta 5 ^ (a.val * s) := zeta_pow_mod 5 (a.val * s)
    _ = zeta 5 ^ (s * (a.val % 5)) := h3
    _ = zeta 5 ^ (s * (OctalSpike.crtFst h a).val) := by rw [crtFst_val p h a]

-- =====================================================================
-- §7. КОНКРЕТИКА χ_{5p}: НЕЧЁТНОСТЬ, НУЛЕВАЯ СУММА, СДВИГИ
-- =====================================================================

/-- χ₅(−1) = 1 (5 ≡ 1 mod 4: −1 — квадрат mod 5). -/
theorem chiP_five_neg_one : OctalSpike.chiP 5 (-1 : ZMod 5) = 1 := by
  show AnalyticL.chi_p 5 (-1 : ZMod 5) = 1
  rw [AnalyticL.chi_p_apply]
  have hrc : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n 5]; norm_num
  have hqc := quadraticChar_neg_one (F := ZMod 5) hrc
  rw [ZMod.card 5] at hqc
  rw [hqc, ZMod.χ₄_nat_one_mod_four (by norm_num : 5 % 4 = 1)]
  norm_num

/-- χ₅(2) = −1 (2 — не квадрат mod 5). -/
theorem chiP_five_two : OctalSpike.chiP 5 ((2 : ℕ) : ZMod 5) = -1 := by
  show AnalyticL.chi_p 5 ((2 : ℕ) : ZMod 5) = -1
  rw [AnalyticL.chi_p_apply]
  have h := (quadraticChar_neg_one_iff_not_isSquare (F := ZMod 5) (a := ((2 : ℕ) : ZMod 5)))
  rw [h.mpr (by decide)]
  norm_num

/-- Σ_{x mod 5} χ₅(x) = 0 (нетривиален: χ₅(3) = −1). -/
lemma sum_chiP_five_zero : (∑ x : ZMod 5, OctalSpike.chiP 5 x) = 0 := by
  refine GlueL1.sum_chi_zero 5 ⟨(3 : ZMod 5), ?_, ?_⟩
  · exact isUnit_iff_ne_zero.mpr (by decide : (3 : ZMod 5) ≠ 0)
  · change (OctalSpike.chiP 5) ((3 : ℕ) : ZMod 5) ≠ 1
    rw [OctalSpike.chiP_five_three]
    norm_num

/-- Σ_{y mod p} χ_p(y) = 0 при p ≡ 3 mod 4 (χ_p(−1) = −1). -/
lemma sum_chiP_p_zero (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    (∑ y : ZMod p, OctalSpike.chiP p y) = 0 := by
  show (∑ y : ZMod p, AnalyticL.chi_p p y) = 0
  exact GlueL1.sum_chi_zero p
    (GlueL1.exists_unit_ne_one_of_chi_neg_one p (AnalyticL.chi_p_neg_one p hp3))

/-- **χ_{5p}(−1) = −1** (нечётность χ_{−5p}): χ₅(−1)·χ_p(−1) = 1·(−1). -/
theorem chi5p_neg_one (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (hp5 : p ≠ 5) :
    chi5pM p hp5 (-1 : ZMod (5 * p)) = -1 := by
  let h := OctalSpike.coprime_five_of_ne_five hp5
  have hM : (chi5pM p hp5) = OctalSpike.chi5p p h := rfl
  rw [hM]
  let u : (ZMod (5 * p))ˣ := ⟨-1, -1, by ring, by ring⟩
  have hu : (u : ZMod (5 * p)) = -1 := rfl
  rw [← hu, OctalSpike.chi5p_apply_of_isUnit h u]
  have h1 : OctalSpike.crtFst h (u : ZMod (5 * p)) = -1 := by
    rw [hu]
    simpa using map_neg (OctalSpike.crtFst h) (1 : ZMod (5 * p))
  have h2 : OctalSpike.crtSnd h (u : ZMod (5 * p)) = -1 := by
    rw [hu]
    simpa using map_neg (OctalSpike.crtSnd h) (1 : ZMod (5 * p))
  rw [h1, h2, chiP_five_neg_one]
  show (1 : ℂ) * AnalyticL.chi_p p (-1 : ZMod p) = -1
  rw [AnalyticL.chi_p_neg_one p hp3]
  ring

/-- χ_{5p}² = 1 (квадратичность). -/
lemma chi5p_sq_one (p : ℕ) [Fact p.Prime] (hp5 : p ≠ 5) :
    (chi5pM p hp5) ^ 2 = 1 :=
  MulChar.IsQuadratic.sq_eq_one
    (OctalSpike.chi5p_isQuadratic p (OctalSpike.coprime_five_of_ne_five hp5))

/-- **Σ_{a mod 5p} χ_{5p}(a) = 0** (полная сумма; суммируем по всем a : ZMod (5p)). -/
theorem sum_chi5p_zero (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (hp5 : p ≠ 5) :
    (∑ a : ZMod (5 * p), chi5pM p hp5 a) = 0 :=
  sum_chi_zero (5 * p)
    (exists_unit_ne_one_of_chi_neg_one (5 * p) (chi5p_neg_one p hp3 hp5))

/-- Σ_a over `range M` совпадает с суммой по `ZMod M`. -/
lemma sum_range_eq_sum_zmod (M : ℕ) [NeZero M] (F : ZMod M → ℂ) :
    (∑ i ∈ Finset.range M, F ((i : ℕ) : ZMod M)) = ∑ a : ZMod M, F a := by
  refine Finset.sum_bij (fun i (_ : i ∈ Finset.range M) => ((i : ℕ) : ZMod M))
    ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_univ _
  · intro i hi j hj hij
    have hmod : i % M = j % M := (ZMod.natCast_eq_natCast_iff i j M).mp hij
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] at hmod
    exact hmod
  · intro a _
    exact ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), by rw [ZMod.natCast_zmod_val]⟩
  · intro i _
    rfl

/-- **Σ_{a=0}^{5p−1} χ_{5p}(a) = 0** (range-форма полной суммы). -/
theorem sum_range_chi5p_zero (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (hp5 : p ≠ 5) :
    (∑ a ∈ Finset.range (5 * p), chi5pM p hp5 ((a : ℕ) : ZMod (5 * p))) = 0 := by
  rw [sum_range_eq_sum_zmod (5 * p) (fun a => chi5pM p hp5 a)]
  exact sum_chi5p_zero p hp3 hp5

/-- Сдвиг: χ_{5p}(a + 5p) = χ_{5p}(a) (в ZMod (5p): a + 5p = a). -/
lemma chi5p_add_self (p : ℕ) [Fact p.Prime] (hp5 : p ≠ 5) (a : ZMod (5 * p)) :
    chi5pM p hp5 (a + ((5 * p : ℕ) : ZMod (5 * p))) = chi5pM p hp5 a := by
  rw [ZMod.natCast_self (5 * p), add_zero]

/-- Сдвиг в нат-форме: χ_{5p}(n + 5p) = χ_{5p}(n). -/
lemma chi5p_natCast_add_self (p : ℕ) [Fact p.Prime] (hp5 : p ≠ 5) (n : ℕ) :
    chi5pM p hp5 ((n + 5 * p : ℕ) : ZMod (5 * p)) =
      chi5pM p hp5 ((n : ℕ) : ZMod (5 * p)) := by
  rw [Nat.cast_add, ZMod.natCast_self (5 * p), add_zero]

-- =====================================================================
-- §8. НЕ-UNIT ИНВЕРСИЯ И ПОЛНАЯ ИНВЕРСИЯ ДЛЯ χ_{5p}
-- =====================================================================

/-- **Не-unit случай инверсии для χ_{5p}**: если n не единица (5 | n.val или
p | n.val), то Σ_a χ_{5p}(a)·ζ_{5p}^{(a·n).val} = 0 = χ_{5p}(n)·τ. -/
theorem chi5p_inversion_nonunit (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (hp5 : p ≠ 5)
    {n : ZMod (5 * p)} (hn : ¬ IsUnit n) :
    (∑ a : ZMod (5 * p), chi5pM p hp5 a * zeta (5 * p) ^ (a * n).val) = 0 := by
  let h := OctalSpike.coprime_five_of_ne_five hp5
  let χ := chi5pM p hp5
  have hχn : χ n = 0 := MulChar.map_nonunit χ hn
  have hdisj : 5 ∣ n.val ∨ p ∣ n.val := by
    by_contra hcon
    push_neg at hcon
    have h5 : ¬ 5 ∣ n.val := hcon.1
    have hp' : ¬ p ∣ n.val := hcon.2
    have hcop5 : n.val.Coprime 5 :=
      ((Nat.Prime.coprime_iff_not_dvd (p := 5) (by decide : Nat.Prime 5)).mpr h5).symm
    have hcopp : n.val.Coprime p :=
      ((Nat.Prime.coprime_iff_not_dvd (p := p) (Fact.out : p.Prime)).mpr hp').symm
    have hcop : n.val.Coprime (5 * p) :=
      (Nat.coprime_mul_iff_right (m := 5) (n := p) (k := n.val)).mpr ⟨hcop5, hcopp⟩
    have hu : IsUnit n := by
      have hh := (ZMod.isUnit_iff_coprime n.val (5 * p)).mpr hcop
      simpa [ZMod.natCast_zmod_val] using hh
    exact hn hu
  rcases hdisj with ⟨s, hs⟩ | ⟨s, hs⟩
  · -- случай 5 | n.val
    have hslt : s < p := by
      have := ZMod.val_lt n
      omega
    have hn_eq : n = ((5 * s : ℕ) : ZMod (5 * p)) := by
      rw [← hs]
      exact (ZMod.natCast_zmod_val n).symm
    rw [hn_eq]
    let e : ZMod (5 * p) ≃ ZMod 5 × ZMod p := (ZMod.chineseRemainder h).toEquiv
    have hre : (∑ a : ZMod (5 * p),
          χ a * zeta (5 * p) ^ (a * ((5 * s : ℕ) : ZMod (5 * p))).val) =
        ∑ x : ZMod 5, ∑ y : ZMod p,
          χ (e.symm (x, y)) *
            zeta (5 * p) ^ ((e.symm (x, y) * ((5 * s : ℕ) : ZMod (5 * p))).val) := by
      rw [← Equiv.sum_comp e.symm (fun a : ZMod (5 * p) =>
        χ a * zeta (5 * p) ^ (a * ((5 * s : ℕ) : ZMod (5 * p))).val)]
      rw [Fintype.sum_prod_type]
    rw [hre]
    have hterm : ∀ (x : ZMod 5) (y : ZMod p),
        χ (e.symm (x, y)) *
            zeta (5 * p) ^ ((e.symm (x, y) * ((5 * s : ℕ) : ZMod (5 * p))).val) =
          OctalSpike.chiP 5 x * (OctalSpike.chiP p y * zeta p ^ (s * y.val)) := by
      intro x y
      have h1 : χ (e.symm (x, y)) = OctalSpike.chiP 5 x * OctalSpike.chiP p y := by
        have := chi5p_crt_apply p h (x, y)
        rwa [show (ZMod.chineseRemainder h).toEquiv.symm (x, y) = e.symm (x, y) from rfl] at this
      rw [h1]
      have h2 := zeta_pow_val_fiveDvd p h (e.symm (x, y)) s hslt
      have h3 : (OctalSpike.crtSnd h (e.symm (x, y))).val = y.val := by
        have := crtSnd_symm_val p h (x, y)
        rwa [show (ZMod.chineseRemainder h).toEquiv.symm (x, y) = e.symm (x, y) from rfl] at this
      rw [h2, h3]
      ring
    calc
      (∑ x : ZMod 5, ∑ y : ZMod p,
          χ (e.symm (x, y)) *
            zeta (5 * p) ^ ((e.symm (x, y) * ((5 * s : ℕ) : ZMod (5 * p))).val))
          = ∑ x : ZMod 5, ∑ y : ZMod p,
              OctalSpike.chiP 5 x * (OctalSpike.chiP p y * zeta p ^ (s * y.val)) := by
              apply Finset.sum_congr rfl
              intro x _
              apply Finset.sum_congr rfl
              intro y _
              exact hterm x y
      _ = ∑ x : ZMod 5, OctalSpike.chiP 5 x *
            (∑ y : ZMod p, OctalSpike.chiP p y * zeta p ^ (s * y.val)) := by
              apply Finset.sum_congr rfl
              intro x _
              rw [Finset.mul_sum]
      _ = (∑ x : ZMod 5, OctalSpike.chiP 5 x) *
            (∑ y : ZMod p, OctalSpike.chiP p y * zeta p ^ (s * y.val)) := by
              rw [Finset.sum_mul]
      _ = 0 := by rw [sum_chiP_five_zero, zero_mul]
  · -- случай p | n.val
    have hslt : s < 5 := by
      by_contra h5
      have h5' : 5 ≤ s := le_of_not_gt h5
      have hv := ZMod.val_lt n
      have hmul : p * s < p * 5 := by
        calc p * s = n.val := hs.symm
          _ < 5 * p := hv
          _ = p * 5 := Nat.mul_comm 5 p
      have hle : p * 5 ≤ p * s := Nat.mul_le_mul_left p h5'
      omega
    have hn_eq : n = ((p * s : ℕ) : ZMod (5 * p)) := by
      rw [← hs]
      exact (ZMod.natCast_zmod_val n).symm
    rw [hn_eq]
    let e : ZMod (5 * p) ≃ ZMod 5 × ZMod p := (ZMod.chineseRemainder h).toEquiv
    have hre : (∑ a : ZMod (5 * p),
          χ a * zeta (5 * p) ^ (a * ((p * s : ℕ) : ZMod (5 * p))).val) =
        ∑ x : ZMod 5, ∑ y : ZMod p,
          χ (e.symm (x, y)) *
            zeta (5 * p) ^ ((e.symm (x, y) * ((p * s : ℕ) : ZMod (5 * p))).val) := by
      rw [← Equiv.sum_comp e.symm (fun a : ZMod (5 * p) =>
        χ a * zeta (5 * p) ^ (a * ((p * s : ℕ) : ZMod (5 * p))).val)]
      rw [Fintype.sum_prod_type]
    rw [hre]
    have hterm : ∀ (x : ZMod 5) (y : ZMod p),
        χ (e.symm (x, y)) *
            zeta (5 * p) ^ ((e.symm (x, y) * ((p * s : ℕ) : ZMod (5 * p))).val) =
          (OctalSpike.chiP 5 x * zeta 5 ^ (s * x.val)) * OctalSpike.chiP p y := by
      intro x y
      have h1 : χ (e.symm (x, y)) = OctalSpike.chiP 5 x * OctalSpike.chiP p y := by
        have := chi5p_crt_apply p h (x, y)
        rwa [show (ZMod.chineseRemainder h).toEquiv.symm (x, y) = e.symm (x, y) from rfl] at this
      rw [h1]
      have h2 := zeta_pow_val_pDvd p h (e.symm (x, y)) s hslt
      have h3 : (OctalSpike.crtFst h (e.symm (x, y))).val = x.val := by
        have := crtFst_symm_val p h (x, y)
        rwa [show (ZMod.chineseRemainder h).toEquiv.symm (x, y) = e.symm (x, y) from rfl] at this
      rw [h2, h3]
      ring
    calc
      (∑ x : ZMod 5, ∑ y : ZMod p,
          χ (e.symm (x, y)) *
            zeta (5 * p) ^ ((e.symm (x, y) * ((p * s : ℕ) : ZMod (5 * p))).val))
          = ∑ x : ZMod 5, ∑ y : ZMod p,
              (OctalSpike.chiP 5 x * zeta 5 ^ (s * x.val)) * OctalSpike.chiP p y := by
              apply Finset.sum_congr rfl
              intro x _
              apply Finset.sum_congr rfl
              intro y _
              exact hterm x y
      _ = ∑ x : ZMod 5, (OctalSpike.chiP 5 x * zeta 5 ^ (s * x.val)) *
            (∑ y : ZMod p, OctalSpike.chiP p y) := by
              apply Finset.sum_congr rfl
              intro x _
              rw [Finset.mul_sum]
      _ = (∑ x : ZMod 5, OctalSpike.chiP 5 x * zeta 5 ^ (s * x.val)) *
            (∑ y : ZMod p, OctalSpike.chiP p y) := by
              rw [Finset.sum_mul]
      _ = 0 := by rw [sum_chiP_p_zero p hp3, mul_zero]

/-- **ПОЛНАЯ ИНВЕРСИЯ для χ_{5p}** (все n : ZMod (5p), без гипотез):
Σ_a χ_{5p}(a)·ζ_{5p}^{(a·n).val} = χ_{5p}(n)·τ(χ_{5p}). -/
theorem chi5p_inversion (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (hp5 : p ≠ 5)
    (n : ZMod (5 * p)) :
    (∑ a : ZMod (5 * p), chi5pM p hp5 a * zeta (5 * p) ^ (a * n).val) =
      chi5pM p hp5 n * gaussTau (5 * p) (chi5pM p hp5) := by
  by_cases hn : IsUnit n
  · exact chi_sum_fourier_eq_of_isUnit (5 * p) (chi5p_sq_one p hp5) hn
  · rw [chi5p_inversion_nonunit p hp3 hp5 hn, MulChar.map_nonunit _ hn, zero_mul]

-- =====================================================================
-- §9. МОСТ τ: gaussTau (5p) χ_{5p} = i·√(5p)  (через OctalSpike/QuadGeneric)
-- =====================================================================

/-- ζ_M^{a.val} = stdAddChar a (общая форма; пруф модуль-нейтрален). -/
lemma zeta_pow_val_eq_stdAddChar (M : ℕ) [NeZero M] (a : ZMod M) :
    zeta M ^ a.val = (ZMod.stdAddChar (N := M)) a := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  unfold zeta
  rw [← Complex.exp_nat_mul]
  congr 1
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  field_simp

/-- Мост: gaussTau-форма = gaussSum-форма (почленно). -/
lemma gaussTauM_eq_gaussSum (M : ℕ) [NeZero M] (χ : MulChar (ZMod M) ℂ) :
    gaussTau M χ = gaussSum χ (ZMod.stdAddChar (N := M)) := by
  unfold gaussTau gaussSum
  apply Finset.sum_congr rfl
  intro a _
  rw [zeta_pow_val_eq_stdAddChar]

/-- **h_tau для 5p**: τ(χ_{5p}) = i·√(5p) — БЕЗ гипотез (OctalSpike.tau_chi5p_general
через мультипликативность гауссовых сумм CRT `QuadGeneric.gaussSum_crt_stdAddChar`). -/
theorem gaussTauM_chi5p (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (hp5 : p ≠ 5) :
    gaussTau (5 * p) (chi5pM p hp5) = Complex.I * (Real.sqrt ((5 * p : ℕ) : ℝ) : ℂ) := by
  have h := gaussTauM_eq_gaussSum (5 * p) (chi5pM p hp5)
  rw [h]
  have hsq : ((5 * p : ℕ) : ℝ) = 5 * (p : ℝ) := by push_cast; ring
  rw [hsq]
  exact OctalSpike.tau_chi5p_general p hp3 hp5

-- =====================================================================
-- §10. СБОРКА: tau_mul_l1Term → HasSum-склейка → формула Дирихле
-- =====================================================================

/-- Терм-тождество: Σ_a χ(a)·fourierTerm a.val k = τ·χ(k+1)/(k+1) (инверсия). -/
lemma tau_mul_l1Term (M : ℕ) [NeZero M] (χ : MulChar (ZMod M) ℂ)
    (h_inv : ∀ n : ZMod M, (∑ a : ZMod M, χ a * zeta M ^ (a * n).val) =
      χ n * gaussTau M χ) (k : ℕ) :
    (∑ a : ZMod M, χ a * fourierTerm M a.val k) = gaussTau M χ * l1Term M χ k := by
  classical
  let n : ZMod M := ((k + 1 : ℕ) : ZMod M)
  have hsum := h_inv n
  have hconv : (∑ a : ZMod M, χ a * zeta M ^ (a * n).val) =
      ∑ a : ZMod M, χ a * zeta M ^ (a.val * (k + 1)) := by
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    simpa [n] using (zeta_pow_val_mul M a (k + 1))
  have hsum' : (∑ a : ZMod M, χ a * zeta M ^ (a.val * (k + 1))) = χ n * gaussTau M χ := by
    rw [hconv] at hsum
    exact hsum
  have hdiv : (∑ a : ZMod M, (χ a * zeta M ^ (a.val * (k + 1))) / ((k + 1 : ℕ) : ℂ)) =
      (χ n * gaussTau M χ) / ((k + 1 : ℕ) : ℂ) := by
    rw [← Finset.sum_div]
    exact congrArg (fun x : ℂ => x / ((k + 1 : ℕ) : ℂ)) hsum'
  have hterm : ∀ a : ZMod M, (χ a * zeta M ^ (a.val * (k + 1))) / ((k + 1 : ℕ) : ℂ) =
      χ a * fourierTerm M a.val k := by
    intro a
    unfold fourierTerm
    rw [div_eq_mul_inv]
    ring
  calc
    (∑ a : ZMod M, χ a * fourierTerm M a.val k)
        = ∑ a : ZMod M, (χ a * zeta M ^ (a.val * (k + 1))) / ((k + 1 : ℕ) : ℂ) := by
            apply Finset.sum_congr rfl
            intro a _
            exact (hterm a).symm
    _ = (χ n * gaussTau M χ) / ((k + 1 : ℕ) : ℂ) := hdiv
    _ = gaussTau M χ * l1Term M χ k := by
      unfold l1Term
      rw [div_eq_mul_inv]
      ring

/-- Взвешенный Фурье-ряд (по a : ZMod M) из кирпича h_fourier. -/
lemma fourier_weighted_series (M : ℕ) [NeZero M] {χ : MulChar (ZMod M) ℂ}
    (hχ0 : χ 0 = 0)
    (h_fourier : ∀ a : ℕ, 1 ≤ a → a < M →
      HasSum (fun k : ℕ => fourierTerm M a k) (fourierLimit M a)
        (SummationFilter.conditional ℕ)) :
    HasSum (fun k : ℕ => ∑ a : ZMod M, χ a * fourierTerm M a.val k)
      (∑ a : ZMod M, χ a * fourierLimit M a.val) (SummationFilter.conditional ℕ) := by
  classical
  have hf (a : ZMod M) : HasSum (fun k : ℕ => χ a * fourierTerm M a.val k)
      (χ a * fourierLimit M a.val) (SummationFilter.conditional ℕ) := by
    by_cases ha : a = 0
    · subst a
      have hzer : (fun k : ℕ => χ 0 * fourierTerm M 0 k) = fun _ : ℕ => (0 : ℂ) := by
        ext k
        rw [hχ0]
        simp [fourierTerm]
      have hv : χ 0 * fourierLimit M 0 = 0 := by
        rw [hχ0]
        simp
      simpa [hzer, hv] using (hasSum_zero :
        HasSum (fun k : ℕ => (0 : ℂ)) (0 : ℂ) (SummationFilter.conditional ℕ))
    · have hval0 : a.val ≠ 0 := fun hz => ha ((ZMod.val_eq_zero a).mp hz)
      have hval1 : 1 ≤ a.val := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hval0)
      have hval2 : a.val < M := ZMod.val_lt a
      exact (h_fourier a.val hval1 hval2).mul_left (χ a)
  exact hasSum_sum (s := (Finset.univ : Finset (ZMod M))) (fun i _ => hf i)

/-- Взвешенный ряд = τ·(ряд L1), свёрнутый к fourierWeight M χ. -/
lemma fourier_weighted_tau_series (M : ℕ) [NeZero M] {χ : MulChar (ZMod M) ℂ}
    (hχneg : χ (-1 : ZMod M) = -1) (hχ0 : χ 0 = 0)
    (h_inv : ∀ n : ZMod M, (∑ a : ZMod M, χ a * zeta M ^ (a * n).val) =
      χ n * gaussTau M χ)
    (h_fourier : ∀ a : ℕ, 1 ≤ a → a < M →
      HasSum (fun k : ℕ => fourierTerm M a k) (fourierLimit M a)
        (SummationFilter.conditional ℕ)) :
    HasSum (fun k : ℕ => gaussTau M χ * l1Term M χ k) (fourierWeight M χ)
      (SummationFilter.conditional ℕ) := by
  have h1 := fourier_weighted_series M hχ0 h_fourier
  have h2 : HasSum (fun k : ℕ => gaussTau M χ * l1Term M χ k)
      (∑ a : ZMod M, χ a * fourierLimit M a.val) (SummationFilter.conditional ℕ) :=
    h1.congr_fun (fun k => (tau_mul_l1Term M χ h_inv k).symm)
  rwa [sum_chi_fourierLimit_eq M hχneg] at h2

/-- алгебра последнего шага: τ⁻¹·fourierWeight = l1DirichletValue при τ = i·√M. -/
lemma tau_inv_weight (M : ℕ) [NeZero M] {χ : MulChar (ZMod M) ℂ}
    (h_tau : gaussTau M χ = Complex.I * (Real.sqrt (M : ℝ) : ℂ)) :
    (gaussTau M χ)⁻¹ * fourierWeight M χ = l1DirichletValue M χ := by
  rw [h_tau]
  unfold fourierWeight l1DirichletValue
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hpos : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hs0 : (Real.sqrt (M : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt ((Real.sqrt_pos).mpr hpos))
  have hgen (s y : ℂ) (hs0 : s ≠ 0) (hp0c : (M : ℂ) ≠ 0) :
      (Complex.I * s)⁻¹ * (-((Complex.I * y) / (M : ℂ))) = -(y / ((M : ℂ) * s)) := by
    have hIinv : Complex.I⁻¹ = -Complex.I := by
      have h : Complex.I * (-Complex.I) = 1 := by
        rw [mul_neg, Complex.I_mul_I]
        norm_num
      exact inv_eq_of_mul_eq_one_right h
    rw [mul_inv, hIinv]
    field_simp [hs0, hp0c, Complex.I_ne_zero]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hgen (Real.sqrt (M : ℝ) : ℂ) ((Real.pi : ℂ) * Ssum M χ) hs0 hM0]
  ring

/-- **СБОРКА (каркас, общий модуль M)**: из χ(−1) = −1, χ² = 1, Фурье-кирпича
h_fourier, инверсии h_inv, знака τ и сходимости hL1 следует формула Дирихле
L(1,χ) = −π·S/(M·√M). -/
theorem glue_m_formula (M : ℕ) [NeZero M] (hM1 : 1 < M) {χ : MulChar (ZMod M) ℂ}
    (hχneg : χ (-1 : ZMod M) = -1) (hq : χ ^ 2 = 1)
    (h_fourier : ∀ a : ℕ, 1 ≤ a → a < M →
      HasSum (fun k : ℕ => fourierTerm M a k) (fourierLimit M a)
        (SummationFilter.conditional ℕ))
    (h_inv : ∀ n : ZMod M, (∑ a : ZMod M, χ a * zeta M ^ (a * n).val) =
      χ n * gaussTau M χ)
    (h_tau : gaussTau M χ = Complex.I * (Real.sqrt (M : ℝ) : ℂ))
    {L1 : ℂ} (hL1 : HasSum (fun k : ℕ => l1Term M χ k) L1
      (SummationFilter.conditional ℕ)) :
    L1 = l1DirichletValue M χ := by
  let τ : ℂ := gaussTau M χ
  have hχ0 : χ 0 = 0 := chi_zero M hM1 χ
  have hτmul : HasSum (fun k : ℕ => τ * l1Term M χ k) (τ * L1)
      (SummationFilter.conditional ℕ) := by
    dsimp [τ]
    exact hL1.mul_left (gaussTau M χ)
  have hwt := fourier_weighted_tau_series M hχneg hχ0 h_inv h_fourier
  have hsame : HasSum (fun k : ℕ => τ * l1Term M χ k) (fourierWeight M χ)
      (SummationFilter.conditional ℕ) := by
    simpa [τ] using hwt
  have hτL : τ * L1 = fourierWeight M χ := by
    dsimp [τ] at hτmul
    exact HasSum.unique hτmul hsame
  have hτ0 : τ ≠ 0 := by
    dsimp [τ]
    rw [h_tau]
    apply mul_ne_zero
    · exact Complex.I_ne_zero
    · have hpos : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt ((Real.sqrt_pos).mpr hpos))
  calc
    L1 = τ⁻¹ * (τ * L1) := by rw [← mul_assoc, inv_mul_cancel₀ hτ0, one_mul]
    _ = τ⁻¹ * fourierWeight M χ := by rw [hτL]
    _ = l1DirichletValue M χ := by
      dsimp [τ]
      exact tau_inv_weight M h_tau

/-- **ФОРМУЛА ДИРИХЛЕ ДЛЯ χ_{5p}** (каркас): при кирпичах h_fourier/hL1
(оба модуль-нейтральны; см. docstring §A) сумма ряда L1 равна −π·S5/(5p·√(5p)).
Все χ-специфичные кирпичи (нечётность, нулевая сумма, инверсия, τ) доказаны
в этом файле БЕЗ гипотез. Безусловная (без h_fourier/hL1) версия —
`glue_m_formula_chi5p_unconditional` (§11c). -/
theorem glue_m_formula_chi5p (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (hp5 : p ≠ 5)
    (h_fourier : ∀ a : ℕ, 1 ≤ a → a < 5 * p →
      HasSum (fun k : ℕ => fourierTerm (5 * p) a k) (fourierLimit (5 * p) a)
        (SummationFilter.conditional ℕ))
    {L1 : ℂ} (hL1 : HasSum (fun k : ℕ => l1Term (5 * p) (chi5pM p hp5) k) L1
      (SummationFilter.conditional ℕ)) :
    L1 = l1DirichletValue (5 * p) (chi5pM p hp5) := by
  have hM1 : 1 < 5 * p := by
    have := Nat.Prime.two_le (Fact.out : p.Prime)
    omega
  exact glue_m_formula (5 * p) hM1 (chi5p_neg_one p hp3 hp5) (chi5p_sq_one p hp5)
    h_fourier (chi5p_inversion p hp3 hp5) (gaussTauM_chi5p p hp3 hp5) hL1

/-- связка с h(−5p): l1DirichletValue = π·hMinus5P/√(5p). -/
theorem l1DirichletValue_chi5p_eq_pi_hminus (p : ℕ) [Fact p.Prime] (hp5 : p ≠ 5) :
    l1DirichletValue (5 * p) (chi5pM p hp5) =
      (Real.pi : ℂ) * hMinus5P p hp5 / (Real.sqrt ((5 * p : ℕ) : ℝ) : ℂ) := by
  unfold l1DirichletValue hMinus5P Ssum
  have hM0 : ((5 * p : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (by norm_num : (5 : ℕ) ≠ 0) (Fact.out : p.Prime).ne_zero
  have hs0 : (Real.sqrt ((5 * p : ℕ) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    apply ne_of_gt
    apply Real.sqrt_pos.mpr
    exact_mod_cast Nat.mul_pos (by norm_num : (0:ℕ) < 5) (Nat.Prime.pos (Fact.out : p.Prime))
  field_simp [hM0, hs0] <;> ring

-- =====================================================================
-- §11. ЗАКРЫТИЕ КИРПИЧЕЙ h_fourier/hL1 (модуль-нейтральный порт W-E5)
--     И БЕЗУСЛОВНАЯ ФОРМУЛА ДИРИХЛЕ ДЛЯ χ_{5p}
-- =====================================================================

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

section FourierL1Port

open Filter
open scoped Topology

/-! ### §11a. h_fourier на составном модуле M
(порт `FourierBridge.h_fourier_proved`: механика модуль-нейтральна,
`[Fact p.Prime]` заменён на `[NeZero M]`, 1 ≤ a < M). -/

/-- Терм-мост: `fourierTerm M a k = e^{ix(k+1)}/(k+1)`, если `(x:ℂ) = 2πa/M`. -/
lemma fourierTerm_eq_exp (M : ℕ) (a k : ℕ) (x : ℝ)
    (hx : (x : ℂ) = (2 : ℂ) * (Real.pi : ℂ) * (a : ℂ) / (M : ℂ)) :
    fourierTerm M a k =
      Complex.exp (x * Complex.I) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) := by
  unfold fourierTerm zeta
  rw [← Complex.exp_nat_mul]
  rw [← Complex.exp_nat_mul]
  congr 1
  rw [hx]
  rw [Nat.cast_mul]
  ring

/-- I-часть `fourierLimit` как вещественное число. -/
lemma fourierLimit_I_part (M : ℕ) [NeZero M] (a : ℕ) :
    Complex.I * ((Real.pi : ℂ) * ((1 : ℂ) / 2 - (a : ℂ) / (M : ℂ))) =
      Complex.I * (((Real.pi / 2 - (Real.pi * (a : ℝ)) / (M : ℝ)) : ℝ) : ℂ) := by
  apply congrArg (fun z : ℂ => Complex.I * z)
  apply Complex.ext
  · simp [Complex.div_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    field_simp [show (M : ℝ) ≠ 0 by exact_mod_cast (NeZero.ne M)]
  · simp [Complex.div_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]

/-- Каноническая форма `fourierLimit M a`. -/
lemma fourierLimit_form (M : ℕ) [NeZero M] (a : ℕ) :
    fourierLimit M a =
      -(((Real.log (2 * Real.sin ((Real.pi * (a : ℝ)) / (M : ℝ)))) : ℂ)) +
        Complex.I * (((Real.pi / 2 - (Real.pi * (a : ℝ)) / (M : ℝ)) : ℝ) : ℂ) := by
  unfold fourierLimit
  rw [fourierLimit_I_part M a]

/-- Предел-мост: `fourierLimit M a = −log(1 − e^{ix})` при `x = 2πa/M ∈ (0, 2π)`. -/
lemma fourierLimit_eq_neg_log (M : ℕ) [NeZero M] {a : ℕ} (ha1 : 1 ≤ a) (haM : a < M)
    (x : ℝ) (hx : x = 2 * ((Real.pi * (a : ℝ)) / (M : ℝ))) :
    fourierLimit M a = -Complex.log (1 - Complex.exp (x * Complex.I)) := by
  subst x
  have hx₀ : 0 < 2 * ((Real.pi * (a : ℝ)) / (M : ℝ)) := by
    have ha0r : 0 < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one ha1)
    have hM0r : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
    have ht : 0 < (Real.pi * (a : ℝ)) / (M : ℝ) := div_pos (mul_pos Real.pi_pos ha0r) hM0r
    exact mul_pos (by norm_num) ht
  have hx₁ : 2 * ((Real.pi * (a : ℝ)) / (M : ℝ)) < 2 * Real.pi := by
    have hM0r : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
    have haMr : (a : ℝ) < (M : ℝ) := by exact_mod_cast haM
    have ht : (Real.pi * (a : ℝ)) / (M : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hM0r]
      exact mul_lt_mul_of_pos_left haMr Real.pi_pos
    exact mul_lt_mul_of_pos_left ht (by norm_num)
  rw [FourierSeries.log_one_sub_exp_mul_I (x := 2 * ((Real.pi * (a : ℝ)) / (M : ℝ))) hx₀ hx₁]
  rw [fourierLimit_form M a]
  apply Complex.ext
  · simp [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  · simp [Complex.add_im, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]

/-- **h_fourier на составном модуле**: ряд Фурье `Σ_{k≥0} ζ_M^{a(k+1)}/(k+1)`
сходится (условно, классические частичные суммы) к `fourierLimit M a` для
`1 ≤ a < M` — БЕЗУСЛОВНО для любого M > 0. -/
theorem h_fourier_general (M : ℕ) [NeZero M] {a : ℕ} (ha1 : 1 ≤ a) (haM : a < M) :
    HasSum (fun k : ℕ => fourierTerm M a k) (fourierLimit M a)
      (SummationFilter.conditional ℕ) := by
  classical
  let x : ℝ := 2 * ((Real.pi * (a : ℝ)) / (M : ℝ))
  have hM0n : M ≠ 0 := NeZero.ne M
  have hx₀ : 0 < x := by
    dsimp [x]
    have ha0r : 0 < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one ha1)
    have hM0r : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM0n
    have ht : 0 < (Real.pi * (a : ℝ)) / (M : ℝ) := div_pos (mul_pos Real.pi_pos ha0r) hM0r
    exact mul_pos (by norm_num) ht
  have hx₁ : x < 2 * Real.pi := by
    dsimp [x]
    have hM0r : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM0n
    have haMr : (a : ℝ) < (M : ℝ) := by exact_mod_cast haM
    have ht : (Real.pi * (a : ℝ)) / (M : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hM0r]
      exact mul_lt_mul_of_pos_left haMr Real.pi_pos
    exact mul_lt_mul_of_pos_left ht (by norm_num)
  have hxcast : (x : ℂ) = (2 : ℂ) * (Real.pi : ℂ) * (a : ℂ) / (M : ℂ) := by
    dsimp [x]
    apply Complex.ext
    · simp [Complex.mul_re, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im]
      field_simp [show (M : ℝ) ≠ 0 by exact_mod_cast hM0n]
    · simp [Complex.mul_im, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im]
  have hmain := FourierSeries.tendsto_sum_zpow_div_neg_log (x := x) hx₀ hx₁
  have hterm (k : ℕ) : fourierTerm M a k =
      Complex.exp (x * Complex.I) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) :=
    fourierTerm_eq_exp M a k x hxcast
  have hlim : fourierLimit M a = -Complex.log (1 - Complex.exp (x * Complex.I)) :=
    fourierLimit_eq_neg_log M ha1 haM x rfl
  have hps : (fun N : ℕ => ∑ k ∈ Finset.range N, fourierTerm M a k) =
      (fun N : ℕ => ∑ k ∈ Finset.range N,
        Complex.exp (x * Complex.I) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) := by
    funext N
    apply Finset.sum_congr rfl
    intro k _
    exact hterm k
  have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, fourierTerm M a k)
      atTop (𝓝 (-Complex.log (1 - Complex.exp (x * Complex.I)))) := by
    rwa [← hps] at hmain
  change Tendsto (fun s : Finset ℕ => ∑ k ∈ s, fourierTerm M a k)
      (SummationFilter.conditional ℕ).filter (𝓝 (fourierLimit M a))
  rw [SummationFilter.conditional_filter_eq_map_range]
  rw [Filter.tendsto_map'_iff]
  rw [hlim]
  simpa [Function.comp_def] using htend

/-! ### §11b. hL1 на составном модуле M
(порт `HL1`: периодичность частичных сумм χ — полные периоды сокращаются,
признак Дирихле; `[Fact p.Prime]` заменён на `[NeZero M]`). -/

/-- Сумма χ по полному периоду `range M` равна нулю для нетривиального χ. -/
lemma sum_period_chi_zero (M : ℕ) [NeZero M] {χ : MulChar (ZMod M) ℂ}
    (hχu : ∃ b : ZMod M, IsUnit b ∧ χ b ≠ 1) :
    (∑ m ∈ Finset.range M, χ ((m : ℕ) : ZMod M)) = 0 := by
  show (∑ m ∈ Finset.range M, (fun a : ZMod M => χ a) ((m : ℕ) : ZMod M)) = 0
  rw [HL1.sum_range_zmod M (fun a : ZMod M => χ a)]
  refine sum_chi_zero M ?_
  rcases hχu with ⟨b, hbu, hb⟩
  exact ⟨hbu.unit, by simpa [hbu.unit_spec] using hb⟩

/-- Сумма по `q` полным периодам равна нулю. -/
lemma chi_sum_blocks_zero (M : ℕ) [NeZero M] {χ : MulChar (ZMod M) ℂ}
    (hχu : ∃ b : ZMod M, IsUnit b ∧ χ b ≠ 1) (q : ℕ) :
    (∑ n ∈ Finset.range (M * q), χ ((n : ℕ) : ZMod M)) = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
      calc
        (∑ n ∈ Finset.range (M * (q + 1)), χ ((n : ℕ) : ZMod M))
            = ∑ n ∈ Finset.range (M * q + M), χ ((n : ℕ) : ZMod M) := by
                rw [Nat.mul_succ]
        _ = (∑ n ∈ Finset.range (M * q), χ ((n : ℕ) : ZMod M)) +
              ∑ n ∈ Finset.range M, χ (((M * q + n : ℕ)) : ZMod M) := by
                exact Finset.sum_range_add (fun n : ℕ => χ ((n : ℕ) : ZMod M)) (M * q) M
        _ = ∑ n ∈ Finset.range M, χ (((M * q + n : ℕ)) : ZMod M) := by rw [ih, zero_add]
        _ = ∑ n ∈ Finset.range M, χ ((n : ℕ) : ZMod M) := by
                apply Finset.sum_congr rfl
                intro n _
                congr 1
                rw [Nat.add_comm, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
                  add_zero]
        _ = 0 := sum_period_chi_zero M hχu

/-- Частичная сумма по `range N` равна сумме по остатку `N % M`. -/
lemma chi_partial_sum_eq_rem (M : ℕ) [NeZero M] {χ : MulChar (ZMod M) ℂ}
    (hχu : ∃ b : ZMod M, IsUnit b ∧ χ b ≠ 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, χ ((n : ℕ) : ZMod M)) =
      ∑ n ∈ Finset.range (N % M), χ ((n : ℕ) : ZMod M) := by
  calc
    (∑ n ∈ Finset.range N, χ ((n : ℕ) : ZMod M))
        = ∑ n ∈ Finset.range (M * (N / M) + N % M), χ ((n : ℕ) : ZMod M) := by
            conv_lhs =>
              rw [show N = M * (N / M) + N % M by exact (Nat.div_add_mod N M).symm]
    _ = (∑ n ∈ Finset.range (M * (N / M)), χ ((n : ℕ) : ZMod M)) +
          ∑ n ∈ Finset.range (N % M), χ (((M * (N / M) + n : ℕ)) : ZMod M) := by
            exact Finset.sum_range_add (fun n : ℕ => χ ((n : ℕ) : ZMod M))
              (M * (N / M)) (N % M)
    _ = ∑ n ∈ Finset.range (N % M), χ (((M * (N / M) + n : ℕ)) : ZMod M) := by
            rw [chi_sum_blocks_zero M hχu (N / M), zero_add]
    _ = ∑ n ∈ Finset.range (N % M), χ ((n : ℕ) : ZMod M) := by
            apply Finset.sum_congr rfl
            intro n _
            congr 1
            rw [Nat.add_comm, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

/-- Ограниченность частичных сумм χ (константа — сумма модулей по периоду). -/
lemma bounded_partial_chi (M : ℕ) [NeZero M] {χ : MulChar (ZMod M) ℂ}
    (hχu : ∃ b : ZMod M, IsUnit b ∧ χ b ≠ 1) :
    ∀ N : ℕ, ‖∑ n ∈ Finset.range N, χ ((n : ℕ) : ZMod M)‖ ≤
      ∑ m ∈ Finset.range M, ‖χ ((m : ℕ) : ZMod M)‖ := by
  intro N
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  calc
    ‖∑ n ∈ Finset.range N, χ ((n : ℕ) : ZMod M)‖
        ≤ ∑ n ∈ Finset.range (N % M), ‖χ ((n : ℕ) : ZMod M)‖ := by
            rw [chi_partial_sum_eq_rem M hχu N]
            exact norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range M, ‖χ ((m : ℕ) : ZMod M)‖ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro n hn
              exact Finset.mem_range.mpr
                (lt_trans (Finset.mem_range.mp hn) (Nat.mod_lt N hMpos))
            · intro m _ _
              exact norm_nonneg _

/-- Сдвинутая форма для ряда Дирихле: `Σ_{k<K} χ(k+1)` ограничена той же
константой (χ(0) = 0). -/
lemma bounded_partial_chi_succ (M : ℕ) [NeZero M] (hM1 : 1 < M) {χ : MulChar (ZMod M) ℂ}
    (hχu : ∃ b : ZMod M, IsUnit b ∧ χ b ≠ 1) (K : ℕ) :
    ‖∑ k ∈ Finset.range K, χ (((k + 1 : ℕ)) : ZMod M)‖ ≤
      ∑ m ∈ Finset.range M, ‖χ ((m : ℕ) : ZMod M)‖ := by
  have hmain : (∑ n ∈ Finset.range (K + 1), χ ((n : ℕ) : ZMod M)) =
      ∑ k ∈ Finset.range K, χ (((k + 1 : ℕ)) : ZMod M) := by
    induction K with
    | zero =>
        have hχ0 : χ (0 : ZMod M) = 0 := chi_zero M hM1 χ
        simp [hχ0]
    | succ K ih =>
        calc
          (∑ n ∈ Finset.range (K + 2), χ ((n : ℕ) : ZMod M))
              = (∑ n ∈ Finset.range (K + 1), χ ((n : ℕ) : ZMod M)) +
                  χ (((K + 1 : ℕ)) : ZMod M) := by
                  rw [Finset.sum_range_succ]
          _ = (∑ k ∈ Finset.range K, χ (((k + 1 : ℕ)) : ZMod M)) +
                  χ (((K + 1 : ℕ)) : ZMod M) := by rw [ih]
          _ = ∑ k ∈ Finset.range (K + 1), χ (((k + 1 : ℕ)) : ZMod M) := by
                  rw [Finset.sum_range_succ]
  have hb := bounded_partial_chi M hχu (K + 1)
  rwa [hmain] at hb

/-- **Сходимость ряда L(1,χ) = Σ χ(n)/n на составном модуле** (признак Дирихле:
ограниченные частичные суммы + убывающие веса; полнота ℂ). -/
theorem hasSum_l1_general (M : ℕ) [NeZero M] (hM1 : 1 < M) {χ : MulChar (ZMod M) ℂ}
    (hχu : ∃ b : ZMod M, IsUnit b ∧ χ b ≠ 1) :
    ∃ L1 : ℂ, HasSum (fun k : ℕ => l1Term M χ k) L1
      (SummationFilter.conditional ℕ) := by
  classical
  let f : ℕ → ℝ := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)
  let z : ℕ → ℂ := fun k : ℕ => χ (((k + 1 : ℕ)) : ZMod M)
  let C : ℝ := ∑ m ∈ Finset.range M, ‖χ ((m : ℕ) : ZMod M)‖
  have hant : Antitone f := by
    rw [antitone_iff_forall_lt]
    intro i j hij
    dsimp [f]
    gcongr
  have hf0 : Tendsto f atTop (𝓝 (0 : ℝ)) := by
    simpa [f] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hb : ∀ n : ℕ, ‖∑ i ∈ Finset.range n, z i‖ ≤ C := by
    intro n
    dsimp [z, C]
    exact bounded_partial_chi_succ M hM1 hχu n
  have hcau : CauchySeq (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k • z k) :=
    hant.cauchySeq_series_mul_of_tendsto_zero_of_bounded (f := f) (z := z) hf0 hb
  have hsmul : ∀ k : ℕ, f k • z k = l1Term M χ k := by
    intro k
    dsimp [f, z, l1Term]
    rw [Complex.ofReal_div]
    rw [Complex.ofReal_one]
    have hcast : (((k : ℝ) + 1 : ℝ) : ℂ) = ((k + 1 : ℕ) : ℂ) := by norm_num
    rw [hcast]
    rw [one_div]
    rw [div_eq_mul_inv]
    exact mul_comm (((k + 1 : ℕ) : ℂ)⁻¹) (χ (((k + 1 : ℕ)) : ZMod M))
  have hps : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k • z k) =
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, l1Term M χ k) := by
    funext N
    apply Finset.sum_congr rfl
    intro k _
    exact hsmul k
  have hcau' : CauchySeq (fun N : ℕ ↦ ∑ k ∈ Finset.range N, l1Term M χ k) := by
    rwa [hps] at hcau
  obtain ⟨L1, hl⟩ := cauchySeq_tendsto_of_complete hcau'
  refine ⟨L1, ?_⟩
  change Tendsto (fun s : Finset ℕ => ∑ k ∈ s, l1Term M χ k)
      (SummationFilter.conditional ℕ).filter (𝓝 L1)
  rw [SummationFilter.conditional_filter_eq_map_range]
  rw [Filter.tendsto_map'_iff]
  simpa [Function.comp_def] using hl

/-! ### §11c. Безусловная формула Дирихле для χ_{5p}
(те же модуль-нейтральные порты, что и в `k5p_final`, но внутри `namespace GlueM`). -/

/-- Нетривиальность χ_{5p}: χ_{5p}(−1) = −1 ≠ 1 (для сходимости ряда L1). -/
lemma chi5pM_nontrivial (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (hp5 : p ≠ 5) :
    ∃ b : ZMod (5 * p), IsUnit b ∧ chi5pM p hp5 b ≠ 1 := by
  refine ⟨-1, ⟨⟨-1, -1, by ring, by ring⟩, rfl⟩, ?_⟩
  rw [chi5p_neg_one p hp3 hp5]
  norm_num

/-- **ФОРМУЛА ДИРИХЛЕ ДЛЯ χ_{5p} — БЕЗУСЛОВНАЯ ВЕРСИЯ**: гипотезы h_fourier/hL1
теоремы-каркаса `glue_m_formula_chi5p` закрыты (порты §11a/§11b): ряд
Σ χ_{−5p}(k+1)/(k+1) сходится, и его сумма равна
`l1DirichletValue (5p) χ_{5p}` = −π·S5/(5p·√(5p)). -/
theorem glue_m_formula_chi5p_unconditional (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3)
    (hp5 : p ≠ 5) :
    ∃ L1 : ℂ, HasSum (fun k : ℕ => l1Term (5 * p) (chi5pM p hp5) k) L1
        (SummationFilter.conditional ℕ) ∧
      L1 = l1DirichletValue (5 * p) (chi5pM p hp5) := by
  have hM1 : 1 < 5 * p := by
    have := Nat.Prime.two_le (Fact.out : p.Prime)
    omega
  obtain ⟨L1, hL1⟩ := hasSum_l1_general (5 * p) hM1 (chi5pM_nontrivial p hp3 hp5)
  exact ⟨L1, hL1, glue_m_formula_chi5p p hp3 hp5
    (fun a ha1 haM => h_fourier_general (5 * p) ha1 haM) hL1⟩

/-- Замыкание def-цели `glueGoalM` (безусловно для p ≡ 3 (mod 4), p ≠ 5). -/
theorem glueGoalM_closed (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (hp5 : p ≠ 5) :
    glueGoalM p hp5 :=
  glue_m_formula_chi5p_unconditional p hp3 hp5

end FourierL1Port

-- =====================================================================
-- §12. ВИТРИНЫ: значения χ_{5p} и аудит
-- =====================================================================

instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Значение χ_{5p} в нат-точке a, взаимной с 5p: χ₅(a)·χ_p(a). -/
theorem chi5p_natCast_of_coprime (p : ℕ) [Fact p.Prime] (hp5 : p ≠ 5) (a : ℕ)
    (ha : Nat.Coprime a (5 * p)) :
    chi5pM p hp5 ((a : ℕ) : ZMod (5 * p)) =
      OctalSpike.chiP 5 ((a : ℕ) : ZMod 5) * OctalSpike.chiP p ((a : ℕ) : ZMod p) := by
  let h : Nat.Coprime 5 p := OctalSpike.coprime_five_of_ne_five hp5
  have hM : (chi5pM p hp5) = OctalSpike.chi5p p h := rfl
  rw [hM]
  let u : (ZMod (5 * p))ˣ := ZMod.unitOfCoprime a ha
  have hu : (u : ZMod (5 * p)) = ((a : ℕ) : ZMod (5 * p)) := ZMod.coe_unitOfCoprime a ha
  rw [← hu, OctalSpike.chi5p_apply_of_isUnit h u]
  have h1 : OctalSpike.crtFst h (u : ZMod (5 * p)) = ((a : ℕ) : ZMod 5) := by
    rw [hu, OctalSpike.crtFst_natCast]
  have h2 : OctalSpike.crtSnd h (u : ZMod (5 * p)) = ((a : ℕ) : ZMod p) := by
    rw [hu, OctalSpike.crtSnd_natCast]
  rw [h1, h2]

/-- χ₇(2) = 1 (2 = 3² mod 7). -/
theorem chiP_seven_two : OctalSpike.chiP 7 ((2 : ℕ) : ZMod 7) = 1 := by
  show AnalyticL.chi_p 7 ((2 : ℕ) : ZMod 7) = 1
  rw [AnalyticL.chi_p_apply]
  have h := quadraticChar_one_iff_isSquare (F := ZMod 7) (a := ((2 : ℕ) : ZMod 7))
    (by decide : ((2 : ℕ) : ZMod 7) ≠ 0)
  rw [h.mpr ⟨(3 : ZMod 7), by decide⟩]
  norm_num

/-- χ₇(3) = −1 (3 — не квадрат mod 7: квадраты 1, 2, 4). -/
theorem chiP_seven_three : OctalSpike.chiP 7 ((3 : ℕ) : ZMod 7) = -1 := by
  show AnalyticL.chi_p 7 ((3 : ℕ) : ZMod 7) = -1
  rw [AnalyticL.chi_p_apply]
  have h := quadraticChar_neg_one_iff_not_isSquare (F := ZMod 7) (a := ((3 : ℕ) : ZMod 7))
  rw [h.mpr (by decide)]
  norm_num

/-- ВИТРИНА p = 7: χ_{−35}(2) = χ₅(2)·χ₇(2) = (−1)·1 = −1. -/
theorem chi5p7_two : chi5pM 7 (by norm_num : (7 : ℕ) ≠ 5) ((2 : ℕ) : ZMod (5 * 7)) = -1 := by
  rw [chi5p_natCast_of_coprime (p := 7) (hp5 := by norm_num) (a := 2)
    (ha := (by decide : Nat.Coprime 2 (5 * 7)))]
  rw [chiP_five_two, chiP_seven_two]
  norm_num

/-- ВИТРИНА p = 7: χ_{−35}(3) = χ₅(3)·χ₇(3) = (−1)·(−1) = 1. -/
theorem chi5p7_three : chi5pM 7 (by norm_num : (7 : ℕ) ≠ 5) ((3 : ℕ) : ZMod (5 * 7)) = 1 := by
  rw [chi5p_natCast_of_coprime (p := 7) (hp5 := by norm_num) (a := 3)
    (ha := (by decide : Nat.Coprime 3 (5 * 7)))]
  rw [OctalSpike.chiP_five_three, chiP_seven_three]
  norm_num

/-- ВИТРИНА p = 7: χ_{−35}(5) = 0 (5 ∤̸ единица mod 35: gcd(5,35) = 5). -/
theorem chi5p7_five_zero : chi5pM 7 (by norm_num : (7 : ℕ) ≠ 5) ((5 : ℕ) : ZMod (5 * 7)) = 0 := by
  apply MulChar.map_nonunit
  rw [ZMod.isUnit_iff_coprime]
  exact (by decide : ¬ Nat.Coprime 5 (5 * 7))

-- АУДИТ: зависимости ключевых теорем (ожидаемо — только аксиомы Lean/mathlib/файла)
#print axioms GlueM.chi5p_neg_one
#print axioms GlueM.sum_chi5p_zero
#print axioms GlueM.chi5p_inversion
#print axioms GlueM.gaussTauM_chi5p
#print axioms GlueM.glue_m_formula_chi5p
#print axioms GlueM.glue_m_formula_chi5p_unconditional

end GlueM
