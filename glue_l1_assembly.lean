import analytic_L
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# glue_l1_assembly.lean — W-E5-χ: финальная сборка L(1,χ_p) = −(π/(p·√p))·Σ_{a=1}^{p−1} χ(a)·a
(namespace `GlueL1`; 0 sorry/axiom/admit/unsafe; rc = 0)

χ-машинерия формулы Дирихле в конечной форме (путь (б) из ath/docs/glue_goal_notes.md),
СОБРАННАЯ как каркас с гипотезами-«кирпичами»:

* **h_fourier** — Фурье-значения Σ_{k≥0} ζ^{a·(k+1)}/(k+1) = −log(2·sin(πa/p)) + i·π·(1/2 − a/p)
  для 1 ≤ a < p (кирпич: fourier_series.lean, отдельный субагент);
* **h_tau** — знак гауссовой суммы: τ(χ) = Σ_{a mod p} χ(a)·ζ^a = i·√p при p ≡ 3 (mod 4)
  (кирпич: gauss_sums_probe.lean, отдельный субагент; пока файлы не созданы — гипотезы);
* **hL1** — сходимость ряда L(1,χ) = Σ_{n≥1} χ(n)/n (классическая сходимость по Дирихле).

ВСЯ χ-машинерия (приоритет 1) доказана БЕЗ кирпичей, только из аксиом χ-характера
(map_mul/map_one/map_nonunit из `MulChar`) и ζ^p = 1:
  `chi_zero`, `neg_one_ne_zero`, `exists_unit_ne_one_of_chi_neg_one`, `sum_chi_zero`
  (нетривиальный характер: Σ_a χ(a) = 0 — сдвиг-биекция на единицу),
  `zeta_pow_p`/`zeta_pow_mod`/`zeta_pow_val_mul` (ζ-степени: ζ^{(a·(n mod p)).val} = ζ^{a.val·n}),
  `chi_sum_fourier_eq` (ИНВЕРСИЯ: Σ_a χ(a)·ζ^{(a·n).val} = χ(n)·τ при χ² = 1),
  `tau_mul_l1Term` (терм-тождество ряда),
  `logTerm_neg`/`sum_chi_logTerm_zero` (χ-чётные пары (a, −a): Σ_a χ(a)·log(2·sin(πa/p)) = 0
  при χ(−1) = −1; sin-симметрия `Real.sin_pi_sub`),
  `sum_chi_linear` (Σ_a χ(a)·(1/2 − a/p) = −S/p, где S = Σ χ(a)·a — через sum_chi_zero),
  `sum_chi_fourierLimit_eq` (Σ_a χ(a)·fourierLimit p a.val = −i·π·S/p).

СБОРКА (приоритеты 2-3): def-ы `zeta`, `gaussTau`, `Ssum`, `fourierTerm`, `fourierLimit`,
`l1Term`, `fourierWeight`, `l1DirichletValue`; HasSum-склейка (Σ-семантика: фильтр
`SummationFilter.conditional ℕ` — классические частичные суммы Σ_{k<N}, ср. `hasSum_sum`,
`HasSum.mul_left`, `HasSum.unique`) и финальная теорема

  `glue_l1_formula`  — общая χ:  hχneg + hq(χ²=1) + h_fourier + h_tau + hL1  ⊢  L1 = l1DirichletValue p χ;
  `glue_l1_formula_chi_p` — χ = `AnalyticL.chi_p p` (p ≡ 3 mod 4: hχneg/hq БЕЗУСЛОВНЫ из
  `AnalyticL.chi_p_neg_one` / `MulChar.IsQuadratic.sq_eq_one (chi_p_isQuadratic p)`);
  остаются ровно кирпичи h_fourier/h_tau и сходимость hL1.

Сборка с аналитической L(1,χ_p) (`DirichletCharacter.LFunction (chi_p p) 1`) — вне этого
файла: hL1-форма — наш канон «L(1,χ) как ряд»; связка LFunction = ряд при Re s > 1 в mathlib
(`DirichletCharacter.LFunction_eq_LSeries`), значение в s = 1 — отдельная лемма-мост (E-C).
Численно: для p = 7: S = −7, l1DirichletValue = π/√7 (см. GlueProbe.hminus_7 и notes).

Компиляция (cwd = ath/lean):
  LEAN_PATH=ath/lean lake env lean -R . glue_l1_assembly.lean
-/

noncomputable section

open scoped BigOperators Real
open Complex

namespace GlueL1

-- =====================================================================
-- §1. ОПРЕДЕЛЕНИЯ: ζ, τ(χ), S(χ), ряды
-- =====================================================================

/-- ζ_p = e^{2πi/p} ∈ ℂ: первообразный корень p-й степени из 1 (ζ_p^p = 1: `zeta_pow_p`). -/
def zeta (p : ℕ) : ℂ :=
  Complex.exp (((2 : ℂ) * (Real.pi : ℂ) * Complex.I) / (p : ℂ))

/-- τ(χ) = Σ_{a mod p} χ(a)·ζ^a — гауссова сумма (по всем a : ZMod p; χ(0) = 0). -/
def gaussTau (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) : ℂ :=
  ∑ a : ZMod p, χ a * zeta p ^ a.val

/-- S(χ) = Σ_{a mod p} χ(a)·a (a — представитель val; слагаемое a = 0 нулевое). -/
def Ssum (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) : ℂ :=
  ∑ a : ZMod p, χ a * (a.val : ℂ)

/-- член Фурье-ряда: ζ^{a·(k+1)}/(k+1) (k ∈ ℕ; n = k+1 ≥ 1). -/
def fourierTerm (p : ℕ) (a k : ℕ) : ℂ :=
  zeta p ^ (a * (k + 1)) / ((k + 1 : ℕ) : ℂ)

/-- Фурье-предел для a ∈ [1, p): −log(2·sin(πa/p)) + i·π·(1/2 − a/p). -/
noncomputable def fourierLimit (p : ℕ) (a : ℕ) : ℂ :=
  -((Real.log (2 * Real.sin ((Real.pi * (a : ℝ)) / (p : ℝ)))) : ℂ) +
    Complex.I * ((Real.pi : ℂ) * ((1 : ℂ) / 2 - (a : ℂ) / (p : ℂ)))

/-- log-часть Фурье-предела для a : ZMod p: −log(2·sin(π·a.val/p)) (в ℂ). -/
noncomputable def logTerm (p : ℕ) [Fact p.Prime] (a : ZMod p) : ℂ :=
  -((Real.log (2 * Real.sin ((Real.pi * (a.val : ℝ)) / (p : ℝ)))) : ℂ)

/-- член ряда L(1,χ): χ(k+1)/(k+1) (k ∈ ℕ; n = k+1 ≥ 1). -/
def l1Term (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (k : ℕ) : ℂ :=
  χ (((k + 1 : ℕ) : ZMod p)) / ((k + 1 : ℕ) : ℂ)

/-- Σ_{a mod p} χ(a)·fourierLimit p a.val = −i·π·S/p (собранное значение взвешенного ряда). -/
def fourierWeight (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) : ℂ :=
  -(Complex.I * ((Real.pi : ℂ) * Ssum p χ) / (p : ℂ))

/-- ЦЕЛЬ: L(1,χ) = −(π/(p·√p))·S(χ) (формула Дирихле; = π·h₋/√p с h₋ = −S/p). -/
def l1DirichletValue (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) : ℂ :=
  -(Real.pi : ℂ) * Ssum p χ / ((p : ℂ) * (Real.sqrt (p : ℝ) : ℂ))

-- =====================================================================
-- §2. ζ-степени: ζ^p = 1 и редукция показателей по модулю p
-- =====================================================================

/-- ζ_p^p = e^{2πi·p/p} = e^{2πi} = 1. -/
lemma zeta_pow_p (p : ℕ) [Fact p.Prime] : zeta p ^ p = 1 := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  rw [show (p : ℂ) * (((2 : ℂ) * (Real.pi : ℂ) * Complex.I) / (p : ℂ)) =
        (2 : ℂ) * (Real.pi : ℂ) * Complex.I by
    rw [mul_comm]
    exact div_mul_cancel₀ ((2 : ℂ) * (Real.pi : ℂ) * Complex.I)
      (by exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime)))]
  -- остаётся cexp (2·π·I) = 1:
  exact Complex.exp_two_pi_mul_I

/-- ζ_p^(n % p) = ζ_p^n: показатель редуцируется по модулю p (n = (n%p) + p·(n/p)). -/
lemma zeta_pow_mod (p : ℕ) [Fact p.Prime] (n : ℕ) : zeta p ^ (n % p) = zeta p ^ n := by
  calc
    zeta p ^ (n % p) = zeta p ^ (n % p) * 1 := by rw [mul_one]
    _ = zeta p ^ (n % p) * (zeta p ^ p) ^ (n / p) := by rw [zeta_pow_p p, one_pow]
    _ = zeta p ^ (n % p) * zeta p ^ (p * (n / p)) := by rw [pow_mul]
    _ = zeta p ^ (n % p + p * (n / p)) := by rw [← pow_add]
    _ = zeta p ^ n := by rw [Nat.mod_add_div]

/-- ζ^{(a·(n:ZMod p)).val} = ζ^{a.val·n} (показатель через val = редукция mod p). -/
lemma zeta_pow_val_mul (p : ℕ) [Fact p.Prime] (a : ZMod p) (n : ℕ) :
    zeta p ^ (a * (n : ZMod p)).val = zeta p ^ (a.val * n) := by
  have h1 : (a * (n : ZMod p)).val = (a.val * (n % p)) % p := by
    have hdecomp : a * (n : ZMod p) = (((a.val * (n : ZMod p).val) : ℕ) : ZMod p) := by
      calc
        a * (n : ZMod p) = (a.val : ZMod p) * (((n : ZMod p).val) : ZMod p) := by
          conv_lhs =>
            rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val (n : ZMod p)]
        _ = (((a.val * (n : ZMod p).val) : ℕ) : ZMod p) := by rw [← Nat.cast_mul]
    calc
      (a * (n : ZMod p)).val = (((a.val * (n : ZMod p).val) : ℕ) : ZMod p).val := by rw [hdecomp]
      _ = (a.val * (n : ZMod p).val) % p := ZMod.val_natCast p (a.val * (n : ZMod p).val)
      _ = (a.val * (n % p)) % p := by rw [ZMod.val_natCast]
  have h2 : (a.val * n) % p = (a.val * (n % p)) % p := by
    calc
      (a.val * n) % p = (a.val % p * (n % p)) % p := by rw [Nat.mul_mod]
      _ = (a.val * (n % p)) % p := by rw [Nat.mod_eq_of_lt (ZMod.val_lt a)]
  calc
    zeta p ^ (a * (n : ZMod p)).val = zeta p ^ ((a.val * (n % p)) % p) := by rw [h1]
    _ = zeta p ^ ((a.val * n) % p) := by rw [h2]
    _ = zeta p ^ (a.val * n) := zeta_pow_mod p (a.val * n)

-- =====================================================================
-- §3. χ-машинерия: χ(0), нетривиальность, сумма χ по всему ZMod p
-- =====================================================================

/-- χ(0) = 0: 0 не единица (ZMod p — поле при простом p). -/
lemma chi_zero (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) : χ 0 = 0 := by
  apply MulChar.map_nonunit
  intro h
  exact (isUnit_iff_ne_zero.mp h) rfl

/-- (−1 : ZMod p) ≠ 0 при простом p (p ≥ 2; −1 ≡ p−1). -/
lemma neg_one_ne_zero (p : ℕ) [Fact p.Prime] : (-1 : ZMod p) ≠ 0 := by
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
  have hle : p - 1 < p := by omega
  have hsum : ((p - 1 : ℕ) : ZMod p) + (1 : ZMod p) = 0 := by
    have h1c : (1 : ZMod p) = (((1 : ℕ) : ZMod p)) := by norm_num
    rw [h1c]
    rw [← Nat.cast_add]
    have hsum' : (p - 1) + 1 = p := by omega
    rw [hsum', ZMod.natCast_self]
  have heq : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
    calc
      (-1 : ZMod p) = -(1 : ZMod p) := by simp
      _ = ((p - 1 : ℕ) : ZMod p) := (add_eq_zero_iff_eq_neg.mp hsum).symm
  have hval : ((-1 : ZMod p).val) ≠ 0 := by
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hle]
    omega
  exact (ZMod.val_eq_zero (-1 : ZMod p)).not.mp hval

/-- χ(−1) = −1 ⟹ χ нетривиален: есть единица b = −1 со значением ≠ 1. -/
lemma exists_unit_ne_one_of_chi_neg_one (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχneg : χ (-1 : ZMod p) = -1) : ∃ b : ZMod p, IsUnit b ∧ χ b ≠ 1 := by
  refine ⟨-1, ?_, ?_⟩
  · exact isUnit_iff_ne_zero.mpr (neg_one_ne_zero p)
  · intro hχ1
    have hneg : χ (-1 : ZMod p) = (-1 : ℂ) := hχneg
    rw [hχ1] at hneg
    norm_num at hneg

/-- Σ_{a : ZMod p} χ(a) = 0 для нетривиального χ (сдвиг a ↦ a·b на единицу b с χ(b) ≠ 1). -/
lemma sum_chi_zero (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχu : ∃ b : ZMod p, IsUnit b ∧ χ b ≠ 1) : (∑ a : ZMod p, χ a) = 0 := by
  classical
  rcases hχu with ⟨b, hbUnit, hbχ⟩
  let S : ℂ := ∑ a : ZMod p, χ a
  have hb0 : b ≠ 0 := (isUnit_iff_ne_zero.mp hbUnit)
  have hperm : S = ∑ a : ZMod p, χ (a * b) := by
    have hsum : (∑ a : ZMod p, χ (a * b)) = (∑ a : ZMod p, χ a) := by
      simpa [mul_comm] using (Equiv.sum_comp (Equiv.mulLeft₀ b hb0) χ)
    simpa [S] using hsum.symm
  have hmap : (∑ a : ZMod p, χ (a * b)) = ∑ a : ZMod p, χ a * χ b := by
    apply Finset.sum_congr rfl
    intro a ha
    exact map_mul χ a b
  have hfac : S = S * χ b := by
    calc
      S = ∑ a : ZMod p, χ (a * b) := hperm
      _ = ∑ a : ZMod p, χ a * χ b := hmap
      _ = (∑ a : ZMod p, χ a) * χ b := by rw [Finset.sum_mul]
      _ = S * χ b := by simp [S]
  have hlin : S * (1 - χ b) = 0 := by
    calc
      S * (1 - χ b) = S - S * χ b := by ring
      _ = S - S := by rw [← hfac]
      _ = 0 := by ring
  have hb1 : (1 : ℂ) - χ b ≠ 0 := sub_ne_zero.mpr hbχ.symm
  have hS : S = 0 := (mul_eq_zero.mp hlin).resolve_right hb1
  simpa [S] using hS

/-- значение-квадрат из χ² = 1 (как характера): χ(a)² = 1 на единицах. -/
lemma sq_eq_one_of_quad (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hq : χ ^ 2 = 1) (a : ZMod p) (ha : IsUnit a) : χ a * χ a = 1 := by
  have h := DFunLike.congr_fun hq a
  rw [pow_two] at h
  simpa [MulChar.one_apply ha] using h

-- =====================================================================
-- §4. val-арифметика для пары (a, −a)
-- =====================================================================

/-- val-лемма для отрицания: (−a).val = (p − a.val) % p. -/
lemma val_neg (p : ℕ) [Fact p.Prime] (a : ZMod p) : (-a).val = (p - a.val) % p := by
  have hv : a.val < p := ZMod.val_lt a
  have hsum : a + (((p - a.val) : ℕ) : ZMod p) = 0 := by
    nth_rewrite 1 [← ZMod.natCast_zmod_val a]
    rw [← Nat.cast_add]
    rw [show a.val + (p - a.val) = p by omega]
    exact ZMod.natCast_self p
  have hEqEl : (-a : ZMod p) = (((p - a.val) : ℕ) : ZMod p) := by
    exact (neg_eq_iff_add_eq_zero.mpr hsum)
  rw [hEqEl]
  exact ZMod.val_natCast p (p - a.val)

/-- val-лемма для ненулевого a: (−a).val = p − a.val. -/
lemma val_neg_of_ne_zero (p : ℕ) [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    (-a).val = p - a.val := by
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
  have hav : a.val ≠ 0 := by
    intro hz
    exact ha ((ZMod.val_eq_zero a).mp hz)
  have hpos : 0 < a.val := Nat.pos_of_ne_zero hav
  rw [val_neg p a, Nat.mod_eq_of_lt]
  omega

/-- sin-симметрия val: sin(π·(−a).val/p) = sin(π·a.val/p) (sin(π − x) = sin x). -/
lemma sin_val_neg (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    Real.sin ((Real.pi * ((-a).val : ℝ)) / (p : ℝ)) =
      Real.sin ((Real.pi * (a.val : ℝ)) / (p : ℝ)) := by
  by_cases ha : a = 0
  · subst a
    simp
  · have hval : (-a).val = p - a.val := val_neg_of_ne_zero p ha
    have hle : a.val ≤ p := le_of_lt (ZMod.val_lt a)
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
    calc
      Real.sin ((Real.pi * ((-a).val : ℝ)) / (p : ℝ))
          = Real.sin ((Real.pi * ((p : ℝ) - (a.val : ℝ))) / (p : ℝ)) := by
              rw [hval, Nat.cast_sub hle]
      _ = Real.sin (Real.pi - Real.pi * (a.val : ℝ) / (p : ℝ)) := by
              have harg : (Real.pi * ((p : ℝ) - (a.val : ℝ))) / (p : ℝ) =
                  Real.pi - Real.pi * (a.val : ℝ) / (p : ℝ) := by
                field_simp [hp0]
              rw [harg]
      _ = Real.sin ((Real.pi * (a.val : ℝ)) / (p : ℝ)) := by
              exact Real.sin_pi_sub (Real.pi * (a.val : ℝ) / (p : ℝ))

/-- log-терм чётно-симметричен: logTerm p (−a) = logTerm p a. -/
lemma logTerm_neg (p : ℕ) [Fact p.Prime] (a : ZMod p) : logTerm p (-a) = logTerm p a := by
  unfold logTerm
  rw [sin_val_neg p a]

/-- Σ_a χ(a)·(−log(2·sin(πa.val/p))) = 0 при χ(−1) = −1: пары (a, −a) сокращаются. -/
lemma sum_chi_logTerm_zero (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχneg : χ (-1 : ZMod p) = -1) : (∑ a : ZMod p, χ a * logTerm p a) = 0 := by
  classical
  let g : ZMod p → ℂ := fun a => χ a * logTerm p a
  have hterm (a : ZMod p) : g (-a) = -g a := by
    have hχ : χ (-a) = -χ a := by
      calc
        χ (-a) = χ ((-1 : ZMod p) * a) := (congrArg χ (neg_one_mul a)).symm
        _ = χ (-1 : ZMod p) * χ a := map_mul χ (-1 : ZMod p) a
        _ = -χ a := by rw [hχneg]; simp
    have hl : logTerm p (-a) = logTerm p a := logTerm_neg p a
    dsimp [g]
    rw [hχ, hl]
    ring
  have hsum : (∑ a : ZMod p, g a) + (∑ a : ZMod p, g a) = 0 := by
    calc
      (∑ a : ZMod p, g a) + (∑ a : ZMod p, g a)
          = (∑ a : ZMod p, g a) + (∑ a : ZMod p, g (-a)) := by
              exact congrArg (fun t : ℂ => (∑ a : ZMod p, g a) + t)
                (Equiv.sum_comp (Equiv.neg (ZMod p)) g).symm
      _ = ∑ a : ZMod p, (g a + g (-a)) := by
              exact (Finset.sum_add_distrib (f := g) (g := fun a : ZMod p => g (-a))).symm
      _ = ∑ a : ZMod p, 0 := by
              apply Finset.sum_congr rfl
              intro a ha
              rw [hterm a]
              ring
      _ = 0 := by simp
  have htwo : (2 : ℂ) * (∑ a : ZMod p, g a) = 0 := by
    rw [two_mul]
    exact hsum
  have hg0 : (∑ a : ZMod p, g a) = 0 := (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  simpa [g] using hg0

-- =====================================================================
-- §5. ИНВЕРСИЯ: Σ_a χ(a)·ζ^{(a·n).val} = χ(n)·τ  (все n : ZMod p; χ² = 1)
-- =====================================================================

/-- ИНВЕРСИЯ (общая n, включая n = 0): подстановка a ↦ a·n⁻¹ + сумма по нетривиальному χ. -/
lemma chi_sum_fourier_eq (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχneg : χ (-1 : ZMod p) = -1) (hq : χ ^ 2 = 1) (n : ZMod p) :
    (∑ a : ZMod p, χ a * zeta p ^ (a * n).val) = χ n * gaussTau p χ := by
  classical
  by_cases hn : IsUnit n
  · -- n — единица: подстановка a = b·n⁻¹
    have hnIsUnit : IsUnit n := hn
    rcases hn with ⟨u, hu⟩
    let c : ZMod p := (↑u⁻¹ : ZMod p)
    have hcIsUnit : IsUnit c := ⟨u⁻¹, rfl⟩
    have hc0 : c ≠ 0 := (isUnit_iff_ne_zero.mp hcIsUnit)
    have huu : c * (↑u : ZMod p) = 1 := by
      dsimp [c]
      rw [← Units.val_mul u⁻¹ u, inv_mul_cancel u]
      simp
    have hnuc : n * c = 1 := by
      rw [← hu, mul_comm]
      exact huu
    have hre : (∑ a : ZMod p, χ a * zeta p ^ (a * n).val) =
        ∑ a : ZMod p, χ (a * c) * zeta p ^ a.val := by
      have h := Equiv.sum_comp (Equiv.mulRight₀ c hc0) (fun b : ZMod p => χ b * zeta p ^ (b * n).val)
      -- h : ∑ a, χ (a·c)·ζ^{(a·c·n).val} = ∑ a, χ a·ζ^{(a·n).val}
      calc
        (∑ a : ZMod p, χ a * zeta p ^ (a * n).val)
            = ∑ a : ZMod p, χ (a * c) * zeta p ^ ((a * c) * n).val := h.symm
        _ = ∑ a : ZMod p, χ (a * c) * zeta p ^ a.val := by
            apply Finset.sum_congr rfl
            intro a ha
            have hcn1 : c * n = 1 := by
              rw [mul_comm]
              exact hnuc
            have hcn : (a * c) * n = a := by
              calc
                (a * c) * n = a * (c * n) := by ring
                _ = a * 1 := by rw [hcn1]
                _ = a := by ring
            rw [hcn]
    have hterm (a : ZMod p) : χ (a * c) * zeta p ^ a.val = (χ a * χ c) * zeta p ^ a.val := by
      rw [map_mul]
    have hsplit : (∑ a : ZMod p, χ (a * c) * zeta p ^ a.val) = χ c * gaussTau p χ := by
      calc
        (∑ a : ZMod p, χ (a * c) * zeta p ^ a.val)
            = ∑ a : ZMod p, (χ a * χ c) * zeta p ^ a.val := by
                apply Finset.sum_congr rfl
                intro a ha
                exact hterm a
        _ = ∑ a : ZMod p, (χ a * zeta p ^ a.val) * χ c := by
                apply Finset.sum_congr rfl
                intro a ha
                ring
        _ = (∑ a : ZMod p, χ a * zeta p ^ a.val) * χ c := by rw [Finset.sum_mul]
        _ = χ c * gaussTau p χ := by
          rw [mul_comm, gaussTau]
    have hχc : χ c = (χ n)⁻¹ := by
      have hmul : χ n * χ c = 1 := by
        calc
          χ n * χ c = χ (n * c) := (map_mul χ n c).symm
          _ = χ (1 : ZMod p) := by rw [hnuc]
          _ = 1 := map_one χ
      exact (inv_eq_of_mul_eq_one_right hmul).symm
    have hsqn : χ n * χ n = 1 := sq_eq_one_of_quad p hq n hnIsUnit
    have hχinv : (χ n)⁻¹ = χ n := inv_eq_of_mul_eq_one_right hsqn
    calc
      (∑ a : ZMod p, χ a * zeta p ^ (a * n).val)
          = ∑ a : ZMod p, χ (a * c) * zeta p ^ a.val := hre
      _ = χ c * gaussTau p χ := hsplit
      _ = (χ n)⁻¹ * gaussTau p χ := by rw [hχc]
      _ = χ n * gaussTau p χ := by rw [hχinv]
  · -- n — не единица: в поле n = 0, сумма = Σχ(a) = 0 = χ(0)·τ
    have hn0 : n = 0 := by
      by_contra hnn
      exact hn (isUnit_iff_ne_zero.mpr hnn)
    subst n
    have hsum0 : (∑ a : ZMod p, χ a) = 0 :=
      sum_chi_zero p (exists_unit_ne_one_of_chi_neg_one p hχneg)
    calc
      (∑ a : ZMod p, χ a * zeta p ^ (a * (0 : ZMod p)).val)
          = ∑ a : ZMod p, χ a * 1 := by
              apply Finset.sum_congr rfl
              intro a ha
              simp
      _ = ∑ a : ZMod p, χ a := by simp
      _ = 0 := hsum0
      _ = χ (0 : ZMod p) * gaussTau p χ := by rw [chi_zero p χ]; simp

/-- Терм-тождество ряда: τ·χ(k+1)/(k+1) = Σ_a χ(a)·ζ^{a.val·(k+1)}/(k+1) (= Σ_a χ(a)·fourierTerm). -/
lemma tau_mul_l1Term (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχneg : χ (-1 : ZMod p) = -1) (hq : χ ^ 2 = 1) (k : ℕ) :
    (∑ a : ZMod p, χ a * fourierTerm p a.val k) = gaussTau p χ * l1Term p χ k := by
  classical
  let n : ZMod p := ((k + 1 : ℕ) : ZMod p)
  have hsum := chi_sum_fourier_eq p hχneg hq n
  have hconv : (∑ a : ZMod p, χ a * zeta p ^ (a * n).val) =
      ∑ a : ZMod p, χ a * zeta p ^ (a.val * (k + 1)) := by
    apply Finset.sum_congr rfl
    intro a ha
    congr 1
    simpa [n] using (zeta_pow_val_mul p a (k + 1))
  have hsum' : (∑ a : ZMod p, χ a * zeta p ^ (a.val * (k + 1))) = χ n * gaussTau p χ := by
    rw [hconv] at hsum
    exact hsum
  have hdiv : (∑ a : ZMod p, (χ a * zeta p ^ (a.val * (k + 1))) / ((k + 1 : ℕ) : ℂ)) =
      (χ n * gaussTau p χ) / ((k + 1 : ℕ) : ℂ) := by
    rw [← Finset.sum_div]
    exact congrArg (fun x : ℂ => x / ((k + 1 : ℕ) : ℂ)) hsum'
  have hterm (a : ZMod p) : (χ a * zeta p ^ (a.val * (k + 1))) / ((k + 1 : ℕ) : ℂ) =
      χ a * fourierTerm p a.val k := by
    unfold fourierTerm
    rw [div_eq_mul_inv]
    ring
  calc
    (∑ a : ZMod p, χ a * fourierTerm p a.val k)
        = ∑ a : ZMod p, (χ a * zeta p ^ (a.val * (k + 1))) / ((k + 1 : ℕ) : ℂ) := by
            apply Finset.sum_congr rfl
            intro a ha
            exact (hterm a).symm
    _ = (χ n * gaussTau p χ) / ((k + 1 : ℕ) : ℂ) := hdiv
    _ = gaussTau p χ * l1Term p χ k := by
      unfold l1Term
      rw [div_eq_mul_inv]
      ring

-- =====================================================================
-- §6. Сворачивание Σ_a χ(a)·fourierLimit p a.val = −i·π·S/p (чистая χ-алгебра)
-- =====================================================================

/-- Σ_a χ(a)·(1/2 − a.val/p) = −S/p (Σχ = 0 по sum_chi_zero). -/
lemma sum_chi_linear (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχneg : χ (-1 : ZMod p) = -1) :
    (∑ a : ZMod p, χ a * ((1 : ℂ) / 2 - (a.val : ℂ) / (p : ℂ))) = -(Ssum p χ) / (p : ℂ) := by
  classical
  have hz : (∑ a : ZMod p, χ a * ((1 : ℂ) / 2)) = 0 := by
    calc
      (∑ a : ZMod p, χ a * ((1 : ℂ) / 2)) = (∑ a : ZMod p, χ a) * ((1 : ℂ) / 2) := by
        rw [← Finset.sum_mul]
      _ = 0 := by rw [sum_chi_zero p (exists_unit_ne_one_of_chi_neg_one p hχneg)]; simp
  have h2 : (∑ a : ZMod p, χ a * ((a.val : ℂ) / (p : ℂ))) = Ssum p χ / (p : ℂ) := by
    calc
      (∑ a : ZMod p, χ a * ((a.val : ℂ) / (p : ℂ)))
          = ∑ a : ZMod p, (χ a * (a.val : ℂ)) / (p : ℂ) := by
              apply Finset.sum_congr rfl
              intro a ha
              rw [div_eq_mul_inv]
              ring
      _ = (∑ a : ZMod p, χ a * (a.val : ℂ)) / (p : ℂ) := by rw [← Finset.sum_div]
      _ = Ssum p χ / (p : ℂ) := rfl
  calc
    (∑ a : ZMod p, χ a * ((1 : ℂ) / 2 - (a.val : ℂ) / (p : ℂ)))
        = ∑ a : ZMod p, (χ a * ((1 : ℂ) / 2) - χ a * ((a.val : ℂ) / (p : ℂ))) := by
            apply Finset.sum_congr rfl
            intro a ha
            ring
    _ = (∑ a : ZMod p, χ a * ((1 : ℂ) / 2)) - ∑ a : ZMod p, χ a * ((a.val : ℂ) / (p : ℂ)) := by
            rw [Finset.sum_sub_distrib]
    _ = 0 - Ssum p χ / (p : ℂ) := by rw [hz, h2]
    _ = -(Ssum p χ) / (p : ℂ) := by
            rw [zero_sub, ← neg_div]

/-- Сворачивание: Σ_a χ(a)·fourierLimit p a.val = −i·π·S/p. -/
lemma sum_chi_fourierLimit_eq (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχneg : χ (-1 : ZMod p) = -1) :
    (∑ a : ZMod p, χ a * fourierLimit p a.val) = fourierWeight p χ := by
  classical
  have hlin2 : (∑ a : ZMod p,
        χ a * (Complex.I * ((Real.pi : ℂ) * ((1 : ℂ) / 2 - (a.val : ℂ) / (p : ℂ))))) =
      Complex.I * ((Real.pi : ℂ) *
        (∑ a : ZMod p, χ a * ((1 : ℂ) / 2 - (a.val : ℂ) / (p : ℂ)))) := by
    calc
      (∑ a : ZMod p, χ a * (Complex.I * ((Real.pi : ℂ) * ((1 : ℂ) / 2 - (a.val : ℂ) / (p : ℂ)))))
          = ∑ a : ZMod p, (Complex.I * (Real.pi : ℂ)) * (χ a * ((1 : ℂ) / 2 - (a.val : ℂ) / (p : ℂ))) := by
              apply Finset.sum_congr rfl
              intro a ha
              ring
      _ = (Complex.I * (Real.pi : ℂ)) *
            (∑ a : ZMod p, χ a * ((1 : ℂ) / 2 - (a.val : ℂ) / (p : ℂ))) := by
              rw [Finset.mul_sum]
      _ = Complex.I * ((Real.pi : ℂ) *
            (∑ a : ZMod p, χ a * ((1 : ℂ) / 2 - (a.val : ℂ) / (p : ℂ)))) := by ring
  calc
    (∑ a : ZMod p, χ a * fourierLimit p a.val)
        = ∑ a : ZMod p,
            (χ a * logTerm p a + χ a * (Complex.I * ((Real.pi : ℂ) * ((1 : ℂ) / 2 - (a.val : ℂ) / (p : ℂ))))) := by
            apply Finset.sum_congr rfl
            intro a ha
            unfold fourierLimit logTerm
            ring
    _ = (∑ a : ZMod p, χ a * logTerm p a) +
        ∑ a : ZMod p, χ a * (Complex.I * ((Real.pi : ℂ) * ((1 : ℂ) / 2 - (a.val : ℂ) / (p : ℂ)))) := by
            rw [Finset.sum_add_distrib]
    _ = ∑ a : ZMod p, χ a * (Complex.I * ((Real.pi : ℂ) * ((1 : ℂ) / 2 - (a.val : ℂ) / (p : ℂ)))) := by
            rw [sum_chi_logTerm_zero p hχneg, zero_add]
    _ = Complex.I * ((Real.pi : ℂ) *
        (∑ a : ZMod p, χ a * ((1 : ℂ) / 2 - (a.val : ℂ) / (p : ℂ)))) := hlin2
    _ = Complex.I * ((Real.pi : ℂ) * (-(Ssum p χ) / (p : ℂ))) := by
            rw [sum_chi_linear p hχneg]
    _ = fourierWeight p χ := by
            unfold fourierWeight
            ring

-- =====================================================================
-- §7. HasSum-склейка ряда (кирпичи h_fourier; термия = tau_mul_l1Term)
-- =====================================================================

/-- Взвешенный Фурье-ряд (по a : ZMod p) из гипотезы-кирпича h_fourier. -/
lemma fourier_weighted_series (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (h_fourier : ∀ a : ℕ, 1 ≤ a → a < p →
      HasSum (fun k : ℕ => fourierTerm p a k) (fourierLimit p a) (SummationFilter.conditional ℕ)) :
    HasSum (fun k : ℕ => ∑ a : ZMod p, χ a * fourierTerm p a.val k)
      (∑ a : ZMod p, χ a * fourierLimit p a.val) (SummationFilter.conditional ℕ) := by
  classical
  have hf (a : ZMod p) : HasSum (fun k : ℕ => χ a * fourierTerm p a.val k)
      (χ a * fourierLimit p a.val) (SummationFilter.conditional ℕ) := by
    by_cases ha : a = 0
    · subst a
      have hzer : (fun k : ℕ => χ (0 : ZMod p) * fourierTerm p 0 k) = fun _ : ℕ => (0 : ℂ) := by
        ext k
        rw [chi_zero p χ]
        simp [fourierTerm]
      have hv : χ (0 : ZMod p) * fourierLimit p 0 = 0 := by
        rw [chi_zero p χ]
        simp
      simpa [hzer, hv] using (hasSum_zero :
        HasSum (fun k : ℕ => (0 : ℂ)) (0 : ℂ) (SummationFilter.conditional ℕ))
    · have hval0 : a.val ≠ 0 := by
        intro hz
        exact ha ((ZMod.val_eq_zero a).mp hz)
      have hval1 : 1 ≤ a.val := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hval0)
      have hval2 : a.val < p := ZMod.val_lt a
      exact (h_fourier a.val hval1 hval2).mul_left (χ a)
  exact hasSum_sum (s := (Finset.univ : Finset (ZMod p))) (fun i hi => hf i)

/-- Взвешенный ряд переписан в τ·(ряд L1) и свернут к fourierWeight p χ. -/
lemma fourier_weighted_tau_series (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχneg : χ (-1 : ZMod p) = -1) (hq : χ ^ 2 = 1)
    (h_fourier : ∀ a : ℕ, 1 ≤ a → a < p →
      HasSum (fun k : ℕ => fourierTerm p a k) (fourierLimit p a) (SummationFilter.conditional ℕ)) :
    HasSum (fun k : ℕ => gaussTau p χ * l1Term p χ k) (fourierWeight p χ)
      (SummationFilter.conditional ℕ) := by
  have h1 := fourier_weighted_series (p := p) (χ := χ) h_fourier
  have h2 : HasSum (fun k : ℕ => gaussTau p χ * l1Term p χ k)
      (∑ a : ZMod p, χ a * fourierLimit p a.val) (SummationFilter.conditional ℕ) := by
    exact h1.congr_fun (fun k => (tau_mul_l1Term p hχneg hq k).symm)
  rwa [sum_chi_fourierLimit_eq p hχneg] at h2

-- =====================================================================
-- §8. ФИНАЛЬНАЯ СБОРКА (каркас: кирпичи h_fourier/h_tau гипотезами)
-- =====================================================================

/-- алгебра последнего шага: τ⁻¹·fourierWeight = l1DirichletValue при τ = i·√p. -/
lemma tau_inv_weight (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (h_tau : gaussTau p χ = Complex.I * (Real.sqrt (p : ℝ) : ℂ)) :
    (gaussTau p χ)⁻¹ * fourierWeight p χ = l1DirichletValue p χ := by
  rw [h_tau]
  unfold fourierWeight l1DirichletValue
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  have hpos : 0 < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hp2)
  have hs0 : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt ((Real.sqrt_pos).mpr hpos))
  -- generic: (i·s)⁻¹·(−(i·y)/p) = −(y/(p·s))
  have hgen (s y : ℂ) (hs0 : s ≠ 0) (hp0c : (p : ℂ) ≠ 0) :
      (Complex.I * s)⁻¹ * (-((Complex.I * y) / (p : ℂ))) = -(y / ((p : ℂ) * s)) := by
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
  have hgen' := hgen (Real.sqrt (p : ℝ) : ℂ) ((Real.pi : ℂ) * Ssum p χ) hs0 hp0
  rw [hgen']
  ring

/-- **СБОРКА (каркас)**: из кирпичей h_fourier/h_tau, сходимости hL1 и χ-свойств
(χ(−1) = −1, χ² = 1) следует L(1,χ) = −(π/(p·√p))·Σ_a χ(a)·a. -/
theorem glue_l1_formula (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχneg : χ (-1 : ZMod p) = -1) (hq : χ ^ 2 = 1)
    (h_fourier : ∀ a : ℕ, 1 ≤ a → a < p →
      HasSum (fun k : ℕ => fourierTerm p a k) (fourierLimit p a) (SummationFilter.conditional ℕ))
    (h_tau : gaussTau p χ = Complex.I * (Real.sqrt (p : ℝ) : ℂ))
    {L1 : ℂ} (hL1 : HasSum (fun k : ℕ => l1Term p χ k) L1 (SummationFilter.conditional ℕ)) :
    L1 = l1DirichletValue p χ := by
  let τ : ℂ := gaussTau p χ
  have hτmul : HasSum (fun k : ℕ => τ * l1Term p χ k) (τ * L1)
      (SummationFilter.conditional ℕ) := by
    dsimp [τ]
    exact hL1.mul_left (gaussTau p χ)
  have hwt := fourier_weighted_tau_series p hχneg hq h_fourier
  have hsame : HasSum (fun k : ℕ => τ * l1Term p χ k) (fourierWeight p χ)
      (SummationFilter.conditional ℕ) := by
    simpa [τ] using hwt
  have hτL : τ * L1 = fourierWeight p χ := by
    dsimp [τ] at hτmul
    exact HasSum.unique hτmul hsame
  have hτ0 : τ ≠ 0 := by
    dsimp [τ]
    rw [h_tau]
    apply mul_ne_zero
    · exact Complex.I_ne_zero
    · have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
      have hpos : 0 < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hp2)
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt ((Real.sqrt_pos).mpr hpos))
  calc
    L1 = τ⁻¹ * (τ * L1) := by rw [← mul_assoc, inv_mul_cancel₀ hτ0, one_mul]
    _ = τ⁻¹ * fourierWeight p χ := by rw [hτL]
    _ = l1DirichletValue p χ := by
      dsimp [τ]
      exact tau_inv_weight p h_tau

/-- **Конкретизация для χ_p = AnalyticL.chi_p p** (p ≡ 3 mod 4): hχneg/hq безусловны
(`chi_p_neg_one`, `IsQuadratic.sq_eq_one`); ждём только кирпичей h_fourier/h_tau и hL1. -/
theorem glue_l1_formula_chi_p (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (h_fourier : ∀ a : ℕ, 1 ≤ a → a < p →
      HasSum (fun k : ℕ => fourierTerm p a k) (fourierLimit p a) (SummationFilter.conditional ℕ))
    (h_tau : gaussTau p (AnalyticL.chi_p p) = Complex.I * (Real.sqrt (p : ℝ) : ℂ))
    {L1 : ℂ} (hL1 : HasSum (fun k : ℕ => l1Term p (AnalyticL.chi_p p) k) L1
      (SummationFilter.conditional ℕ)) :
    L1 = l1DirichletValue p (AnalyticL.chi_p p) :=
  glue_l1_formula (p := p) (χ := AnalyticL.chi_p p)
    (AnalyticL.chi_p_neg_one p hp)
    (MulChar.IsQuadratic.sq_eq_one (AnalyticL.chi_p_isQuadratic p))
    h_fourier h_tau hL1

-- =====================================================================
-- §9. #CHECK-ОТЧЁТ (математический аппарат, использованный в сборке)
-- =====================================================================

/-! Проверенные сигнатуры mathlib (снапшот @5aedf732), на которых стоит каркас. -/

-- sin-симметрия и log (парное сокращение в §4-6)
#check Real.sin_pi_sub
#check Real.sin_zero
#check Real.sin_pi
#check Real.log_zero
-- экспонента: ζ^p = 1 и периодичность
#check Complex.exp_two_pi_mul_I
#check Complex.exp_pi_mul_I
#check Complex.exp_pi_div_two_mul_I
#check Complex.exp_nat_mul_two_pi_mul_I
#check Complex.exp_int_mul_two_pi_mul_I
#check Complex.exp_nat_mul
#check Complex.exp_periodic
-- χ (MulChar): значения и квадратичность
#check MulChar.map_nonunit
#check MulChar.one_apply
#check MulChar.inv_apply'
#check MulChar.IsQuadratic
#check MulChar.IsQuadratic.sq_eq_one
#check MulChar.IsQuadratic.inv
#check MulChar.ringHomComp
-- аналитические L-функции (связка ряда с LFunction — мост вне этого файла)
#check DirichletCharacter.LFunction
#check DirichletCharacter.LFunction_eq_LSeries
#check gaussSum
-- HasSum-семантика ряда (conditional ℕ = классические частичные суммы)
#check SummationFilter.conditional
#check SummationFilter.unconditional
#check HasSum.mul_left
#check HasSum.unique
#check hasSum_sum
#check HasSum.congr_fun
#check hasSum_zero
-- ζ_p в форме косинуса/синуса (для будущих кирпичей-лемм)
#check Complex.exp_mul_I
#check Complex.ofReal_sin
#check Complex.ofReal_cos

end GlueL1
