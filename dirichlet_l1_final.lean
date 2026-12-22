import fourier_bridge
import gauss_sign_theta4

/-!
# dirichlet_l1_final.lean — ⭐⭐ W-E5-ФИНАЛ: формула Дирихле L(1,χ_p) = −(π/(p·√p))·Σ_a χ_p(a)·a (machine-checked)
(namespace `DirichletL1Final`; 0 sorry/axiom/admit/unsafe; rc = 0)

ФИНАЛЬНАЯ СКЛЕЙКА всех кирпичей W-E5. Для ЛЮБОГО простого p ≡ 3 (mod 4)
machine-checked (без гипотез, 0 sorry/axiom/admit/unsafe):

* `gaussTau_eq_tau` — МОСТ-РАВЕНСТВО двух форм гауссовой суммы:
  `GlueL1.gaussTau p (χ_p) = GaussSums.tau p`, где
  `GlueL1.gaussTau p χ = Σ_{a : ZMod p} χ(a)·ζ_p^{a.val}` с ζ_p = e^{2πi/p}
  (`GlueL1.zeta`; a.val — представитель 0..p−1), а
  `GaussSums.tau p = gaussSum (χ_p) stdAddChar = Σ_a χ_p(a)·e^{2πi·a.val/p}`
  (`GaussSums.tau_eq_sum_exp`/`stdAddChar_exp`). Обе суммы — по всему `Finset.univ`
  типа `ZMod p`, слагаемые равны почленно: `ζ_p^{a.val} = e^{2πi·a.val/p}`
  (`Complex.exp_nat_mul` — показательная форма ζ-степени, `gaussTau_term_eq`);
* `h_tau_three_mod_four` — кирпич h_tau каркаса в GlueL1-форме: ЗНАК гауссовой
  суммы `gaussTau p χ_p = i·√p` при p ≡ 3 (mod 4) (теорема Гаусса 1801):
  подстановка моста `gaussTau_eq_tau` в `GaussSignTheta4.signGoal_threeModFour`
  (который, в свою очередь, собран из θ-функций: `gaussSumZ_mod_four_three` +
  мост `GaussSignTheta.tau_eq_gaussSumZ`);
* `dirichlet_l1_formula` — ⭐ ФОРМУЛА ДИРИХЛЕ В ФОРМЕ РЯДА: ряд
  `Σ_{k≥0} χ_p(k+1)/(k+1)` (условная сходимость: классические частичные суммы,
  фильтр `SummationFilter.conditional ℕ`) СХОДИТСЯ и его сумма равна
  `GlueL1.l1DirichletValue p χ_p = −(π/(p·√p))·Σ_{a mod p} χ_p(a)·a`.
  Доказательство — ровно `FourierBridge.glue_formula_closed p hp h_tau_three_mod_four`
  (h_fourier: Фурье-значения Σ ζ^{a(k+1)}/(k+1) = −log(2 sin(πa/p)) + iπ(1/2 − a/p)
  из fourier_series; χ-машинерия и инверсия — glue_l1_assembly;
  сходимость ряда по признаку Дирихле — hl1_convergence);
* `l1_dirichlet_eq_pi_hminus_div_sqrt` — h₋-ФОРМА значения: чистая полевая алгебра
  из определений: `l1DirichletValue p χ_p = π·h₋(p)/√p`, где
  `AnalyticL.hminusDirichlet p χ = −(1/p)·Σ_a χ(a)·a` (h₋ = −S/p, S = Σχ(a)·a);
* `dirichlet_hminus_relation` / `glueGoalSeries_closed` — Е-D-ЦЕЛЬ В ФОРМЕ РЯДА
  (без аналитического продолжения LFunction): ряд сходится к π·h₋(p)/√p. ЗАКРЫТО
  (def-цель `glueGoalSeries` — наш аналог `AnalyticL.glueGoal` для ряда);
* `glueGoal_of_lfunctionBridge` — связка с канонической `AnalyticL.glueGoal`
  (h₋(p) = (√p/π)·L(1,χ_p)): УСЛОВНОЕ закрытие — достаточно моста
  «значение `DirichletCharacter.LFunction (chi_p p) 1` = сумма ряда» (`lfunctionBridge`);
  тогда `AnalyticL.glueGoal p` следует переписыванием (сумма ряда единственна:
  `HasSum.unique`) + полевая алгебра.

Численный контроль (python, p ≡ 3 mod 4): S(χ_p) = Σ_{a=1}^{p−1}(a/p)·a равно
−p при p = 7, 11, 19 (χ_p −1 на невычетах: S = Σ_QR a − Σ_NQR a = −p) и −3p/4·… нет:
p = 23: S = −69 = −3·23; поэтому
  p = 7:  l1DirichletValue = −π·(−7)/(7√7) = π/√7  ≈ 1.1874
  p = 11: π/√11 ≈ 0.9473
  p = 19: π/√19 ≈ 0.7207
  p = 23: −π·(−69)/(23√23) = 3π/√23 ≈ 1.9656 — согласуется с ed23-спецзначением
  3π/√23 (файлы analytic_ed*/witness_p*: безусловные specialValue L(1,χ_p) = π·h/√p
  для конкретных p — двойная проверка согласованности).

## ЧТО ОСТАЛОСЬ (честно): LFunction-в-1-связка
`AnalyticL.glueGoal p` говорит про `DirichletCharacter.LFunction (chi_p p) 1` —
АНАЛИТИЧЕСКОЕ ПРОДОЛЖЕНИЕ L-функции. mathlib даёт только
`DirichletCharacter.LFunction_eq_LSeries` при Re s > 1; значение в s = 1 (наш ряд
сходится УСЛОВНО, в точке s = 1 наивный LSeries-ряд не абсолютно суммируем) — нужна
отдельная лемма-мост: L(1,χ_p) = (сумма ряда Σ χ_p(n)/n в смысле классических
частичных сумм) = π·h₋(p)/√p. Математический маршрут — Hurwitz-регуляризация
(H2-цепь: кирпичи `h2d_limit_gt` + `h2e_psi_closed` + `h2e_gamma_gt` в h2*-файлах:
Hurwitz-дзета ψ-пределы; сборка h2e_main — отдельная работа вне этого файла). Когда
мост доказан, `glueGoal_of_lfunctionBridge` даёт `AnalyticL.glueGoal p`, а вместе с
E-C (`specialValueGoal`: L(1,χ_p) = π·h(K)/√p, K = ℚ(√−p)) — `glueGoalFinal`
(h₋(p) = classNumber K) и классическую формулу числа классов.

Сборка (cwd = ath/lean):
  /home/cc/.elan/bin/lake env lean fourier_bridge.lean   # (olean-зависимость, если нет)
  /home/cc/.elan/bin/lake env lean dirichlet_l1_final.lean
-/

noncomputable section

open scoped BigOperators Real Topology

namespace DirichletL1Final

-- =====================================================================
-- §1. МОСТ-РАВЕНСТВО: GlueL1.gaussTau p χ_p = GaussSums.tau p
--     (ζ_p-форма: Σ χ(a)·ζ^{a.val} ↔ stdAddChar-форма: Σ χ(a)·e^{2πi·a.val/p})
-- =====================================================================

/-- слагаемое-мост: ζ_p^{a.val} = e^{2πi·a.val/p} — показательная форма
ζ-степени (ζ_p = e^{2πi/p}; `Complex.exp_nat_mul`: exp(z)^n = exp(n·z)). -/
lemma zeta_pow_val_eq_exp (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    GlueL1.zeta p ^ a.val =
      Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ)) := by
  unfold GlueL1.zeta
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

/-- слагаемые двух форм τ совпадают: ζ_p^{a.val} = stdAddChar(a) для всех a. -/
lemma gaussTau_term_eq (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    GlueL1.zeta p ^ a.val = ZMod.stdAddChar (N := p) a := by
  rw [GaussSums.stdAddChar_exp p a]
  exact zeta_pow_val_eq_exp p a

/-- **МОСТ**: `GlueL1.gaussTau p χ_p = GaussSums.tau p` — обе стороны суть
Σ_{a : ZMod p} χ_p(a)·(экспонента 2πi·a.val/p): gaussTau через ζ_p^a.val,
tau = gaussSum χ_p stdAddChar через stdAddChar. Равенство почленное. -/
theorem gaussTau_eq_tau (p : ℕ) [Fact p.Prime] (_hp2 : p ≠ 2) :
    GlueL1.gaussTau p (AnalyticL.chi_p p) = GaussSums.tau p := by
  classical
  unfold GlueL1.gaussTau GaussSums.tau gaussSum
  apply Finset.sum_congr rfl
  intro a ha
  rw [gaussTau_term_eq p a]

-- =====================================================================
-- §2. h_tau-ИНСТАНС: gaussTau p χ_p = i·√p при p ≡ 3 (mod 4)
--     (теорема Гаусса 1801; из GaussSignTheta4.signGoal_threeModFour через мост §1)
-- =====================================================================

/-- **h_tau для каркаса**: знак гауссовой суммы в GlueL1-форме: `gaussTau p χ_p = i·√p`
при p ≡ 3 (mod 4). Доказательство: `GaussSignTheta4.signGoal_threeModFour p hp`
(теорема Гаусса 1801: `GaussSums.tau p = i·√p`) + мост `gaussTau_eq_tau`
(§1; I·√p = √p·I — коммутативность умножения в ℂ). -/
theorem h_tau_three_mod_four (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    GlueL1.gaussTau p (AnalyticL.chi_p p) = Complex.I * (Real.sqrt (p : ℝ) : ℂ) := by
  have hsg := GaussSignTheta4.signGoal_threeModFour p hp
  change GaussSums.tau p = Complex.I * (Real.sqrt (p : ℝ) : ℂ) at hsg
  have hp2 : p ≠ 2 := by
    intro hp2
    subst p
    norm_num at hp
  rw [← gaussTau_eq_tau p hp2] at hsg
  exact hsg

-- =====================================================================
-- §3. ⭐ ФОРМУЛА ДИРИХЛЕ В ФОРМЕ РЯДА (все p ≡ 3 mod 4, machine-checked)
-- =====================================================================

/-- **ФОРМУЛА ДИРИХЛЕ (ряд-форма)**: ряд `Σ_{k≥0} χ_p(k+1)/(k+1)` сходится
(условно, классические частичные суммы — `SummationFilter.conditional ℕ`) и его
сумма равна `GlueL1.l1DirichletValue p χ_p = −(π/(p·√p))·Σ_{a mod p} χ_p(a)·a`.
Это в точности `FourierBridge.glue_formula_closed p hp h_tau_three_mod_four`:
h_fourier (Фурье-значения) + h_tau (§2) + автоматическая сходимость (Дирихле). -/
theorem dirichlet_l1_formula (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∃ L1 : ℂ, HasSum (fun k : ℕ => GlueL1.l1Term p (AnalyticL.chi_p p) k) L1
        (SummationFilter.conditional ℕ) ∧
      L1 = GlueL1.l1DirichletValue p (AnalyticL.chi_p p) := by
  exact FourierBridge.glue_formula_closed p hp (h_tau_three_mod_four p hp)

-- =====================================================================
-- §4. h₋-СВЯЗКА: l1DirichletValue = π·h₋(p)/√p (h₋ = −(1/p)·Σχ(a)·a)
-- =====================================================================

/-- **h₋-форма значения**: `l1DirichletValue p χ_p = π·h₋(p)/√p`, где
`AnalyticL.hminusDirichlet p χ = −(1/p)·Σ_{a mod p} χ(a)·a` — чистое полевое
тождество из определений: −π·S/(p·√p) = π·(−S/p)/√p. -/
theorem l1_dirichlet_eq_pi_hminus_div_sqrt (p : ℕ) [Fact p.Prime] (_hp : p % 4 = 3) :
    GlueL1.l1DirichletValue p (AnalyticL.chi_p p) =
      (Real.pi : ℂ) * AnalyticL.hminusDirichlet p (AnalyticL.chi_p p) /
        (Real.sqrt (p : ℝ) : ℂ) := by
  unfold GlueL1.l1DirichletValue GlueL1.Ssum AnalyticL.hminusDirichlet
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
  have hs0 : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt
      (Real.sqrt_pos.mpr (by exact_mod_cast (lt_of_lt_of_le (by norm_num) hp2))))
  field_simp [hp0, hs0]

-- =====================================================================
-- §5. Е-D-ЦЕЛЬ В ФОРМЕ РЯДА (закрыто) и УСЛОВНАЯ связка с AnalyticL.glueGoal
-- =====================================================================

/-- **Е-D-цель в форме ряда** (наш аналог `AnalyticL.glueGoal` без аналитического
продолжения): ряд `Σ χ_p(k+1)/(k+1)` сходится к π·h₋(p)/√p. -/
def glueGoalSeries (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ L1 : ℂ, HasSum (fun k : ℕ => GlueL1.l1Term p (AnalyticL.chi_p p) k) L1
      (SummationFilter.conditional ℕ) ∧
    L1 = (Real.pi : ℂ) * AnalyticL.hminusDirichlet p (AnalyticL.chi_p p) /
      (Real.sqrt (p : ℝ) : ℂ)

/-- **h₋-связка ряда**: ряд сходится и его сумма равна π·h₋(p)/√p
(сборка §3 + §4: существование из `dirichlet_l1_formula`, значение через
`l1_dirichlet_eq_pi_hminus_div_sqrt`). -/
theorem dirichlet_hminus_relation (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∃ L1 : ℂ, HasSum (fun k : ℕ => GlueL1.l1Term p (AnalyticL.chi_p p) k) L1
        (SummationFilter.conditional ℕ) ∧
      L1 = (Real.pi : ℂ) * AnalyticL.hminusDirichlet p (AnalyticL.chi_p p) /
        (Real.sqrt (p : ℝ) : ℂ) := by
  rcases dirichlet_l1_formula p hp with ⟨L1, hsum, hval⟩
  refine ⟨L1, hsum, ?_⟩
  rw [hval]
  exact l1_dirichlet_eq_pi_hminus_div_sqrt p hp

/-- **def-цель закрыта**: `glueGoalSeries p` (Е-D в форме ряда) доказана для всех
p ≡ 3 (mod 4). -/
theorem glueGoalSeries_closed (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    glueGoalSeries p :=
  dirichlet_hminus_relation p hp

/-- **LFunction-в-1-мост** (ОСТАВШАЯСЯ гипотеза): значение аналитического
продолжения `DirichletCharacter.LFunction (chi_p p) 1` равно сумме нашего ряда
(классические частичные суммы). mathlib знает только `LFunction_eq_LSeries` при
Re s > 1; значение в s = 1 — отдельная лемма (Hurwitz-регуляризация, H2-цепь:
h2d_limit_gt/h2e_psi_closed/h2e_gamma_gt). -/
def lfunctionBridge (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ L1 : ℂ, HasSum (fun k : ℕ => GlueL1.l1Term p (AnalyticL.chi_p p) k) L1
      (SummationFilter.conditional ℕ) ∧
    DirichletCharacter.LFunction (AnalyticL.chi_p p) 1 = L1

/-- **Условное закрытие `AnalyticL.glueGoal`**: если L(1,χ_p) = сумма ряда
(`lfunctionBridge`), то h₋(p) = (√p/π)·L(1,χ_p) (`AnalyticL.glueGoal p`):
сумма ряда единственна (`HasSum.unique`), затем π·h₋/√p-форма (§4-§5) и полевая
алгебра (√p/π)·(π·h₋/√p) = h₋. -/
theorem glueGoal_of_lfunctionBridge (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    lfunctionBridge p → AnalyticL.glueGoal p := by
  intro hbr
  rcases hbr with ⟨L1, hsumL1, hLF⟩
  rcases dirichlet_hminus_relation p hp with ⟨L2, hsumL2, hval2⟩
  have hL : L1 = L2 := HasSum.unique hsumL1 hsumL2
  unfold AnalyticL.glueGoal
  rw [hLF, hL, hval2]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
  have hs0 : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt
      (Real.sqrt_pos.mpr (by exact_mod_cast (lt_of_lt_of_le (by norm_num) hp2))))
  field_simp [hpi, hs0]

-- =====================================================================
-- §6. #check-ПРОТОКОЛ (финальные теоремы сборки)
-- =====================================================================

#check DirichletL1Final.gaussTau_eq_tau
#check DirichletL1Final.h_tau_three_mod_four
#check DirichletL1Final.dirichlet_l1_formula
#check DirichletL1Final.l1_dirichlet_eq_pi_hminus_div_sqrt
#check DirichletL1Final.dirichlet_hminus_relation
#check DirichletL1Final.glueGoalSeries_closed
#check DirichletL1Final.glueGoal_of_lfunctionBridge
#check GaussSignTheta4.signGoal_threeModFour
#check FourierBridge.glue_formula_closed
#check HL1.l1_formula_closed

end DirichletL1Final
