/-
# ath/lean/master_summary.lean — СВОДНЫЙ ИНДЕКС ГЛАВНЫХ MACHINE-CHECKED ТЕОРЕМ
(Appendix A для статьи)

Проект: `ath/lean` — ~140 .lean-файлов (≈4 МБ), mathlib @5aedf732, 0 sorry/axiom/admit.
Этот файл не содержит доказательств: он импортирует ключевые финальные модули и
прогоняет #check-протокол всех главных теорем — быстрое «оглавление» результата.

Ключевые блоки проекта:
  (1) DFT-3 / Girstmair: X = −(b+1)h₋(p) и формулы X(n/p) через Re-части B₁,ψ
      для k-рептендов (x_alt_convolve/numerator/half/half_n/k3/k4/kn_n);
  (2) Класс-числа и формула Дирихле: X_{T/2} = −(n/p)(b+1)·classNumber (для
      p = 7, 11, 19, 23, 43, 67); L(1,χ_p) = −(π/(p√p))·Σ χ_p(a)a, E-D-мост;
  (3) 🏆 ГЛАВНАЯ ТЕОРЕМА: h₋(p) = classNumber (KP p) для ВСЕХ p ≡ 3 (mod 4), p ≥ 7
      (param_full_close.lean, безусловно);
  (4) Классика: Фурье sin/cos-пределы, теорема Гаусса G(p) = √p / i√p,
      дигамма-разложение Гурвица, сходимость L(1,χ_p) (Дирихле);
  (5) Орбиты цифр: теорема C (канон орбиты), min-NQR-теорема, антисимметрия
      рангов/движений (rank_complement, px_motions), companion-несение;
  (6) Коэффициентные тождества a_n(K) = Σ_{d|n} χ(d) для K7/K11/K19/K23 и
      безусловные ζ_K = ζ·L(χ), L(1,χ) ∈ {π/√7, π/√19, 3π/√23};
  (7) residue: ζ_K = π·h(K)/√q для K43/K67 (безусловно).

Компиляция (cwd = ath/lean; olean-цепочка собрана, включая этот файл):
  LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . master_summary.lean
-/

import x_alt_convolve
import x_alt_numerator
import x_alt_half
import x_alt_half_n
import x_alt_k3
import x_alt_k4
import x_alt_kn_n
import x_alt_class_number
import x_alt_master_cn
import dirichlet_formula
import ed_final_bridge
import dirichlet_vis11
import glue_l1_assembly
import lfunction_bridge
import param_full_close
import fourier_series
import gauss_sign_theta2
import h2e_final
import hl1_convergence
import orbit_canonical
import orbit_min_nqr
import rank_complement
import px_motions
import companion_nest
import coeff_identity7_final
import coeff_identity_final
import coeff_identity23_final
import coeff_identity19_final
import analytic_special7
import analytic_special
import analytic_special43_67

noncomputable section

-- =====================================================================
-- §1. DFT-3 / GIRSTMAIR: знакопеременная сумма цифр периода 1/p
-- =====================================================================

/- Главная теорема (общая форма): X = Σ_i (−1)^i d_i (цифры полного периода 1/p
по основанию b, ord_p(b) = p−1, p ≡ 3 mod 4, p ≥ 7) равна −(b+1)·h₋(p). -/
#check XAltConvolve.xac_main

/- Закон знака: X(n/p) = (n/p)·X(1/p) для 1 ≤ n < p (знак Лежандра). -/
#check XAltNumerator.xn_main

/- k = 2 (half-reptend, p ≡ 5 mod 8): ∃ψ порядка 4 (ψ(b) = −1, ψ² = χ₂) с
X = (b+1)·Re B₁,ψ, где B₁,ψ = (1/p)·Σ_a ψ(a)·a. -/
#check XAltHalf.xah_exists_formula

/- k = 2 для любого n: X(n/P) = (b+1)·Re(ψ(n)⁻¹·B₁,ψ), 1 ≤ n < p. -/
#check XAltHalfN.xah_n_exists

/- k = 3 (third-reptend, p ≡ 1 mod 6): ∃ψ порядка 6 с
X = (b+1)·(2·Re B₁,ψ − h₋(p))/3. -/
#check XAltK3.xah3e_exists_formula

/- k = 4 (p ≡ 1 mod 8): ∃ψ порядка 8 с X = (b+1)·(Re B₁,ψ + Re B₁,ψ³)/2. -/
#check XAltK4.x4e_exists_formula

/- ЗАКОН (★) (общий k): 1 ≤ k, k | p−1, T = (p−1)/k чётно, ord_p(b) = T ⟹
∃ψ порядка 2k с X(n/P) = ((b+1)/k)·Σ_{j<k} ψ(n)^{−(1+2j)}·B₁,ψ^{1+2j}. -/
#check XAltKnN.xkn_n_exists

-- =====================================================================
-- §2. КЛАСС-ЧИСЛА (p = 7, 19) И ФОРМУЛА ДИРИХЛЕ
-- =====================================================================

/- p = 7: Σ_{i<6} d_i·(−1)^i = −11·classNumber K7 (обе части = −11). -/
#check XAltClassNumber.xcn_X7

/- p = 19: Σ_{i<18} d_i·(−1)^i = −11·classNumber K19 (обе части = −11). -/
#check XAltClassNumber.xcn_X19

/- Мастер-теорема (classNumber-форма), p = 7, b = 10:
X_{T/2}(n/7) = −(n/7)·11·classNumber K7 для 1 ≤ n < 7. -/
#check XAltMasterCN.master_cn7

/- То же, p = 11, b = 2: X(n/11) = −(n/11)·3·classNumber K11. -/
#check XAltMasterCN.master_cn11

/- То же, p = 19, b = 10: X(n/19) = −(n/19)·11·classNumber K19. -/
#check XAltMasterCN.master_cn19

/- То же, p = 23, b = 5: X(n/23) = −(n/23)·6·classNumber K23 (= 3). -/
#check XAltMasterCN.master_cn23

/- То же, p = 23, b = 7 (второй первообразный корень):
X(n/23) = −(n/23)·8·classNumber K23. -/
#check XAltMasterCN.master_cn23_7

/- То же, p = 43, b = 3: X(n/43) = −(n/43)·4·classNumber K43. -/
#check XAltMasterCN.master_cn43

/- То же, p = 67, b = 2: X(n/67) = −(n/67)·3·classNumber K67. -/
#check XAltMasterCN.master_cn67

/- Формула Дирихле (ряд-форма): ряд Σ_{k≥0} χ_p(k+1)/(k+1) сходится (условно)
и его сумма равна l1DirichletValue p (chi_p p). -/
#check DirichletFormula.dirichlet_l1_formula

/- Формула Дирихле, развёрнутая: L1 = −(π·S)/(p·√p), S = Σ_{a mod p} χ_p(a)·a. -/
#check DirichletFormula.dirichlet_L1_value

/- 🏆 E-D финальный мост: L(χ_p, 1) = l1DirichletValue p (chi_p p) — значение
аналитического продолжения L-функции Дирихле равно формуле Дирихле. -/
#check EDFinal.ed_final_L1

/- p = 7: L(1, χ₇) = π/√7 (численная витрина моста). -/
#check EDFinal.ed_final_7

/- p = 11: L(1, χ₁₁) = π/√11 (сверка двух машинных путей E-D и Дирихле). -/
#check DirichletVis11.dirichlet_11_matches_ed11

/- Сборка (каркас) glue-формулы: из кирпичей h_fourier/h_tau, сходимости hL1 и
χ(−1) = −1, χ² = 1 следует L1 = −(π/(p√p))·Σ_a χ(a)·a. -/
#check GlueL1.glue_l1_formula

/- БЕЗУСЛОВНОЕ закрытие W-E5: glueGoal p для ЛЮБОГО простого p ≡ 3 mod 4
(композиция Абель-теоремы и моста lfunctionBridge). -/
#check LFunctionBridge.glueGoal_chi_p_closed

-- =====================================================================
-- §3. 🏆 ГЛАВНАЯ ТЕОРЕМА: h₋(p) = classNumber K_p ДЛЯ ВСЕХ p ≡ 3 mod 4
-- =====================================================================

/- 🏆 БЕЗУСЛОВНО (для произвольного простого p ≡ 3 mod 4, p ≥ 7):
hminus_goal p, т.е. classNumber (KP p) = h₋(p) = −(Σ_{a} (a/p)·a)/p,
где KP p = ℚ(ω_p) = ℚ(√−p). Сборка: коэффициентное тождество + геометрия
(torsionOrder = 2, regulator = 1, discr = −p). -/
#check ParamFullClose.main_theorem

/- Витрина p = 7: hminus_goal 7. -/
#check ParamFullClose.p7_hminus

/- Витрина p = 11: hminus_goal 11. -/
#check ParamFullClose.p11_hminus

/- Витрина p = 7: classNumber (KP 7) = 1. -/
#check ParamFullClose.p7_classNumber_eq_one

-- =====================================================================
-- §4. КЛАССИЧЕСКИЕ АНАЛИТИЧЕСКИЕ РЕЗУЛЬТАТЫ
-- =====================================================================

/- Фурье-предел: Σ sin(nx)/n → (π−x)/2 при 0 < x < 2π (частичные суммы). -/
#check FourierSeries.sin_div_n_tendsto

/- Фурье-предел: Σ cos(nx)/n → −log(2 sin(x/2)). -/
#check FourierSeries.cos_div_n_tendsto

/- Теорема Гаусса 1801 (p ≡ 3 mod 4): G(p) = i·√p (квадратичная сумма Гаусса). -/
#check GaussSignTheta2.signGoalG_threeModFour

/- Теорема Гаусса 1801 (p ≡ 1 mod 4): G(p) = √p. -/
#check GaussSignTheta2.signGoalG_oneModFour

/- H2e (дигамма для Гурвица): lim_{s→1⁺}[hurwitzZeta a s − 1/(s−1)] = −ψ(a)
для 0 < a ≤ 1 (безусловно, из кирпичей H2d+H2b+ZetaAsymp). -/
#check H2EFinal.h2e_digamma_closed

/- То же в точной def-форме цели hurwitz_s1.lean (hurwitzDigammaGoal a). -/
#check H2EFinal.hurwitz_digamma_closed

/- Сходимость L(1, χ_p) (условная, по Дирихле) для p ≡ 3 mod 4 — закрытие
гипотезы hL1 каркаса glue_l1_assembly. -/
#check HL1.hL1_hasSum_chi_p

-- =====================================================================
-- §5. ОРБИТЫ ЦИФР (теорема C), МИНИМАЛЬНЫЙ NQR, РАНГИ/ДВИЖЕНИЯ
-- =====================================================================

/- ТЕОРЕМА C (полная): канон постоянен на классе орбиты и различен на разных
классах: canon(n) = canon(n') ↔ n' ∈ n·⟨b⟩ (циклическая орбита цифр периода). -/
#check OrbitCanonical.c_canonVal_eq_iff_mem_orbit

/- Следствие теоремы C: n' вне орбиты n ⟹ каноны различны. -/
#check OrbitCanonical.c_canonVal_distinct

/- Теорема о минимальном невычете (орбитальная форма): n ∈ орбита(1) ⟺
(n/p) = 1, т.е. орбиты {b^t} и её дополнение суть QR/NQR. -/
#check OrbitMinNQR.ol_main

/- n минимальный невычет ⟺ n ∉ орбита(1) и все меньшие лежат в орбите(1). -/
#check OrbitMinNQR.omn_nqr_iff_not_orbit1

/- Антисимметрия рангов периода (T = 2m, комплемент d_{j+m} = (B−1)−d_j):
rank(d_{(i+m) mod T}) = T + 1 − rank(d_i). -/
#check RankComplement.rc_rank_complement

/- Антисимметрия движений Δ_{i+m} = −Δ_i (d_{j+m} = c − d_j, период T = 2m). -/
#check PxMotions.motions_antisym

/- Companion-несение: если Q | 10^T−1, Q = 1+mT, ht(T = 2t, ord_Q(10) = T),
то символ Лежандра (10/Q) = (−1)^m. -/
#check CompanionNest.companion_legendre

-- =====================================================================
-- §6. КОЭФФИЦИЕНТНЫЕ ТОЖДЕСТВА: a_n(K) = Σ_{d|n} χ(d) И ζ_K = ζ·L(χ)
-- =====================================================================

/- K7: для всех n ≠ 0 число a_n(K7) целых идеалов нормы n равно Σ_{d|n} χ₇(d)
(полное коэффициентное тождество, сборка индукцией). -/
#check CoeffIdentity7Final.coeffIdentityK7_proved

/- K7: ζ_K7(s) = ζ(s)·L(s,χ₇) при Re s > 1 — БЕЗУСЛОВНО. -/
#check CoeffIdentity7Final.zetaK7_unconditional

/- K7: L(1,χ₇) = π/√7 БЕЗУСЛОВНО. -/
#check CoeffIdentity7Final.specialValue_K7_unconditional

/- K11: a_n(K11) = Σ_{d|n} χ₁₁(d) для всех n ≠ 0. -/
#check CoeffIdentityFinal.coeffIdentityK11_proved

/- K23: a_n(K23) = Σ_{d|n} χ₂₃(d) для всех n ≠ 0. -/
#check CoeffIdentity23Final.coeffIdentityK23_proved

/- K23: ζ_K23(s) = ζ(s)·L(s,χ₂₃) при Re s > 1 — БЕЗУСЛОВНО. -/
#check CoeffIdentity23Final.zetaK23_unconditional

/- K23: L(1,χ₂₃) = 3π/√23 БЕЗУСЛОВНО. -/
#check CoeffIdentity23Final.specialValue_K23_unconditional

/- K19: a_n(K19) = Σ_{d|n} χ₁₉(d) для всех n ≠ 0. -/
#check CoeffIdentity19Final.coeffIdentityK19_proved

/- K19: ζ_K19(s) = ζ(s)·L(s,χ₁₉) при Re s > 1 — БЕЗУСЛОВНО. -/
#check CoeffIdentity19Final.zetaK19_unconditional

-- =====================================================================
-- §7. RESIDUE ДЗЕТА-ФУНКЦИЙ ДЕДЕКИНДА: ζ_K = π·h(K)/√q
-- =====================================================================

/- residue ζ_K43 = π·h(K43)/√43 — БЕЗУСЛОВНО (класс-число через формулу
mathlib; torsionOrder и regulator доказаны). -/
#check AnalyticSpecial4367.dedekindZeta_residue_K43

/- residue-витрина K43: h(K43) = 1 ⟹ residue ζ_K43 = π/√43. -/
#check AnalyticSpecial4367.residue_value_K43

/- residue ζ_K67 = π·h(K67)/√67 — БЕЗУСЛОВНО. -/
#check AnalyticSpecial4367.dedekindZeta_residue_K67

/- residue-витрина K67: h(K67) = 1 ⟹ residue ζ_K67 = π/√67. -/
#check AnalyticSpecial4367.residue_value_K67

/- residue-витрина K7: ζ_K7 = π/√7 (из analytic_special7.lean, безусловно). -/
#check AnalyticSpecial7.dedekindZeta_residue_K7

/- residue-витрина K11: ζ_K11 = π/√11 (из analytic_special.lean, безусловно). -/
#check AnalyticSpecial.dedekindZeta_residue_K11

/- residue-витрина K23: ζ_K23 = 3π/√23 (h(K23) = 3). -/
#check AnalyticSpecial.dedekindZeta_residue_K23

end
