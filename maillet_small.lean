/-
  ath/lean/maillet_small.lean — MAILLET-DETERMINANTS: малые численные витрины.

  Проект ath/lean, Lean 4.34.0-rc2, mathlib @ 5aedf732.  Namespace: MailletSmall.
  Среда: `cd ath/lean; LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . maillet_small.lean`.

  МАТЕМАТИКА (Hirabayashi 1998, Acta Arith. 83, 391–397; см.
  ath/docs/papers/REVIEW_HIRABAYASHI_SCHOOL.md, ath/docs/references/hirabayashi_1998_acta_arith_83.txt,
  отчёт ath/research/maillet_determinants_check.md).

  K = Q(ζ_p), p простое, n = (p−1)/2.  Классические нормализации:
    Maillet:      det( [i·j⁻¹]_p − p/2 )_{i,j≤n}          = (−1)^n · h⁻ · p^{n−1} / 2;
    Demyanenko:   det( 1/2 − 1_{ [i·j⁻¹]_p ≤ n } )_{i,j≤n} = (−1)^n · h⁻ · F_K / (2p),
                  где F_K = ∏_{χ odd} (2 − χ_f(2)).
  Численно проверено (точный Bareiss / Fraction, p < 300): все простые p < 200 и ещё
  p = 211, 223, …, 293 — обе нормализации, h⁻ сверен с произведением Hasse по характерам
  (расхождение в лог-шкале ≤ 1e-12) и с литературными значениями; F_K сверен с
  комплексным произведением ∏(2 − χ(2)) (для p < 83 — точно, далее лог-сверка).
  Подробности и таблицы — в ath/research/maillet_determinants_check.md.

  В этом файле — численные витрины (0 sorry; 3×3 — norm_num через Matrix.det_fin_three,
  5×5 — decide +kernel, как принято в проекте, напр. x_alt_kn.lean):

  * p = 7: матрицы M7 (Maillet 3×3) и D7 (Demyanenko 3×3), det, нормализация
    (−49/2 и −1/2) и НЕРАВЕНСТВА-равенства Хирабаяси (5) и (6) в числовой форме:
        g*·h* = (−1)^n (Q_K·w_K / m^n) · det(M),   e_K·g*·h* = (−1)^n (Q_K·w_K / F_K) · det(D)
    при g* = 1, Q_K·w_K = 2p = 14, m = 7, F_K = 7, h* = 1.

  * p = 11: M11 (Maillet 5×5, det = −14641/2), A11 = 2·M11 (целочисленно:
    det(A11) = −2⁴·11⁴ — та же нормализация), D11z = 2·D11 (det = −48, F_K = 33),
    D11 (det = −3/2) и равенство Хирабаяси (6).

  * K = Q(√−p) — 1×1-специализации b = p+1 (Maillet) и b = 2 (Demyanenko), p = 7, 11,
    h(−p) = 1 из ath/research/hminus_table.md:  T_H^(b) = −(b − χ_p(b))·h/2,
    T_H = (Σ_{k∈QR}⌊bk/p⌋ − Σ_{k∈NR}⌊bk/p⌋)/2.

  СТАТУС: компилируется, rc = 0, 0 sorry/axiom/admit/unsafe.
-/

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

open Matrix

namespace MailletSmall

/-! ## 1. p = 7: Maillet 3×3

Записи M7[i][j] = [i·j⁻¹]₇ − 7/2, индексы i, j ∈ {1, 2, 3} (n = (7−1)/2 = 3);
[i·j⁻¹]₇ — наименьший положительный вычет: j⁻¹ mod 7 = 1, 4, 5 для j = 1, 2, 3. -/
def M7 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![(-5 : ℚ) / 2, (1 : ℚ) / 2, (3 : ℚ) / 2;
     (-3 : ℚ) / 2, (-5 : ℚ) / 2, (-1 : ℚ) / 2;
     (-1 : ℚ) / 2, (3 : ℚ) / 2, (-5 : ℚ) / 2]

/-- det(M7) = −49/2 (численно: Bareiss − p = 7, n = 3, h⁻ = 1). -/
theorem M7_det : M7.det = -49 / 2 := by
  rw [Matrix.det_fin_three]
  simp [M7]
  norm_num

/-- Классическая нормализация Майе: det = (−1)^n · h⁻ · p^{n−1} / 2 при n = 3, h⁻ = 1. -/
theorem M7_det_normalized : M7.det = (-1 : ℚ) ^ 3 * (1 : ℚ) * (7 : ℚ) ^ (3 - 1) / 2 := by
  rw [M7_det]
  norm_num

/-- Hirabayashi 1998, следствие (5) (Maillet) для K = Q(ζ₇), b = m+1 = 8, численно:
    g*·h* = (−1)^n · (Q_K·w_K / m^n) · det(M),  т.е. 1 = (−1)³·(14/7³)·(−49/2). -/
theorem hirabayashi_1998_p7_maillet :
    (1 : ℚ) = (-1 : ℚ) ^ 3 * ((14 : ℚ) / 7 ^ 3) * M7.det := by
  rw [M7_det]
  norm_num

/-! ## 2. p = 7: Demyanenko 3×3

Записи D7[i][j] = 1/2 − 1_{ [i·j⁻¹]₇ ≤ 3 }. -/
def D7 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![(-1 : ℚ) / 2, (1 : ℚ) / 2, (1 : ℚ) / 2;
     (-1 : ℚ) / 2, (-1 : ℚ) / 2, (-1 : ℚ) / 2;
     (-1 : ℚ) / 2, (1 : ℚ) / 2, (-1 : ℚ) / 2]

/-- det(D7) = −1/2. -/
theorem D7_det : D7.det = -1 / 2 := by
  rw [Matrix.det_fin_three]
  simp [D7]
  norm_num

/-- Нормализация Демьяненко: det = (−1)^n · h⁻ · F_K / (2p), F_K = 7 при p = 7. -/
theorem D7_det_normalized : D7.det = (-1 : ℚ) ^ 3 * (1 : ℚ) * 7 / (2 * 7) := by
  rw [D7_det]
  norm_num

/-- Hirabayashi 1998, следствие (6) (Demyanenko) для K = Q(ζ₇), b = 2, численно:
    e_K·g*·h* = (−1)^n · (Q_K·w_K / F_K) · det(D),  т.е. 1 = (−1)³·(14/7)·(−1/2). -/
theorem hirabayashi_1998_p7_demyanenko :
    (1 : ℚ) = (-1 : ℚ) ^ 3 * ((14 : ℚ) / 7) * D7.det := by
  rw [D7_det]
  norm_num

/-! ## 3. p = 11: Maillet 5×5 (n = 5, h⁻ = 1)

Записи M11[i][j] = [i·j⁻¹]₁₁ − 11/2; индексы 1..5, j⁻¹ mod 11 = 1, 6, 4, 3, 9. -/
def M11 : Matrix (Fin 5) (Fin 5) ℚ :=
  !![(-9 : ℚ) / 2, (1 : ℚ) / 2, (-3 : ℚ) / 2, (-5 : ℚ) / 2, (7 : ℚ) / 2;
     (-7 : ℚ) / 2, (-9 : ℚ) / 2, (5 : ℚ) / 2, (1 : ℚ) / 2, (3 : ℚ) / 2;
     (-5 : ℚ) / 2, (3 : ℚ) / 2, (-9 : ℚ) / 2, (7 : ℚ) / 2, (-1 : ℚ) / 2;
     (-3 : ℚ) / 2, (-7 : ℚ) / 2, (-1 : ℚ) / 2, (-9 : ℚ) / 2, (-5 : ℚ) / 2;
     (-1 : ℚ) / 2, (5 : ℚ) / 2, (7 : ℚ) / 2, (-3 : ℚ) / 2, (-9 : ℚ) / 2]

/-- det(M11) = −14641/2 = −11⁴/2. -/
theorem M11_det : M11.det = -14641 / 2 := by
  rw [Matrix.det_apply]
  decide +kernel

theorem M11_det_normalized : M11.det = (-1 : ℚ) ^ 5 * (1 : ℚ) * (11 : ℚ) ^ (5 - 1) / 2 := by
  rw [M11_det]
  norm_num

/-- Hirabayashi (5) для K = Q(ζ₁₁), b = 12: 1 = (−1)⁵·(22/11⁵)·(−11⁴/2). -/
theorem hirabayashi_1998_p11_maillet :
    (1 : ℚ) = (-1 : ℚ) ^ 5 * ((22 : ℚ) / 11 ^ 5) * M11.det := by
  rw [M11_det]
  norm_num

/-- A11 = 2·M11 (целочисленная запись: A11[i][j] = 2·[i·j⁻¹]₁₁ − 11). -/
def A11 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-9, 1, -3, -5, 7;
     -7, -9, 5, 1, 3;
     -5, 3, -9, 7, -1;
     -3, -7, -1, -9, -5;
     -1, 5, 7, -3, -9]

/-- det(A11) = det(2·M11) = 2⁵·det(M11) = −234256 = −2⁴·11⁴. -/
theorem A11_det : A11.det = -234256 := by
  rw [Matrix.det_apply]
  decide +kernel

/-- Та же нормализация Майе без дробей: det(2M) = −2^{n−1}·p^{n−1}, n = 5. -/
theorem A11_det_normalized :
    A11.det = -((2 : ℤ) ^ (5 - 1) * (11 : ℤ) ^ (5 - 1)) := by
  rw [A11_det]
  norm_num

/-! ## 4. p = 11: Demyanenko 5×5

Записи D11[i][j] = 1/2 − 1_{ [i·j⁻¹]₁₁ ≤ 5 }; D11z = 2·D11 (целые ±1). -/
def D11 : Matrix (Fin 5) (Fin 5) ℚ :=
  !![(-1 : ℚ) / 2, (1 : ℚ) / 2, (-1 : ℚ) / 2, (-1 : ℚ) / 2, (1 : ℚ) / 2;
     (-1 : ℚ) / 2, (-1 : ℚ) / 2, (1 : ℚ) / 2, (1 : ℚ) / 2, (1 : ℚ) / 2;
     (-1 : ℚ) / 2, (1 : ℚ) / 2, (-1 : ℚ) / 2, (1 : ℚ) / 2, (-1 : ℚ) / 2;
     (-1 : ℚ) / 2, (-1 : ℚ) / 2, (-1 : ℚ) / 2, (-1 : ℚ) / 2, (-1 : ℚ) / 2;
     (-1 : ℚ) / 2, (1 : ℚ) / 2, (1 : ℚ) / 2, (-1 : ℚ) / 2, (-1 : ℚ) / 2]

/-- det(D11) = −3/2. -/
theorem D11_det : D11.det = -3 / 2 := by
  rw [Matrix.det_apply]
  decide +kernel

/-- Нормализация Демьяненко: (−1)^n·h⁻·F_K/(2p) = (−1)⁵·33/22 = −3/2 (F_K = 33 при p = 11). -/
theorem D11_det_normalized : D11.det = (-1 : ℚ) ^ 5 * (1 : ℚ) * 33 / (2 * 11) := by
  rw [D11_det]
  norm_num

/-- Hirabayashi (6) для K = Q(ζ₁₁), b = 2: 1 = (−1)⁵·(22/33)·(−3/2). -/
theorem hirabayashi_1998_p11_demyanenko :
    (1 : ℚ) = (-1 : ℚ) ^ 5 * ((22 : ℚ) / 33) * D11.det := by
  rw [D11_det]
  norm_num

/-- Целочисленная форма Демьяненко: D11z = 2·D11, det = 2⁵·(−3/2) = −48. -/
def D11z : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1, 1, -1, -1, 1;
     -1, -1, 1, 1, 1;
     -1, 1, -1, 1, -1;
     -1, -1, -1, -1, -1;
     -1, 1, 1, -1, -1]

theorem D11z_det : D11z.det = -48 := by
  rw [Matrix.det_apply]
  decide +kernel

theorem D11z_det_normalized :
    (D11z.det : ℚ) = (2 : ℚ) ^ 5 * ((-1 : ℚ) ^ 5 * (1 : ℚ) * 33 / (2 * 11)) := by
  rw [D11z_det]
  norm_num

/-! ## 5. K = Q(√−p): 1×1-специализации b = p+1 (Maillet) и b = 2 (Demyanenko)

Для p ≡ 3 mod 4, h = h(−p), R = {H}, T_H^(b) = (Σ_{k∈QR}⌊bk/p⌋ − Σ_{k∈NR}⌊bk/p⌋)/2
и лемма Гирстмайра/Хирабаяси даёт T_H^(b) = −(b − χ_p(b))·h/2.  Здесь p = 7, 11;
h(−7) = h(−11) = 1 — из ath/research/hminus_table.md (сверено с OEIS A002143).

p = 7:  QR = {1, 2, 4}, Σ_QR k = 7;
        b = 8:  T_H = 7 − 7·6/4 = −7/2 = −p·h/2;
        b = 2:  ⌊2k/7⌋ = 0,0,1 (QR), = 0,1,1 (NR), T_H = (1 − 2)/2 = −1/2 = −(2−χ(2))h/2.
p = 11: QR = {1, 3, 4, 5, 9}, Σ_QR k = 22;
        b = 12: T_H = 22 − 11·10/4 = −11/2 = −p·h/2;
        b = 2:  ⌊2k/11⌋ = 0,0,0,0,1 (QR), = 0,1,1,1,1 (NR), T_H = (1 − 4)/2 = −3/2. -/

theorem quad_p7_maillet : ((7 : ℚ) - 7 * 6 / 4 = -7 * 1 / 2) := by
  norm_num

theorem quad_p7_demyanenko : (((1 : ℚ) - 2) / 2 = -(2 - 1) * 1 / 2) := by
  norm_num

theorem quad_p11_maillet : ((22 : ℚ) - 11 * 10 / 4 = -11 * 1 / 2) := by
  norm_num

theorem quad_p11_demyanenko : (((1 : ℚ) - 4) / 2 = -(2 - (-1)) * 1 / 2) := by
  norm_num

end MailletSmall
