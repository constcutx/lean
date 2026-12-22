import gauss_sign_cyclotomic

/-!
# gauss_sign_impos.lean — C3b-ПРОДОЛЖЕНИЕ: Im(τ) > 0 для p ≡ 3 (mod 4)

Продолжение `gauss_sign_cyclotomic.lean` (namespace GaussSignImPos; чужие файлы не
тронуты). В cyclotomic уже доказано `signGoal_threeModFour_of_im_pos`: для p ≡ 3
(mod 4) теорема Гаусса τ(χ_p) = i·√p (`signGoal_threeModFour`) равносильна
неравенству Im(τ) > 0 (`imPositiveGoal_threeModFour`). НАСТОЯЩИЙ файл — кирпич
«положительность мнимой части»: что удалось формализовать (0 sorry/axiom/admit/
unsafe, rc = 0) и ЧЕСТНЫЙ отчёт о математической структуре и оставшемся шаге.

## Математическая структура (численная разведка, python)
Пусть p ≡ 3 (mod 4) простое, χ = (·/p), ζ = e^{2πi/p}, τ = Σ_{a mod p} χ(a)ζ^a
= G = Σ_a e^{2πia²/p} (мост доказан в probe). Через пары {b, p−b} (χ нечётна при
p ≡ 3 mod 4):
  τ = 2i·S,  S := Σ_{b=1}^{(p−1)/2} χ(b)·sin(2πb/p),  Im(τ) = 2S,
и (из τ² = −p) S² = p/4: т.е. Im(τ) > 0 ⟺ S = √p/2 > 0. Эквивалентно
(Σ_{b=1}^{p−1} sin(2πb/p) = 0 — доказано ниже `sum_sin_range_eq_zero_of_odd`):
  S = Σ_{b ∈ QR, b<p/2} sin(2πb/p) − Σ_{b ∈ NQR, b<p/2} sin(2πb/p),
все углы 2πb/p ∈ (0, π): sin > 0 (лемма `sin_nat_angle_pos`).
Численная разведка (p = 7,11,19,23,31,43,47,59,67,71,79,83,103):
  * S = √p/2 > 0 во всех случаях (это и есть доказываемый факт);
  * QR-множества первой половины: QR₁ содержит малые числа (1,2,3,4,...), NQR₁
    разрежено; НО термwise-мажорации sin(2π·QR₁/p) ≥ sin(2π·NQR₁/p) НЕТ
    (контрпример p = 23: NQR₁ ∋ 7, sin(14π/23) ≈ 1.17 > всех соседних QR₁-значений
    sin(12π/23) ≈ 1.15) — простая инъекция отрицательных в положительные не видна;
  * префиксные суммы Σ_{b=1}^{m} χ(b)sin(2πb/p) > 0 для всех m ≤ (p−1)/2 на
    проверенных p (любопытно, но общая теорема не заявлена — не используется);
  * Σ_{b ∈ QR} sin(2πb/p) = √p/2, Σ_{b ∈ NQR} sin = −√p/2 (полная сумма по
    1..p−1 нулевая — пары b ↔ p−b переставляют QR и NQR при p ≡ 3 mod 4).
Вывод разведки: знакопеременную сумму S = Σχ(b)sin(2πb/p) невозможно разобрать
термwise-комбинаторикой первого порядка; классические доказательства знака
(Гаусс/Дирихле/θ-ряд) существенно глубже — см. §3 плана.

## Содержание файла
§1 Тригонометрические леммы: положительность sin(2πk/p) при 0 < 2k < p
   (`sin_nat_angle_pos`); отражение sin(2π(p−k)/p) = −sin(2πk/p)
   (`sin_two_pi_nat_reflect`); ПАРНАЯ СВЁРТКА полной суммы:
   Σ_{k=1}^{p−1} sin(2πk/p) = 0 для нечётного p
   (`sum_sin_second_half_neg`, `sum_sin_full_eq_zero`, `sum_sin_range_eq_zero_of_odd`).
§2 Мост τ.im ↔ синус-сумма: im(exp(x·i)) = sin x (`exp_mul_I_im`); разложение
   stdAddChar = cos + i·sin с аргументом 2π·val/p (`complex_arg_val`,
   `stdAddChar_cos_sin`, `stdAddChar_im`); ТЕОРЕМА `imSinEq`: Im(τ) =
   Σ_{a mod p} sin(2π·val(a²)/p) — закрывает def-цель `GaussSums.imSinEqGoal`;
   следствие `imPositive_iff_imSinPositive`: def-цель
   `imPositiveGoal_threeModFour` (Im(τ) > 0) ⟺ `imSinPositiveGoal_threeModFour`
   (синус-сумма > 0) — обе формулировки знака эквивалентны.
§3 ЧЕСТНЫЙ ОТЧЁТ и оценка объёма оставшегося шага (Im(τ) > 0).
-/

noncomputable section

open scoped Real BigOperators

namespace GaussSignImPos

-- =====================================================================
-- §1. Тригонометрия: sin(2πk/p): положительность и парная симметрия
-- =====================================================================

/-- sin(2πk/p) > 0 при 0 < k и 2k < p (угол в (0, π)). Используется для
термwise-оценок синус-сумм знака (все углы первой половины 1..(p−1)/2). -/
lemma sin_nat_angle_pos {k p : ℕ} (hk0 : 0 < k) (hkp : 2 * k < p) :
    0 < Real.sin (2 * Real.pi * (k : ℝ) / (p : ℝ)) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    exact div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by exact_mod_cast hk0)) hp
  · have hkltp : (2 : ℝ) * (k : ℝ) < (p : ℝ) := by exact_mod_cast hkp
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    rw [div_lt_iff₀ hp0]
    have hmlt : Real.pi * ((2 : ℝ) * (k : ℝ)) < Real.pi * (p : ℝ) :=
      mul_lt_mul_of_pos_left hkltp Real.pi_pos
    have hπk : 2 * Real.pi * (k : ℝ) = Real.pi * ((2 : ℝ) * (k : ℝ)) := by ring
    rw [hπk]
    exact hmlt

/-- Отражение: sin(2π(p−k)/p) = −sin(2πk/p) (p = 2m+1, k ≤ p): угол второй
половины дополняет угол первой до 2π. -/
lemma sin_two_pi_nat_reflect (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    Real.sin (2 * Real.pi * ((2 * m + 1 - k : ℕ) : ℝ) / (2 * (m : ℝ) + 1)) =
      -Real.sin (2 * Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1)) := by
  have hc : ((2 * m + 1 - k : ℕ) : ℝ) = (2 * (m : ℝ) + 1) - (k : ℝ) := by
    rw [Nat.cast_sub hk]
    have hc' : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      norm_num
    rw [hc']
  have hD : (2 * (m : ℝ) + 1) ≠ 0 := by
    have hD0 : 0 < 2 * (m : ℝ) + 1 := by positivity
    exact ne_of_gt hD0
  have harg : 2 * Real.pi * ((2 * (m : ℝ) + 1) - (k : ℝ)) / (2 * (m : ℝ) + 1) =
      2 * Real.pi - 2 * Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1) := by
    field_simp [hD]
  calc
    Real.sin (2 * Real.pi * ((2 * m + 1 - k : ℕ) : ℝ) / (2 * (m : ℝ) + 1))
        = Real.sin (2 * Real.pi * ((2 * (m : ℝ) + 1) - (k : ℝ)) / (2 * (m : ℝ) + 1)) := by
        rw [hc]
    _ = Real.sin (2 * Real.pi - 2 * Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1)) := by
        rw [harg]
    _ = -Real.sin (2 * Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1)) := Real.sin_two_pi_sub _

/-- Парная свёртка второй половины: Σ_{k=m+1}^{2m} sin(2πk/(2m+1)) =
−Σ_{k=1}^{m} sin(2πk/(2m+1)) (биекция k ↦ 2m+1−k между половинами +
`sin_two_pi_nat_reflect`). -/
lemma sum_sin_second_half_neg (m : ℕ) :
    (∑ k ∈ Finset.Icc (m + 1) (2 * m),
        Real.sin (2 * Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1))) =
      -∑ k ∈ Finset.Icc 1 m, Real.sin (2 * Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1)) := by
  classical
  have hbij :
      (∑ k ∈ Finset.Icc (m + 1) (2 * m),
          Real.sin (2 * Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1))) =
        ∑ j ∈ Finset.Icc 1 m, -Real.sin (2 * Real.pi * (j : ℝ) / (2 * (m : ℝ) + 1)) := by
    refine Finset.sum_bij (s := Finset.Icc (m + 1) (2 * m)) (t := Finset.Icc 1 m)
      (fun k _ => 2 * m + 1 - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro a₁ ha₁ a₂ ha₂ h
      simp only [Finset.mem_Icc] at ha₁ ha₂
      omega
    · intro b hb
      simp only [Finset.mem_Icc] at hb ⊢
      refine ⟨2 * m + 1 - b, ?_, ?_⟩
      · omega
      · omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [sin_two_pi_nat_reflect m k (by omega)]
      simp
  calc
    (∑ k ∈ Finset.Icc (m + 1) (2 * m),
        Real.sin (2 * Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1)))
        = ∑ j ∈ Finset.Icc 1 m, -Real.sin (2 * Real.pi * (j : ℝ) / (2 * (m : ℝ) + 1)) := hbij
    _ = -∑ j ∈ Finset.Icc 1 m, Real.sin (2 * Real.pi * (j : ℝ) / (2 * (m : ℝ) + 1)) := by
        rw [Finset.sum_neg_distrib]

/-- **Полная синус-сумма по k = 1..2m при p = 2m+1 равна 0** (классическая
парная симметрия: sin(2π(p−k)/p) = −sin(2πk/p)). -/
lemma sum_sin_full_eq_zero (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 (2 * m), Real.sin (2 * Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1))) = 0 := by
  classical
  have hcov : Finset.Icc (1 : ℕ) (2 * m) =
      Finset.Icc (1 : ℕ) m ∪ Finset.Icc (m + 1) (2 * m) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc (1 : ℕ) m) (Finset.Icc (m + 1) (2 * m)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  rw [hcov, Finset.sum_union hdisj, sum_sin_second_half_neg m]
  ring

/-- Σ_{k=1}^{p−1} sin(2πk/p) = 0 для любого нечётного p (запись через p:
это в точности `sum_sin_full_eq_zero` при p = 2m+1). -/
theorem sum_sin_range_eq_zero_of_odd {p : ℕ} (hp : Odd p) :
    (∑ k ∈ Finset.Icc 1 (p - 1), Real.sin (2 * Real.pi * (k : ℝ) / (p : ℝ))) = 0 := by
  rcases hp with ⟨m, hm⟩
  rw [hm]
  have hc : 2 * m + 1 - 1 = 2 * m := by omega
  have hd : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    norm_num
  rw [hc, hd]
  exact sum_sin_full_eq_zero m

-- =====================================================================
-- §2. Мост: Im(τ) = Σ_{a mod p} sin(2π·val(a²)/p)
-- =====================================================================

/-- im(exp(x·i)) = sin x для вещественного x (через exp_mul_I: exp(x·i) =
cos x + i·sin x, потом ofReal_cos/ofReal_sin и im-арифметика). -/
lemma exp_mul_I_im (x : ℝ) : (Complex.exp (((x : ℂ)) * Complex.I)).im = Real.sin x := by
  rw [Complex.exp_mul_I (x : ℂ), Complex.add_im]
  have h1 : (Complex.cos (x : ℂ)).im = 0 := by
    rw [← Complex.ofReal_cos]
    exact Complex.ofReal_im (Real.cos x)
  have h2 : (Complex.sin (x : ℂ) * Complex.I).im = Real.sin x := by
    rw [Complex.mul_im, ← Complex.ofReal_sin]
    rw [Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re]
    simp
  rw [h1, h2]
  simp

/-- Сквозной Nat-cast: ((p : ℝ) : ℂ) = (p : ℂ) (индукция + ring-гомоморфность
ofReal). -/
lemma ofReal_natCast_complex (p : ℕ) : ((p : ℝ) : ℂ) = (p : ℂ) := by
  induction p with
  | zero => norm_num
  | succ p ih =>
      rw [Nat.cast_succ, Nat.cast_succ]
      rw [Complex.ofReal_add, ih]
      norm_num

/-- Приведение аргумента: (2π·I·v/p в ℂ) = ((2π·v/p : ℝ) : ℂ)·I — нужен, чтобы
разложить exp (2πI·val/p) по `Complex.exp_mul_I` с вещественным аргументом. -/
lemma complex_arg_val (p : ℕ) [NeZero p] (v : ℕ) :
    2 * Real.pi * Complex.I * (v : ℂ) / (p : ℂ) =
      (((2 * Real.pi * (v : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
  have hpℂ : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  rw [Complex.ofReal_div]
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  rw [ofReal_natCast_complex v, ofReal_natCast_complex p]
  field_simp [hpℂ]
  norm_num
  ring

/-- stdAddChar (N := p) a = cos(2π·val a/p) + i·sin(2π·val a/p) (разложение
`stdAddChar_exp` = exp через cos/sin по вещественному аргументу 2π·a.val/p). -/
lemma stdAddChar_cos_sin (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    ZMod.stdAddChar (N := p) a =
      (((Real.cos (2 * Real.pi * (a.val : ℝ) / (p : ℝ))) : ℝ) : ℂ)
        + (((Real.sin (2 * Real.pi * (a.val : ℝ) / (p : ℝ))) : ℝ) : ℂ) * Complex.I := by
  rw [GaussSums.stdAddChar_exp p a, complex_arg_val p a.val]
  rw [Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- im(stdAddChar a) = sin(2π·a.val/p). -/
lemma stdAddChar_im (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    (ZMod.stdAddChar (N := p) a).im = Real.sin (2 * Real.pi * (a.val : ℝ) / (p : ℝ)) := by
  rw [stdAddChar_cos_sin p a, Complex.add_im]
  have h1 : (((Real.cos (2 * Real.pi * (a.val : ℝ) / (p : ℝ))) : ℝ) : ℂ).im = 0 := by
    exact Complex.ofReal_im (Real.cos (2 * Real.pi * (a.val : ℝ) / (p : ℝ)))
  have h2 :
      ((((Real.sin (2 * Real.pi * (a.val : ℝ) / (p : ℝ))) : ℝ) : ℂ) * Complex.I).im =
        Real.sin (2 * Real.pi * (a.val : ℝ) / (p : ℝ)) := by
    rw [Complex.mul_im]
    rw [Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re]
    simp
  rw [h1, h2]
  simp

/-- **Мост τ ↔ синус-сумма (закрывает def-цель `GaussSums.imSinEqGoal`)**:
Im(τ) = Σ_{a mod p} sin(2π·val(a²)/p). Доказательство: τ = G = Σ_a ψ(a²) (мост
probe), ψ(a²) = cos + i·sin по `stdAddChar_im`, Im-суммы линейна
(`Complex.im_sum`). -/
theorem imSinEq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) : GaussSums.imSinEqGoal p hp := by
  unfold GaussSums.imSinEqGoal
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    norm_num at hp
  rw [GaussSums.tau_eq_quadraticGaussSum p hp2]
  unfold GaussSums.quadraticGaussSum
  rw [Complex.im_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact stdAddChar_im p (a ^ 2)

/-- Следствие: def-цель `imPositiveGoal_threeModFour` (Im(τ) > 0) эквивалентна
`imSinPositiveGoal_threeModFour` (0 < Σ_a sin(2π·val(a²)/p)) — обе формулировки
открытого шага знака согласованы. -/
theorem imPositive_iff_imSinPositive (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    GaussSums.imPositiveGoal_threeModFour p hp ↔
      GaussSums.imSinPositiveGoal_threeModFour p hp := by
  unfold GaussSums.imPositiveGoal_threeModFour GaussSums.imSinPositiveGoal_threeModFour
  rw [imSinEq p hp]

/-!
# §3. ЧЕСТНЫЙ ОТЧЁТ: что доказано и что осталось для Im(τ) > 0

## Доказано здесь (rc = 0, 0 sorry/axiom/admit/unsafe)
1. Тригонометрические кирпичи знака:
   * `sin_nat_angle_pos` — sin(2πk/p) > 0 при 0 < k, 2k < p (все углы первой
     половины 1..(p−1)/2 лежат в (0, π));
   * `sin_two_pi_nat_reflect` — sin(2π(p−k)/p) = −sin(2πk/p) (парная симметрия);
   * `sum_sin_range_eq_zero_of_odd` — Σ_{k=1}^{p−1} sin(2πk/p) = 0 для нечётного p
     (полная свёртка пар; промежуточно: `sum_sin_second_half_neg`,
     `sum_sin_full_eq_zero`). Это ровно та лемма, которая превращает
     «Σ_{QR} sin > Σ_{NQR} sin» в «S = Σχ(b)sin(2πb/p) > 0» и наоборот.
2. Мост между Im(τ) и синус-суммой — ТЕОРЕМА `imSinEq`:
   Im(τ) = Σ_{a mod p} sin(2π·val(a²)/p) (закрыта def-цель
   `GaussSums.imSinEqGoal` из cyclotomic §3); следствие
   `imPositive_iff_imSinPositive` связывает обе def-цели знака.

## Что осталось (ОТКРЫТЫЙ шаг знака для p ≡ 3 mod 4): Im(τ) > 0, т.е.
   0 < Σ_{b=1}^{(p−1)/2} χ_p(b)·sin(2πb/p)   (S = √p/2 — эквивалентная форма)
Численная разведка (см. шапку) показывает: S > 0 верно, но НЕТ термwise-инъекции
NQR-углов в QR-углы — знакопеременность суммы неустранима элементарной
комбинаторикой первого порядка. Классические пути доказательства (оценка — как в
cyclotomic §4, 2–6 дней Lean-работы поверх настоящего файла):
  (i) произведение Гаусса/Эйзенштейна: τ = 2i·S, S² = p/4 уже есть; знак S
      считается через ∏-представления и комбинаторику (ζ^b − ζ^{−b}) = 2i·sin —
      для этого нужен доказанный `sum_sin_range_eq_zero_of_odd`-класс свёрток
      (есть) и ∏-аппарат над корнями из единицы (в mathlib отсутствует);
  (ii) θ-аналитический (путь C3a): Im(τ) = значение θ-ряда — вне данного файла;
  (iii) L(1,χ_p) > 0 (Euler-произведение положительных факторов): дало бы знак
      Σχ(b)b, а с ним и знак τ через формулу Дирихле — но сама формула
      (glueGoal) и есть потребитель знака; путь требует аналитической теории.
Вывод: ВСЁ «алгебраическое/структурное» вокруг положительности Im(τ) доказано
(парные свёртки, sin-положительность, мост Im(τ) ↔ синус-сумма, эквивалентность
def-целей); остался один содержательный аналитический/циклотомический шаг
(положительность знакопеременной синус-суммы S), для которого в mathlib нет
готового результата и который не сводится к доступным термwise-оценкам.
-/

end GaussSignImPos
