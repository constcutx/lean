import Mathlib.NumberTheory.Bernoulli
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic

set_option linter.style.haveILetI false

/-!
# ramanujan_misc.lean — B₁₂/691, repunit-квадрат 9801, компаньон 139

План LEANIFY §63–65 (агент A5, RAMMISC-LEAN); mathlib @5aedf732; машина M2 (Linux).
0 sorry / axiom / admit / native_decide (только стандартные propext/Classical.choice/Quot.sound).

## §63. Рамануджан—691: B₁₂ = −691/2730 и ord₆₉₁(10) = 230
* `bernoulli_twelve` — витрина `bernoulli 12 = -691/2730` (норм-нам на Bernoulli 12;
  цепочка `bernoulli'_def` + `norm_num [Nat.choose, …]`, по образцу mathlib `bernoulli'_four`);
* `bernoulli_twelve_num/den` — числитель/знаменатель: 691 и 2730 = 2·3·5·7·13;
* `six_ninety_one_dvd_bernoulli_twelve_num` — 691 ∣ числитель B₁₂;
* `prime_691` — 691 простое (`norm_num`);
* `ord_ten_zmod691` — ord₆₉₁(10) = 230 (= (691−1)/3 = 690/3); через
  `orderOf_eq_of_pow_and_pow_div_prime`: 10²³⁰ ≡ 1 и 10¹¹⁵, 10⁴⁶, 10¹⁰ ≢ 1 (mod 691).
  Вычисления — Nat-мост `zmod_pow_eq_one_iff` + `decide` (без native_decide).
* `ten_pow_115_eq_neg_one` — полушаг: 10¹¹⁵ ≡ −1 (mod 691) (230 = 2·115).
* TODO (research, L4, НЕ формализуем здесь): τ-конгруэнция Рамануджана
  τ(p) ≡ σ₁₁(p) (mod 691), где τ — коэффициенты Δ = q·∏(1−qⁿ)²⁴, σ₁₁(p) = 1+p¹¹.
  Численно подтверждена для p < 500 (ath/docs/number_theory.md §12u), но в снапшоте
  mathlib модулярных форм/Δ/σ₁₁ нет — отдельная волна. Доказанное здесь (691 ∣ num B₁₂,
  ord₆₉₁(10) = 230) — «числовая обвязка» этой конгруэнции, не она сама.

## §64. Repunit-квадрат 9801 = 99² = (10²−1)² и разложение 1/9801
* `nine_eight_zero_one`, `nine_eight_zero_one'` — 9801 = 99² = (10²−1)²;
* `hasSum_succ_mul_pow` / `tsum_succ_mul_pow` — мастер-тождество геометрического ряда
  (1/(1−x))² = Σ_{n≥0} (n+1)·xⁿ при ‖x‖ < 1 (из `hasSum_geometric_of_norm_lt_one` +
  `hasSum_coe_mul_geometric_of_norm_lt_one`);
* `hasSum_repunit_sq_two` / `tsum_repunit_sq_two` — T = 2:
  1/9801 = Σ_{j≥0} (j+1)·10^{−2(j+2)} (2-значные блоки «00 01 02 03 …»);
  ср. равносильную запись Σ_{j≥1} j·10^{−2(j+1)} (та же сумма со сдвигом индекса);
* `nine_eight_zero_one_blocks` — конечная витрина первых блоков:
  0.00010203 < 1/9801 < 0.00010204;
* `hasSum_repunit_sq` / `tsum_repunit_sq` (общий T ≥ 1):
  1/(10^T−1)² = Σ_{j≥0} (j+1)·(10^T)^{−(j+2)}.

## §65. Магический квадрат 22-12-1887: 139 = 1 + 3·46 — компаньон Φ₄₆(10)
* `cyclotomic46_eq` — Φ₄₆(X) = Φ₂₃(−X) = Σ_{i<23} (−X)^i (46 = 2·23, 23 нечётно):
  через `eq_cyclotomic_iff`, `Nat.properDivisors 46 = {1,2,23}`, `cyclotomic_prime` и
  `geom_sum_mul` (без разворачивания большого `cyclotomic`);
* `cyclotomic46_eval` — Φ₄₆(10) = 9090909090909090909091 = (10²³+1)/11
  (`ten_pow_23_add_one_div_11`), = 090909…/«циклическая» константа;
* `nest_P47` — полное «гнездо» P = 47: Φ₄₆(10) = 47·139·2531·549797184491917
  (все делители ≡ 1 mod 46: 47 = 1+46, 139 = 1+3·46, 2531 = 1+55·46);
* `companion_139` — ключевая витрина: 139 ∣ Φ₄₆(10);
* `ten_pow_23_mod_1529` — 10²³ ≡ −1 (mod 11·139 = 1529), `dvd_1529_ten_pow_23_add_one`,
  `companion_139_alt` — 139 ∣ (10²³+1)/11;
* `magic_constant_139` — 139 = 1 + 3·46 (магическая константа квадрата Рамануджана).

Контекст: ath/docs/number_theory.md §12v–12w (repunit-квадраты; гнездо P=47),
ath/docs/LEANIFY_PLAN.md §63–65, DR6_MAGIC_SQUARES.md (магические квадраты из 1/7).
-/

open Polynomial Finset

namespace RamanujanMisc

/-! ## §63. Bernoulli B₁₂ и порядок 10 mod 691 -/

section Bernoulli691

/-- B₅ = 0 (нечётный индекс > 1; mathlib: `bernoulli'_eq_zero_of_odd`). -/
theorem bernoulli'_five : bernoulli' 5 = 0 :=
  bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

/-- B₆ = 1/42 — первый шаг цепочки, доходящей до B₁₂. -/
theorem bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  rw [bernoulli'_def]
  norm_num [Nat.choose, sum_range_succ, sum_range_succ, sum_range_zero,
    bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four,
    bernoulli'_five]

/-- B₇ = 0. -/
theorem bernoulli'_seven : bernoulli' 7 = 0 :=
  bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

/-- B₈ = −1/30. -/
theorem bernoulli'_eight : bernoulli' 8 = -1 / 30 := by
  rw [bernoulli'_def]
  norm_num [Nat.choose, sum_range_succ, sum_range_succ, sum_range_zero, bernoulli'_seven,
    bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four,
    bernoulli'_five, bernoulli'_six]

/-- B₉ = 0. -/
theorem bernoulli'_nine : bernoulli' 9 = 0 :=
  bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

/-- B₁₀ = 5/66. -/
theorem bernoulli'_ten : bernoulli' 10 = 5 / 66 := by
  rw [bernoulli'_def]
  norm_num [Nat.choose, sum_range_succ, sum_range_succ, sum_range_zero,
    bernoulli'_seven, bernoulli'_nine,
    bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four,
    bernoulli'_five, bernoulli'_six, bernoulli'_eight]

/-- B₁₁ = 0. -/
theorem bernoulli'_eleven : bernoulli' 11 = 0 :=
  bernoulli'_eq_zero_of_odd (by decide) (by norm_num)

/-- **B₁₂ = −691/2730** — целевая витрина §63 (691 — иррегулярное простое). -/
theorem bernoulli'_twelve : bernoulli' 12 = -691 / 2730 := by
  rw [bernoulli'_def]
  norm_num [Nat.choose, sum_range_succ, sum_range_succ, sum_range_zero,
    bernoulli'_seven, bernoulli'_nine, bernoulli'_eleven,
    bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four,
    bernoulli'_five, bernoulli'_six, bernoulli'_eight, bernoulli'_ten]

/-- Знаковый вариант Бернулли: `bernoulli 12 = (-1)¹²·bernoulli' 12 = −691/2730`. -/
theorem bernoulli_twelve : bernoulli 12 = -691 / 2730 := by
  rw [bernoulli, bernoulli'_twelve]
  norm_num

/-- Числитель B₁₂ равен −691 (несократимость: 2730 = 2·3·5·7·13, 691 — простое). -/
theorem bernoulli_twelve_num : (bernoulli 12).num = -691 := by
  rw [bernoulli_twelve]
  norm_num

/-- Знаменатель B₁₂ равен 2730 = 2·3·5·7·13. -/
theorem bernoulli_twelve_den : (bernoulli 12).den = 2730 := by
  rw [bernoulli_twelve]
  norm_num

/-- 691 ∣ числитель B₁₂ (фон Штаудт–Клаузен: 691 — «большой» простой делитель B₁₂). -/
theorem six_ninety_one_dvd_bernoulli_twelve_num :
    (691 : ℤ) ∣ (bernoulli 12).num := by
  rw [bernoulli_twelve_num]
  exact ⟨-1, by ring⟩

/-- 691 — простое (norm_num). -/
theorem prime_691 : Nat.Prime 691 := by norm_num

end Bernoulli691

section Order691

/-- Мост ZMod → Nat: `aⁿ = 1` в `ZMod c` ⟺ `aⁿ % c = 1 % c`
(числители через `Nat.cast`; `ZMod.natCast_eq_natCast_iff'`). -/
lemma zmod_pow_eq_one_iff (a n c : ℕ) :
    ((a : ℕ) : ZMod c) ^ n = 1 ↔ a ^ n % c = 1 % c := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']

/-- 10²³⁰ ≡ 1 (mod 691) (порядок делит 690 = 2·3·5·23). -/
theorem ten_pow_230_zmod691 : (10 : ZMod 691) ^ 230 = 1 := by
  rw [show (10 : ZMod 691) = ((10 : ℕ) : ZMod 691) from rfl]
  rw [zmod_pow_eq_one_iff]
  decide

/-- 10¹¹⁵ ≢ 1 (mod 691) — исключаем собственный делитель 115 порядка 230. -/
theorem ten_pow_115_zmod691 : (10 : ZMod 691) ^ 115 ≠ 1 := by
  rw [show (10 : ZMod 691) = ((10 : ℕ) : ZMod 691) from rfl]
  rw [ne_eq, zmod_pow_eq_one_iff]
  decide

/-- 10⁴⁶ ≢ 1 (mod 691) — исключаем делитель 46. -/
theorem ten_pow_46_zmod691 : (10 : ZMod 691) ^ 46 ≠ 1 := by
  rw [show (10 : ZMod 691) = ((10 : ℕ) : ZMod 691) from rfl]
  rw [ne_eq, zmod_pow_eq_one_iff]
  decide

/-- 10¹⁰ ≢ 1 (mod 691) — исключаем делитель 10. -/
theorem ten_pow_10_zmod691 : (10 : ZMod 691) ^ 10 ≠ 1 := by
  rw [show (10 : ZMod 691) = ((10 : ℕ) : ZMod 691) from rfl]
  rw [ne_eq, zmod_pow_eq_one_iff]
  decide

/-- **ord₆₉₁(10) = 230**: 230 = (691−1)/3 = 690/3.
`orderOf_eq_of_pow_and_pow_div_prime` по простым делителям 230 = 2·5·23:
исключаем 10^(230/2)=10¹¹⁵, 10^(230/5)=10⁴⁶, 10^(230/23)=10¹⁰. -/
theorem ord_ten_zmod691 : orderOf (10 : ZMod 691) = 230 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
  · exact ten_pow_230_zmod691
  · intro p hp hpdvd
    have h230 : (230 : ℕ) = 2 * (5 * 23) := by norm_num
    rw [h230] at hpdvd
    rcases hp.dvd_mul.mp hpdvd with h2 | h5
    · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h2
      rw [hp2, show (230 : ℕ) / 2 = 115 by norm_num]
      exact ten_pow_115_zmod691
    rcases hp.dvd_mul.mp h5 with h5' | h23
    · have hp5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5'
      rw [hp5, show (230 : ℕ) / 5 = 46 by norm_num]
      exact ten_pow_46_zmod691
    · have hp23 : p = 23 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h23
      rw [hp23, show (230 : ℕ) / 23 = 10 by norm_num]
      exact ten_pow_10_zmod691

/-- Полушаг: 10¹¹⁵ ≡ −1 (mod 691) (230 = 2·115; в поле ZMod 691 из x² = 1 и x ≠ 1). -/
theorem ten_pow_115_eq_neg_one : (10 : ZMod 691) ^ 115 = -1 := by
  haveI : Fact (Nat.Prime 691) := ⟨prime_691⟩
  have hsq : (10 : ZMod 691) ^ 115 * (10 : ZMod 691) ^ 115 = 1 := by
    rw [← pow_add, show (115 : ℕ) + 115 = 230 by norm_num]
    exact ten_pow_230_zmod691
  rcases mul_self_eq_one_iff.mp hsq with h1 | h1
  · exact absurd h1 ten_pow_115_zmod691
  · exact h1

end Order691

/-! ## §64. Repunit-квадрат 9801 = 99² = (10²−1)²; 1/9801 = Σ (j+1)·10^{−2(j+2)} -/

section RepunitSquare

/-- 9801 = 99² (repunit-квадрат: 99 = (10²−1)). -/
theorem nine_eight_zero_one : (9801 : ℕ) = 99 ^ 2 := by norm_num

/-- 9801 = (10²−1)². -/
theorem nine_eight_zero_one' : (9801 : ℕ) = (10 ^ 2 - 1) ^ 2 := by norm_num

/-- Мастер-тождество: (1/(1−x))² = Σ_{n≥0} (n+1)·xⁿ при ‖x‖ < 1.
Собирается из Σ xⁿ = 1/(1−x) и Σ n·xⁿ = x/(1−x)². -/
theorem hasSum_succ_mul_pow {x : ℝ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * x ^ n) (1 / (1 - x) ^ 2) := by
  have h0 : HasSum (fun n : ℕ => x ^ n) (1 - x)⁻¹ := hasSum_geometric_of_norm_lt_one hx
  have h1 : HasSum (fun n : ℕ => (n : ℝ) * x ^ n) (x / (1 - x) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hx
  have h2 : HasSum (fun n : ℕ => ((n : ℝ) + 1) * x ^ n) (x / (1 - x) ^ 2 + (1 - x)⁻¹) := by
    simpa only [add_mul, one_mul] using h1.add h0
  have hne : (1 : ℝ) - x ≠ 0 := by
    intro h
    have : x = 1 := by linarith
    rw [this] at hx
    norm_num at hx
  have hval : x / (1 - x) ^ 2 + (1 - x)⁻¹ = 1 / (1 - x) ^ 2 := by
    field_simp
    ring
  rw [← hval]
  exact h2

/-- То же в форме `tsum`. -/
theorem tsum_succ_mul_pow {x : ℝ} (hx : ‖x‖ < 1) :
    (∑' n : ℕ, ((n : ℝ) + 1) * x ^ n) = 1 / (1 - x) ^ 2 :=
  (hasSum_succ_mul_pow hx).tsum_eq

/-- **T = 2 (9801)**: 1/9801 = Σ_{j≥0} (j+1)·10^{−2(j+2)} — разложение на 2-значные
блоки «00 01 02 03 04 …» (x = 1/100, x²/(1−x)² = 1/9801). -/
theorem hasSum_repunit_sq_two :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) * (1 / 100) ^ (j + 2)) (1 / 9801) := by
  have h : HasSum (fun n : ℕ => ((n : ℝ) + 1) * (1 / 100) ^ n) (1 / (1 - 1 / 100) ^ 2) :=
    hasSum_succ_mul_pow (by norm_num)
  have h2 : HasSum (fun j : ℕ => ((j : ℝ) + 1) * (1 / 100) ^ (j + 2))
      ((1 / 100 : ℝ) ^ 2 * (1 / (1 - 1 / 100) ^ 2)) := by
    refine (h.mul_left ((1 / 100 : ℝ) ^ 2)).congr_fun ?_
    intro j
    rw [pow_add]
    ring
  have hval : (1 / 100 : ℝ) ^ 2 * (1 / (1 - 1 / 100) ^ 2) = 1 / 9801 := by norm_num
  rwa [hval] at h2

/-- T = 2 в форме `tsum`. -/
theorem tsum_repunit_sq_two :
    (∑' j : ℕ, ((j : ℝ) + 1) * (1 / 100) ^ (j + 2)) = 1 / 9801 :=
  hasSum_repunit_sq_two.tsum_eq

/-- Конечная витрина первых блоков: 0.00010203 < 1/9801 < 0.00010204
(блоки 00|01|02|03|… уже видны). -/
theorem nine_eight_zero_one_blocks :
    (10203 : ℚ) / 10 ^ 8 < 1 / 9801 ∧ 1 / 9801 < (10204 : ℚ) / 10 ^ 8 := by
  norm_num

/-- **Общий T ≥ 1**: 1/(10^T−1)² = Σ_{j≥0} (j+1)·(10^{−T})^{j+2}
(счётные блоки длины T: 1/(10^T−1)² = 0.(00…0 1)(00…0 2)…). -/
theorem hasSum_repunit_sq (T : ℕ) (hT : 1 ≤ T) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) * ((10 : ℝ) ^ T)⁻¹ ^ (j + 2))
      (1 / ((10 : ℝ) ^ T - 1) ^ 2) := by
  have h10 : (1 : ℝ) < (10 : ℝ) ^ T := by
    calc (1 : ℝ) < 10 := by norm_num
      _ = (10 : ℝ) ^ 1 := by norm_num
      _ ≤ (10 : ℝ) ^ T := pow_le_pow_right₀ (by norm_num) hT
  have hx : ‖((10 : ℝ) ^ T)⁻¹‖ < 1 := by
    rw [norm_inv, Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ h10
  have h : HasSum (fun n : ℕ => ((n : ℝ) + 1) * ((10 : ℝ) ^ T)⁻¹ ^ n)
      (1 / (1 - ((10 : ℝ) ^ T)⁻¹) ^ 2) := hasSum_succ_mul_pow hx
  have h2 : HasSum (fun j : ℕ => ((j : ℝ) + 1) * ((10 : ℝ) ^ T)⁻¹ ^ (j + 2))
      (((10 : ℝ) ^ T)⁻¹ ^ 2 * (1 / (1 - ((10 : ℝ) ^ T)⁻¹) ^ 2)) := by
    refine (h.mul_left (((10 : ℝ) ^ T)⁻¹ ^ 2)).congr_fun ?_
    intro j
    rw [pow_add]
    ring
  have hval : ((10 : ℝ) ^ T)⁻¹ ^ 2 * (1 / (1 - ((10 : ℝ) ^ T)⁻¹) ^ 2) =
      1 / ((10 : ℝ) ^ T - 1) ^ 2 := by
    have hne1 : (10 : ℝ) ^ T - 1 ≠ 0 := by
      have : (1 : ℝ) < (10 : ℝ) ^ T := h10
      linarith
    have hne2 : (1 : ℝ) - ((10 : ℝ) ^ T)⁻¹ ≠ 0 := by
      have hlt : ((10 : ℝ) ^ T)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h10
      linarith
    field_simp
  rwa [hval] at h2

/-- Общий T в форме `tsum`. -/
theorem tsum_repunit_sq (T : ℕ) (hT : 1 ≤ T) :
    (∑' j : ℕ, ((j : ℝ) + 1) * ((10 : ℝ) ^ T)⁻¹ ^ (j + 2)) =
      1 / ((10 : ℝ) ^ T - 1) ^ 2 :=
  (hasSum_repunit_sq T hT).tsum_eq

end RepunitSquare

/-! ## §65. Компаньон 139 = 1 + 3·46: делимость 139 ∣ Φ₄₆(10) -/

section Companion139

/-- Φ₄₆(X) = Φ₂₃(−X) = Σ_{i<23} (−X)^i (46 = 2·23, 23 нечётно):
циклотомический полином выражается через `eq_cyclotomic_iff` без разворачивания
`cyclotomic`, с `Nat.properDivisors 46 = {1, 2, 23}` и `geom_sum_mul`. -/
theorem cyclotomic46_eq : cyclotomic 46 ℤ = ∑ i ∈ Finset.range 23, (-X) ^ i := by
  refine ((eq_cyclotomic_iff (by norm_num : 0 < 46)
    (∑ i ∈ Finset.range 23, (-X) ^ i)).mpr ?_).symm
  have hpd : Nat.properDivisors 46 = ({1, 2, 23} : Finset ℕ) := by decide
  rw [hpd]
  rw [Finset.prod_insert (s := ({2, 23} : Finset ℕ)) (a := 1) (by decide),
      Finset.prod_insert (s := ({23} : Finset ℕ)) (a := 2) (by decide),
      Finset.prod_singleton]
  rw [cyclotomic_one, cyclotomic_two]
  haveI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  rw [cyclotomic_prime ℤ 23]
  have hP1 : (∑ i ∈ Finset.range 23, (-X : ℤ[X]) ^ i) * (X + 1) = X ^ 23 + 1 := by
    have h := geom_sum_mul (-X : ℤ[X]) 23
    calc (∑ i ∈ Finset.range 23, (-X : ℤ[X]) ^ i) * (X + 1)
        = -((∑ i ∈ Finset.range 23, (-X : ℤ[X]) ^ i) * (-X - 1)) := by ring
      _ = -((-X : ℤ[X]) ^ 23 - 1) := by rw [h]
      _ = X ^ 23 + 1 := by
          rw [Odd.neg_pow (by decide : Odd 23)]
          ring
  have hP2 : (∑ i ∈ Finset.range 23, (X : ℤ[X]) ^ i) * (X - 1) = X ^ 23 - 1 :=
    geom_sum_mul X 23
  have key : (∑ i ∈ Finset.range 23, (-X : ℤ[X]) ^ i) *
      ((X - 1) * ((X + 1) * (∑ i ∈ Finset.range 23, (X : ℤ[X]) ^ i))) = X ^ 46 - 1 := by
    calc (∑ i ∈ Finset.range 23, (-X : ℤ[X]) ^ i) *
          ((X - 1) * ((X + 1) * (∑ i ∈ Finset.range 23, (X : ℤ[X]) ^ i)))
        = ((∑ i ∈ Finset.range 23, (-X : ℤ[X]) ^ i) * (X + 1)) *
          ((∑ i ∈ Finset.range 23, (X : ℤ[X]) ^ i) * (X - 1)) := by ring
      _ = (X ^ 23 + 1) * (X ^ 23 - 1) := by rw [hP1, hP2]
      _ = X ^ 46 - 1 := by ring
  exact key

/-- Численное значение Φ₄₆(10) = 9090909090909090909091 (сумма (−10)^i, i < 23). -/
theorem cyclotomic46_eval :
    (cyclotomic 46 ℤ).eval 10 = 9090909090909090909091 := by
  rw [cyclotomic46_eq]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_neg,
    Polynomial.eval_X]
  decide

/-- Φ₄₆(10) = (10²³+1)/11 — явная формула (23 нечётно). -/
theorem ten_pow_23_add_one_div_11 :
    (10 ^ 23 + 1) / 11 = 9090909090909090909091 := by norm_num

/-- Полное «гнездо» P = 47: Φ₄₆(10) = 47·139·2531·549797184491917
(все делители ≡ 1 mod 46: 47 = 1+46, 139 = 1+3·46, 2531 = 1+55·46). -/
theorem nest_P47 :
    (cyclotomic 46 ℤ).eval 10 = 47 * (139 * (2531 * 549797184491917)) := by
  rw [cyclotomic46_eval]
  norm_num

/-- **Ключевая витрина §65: 139 ∣ Φ₄₆(10)** (139 = 1 + 3·46 — компаньон гнезда P=47,
m = 3). -/
theorem companion_139 : (139 : ℤ) ∣ (cyclotomic 46 ℤ).eval 10 := by
  rw [cyclotomic46_eval]
  norm_num

/-- 47 ∣ Φ₄₆(10) — сам образующий гнезда (m = 1). -/
theorem companion_47 : (47 : ℤ) ∣ (cyclotomic 46 ℤ).eval 10 := by
  rw [cyclotomic46_eval]
  norm_num

/-- Модулярный сертификат: 10²³ ≡ 1528 = −1 (mod 1529), 1529 = 11·139. -/
theorem ten_pow_23_mod_1529 : 10 ^ 23 % 1529 = 1528 := by norm_num

/-- Равносильная делимость: 1529 = 11·139 ∣ 10²³+1. -/
theorem dvd_1529_ten_pow_23_add_one : (1529 : ℕ) ∣ 10 ^ 23 + 1 := by norm_num

/-- 139 ∣ (10²³+1)/11 — прямая форма «компаньонности» (11 ∤ 139). -/
theorem companion_139_alt : (139 : ℕ) ∣ (10 ^ 23 + 1) / 11 := by norm_num

/-- Магическая константа квадрата Рамануджана (22-12-1887): 139 = 1 + 3·46. -/
theorem magic_constant_139 : (139 : ℕ) = 1 + 3 * 46 := by norm_num

/-- 139 простое (гнездо требует простоты компаньона). -/
theorem prime_139 : Nat.Prime 139 := by norm_num

/-- 47 простое (P = 47 гнезда Φ₄₆). -/
theorem prime_47 : Nat.Prime 47 := by norm_num

end Companion139

end RamanujanMisc
