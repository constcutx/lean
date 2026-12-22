import witness_p7

/-!
# rnagell_lean.lean — Теорема Рамануджана–Нагеля: x² + 7 = 2ⁿ (namespace Rnagell)

Формулировка (классическая; реестр ath/docs/theorems.md, раздел IXb «Теорема R
(Рамануджана–Нагеля)», раздел XI — «НЕ формализованы: … Рамануджана–Нагеля (R)»):

> **Рамануджан–Нагель.** Пусть n ≥ 3. Уравнение x² + 7 = 2ⁿ имеет ровно решения
> (n, x) = (3, ±1), (4, ±3), (5, ±5), (7, ±11), (15, ±181).

ЦЕЛЕВАЯ ТЕОРЕМА (не доказана в этом файле — рекон; формулировка фиксируется здесь):

```
theorem rnagell_classification (n x : ℕ) (hn : 3 ≤ n) (h : x ^ 2 + 7 = 2 ^ n) :
    (n = 3 ∧ x = 1) ∨ (n = 4 ∧ x = 3) ∨ (n = 5 ∧ x = 5) ∨
      (n = 7 ∧ x = 11) ∨ (n = 15 ∧ x = 181) := by ...
```

Статус этого файла (рекон-кирпичи, все rc=0, 0 sorry):
  • (а)  x нечётно при n ≥ 3          — `rn_x_odd`         ✅ доказано
  • (б)  x² = 2ⁿ − 7                  — `rn_x2_sub`        ✅ доказано
  • (в)  β(x)·σ(β(x)) = x² + 7 в K7,
         β(x) = x + √−7 = (x−1) + 2ω  — `beta_mul_sigma`   ✅ доказано
  •      мост: β(x)·σ(β(x)) = 2ⁿ в K7 — `beta_mul_sigma_two_pow` ✅
  •      N(α) = 2^{n−2}, α = β/2      — `alpha_mul_sigma`  ✅ доказано
  •      (x+√−7)/2 ∈ 𝓞 K7 для нечётного x (θ = k + ω, x = 2k+1)
                                      — `alpha_int`, `beta_two_mul_alpha_int`,
                                        `alpha_integral_of_odd` ✅
  •      обратное направление: перечисленные пары — решения (`rn_solution_*`) ✅
  •      прямое направление (классификация) — НЕ доказано: требуется идеальная
         теория (см. ПЛАН ниже).
  •      шаг 4, фундамент Люка (раздел в конце файла): последовательности
         `lucas_s`, `lucas_t` (рекуррентности s_{k+2} = s_{k+1} − 2·s_k),
         связь со степенями ω: `lucas_s_eq_trace` (s_k = ω^k + σ(ω)^k),
         `lucas_t_eq_sub` (t_k·√−7 = ω^k − σ(ω)^k), разложение
         `two_mul_omega_pow` (2ω^k = s_k + t_k√−7), значения s_0..s_13, t_0..t_13,
         `lucas_s_sq` (s_k² = s_{2k} + 2^{k+1}), `delta_sq` ((2ω−1)² = −7) ✅
  •      шаг 4, формулировки-цели (НЕ доказаны): `rn_lucas_reduction`
         (x = ±s_{n−2}), `rn_lucas_reduction_sq` (x² = s_{n−2}² — доказано из
         редукции), `rn_lucas_solve` (s_{2k} = 2^{k+1} − 7 ⟹ k ∈ {1,2,3,5,13});
         обратная сторона: `lucas_solution_of_list` (k из списка ⟹ s_k²+7=2^{k+2}) ✅
  •      шаг 4, доп. факты о s_k (раздел в конце файла, «rn_lucas_solve:
         наблюдение»): нечётность s_k при k ≥ 1 (`lucas_s_odd`); s_k² ≡ 1 (mod 8)
         при k ≥ 1 (`lucas_s_sq_mod_eight`); mod 8-структура индексов:
         s_{2m+4} ≡ 1 и s_{2m+5} ≡ 3 (mod 8) (`lucas_s_mod8_chain`), ⟹
         s_{2k} ≡ 1 (mod 8) при k ≥ 2 (`lucas_s_even_index_mod_eight`),
         s_{2k+1} ≡ 3 (mod 8) при k ≥ 1 (`lucas_s_odd_index_mod_eight`); мост:
         `lucas_solve_eq_rn` (условие суб-теоремы ⟺ Р-Н: x = s_k, n = k+2),
         `rn_lucas_solve_of_classification` ✅

## ПЛАН классического доказательства (через K7 = ℚ(√−7), машинерия WitnessP7)

K7 = ℚ[X]/(X²−X+2), ω = (1+√−7)/2, ω² = ω−2, σ(ω) = 1−ω, ω·σ(ω) = 2;
𝓞 K7 = ℤ[ω] (witness_p7: `WitnessP7.integral_basis`), classNumber K7 = 1
(witness_p7: `WitnessP7.witness7_classNumber_one`), 𝓞 K7 — PID.

Шаг 1 (сделан, (а)): n ≥ 3 ⟹ 2ⁿ чётно, x² + 7 = 2ⁿ ⟹ x² нечётно ⟹ x нечётно.
Шаг 2 (сделан, (в)): β(x) := x + √−7 = (x−1) + 2ω ∈ 𝓞; β·σ(β) = x²+7 = 2ⁿ.
Шаг 3 (кирпичи готовы): α(x) := β(x)/2 = (x+√−7)/2 = (x−1)/2 + ω ∈ 𝓞 (x нечётно);
α·σ(α) = 2^{n−2}.
Шаг 4 (частично: фундамент Люка готов ниже; идеальная теория НЕ формализована):
  — в 𝓞: (2) = (ω)·(σ(ω)) = (ω)(1−ω), оба простые идеала нормы 2, НЕ ассоциированы
    (ω = ε·σ(ω) невозможно: единицы 𝓞 K7 = {±1}, а ω ≠ ±σ(ω));
  — (α) и (σ(α)) взаимно просты: общий простой делитель делил бы α − σ(α) = √−7
    (идеал нормы 7) и имел бы норму-степень 2 (из N(α) = 2^{n−2}) — противоречие;
  — (α)·(σ(α)) = (2)^{n−2} = (ω)^{n−2}(σ(ω))^{n−2}, взаимная простота ⟹
    (α) = (ω)^{n−2} или (σ(ω))^{n−2} (случаи симметричны, x ↦ −x);
  — classNumber K7 = 1 ⟹ α = ±ω^k или ±σ(ω)^k, k = n−2 (единицы — только ±1);
  — x = α + σ(α) = ±(ω^k + σ(ω)^k) =: ±s_k; условие x²+7 = 2ⁿ превращается в
    s_k² + 7 = 2^{k+2}, т.е. (рекуррентно) s_{2k} = 2^{k+1} − 7;
  — суб-теорема о последовательности Люка s_k = ω^k + σ(ω)^k
    (s₀ = 2, s₁ = 1, s_{k+2} = s_{k+1} − 2s_k; значения s₁..s₁₃ = 1,−3,−5,1,11,9,
    −13,−31,−5,57,67,−47,−181): единственные k ≥ 1 с s_{2k} = 2^{k+1} − 7 это
    k ∈ {1,2,3,5,13} ⟹ n = k+2 ∈ {3,4,5,7,15}, x = ±s_k ∈ {±1,±3,±5,±11,±181}
    (нужны: LTE-анализ 2-адических оценок / конгруэнции mod 7 и mod 32 — НЕ в файле).
  ⚠️ НАБЛЮДЕНИЕ (08.09.2026; раздел «rn_lucas_solve: наблюдение» в конце файла):
     суб-теорема НЕ проще исходной теоремы: условие s_{2k} = 2^{k+1} − 7
     эквивалентно (через `lucas_s_sq`) s_k² + 7 = 2^{k+2} — исходному уравнению
     Р-Н с x = s_k, n = k+2 (`lucas_solve_eq_rn`): редукция шага 4 ведёт к той же
     классификационной трудности; целевая классификация ⟹ суб-теорема
     (`rn_lucas_solve_of_classification`). Доп. доказанные факты о s_k:
     нечётность (`lucas_s_odd`), s_k² ≡ 1 mod 8 (`lucas_s_sq_mod_eight`),
     mod 8-структура индексов (`lucas_s_mod8_chain` и следствия).
Шаг 5 (сделан): пары (3,1),(4,3),(5,5),(7,11),(15,181) — действительно решения
(`rn_solution_*`, norm_num; знаки ± — симметрия x ↦ −x).

Все Lean-кирпичи этого файла самодостаточны; отсутствующая часть — идеальная
факторизация в 𝓞 K7 (шаг 4) и элементарная суб-теорема о s_k — отдельная работа.
-/

noncomputable section

open scoped NumberField

namespace Rnagell

/-- K7 = ℚ(ω), ω = (1+√−7)/2 — поле из WitnessP7 -/
abbrev K := WitnessP7.K7

/-- ω: корень X² − X + 2; ω² = ω − 2 -/
abbrev omega : K := WitnessP7.omega

/-- σ: автоморфизм K7, σ(ω) = 1 − ω (сопряжение √−7 ↦ −√−7) -/
abbrev sigma : K →+* K := WitnessP7.sigmaRing

@[simp] lemma omega_sq_rn : omega ^ 2 = omega - 2 := WitnessP7.omega_sq

@[simp] lemma sigma_omega_rn : sigma omega = 1 - omega := by
  simp [omega, sigma]

/-- (x : K) = algebraMap ℚ K (x : ℚ) для целого x -/
lemma int_cast_eq_algebraMap (x : ℤ) : (x : K) = algebraMap ℚ K (x : ℚ) := by
  have hT : (algebraMap ℚ K).comp (algebraMap ℤ ℚ) = algebraMap ℤ K := by
    apply RingHom.ext_int
  simpa using congrFun hT x

/-- σ фиксирует целые элементы -/
@[simp] lemma sigma_int_rn (x : ℤ) : sigma (x : K) = (x : K) := by
  rw [int_cast_eq_algebraMap x]
  simpa [sigma] using WitnessP7.sigmaRing_algebraMap (x : ℚ)

/-- σ фиксирует натуральные элементы -/
@[simp] lemma sigma_nat_rn (z : ℕ) : sigma (z : K) = (z : K) := by
  rw [show (z : K) = ((z : ℤ) : K) by simp]
  exact sigma_int_rn (z : ℤ)

/-- σ(2) = 2 (литерал: OfNat не сводится к ↑z автоматически) -/
@[simp] lemma sigma_two_rn : sigma (2 : K) = (2 : K) := by
  simpa using (sigma_nat_rn 2)

-- =====================================================================
-- Шаг (а): x нечётно
-- =====================================================================

/-- (а) n ≥ 3, x² + 7 = 2ⁿ ⟹ x нечётно.
Доказательство: 2ⁿ = x² + 7 чётно (n ≥ 1); если x чётно, x = 2k, то
2ⁿ = 4k² + 7 = 2·(2k² + 3) + 1 нечётно — противоречие. -/
lemma rn_x_odd (n x : ℕ) (hn : 3 ≤ n) (h : x ^ 2 + 7 = 2 ^ n) : Odd x := by
  rcases Nat.even_or_odd x with hxeven | hxodd
  · exfalso
    rcases hxeven with ⟨k, hk⟩
    have h1 : 1 ≤ n := by omega
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← Nat.sub_add_cancel h1]
      rw [pow_add]
      norm_num
      omega
    have hm : x ^ 2 = 2 * (2 * k ^ 2) := by
      subst x
      ring
    have hodd : x ^ 2 + 7 = 2 * (2 * k ^ 2 + 3) + 1 := by
      rw [hm]
      omega
    omega
  · exact hxodd

-- =====================================================================
-- Шаг (б): x² = 2ⁿ − 7
-- =====================================================================

/-- (б) из x² + 7 = 2ⁿ следует x² = 2ⁿ − 7 (ℕ-вычитание корректно: 7 ≤ 2ⁿ) -/
lemma rn_x2_sub (n x : ℕ) (h : x ^ 2 + 7 = 2 ^ n) : x ^ 2 = 2 ^ n - 7 := by
  omega

/-- 7 ≤ 2ⁿ (следствие уравнения) -/
lemma rn_seven_le (n x : ℕ) (h : x ^ 2 + 7 = 2 ^ n) : 7 ≤ 2 ^ n := by
  omega

-- =====================================================================
-- Шаг (в): β(x) = x + √−7 = (x−1) + 2ω и норма-тождество β·σ(β) = x² + 7
-- =====================================================================

/-- β(x) = x + √−7 = (x − 1) + 2ω ∈ K7 (целый элемент 𝓞 при x : ℤ) -/
def beta (x : ℤ) : K := (x : K) - 1 + 2 * omega

/-- σ(β(x)) = x − √−7 = (x + 1) − 2ω -/
@[simp] lemma sigma_beta (x : ℤ) : sigma (beta x) = (x : K) + 1 - 2 * omega := by
  simp [beta]
  ring

/-- (в) норма-тождество: β(x)·σ(β(x)) = x² + 7 в K7 -/
theorem beta_mul_sigma (x : ℤ) :
    beta x * sigma (beta x) = (x : K) ^ 2 + 7 := by
  rw [sigma_beta]
  simp [beta]
  ring_nf
  rw [WitnessP7.omega_sq]
  ring

/-- мост: x² + 7 = 2ⁿ (ℕ) ⟹ равенство соответствующих элементов K7 -/
lemma rn_eq_cast_K (n x : ℕ) (h : x ^ 2 + 7 = 2 ^ n) :
    (x : K) ^ 2 + 7 = (2 : K) ^ n := by
  have hc := congrArg (fun t : ℕ => (t : K)) h
  push_cast at hc
  simpa using hc

/-- β(x)·σ(β(x)) = 2ⁿ в K7: уравнение x² + 7 = 2ⁿ на уровне K7 -/
theorem beta_mul_sigma_two_pow (n x : ℕ) (h : x ^ 2 + 7 = 2 ^ n) :
    beta (x : ℤ) * sigma (beta (x : ℤ)) = (2 : K) ^ n := by
  rw [beta_mul_sigma]
  have hx : ((x : ℤ) : K) = (x : K) := by simp
  rw [hx]
  exact rn_eq_cast_K n x h

-- =====================================================================
-- α(x) = β(x)/2 = (x + √−7)/2; N(α) = 2^{n−2}
-- =====================================================================

/-- α(x) = (x + √−7)/2 ∈ K7 -/
def alpha (x : ℤ) : K := beta x / 2

/-- 2 ≠ 0 в K7 -/
lemma two_ne_zero_K : (2 : K) ≠ 0 := by
  exact_mod_cast (by norm_num : (2 : ℚ) ≠ 0)

/-- σ(α(x)) = σ(β(x))/2 -/
lemma sigma_alpha (x : ℤ) : sigma (alpha x) = sigma (beta x) / 2 := by
  rw [alpha]
  rw [map_div₀]
  simp

/-- 2·α(x) = β(x) -/
lemma two_mul_alpha (x : ℤ) : (2 : K) * alpha x = beta x := by
  rw [alpha]
  field_simp [two_ne_zero_K]

/-- N(α(x)) = 2^{n−2} (масштабированная форма: 4·N(α) = 2ⁿ) -/
lemma alpha_mul_sigma_scaled (n x : ℕ) (_hn : 2 ≤ n) (h : x ^ 2 + 7 = 2 ^ n) :
    (2 : K) ^ 2 * (alpha (x : ℤ) * sigma (alpha (x : ℤ))) = (2 : K) ^ n := by
  rw [sigma_alpha]
  unfold alpha
  field_simp [two_ne_zero_K]
  exact beta_mul_sigma_two_pow n x h

/-- N(α(x)) = 2^{n−2}: α·σ(α) = 2^{n−2} в K7 -/
lemma alpha_mul_sigma (n x : ℕ) (hn : 2 ≤ n) (h : x ^ 2 + 7 = 2 ^ n) :
    alpha (x : ℤ) * sigma (alpha (x : ℤ)) = (2 : K) ^ (n - 2) := by
  have hsc := alpha_mul_sigma_scaled n x hn h
  calc
    alpha (x : ℤ) * sigma (alpha (x : ℤ)) =
        ((2 : K) ^ 2 * (alpha (x : ℤ) * sigma (alpha (x : ℤ)))) / (2 : K) ^ 2 := by
      field_simp [pow_ne_zero 2 two_ne_zero_K]
    _ = (2 : K) ^ n / (2 : K) ^ 2 := by rw [hsc]
    _ = (2 : K) ^ (n - 2) := by
      have hn2 : n = (n - 2) + 2 := by omega
      calc
        (2 : K) ^ n / (2 : K) ^ 2 =
            (2 : K) ^ ((n - 2) + 2) / (2 : K) ^ 2 := by
          conv_lhs => rw [hn2]
        _ = (2 : K) ^ (n - 2) * (2 : K) ^ 2 / (2 : K) ^ 2 := by rw [pow_add]
        _ = (2 : K) ^ (n - 2) := by
          field_simp [pow_ne_zero 2 two_ne_zero_K]

-- =====================================================================
-- α(x) ∈ 𝓞 K7 для нечётного x: θ = k + ω, где x = 2k+1
-- =====================================================================

/-- θ(k) = k + ω ∈ 𝓞 K7 (k : ℕ): это (x + √−7)/2 при x = 2k+1 -/
def alpha_int (k : ℕ) : 𝓞 K :=
  (k : 𝓞 K) + WitnessP7.omega_int

@[simp] lemma coe_alpha_int (k : ℕ) : ((alpha_int k : 𝓞 K) : K) = (k : K) + omega := by
  simp [alpha_int]

/-- x = 2k+1 ⟹ β(x) = 2·(k + ω): «2α = x + √−7 = 2k + 2ω» в 𝓞-записи -/
lemma beta_two_mul_alpha_int (x k : ℕ) (hk : x = 2 * k + 1) :
    beta (x : ℤ) = 2 * ((alpha_int k : 𝓞 K) : K) := by
  rw [beta]
  rw [coe_alpha_int]
  have hx : ((x : ℤ) : K) = (x : K) := by simp
  rw [hx, hk]
  simp
  ring

/-- x нечётно ⟹ α(x) = (x + √−7)/2 принадлежит 𝓞 K7
(существует целый θ = k + ω с тем же значением в K7) -/
lemma alpha_integral_of_odd (x : ℕ) (hodd : Odd x) : ∃ θ : 𝓞 K, (θ : K) = alpha (x : ℤ) := by
  rcases hodd with ⟨k, hk⟩
  refine ⟨alpha_int k, ?_⟩
  rw [alpha]
  rw [beta_two_mul_alpha_int x k hk]
  field_simp [two_ne_zero_K]

-- =====================================================================
-- Свидетели: перечисленные пары — решения (обратное направление)
-- =====================================================================

/-- (n,x) = (3,1): 1² + 7 = 8 = 2³ -/
theorem rn_solution_3_1 : 1 ^ 2 + 7 = 2 ^ 3 := by norm_num

/-- (n,x) = (4,3): 3² + 7 = 16 = 2⁴ -/
theorem rn_solution_4_3 : 3 ^ 2 + 7 = 2 ^ 4 := by norm_num

/-- (n,x) = (5,5): 5² + 7 = 32 = 2⁵ -/
theorem rn_solution_5_5 : 5 ^ 2 + 7 = 2 ^ 5 := by norm_num

/-- (n,x) = (7,11): 11² + 7 = 128 = 2⁷ -/
theorem rn_solution_7_11 : 11 ^ 2 + 7 = 2 ^ 7 := by norm_num

/-- (n,x) = (15,181): 181² + 7 = 32768 = 2¹⁵ -/
theorem rn_solution_15_181 : 181 ^ 2 + 7 = 2 ^ 15 := by norm_num

/-- знаковая симметрия: вместе с x решением является −x (версия для ℤ) -/
lemma rn_solution_neg (n : ℕ) (x : ℤ) (h : x ^ 2 + 7 = (2 : ℤ) ^ n) :
    (-x) ^ 2 + 7 = (2 : ℤ) ^ n := by
  simpa using h

/-- (n,x) = (3,−1): решение в ℤ -/
lemma rn_solution_3_neg1 : (-1 : ℤ) ^ 2 + 7 = (2 : ℤ) ^ 3 := by norm_num

/-- (n,x) = (15,−181): решение в ℤ -/
lemma rn_solution_15_neg181 : (-181 : ℤ) ^ 2 + 7 = (2 : ℤ) ^ 15 := by norm_num

-- =====================================================================
-- ЦЕЛЕВАЯ ТЕОРЕМА (прямое направление) — НЕ доказана, см. ПЛАН в шапке.
-- Ожидаемая формулировка:
--
-- theorem rnagell_classification (n x : ℕ) (hn : 3 ≤ n) (h : x ^ 2 + 7 = 2 ^ n) :
--     (n = 3 ∧ x = 1) ∨ (n = 4 ∧ x = 3) ∨ (n = 5 ∧ x = 5) ∨
--       (n = 7 ∧ x = 11) ∨ (n = 15 ∧ x = 181)
--
-- Недостающие ингредиенты (шаг 4 ПЛАНА):
--   1. идеальная факторизация (2) = (ω)(1−ω) в 𝓞 K7, неассоциированность ω и 1−ω,
--      взаимная простота (α) и (σ(α)) через α − σ(α) = √−7;
--   2. classNumber K7 = 1 ⟹ главность (ω)^k-части (есть: WitnessP7.ringOfIntegers_PID);
--   3. единицы 𝓞 K7 = {±1};
--   4. редукция к s_k = ω^k + σ(ω)^k и суб-теорема s_{2k} = 2^{k+1} − 7 ⟹ k ≤ 13.
-- =====================================================================

-- =====================================================================
-- Шаг 4, фундамент: последовательности Люка s_k = ω^k + σ(ω)^k,
-- t_k (ω^k − σ(ω)^k = t_k·(2ω−1), 2ω−1 = √−7) и разложение ω^k
-- =====================================================================

/-- s₀ = 2, s₁ = 1, s_{k+2} = s_{k+1} − 2·s_k.
Ожидание: s_k = ω^k + σ(ω)^k = Tr_{K7/ℚ}(ω^k) — см. `lucas_s_eq_trace`. -/
def lucas_s : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | k + 2 => lucas_s (k + 1) - 2 * lucas_s k

/-- t₀ = 0, t₁ = 1, t_{k+2} = t_{k+1} − 2·t_k.
Ожидание: t_k·(2ω−1) = ω^k − σ(ω)^k — см. `lucas_t_eq_sub`. -/
def lucas_t : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => lucas_t (k + 1) - 2 * lucas_t k

@[simp] lemma lucas_s_zero : lucas_s 0 = 2 := by simp [lucas_s]

@[simp] lemma lucas_s_one : lucas_s 1 = 1 := by simp [lucas_s]

@[simp] lemma lucas_t_zero : lucas_t 0 = 0 := by simp [lucas_t]

@[simp] lemma lucas_t_one : lucas_t 1 = 1 := by simp [lucas_t]

/-- рекуррентность s: s_{k+2} = s_{k+1} − 2·s_k -/
@[simp] lemma lucas_s_add_two (k : ℕ) :
    lucas_s (k + 2) = lucas_s (k + 1) - 2 * lucas_s k := by
  simp [lucas_s]

/-- рекуррентность t: t_{k+2} = t_{k+1} − 2·t_k -/
@[simp] lemma lucas_t_add_two (k : ℕ) :
    lucas_t (k + 2) = lucas_t (k + 1) - 2 * lucas_t k := by
  simp [lucas_t]

-- значения s_k (k = 0..13); решения Рамануджана–Нагеля: x = |s_k|,
-- k ∈ {1,2,3,5,13} ⟹ n = k+2
lemma lucas_s_two : lucas_s 2 = -3 := by norm_num [lucas_s]
lemma lucas_s_three : lucas_s 3 = -5 := by norm_num [lucas_s]
lemma lucas_s_four : lucas_s 4 = 1 := by norm_num [lucas_s]
lemma lucas_s_five : lucas_s 5 = 11 := by norm_num [lucas_s]
lemma lucas_s_six : lucas_s 6 = 9 := by norm_num [lucas_s]
lemma lucas_s_seven : lucas_s 7 = -13 := by norm_num [lucas_s]
lemma lucas_s_eight : lucas_s 8 = -31 := by norm_num [lucas_s]
lemma lucas_s_nine : lucas_s 9 = -5 := by norm_num [lucas_s]
lemma lucas_s_ten : lucas_s 10 = 57 := by norm_num [lucas_s]
lemma lucas_s_eleven : lucas_s 11 = 67 := by norm_num [lucas_s]
lemma lucas_s_twelve : lucas_s 12 = -47 := by norm_num [lucas_s]
lemma lucas_s_thirteen : lucas_s 13 = -181 := by norm_num [lucas_s]

-- значения t_k (k = 0..13)
lemma lucas_t_two : lucas_t 2 = 1 := by norm_num [lucas_t]
lemma lucas_t_three : lucas_t 3 = -1 := by norm_num [lucas_t]
lemma lucas_t_four : lucas_t 4 = -3 := by norm_num [lucas_t]
lemma lucas_t_five : lucas_t 5 = -1 := by norm_num [lucas_t]
lemma lucas_t_six : lucas_t 6 = 5 := by norm_num [lucas_t]
lemma lucas_t_seven : lucas_t 7 = 7 := by norm_num [lucas_t]
lemma lucas_t_eight : lucas_t 8 = -3 := by norm_num [lucas_t]
lemma lucas_t_nine : lucas_t 9 = -17 := by norm_num [lucas_t]
lemma lucas_t_ten : lucas_t 10 = -11 := by norm_num [lucas_t]
lemma lucas_t_eleven : lucas_t 11 = 23 := by norm_num [lucas_t]
lemma lucas_t_twelve : lucas_t 12 = 45 := by norm_num [lucas_t]
lemma lucas_t_thirteen : lucas_t 13 = -1 := by norm_num [lucas_t]

/-- (2ω−1)² = −7: 2ω−1 = √−7 -/
lemma delta_sq : (2 * omega - 1) ^ 2 = (-7 : K) := by
  simpa using WitnessP7.two_omega_sub_one_sq

/-- σ(ω)² = σ(ω) − 2 (сопряжённый ω — корень того же многочлена) -/
lemma sigma_omega_sq : (sigma omega) ^ 2 = sigma omega - 2 := by
  rw [sigma_omega_rn]
  calc
    (1 - omega) ^ 2 = omega ^ 2 - 2 * omega + 1 := by ring
    _ = (omega - 2) - 2 * omega + 1 := by rw [omega_sq_rn]
    _ = -omega - 1 := by ring
    _ = (1 - omega) - 2 := by ring

/-- ω^{k+2} = ω^{k+1} − 2·ω^k (из ω² = ω − 2) -/
lemma omega_pow_add_two (k : ℕ) :
    omega ^ (k + 2) = omega ^ (k + 1) - 2 * omega ^ k := by
  calc
    omega ^ (k + 2) = omega ^ k * omega ^ 2 := by rw [pow_add]
    _ = omega ^ k * (omega - 2) := by rw [omega_sq_rn]
    _ = omega ^ (k + 1) - 2 * omega ^ k := by
      rw [pow_succ]
      ring

/-- σ(ω)^{k+2} = σ(ω)^{k+1} − 2·σ(ω)^k -/
lemma sigma_omega_pow_add_two (k : ℕ) :
    (sigma omega) ^ (k + 2) = (sigma omega) ^ (k + 1) - 2 * (sigma omega) ^ k := by
  calc
    (sigma omega) ^ (k + 2) = (sigma omega) ^ k * (sigma omega) ^ 2 := by rw [pow_add]
    _ = (sigma omega) ^ k * (sigma omega - 2) := by rw [sigma_omega_sq]
    _ = (sigma omega) ^ (k + 1) - 2 * (sigma omega) ^ k := by
      rw [pow_succ]
      ring

/-- двухшаговая индукция (для рекуррентностей порядка 2) -/
lemma two_step_induction {P : ℕ → Prop} (h0 : P 0) (h1 : P 1)
    (hstep : ∀ n : ℕ, P n → P (n + 1) → P (n + 2)) : ∀ n : ℕ, P n := by
  intro n
  have hall : ∀ m : ℕ, P m ∧ P (m + 1) := by
    intro m
    induction m with
    | zero => exact ⟨h0, h1⟩
    | succ m ih =>
        rcases ih with ⟨hm, hm1⟩
        refine ⟨hm1, ?_⟩
        have hEq : m + 2 = Nat.succ m + 1 := by omega
        simpa [hEq] using hstep m hm hm1
  exact (hall n).1

/-- ω·σ(ω) = 2 (норма ω) -/
@[simp] lemma omega_mul_sigma : omega * sigma omega = (2 : K) := by
  simpa [sigma_omega_rn] using WitnessP7.omega_mul_conj

/-- s_k = ω^k + σ(ω)^k: последовательность Люка — след степеней ω -/
theorem lucas_s_eq_trace (k : ℕ) :
    (lucas_s k : K) = omega ^ k + (sigma omega) ^ k := by
  refine two_step_induction
    (P := fun n : ℕ => (lucas_s n : K) = omega ^ n + (sigma omega) ^ n) ?_ ?_ ?_ k
  · -- k = 0: 2 = ω⁰ + σ(ω)⁰
    simp [lucas_s]
    norm_num
  · -- k = 1: 1 = ω + σ(ω) = ω + (1 − ω) (simp: σ(ω) → 1−ω, ac-нормализация)
    simp [lucas_s]
  · intro n ihn ihn1
    calc
      (lucas_s (n + 2) : K) = (lucas_s (n + 1) : K) - (2 : K) * (lucas_s n : K) := by
        rw [lucas_s_add_two]
        push_cast
        ring
      _ = (omega ^ (n + 1) + (sigma omega) ^ (n + 1)) -
            (2 : K) * (omega ^ n + (sigma omega) ^ n) := by
        rw [ihn1, ihn]
      _ = omega ^ (n + 2) + (sigma omega) ^ (n + 2) := by
        rw [omega_pow_add_two n, sigma_omega_pow_add_two n]
        ring

/-- t_k·(2ω−1) = ω^k − σ(ω)^k (2ω−1 = √−7) -/
theorem lucas_t_eq_sub (k : ℕ) :
    (lucas_t k : K) * (2 * omega - 1) = omega ^ k - (sigma omega) ^ k := by
  refine two_step_induction
    (P := fun n : ℕ => (lucas_t n : K) * (2 * omega - 1) = omega ^ n - (sigma omega) ^ n) ?_ ?_ ?_ k
  · -- k = 0: 0 = 1 − 1
    simp [lucas_t]
  · -- k = 1: 2ω−1 = ω − σ(ω)
    simp [lucas_t]
    ring
  · intro n ihn ihn1
    calc
      (lucas_t (n + 2) : K) * (2 * omega - 1)
          = (lucas_t (n + 1) : K) * (2 * omega - 1) -
              (2 : K) * ((lucas_t n : K) * (2 * omega - 1)) := by
        rw [lucas_t_add_two]
        push_cast
        ring
      _ = (omega ^ (n + 1) - (sigma omega) ^ (n + 1)) -
            (2 : K) * (omega ^ n - (sigma omega) ^ n) := by
        rw [ihn1, ihn]
      _ = omega ^ (n + 2) - (sigma omega) ^ (n + 2) := by
        rw [omega_pow_add_two n, sigma_omega_pow_add_two n]
        ring

/-- разложение: 2·ω^k = s_k + t_k·(2ω−1), т.е. ω^k = (s_k + t_k·√−7)/2 -/
lemma two_mul_omega_pow (k : ℕ) :
    (2 : K) * omega ^ k = (lucas_s k : K) + (lucas_t k : K) * (2 * omega - 1) := by
  rw [lucas_s_eq_trace, lucas_t_eq_sub]
  ring

/-- сопряжённое разложение: 2·σ(ω)^k = s_k − t_k·(2ω−1) -/
lemma two_mul_sigma_omega_pow (k : ℕ) :
    (2 : K) * (sigma omega) ^ k = (lucas_s k : K) - (lucas_t k : K) * (2 * omega - 1) := by
  rw [lucas_s_eq_trace, lucas_t_eq_sub]
  ring

-- =====================================================================
-- Целочисленность/инъективность вложения ℤ → K; s_k² = s_{2k} + 2^{k+1}
-- =====================================================================

/-- вложение ℚ → K инъективно -/
lemma rat_cast_injective_K : Function.Injective (algebraMap ℚ K) := by
  intro a b hab
  by_contra hne
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hzero : algebraMap ℚ K (a - b) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hab
  have hone : (1 : K) = 0 := by
    have h1 := congrArg (algebraMap ℚ K) (mul_inv_cancel₀ hab')
    rw [map_mul, hzero, zero_mul] at h1
    simpa using h1
  exact one_ne_zero hone

/-- вложение ℤ → K инъективно (K имеет характеристику 0) -/
lemma int_cast_injective_K : Function.Injective (fun z : ℤ => (z : K)) := by
  intro a b h
  apply Rat.intCast_injective
  apply rat_cast_injective_K
  calc
    algebraMap ℚ K ((a : ℤ) : ℚ) = (a : K) := (int_cast_eq_algebraMap a).symm
    _ = (b : K) := h
    _ = algebraMap ℚ K ((b : ℤ) : ℚ) := int_cast_eq_algebraMap b

/-- (a^k)² = a^{2k} -/
lemma pow_two_mul (a : K) (k : ℕ) : (a ^ k) ^ 2 = a ^ (2 * k) := by
  rw [← pow_mul]
  have hE : k * 2 = 2 * k := by omega
  rw [hE]

/-- s_k² = s_{2k} + 2^{k+1} (переход от x² + 7 = 2ⁿ к s_{2k} = 2^{k+1} − 7) -/
lemma lucas_s_sq (k : ℕ) :
    lucas_s k * lucas_s k = lucas_s (2 * k) + 2 ^ (k + 1) := by
  apply int_cast_injective_K
  push_cast
  rw [lucas_s_eq_trace, lucas_s_eq_trace (2 * k)]
  calc
    (omega ^ k + (sigma omega) ^ k) * (omega ^ k + (sigma omega) ^ k)
        = (omega ^ k) ^ 2 + 2 * (omega ^ k * (sigma omega) ^ k) + ((sigma omega) ^ k) ^ 2 := by
          ring
    _ = omega ^ (2 * k) + 2 * (omega * sigma omega) ^ k + (sigma omega) ^ (2 * k) := by
          rw [pow_two_mul, pow_two_mul, ← mul_pow]
    _ = omega ^ (2 * k) + 2 * (2 : K) ^ k + (sigma omega) ^ (2 * k) := by
          rw [omega_mul_sigma]
    _ = omega ^ (2 * k) + (2 : K) ^ (k + 1) + (sigma omega) ^ (2 * k) := by
          rw [← pow_succ']
    _ = omega ^ (2 * k) + (sigma omega) ^ (2 * k) + (2 : K) ^ (k + 1) := by
          ring

-- =====================================================================
-- Формулировка редукции (шаг 4): x = ±s_{n−2} и суб-теорема Люка
-- =====================================================================

/-- k ∈ {1,2,3,5,13} ⟹ s_k² + 7 = 2^{k+2}: |s_k| — решение при n = k+2
(знаки: (x:ℤ)² = s_k²; обратное направление классификации) -/
theorem lucas_solution_of_list (k : ℕ)
    (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 13) :
    lucas_s k * lucas_s k + 7 = 2 ^ (k + 2) := by
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> norm_num [lucas_s]

-- =====================================================================
-- Формулировки-цели шага 4 (НЕ доказаны; полный план — в шапке файла)
-- =====================================================================

/-- ФОРМУЛИРОВКА РЕДУКЦИИ (шаг 4 ПЛАНА; НЕ доказана — нужна идеальная теория).
Эвристика: в K7 из (α)·(σ(α)) = (2)^{n−2} = (ω)^{n−2}(σ(ω))^{n−2}, взаимной
простоты идеалов (α) и (σ(α)) (общий делитель делил бы α − σ(α) = √−7, идеал
нормы 7, и норму-степень 2 — противоречие) и classNumber K7 = 1 (𝓞 K7 — PID:
`WitnessP7.ringOfIntegers_PID`) следует: (α) = (ω)^{n−2} или (σ(ω))^{n−2}
(единицы 𝓞 K7 = {±1}), т.е. α = ±ω^{n−2} или ±σ(ω)^{n−2}; тогда
x = α + σ(α) = ±(ω^{n−2} + σ(ω)^{n−2}) = ±s_{n−2} (`lucas_s_eq_trace`). -/
def rn_lucas_reduction : Prop :=
  ∀ (n x : ℕ), 3 ≤ n → x ^ 2 + 7 = 2 ^ n →
    (x : ℤ) = lucas_s (n - 2) ∨ (x : ℤ) = -lucas_s (n - 2)

/-- простое следствие редукции: x² = s_{n−2}² (знак не влияет на квадрат) -/
lemma rn_lucas_reduction_sq (hred : rn_lucas_reduction) (n x : ℕ) (hn : 3 ≤ n)
    (h : x ^ 2 + 7 = 2 ^ n) : (x : ℤ) ^ 2 = (lucas_s (n - 2)) ^ 2 := by
  rcases hred n x hn h with hx | hx
  · rw [hx]
  · rw [hx]
    ring

/-- ФОРМУЛИРОВКА СУБ-ТЕОРЕМЫ ЛЮКА (НЕ доказана; 2-адический анализ).
Мост: `rn_lucas_reduction` даёт x² = s_k² (k = n−2); уравнение x²+7 = 2^{k+2}
вместе с тождеством `lucas_s_sq` (s_k² = s_{2k} + 2^{k+1}) превращается в
s_{2k} = 2^{k+1} − 7. Единственные k ≥ 1 с этим свойством: k ∈ {1,2,3,5,13},
тогда n = k+2 ∈ {3,4,5,7,15} и x = |s_k| ∈ {1,3,5,11,181}; обратное
направление — `lucas_solution_of_list` (и `rn_solution_*`).
⚠️ ВАЖНО (08.09.2026, зафиксировано в разделе в конце файла): эта суб-теорема
НЕ является элементарной «более лёгкой» частью — её условие s_{2k} = 2^{k+1} − 7
в точности эквивалентно (через `lucas_s_sq`) s_k² + 7 = 2^{k+2}, т.е. исходному
уравнению Рамануджана–Нагеля с x = s_k, n = k+2: `lucas_solve_eq_rn`; из целевой
классификации суб-теорема следует немедленно: `rn_lucas_solve_of_classification`.
Доказаны также: нечётность s_k при k ≥ 1 (`lucas_s_odd`), s_k² ≡ 1 (mod 8)
(`lucas_s_sq_mod_eight`), mod 8-структура индексов (`lucas_s_mod8_chain`,
`lucas_s_even_index_mod_eight`, `lucas_s_odd_index_mod_eight`). -/
def rn_lucas_solve : Prop :=
  ∀ k : ℕ, 1 ≤ k → lucas_s (2 * k) = 2 ^ (k + 1) - 7 →
    k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 13

end Rnagell

namespace Rnagell

-- =====================================================================
-- ИДЕАЛЬНАЯ ТЕОРИЯ В 𝓞 K7 (шаг 4 ПЛАНА: кирпичи к rn_lucas_reduction)
-- Математика (в 𝓞 K7, ω² = ω − 2, σ(ω) = 1 − ω, ω·σ(ω) = 2):
--   (а) ω·σ(ω) = 2 в 𝓞 и (2) = (ω)·(σ(ω)):   two_eq_omega_mul_sigma,
--                                               span_two_eq_omega_ideals
--   (б) (ω) прост:                              omega_ideal_prime
--   (в) (ω) ≠ (σ(ω)):                           omega_not_assoc_sigma
--   (г) единицы 𝓞 K7 = {±1}:                    units_eq_one_neg_one
--   (д) (α),(σ(α)) взаимно просты при N(α) = 2^m: alpha_coprime_sigma
--   (ж) формулировка rn_ideal_reduction (не доказана; docstring ниже).
-- Машинерия: представление x ∈ 𝓞 K7 как a + b·ω (a b : ℤ) через
-- WitnessP7.int_elem; σ-норма Q7(u,v) = u² + uv + 2v² (порт стиля
-- witness_p23 на p7).
-- =====================================================================

/-- ω как элемент кольца целых 𝓞 K7 -/
abbrev omegaO : 𝓞 K := WitnessP7.omega_int

/-- σ(ω) = 1 − ω как элемент 𝓞 K7 -/
abbrev sigmaOmegaO : 𝓞 K := (1 : 𝓞 K) - WitnessP7.omega_int

/-- идеал (ω) в 𝓞 K7 -/
def omI : Ideal (𝓞 K) := Ideal.span ({omegaO} : Set (𝓞 K))

/-- идеал (σ(ω)) = (1 − ω) в 𝓞 K7 -/
def somI : Ideal (𝓞 K) := Ideal.span ({sigmaOmegaO} : Set (𝓞 K))

/-- идеал (2) в 𝓞 K7 -/
def twoI : Ideal (𝓞 K) := Ideal.span ({(2 : 𝓞 K)} : Set (𝓞 K))

/-- коэрция ℕ → 𝓞 при вложении в K -/
@[simp] lemma coe_nat_O (k : ℕ) : (((k : 𝓞 K) : K)) = (k : K) := by
  simp

/-- коэрция 1 -/
@[simp] lemma coe_one_O : (((1 : 𝓞 K) : K)) = (1 : K) := rfl

/-- коэрция 2 -/
@[simp] lemma coe_two_O : (((2 : 𝓞 K) : K)) = (2 : K) := rfl

/-- коэрция степени: ((x : 𝓞 K) ^ m : K) = (x : K) ^ m -/
@[simp] lemma coe_pow_O (x : 𝓞 K) (m : ℕ) : (((x : 𝓞 K) ^ m) : K) = (x : K) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      calc
        (((x : 𝓞 K) ^ (m + 1)) : K) = (((x : 𝓞 K) ^ m * x) : K) := by rw [pow_succ]
        _ = (((x : 𝓞 K) ^ m) : K) * (x : K) := rfl
        _ = (x : K) ^ m * (x : K) := by rw [ih]
        _ = (x : K) ^ (m + 1) := by
              rw [pow_succ]

-- ---------------------------------------------------------------------
-- (а): ω·σ(ω) = 2 в 𝓞 K7 и (2) = (ω)·(σ(ω))
-- ---------------------------------------------------------------------

/-- ω ∈ (ω) -/
lemma omegaO_mem_omI : omegaO ∈ omI := by
  exact Ideal.mem_span_singleton_self omegaO

/-- σ(ω) ∈ (σ(ω)) -/
lemma sigmaOmegaO_mem_somI : sigmaOmegaO ∈ somI := by
  exact Ideal.mem_span_singleton_self sigmaOmegaO

/-- (а) в 𝓞 K7: ω·σ(ω) = 2 -/
lemma two_eq_omega_mul_sigma : omegaO * sigmaOmegaO = (2 : 𝓞 K) := by
  apply Subtype.ext
  change omega * (1 - omega) = (2 : K)
  simpa using WitnessP7.omega_mul_conj

/-- (б) (2) = (ω)·(σ(ω)) в 𝓞 K7 -/
lemma span_two_eq_omega_ideals : twoI = omI * somI := by
  unfold twoI omI somI
  rw [Ideal.span_singleton_mul_span_singleton]
  rw [two_eq_omega_mul_sigma]

-- ---------------------------------------------------------------------
-- Общие алгебраические хелперы (идеалы коммутативного кольца)
-- ---------------------------------------------------------------------

/-- идеал, содержащий 1, равен ⊤ -/
lemma eq_top_of_one_mem {R : Type*} [CommSemiring R] {I : Ideal R} (h : (1 : R) ∈ I) :
    I = ⊤ := by
  apply le_antisymm
  · intro x hx
    simp
  · intro x hx
    rw [← mul_one x]
    exact Ideal.mul_mem_left I x h

/-- Безу для (u, v^m) из Безу для (u, v): 1 = a·u + b·v^m -/
lemma bezout_pow_right {R : Type*} [CommSemiring R] {u v : R}
    (h : ∃ a b : R, a * u + b * v = 1) (m : ℕ) : ∃ a b : R, a * u + b * v ^ m = 1 := by
  induction m with
  | zero =>
      refine ⟨0, 1, ?_⟩
      simp
  | succ m ih =>
      rcases h with ⟨a', b', h'⟩
      rcases ih with ⟨a, b, hab⟩
      refine ⟨a * (a' * u) + (a * b') * v + (b * a') * v ^ m, b * b', ?_⟩
      calc
        (a * (a' * u) + (a * b') * v + (b * a') * v ^ m) * u + (b * b') * v ^ (m + 1)
            = (a * u + b * v ^ m) * (a' * u + b' * v) := by
              rw [pow_succ']
              ring
        _ = 1 := by
              rw [h', mul_one, hab]

-- ---------------------------------------------------------------------
-- α = k + ω: σ(α) и α + σ(α) = 2k + 1
-- ---------------------------------------------------------------------

/-- σ(α(k)) = (k+1) − ω на уровне K -/
@[simp] lemma sigma_alpha_int_K (k : ℕ) :
    sigma ((alpha_int k : 𝓞 K) : K) = (k : K) + 1 - omega := by
  rw [coe_alpha_int]
  rw [map_add]
  rw [sigma_nat_rn, sigma_omega_rn]
  ring

/-- σ(α(k)) = (k+1) − ω как элемент 𝓞 -/
@[simp] lemma sigma_alpha_int (k : ℕ) :
    WitnessP7.sigma_int (alpha_int k) = ((k : 𝓞 K) + 1 - omegaO) := by
  apply Subtype.ext
  change WitnessP7.sigmaRing ((alpha_int k : 𝓞 K) : K) = (((k : 𝓞 K) : K) + 1 - omega)
  rw [sigma_alpha_int_K]
  simp

/-- α + σ(α) = 2k + 1 (в 𝓞 K7, элементная форма) -/
lemma alpha_int_add_sigma (k : ℕ) :
    alpha_int k + WitnessP7.sigma_int (alpha_int k) = (2 : 𝓞 K) * (k : 𝓞 K) + 1 := by
  rw [sigma_alpha_int]
  rw [alpha_int]
  ring

-- ---------------------------------------------------------------------
-- (д): (α) и (σ(α)) взаимно просты при α·σ(α) = 2^m
-- ---------------------------------------------------------------------

/-- (д) (α) + (σ(α)) = ⊤ при α·σ(α) = 2^m.
Схема: M = (α)+(σ(α)) содержит x = α+σ(α) = 2k+1 (alpha_int_add_sigma)
и N = α·σ(α) = 2^m (гипотеза hN); 1 = (2k+1) − 2k ⟹ (x,2) = 1 ⟹
(x, 2^m) = 1 (bezout_pow_right) ⟹ 1 ∈ M. Идея норм (комментарий): общий
простой делитель (α),(σ(α)) делил бы N = 2^m (простые над 2) и
α − σ(α) = 2ω−1 (норма 7) — противоречие; здесь это проведено без норм
через явную Безу-комбинацию. -/
theorem alpha_coprime_sigma (k m : ℕ)
    (hN : alpha_int k * WitnessP7.sigma_int (alpha_int k) = (2 : 𝓞 K) ^ m) :
    Ideal.span ({alpha_int k} : Set (𝓞 K)) ⊔
        Ideal.span ({WitnessP7.sigma_int (alpha_int k)} : Set (𝓞 K)) = ⊤ := by
  let M : Ideal (𝓞 K) := Ideal.span ({alpha_int k} : Set (𝓞 K)) ⊔
      Ideal.span ({WitnessP7.sigma_int (alpha_int k)} : Set (𝓞 K))
  change M = ⊤
  -- x := 2k+1 (в форме (2:𝓞)·(k:𝓞) + 1) лежит в M
  have hxM : (2 : 𝓞 K) * (k : 𝓞 K) + 1 ∈ M := by
    rw [← alpha_int_add_sigma k]
    exact Ideal.add_mem _
      (Submodule.mem_sup_left (Ideal.mem_span_singleton_self (alpha_int k)))
      (Submodule.mem_sup_right
        (Ideal.mem_span_singleton_self (WitnessP7.sigma_int (alpha_int k))))
  -- N = α·σ(α) = 2^m лежит в M (через (α) ⊆ M)
  have hNm : (2 : 𝓞 K) ^ m ∈ M := by
    rw [← hN]
    have hα : alpha_int k * WitnessP7.sigma_int (alpha_int k) ∈
        Ideal.span ({alpha_int k} : Set (𝓞 K)) := by
      have hα0 : alpha_int k ∈ Ideal.span ({alpha_int k} : Set (𝓞 K)) :=
        Ideal.mem_span_singleton_self (alpha_int k)
      simpa [mul_comm] using
        (Ideal.mul_mem_left (Ideal.span ({(alpha_int k)} : Set (𝓞 K)))
          (WitnessP7.sigma_int (alpha_int k)) hα0)
    exact Submodule.mem_sup_left hα
  -- (x, 2) = 1: 1 = 1·x + (−k)·2
  have hcop : ∃ a b : 𝓞 K, a * ((2 : 𝓞 K) * (k : 𝓞 K) + 1) + b * (2 : 𝓞 K) ^ m = 1 := by
    have hb2 : ∃ a b : 𝓞 K, a * ((2 : 𝓞 K) * (k : 𝓞 K) + 1) + b * (2 : 𝓞 K) = 1 := by
      refine ⟨(1 : 𝓞 K), -((k : 𝓞 K)), ?_⟩
      ring
    exact bezout_pow_right hb2 m
  -- 1 ∈ M
  have h1M : (1 : 𝓞 K) ∈ M := by
    rcases hcop with ⟨a, b, hab⟩
    have ha : a * ((2 : 𝓞 K) * (k : 𝓞 K) + 1) ∈ M := Ideal.mul_mem_left M a hxM
    have hb' : b * (2 : 𝓞 K) ^ m ∈ M := Ideal.mul_mem_left M b hNm
    rw [← hab]
    exact Ideal.add_mem _ ha hb'
  exact eq_top_of_one_mem h1M

/-- N(α) = 2^(n−2) на уровне 𝓞: α = k + ω, x = 2k+1, x²+7 = 2ⁿ, n ≥ 3.
(𝓞-перенос alpha_mul_sigma.) -/
lemma alpha_int_norm_two_pow (n k : ℕ) (hn : 3 ≤ n) (h : (2 * k + 1) ^ 2 + 7 = 2 ^ n) :
    alpha_int k * WitnessP7.sigma_int (alpha_int k) = (2 : 𝓞 K) ^ (n - 2) := by
  have hn2 : 2 ≤ n := by omega
  apply Subtype.ext
  change (((alpha_int k : 𝓞 K) : K) * sigma ((alpha_int k : 𝓞 K) : K)) =
      (((2 : 𝓞 K) ^ (n - 2)) : K)
  rw [coe_pow_O, coe_two_O]
  have hxK : (((alpha_int k : 𝓞 K) : K)) = alpha ((2 * k + 1 : ℕ) : ℤ) := by
    rw [alpha, beta_two_mul_alpha_int (2 * k + 1) k rfl]
    field_simp [two_ne_zero_K]
  rw [hxK]
  exact alpha_mul_sigma n (2 * k + 1) hn2 h

/-- вариант (д): взаимная простота при x = 2k+1 и x²+7 = 2ⁿ (n ≥ 3) -/
lemma alpha_coprime_sigma_of_eq (n k : ℕ) (hn : 3 ≤ n) (h : (2 * k + 1) ^ 2 + 7 = 2 ^ n) :
    Ideal.span ({alpha_int k} : Set (𝓞 K)) ⊔
        Ideal.span ({WitnessP7.sigma_int (alpha_int k)} : Set (𝓞 K)) = ⊤ :=
  alpha_coprime_sigma k (n - 2) (alpha_int_norm_two_pow n k hn h)

-- ---------------------------------------------------------------------
-- (ж): формулировка идеальной редукции (шаг 4; не доказана)
-- ---------------------------------------------------------------------

/-- (ж) ФОРМУЛИРОВКА идеальной редукции (НЕ доказана; мост к
rn_lucas_reduction). Классическая цепочка (кирпичи этого файла):
(2) = (ω)(σ(ω)) (span_two_eq_omega_ideals); (ω) прост (omega_ideal_prime);
(ω) ≠ (σ(ω)) (omega_not_assoc_sigma); (α)·(σ(α)) = (2)^(n−2)
(alpha_int_norm_two_pow + span-умножение) с взаимно простыми сомножителями
(alpha_coprime_sigma_of_eq) ⟹ (α) = (ω)^(n−2) или (σ(ω))^(n−2);
classNumber K7 = 1 (WitnessP7.witness7_classNumber_one; 𝓞 K7 — PID:
WitnessP7.ringOfIntegers_PID) и единицы = {±1} (units_eq_one_neg_one)
⟹ α = ±ω^(n−2) или ±σ(ω)^(n−2); тогда x = α+σ(α) = ±(ω^k + σ(ω)^k) = ±s_k
(lucas_s_eq_trace) — это в точности rn_lucas_reduction. -/
def rn_ideal_reduction : Prop :=
  ∀ (n k : ℕ), 3 ≤ n → (2 * k + 1) ^ 2 + 7 = 2 ^ n →
    (alpha_int k = omegaO ^ (n - 2) ∨ alpha_int k = -omegaO ^ (n - 2) ∨
     alpha_int k = sigmaOmegaO ^ (n - 2) ∨ alpha_int k = -sigmaOmegaO ^ (n - 2))

end Rnagell

-- =========================================================================
-- Дополнение (08.09.2026, rn_lucas_solve): суб-теорема Люка и лёгкие факты
-- =========================================================================

/-!
## НАБЛЮДЕНИЕ о суб-теореме `rn_lucas_solve` (зафиксировано 08.09.2026)

`rn_lucas_solve` (s_{2k} = 2^{k+1} − 7 ⟹ k ∈ {1,2,3,5,13}) НЕ является
«более лёгкой» частью теоремы Рамануджана–Нагеля, к которой шаг 4 сводил бы
задачу. Через тождество `lucas_s_sq` (s_k² = s_{2k} + 2^{k+1}) условие
s_{2k} = 2^{k+1} − 7 в точности эквивалентно s_k² + 7 = 2^{k+2} — исходному
уравнению Рамануджана–Нагеля x² + 7 = 2ⁿ с x = s_k, n = k + 2 (знак x не
важен: входит только x²). Формально это зафиксировано ниже:
  • `lucas_solve_eq_rn`: эквивалентность условий
    (s_{2k} = 2^{k+1} − 7) ⟷ (s_k² + 7 = 2^{k+2});
  • `rn_lucas_solve_of_classification`: если доказана целевая классификация
    (гипотеза `hcl`, см. шапку файла: пять пар (n,x) = (3,1),(4,3),(5,5),
    (7,11),(15,181)), то `rn_lucas_solve` следует немедленно (x := |s_k|).
Пять решений (k, |s_k|) = (1,1),(2,3),(3,5),(5,11),(13,181) — это в точности
пять решений Рамануджана–Нагеля при n = k+2. ИТОГ: редукция шага 4
(x = ±s_{n−2} и суб-теорема) НЕ упрощает классификацию до элементарной
задачи: `rn_lucas_solve` содержит ту же классификационную трудность, что и
сама теорема Рамануджана–Нагеля, и потребует той же глубокой машинерии
(2-адический/LTE-анализ, конгруэнции mod 7/mod 32, идеальная теория шага 4).

Доказанные здесь элементарные факты о s_k (0 sorry, rc=0):
  • (а) нечётность: s_k нечётно для всех k ≥ 1 (s₀ = 2 — единственное чётное
    значение): `lucas_s_odd_succ`, `lucas_s_odd`;
  • (б) квадрат нечётного целого ≡ 1 (mod 8): `sq_zmod8_of_odd` (ядро:
    `zmod8_four_mul_self_add_self_all`); следствие: s_k² ≡ 1 (mod 8) для
    k ≥ 1: `lucas_s_sq_mod_eight`;
  • (в) mod 8-структура по индексу: s_{2m+4} ≡ 1 и s_{2m+5} ≡ 3 (mod 8) для
    всех m: `lucas_s_mod8_chain`; откуда s_{2k} ≡ 1 (mod 8) при k ≥ 2
    (`lucas_s_even_index_mod_eight`; исключение начала: s₂ = −3 ≡ 5) и
    s_{2k+1} ≡ 3 (mod 8) при k ≥ 1 (`lucas_s_odd_index_mod_eight`;
    исключение: s₁ = 1);
  • следствие для v₂-анализа: при k ≥ 1: s_k² + 7 ≡ 0 (mod 8), т.е.
    v₂(s_k² + 7) ≥ 3 — согласуется с 2^{k+2} (k ≥ 1); при k ≥ 2 обе части
    s_{2k} = 2^{k+1} − 7 сравнимы с 1 (mod 8): конгруэнции mod 8 НЕ дают
    противоречия — нужны более тонкие оценки (mod 7, mod 32, LTE;
    исследовательская часть, здесь НЕ доказана).
-/

namespace Rnagell

-- ---------------------------------------------------------------------
-- (а): нечётность s_k
-- ---------------------------------------------------------------------

/-- s_{n+1} нечётно для всех n. Индукция по рекуррентности:
s_{n+2} = s_{n+1} − 2·s_n; из s_{n+1} = 2r+1 получаем
s_{n+2} = 2(r − s_n) + 1 (2·s_n чётно). s₀ = 2 — единственное чётное значение. -/
lemma lucas_s_odd_succ (n : ℕ) : Odd (lucas_s (n + 1)) := by
  induction n with
  | zero =>
      rw [lucas_s_one]
      exact ⟨0, by norm_num⟩
  | succ n ih =>
      rw [lucas_s_add_two n]
      rcases ih with ⟨r, hr⟩
      refine ⟨r - lucas_s n, ?_⟩
      rw [hr]
      ring

/-- k ≥ 1 ⟹ s_k нечётно (s₀ = 2 чётно) -/
lemma lucas_s_odd {k : ℕ} (hk : 1 ≤ k) : Odd (lucas_s k) := by
  have hk' : k = (k - 1) + 1 := by omega
  rw [hk']
  exact lucas_s_odd_succ (k - 1)

-- ---------------------------------------------------------------------
-- (б): квадраты нечётных mod 8 (ZMod 8 = Fin 8 — все проверки вычислимы)
-- ---------------------------------------------------------------------

/-- ядро: ∀ r : ZMod 8: 4·(r² + r) = 0 (т.е. 4·(r²+r) ≡ 0 mod 8: r(r+1) чётно) -/
lemma zmod8_four_mul_self_add_self_all (r : ZMod 8) : (4 : ZMod 8) * (r ^ 2 + r) = 0 := by
  fin_cases r <;> decide

/-- (2r+1)² ≡ 1 (mod 8) для любого r : ZMod 8 -/
lemma zmod8_sq_two_mul_add_one (r : ZMod 8) : (2 * r + 1) ^ 2 = (1 : ZMod 8) := by
  calc
    (2 * r + 1) ^ 2 = 1 + 4 * (r ^ 2 + r) := by ring
    _ = 1 := by
      rw [zmod8_four_mul_self_add_self_all r]
      ring

/-- квадрат нечётного целого ≡ 1 (mod 8): z = 2m+1 ⟹ z² = 4(m²+m)+1 ≡ 1 -/
lemma sq_zmod8_of_odd (z : ℤ) (hz : Odd z) : (z : ZMod 8) ^ 2 = (1 : ZMod 8) := by
  rcases hz with ⟨m, hm⟩
  subst z
  push_cast
  exact zmod8_sq_two_mul_add_one (m : ZMod 8)

/-- (б): s_k² ≡ 1 (mod 8) для k ≥ 1 (следствие нечётности и 8 | нечётный² − 1) -/
lemma lucas_s_sq_mod_eight (k : ℕ) (hk : 1 ≤ k) :
    ((lucas_s k : ℤ) : ZMod 8) ^ 2 = 1 := by
  exact sq_zmod8_of_odd (lucas_s k) (lucas_s_odd hk)

-- ---------------------------------------------------------------------
-- (в): mod 8-структура по индексу (цепочка значений)
-- ---------------------------------------------------------------------

/-- цепочка: s_{2m+4} ≡ 1, s_{2m+5} ≡ 3 (mod 8) для всех m.
Индукция по m: s_{2(m+1)+4} = s_{(2m+4)+2} = s_{2m+5} − 2·s_{2m+4} ≡ 3 − 2 = 1;
s_{2(m+1)+5} = s_{(2m+5)+2} = s_{2m+6} − 2·s_{2m+5} ≡ 1 − 6 ≡ 3 (mod 8). -/
lemma lucas_s_mod8_chain (m : ℕ) :
    ((lucas_s (2 * m + 4) : ℤ) : ZMod 8) = 1 ∧
      ((lucas_s (2 * m + 5) : ℤ) : ZMod 8) = 3 := by
  induction m with
  | zero =>
      constructor
      · rw [lucas_s_four]
        decide
      · rw [lucas_s_five]
        decide
  | succ m ih =>
      rcases ih with ⟨h1, h3⟩
      constructor
      · -- s_{2(m+1)+4} = s_{(2m+4)+2} = s_{2m+5} − 2·s_{2m+4} ≡ 3 − 2·1 = 1
        have hI : 2 * (m + 1) + 4 = (2 * m + 4) + 2 := by omega
        rw [hI, lucas_s_add_two (2 * m + 4)]
        push_cast
        rw [h3, h1]
        decide
      · -- s_{2(m+1)+5}: нужен s_{2m+6} ≡ 1
        have hs6 : ((lucas_s (2 * m + 6) : ℤ) : ZMod 8) = 1 := by
          have hI6 : 2 * m + 6 = (2 * m + 4) + 2 := by omega
          rw [hI6, lucas_s_add_two (2 * m + 4)]
          push_cast
          rw [h3, h1]
          decide
        have hI7 : 2 * (m + 1) + 5 = (2 * m + 5) + 2 := by omega
        rw [hI7, lucas_s_add_two (2 * m + 5)]
        push_cast
        rw [hs6, h3]
        decide

/-- s_{2k} ≡ 1 (mod 8) для k ≥ 2 (исключение: s₂ = −3 ≡ 5 (mod 8);
это даёт согласованность с 2^{k+1} − 7 ≡ 1 (mod 8) при k ≥ 2) -/
lemma lucas_s_even_index_mod_eight (k : ℕ) (hk : 2 ≤ k) :
    ((lucas_s (2 * k) : ℤ) : ZMod 8) = 1 := by
  have hch := (lucas_s_mod8_chain (k - 2)).1
  have hI : 2 * (k - 2) + 4 = 2 * k := by omega
  rwa [hI] at hch

/-- s_{2k+1} ≡ 3 (mod 8) для k ≥ 1 (исключение: s₁ = 1) -/
lemma lucas_s_odd_index_mod_eight (k : ℕ) (hk : 1 ≤ k) :
    ((lucas_s (2 * k + 1) : ℤ) : ZMod 8) = 3 := by
  rcases k with _ | k
  · omega
  · cases k with
    | zero => rw [lucas_s_three]; decide
    | succ k' =>
        have hch := (lucas_s_mod8_chain k').2
        have hI : 2 * k' + 5 = 2 * (k' + 2) + 1 := by omega
        rwa [hI] at hch

/-- v₂-наблюдение: s_k² + 7 ≡ 0 (mod 8) для k ≥ 1 (v₂(s_k² + 7) ≥ 3) -/
lemma lucas_s_sq_add_seven_mod8 (k : ℕ) (hk : 1 ≤ k) :
    ((lucas_s k : ℤ) : ZMod 8) ^ 2 + 7 = 0 := by
  rw [lucas_s_sq_mod_eight k hk]
  decide

-- ---------------------------------------------------------------------
-- мост: суб-теорема Люка ⟺ Рамануджана–Нагель (x = s_k, n = k+2)
-- ---------------------------------------------------------------------

/-- |z|² = z² для целых z (через Int.natAbs_sq) -/
lemma natAbs_sq_eq (z : ℤ) : ((z.natAbs : ℤ) ^ 2) = z ^ 2 := Int.natAbs_sq z

/-- ЭКВИВАЛЕНТНОСТЬ условий: s_{2k} = 2^{k+1} − 7 ⟺ s_k² + 7 = 2^{k+2}
(через `lucas_s_sq`: s_k² = s_{2k} + 2^{k+1}).
Это в точности исходное уравнение Рамануджана–Нагеля x² + 7 = 2ⁿ с
x = s_k, n = k + 2 — см. комментарий в начале раздела. -/
lemma lucas_solve_eq_rn (k : ℕ) :
    lucas_s (2 * k) = 2 ^ (k + 1) - 7 ↔ lucas_s k * lucas_s k + 7 = 2 ^ (k + 2) := by
  constructor
  · intro hs
    calc
      lucas_s k * lucas_s k + 7 = lucas_s (2 * k) + 2 ^ (k + 1) + 7 := by rw [lucas_s_sq]
      _ = (2 ^ (k + 1) - 7) + 2 ^ (k + 1) + 7 := by rw [hs]
      _ = 2 * 2 ^ (k + 1) := by ring
      _ = 2 ^ (k + 2) := by
        have hk : k + 2 = (k + 1) + 1 := by omega
        rw [hk, pow_succ]
        ring
  · intro hs
    calc
      lucas_s (2 * k) = (lucas_s (2 * k) + 2 ^ (k + 1)) - 2 ^ (k + 1) := by ring
      _ = lucas_s k * lucas_s k - 2 ^ (k + 1) := by rw [← lucas_s_sq]
      _ = (lucas_s k * lucas_s k + 7) - 2 ^ (k + 1) - 7 := by ring
      _ = 2 ^ (k + 2) - 2 ^ (k + 1) - 7 := by rw [hs]
      _ = 2 ^ (k + 1) - 7 := by
        have hp : (2 : ℤ) ^ (k + 2) = 2 * (2 : ℤ) ^ (k + 1) := by
          have hk : k + 2 = (k + 1) + 1 := by omega
          rw [hk, pow_succ]
          ring
        rw [hp]
        ring

/-- МОСТ (направление ⟸): целевая классификация Рамануджана–Нагеля (гипотеза
hcl, ср. `rnagell_classification` в шапке файла) влечёт суб-теорему Люка
`rn_lucas_solve`: при k ≥ 1 из s_{2k} = 2^{k+1} − 7 (⟺ s_k² + 7 = 2^{k+2} по
`lucas_solve_eq_rn`) число x := |s_k| : ℕ решает x² + 7 = 2^{k+2}, и hcl даёт
k + 2 ∈ {3,4,5,7,15}, т.е. k ∈ {1,2,3,5,13}. -/
lemma rn_lucas_solve_of_classification
    (hcl : ∀ (n x : ℕ), 3 ≤ n → x ^ 2 + 7 = 2 ^ n →
      (n = 3 ∧ x = 1) ∨ (n = 4 ∧ x = 3) ∨ (n = 5 ∧ x = 5) ∨
        (n = 7 ∧ x = 11) ∨ (n = 15 ∧ x = 181)) :
    rn_lucas_solve := by
  intro k hk hs
  let x : ℕ := (lucas_s k).natAbs
  have hsq : lucas_s k * lucas_s k + 7 = 2 ^ (k + 2) := (lucas_solve_eq_rn k).1 hs
  have hx2 : (x : ℤ) ^ 2 = lucas_s k * lucas_s k := by
    dsimp [x]
    have hsq1 : ((lucas_s k).natAbs : ℤ) ^ 2 = (lucas_s k) ^ 2 := Int.natAbs_sq (lucas_s k)
    calc
      ((lucas_s k).natAbs : ℤ) ^ 2 = (lucas_s k) ^ 2 := hsq1
      _ = lucas_s k * lucas_s k := by rw [pow_two]
  have hxint : (x : ℤ) ^ 2 + 7 = (2 : ℤ) ^ (k + 2) := by
    rw [hx2]
    exact hsq
  have hxnat : x ^ 2 + 7 = 2 ^ (k + 2) := by
    exact_mod_cast hxint
  have hk2 : 3 ≤ k + 2 := by omega
  rcases hcl (k + 2) x hk2 hxnat with h | h | h | h | h
  · rcases h with ⟨hn, _⟩
    exact Or.inl (by omega)
  · rcases h with ⟨hn, _⟩
    exact Or.inr (Or.inl (by omega))
  · rcases h with ⟨hn, _⟩
    exact Or.inr (Or.inr (Or.inl (by omega)))
  · rcases h with ⟨hn, _⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · rcases h with ⟨hn, _⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))


open Polynomial

-- ---------------------------------------------------------------------
-- Координатная машинерия: x ∈ 𝓞 K7 = ℤ[ω] как a + b·ω (a b : ℤ);
-- умножение, σ-норма Q7, критерий принадлежности идеалу (ω)
-- (порт стиля witness_p23 с f23→f7: 6 ↦ 2).
-- ---------------------------------------------------------------------

/-- форма a + b·ω в 𝓞 (a b : ℤ) -/
abbrev Oform (a b : ℤ) : 𝓞 K := WitnessP7.int_elem a + WitnessP7.int_elem b * WitnessP7.omega_int

/-- независимость 1 и ω над ℚ (алг-форма) -/
lemma one_omega_indep_rat7 (a b : ℚ)
    (h : algebraMap ℚ K a + algebraMap ℚ K b * omega = 0) : a = 0 ∧ b = 0 := by
  have hsmul : a • (1 : K) + b • omega = 0 := by
    rw [WitnessP7.smul_coord_alg a b]
    exact h
  exact WitnessP7.q_coord_eq_zero hsmul

/-- равенство алг-линейных форм по (1, ω) ⟺ равенство коэффициентов -/
lemma alg_lin_eq_iff7 {u v u' v' : ℚ} :
    algebraMap ℚ K u + algebraMap ℚ K v * omega =
        algebraMap ℚ K u' + algebraMap ℚ K v' * omega ↔
      u = u' ∧ v = v' := by
  constructor
  · intro h
    have hdiff : algebraMap ℚ K (u - u') + algebraMap ℚ K (v - v') * omega = 0 := by
      rw [map_sub, map_sub]
      have h0 : (algebraMap ℚ K u - algebraMap ℚ K u') +
          (algebraMap ℚ K v - algebraMap ℚ K v') * omega = 0 := by
        have hz : algebraMap ℚ K u + algebraMap ℚ K v * omega -
            (algebraMap ℚ K u' + algebraMap ℚ K v' * omega) = 0 := by
          rw [h]
          ring
        convert hz using 1 <;> ring
      exact h0
    rcases one_omega_indep_rat7 (u - u') (v - v') hdiff with ⟨hu, hv⟩
    constructor
    · linarith
    · linarith
  · rintro ⟨hu, hv⟩
    rw [hu, hv]

/-- произведение алг-линейных комбинаций в базисе (1, ω): ω² = ω − 2 -/
lemma mul_linear7 (a b c d : ℚ) :
    (algebraMap ℚ K a + algebraMap ℚ K b * omega) *
        (algebraMap ℚ K c + algebraMap ℚ K d * omega) =
      algebraMap ℚ K (a * c - 2 * b * d) +
        algebraMap ℚ K (a * d + b * c + b * d) * omega := by
  have hz : (X ^ 2 - X + C (2 : ℚ)).eval₂ (algebraMap ℚ K) omega = 0 := by
    rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    simpa using WitnessP7.omega_sq_sub
  have hmod : (C a + C b * X) * (C c + C d * X) =
      C (a * c - 2 * b * d) + C (a * d + b * c + b * d) * X +
        C (b * d) * (X ^ 2 - X + C (2 : ℚ)) := by
    simp only [map_sub, map_add, map_mul]
    ring
  have hT : ((C (b * d)) * (X ^ 2 - X + C (2 : ℚ))).eval₂ (algebraMap ℚ K)
      omega = 0 := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, hz]
    simp
  calc
    (algebraMap ℚ K a + algebraMap ℚ K b * omega) *
        (algebraMap ℚ K c + algebraMap ℚ K d * omega)
        = ((C a + C b * X) * (C c + C d * X)).eval₂ (algebraMap ℚ K) omega := by
          simp [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_C,
            Polynomial.eval₂_X]
    _ = (C (a * c - 2 * b * d) + C (a * d + b * c + b * d) * X).eval₂
          (algebraMap ℚ K) omega := by
          rw [hmod]
          rw [Polynomial.eval₂_add, hT]
          simp
    _ = algebraMap ℚ K (a * c - 2 * b * d) +
        algebraMap ℚ K (a * d + b * c + b * d) * omega := by
          simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
            Polynomial.eval₂_X]

/-- σ-координаты: σ(u + vω) = (u+v) + (−v)·ω -/
lemma sigma7_alg_coord (u v : ℚ) :
    sigma (algebraMap ℚ K u + algebraMap ℚ K v * omega) =
      algebraMap ℚ K (u + v) + algebraMap ℚ K (-v) * omega := by
  simp only [map_add, map_mul, WitnessP7.sigmaRing_algebraMap, sigma_omega_rn]
  rw [mul_sub, mul_one, ← add_sub_assoc, ← map_add, map_neg]
  ring

/-- σ-норма: (u+vω)·σ(u+vω) = u² + uv + 2v² -/
lemma sigma_mul_self7 (u v : ℚ) :
    (algebraMap ℚ K u + algebraMap ℚ K v * omega) *
        sigma (algebraMap ℚ K u + algebraMap ℚ K v * omega) =
      algebraMap ℚ K (u ^ 2 + u * v + 2 * v ^ 2) := by
  rw [sigma7_alg_coord]
  rw [mul_linear7 u v (u + v) (-v)]
  have hω : u * (-v) + v * (u + v) + v * (-v) = 0 := by ring
  rw [hω]
  simp only [map_zero, zero_mul, add_zero]
  congr 1
  ring

/-- int_elem 0 = 0 -/
@[simp] lemma int_elem_zero7 : WitnessP7.int_elem 0 = (0 : 𝓞 K) := by
  apply Subtype.ext
  change algebraMap ℚ K (0 : ℚ) = (0 : K)
  simp

/-- int_elem 1 = 1 -/
@[simp] lemma int_elem_one7 : WitnessP7.int_elem 1 = (1 : 𝓞 K) := by
  apply Subtype.ext
  change algebraMap ℚ K (1 : ℚ) = (1 : K)
  simp

/-- int_elem (−1) = −1 -/
@[simp] lemma int_elem_neg_one7 : WitnessP7.int_elem (-1) = (-1 : 𝓞 K) := by
  apply Subtype.ext
  change algebraMap ℚ K (-1 : ℚ) = (-1 : K)
  rw [map_neg, map_one]

/-- int_elem мультипликативен -/
lemma int_elem_mul7 (a b : ℤ) :
    WitnessP7.int_elem a * WitnessP7.int_elem b = WitnessP7.int_elem (a * b) := by
  apply Subtype.ext
  change algebraMap ℚ K (a : ℚ) * algebraMap ℚ K (b : ℚ) = algebraMap ℚ K (((a * b : ℤ) : ℚ))
  rw [Int.cast_mul]
  rw [map_mul]

/-- int_elem инъективен -/
lemma int_elem_injective : Function.Injective WitnessP7.int_elem := by
  intro a b h
  apply Rat.intCast_injective
  apply rat_cast_injective_K
  simpa using congrArg (fun t : 𝓞 K => (t : K)) h

/-- каст-хелпер ℤ→ℚ: (ac − 2bd) -/
lemma int_cast_prod_sub7 (a b c d : ℤ) :
    ((a : ℚ) * (c : ℚ) - 2 * ((b : ℚ) * (d : ℚ))) = (((a * c - 2 * b * d : ℤ) : ℚ)) := by
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_mul]
  norm_num
  ring

/-- каст-хелпер ℤ→ℚ: (ad + bc + bd) -/
lemma int_cast_prod_sum7 (a b c d : ℤ) :
    ((a : ℚ) * (d : ℚ) + (b : ℚ) * (c : ℚ) + (b : ℚ) * (d : ℚ)) =
      (((a * d + b * c + b * d : ℤ) : ℚ)) := by
  rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul]

/-- умножение координат в 𝓞 = ℤ[ω]:
(a+bω)(c+dω) = (ac−2bd) + (ad+bc+bd)ω -/
lemma coord_mul_int7 (a b c d : ℤ) :
    (WitnessP7.int_elem a + WitnessP7.int_elem b * WitnessP7.omega_int) *
        (WitnessP7.int_elem c + WitnessP7.int_elem d * WitnessP7.omega_int) =
      WitnessP7.int_elem (a * c - 2 * b * d) +
        WitnessP7.int_elem (a * d + b * c + b * d) * WitnessP7.omega_int := by
  apply Subtype.ext
  change ((WitnessP7.int_elem a : K) + (WitnessP7.int_elem b : K) * omega) *
      ((WitnessP7.int_elem c : K) + (WitnessP7.int_elem d : K) * omega) =
    ((WitnessP7.int_elem (a * c - 2 * b * d) : K) +
        WitnessP7.int_elem (a * d + b * c + b * d) * omega : K)
  simp only [WitnessP7.coe_int_elem, WitnessP7.coe_omega_int]
  rw [mul_linear7 (a : ℚ) (b : ℚ) (c : ℚ) (d : ℚ)]
  apply alg_lin_eq_iff7.mpr
  constructor
  · rw [← int_cast_prod_sub7 a b c d]
    ring
  · rw [← int_cast_prod_sum7 a b c d]

/-- ω = Oform 0 1 -/
lemma omegaO_form01 : WitnessP7.omega_int = Oform 0 1 := by
  apply Subtype.ext
  change omega = algebraMap ℚ K (0 : ℚ) + algebraMap ℚ K (1 : ℚ) * omega
  simp

/-- умножение на ω в координатах: ω·(u+vω) = (−2v) + (u+v)ω -/
lemma omega_mul_form (u v : ℤ) :
    WitnessP7.omega_int * Oform u v = Oform (-2 * v) (u + v) := by
  calc
    WitnessP7.omega_int * Oform u v = Oform 0 1 * Oform u v := by
          exact congrArg (fun t : 𝓞 K => t * Oform u v) omegaO_form01
    _ = Oform (-2 * v) (u + v) := by
          rw [coord_mul_int7 0 1 u v]
          rw [show (0 * u - 2 * 1 * v : ℤ) = -2 * v by ring]
          rw [show (0 * v + 1 * u + 1 * v : ℤ) = u + v by ring]

/-- представление элемента 𝓞 в int_elem-форме -/
lemma integral_basis7_internal (x0 : 𝓞 K) : ∃ a b : ℤ, x0 = Oform a b := by
  rcases WitnessP7.integral_basis x0 with ⟨a, b, hx⟩
  refine ⟨a, b, ?_⟩
  apply Subtype.ext
  change (x0 : K) = (WitnessP7.int_elem a : K) + (WitnessP7.int_elem b : K) * omega
  rw [hx]
  simp

/-- равенство форм ⟹ равенство коэффициентов -/
lemma form_eq_of_eq {a b a' b' : ℤ}
    (h : Oform a b = (Oform a' b' : 𝓞 K)) : a = a' ∧ b = b' := by
  have hK : algebraMap ℚ K (a : ℚ) + algebraMap ℚ K (b : ℚ) * omega =
      algebraMap ℚ K (a' : ℚ) + algebraMap ℚ K (b' : ℚ) * omega := by
    simpa using congrArg (fun t : 𝓞 K => (t : K)) h
  rcases (alg_lin_eq_iff7.mp hK) with ⟨haq, hbq⟩
  exact ⟨by exact_mod_cast haq, by exact_mod_cast hbq⟩

/-- квадратичная форма нормы: Q7(u,v) = u² + uv + 2v² -/
def Q7 (u v : ℤ) : ℤ := u ^ 2 + u * v + 2 * v ^ 2

/-- 4·Q7 = (2u+v)² + 7v² -/
lemma Q7_four_sq (u v : ℤ) : 4 * Q7 u v = (2 * u + v) ^ 2 + 7 * v ^ 2 := by
  simp [Q7]
  ring

/-- Q7 ≥ 0 -/
lemma Q7_nonneg (u v : ℤ) : 0 ≤ Q7 u v := by
  have h := Q7_four_sq u v
  have h4 : (0 : ℤ) < 4 := by norm_num
  nlinarith [sq_nonneg (2 * u + v), sq_nonneg v]

/-- σ-норма формы в координатах: x·σ(x) = alg(Q7 u v) -/
lemma sigma_coord_form7 (u v : ℤ) :
    ((WitnessP7.int_elem u + WitnessP7.int_elem v * WitnessP7.omega_int : 𝓞 K) : K) *
        sigma ((WitnessP7.int_elem u + WitnessP7.int_elem v * WitnessP7.omega_int : 𝓞 K) : K) =
      algebraMap ℚ K (((Q7 u v : ℤ) : ℚ)) := by
  change ((WitnessP7.int_elem u : K) + (WitnessP7.int_elem v : K) * omega) *
      sigma ((WitnessP7.int_elem u : K) + (WitnessP7.int_elem v : K) * omega) =
    algebraMap ℚ K (((Q7 u v : ℤ) : ℚ))
  simp only [WitnessP7.coe_int_elem, WitnessP7.coe_omega_int]
  rw [sigma_mul_self7 (u : ℚ) (v : ℚ)]
  congr 1
  simp [Q7]

/-- x·σ(x) = int_elem (Q7 a b) для x = Oform a b -/
lemma sigma_int_mul_coord (x : 𝓞 K) {a b : ℤ} (hx : x = Oform a b) :
    x * WitnessP7.sigma_int x = WitnessP7.int_elem (Q7 a b) := by
  apply Subtype.ext
  change ((x : K) * sigma (x : K)) = algebraMap ℚ K (((Q7 a b : ℤ) : ℚ))
  rw [hx]
  exact sigma_coord_form7 a b

/-- σ_int мультипликативен -/
lemma sigma_int_mul (x y : 𝓞 K) :
    WitnessP7.sigma_int x * WitnessP7.sigma_int y = WitnessP7.sigma_int (x * y) := by
  apply Subtype.ext
  change sigma ((x : K)) * sigma ((y : K)) = sigma ((x : K) * (y : K))
  rw [map_mul]

/-- σ_int сохраняет 1 -/
lemma sigma_int_one : WitnessP7.sigma_int (1 : 𝓞 K) = 1 := by
  apply Subtype.ext
  change sigma (1 : K) = (1 : K)
  exact map_one sigma

/-- 1 − ω = Oform 1 (−1) -/
lemma one_sub_omegaO_form : (1 : 𝓞 K) - WitnessP7.omega_int = Oform 1 (-1) := by
  apply Subtype.ext
  change (1 : K) - omega = algebraMap ℚ K (1 : ℚ) + algebraMap ℚ K (-1 : ℚ) * omega
  simp
  ring

-- ---------------------------------------------------------------------
-- (в),(г): идеал (ω) прост, (ω) ≠ (σ(ω))
-- ---------------------------------------------------------------------

/-- критерий принадлежности идеалу (ω): x ∈ (ω) ⟺ первая координата чётна -/
lemma mem_omI_iff (x : 𝓞 K) :
    x ∈ omI ↔ ∃ a b : ℤ, Even a ∧ x = Oform a b := by
  constructor
  · intro hx
    rcases (Ideal.mem_span_singleton.mp hx) with ⟨c, hc⟩
    rcases integral_basis7_internal c with ⟨u, v, hc'⟩
    refine ⟨-2 * v, u + v, ?_, ?_⟩
    · refine ⟨-v, ?_⟩
      ring
    · calc
        x = WitnessP7.omega_int * c := hc
        _ = WitnessP7.omega_int * Oform u v := by rw [hc']
        _ = Oform (-2 * v) (u + v) := omega_mul_form u v
  · rintro ⟨a, b, ha, hx⟩
    rcases ha with ⟨r, hr⟩
    rw [omI]
    rw [Ideal.mem_span_singleton]
    refine ⟨WitnessP7.int_elem (b + r) + WitnessP7.int_elem (-r) * WitnessP7.omega_int, ?_⟩
    calc
      x = Oform a b := hx
      _ = Oform (r + r) b := by rw [hr]
      _ = WitnessP7.omega_int * Oform (b + r) (-r) := by
            rw [omega_mul_form (b + r) (-r)]
            rw [show (-2 * -r : ℤ) = r + r by ring]
            rw [show ((b + r) + -r : ℤ) = b by ring]

/-- 1 ∉ (ω): первая координата 1 нечётна -/
lemma one_not_mem_omI : (1 : 𝓞 K) ∉ omI := by
  intro hx
  rcases ((mem_omI_iff (1 : 𝓞 K)).mp hx) with ⟨a, b, ha, hx'⟩
  have hone : (1 : 𝓞 K) = Oform 1 0 := by
    apply Subtype.ext
    change (1 : K) = algebraMap ℚ K (1 : ℚ) + algebraMap ℚ K (0 : ℚ) * omega
    simp
  have hc : Oform 1 0 = Oform a b := hone.symm.trans hx'
  rcases (form_eq_of_eq hc) with ⟨ha1, _⟩
  rcases ha with ⟨r, hr⟩
  have hodd : (1 : ℤ) = r + r := by
    simpa [← ha1] using hr
  rw [← two_mul r] at hodd
  omega

/-- 1 − ω ∉ (ω) -/
lemma one_sub_omegaO_not_mem_omI : (1 : 𝓞 K) - WitnessP7.omega_int ∉ omI := by
  intro hx
  rcases ((mem_omI_iff ((1 : 𝓞 K) - WitnessP7.omega_int)).mp hx) with ⟨a, b, ha, hx'⟩
  have hc : Oform 1 (-1) = Oform a b := one_sub_omegaO_form.symm.trans hx'
  rcases (form_eq_of_eq hc) with ⟨ha1, _⟩
  rcases ha with ⟨r, hr⟩
  have hodd : (1 : ℤ) = r + r := by
    simpa [← ha1] using hr
  rw [← two_mul r] at hodd
  omega

/-- (в) идеал (ω) прост: (ω) = (2, ω)-стиль; норма 2 ⟹ прост
(используем критерий чётности первой координаты) -/
lemma omega_ideal_prime : omI.IsPrime := by
  refine ⟨?_, ?_⟩
  · -- (ω) ≠ ⊤
    intro htop
    have : (1 : 𝓞 K) ∈ omI := by
      rw [htop]
      simp
    exact one_not_mem_omI this
  · intro x y hxy
    rcases ((mem_omI_iff (x * y)).mp hxy) with ⟨p, q, hp, hxyf⟩
    rcases integral_basis7_internal x with ⟨a, b, hx⟩
    rcases integral_basis7_internal y with ⟨c, d, hy⟩
    -- x·y = Oform(ac−2bd, ...) = Oform(p, q): координаты равны:
    have heq : (Oform (a * c - 2 * b * d) (a * d + b * c + b * d) : 𝓞 K) = Oform p q := by
      calc
        Oform (a * c - 2 * b * d) (a * d + b * c + b * d)
            = (Oform a b) * (Oform c d) := (coord_mul_int7 a b c d).symm
        _ = x * y := by rw [← hx, ← hy]
        _ = Oform p q := hxyf
    rcases (form_eq_of_eq heq) with ⟨hp1, _⟩
    -- Even (ac − 2bd):
    have hp2 : Even (a * c - 2 * b * d) := by
      rw [hp1]
      exact hp
    -- ac чётно:
    have hp3 : Even (a * c) := by
      rcases hp2 with ⟨r, hr⟩
      refine ⟨r + b * d, ?_⟩
      calc
        a * c = (a * c - 2 * b * d) + 2 * b * d := by ring
        _ = (r + r) + 2 * b * d := by rw [hr]
        _ = (r + b * d) + (r + b * d) := by ring
    by_cases ha : Even a
    · left
      exact ((mem_omI_iff x).mpr ⟨a, b, ha, hx⟩)
    · right
      -- ¬Even c → противоречие с Even (a·c): значит Even c ⟹ y ∈ (ω)
      have hcE : Even c := by
        by_contra hcodd
        rcases Int.even_or_odd a with hae | hao
        · exact ha hae
        rcases Int.even_or_odd c with hce | hco
        · exact hcodd hce
        rcases hp3 with ⟨r, hr⟩
        rcases hao with ⟨ta, hta⟩
        rcases hco with ⟨tc, htc⟩
        have hodd : Odd (a * c) := by
          refine ⟨2 * ta * tc + ta + tc, ?_⟩
          rw [hta, htc]
          ring
        rcases hodd with ⟨s, hs⟩
        rw [hr] at hs
        omega
      exact ((mem_omI_iff y).mpr ⟨c, d, hcE, hy⟩)

/-- (г) (ω) ≠ (σ(ω)): иначе 1 − ω ∈ (ω), но первая координата 1 нечётна -/
lemma omega_not_assoc_sigma : omI ≠ somI := by
  intro h
  have hs : (1 : 𝓞 K) - WitnessP7.omega_int ∈ somI := by
    exact Ideal.mem_span_singleton_self (sigmaOmegaO)
  have : (1 : 𝓞 K) - WitnessP7.omega_int ∈ omI := by
    rw [h]
    exact hs
  exact one_sub_omegaO_not_mem_omI this

-- ---------------------------------------------------------------------
-- (д): единицы 𝓞 K7 = {±1}
-- ---------------------------------------------------------------------

/-- целые a ≥ 0, b ≥ 0, a·b = 1 ⟹ a = 1 -/
lemma eq_one_of_mul_eq_one_of_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b = 1) :
    a = 1 := by
  have ha1 : 1 ≤ a := by
    by_contra h
    have ha0 : a = 0 := by omega
    rw [ha0, zero_mul] at hab
    norm_num at hab
  have hb1 : 1 ≤ b := by
    by_contra h
    have hb0 : b = 0 := by omega
    rw [hb0, mul_zero] at hab
    norm_num at hab
  have hle : a ≤ a * b := by
    calc
      a = a * 1 := by rw [mul_one]
      _ ≤ a * b := mul_le_mul_of_nonneg_left hb1 ha
  have : a ≤ 1 := by
    rwa [hab] at hle
  omega

/-- (д) единицы 𝓞 K7 = {±1}.
Если u — единица, то для x = u и y = u⁻¹: x·σ(x) = Q7-координата, произведение
норм равно 1; Q7 ≥ 0 ⟹ Q7(a,b) = 1 ⟹ (2a+b)² + 7b² = 4 ⟹ b = 0, a = ±1. -/
theorem units_eq_one_neg_one (u : (𝓞 K)ˣ) : u = 1 ∨ u = (-1 : (𝓞 K)ˣ) := by
  let x : 𝓞 K := (u : 𝓞 K)
  let y : 𝓞 K := (↑(u⁻¹) : 𝓞 K)
  have hxy : x * y = (1 : 𝓞 K) := by
    simpa [x, y] using congrArg (fun t : (𝓞 K)ˣ => (t : 𝓞 K)) (mul_inv u)
  rcases integral_basis7_internal x with ⟨a, b, hx⟩
  rcases integral_basis7_internal y with ⟨c, d, hy⟩
  have hQprod : Q7 a b * Q7 c d = 1 := by
    -- (xσx)(yσy) = 1 на уровне 𝓞:
    have h1 : (x * WitnessP7.sigma_int x) * (y * WitnessP7.sigma_int y) = (1 : 𝓞 K) := by
      calc
        (x * WitnessP7.sigma_int x) * (y * WitnessP7.sigma_int y)
            = (x * y) * (WitnessP7.sigma_int x * WitnessP7.sigma_int y) := by ring
        _ = (1 : 𝓞 K) * (WitnessP7.sigma_int x * WitnessP7.sigma_int y) := by rw [hxy]
        _ = WitnessP7.sigma_int x * WitnessP7.sigma_int y := by rw [one_mul]
        _ = WitnessP7.sigma_int (x * y) := by rw [sigma_int_mul]
        _ = WitnessP7.sigma_int (1 : 𝓞 K) := by rw [hxy]
        _ = 1 := sigma_int_one
    have h1' : WitnessP7.int_elem (Q7 a b) * WitnessP7.int_elem (Q7 c d) = (1 : 𝓞 K) := by
      rw [sigma_int_mul_coord x hx, sigma_int_mul_coord y hy] at h1
      exact h1
    have h1'' : WitnessP7.int_elem (Q7 a b * Q7 c d) = WitnessP7.int_elem 1 := by
      rw [← int_elem_mul7]
      simpa [int_elem_one7] using h1'
    exact int_elem_injective h1''
  have hQa : Q7 a b = 1 := by
    exact eq_one_of_mul_eq_one_of_nonneg (Q7_nonneg a b) (Q7_nonneg c d) hQprod
  -- b = 0:
  have hsq : (2 * a + b) ^ 2 + 7 * b ^ 2 = 4 := by
    have h4 : (2 * a + b) ^ 2 + 7 * b ^ 2 = 4 * Q7 a b := (Q7_four_sq a b).symm
    rw [hQa] at h4
    norm_num at h4
    exact h4
  have hb0 : b = 0 := by
    by_contra hb
    have hb2p : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    have hb2ge : (1 : ℤ) ≤ b ^ 2 := by omega
    have hle4 : 7 * b ^ 2 ≤ 4 := by nlinarith [hsq, sq_nonneg (2 * a + b)]
    nlinarith
  have ha2 : a ^ 2 = 1 := by
    have : Q7 a 0 = 1 := by simpa [hb0] using hQa
    simpa [Q7] using this
  rcases (sq_eq_one_iff.mp ha2) with ha1 | ha1
  · left
    apply Units.ext
    have : x = (1 : 𝓞 K) := by
      rw [hx, ha1, hb0]
      unfold Oform
      rw [int_elem_one7, int_elem_zero7, zero_mul, add_zero]
    simpa [x] using this
  · right
    apply Units.ext
    have : x = (-1 : 𝓞 K) := by
      rw [hx, ha1, hb0]
      unfold Oform
      rw [int_elem_neg_one7, int_elem_zero7, zero_mul, add_zero]
    simpa [x] using this
end Rnagell

-- =========================================================================
-- ФИНАЛЬНЫЕ СЕКЦИИ (08.09.2026): чётный случай, Люка-свидетели, ассемблер
-- =========================================================================

/-!
## Финальные секции rnagell_lean.lean (0 sorry, rc=0)

Добавлено ниже:
  1. `rn_even_classification` — ЧЁТНЫЙ СЛУЧАЙ БЕЗУСЛОВНО:
     n ≥ 3, n чётно, x² + 7 = 2ⁿ ⟹ n = 4 ∧ x = 3.
     Доказательство: n = 2m; из x² = 2^{2m} − 7 следует x < 2^m, и тогда
     (2^m − x)·(2^m + x) = 2^{2m} − x² = 7; оба множителя — положительные
     целые, произведение 7 = 1·7 ⟹ 2^m − x = 1, 2^m + x = 7 ⟹ m = 2, x = 3.
     (Единственное чётное решение (n,x) = (4,3); знак x = −3 отвечает
     симметрии x ↦ −x в ℤ-версии уравнения — `rn_solution_neg`.)
  2. `lucas_s_twenty_six`, `lucas_s_double_of_list` — вычислимые свидетели
     s_{2k} = 2^{k+1} − 7 для k ∈ {1,2,3,5,13}: s₂ = −3 = 2² − 7,
     s₄ = 1 = 2³ − 7, s₆ = 9 = 2⁴ − 7, s₁₀ = 57 = 2⁶ − 7,
     s₂₆ = 16377 = 2¹⁴ − 7 (это ровно решения Р-Н: n = k+2, x = |s_k|).
  3. `lucas_cond_of_sq` — мост: s_k² = 2^{k+2} − 7 ⟹ s_{2k} = 2^{k+1} − 7
     (через тождество `lucas_s_sq`).
   4. `rnagell_classification_of_lucas` и `rnagell_classification_of_lucas_prop` —
      АССЕМБЛЕР классификации: из двух гипотез
        • `rn_lucas_reduction` — редукция шага 4 (x = ±s_{n−2}) и
        • `rn_lucas_solve` — суб-теорема Люка (s_{2k} = 2^{k+1} − 7
          ⟹ k ∈ {1,2,3,5,13})
      следует полная классификация Рамануджана–Нагеля:
      n ∈ {3,4,5,7,15}, x ∈ {1,3,5,11,181}.
   5. МОСТ (4): `rn_lucas_reduction_of_ideal` — если доказана ИДЕАЛЬНАЯ редукция
      `rn_ideal_reduction` (α = ±ω^{n−2} или ±σ(ω)^{n−2} в 𝓞 K7), то x = ±s_{n−2}
      (след-редукция `rn_lucas_reduction`). Ядро: `trace_of_alpha_form`
      (α + σ(α) = 2k+1 = x, а для форм α = ±ω^m, ±(1−ω)^m сумма равна
      ±(ω^m + (1−ω)^m) = ±s_m по `lucas_s_eq_trace`), `alpha_K_plus_sigma`,
      `sigma_one_sub_omega`; комбинированный ассемблер
      `rnagell_classification_of_ideal`: rn_ideal_reduction + rn_lucas_solve
      ⟹ полная классификация.
Открытыми остаются (см. шапку файла): формализация идеальной редукции
`rn_ideal_reduction` (ПИД/класс-группа-машинерия над (ω), (σ(ω)) в 𝓞 K7:
из (α)·(σ(α)) = (2)^{n−2} = (ω)^{n−2}(σ(ω))^{n−2} и взаимной простоты (α),(σ(α))
нужно вывести (α) = (ω)^{n−2} или (σ(ω))^{n−2}; кирпичи (а)–(д) уже доказаны:
`span_two_eq_omega_ideals`, `omega_ideal_prime`, `omega_not_assoc_sigma`,
`alpha_coprime_sigma_of_eq`, `units_eq_one_neg_one`) и суб-теорема Люка
`rn_lucas_solve` (2-адический/LTE-анализ; эквивалентна самой классификации —
`rn_lucas_solve_of_classification`, обратное направление даёт ассемблер (3)+(5)).
-/

namespace Rnagell
/-- (x:ℤ)² = (c:ℤ)² при x,c : ℕ ⟹ x = c (обе стороны неотрицательны) -/
lemma nat_eq_of_cast_sq {x c : ℕ} (h : (x : ℤ) ^ 2 = (c : ℤ) ^ 2) : x = c := by
  have hd : (x : ℤ) ^ 2 - (c : ℤ) ^ 2 = 0 := by linarith
  have hz : ((x : ℤ) - (c : ℤ)) * ((x : ℤ) + (c : ℤ)) = 0 := by
    calc
      ((x : ℤ) - (c : ℤ)) * ((x : ℤ) + (c : ℤ)) = (x : ℤ) ^ 2 - (c : ℤ) ^ 2 := by ring
      _ = 0 := hd
  have hx0 : 0 ≤ (x : ℤ) := by exact_mod_cast (Nat.zero_le x)
  have hc0 : 0 ≤ (c : ℤ) := by exact_mod_cast (Nat.zero_le c)
  rcases mul_eq_zero.mp hz with hx | hx
  · exact_mod_cast (by linarith : (x : ℤ) = (c : ℤ))
  · exact_mod_cast (by linarith : (x : ℤ) = (c : ℤ))

/-- произведение двух натуральных чисел равно 7: (1,7) или (7,1) -/
lemma nat_pair_prod_seven {a b : ℕ} (hab : a * b = 7) :
    (a = 1 ∧ b = 7) ∨ (a = 7 ∧ b = 1) := by
  have ha_le : a ≤ 7 := by
    have hb1 : 1 ≤ b := by
      by_contra hb0
      have hb : b = 0 := by omega
      rw [hb, mul_zero] at hab
      norm_num at hab
    calc
      a = a * 1 := by rw [mul_one]
      _ ≤ a * b := Nat.mul_le_mul_left a hb1
      _ = 7 := hab
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have ha : a = 0 := by omega
    rw [ha, zero_mul] at hab
    norm_num at hab
  interval_cases a <;> omega

/-- произведение двух положительных целых равно 7: (1,7) или (7,1) -/
lemma int_pair_prod_seven {a b : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a * b = 7) :
    (a = 1 ∧ b = 7) ∨ (a = 7 ∧ b = 1) := by
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  let u : ℕ := Int.toNat a
  let v : ℕ := Int.toNat b
  have hu : (u : ℤ) = a := by dsimp [u]; exact Int.toNat_of_nonneg ha0
  have hv : (v : ℤ) = b := by dsimp [v]; exact Int.toNat_of_nonneg hb0
  have huv : u * v = 7 := by
    have hz : (u : ℤ) * (v : ℤ) = 7 := by
      rw [hu, hv]
      exact hab
    exact_mod_cast hz
  rcases nat_pair_prod_seven huv with h | h
  · left
    constructor
    · rw [← hu]
      exact_mod_cast h.1
    · rw [← hv]
      exact_mod_cast h.2
  · right
    constructor
    · rw [← hu]
      exact_mod_cast h.1
    · rw [← hv]
      exact_mod_cast h.2

-- ---------------------------------------------------------------------
-- (1) ЧЁТНЫЙ СЛУЧАЙ — БЕЗУСЛОВНО
-- ---------------------------------------------------------------------

/-- ЧЁТНЫЙ СЛУЧАЙ Рамануджана–Нагеля (безусловно):
n ≥ 3, n чётно, x² + 7 = 2ⁿ ⟹ n = 4 и x = 3.
n = 2m ⟹ x² = 2^{2m} − 7 < 2^{2m} ⟹ x < 2^m; тогда оба целых числа
2^m − x и 2^m + x положительны и (2^m − x)·(2^m + x) = 2^{2m} − x² = 7;
произведение 7 = 1·7 ⟹ 2^m − x = 1, 2^m + x = 7 ⟹ m = 2, x = 3. -/
theorem rn_even_classification (n x : ℕ) (hn : 3 ≤ n) (heven : Even n)
    (h : x ^ 2 + 7 = 2 ^ n) : n = 4 ∧ x = 3 := by
  rcases heven with ⟨m, hm0⟩
  have hm : n = 2 * m := by omega
  have hm2 : 2 ≤ m := by omega
  let X : ℤ := (x : ℤ)
  let A : ℤ := (2 : ℤ) ^ m
  have hX0 : 0 ≤ X := by
    dsimp [X]
    exact_mod_cast (Nat.zero_le x)
  have hA0 : 0 ≤ A := by
    dsimp [A]
    exact pow_nonneg (by norm_num : 0 ≤ (2 : ℤ)) m
  -- уравнение на уровне ℤ: X² + 7 = A²
  have hzc : X ^ 2 + 7 = A ^ 2 := by
    dsimp [X, A]
    have hz0 : (x : ℤ) ^ 2 + 7 = (2 : ℤ) ^ n := by
      exact_mod_cast h
    rw [hm] at hz0
    rw [show 2 * m = m * 2 by omega] at hz0
    rw [pow_mul] at hz0
    simpa using hz0
  have hz : X ^ 2 = A ^ 2 - 7 := by linarith
  -- X < A: иначе A² ≤ X² = A² − 7 (противоречие)
  have hXltA : X < A := by
    by_contra hng
    have hle : A ≤ X := le_of_not_gt hng
    have hsq : A ^ 2 ≤ X ^ 2 := by
      simpa [pow_two] using (mul_le_mul hle hle hA0 hX0)
    nlinarith
  have ha1 : 1 ≤ A - X := by linarith
  have hA4 : 4 ≤ A := by
    dsimp [A]
    have hp : (2 : ℤ) ^ 2 ≤ (2 : ℤ) ^ m := by
      exact pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℤ)) hm2
    norm_num at hp
    exact hp
  have hb1 : 1 ≤ A + X := by nlinarith
  have hprod : (A - X) * (A + X) = 7 := by
    calc
      (A - X) * (A + X) = A ^ 2 - X ^ 2 := by ring
      _ = 7 := by linarith
  have hcls := int_pair_prod_seven ha1 hb1 hprod
  rcases hcls with h1 | h2
  · -- 2^m − x = 1, 2^m + x = 7
    rcases h1 with ⟨hm1, h7⟩
    have hAeq : A = 4 := by linarith
    have hXeq : X = 3 := by linarith
    have hm_le : m ≤ 2 := by
      by_contra hng2
      have h3m : 3 ≤ m := by omega
      have hp : (2 : ℤ) ^ 3 ≤ (2 : ℤ) ^ m :=
        pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℤ)) h3m
      dsimp [A] at hAeq
      rw [hAeq] at hp
      norm_num at hp
    constructor
    · omega
    · have hx3 : (x : ℤ) = (3 : ℤ) := by
        dsimp [X] at hXeq
        exact hXeq
      exact_mod_cast hx3
  · -- 2^m + x = 1 невозможно: 4 ≤ 2^m, 0 ≤ x
    exfalso
    rcases h2 with ⟨h7, h1b⟩
    linarith

-- ---------------------------------------------------------------------
-- (2) Люка-свидетели: s_{2k} = 2^{k+1} − 7 для k ∈ {1,2,3,5,13}
-- ---------------------------------------------------------------------

/-- s₂₆ = 16377 (нужно для k = 13: s_{2·13} = 2¹⁴ − 7 = 16384 − 7) -/
lemma lucas_s_twenty_six : lucas_s 26 = 16377 := by norm_num [lucas_s]

/-- k ∈ {1,2,3,5,13} ⟹ s_{2k} = 2^{k+1} − 7 (вычислимые свидетели) -/
theorem lucas_s_double_of_list (k : ℕ)
    (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 13) :
    lucas_s (2 * k) = 2 ^ (k + 1) - 7 := by
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · norm_num [lucas_s]
  · norm_num [lucas_s]
  · norm_num [lucas_s]
  · norm_num [lucas_s]
  · rw [show 2 * 13 = 26 by norm_num]
    rw [lucas_s_twenty_six]
    norm_num

-- ---------------------------------------------------------------------
-- (3) АССЕМБЛЕР: редукция + суб-теорема Люка ⟹ классификация
-- ---------------------------------------------------------------------

/-- мост: s_k² = 2^{k+2} − 7 ⟹ s_{2k} = 2^{k+1} − 7
(через `lucas_s_sq`: s_k² = s_{2k} + 2^{k+1}; 2^{k+2} = 2·2^{k+1}) -/
lemma lucas_cond_of_sq (k : ℕ) (hs : (lucas_s k) ^ 2 = (2 : ℤ) ^ (k + 2) - 7) :
    lucas_s (2 * k) = (2 : ℤ) ^ (k + 1) - 7 := by
  have hssq := lucas_s_sq k
  have hs2 : lucas_s k * lucas_s k = (2 : ℤ) ^ (k + 2) - 7 := by
    simpa [pow_two] using hs
  have hpow2 : (2 : ℤ) ^ (k + 2) = (2 : ℤ) * (2 : ℤ) ^ (k + 1) := by
    rw [show k + 2 = (k + 1) + 1 by omega]
    rw [pow_succ]
    ring
  linarith

/-- ГЛАВНЫЙ АССЕМБЛЕР: из идеальной редукции (`rn_lucas_reduction`:
x = ±s_{n−2}, план шага 4 — идеальная теория в 𝓞 K7) и суб-теоремы Люка
(`rn_lucas_solve`) следует полная классификация Рамануджана–Нагеля. -/
theorem rnagell_classification_of_lucas (hred : rn_lucas_reduction)
    (hsolve : rn_lucas_solve) (n x : ℕ) (hn : 3 ≤ n)
    (h : x ^ 2 + 7 = 2 ^ n) :
    (n = 3 ∧ x = 1) ∨ (n = 4 ∧ x = 3) ∨ (n = 5 ∧ x = 5) ∨
      (n = 7 ∧ x = 11) ∨ (n = 15 ∧ x = 181) := by
  let k : ℕ := n - 2
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hk2 : n = k + 2 := by dsimp [k]; omega
  -- редукция: x = ±s_k, k = n − 2 ⟹ (x:ℤ)² = (lucas_s k)²
  have hx2 : (x : ℤ) ^ 2 = (lucas_s k) ^ 2 := by
    rcases hred n x hn h with hx | hx
    · calc
        (x : ℤ) ^ 2 = (lucas_s (n - 2)) ^ 2 := by rw [hx]
        _ = (lucas_s k) ^ 2 := by rw [show n - 2 = k by rfl]
    · calc
        (x : ℤ) ^ 2 = (lucas_s (n - 2)) ^ 2 := by
          rw [hx]
          ring
        _ = (lucas_s k) ^ 2 := by rw [show n - 2 = k by rfl]
  -- уравнение в ℤ: (x:ℤ)² = 2ⁿ − 7
  have hzc : (x : ℤ) ^ 2 + 7 = (2 : ℤ) ^ n := by exact_mod_cast h
  have hz : (x : ℤ) ^ 2 = (2 : ℤ) ^ n - 7 := by linarith
  -- s_k² = 2^{k+2} − 7, т.е. s_{2k} = 2^{k+1} − 7
  have hs : (lucas_s k) ^ 2 = (2 : ℤ) ^ (k + 2) - 7 := by
    calc
      (lucas_s k) ^ 2 = (x : ℤ) ^ 2 := hx2.symm
      _ = (2 : ℤ) ^ n - 7 := hz
      _ = (2 : ℤ) ^ (k + 2) - 7 := by rw [hk2]
  have hcond : lucas_s (2 * k) = (2 : ℤ) ^ (k + 1) - 7 := lucas_cond_of_sq k hs
  rcases hsolve k hk1 hcond with hk1v | hk2v | hk3v | hk5v | hk13v
  · refine Or.inl ⟨?_, ?_⟩
    · omega
    · have hx2c : (x : ℤ) ^ 2 = (1 : ℤ) ^ 2 := by
        simpa [hk1v, lucas_s_one] using hx2
      exact nat_eq_of_cast_sq hx2c
  · refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · omega
    · have hx2c : (x : ℤ) ^ 2 = (3 : ℤ) ^ 2 := by
        simpa [hk2v, lucas_s_two] using hx2
      exact nat_eq_of_cast_sq hx2c
  · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
    · omega
    · have hx2c : (x : ℤ) ^ 2 = (5 : ℤ) ^ 2 := by
        simpa [hk3v, lucas_s_three] using hx2
      exact nat_eq_of_cast_sq hx2c
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)))
    · omega
    · have hx2c : (x : ℤ) ^ 2 = (11 : ℤ) ^ 2 := by
        simpa [hk5v, lucas_s_five] using hx2
      exact nat_eq_of_cast_sq hx2c
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩)))
    · omega
    · have hx2c : (x : ℤ) ^ 2 = (181 : ℤ) ^ 2 := by
        simpa [hk13v, lucas_s_thirteen] using hx2
      exact nat_eq_of_cast_sq hx2c

/-- Проп-версия ассемблера: редукция + суб-теорема Люка ⟹ классификация -/
theorem rnagell_classification_of_lucas_prop (hred : rn_lucas_reduction)
    (hsolve : rn_lucas_solve) :
    ∀ (n x : ℕ), 3 ≤ n → x ^ 2 + 7 = 2 ^ n →
      (n = 3 ∧ x = 1) ∨ (n = 4 ∧ x = 3) ∨ (n = 5 ∧ x = 5) ∨
        (n = 7 ∧ x = 11) ∨ (n = 15 ∧ x = 181) := by
  intro n x hn h
  exact rnagell_classification_of_lucas hred hsolve n x hn h

-- ---------------------------------------------------------------------
-- (4) МОСТ идеальной редукции к следу: rn_ideal_reduction ⟹ rn_lucas_reduction
-- Математика: если α = k + ω = ±ω^m (или ±σ(ω)^m) как элемент 𝓞 K7
-- (m = n − 2), то x = 2k+1 = α + σ(α) = ±(ω^m + σ(ω)^m) = ±s_m
-- (`lucas_s_eq_trace`); знаки: α = −ω^m даёт x = −s_m и т.д.
-- ---------------------------------------------------------------------

/-- σ(1 − ω) = ω (σ инволютивно на ω) -/
lemma sigma_one_sub_omega : sigma (1 - omega) = omega := by
  rw [map_sub, map_one, sigma_omega_rn]
  ring

/-- сумма α + σ(α) для α = k + ω ∈ K равна 2k+1 (в K) -/
lemma alpha_K_plus_sigma (k : ℕ) :
    ((2 * k + 1 : ℕ) : K) = ((k : K) + omega) + sigma ((k : K) + omega) := by
  rw [map_add, sigma_nat_rn, sigma_omega_rn]
  push_cast
  ring

/-- α = k + ω ∈ 𝓞 равно одной из четырёх форм ±ω^m, ±σ(ω)^m
⟹ (2k+1 : K) = ±(lucas_s m : ℤ-вложенное) в K.
(Ключевой счёт следа: α + σ(α) = 2k+1, а для форм α = ±ω^m, ±(1−ω)^m
сумма α + σ(α) равна ±(ω^m + (1−ω)^m) = ±s_m.) -/
lemma trace_of_alpha_form (k m : ℕ)
    (hα : alpha_int k = omegaO ^ m ∨ alpha_int k = -omegaO ^ m ∨
      alpha_int k = sigmaOmegaO ^ m ∨ alpha_int k = -sigmaOmegaO ^ m) :
    ((2 * k + 1 : ℕ) : K) = ((lucas_s m : ℤ) : K) ∨
      ((2 * k + 1 : ℕ) : K) = -((lucas_s m : ℤ) : K) := by
  rcases hα with hα1 | hα2 | hα3 | hα4
  · -- α = ω^m ⟹ x = s_m
    left
    have hαK : (k : K) + omega = omega ^ m := by
      have hc := congrArg (fun t : 𝓞 K => (t : K)) hα1
      simpa [omegaO, coe_pow_O, coe_alpha_int] using hc
    have hs := congrArg sigma hαK
    calc
      ((2 * k + 1 : ℕ) : K) = ((k : K) + omega) + sigma ((k : K) + omega) :=
        alpha_K_plus_sigma k
      _ = omega ^ m + (sigma omega) ^ m := by
        rw [hαK, map_pow]
      _ = ((lucas_s m : ℤ) : K) := by
        rw [← lucas_s_eq_trace m]
  · -- α = −ω^m ⟹ x = −s_m
    right
    have hαK : (k : K) + omega = -(omega ^ m) := by
      have hc := congrArg (fun t : 𝓞 K => (t : K)) hα2
      simpa [omegaO, coe_pow_O, coe_alpha_int] using hc
    have hs := congrArg sigma hαK
    calc
      ((2 * k + 1 : ℕ) : K) = ((k : K) + omega) + sigma ((k : K) + omega) :=
        alpha_K_plus_sigma k
      _ = -(omega ^ m + (sigma omega) ^ m) := by
        rw [hαK, map_neg, map_pow]
        ring
      _ = -((lucas_s m : ℤ) : K) := by
        rw [← lucas_s_eq_trace m]
  · -- α = σ(ω)^m = (1−ω)^m ⟹ x = s_m
    left
    have hαK : (k : K) + omega = (1 - omega) ^ m := by
      have hc := congrArg (fun t : 𝓞 K => (t : K)) hα3
      simpa [sigmaOmegaO, coe_pow_O, coe_alpha_int] using hc
    have hs := congrArg sigma hαK
    calc
      ((2 * k + 1 : ℕ) : K) = ((k : K) + omega) + sigma ((k : K) + omega) :=
        alpha_K_plus_sigma k
      _ = (1 - omega) ^ m + omega ^ m := by
        rw [hαK, map_pow, sigma_one_sub_omega]
      _ = ((lucas_s m : ℤ) : K) := by
        rw [← sigma_omega_rn]
        rw [add_comm]
        rw [← lucas_s_eq_trace m]
  · -- α = −σ(ω)^m ⟹ x = −s_m
    right
    have hαK : (k : K) + omega = -((1 - omega) ^ m) := by
      have hc := congrArg (fun t : 𝓞 K => (t : K)) hα4
      simpa [sigmaOmegaO, coe_pow_O, coe_alpha_int] using hc
    have hs := congrArg sigma hαK
    calc
      ((2 * k + 1 : ℕ) : K) = ((k : K) + omega) + sigma ((k : K) + omega) :=
        alpha_K_plus_sigma k
      _ = -((1 - omega) ^ m + omega ^ m) := by
        rw [hαK, map_neg, map_pow, sigma_one_sub_omega]
        ring
      _ = -((lucas_s m : ℤ) : K) := by
        rw [← sigma_omega_rn]
        rw [add_comm]
        rw [← lucas_s_eq_trace m]

/-- МОСТ: идеальная редукция (rn_ideal_reduction: α = ±ω^{n−2} или
±σ(ω)^{n−2} в 𝓞 K7) влечёт след-редукцию rn_lucas_reduction
(x = ±s_{n−2}). -/
theorem rn_lucas_reduction_of_ideal (hred : rn_ideal_reduction) :
    rn_lucas_reduction := by
  intro n x hn h
  rcases rn_x_odd n x hn h with ⟨k, hk⟩
  have h' : (2 * k + 1) ^ 2 + 7 = 2 ^ n := by
    rw [hk] at h
    exact h
  have hid := hred n k hn h'
  have htr := trace_of_alpha_form k (n - 2) hid
  rcases htr with htr | htr
  · left
    apply int_cast_injective_K
    simpa [hk] using htr
  · right
    apply int_cast_injective_K
    simpa [hk] using htr

/-- Комбинированный ассемблер: если доказана ИДЕАЛЬНАЯ редукция
(`rn_ideal_reduction`) и суб-теорема Люка (`rn_lucas_solve`), то
классификация Рамануджана–Нагеля следует (мост (4) + ассемблер (3)). -/
theorem rnagell_classification_of_ideal (hred : rn_ideal_reduction)
    (hsolve : rn_lucas_solve) :
    ∀ (n x : ℕ), 3 ≤ n → x ^ 2 + 7 = 2 ^ n →
      (n = 3 ∧ x = 1) ∨ (n = 4 ∧ x = 3) ∨ (n = 5 ∧ x = 5) ∨
        (n = 7 ∧ x = 11) ∨ (n = 15 ∧ x = 181) := by
  exact rnagell_classification_of_lucas_prop (rn_lucas_reduction_of_ideal hred) hsolve

end Rnagell

namespace Rnagell

-- =========================================================================
-- ДОКАЗАТЕЛЬСТВО `rn_ideal_reduction` (добавлено 08.09.2026; 0 sorry)
-- Элементная индукция в 𝓞 K7 (без UFD-машинерии; кирпичи файла):
--   • two_eq_omega_mul_sigma:     ω·σ(ω) = 2 в 𝓞;
--   • omega_ideal_prime:          (ω) — простой идеал (евклидов шаг);
--   • alpha_coprime_sigma_of_eq:  (α) + (σ(α)) = ⊤ (взаимная простота);
--   • units_eq_one_neg_one:       единицы 𝓞 K7 = {±1}.
-- Схема: для A = α = k + ω: A·σ(A) = 2^m (alpha_int_norm_two_pow) и
-- Безу 1 = u·A + v·σ(A) (из взаимной простоты). Общая лемма (индукция
-- по m): если A·σ(A) = 2^m и (A, σ(A)) взаимно просты по Безу, то
-- A = ±ω^m или A = ±σ(ω)^m. Шаг (m ↦ m+1): ω | A·σ(A) = 2^{m+1};
-- (ω) прост ⟹ ω | A или ω | σ(A). Случай ω | A: A = ω·C, тогда
-- C·σ(C) = 2^m (сокращение на 2 в области 𝓞) и Безу для (C, σ(C));
-- индукция по C; смешанный исход C = ±σ(ω)^m при m ≥ 1 невозможен
-- (σ(ω) | A ⟹ ω | σ(A), а ω делит и A, и σ(A) ⟹ 1 ∈ (ω)). Случай
-- ω | σ(A) симметричен: применяем шаг к σ(A) (σ² = id) и сопрягаем.
-- =========================================================================

/-- σ² = id на алг-линейных формах (1, ω) -/
lemma sigma_sq_alg_form (u v : ℚ) :
    sigma (sigma (algebraMap ℚ K u + algebraMap ℚ K v * omega)) =
      algebraMap ℚ K u + algebraMap ℚ K v * omega := by
  calc
    sigma (sigma (algebraMap ℚ K u + algebraMap ℚ K v * omega))
        = sigma (algebraMap ℚ K (u + v) + algebraMap ℚ K (-v) * omega) := by
          rw [sigma7_alg_coord u v]
    _ = algebraMap ℚ K ((u + v) + -v) + algebraMap ℚ K (-(-v)) * omega := by
          rw [sigma7_alg_coord (u + v) (-v)]
    _ = algebraMap ℚ K u + algebraMap ℚ K v * omega := by
          have h1 : (u + v) + -v = u := by ring
          have h2 : -(-v) = v := by ring
          rw [h1, h2]

/-- σ² = id на K7 (следствие базиса (1, ω) над ℚ) -/
lemma sigmaRing_sq (x : K) : WitnessP7.sigmaRing (WitnessP7.sigmaRing x) = x := by
  rcases WitnessP7.coord_two x with ⟨u, v, hx⟩
  rw [hx]
  rw [WitnessP7.smul_coord_alg u v]
  exact sigma_sq_alg_form u v

/-- σ² = id на 𝓞 K7 -/
lemma sigma_int_sq (x : 𝓞 K) : WitnessP7.sigma_int (WitnessP7.sigma_int x) = x := by
  apply Subtype.ext
  change WitnessP7.sigmaRing (WitnessP7.sigmaRing (x : K)) = (x : K)
  exact sigmaRing_sq (x : K)

/-- σ_int мультипликативен по степеням: σ(x^j) = (σx)^j -/
lemma sigma_int_pow (x : 𝓞 K) (j : ℕ) :
    WitnessP7.sigma_int (x ^ j) = (WitnessP7.sigma_int x) ^ j := by
  induction j with
  | zero =>
      simp [sigma_int_one]
  | succ j ih =>
      calc
        WitnessP7.sigma_int (x ^ (j + 1)) = WitnessP7.sigma_int (x ^ j * x) := by
          rw [pow_succ]
        _ = (WitnessP7.sigma_int (x ^ j)) * WitnessP7.sigma_int x := by
          rw [← sigma_int_mul]
        _ = (WitnessP7.sigma_int x) ^ j * WitnessP7.sigma_int x := by
          rw [ih]
        _ = (WitnessP7.sigma_int x) ^ (j + 1) := by
          rw [pow_succ]

/-- σ_int(−x) = −σ_int x -/
lemma sigma_int_neg (x : 𝓞 K) : WitnessP7.sigma_int (-x) = -WitnessP7.sigma_int x := by
  apply Subtype.ext
  change WitnessP7.sigmaRing (-(x : K)) = -WitnessP7.sigmaRing (x : K)
  exact map_neg (WitnessP7.sigmaRing) (x : K)

/-- σ(ω) = 1 − ω как элемент 𝓞 -/
lemma sigma_int_omegaO : WitnessP7.sigma_int omegaO = sigmaOmegaO := by
  apply Subtype.ext
  change WitnessP7.sigmaRing omega = (1 : K) - omega
  exact WitnessP7.sigmaRing_omega

/-- σ(σ(ω)) = ω в 𝓞 -/
lemma sigma_int_sigmaOmegaO : WitnessP7.sigma_int sigmaOmegaO = omegaO := by
  apply Subtype.ext
  change WitnessP7.sigmaRing (1 - omega) = omega
  rw [map_sub, map_one, WitnessP7.sigmaRing_omega]
  ring

/-- (2 : 𝓞 K) ≠ 0 -/
lemma two_ne_zero_O : (2 : 𝓞 K) ≠ 0 := by
  intro h
  have hc := congrArg (fun t : 𝓞 K => (t : K)) h
  have : (2 : K) = 0 := by simpa using hc
  exact two_ne_zero_K this

/-- евклидов шаг: ω — простой элемент (dvd-форма) -/
lemma omegaO_prime_dvd {x y : 𝓞 K} (h : omegaO ∣ x * y) : omegaO ∣ x ∨ omegaO ∣ y := by
  have hmem : x * y ∈ omI := (Ideal.mem_span_singleton).2 h
  rcases omega_ideal_prime.2 hmem with hx | hy
  · exact Or.inl ((Ideal.mem_span_singleton).1 hx)
  · exact Or.inr ((Ideal.mem_span_singleton).1 hy)

/-- ω ∣ 2^{j+1} (так как 2 = ω·σ(ω)) -/
lemma omegaO_dvd_two_pow (j : ℕ) : omegaO ∣ (2 : 𝓞 K) ^ (j + 1) := by
  refine ⟨sigmaOmegaO * (2 : 𝓞 K) ^ j, ?_⟩
  calc
    (2 : 𝓞 K) ^ (j + 1) = (2 : 𝓞 K) * (2 : 𝓞 K) ^ j := by rw [pow_succ']
    _ = (omegaO * sigmaOmegaO) * (2 : 𝓞 K) ^ j := by rw [← two_eq_omega_mul_sigma]
    _ = omegaO * (sigmaOmegaO * (2 : 𝓞 K) ^ j) := by ring

/-- если ω делит и A, и σ(A), то Безу-единица 1 лежит в (ω) — противоречие -/
lemma not_omegaO_dvd_coprime {A : 𝓞 K}
    (hωA : omegaO ∣ A) (hωσ : omegaO ∣ WitnessP7.sigma_int A)
    (hcop : ∃ u v : 𝓞 K, u * A + v * WitnessP7.sigma_int A = 1) : False := by
  have hAm : A ∈ omI := (Ideal.mem_span_singleton).2 hωA
  have hσm : WitnessP7.sigma_int A ∈ omI := (Ideal.mem_span_singleton).2 hωσ
  rcases hcop with ⟨u, v, huv⟩
  have h1m : (1 : 𝓞 K) ∈ omI := by
    have hu' : u * A ∈ omI := Ideal.mul_mem_left omI u hAm
    have hv' : v * WitnessP7.sigma_int A ∈ omI := Ideal.mul_mem_left omI v hσm
    have hsum : u * A + v * WitnessP7.sigma_int A ∈ omI := by
      exact Ideal.add_mem omI hu' hv'
    rw [huv] at hsum
    exact hsum
  exact one_not_mem_omI h1m

/-- Безу-комбинация из взаимной простоты главных идеалов:
(a) + (b) = ⊤ ⟹ ∃ u v, u·a + v·b = 1 -/
lemma bezout_of_span_top {a b : 𝓞 K}
    (h : Ideal.span ({a} : Set (𝓞 K)) ⊔ Ideal.span ({b} : Set (𝓞 K)) = ⊤) :
    ∃ u v : 𝓞 K, u * a + v * b = 1 := by
  have h1 : (1 : 𝓞 K) ∈ Ideal.span ({a} : Set (𝓞 K)) ⊔ Ideal.span ({b} : Set (𝓞 K)) := by
    rw [h]
    simp
  rcases (Submodule.mem_sup.mp h1) with ⟨x, hx, y, hy, hxy⟩
  rcases (Ideal.mem_span_singleton.mp hx) with ⟨u, hu⟩
  rcases (Ideal.mem_span_singleton.mp hy) with ⟨v, hv⟩
  refine ⟨u, v, ?_⟩
  calc
    u * a + v * b = a * u + b * v := by ring
    _ = x + y := by rw [← hu, ← hv]
    _ = 1 := hxy

/-- четыре целевые формы: ±ω^j, ±σ(ω)^j -/
def four_form (C : 𝓞 K) (j : ℕ) : Prop :=
  C = omegaO ^ j ∨ C = -omegaO ^ j ∨ C = sigmaOmegaO ^ j ∨ C = -sigmaOmegaO ^ j

/-- база индукции: A·σ(A) = 1 ⟹ A — единица {±1} = ±ω^0 -/
lemma four_form_of_norm_one (A : 𝓞 K) (hN : A * WitnessP7.sigma_int A = (1 : 𝓞 K)) :
    four_form A 0 := by
  let u : (𝓞 K)ˣ := ⟨A, WitnessP7.sigma_int A, hN, by rw [mul_comm]; exact hN⟩
  have huA : A = (u : 𝓞 K) := rfl
  rcases units_eq_one_neg_one u with hu1 | hu1
  · left
    rw [huA, hu1]
    simp [four_form]
  · right; left
    rw [huA, hu1]
    simp [four_form]

/-- шаг индукции в случае ω | A: A = ω·C, C·σ(C) = 2^m, Безу для (C, σ(C)),
индукция по C; смешанные исходы C = ±σ(ω)^m (m ≥ 1) исключаются
взаимной простотой (тогда σ(ω) | A ⟹ ω | σ(A) и 1 ∈ (ω)) -/
lemma four_form_succ_of_omega_dvd {m : ℕ} (A : 𝓞 K)
    (hωA : omegaO ∣ A)
    (hN : A * WitnessP7.sigma_int A = (2 : 𝓞 K) ^ (m + 1))
    (hcop : ∃ u v : 𝓞 K, u * A + v * WitnessP7.sigma_int A = 1)
    (ih : ∀ C : 𝓞 K, C * WitnessP7.sigma_int C = (2 : 𝓞 K) ^ m →
      (∃ u v : 𝓞 K, u * C + v * WitnessP7.sigma_int C = 1) → four_form C m) :
    four_form A (m + 1) := by
  rcases hωA with ⟨C, hC⟩
  have hσA : WitnessP7.sigma_int A = sigmaOmegaO * WitnessP7.sigma_int C := by
    calc
      WitnessP7.sigma_int A = WitnessP7.sigma_int (omegaO * C) := by rw [hC]
      _ = WitnessP7.sigma_int omegaO * WitnessP7.sigma_int C := by rw [← sigma_int_mul]
      _ = sigmaOmegaO * WitnessP7.sigma_int C := by rw [sigma_int_omegaO]
  have h2m : (2 : 𝓞 K) * (C * WitnessP7.sigma_int C) = (2 : 𝓞 K) * (2 : 𝓞 K) ^ m := by
    calc
      (2 : 𝓞 K) * (C * WitnessP7.sigma_int C)
          = (omegaO * sigmaOmegaO) * (C * WitnessP7.sigma_int C) := by
            rw [← two_eq_omega_mul_sigma]
      _ = (omegaO * C) * (sigmaOmegaO * WitnessP7.sigma_int C) := by ring
      _ = A * WitnessP7.sigma_int A := by rw [← hC, ← hσA]
      _ = (2 : 𝓞 K) ^ (m + 1) := hN
      _ = (2 : 𝓞 K) * (2 : 𝓞 K) ^ m := by rw [pow_succ']
  have hNC : C * WitnessP7.sigma_int C = (2 : 𝓞 K) ^ m := by
    exact mul_left_cancel₀ two_ne_zero_O h2m
  have hcopC : ∃ u v : 𝓞 K, u * C + v * WitnessP7.sigma_int C = 1 := by
    rcases hcop with ⟨u, v, huv⟩
    refine ⟨u * omegaO, v * sigmaOmegaO, ?_⟩
    calc
      (u * omegaO) * C + (v * sigmaOmegaO) * WitnessP7.sigma_int C
          = u * (omegaO * C) + v * (sigmaOmegaO * WitnessP7.sigma_int C) := by ring
      _ = u * A + v * WitnessP7.sigma_int A := by rw [← hC, ← hσA]
      _ = 1 := huv
  rcases ih C hNC hcopC with hC1 | hC2 | hC3 | hC4
  · left
    calc
      A = omegaO * C := hC
      _ = omegaO * omegaO ^ m := by rw [hC1]
      _ = omegaO ^ (m + 1) := by rw [pow_succ']
  · right; left
    calc
      A = omegaO * C := hC
      _ = omegaO * (-(omegaO ^ m)) := by rw [hC2]
      _ = -(omegaO ^ (m + 1)) := by
        rw [pow_succ']
        ring
  · cases m with
    | zero =>
        left
        have hC1' : C = (1 : 𝓞 K) := by simpa using hC3
        calc
          A = omegaO * C := hC
          _ = omegaO * (1 : 𝓞 K) := by rw [hC1']
          _ = omegaO ^ (0 + 1) := by simp
    | succ m' =>
        exfalso
        have hσdvd : sigmaOmegaO ∣ A := by
          refine ⟨omegaO * sigmaOmegaO ^ m', ?_⟩
          calc
            A = omegaO * C := hC
            _ = omegaO * (sigmaOmegaO ^ (m' + 1)) := by rw [hC3]
            _ = sigmaOmegaO * (omegaO * sigmaOmegaO ^ m') := by
              rw [pow_succ']
              ring
        have hωσ : omegaO ∣ WitnessP7.sigma_int A := by
          rcases hσdvd with ⟨c, hc⟩
          refine ⟨WitnessP7.sigma_int c, ?_⟩
          calc
            WitnessP7.sigma_int A = WitnessP7.sigma_int (sigmaOmegaO * c) := by rw [hc]
            _ = WitnessP7.sigma_int sigmaOmegaO * WitnessP7.sigma_int c := by
              rw [← sigma_int_mul]
            _ = omegaO * WitnessP7.sigma_int c := by rw [sigma_int_sigmaOmegaO]
        exact not_omegaO_dvd_coprime ⟨C, hC⟩ hωσ hcop
  · cases m with
    | zero =>
        right; left
        have hC1' : C = -(1 : 𝓞 K) := by simpa using hC4
        calc
          A = omegaO * C := hC
          _ = omegaO * (-(1 : 𝓞 K)) := by rw [hC1']
          _ = -omegaO ^ (0 + 1) := by
            ring
    | succ m' =>
        exfalso
        have hσdvd : sigmaOmegaO ∣ A := by
          refine ⟨-(omegaO * sigmaOmegaO ^ m'), ?_⟩
          calc
            A = omegaO * C := hC
            _ = omegaO * (-(sigmaOmegaO ^ (m' + 1))) := by rw [hC4]
            _ = -(omegaO * sigmaOmegaO ^ (m' + 1)) := by ring
            _ = sigmaOmegaO * (-(omegaO * sigmaOmegaO ^ m')) := by
              rw [pow_succ']
              ring
        have hωσ : omegaO ∣ WitnessP7.sigma_int A := by
          rcases hσdvd with ⟨c, hc⟩
          refine ⟨WitnessP7.sigma_int c, ?_⟩
          calc
            WitnessP7.sigma_int A = WitnessP7.sigma_int (sigmaOmegaO * c) := by rw [hc]
            _ = WitnessP7.sigma_int sigmaOmegaO * WitnessP7.sigma_int c := by
              rw [← sigma_int_mul]
            _ = omegaO * WitnessP7.sigma_int c := by rw [sigma_int_sigmaOmegaO]
        exact not_omegaO_dvd_coprime ⟨C, hC⟩ hωσ hcop

/-- шаг индукции: евклидово расщепление ω | A·σ(A) = 2^{m+1} -/
lemma four_form_succ_step {m : ℕ} (A : 𝓞 K)
    (hN : A * WitnessP7.sigma_int A = (2 : 𝓞 K) ^ (m + 1))
    (hcop : ∃ u v : 𝓞 K, u * A + v * WitnessP7.sigma_int A = 1)
    (ih : ∀ C : 𝓞 K, C * WitnessP7.sigma_int C = (2 : 𝓞 K) ^ m →
      (∃ u v : 𝓞 K, u * C + v * WitnessP7.sigma_int C = 1) → four_form C m) :
    four_form A (m + 1) := by
  have hdiv : omegaO ∣ A * WitnessP7.sigma_int A := by
    rw [hN]
    exact omegaO_dvd_two_pow m
  rcases omegaO_prime_dvd hdiv with hωA | hωσA
  · exact four_form_succ_of_omega_dvd A hωA hN hcop ih
  · -- ω | σ(A): симметрия σ: применяем шаг к σ(A), затем сопрягаем результат
    have hNB : WitnessP7.sigma_int A * WitnessP7.sigma_int (WitnessP7.sigma_int A) =
        (2 : 𝓞 K) ^ (m + 1) := by
      calc
        WitnessP7.sigma_int A * WitnessP7.sigma_int (WitnessP7.sigma_int A)
            = WitnessP7.sigma_int A * A := by rw [sigma_int_sq]
        _ = A * WitnessP7.sigma_int A := by ring
        _ = (2 : 𝓞 K) ^ (m + 1) := hN
    have hcopB : ∃ u v : 𝓞 K,
        u * WitnessP7.sigma_int A + v * WitnessP7.sigma_int (WitnessP7.sigma_int A) = 1 := by
      rcases hcop with ⟨u, v, huv⟩
      refine ⟨v, u, ?_⟩
      calc
        v * WitnessP7.sigma_int A + u * WitnessP7.sigma_int (WitnessP7.sigma_int A)
            = u * A + v * WitnessP7.sigma_int A := by
              rw [sigma_int_sq]
              ring
        _ = 1 := huv
    have hfourB := four_form_succ_of_omega_dvd (WitnessP7.sigma_int A) hωσA hNB hcopB ih
    rcases hfourB with hB1 | hB2 | hB3 | hB4
    · right; right; left
      calc
        A = WitnessP7.sigma_int (WitnessP7.sigma_int A) := (sigma_int_sq A).symm
        _ = WitnessP7.sigma_int (omegaO ^ (m + 1)) := by rw [hB1]
        _ = (WitnessP7.sigma_int omegaO) ^ (m + 1) := by rw [sigma_int_pow]
        _ = sigmaOmegaO ^ (m + 1) := by rw [sigma_int_omegaO]
    · right; right; right
      calc
        A = WitnessP7.sigma_int (WitnessP7.sigma_int A) := (sigma_int_sq A).symm
        _ = WitnessP7.sigma_int (-(omegaO ^ (m + 1))) := by rw [hB2]
        _ = -(WitnessP7.sigma_int omegaO) ^ (m + 1) := by
          rw [sigma_int_neg, sigma_int_pow]
        _ = -sigmaOmegaO ^ (m + 1) := by rw [sigma_int_omegaO]
    · left
      calc
        A = WitnessP7.sigma_int (WitnessP7.sigma_int A) := (sigma_int_sq A).symm
        _ = WitnessP7.sigma_int (sigmaOmegaO ^ (m + 1)) := by rw [hB3]
        _ = (WitnessP7.sigma_int sigmaOmegaO) ^ (m + 1) := by rw [sigma_int_pow]
        _ = omegaO ^ (m + 1) := by rw [sigma_int_sigmaOmegaO]
    · right; left
      calc
        A = WitnessP7.sigma_int (WitnessP7.sigma_int A) := (sigma_int_sq A).symm
        _ = WitnessP7.sigma_int (-(sigmaOmegaO ^ (m + 1))) := by rw [hB4]
        _ = -(WitnessP7.sigma_int sigmaOmegaO) ^ (m + 1) := by
          rw [sigma_int_neg, sigma_int_pow]
        _ = -omegaO ^ (m + 1) := by rw [sigma_int_sigmaOmegaO]

/-- индукция по норме: A·σ(A) = 2^m и Безу(A, σ(A)) = 1
⟹ A = ±ω^m или A = ±σ(ω)^m -/
lemma four_form_of_norm_pow : ∀ (m : ℕ) (A : 𝓞 K),
    A * WitnessP7.sigma_int A = (2 : 𝓞 K) ^ m →
    (∃ u v : 𝓞 K, u * A + v * WitnessP7.sigma_int A = 1) → four_form A m := by
  intro m
  induction m with
  | zero =>
      intro A hN hcop
      have hN1 : A * WitnessP7.sigma_int A = (1 : 𝓞 K) := by simpa using hN
      exact four_form_of_norm_one A hN1
  | succ m ih =>
      intro A hN hcop
      exact four_form_succ_step A hN hcop ih

/-- ИДЕАЛЬНАЯ РЕДУКЦИЯ ДОКАЗАНА (шаг 4 ПЛАНА): n ≥ 3, x = 2k+1,
x² + 7 = 2ⁿ ⟹ α = k + ω ∈ 𝓞 K7 равен ±ω^{n−2} или ±σ(ω)^{n−2}.
Математика: α·σ(α) = 2^{n−2} (alpha_int_norm_two_pow) и взаимная простота
(α) + (σ(α)) = ⊤ (alpha_coprime_sigma_of_eq) дают Безу; четырёхформная
лемма four_form_of_norm_pow завершает индукцию. -/
theorem rn_ideal_reduction_proved : rn_ideal_reduction := by
  intro n k hn h
  have hN := alpha_int_norm_two_pow n k hn h
  have hcopI := alpha_coprime_sigma_of_eq n k hn h
  have hcop := bezout_of_span_top hcopI
  exact four_form_of_norm_pow (n - 2) (alpha_int k) hN hcop

end Rnagell

namespace Rnagell

-- =========================================================================
-- СУБ-ТЕОРЕМА ЛЮКА `rn_lucas_solve`: сведение к одному 2-адическому остатку
-- (добавлено 08.09.2026; 0 sorry, rc=0)
--
-- Цель: `rn_lucas_solve` (s_{2k} = 2^{k+1} − 7 ⟹ k ∈ {1,2,3,5,13}).
-- Вместе с `rn_ideal_reduction_proved` ассемблер
-- `rnagell_classification_of_lucas`/`rnagell_classification_of_ideal`
-- дал бы полную классификацию Рамануджана–Нагеля.
--
-- Доказано ЗДЕСЬ (0 sorry):
--   • `lucas_double`      — формула удвоения: s_{2k} = s_k² − 2^{k+1}
--                            (перестановка существующей `lucas_s_sq`);
--   • `lucas_s_t_sq_sum`  — норма-тождество: s_k² + 7·t_k² = 2^{k+2}
--                            (из 2ω^k = s_k + t_k(2ω−1), (2ω−1)² = −7);
--   • `rn_lucas_solve_iff_t_one` — условие суб-теоремы в ТОЧНОСТИ
--                            эквивалентно t_k² = 1 (т.е. |t_k| = 1):
--                            s_{2k} = 2^{k+1}−7 ⟺ s_k²+7 = 2^{k+2}
--                            (`lucas_solve_eq_rn`) ⟺ t_k² = 1
--                            (вычитанием норма-тождества);
--   • `rn_lucas_solve_even`      — ЧЁТНЫЙ k: k = 2 (решение (k,x) = (2,3)
--                            — это ровно чётный случай Рамануджана–Нагеля
--                            `rn_even_classification`, применённый к
--                            x²+7 = 2^{k+2} с x = |s_k|);
--   • `rn_lucas_solve_odd_small` — нечётный k ≤ 13: k ∈ {1,3,5,13}
--                            (k = 7,9,11 опровергаются вычислением:
--                            s₁₄ = −87 ≠ 2⁸−7, s₁₈ = −999 ≠ 2¹⁰−7,
--                            s₂₂ = 393 ≠ 2¹²−7);
--   • `rn_lucas_solve_of_odd_large` — АССЕМБЛЕР: из остатка
--                            `rn_lucas_solve_odd_large` (нечётный k ≥ 15
--                            невозможен) следует полная `rn_lucas_solve`.
--
-- ЕДИНСТВЕННЫЙ ОСТАТОК `rn_lucas_solve_odd_large` (не доказан; честное
-- состояние): ∀ нечётный k ≥ 15: s_k² ≠ 2^{k+2} − 7 (через
-- `rn_lucas_solve_iff_t_one` это в точности: t_k ≠ ±1 для нечётных
-- k ≥ 15; t_k ≡ 3 (mod 4) при k ≥ 3 ⟹ речь о t_k = −1).
-- 2-адическая (LTE) программа для остатка — численно проверенные факты
-- о v₂(s_k²+7) для нечётных k (k = 8j + r):
--   r = 1 (k ≥ 9): v₂ = 5;  r = 3 (k ≥ 11): v₂ = 4;  r = 7 (k ≥ 7): v₂ = 4;
--   r = 5 (k = 5: 7, k = 13: 15 — решения; k ≥ 21): v₂ = 6 + v₂((k−13)/8).
-- Во всех случаях v₂(s_k²+7) < k+2 при k ≥ 15 ⟹ противоречие с
-- s_k²+7 = 2^{k+2} (нужно v₂ = k+2). Малые решения: k = 1 (v₂ = 3 = k+2),
-- k = 3 (5 = k+2), k = 5 (7 = k+2), k = 13 (15 = k+2).
-- ЧАСТИЧНО ФОРМАЛИЗОВАНО (дополнение в конце файла, «rn_lucas_solve_odd_large
-- — 2-адическая часть», 0 sorry): для классов r = 1, 3, 7 (mod 8) нужная
-- v₂-оценка заменена mod-64-структурой: s_k mod 64 периодичен с индексом 6
-- (период 16 — `lucas_s_period_zmod`, `lucas_s_zmod64_step16`), откуда
-- s_k²+7 ≢ 0 (mod 64) для всех нечётных k ≥ 15, k ≢ 5 (mod 8)
-- (`lucas_s_zmod64_sq_add_seven_ne_zero_of_odd`) ⟹
-- `rn_lucas_solve_odd_large_mod8` (s_{2k} ≠ 2^{k+1}−7 при k ≢ 5 mod 8);
-- остаток сужен до k ≡ 5 (mod 8) (`rn_lucas_solve_odd_large_mod5`,
-- `rn_lucas_solve_odd_large_of_mod5`), где v₂ = 6+v₂((k−13)/8) требует
-- настоящего LTE-подъёма (НЕ формализован; значения s₁₄..s₂₂ подтверждены
-- файловыми леммами — norm_num/decide, ядро без компиляторно-доверенных
-- вычислений (0 native-аксиом); v₂-таблица проверена вычислением для k ≤ 55.)
-- =========================================================================

/-- формула удвоения: s_{2k} = s_k² − 2^{k+1} (перестановка `lucas_s_sq`:
s_k² = s_{2k} + 2^{k+1}) -/
lemma lucas_double (k : ℕ) :
    lucas_s (2 * k) = lucas_s k * lucas_s k - 2 ^ (k + 1) := by
  rw [lucas_s_sq k]
  ring

/-- норма-тождество: s_k² + 7·t_k² = 2^{k+2}.
Из разложений 2ω^k = s_k + t_k(2ω−1), 2σ(ω)^k = s_k − t_k(2ω−1)
(`two_mul_omega_pow`, `two_mul_sigma_omega_pow`) и (2ω−1)² = −7
(`delta_sq`): (2ω^k)(2σ(ω)^k) = s_k² + 7t_k² = 4(ωσ(ω))^k = 2^{k+2}. -/
lemma lucas_s_t_sq_sum (k : ℕ) :
    (lucas_s k) ^ 2 + 7 * (lucas_t k) ^ 2 = 2 ^ (k + 2) := by
  apply int_cast_injective_K
  push_cast
  calc
    (lucas_s k : K) ^ 2 + 7 * (lucas_t k : K) ^ 2
        = (lucas_s k : K) ^ 2 - (lucas_t k : K) ^ 2 * (2 * omega - 1) ^ 2 := by
          rw [delta_sq]
          ring
    _ = ((lucas_s k : K) + (lucas_t k : K) * (2 * omega - 1)) *
          ((lucas_s k : K) - (lucas_t k : K) * (2 * omega - 1)) := by
          ring
    _ = (2 : K) * omega ^ k * ((2 : K) * (sigma omega) ^ k) := by
          rw [← two_mul_omega_pow k, ← two_mul_sigma_omega_pow k]
    _ = (2 : K) * (2 : K) * (omega ^ k * (sigma omega) ^ k) := by
          ring
    _ = (2 : K) * (2 : K) * (omega * sigma omega) ^ k := by
          rw [← mul_pow]
    _ = (2 : K) * (2 : K) * (2 : K) ^ k := by
          rw [omega_mul_sigma]
    _ = (2 : K) ^ (k + 2) := by
          have hp : (2 : K) * (2 : K) * (2 : K) ^ k = (2 : K) ^ (k + 2) := by
            rw [show k + 2 = (k + 1) + 1 by omega]
            rw [pow_succ, pow_succ]
            ring
          exact hp

/-- ПЕРЕФОРМУЛИРОВКА суб-теоремы: s_{2k} = 2^{k+1} − 7 ⟺ t_k² = 1
(через `lucas_solve_eq_rn` условие ⟺ s_k² + 7 = 2^{k+2}; вычитая
норма-тождество `lucas_s_t_sq_sum` (s_k² + 7t_k² = 2^{k+2}) получаем
7(t_k² − 1) = 0, т.е. t_k² = 1 (ℤ — область)). -/
lemma rn_lucas_solve_iff_t_one (k : ℕ) :
    lucas_s (2 * k) = 2 ^ (k + 1) - 7 ↔ lucas_t k * lucas_t k = 1 := by
  rw [lucas_solve_eq_rn]
  constructor
  · intro hs
    have hid := lucas_s_t_sq_sum k
    rw [pow_two] at hid
    have hdiff : 7 * ((lucas_t k * lucas_t k) - 1) = 0 := by
      nlinarith
    have hmz : (lucas_t k * lucas_t k) - 1 = 0 := by
      rcases mul_eq_zero.mp hdiff with hz | hx
      · norm_num at hz
      · exact hx
    omega
  · intro ht
    have hid := lucas_s_t_sq_sum k
    have ht2 : (lucas_t k) ^ 2 = 1 := by
      rw [pow_two]
      exact ht
    rw [ht2] at hid
    simpa [pow_two] using hid

/-- ЧЁТНЫЙ k: условие s_{2k} = 2^{k+1} − 7 при чётном k ≥ 1 даёт k = 2.
Через `lucas_solve_eq_rn`: s_k² + 7 = 2^{k+2} (x = |s_k| : ℕ решает
x² + 7 = 2^{k+2}); k чётно ⟹ n = k+2 чётно, n ≥ 4; чётный случай
Рамануджана–Нагеля `rn_even_classification` даёт n = 4 ∧ x = 3,
т.е. k = 2. (Соответствие: k = 2 ⟹ s₄ = 1 = 2³ − 7.) -/
lemma rn_lucas_solve_even (k : ℕ) (_hk1 : 1 ≤ k) (hke : Even k)
    (h : lucas_s (2 * k) = 2 ^ (k + 1) - 7) : k = 2 := by
  have hs : lucas_s k * lucas_s k + 7 = 2 ^ (k + 2) := (lucas_solve_eq_rn k).1 h
  let x : ℕ := (lucas_s k).natAbs
  have hx2 : (x : ℤ) ^ 2 = lucas_s k * lucas_s k := by
    dsimp [x]
    simpa [pow_two] using (natAbs_sq_eq (lucas_s k))
  have hxint : (x : ℤ) ^ 2 + 7 = (2 : ℤ) ^ (k + 2) := by
    rw [hx2]
    exact hs
  have hxnat : x ^ 2 + 7 = 2 ^ (k + 2) := by
    exact_mod_cast hxint
  have hn : 3 ≤ k + 2 := by omega
  have hev : Even (k + 2) := by
    rcases hke with ⟨j, hj⟩
    refine ⟨j + 1, ?_⟩
    omega
  rcases rn_even_classification (k + 2) x hn hev hxnat with ⟨hn4, _⟩
  omega

/-- НЕЧЁТНЫЙ k ≤ 13: условие s_{2k} = 2^{k+1} − 7 даёт k ∈ {1,3,5,13}.
k = 2j+1, j ≤ 6: j = 0,1,2,6 дают k = 1,3,5,13 (это действительно
решения — `lucas_s_double_of_list`); j = 3,4,5 (k = 7,9,11) опровергаются
вычислением: s₁₄ = −87 ≠ 2⁸−7 = 249, s₁₈ = −999 ≠ 2¹⁰−7 = 1017,
s₂₂ = 393 ≠ 2¹²−7 = 4089. -/
lemma rn_lucas_solve_odd_small (k : ℕ) (_hk1 : 1 ≤ k) (hko : Odd k) (_hk13 : k ≤ 13)
    (h : lucas_s (2 * k) = 2 ^ (k + 1) - 7) : k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 13 := by
  rcases hko with ⟨j, hj⟩
  have hj6 : j ≤ 6 := by omega
  interval_cases j
  · left; omega          -- j = 0: k = 1
  · right; left; omega   -- j = 1: k = 3
  · right; right; left; omega  -- j = 2: k = 5
  · exfalso              -- j = 3: k = 7: s₁₄ = −87 ≠ 2⁸ − 7
    norm_num [lucas_s, hj] at h
  · exfalso              -- j = 4: k = 9: s₁₈ = −999 ≠ 2¹⁰ − 7
    norm_num [lucas_s, hj] at h
  · exfalso              -- j = 5: k = 11: s₂₂ = 393 ≠ 2¹² − 7
    norm_num [lucas_s, hj] at h
  · right; right; right; omega  -- j = 6: k = 13

/-- ОСТАТОК (НЕ доказан целиком; 2-адический/LTE-анализ): нечётный k ≥ 15 не
удовлетворяет условию s_{2k} = 2^{k+1} − 7.
Эквивалентная форма (см. `rn_lucas_solve_iff_t_one`): t_k ≠ ±1 для
нечётных k ≥ 15 (фактически t_k ≠ −1: t_k ≡ 3 (mod 4) при нечётном
k ≥ 3). Численная v₂-картина s_k²+7 = 2^{k+2} (нужно v₂(s_k²+7) = k+2):
k ≡ 1 (mod 8), k ≥ 9: v₂ = 5; k ≡ 3 (mod 8), k ≥ 11: v₂ = 4;
k ≡ 7 (mod 8), k ≥ 7: v₂ = 4; k ≡ 5 (mod 8), k ≥ 21: v₂ = 6 + v₂((k−13)/8)
— во всех случаях v₂ < k+2 при k ≥ 15 ⟹ противоречие.
⚠️ ЧАСТИЧНО ДОКАЗАНО в дополнении в конце файла: для классов k ≢ 5 (mod 8)
(т.е. v₂ = 5 и v₂ = 4) вместо v₂-оценки используется mod-64-структура:
`rn_lucas_solve_odd_large_mod8` (нечётные k ≥ 15, k ≢ 5 (mod 8): решений нет);
открытым остаётся только класс k ≡ 5 (mod 8) (`rn_lucas_solve_odd_large_mod5`,
нужен LTE-подъём v₂ = 6+v₂((k−13)/8)). -/
def rn_lucas_solve_odd_large : Prop :=
  ∀ k : ℕ, 1 ≤ k → Odd k → 13 < k → lucas_s (2 * k) ≠ 2 ^ (k + 1) - 7

/-- АССЕМБЛЕР: из остатка `rn_lucas_solve_odd_large` следует полная
суб-теорема `rn_lucas_solve` (чётный k — `rn_lucas_solve_even` ⟹ k = 2;
нечётный k ≤ 13 — `rn_lucas_solve_odd_small`; нечётный k ≥ 15 — остаток).
Вместе с `rn_ideal_reduction_proved` (редукция к следу: x = ±s_{n−2},
`rn_lucas_reduction_of_ideal`) это дало бы классификацию
Рамануджана–Нагеля через `rnagell_classification_of_lucas`. -/
lemma rn_lucas_solve_of_odd_large (hbig : rn_lucas_solve_odd_large) : rn_lucas_solve := by
  intro k hk1 h
  rcases Nat.even_or_odd k with hke | hko
  · -- k чётно ⟹ k = 2
    exact Or.inr (Or.inl (rn_lucas_solve_even k hk1 hke h))
  · -- k нечётно
    by_cases hle : k ≤ 13
    · rcases rn_lucas_solve_odd_small k hk1 hko hle h with h1 | h3 | h5 | h13
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h13)))
    · exfalso
      have hgt : 13 < k := by omega
      exact (hbig k hk1 hko hgt) h

-- ---------------------------------------------------------------------
-- mod 4-структура t_k (дополнение к остатку `rn_lucas_solve_odd_large`)
-- Цепочка: t_{2m+2} ≡ 1, t_{2m+3} ≡ 3 (mod 4): t₂ = 1, t₃ = −1 ≡ 3,
-- шаг: t_{n+2} = t_{n+1} − 2t_n: 1 − 2·3 ≡ 1 − 6 ≡ 3 (mod 4) и т.д.
-- Следствия: t_{2k} ≡ 1 (mod 4) при k ≥ 1; t_{2k+1} ≡ 3 (mod 4) при k ≥ 1
-- (исключения: t₀ = 0, t₁ = 1). Вместе с `rn_lucas_solve_iff_t_one`
-- (условие ⟺ t_k² = 1) это даёт: нечётное решение k ≥ 3 обязано иметь
-- t_k = −1 (лемма `rn_lucas_solve_odd_t`) — точная форма остатка.
-- ---------------------------------------------------------------------

/-- цепочка: t_{2m+2} ≡ 1, t_{2m+3} ≡ 3 (mod 4) для всех m -/
lemma lucas_t_mod4_chain (m : ℕ) :
    ((lucas_t (2 * m + 2) : ℤ) : ZMod 4) = 1 ∧
      ((lucas_t (2 * m + 3) : ℤ) : ZMod 4) = 3 := by
  induction m with
  | zero =>
      constructor
      · rw [lucas_t_two]
        decide
      · rw [lucas_t_three]
        decide
  | succ m ih =>
      rcases ih with ⟨h1, h3⟩
      constructor
      · have hI : 2 * (m + 1) + 2 = (2 * m + 2) + 2 := by omega
        rw [hI, lucas_t_add_two (2 * m + 2)]
        push_cast
        rw [h3, h1]
        decide
      · have h4 : ((lucas_t (2 * m + 4) : ℤ) : ZMod 4) = 1 := by
          have hI4 : 2 * m + 4 = (2 * m + 2) + 2 := by omega
          rw [hI4, lucas_t_add_two (2 * m + 2)]
          push_cast
          rw [h3, h1]
          decide
        have hI5 : 2 * (m + 1) + 3 = (2 * m + 3) + 2 := by omega
        rw [hI5, lucas_t_add_two (2 * m + 3)]
        push_cast
        rw [h4, h3]
        decide

/-- t_{2k} ≡ 1 (mod 4) для k ≥ 1 (t₂ = 1, t₄ = −3 ≡ 1, ...) -/
lemma lucas_t_even_index_mod_four (k : ℕ) (_hk : 1 ≤ k) :
    ((lucas_t (2 * k) : ℤ) : ZMod 4) = 1 := by
  have hch := (lucas_t_mod4_chain (k - 1)).1
  have hI : 2 * (k - 1) + 2 = 2 * k := by omega
  rwa [hI] at hch

/-- t_{2k+1} ≡ 3 (mod 4) для k ≥ 1 (исключение: t₁ = 1; t₃ = −1 ≡ 3) -/
lemma lucas_t_odd_index_mod_four (k : ℕ) (_hk : 1 ≤ k) :
    ((lucas_t (2 * k + 1) : ℤ) : ZMod 4) = 3 := by
  have hch := (lucas_t_mod4_chain (k - 1)).2
  have hI : 2 * (k - 1) + 3 = 2 * k + 1 := by omega
  rwa [hI] at hch

/-- ТОЧНАЯ ФОРМА ОСТАТКА: нечётное k ≥ 3 с условием s_{2k} = 2^{k+1} − 7
обязано иметь t_k = −1 (через `rn_lucas_solve_iff_t_one` условие ⟺ t_k² = 1;
квадрат 1 даёт t_k = ±1; mod 4-структура t_{2j+1} ≡ 3 исключает t_k = 1).
Остаётся: t_k ≠ −1 для нечётных k ≥ 15 (`rn_lucas_solve_odd_large`). -/
lemma rn_lucas_solve_odd_t (k : ℕ) (_hk1 : 1 ≤ k) (hko : Odd k) (_hk3 : 3 ≤ k)
    (h : lucas_s (2 * k) = 2 ^ (k + 1) - 7) : lucas_t k = -1 := by
  have ht2 : lucas_t k * lucas_t k = 1 := (rn_lucas_solve_iff_t_one k).1 h
  have hsq : (lucas_t k) ^ 2 = 1 := by
    simpa [pow_two] using ht2
  have ht1 : lucas_t k = 1 ∨ lucas_t k = -1 := by
    exact sq_eq_one_iff.mp hsq
  rcases hko with ⟨j, hj⟩
  have hmod : ((lucas_t k : ℤ) : ZMod 4) = 3 := by
    have hj1 : 1 ≤ j := by omega
    have hm := lucas_t_odd_index_mod_four j hj1
    rw [hj]
    exact hm
  rcases ht1 with ht1 | ht1
  · exfalso
    have hbad : ((1 : ℤ) : ZMod 4) = (3 : ZMod 4) := by
      simpa [ht1] using hmod
    exact (by decide : ¬ (((1 : ℤ) : ZMod 4) = (3 : ZMod 4))) hbad
  · exact ht1

-- =========================================================================
-- (08.09.2026, дополнение) rn_lucas_solve_odd_large — 2-адическая часть:
-- периодичность s_k mod 64 (период 16 с индекса 6) ⟹ классы k mod 8 из
-- {1,3,7} (нечётные k ≥ 15) не дают решений s_{2k} = 2^{k+1} − 7.
-- Остаток сужен до k ≡ 5 (mod 8) (`rn_lucas_solve_odd_large_mod5`), где
-- численно v₂(s_k²+7) = 6 + v₂((k−13)/8) (LTE-программа, см. ниже).
-- =========================================================================

/-- рекуррентность s в ZMod q (перенос `lucas_s_add_two` под каст) -/
lemma lucas_s_zmod_recurrence (q k : ℕ) :
    ((lucas_s (k + 2) : ℤ) : ZMod q) =
      ((lucas_s (k + 1) : ℤ) : ZMod q) - 2 * ((lucas_s k : ℤ) : ZMod q) := by
  have h := congrArg (fun z : ℤ => (z : ZMod q)) (lucas_s_add_two k)
  push_cast at h
  simpa using h

/-- (a + 8) % 8 = a % 8 -/
lemma lucas_mod8_add (a : ℕ) : (a + 8) % 8 = a % 8 := by
  rw [Nat.add_mod]
  norm_num

/-- (a + 16) % 8 = a % 8 -/
lemma lucas_mod8_add16 (a : ℕ) : (a + 16) % 8 = a % 8 := by
  have h : a + 16 = (a + 8) + 8 := by omega
  rw [h, lucas_mod8_add, lucas_mod8_add]

/-- (x − 16) % 8 = x % 8 при 16 ≤ x -/
lemma lucas_mod8_sub16 (x : ℕ) (h : 16 ≤ x) : (x - 16) % 8 = x % 8 := by
  have hx : x = (x - 16) + 16 := by omega
  rw [hx]
  exact (lucas_mod8_add16 (x - 16)).symm

/-- ПЕРИОДИЧНОСТЬ хвоста s (mod q): если пара (s_{n0}, s_{n0+1}) возвращается
в себя после P шагов (проверяется вычислением), то s_{n+P} ≡ s_n (mod q)
для всех n ≥ n0. Ядро — двухшаговая индукция с Q(k): s_{k+P} ≡ s_k и шагом
Q(k) ∧ Q(k+1) → Q(k+2) через рекуррентность порядка 2. -/
lemma lucas_s_period_zmod (q n0 P : ℕ)
    (hb1 : ((lucas_s (n0 + P) : ℤ) : ZMod q) = ((lucas_s n0 : ℤ) : ZMod q))
    (hb2 : ((lucas_s (n0 + P + 1) : ℤ) : ZMod q) = ((lucas_s (n0 + 1) : ℤ) : ZMod q)) :
    ∀ n : ℕ, n0 ≤ n → ((lucas_s (n + P) : ℤ) : ZMod q) = ((lucas_s n : ℤ) : ZMod q) := by
  let Q : ℕ → Prop := fun k : ℕ =>
    ((lucas_s (k + P) : ℤ) : ZMod q) = ((lucas_s k : ℤ) : ZMod q)
  have hQ2 : ∀ k : ℕ, (Q k ∧ Q (k + 1)) → Q (k + 2) := by
    intro k hk
    rcases hk with ⟨hQk, hQk1⟩
    dsimp [Q] at *
    -- Q(k+2): s_{(k+2)+P} = s_{(k+P)+2} ≡ s_{k+1} − 2·s_k = s_{k+2}
    have hI : (k + 2) + P = (k + P) + 2 := by omega
    rw [hI, lucas_s_zmod_recurrence q (k + P)]
    have hI1 : (k + P) + 1 = (k + 1) + P := by omega
    rw [hI1, hQk1]
    rw [lucas_s_zmod_recurrence q k]
    rw [hQk]
  have h0 : Q n0 ∧ Q (n0 + 1) := by
    constructor
    · dsimp [Q]
      exact hb1
    · dsimp [Q]
      have hI : (n0 + 1) + P = n0 + P + 1 := by omega
      rw [hI]
      exact hb2
  have h1 : Q (n0 + 1) ∧ Q (n0 + 2) := by
    constructor
    · exact h0.2
    · exact hQ2 n0 h0
  have hstep : ∀ m : ℕ, (Q (n0 + m) ∧ Q (n0 + m + 1)) →
      (Q (n0 + m + 1) ∧ Q (n0 + m + 2)) → (Q (n0 + m + 2) ∧ Q (n0 + m + 3)) := by
    intro m hPm hPm1
    constructor
    · exact hPm1.2
    · exact hQ2 (n0 + m + 1) hPm1
  have hP : ∀ m : ℕ, Q (n0 + m) ∧ Q (n0 + m + 1) := by
    exact two_step_induction h0 h1 hstep
  intro n hn
  have hnm : n = n0 + (n - n0) := by omega
  rw [hnm]
  exact (hP (n - n0)).1

/-- mod 64: s_{n+16} ≡ s_n для всех n ≥ 6 (пара (s₆,s₇) зацикливается
с периодом 16: s₂₂ ≡ s₆, s₂₃ ≡ s₇ — вычисление) -/
lemma lucas_s_zmod64_step16 (n : ℕ) (hn : 6 ≤ n) :
    ((lucas_s (n + 16) : ℤ) : ZMod 64) = ((lucas_s n : ℤ) : ZMod 64) := by
  have hb1 : ((lucas_s (6 + 16) : ℤ) : ZMod 64) = ((lucas_s 6 : ℤ) : ZMod 64) := by
    decide
  have hb2 : ((lucas_s (6 + 16 + 1) : ℤ) : ZMod 64) = ((lucas_s (6 + 1) : ℤ) : ZMod 64) := by
    decide
  exact lucas_s_period_zmod 64 6 16 hb1 hb2 n hn

/-- КЛАССЫ k mod 8 ∈ {1,3,7}: для нечётного k ≥ 15 с k ≢ 5 (mod 8) значение
s_k² + 7 не делится на 64. Форма по j (k = 2j+1): сильная индукция со спуском
j ↦ j−8 (сдвиг индекса на 16 не меняет s_k mod 64 — `lucas_s_zmod64_step16`,
индекс ≥ 6 — и класс mod 8); база k = 15..29 проверяется вычислением
(k = 21, 29 ≡ 5 (mod 8) исключены условием). -/
lemma lucas_s_zmod64_sq_add_seven_ne_zero_of_odd (j : ℕ) : 7 ≤ j → (2 * j + 1) % 8 ≠ 5 →
    ((lucas_s (2 * j + 1 : ℕ) : ℤ) : ZMod 64) ^ 2 + 7 ≠ 0 := by
  refine Nat.strong_induction_on j ?_
  intro j ih hj hne5
  by_cases hj14 : j ≤ 14
  · -- база: 7 ≤ j ≤ 14 (k = 2j+1 ∈ [15, 29])
    interval_cases j
    · decide                 -- j = 7: k = 15
    · decide                 -- j = 8: k = 17
    · decide                 -- j = 9: k = 19
    · norm_num at hne5       -- j = 10: k = 21 ≡ 5 (mod 8): исключено условием
    · decide                 -- j = 11: k = 23
    · decide                 -- j = 12: k = 25
    · decide                 -- j = 13: k = 27
    · norm_num at hne5       -- j = 14: k = 29 ≡ 5 (mod 8): исключено условием
  · -- шаг: j ≥ 15 (k = 2j+1 ≥ 31): спуск на 16: k ↦ k−16 = 2(j−8)+1
    have hred : ((lucas_s (2 * j + 1 : ℕ) : ℤ) : ZMod 64) =
        ((lucas_s (2 * (j - 8) + 1 : ℕ) : ℤ) : ZMod 64) := by
      have hIdx : 2 * j + 1 = (2 * (j - 8) + 1) + 16 := by omega
      rw [hIdx]
      exact lucas_s_zmod64_step16 (2 * (j - 8) + 1) (by omega)
    have hne5' : (2 * (j - 8) + 1) % 8 ≠ 5 := by
      have hEq : 2 * (j - 8) + 1 = (2 * j + 1) - 16 := by omega
      rw [hEq]
      rw [lucas_mod8_sub16 (2 * j + 1) (by omega : 16 ≤ 2 * j + 1)]
      exact hne5
    rw [hred]
    exact ih (j - 8) (by omega) (by omega) hne5'

/-- k-форма предыдущей леммы: нечётное k ≥ 15, k ≢ 5 (mod 8) ⟹
s_k² + 7 ≢ 0 (mod 64) -/
lemma lucas_s_zmod64_sq_add_seven_ne_zero_of_ne_five (k : ℕ) (hk : 15 ≤ k) (hko : Odd k)
    (hne5 : k % 8 ≠ 5) : ((lucas_s k : ℤ) : ZMod 64) ^ 2 + 7 ≠ 0 := by
  rcases hko with ⟨j, hj⟩
  rw [hj] at hne5 ⊢
  exact lucas_s_zmod64_sq_add_seven_ne_zero_of_odd j (by omega) hne5

/-- ЧАСТИЧНОЕ РЕШЕНИЕ ОСТАТКА: нечётный k ≥ 15 с k ≢ 5 (mod 8) не даёт
s_{2k} = 2^{k+1} − 7. Условие ⟺ s_k² + 7 = 2^{k+2} (`lucas_solve_eq_rn`);
правая часть делится на 64 (k+2 ≥ 17), но s_k² + 7 ≢ 0 (mod 64) по
`lucas_s_zmod64_sq_add_seven_ne_zero_of_ne_five` — противоречие. -/
lemma rn_lucas_solve_odd_large_mod8 (k : ℕ) (_hk1 : 1 ≤ k) (hko : Odd k) (_hk13 : 13 < k)
    (hne5 : k % 8 ≠ 5) : lucas_s (2 * k) ≠ 2 ^ (k + 1) - 7 := by
  intro h
  have hk15 : 15 ≤ k := by
    rcases hko with ⟨j, hj⟩
    omega
  have hsq : lucas_s k * lucas_s k + 7 = 2 ^ (k + 2) := (lucas_solve_eq_rn k).1 h
  -- 2^{k+2} делится на 64 (k+2 ≥ 17), значит и s_k² + 7 делится на 64
  have hd : (64 : ℤ) ∣ (lucas_s k * lucas_s k + 7) := by
    have hle : 6 ≤ k + 2 := by omega
    have hexp : k + 2 = (k + 2 - 6) + 6 := by omega
    rw [hexp, pow_add] at hsq
    norm_num at hsq
    refine ⟨(2 : ℤ) ^ (k + 2 - 6), ?_⟩
    have hswap : (2 : ℤ) ^ (k + 2 - 6) * 64 = (64 : ℤ) * (2 : ℤ) ^ (k + 2 - 6) := by
      rw [mul_comm]
    rw [hswap] at hsq
    exact hsq
  have hzero : ((lucas_s k : ℤ) : ZMod 64) ^ 2 + 7 = 0 := by
    rcases hd with ⟨c, hc⟩
    have h64 : (64 : ZMod 64) = 0 := by decide
    have hz := congrArg (fun z : ℤ => (z : ZMod 64)) hc
    push_cast at hz
    rw [h64] at hz
    simpa [pow_two] using hz
  exact (lucas_s_zmod64_sq_add_seven_ne_zero_of_ne_five k hk15 hko hne5) hzero

/-- СУЖЕННЫЙ ОСТАТОК: нечётный k ≥ 15, k ≡ 5 (mod 8): s_{2k} ≠ 2^{k+1} − 7
(НЕ доказан; LTE-программа ниже). Численно (проверено до k ≈ 400) для
k = 8j+5, j ≥ 2: v₂(s_k² + 7) = 6 + v₂(j−1) < k+2 при k ≥ 21
(v₂(j−1) ≤ j−1 < 8j+7 = k+2) ⟹ s_k² + 7 ≠ 2^{k+2} =: s_{2k}-условие.
LTE-план: 2-адический подъём v₂(s_{8(j+1)+5}²+7) − v₂(s_{8j+5}²+7) через
s_{k+8} = s_k + 8·c_k-разложение и рост v₂(c_k) на шагах, где j−1 чётно;
формально: v₂(s_{8j+5}²+7 − 64(j−1)) ≥ 7 + v₂(j−1) (эквивалент точной
формулы) с индукцией по j; либо mod 2^N-подъём: слой k ≡ 13 (mod 2^m)
(после исключения k ≡ 5 (mod 16), k ≡ 29 (mod 32), ... фиксированными
модулями 128/256/...) сокращается шагами «v₂ = 6+v₂((k−13)/8)». -/
def rn_lucas_solve_odd_large_mod5 : Prop :=
  ∀ k : ℕ, 1 ≤ k → Odd k → 13 < k → k % 8 = 5 → lucas_s (2 * k) ≠ 2 ^ (k + 1) - 7

/-- АССЕМБЛЕР: остаток `rn_lucas_solve_odd_large` сводится к классу
k ≡ 5 (mod 8): `rn_lucas_solve_odd_large_mod8` покрывает все остальные
нечётные k ≥ 15. -/
lemma rn_lucas_solve_odd_large_of_mod5 (h5 : rn_lucas_solve_odd_large_mod5) :
    rn_lucas_solve_odd_large := by
  intro k hk1 hko hgt
  by_cases h5k : k % 8 = 5
  · exact h5 k hk1 hko hgt h5k
  · exact rn_lucas_solve_odd_large_mod8 k hk1 hko hgt h5k

end Rnagell
