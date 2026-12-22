import Mathlib
import giri_survey

/-!
# giri_survey3.lean — SURVEY-THM56: шестые степени (Girstmair, arXiv:2509.21094, §6–§7)

Разведка и частичная формализация §6 «Sixth power residues» обзора K. Girstmair,
«Power residues, digit expansions and relative class numbers», arXiv:2509.21094v1,
и выписывание §7 «Tenth power residues».

## Дословные формулировки §6 (текст ath/docs/references/girstmair_2509.21094.txt)

**Обстановка (§2, §6):** `p` простое, `q = 2n` — чётный делитель `p−1`, `H ⊆ G = (Z/pZ)^×` —
единственная подгруппа индекса `q`; здесь `q = 6`, `n = 3`, `p ≡ q+1 (mod 2q)`, т.е.
`p ≡ 7 (mod 12)`, `p > 7`. `g` — первообразный корень, `C_j = g^{2(j−1)}` (классы `G/H`),
`j = 1,2,3`; `S_j^{(b)} = S_{C_j}^{(b)} = Σ_{k∈C_j} θ_b(k)`,
`θ_b(k) = (b·(k)_p − (b·k)_p)/p` (6), `E^{(b)} = (b−1)(p−1)/12` (8), `T_j^{(b)} = S_j^{(b)} − E^{(b)}`,
`T^{(b)} = (T_1,T_2,T_3)`. Для характера `χ` положено `c_χ = b − χ(b)`; для `χ₂ = (−/p)`
(лежандров характер) и характера `χ₆` порядка 6: `c_{χ2} = b − χ₂(b)`, `c_{χ6} = b − χ₆(b)`.
Главный тип (main type) — знаковый вектор `(−1,−1,−1)`. `h₂⁻`, `h₆⁻` — относительные числа
классов мнимых подполей `Q(ζ_p)` степеней 2 и 6 (по статье `h₂⁻ = |B_{χ2}|`,
`h₆⁻ = |B_{χ2}B²_{χ6}|/4`).

**Lemma 1 (§6).** Пусть `n > 1`, `x_1,…,x_n ∈ R`, `x_1 + … + x_n = 1`.
 (a) существует `j`, `x_j > 0`;
 (b) если `x₁² + … + x_n² ≥ 1`, то существует `j` с `x_j ≤ 0`;
 (c) если `x₁² + … + x_n² < 1/k`, `k ∈ {1,…,n−1}`, то хотя бы при `k+1` индексах `x_j > 0`.

**Theorem 5 (§6).** Пусть `n > 1` нечётно.
 (a) `sign(T^{(b)})` совпадает с главным типом хотя бы в одной позиции;
 (b) если `‖T^{(b)}‖² ≥ c²_{χ2}(h₂⁻)²/4`, то `sign(T^{(b)})` отличается от главного типа;
 (c) если `‖T^{(b)}‖² < c²_{χ2}(h₂⁻)²/(4k)`, `k ∈ {1,…,n−1}`, то `sign(T^{(b)})` совпадает
     с главным типом хотя бы в `k+1` позициях.

**Theorem 6 (§6).** Пусть `p ≡ 7 (mod 12)`, `p > 7`; `q = 6`, `b ≥ 2`, `p ∤ b`. Тогда
 `‖T^{(b)}‖² = (1/3)·( c²_{χ2}(h₂⁻)²/4 + 2|c_{χ6}|²·h₆⁻/h₂⁻ )`.  (26)
(Выведено из `‖T‖² = (1/3)(c²_{χ2}|B_{χ2}|²/4 + 2|c_{χ6}|²|B_{χ6}|²/4)` (25) и
`h₆⁻ = |B_{χ2}B²_{χ6}|/4`; в форме Бернулли-характеров:
`‖T‖² = (1/3)(c²_{χ2}|B_{χ2}|²/4 + 2|c_{χ6}|²·|B_{χ6}|²/4)`.)

**Corollary 1 (§6).** В обстановке Theorem 6:
 (a) `sign(T^{(b)})` совпадает с главным типом `(−1,−1,−1)` хотя бы в одной позиции;
 (b) если `|c_{χ6}|²h₆⁻ ≥ c²_{χ2}(h₂⁻)³/4`, то `sign(T^{(b)})` отличается от главного типа;
 (c1) если `|c_{χ6}|²h₆⁻ < c²_{χ2}(h₂⁻)³/4`, то `sign(T^{(b)})` совпадает с главным типом
      хотя бы в двух позициях;
 (c2) если `|c_{χ6}|²h₆⁻ < c²_{χ2}(h₂⁻)³/16`, то `sign(T^{(b)})` — сам главный тип.
(В обозначениях статьи `c6 = |c_{χ6}|²`, `c2 = c²_{χ2}` — см. Table 1.)

**§6, конец.** Для `q = 6` группа `H` — это шестые степени в `G` и равна классу `C₁`;
`C₂`, `C₃` — смежные классы `H` в группе `H′` квадратов `G`; они имеют вид `g²` и `g⁴`
(порядок зависит от выбора `g`). Применения: (i) к `|C_j∩[0,p/6]| − |C_j∩[5p/6,p]| =
T_j^{(2)} + T_j^{(3)} − T_j^{(6)}`, где `c_{χ6}` заменяется на
`ẽ_{χ6} = −1−χ₆(2)−χ₆(3)+χ₆(6)`, а `c_{χ2}` — на `ẽ_{χ2} = −1−χ₂(2)−χ₂(3)+χ₂(6) ∈ {±2}`
(главный тип принимает вид `(−1,−1,−1)` или `(1,1,1)`); (ii) к цифровым разложениям при
`ord_p(b) = (p−1)/2`: `S_j^{(b)} = Σ_{k=0}^{(p−1)/6−1} a_{j+3k}`,
`T_j^{(b)} = S_j^{(b)} − (b−1)(p−1)/12` (Table 2: `b = 10`, `|c_{χ6}|² = 111`, `c²_{χ2} = 81`).

## Дословные формулировки §7 «Tenth power residues» (q = 10)

`q = 10`, `p ≡ 11 (mod 20)`, `p > 11`; ограничиваемся `b = p+1`, так что
`S_j^{(b)} = Σ_{k∈C_j} k` — классовая сумма `C_j = g^{2(j−1)}`, `j = 1,…,5`,
`E^{(b)} = p(p−1)/20`; `X⁻ = {χ₂} ∪ {χ₁₀, χ̄₁₀, χ₁₀³, χ̄₁₀³}`. Тогда
 `‖T^{(b)}‖² = (p²/5)·(B²_{χ2}/4 + |B_{χ10}|²/2 + |B_{χ10³}|²/2)`,  (27)
причём `|B_{χ10}|²·|B_{χ10³}|² = 16·h₁₀⁻/h₂⁻` (через относительные числа классов степеней
10 и 2), и по неравенству о средних
 `‖T^{(b)}‖² ≥ (p²/5)·( (h₂⁻)²/4 + 4·√(h₁₀⁻/h₂⁻) )`.  (28)
Следствие: если `h₁₀⁻ ≥ (h₂⁻)⁵/16`, то `sign(T^{(b)})` отличается от главного типа; других
строгих критериев нет, и применяют вероятностные: если `h₁₀⁻ < (h₂⁻)⁵/4096`, то знаковый
вектор (вероятно) главного типа.

## Что формализовано здесь (0 sorry/axiom/admit)

* **§1** — `lemma1_*` (полная формализация Lemma 1 (a),(b),(c));
  `thm5_*` — Theorem 5 в нормализованной форме: для `z : Fin n → ℝ` с `Σ z_j = c < 0`
  вектор `x_j = z_j/c` удовлетворяет Lemma 1, а условия `x_j > 0` и `z_j < 0`
  равносильны. Это ровно Theorem 5 с `z = T^{(b)}`, `c = −c_{χ2}h₂⁻/2` (24).
* **§2** — шестые степени:
  `sixthPowerUnits p = range (powMonoidHom 6)` — подгруппа `H₆ = H` в `(ZMod p)ˣ`;
  `sixthPowerFinset p = image (· ^ 6)` — реализация через `Finset.image`;
  `sixthPowerUnits_card : |H₆| = (p−1)/gcd(p−1,6)` (через `IsCyclic.card_powMonoidHom_range`);
  `sixthPowerUnits_card_mod12 : p ≡ 7 (mod 12) ⟹ |H₆| = (p−1)/6`;
  `squareUnits`/`squareFinset` — квадраты `H′`, `squareUnits_card : |H′| = (p−1)/2`,
  `squareUnits_card_mod12 : |H′| = 3·|H₆|` (индекс 3 — «C₁,C₂,C₃ — смежные классы H в H′»).
* **§3** — слой «дискретного лога»: `exists_pow_eq_of_orderOf_eq_card`
  (в циклической группе порядка `n` каждый элемент есть степень генератора);
  `pow_two_not_mem_sixthPowerUnits : g² ∉ H₆` и `pow_four_not_mem_sixthPowerUnits : g⁴ ∉ H₆`
  (`g` — первообразный корень, `p ≡ 7 (mod 12)`), `pow_two_pow_not_mem`.
* **§4** — классы `classC p g j = g^{2(j−1)}·H₆` (как Finset-образ H₆), их мощности
  (`classC_card`), попарная дизъюнктность (`classC_disjoint`) и **разбиение квадратов**:
  `squareFinset_eq_classes : H′ = C₁ ∪ C₂ ∪ C₃` (доказано). Отсюда
  `sum_S6_eq_squareFinset : S₁ + S₂ + S₃ = Σ_{k∈H′} θ_b(k)`.
* **§5** — определения `S6`, `E6 = (b−1)(p−1)/12`, `T6 = S6 − E6`, вектор `T6vec : Fin 3 → ℚ`,
  `normSq6`; мост `sum_squareFinset_eq_Sqr` (сумма по `H′` = `GiriSurvey.Sqr p b`, т.е.
  совпадает с классовой суммой q = 2 из `giri_survey.lean`) и **аналог (24)**:
  `sum_T6_eq : T₁ + T₂ + T₃ = (b − χ₂(b))·B_{χ₂}/2` — т.е. `Σ_j T_j = −c_{χ2}h₂⁻/2`
  (в форме Бернулли-характера, доступной без чисел классов) — точное «freq-symmetry»
  тождество §6, из которого теорема 6 выводится ортогональностью характеров.

## Что НЕ формализовано (план)

1. `‖T^{(b)}‖²` через `B_{χ6}` — формула (25)/(26): нужен характер `χ₆ : G → ℂ`
   порядка 6 (конструкция через дискретный лог/`MulChar` на `ZMod p`), ортогональность
   характеров `G/H` и связь `|B_{χ6}|²/4 = h₆⁻/h₂⁻` (числа классов — вне текущего слоя).
2. Corollary 1 целиком — комбинация (26) с `lemma1_*`/`thm5_*`; численно критерии
   подтверждены (см. ниже), в Lean остался бы только алгебраический переход (26) ⇒ (b)/(c1)/(c2).
3. §7 (десятые степени, (27),(28)) — требует символов порядка 10 и `h₁₀⁻`; здесь только
   выписаны точные формулировки (см. выше).
4. Файл-мост к `x_alt_convolve.lean` (случай `b=p+1`, классовые суммы) — как в `giri_survey2`.

## Численная проверка (python3, вне Lean; probe удалён)

999 проверок (единственное «расхождение» — перестановка компонент в Table 2, см. ниже):
* `|H₆| = (p−1)/gcd(6,p−1)` — все простые `5 ≤ p < 300`;
* `p ≡ 7 (mod 12)`, `7 < p < 500`, `g` — наименьший первообразный корень: классы
  `C_j = g^{2(j−1)}H₆` дизъюнктны, их объединение — в точности квадраты, `g² ∉ H₆`;
* Table 1 (p = 79,103,139,151,199,271,367,439,463,487): `h₂⁻ = −B_{χ2}`, `h₆⁻ = h₂⁻|B_{χ6}|²/4`
  совпали с табличными `h₂⁻, h₆⁻`; формула (26) и (24) — точно (рациональная арифметика);
  критерии Corollary 1 (b)/(c1)/(c2) и знаковые векторы совпали с Table 1 (для `b=2` и `b=p+1`);
* bulk: (26) и (24) для всех `p ≡ 7 (mod 12)`, `7 < p < 300`, `2 ≤ b ≤ 20` (301 пара) — 0 расхождений;
* Table 2 (`b=10`, `ord_p(10)=(p−1)/2`, p = 151,199,439,631,991): `c6=111`, `c2=81`, `h`-числа
  и (26) совпали с табличными; критерии (c1)/(c2) — у всех пяти; знаковые векторы совпали
  у четырёх из пяти: для p=631 получен `(−1,−1,1)` вместо `(−1,1,−1)` — это перестановка
  `C₂ ↔ C₃` (порядок классов в статье зависит от выбора `g`; норма и критерии
  перестановочно-инвариантны); цифровое представление `S_j = Σ_{k≡j (3)} a_k` проверено.
-/

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

noncomputable section

open scoped BigOperators
open Classical

namespace GiriSurvey3

-- ============================================================
-- §1. LEMMA 1 (§6) И THEOREM 5 В НОРМАЛИЗОВАННОЙ ФОРМЕ
-- ============================================================

/-- **Lemma 1(a)**: если `x_1 + … + x_n = 1`, то некоторое `x_j > 0`. -/
theorem lemma1_exists_pos {n : ℕ} (x : Fin n → ℝ) (hsum : ∑ j, x j = 1) :
    ∃ j, 0 < x j := by
  by_contra h
  push_neg at h
  have hle : ∑ j, x j ≤ 0 := Finset.sum_nonpos (fun j _ => h j)
  linarith

/-- **Lemma 1(b)**: при `n > 1` и `Σ x_j² ≥ 1` существует `j` с `x_j ≤ 0`. -/
theorem lemma1_exists_nonpos {n : ℕ} (hn : 1 < n) (x : Fin n → ℝ)
    (hsum : ∑ j, x j = 1) (h : 1 ≤ ∑ j, x j ^ 2) : ∃ j, x j ≤ 0 := by
  by_contra hcon
  push_neg at hcon
  have hlt1 : ∀ j : Fin n, x j < 1 := by
    intro j
    obtain ⟨i, hi⟩ : ∃ i : Fin n, i ≠ j := by
      by_cases hj0 : j.val = 0
      · refine ⟨⟨1, by omega⟩, fun hh => ?_⟩
        have := congrArg Fin.val hh
        simp only at this
        omega
      · refine ⟨⟨0, by omega⟩, fun hh => ?_⟩
        have := congrArg Fin.val hh
        simp only at this
        omega
    have hpos : 0 < ∑ l ∈ Finset.univ.erase j, x l := by
      apply Finset.sum_pos
      · intro l _
        exact hcon l
      · exact ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
    have h1 : x j + ∑ l ∈ Finset.univ.erase j, x l = 1 :=
      (Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)).trans hsum
    linarith
  have hlt : ∑ j : Fin n, x j ^ 2 < ∑ j : Fin n, x j := by
    apply Finset.sum_lt_sum
    · intro j _
      nlinarith [hcon j, hlt1 j]
    · exact ⟨⟨0, by omega⟩, Finset.mem_univ _,
        by nlinarith [hcon ⟨0, by omega⟩, hlt1 ⟨0, by omega⟩]⟩
  linarith

/-- **Lemma 1(c)**: если `Σ x_j² < 1/k` (`k ≥ 1`), то положительных координат не меньше
`k+1`. -/
theorem lemma1_card_pos {n k : ℕ} (hk1 : 1 ≤ k) (x : Fin n → ℝ)
    (hsum : ∑ j, x j = 1) (h : ∑ j, x j ^ 2 < 1 / k) :
    k + 1 ≤ (Finset.univ.filter (fun j => 0 < x j)).card := by
  set s : Finset (Fin n) := Finset.univ.filter (fun j => 0 < x j) with hs
  by_contra hcard
  push_neg at hcard
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun j : Fin n => 0 < x j) (f := x)
  rw [← hs] at hsplit
  have hnot : (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ 0 < x j), x j) ≤ 0 :=
    Finset.sum_nonpos (fun j hj => by
      rw [Finset.mem_filter] at hj
      exact le_of_not_gt hj.2)
  have h1 : (1 : ℝ) ≤ ∑ j ∈ s, x j := by linarith
  have hCS : (∑ j ∈ s, x j) ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, x j ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s x (fun _ : Fin n => (1 : ℝ))
    have hcs' : (∑ j ∈ s, x j) ^ 2 ≤ (∑ j ∈ s, x j ^ 2) * (s.card : ℝ) := by
      simpa using hcs
    calc (∑ j ∈ s, x j) ^ 2 ≤ (∑ j ∈ s, x j ^ 2) * (s.card : ℝ) := hcs'
      _ = (s.card : ℝ) * ∑ j ∈ s, x j ^ 2 := by ring
  have hsq_le : ∑ j ∈ s, x j ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun j _ _ => sq_nonneg (x j))
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hcardR : ((s.card : ℝ)) ≤ (k : ℝ) := by exact_mod_cast (by omega : s.card ≤ k)
  have hmul : (k : ℝ) * (∑ j, x j ^ 2) < (k : ℝ) * (1 / (k : ℝ)) :=
    mul_lt_mul_of_pos_left h hkR
  have hone : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_one_div_cancel (ne_of_gt hkR)
  have hkey : (1 : ℝ) ≤ (k : ℝ) * ∑ j, x j ^ 2 := by
    have h1sq : (1 : ℝ) ≤ (∑ j ∈ s, x j) ^ 2 := by nlinarith
    have hstep : (s.card : ℝ) * ∑ j ∈ s, x j ^ 2 ≤ (k : ℝ) * ∑ j, x j ^ 2 :=
      mul_le_mul hcardR hsq_le (Finset.sum_nonneg (fun j _ => sq_nonneg _)) (by positivity)
    linarith [hCS, hstep]
  linarith

/-- Нормализация вектора `z` с суммой `c ≠ 0`: `x_j = z_j / c` (в Theorem 5: `z = T^{(b)}`,
`c = −c_{χ2}h₂⁻/2`, см. (24)). -/
def normalize {n : ℕ} (c : ℝ) (z : Fin n → ℝ) : Fin n → ℝ := fun j => z j / c

/-- **Theorem 5(a)**: если `Σ z_j = c < 0`, то некоторая координата отрицательна,
т.е. знаковый вектор совпадает с главным типом `(−1,…,−1)` хотя бы в одной позиции. -/
theorem thm5_main_type {n : ℕ} (z : Fin n → ℝ) {c : ℝ} (hc : c < 0)
    (hsum : ∑ j, z j = c) : ∃ j, z j < 0 := by
  have hcne : c ≠ 0 := ne_of_lt hc
  have hxsum : ∑ j, normalize c z j = 1 := by
    simp only [normalize]
    rw [← Finset.sum_div, hsum, div_self hcne]
  obtain ⟨j, hj⟩ := lemma1_exists_pos (normalize c z) hxsum
  refine ⟨j, ?_⟩
  have hzj : z j = normalize c z j * c := (div_mul_cancel₀ (z j) hcne).symm
  have hneg : normalize c z j * c < 0 := mul_neg_of_pos_of_neg hj hc
  rw [hzj]
  exact hneg

/-- **Theorem 5(b)**: если `‖z‖² ≥ c²`, то некоторая координата `≥ 0`, т.е. знаковый вектор
отличается от главного типа. -/
theorem thm5_differs_main_type {n : ℕ} (hn : 1 < n) (z : Fin n → ℝ) {c : ℝ} (hc : c < 0)
    (hsum : ∑ j, z j = c) (h : c ^ 2 ≤ ∑ j, z j ^ 2) : ∃ j, 0 ≤ z j := by
  have hcne : c ≠ 0 := ne_of_lt hc
  have hxsum : ∑ j, normalize c z j = 1 := by
    simp only [normalize]
    rw [← Finset.sum_div, hsum, div_self hcne]
  have hxn : 1 ≤ ∑ j, normalize c z j ^ 2 := by
    have heq : ∑ j, normalize c z j ^ 2 = (∑ j, z j ^ 2) / c ^ 2 := by
      simp only [normalize, div_pow, ← Finset.sum_div]
    rw [heq, le_div_iff₀ (by positivity : (0 : ℝ) < c ^ 2)]
    simpa using h
  obtain ⟨j, hj⟩ := lemma1_exists_nonpos hn (normalize c z) hxsum hxn
  refine ⟨j, ?_⟩
  have hzj : z j = normalize c z j * c := (div_mul_cancel₀ (z j) hcne).symm
  have hnn : 0 ≤ normalize c z j * c := mul_nonneg_of_nonpos_of_nonpos hj (le_of_lt hc)
  rw [hzj]
  exact hnn

/-- **Theorem 5(c)**: если `‖z‖² < c²/k`, то не менее `k+1` координат отрицательны,
т.е. знаковый вектор совпадает с главным типом хотя бы в `k+1` позициях. -/
theorem thm5_card_main_type {n k : ℕ} (hk1 : 1 ≤ k) (z : Fin n → ℝ) {c : ℝ} (hc : c < 0)
    (hsum : ∑ j, z j = c) (h : ∑ j, z j ^ 2 < c ^ 2 / k) :
    k + 1 ≤ (Finset.univ.filter (fun j => z j < 0)).card := by
  have hcne : c ≠ 0 := ne_of_lt hc
  have hxsum : ∑ j, normalize c z j = 1 := by
    simp only [normalize]
    rw [← Finset.sum_div, hsum, div_self hcne]
  have hx2 : ∑ j, normalize c z j ^ 2 < 1 / k := by
    have heq : ∑ j, normalize c z j ^ 2 = (∑ j, z j ^ 2) / c ^ 2 := by
      simp only [normalize, div_pow, ← Finset.sum_div]
    rw [heq, div_lt_iff₀ (by positivity : (0 : ℝ) < c ^ 2)]
    calc ∑ j, z j ^ 2 < c ^ 2 / k := h
      _ = (1 / k) * c ^ 2 := by ring
  have hres := lemma1_card_pos hk1 (normalize c z) hxsum hx2
  have hfilter : (Finset.univ.filter (fun j : Fin n => 0 < normalize c z j))
      = Finset.univ.filter (fun j : Fin n => z j < 0) := by
    apply Finset.filter_congr
    intro j _
    constructor
    · intro hj
      rcases (div_pos_iff.mp hj) with ⟨hz, hcpos⟩ | ⟨hz, _⟩
      · exact absurd hcpos (not_lt.mpr (le_of_lt hc))
      · exact hz
    · intro hz
      exact div_pos_of_neg_of_neg hz hc
  rwa [hfilter] at hres

-- ============================================================
-- §2. ШЕСТЫЕ СТЕПЕНИ: H₆ = {x⁶} ЧЕРЕЗ Finset.image И ПОДГРУППУ
-- ============================================================

/-- **H₆ = {x⁶ : x ∈ (ZMod p)ˣ}** как подгруппа — образ гомоморфизма возведения в 6-ю
степень (`powMonoidHom 6 : (ZMod p)ˣ →* (ZMod p)ˣ`). Это подгруппа `H` индекса 6 из §6. -/
def sixthPowerUnits (p : ℕ) [Fact p.Prime] : Subgroup (ZMod p)ˣ :=
  (powMonoidHom 6 : (ZMod p)ˣ →* (ZMod p)ˣ).range

/-- **Множество шестых степеней через `Finset.image`**: `{x⁶ : x ∈ (ZMod p)ˣ}`
(реализация «SixthPowerSet через образ `fun x ↦ x^6`»). -/
def sixthPowerFinset (p : ℕ) [Fact p.Prime] : Finset (ZMod p)ˣ :=
  Finset.univ.image (fun u : (ZMod p)ˣ => u ^ 6)

/-- **H′ — подгруппа квадратов** `(G/H′ = классы C_j, j = 1,2,3)`. -/
def squareUnits (p : ℕ) [Fact p.Prime] : Subgroup (ZMod p)ˣ :=
  (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).range

/-- Квадраты через `Finset.image`. -/
def squareFinset (p : ℕ) [Fact p.Prime] : Finset (ZMod p)ˣ :=
  Finset.univ.image (fun u : (ZMod p)ˣ => u ^ 2)

lemma mem_sixthPowerUnits {p : ℕ} [Fact p.Prime] {u : (ZMod p)ˣ} :
    u ∈ sixthPowerUnits p ↔ ∃ z : (ZMod p)ˣ, z ^ 6 = u := by
  rw [sixthPowerUnits, MonoidHom.mem_range]
  simp [powMonoidHom_apply]

lemma mem_sixthPowerFinset {p : ℕ} [Fact p.Prime] {u : (ZMod p)ˣ} :
    u ∈ sixthPowerFinset p ↔ ∃ z : (ZMod p)ˣ, z ^ 6 = u := by
  rw [sixthPowerFinset, Finset.mem_image]
  simp

lemma mem_squareUnits {p : ℕ} [Fact p.Prime] {u : (ZMod p)ˣ} :
    u ∈ squareUnits p ↔ ∃ z : (ZMod p)ˣ, z ^ 2 = u := by
  rw [squareUnits, MonoidHom.mem_range]
  simp [powMonoidHom_apply]

lemma mem_squareFinset {p : ℕ} [Fact p.Prime] {u : (ZMod p)ˣ} :
    u ∈ squareFinset p ↔ ∃ z : (ZMod p)ˣ, z ^ 2 = u := by
  rw [squareFinset, Finset.mem_image]
  simp

lemma sixthPowerFinset_eq_filter (p : ℕ) [Fact p.Prime] :
    sixthPowerFinset p = Finset.univ.filter (fun u : (ZMod p)ˣ => u ∈ sixthPowerUnits p) := by
  classical
  ext u
  rw [Finset.mem_filter, mem_sixthPowerFinset, mem_sixthPowerUnits]
  simp

lemma squareFinset_eq_filter (p : ℕ) [Fact p.Prime] :
    squareFinset p = Finset.univ.filter (fun u : (ZMod p)ˣ => u ∈ squareUnits p) := by
  classical
  ext u
  rw [Finset.mem_filter, mem_squareFinset, mem_squareUnits]
  simp

lemma sixthPowerFinset_card (p : ℕ) [Fact p.Prime] :
    (sixthPowerFinset p).card = Nat.card (sixthPowerUnits p) := by
  classical
  rw [sixthPowerFinset_eq_filter,
    ← Fintype.card_subtype (fun u : (ZMod p)ˣ => u ∈ sixthPowerUnits p)]
  exact Nat.card_eq_fintype_card.symm

lemma squareFinset_card (p : ℕ) [Fact p.Prime] :
    (squareFinset p).card = Nat.card (squareUnits p) := by
  classical
  rw [squareFinset_eq_filter,
    ← Fintype.card_subtype (fun u : (ZMod p)ˣ => u ∈ squareUnits p)]
  exact Nat.card_eq_fintype_card.symm

/-- `|G| = p − 1` для `G = (ZMod p)ˣ`. -/
lemma card_units (p : ℕ) [Fact p.Prime] : Fintype.card (ZMod p)ˣ = p - 1 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]

/-- **|H₆| = (p−1)/gcd(p−1,6)** — стандартная формула для образа степенной карты
в циклической группе (`IsCyclic.card_powMonoidHom_range`; ср. «подгруппа {x^q} порядка
(p−1)/gcd(q,p−1)»). -/
theorem sixthPowerUnits_card (p : ℕ) [Fact p.Prime] :
    Nat.card (sixthPowerUnits p) = (p - 1) / (p - 1).gcd 6 := by
  haveI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime (Fact.out)
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, card_units p]
  rw [sixthPowerUnits, IsCyclic.card_powMonoidHom_range, hcard]

/-- **|H′| = (p−1)/gcd(p−1,2) = (p−1)/2** при `p ≠ 2`. -/
theorem squareUnits_card (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.card (squareUnits p) = (p - 1) / 2 := by
  haveI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime (Fact.out)
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, card_units p]
  have h2 : 2 ∣ p - 1 := by
    obtain ⟨t, ht⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
    exact ⟨t, by omega⟩
  have hg : (p - 1).gcd 2 = 2 :=
    Nat.dvd_antisymm (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd h2 (dvd_refl 2))
  rw [squareUnits, IsCyclic.card_powMonoidHom_range, hcard, hg]

/-- `p ≡ 7 (mod 12) ⟹ 6 ∣ p−1`. -/
lemma six_dvd_of_mod12 (p : ℕ) (hp12 : p % 12 = 7) : 6 ∣ p - 1 := by
  have hq : p = 12 * (p / 12) + 7 := by
    have := Nat.div_add_mod p 12
    omega
  exact ⟨2 * (p / 12) + 1, by omega⟩

/-- `p ≡ 7 (mod 12)`: **|H₆| = (p−1)/6**. -/
theorem sixthPowerUnits_card_mod12 (p : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7) :
    Nat.card (sixthPowerUnits p) = (p - 1) / 6 := by
  have h6 : 6 ∣ p - 1 := six_dvd_of_mod12 p hp12
  have hg : (p - 1).gcd 6 = 6 :=
    Nat.dvd_antisymm (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd h6 (dvd_refl 6))
  rw [sixthPowerUnits_card, hg]

/-- `p ≡ 7 (mod 12)`: **|H′| = 3·|H₆|** — индекс `[H′ : H₆] = 3`
(«C₂ и C₃ — смежные классы H в H′ квадратов»). -/
theorem squareUnits_card_mod12 (p : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7) :
    Nat.card (squareUnits p) = 3 * Nat.card (sixthPowerUnits p) := by
  have hp2 : p ≠ 2 := by omega
  have h6 : 6 ∣ p - 1 := six_dvd_of_mod12 p hp12
  have hm : p - 1 = 6 * ((p - 1) / 6) := (Nat.mul_div_cancel' h6).symm
  rw [squareUnits_card p hp2, sixthPowerUnits_card_mod12 p hp12]
  conv_lhs => rw [hm]
  omega

-- ============================================================
-- §3. ДИСКРЕТНЫЙ ЛОГ И НЕПРИНАДЛЕЖНОСТЬ g², g⁴ ПОДГРУППЕ H₆
-- ============================================================

/-- Инъективность степеней генератора: `g^a = g^b` при `a,b < |G|` влечёт `a = b`. -/
lemma pow_inj_of_orderOf_eq_card {G : Type*} [Group G] [Fintype G] {g : G}
    (hg : orderOf g = Fintype.card G) {a b : ℕ}
    (ha : a < Fintype.card G) (hb : b < Fintype.card G) (hab : g ^ a = g ^ b) : a = b := by
  rcases le_total a b with hle | hle
  · have hd : g ^ (b - a) = 1 := by
      have hfac : g ^ b = g ^ a * g ^ (b - a) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hfac] at hab
      have h1 : g ^ a * g ^ (b - a) = g ^ a * 1 := by
        rw [mul_one]
        exact hab.symm
      exact mul_left_cancel h1
    have hdvd : orderOf g ∣ b - a := orderOf_dvd_iff_pow_eq_one.mpr hd
    rw [hg] at hdvd
    have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  · have hd : g ^ (a - b) = 1 := by
      have hfac : g ^ a = g ^ b * g ^ (a - b) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hfac] at hab
      have h1 : g ^ b * g ^ (a - b) = g ^ b * 1 := by
        rw [mul_one]
        exact hab
      exact mul_left_cancel h1
    have hdvd : orderOf g ∣ a - b := orderOf_dvd_iff_pow_eq_one.mpr hd
    rw [hg] at hdvd
    have h0 : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega

/-- **Существование дискретного лога**: если `g` — генератор (порядок = мощности группы),
то каждый элемент есть `g^k`. -/
lemma exists_pow_eq_of_orderOf_eq_card {G : Type*} [Group G] [Fintype G] {g : G}
    (hg : orderOf g = Fintype.card G) (y : G) : ∃ k : ℕ, g ^ k = y := by
  classical
  have hinj : Set.InjOn (fun k : ℕ => g ^ k) ↑(Finset.range (Fintype.card G)) := by
    intro a ha b hb hab
    exact pow_inj_of_orderOf_eq_card hg (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  have hcard : ((Finset.range (Fintype.card G)).image (fun k => g ^ k)).card
      = Fintype.card G := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have huniv : (Finset.range (Fintype.card G)).image (fun k => g ^ k) = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  have hy : y ∈ (Finset.range (Fintype.card G)).image (fun k => g ^ k) := by
    rw [huniv]
    exact Finset.mem_univ y
  rcases Finset.mem_image.mp hy with ⟨k, _, hk⟩
  exact ⟨k, hk⟩

/-- **Ключевой факт §6**: при `p ≡ 7 (mod 12)` и первообразном корне `g`
элемент `g²` не лежит в H₆ (иначе `C₂ = C₁`). -/
theorem pow_two_not_mem_sixthPowerUnits (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : orderOf g = p - 1) (hp12 : p % 12 = 7) : g ^ 2 ∉ sixthPowerUnits p := by
  intro hmem
  rw [mem_sixthPowerUnits] at hmem
  obtain ⟨z, hz⟩ := hmem
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := card_units p
  have hg' : orderOf g = Fintype.card (ZMod p)ˣ := by
    rw [hcard]
    exact hg
  obtain ⟨t, ht⟩ := exists_pow_eq_of_orderOf_eq_card (G := (ZMod p)ˣ) hg' z
  have hz6 : (g ^ t) ^ 6 = g ^ 2 := by
    rw [ht]
    exact hz
  have h6t : g ^ (6 * t) = g ^ 2 := by
    have h : g ^ (t * 6) = g ^ 2 := by simpa [pow_mul] using hz6
    simpa [mul_comm] using h
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · rw [ht0, pow_zero] at ht
    have hg2 : g ^ 2 = 1 := by
      rw [← ht] at hz
      simpa using hz.symm
    have hdvd : orderOf g ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hg2
    rw [hg] at hdvd
    have hle : p - 1 ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hp7 : 7 ≤ p := by omega
    omega
  · have hcancel : g ^ (6 * t - 2) = 1 := by
      have hfac : g ^ (6 * t) = g ^ (6 * t - 2) * g ^ 2 := by
        rw [← pow_add]
        congr 1
        omega
      rw [hfac] at h6t
      have h1 : g ^ (6 * t - 2) * g ^ 2 = 1 * g ^ 2 := by
        rw [one_mul]
        exact h6t
      exact mul_right_cancel h1
    have hdvd : orderOf g ∣ 6 * t - 2 := orderOf_dvd_iff_pow_eq_one.mpr hcancel
    rw [hg] at hdvd
    have h6dvd' : 6 ∣ p - 1 := six_dvd_of_mod12 p hp12
    have h6dvd : 6 ∣ 6 * t - 2 := Nat.dvd_trans h6dvd' hdvd
    have hm0 : (6 * t - 2) % 6 = 0 := Nat.mod_eq_zero_of_dvd h6dvd
    have hm4 : (6 * t - 2) % 6 = 4 := by omega
    omega

/-- `g⁴ ∉ H₆` (следствие `g² ∉ H₆`: `g² = (g⁴)⁻¹·g⁶`). -/
theorem pow_four_not_mem_sixthPowerUnits (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : orderOf g = p - 1) (hp12 : p % 12 = 7) : g ^ 4 ∉ sixthPowerUnits p := by
  intro h4
  have h6mem : g ^ 6 ∈ sixthPowerUnits p := by
    rw [mem_sixthPowerUnits]
    exact ⟨g, rfl⟩
  have h2mem : g ^ 2 ∈ sixthPowerUnits p := by
    have hg2 : g ^ 2 = (g ^ 4)⁻¹ * g ^ 6 := by group
    rw [hg2]
    exact mul_mem (inv_mem h4) h6mem
  exact pow_two_not_mem_sixthPowerUnits p hg hp12 h2mem

/-- `(g²)^k ∉ H₆` для `k = 1, 2`. -/
lemma pow_two_pow_not_mem {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : orderOf g = p - 1) (hp12 : p % 12 = 7) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    (g ^ 2) ^ k ∉ sixthPowerUnits p := by
  rcases hk with rfl | rfl
  · simpa using pow_two_not_mem_sixthPowerUnits p hg hp12
  · have h42 : (g ^ 2) ^ 2 = g ^ 4 := by
      rw [← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num]
    rw [h42]
    exact pow_four_not_mem_sixthPowerUnits p hg hp12

-- ============================================================
-- §4. КЛАССЫ C_j = g^{2(j−1)}H₆ И РАЗБИЕНИЕ КВАДРАТОВ
-- ============================================================

/-- Вспомогательное тождество: `(a·b³)² = a²·b⁶` (в коммутативной группе). -/
lemma mul_cube_sq_eq {G : Type*} [CommMonoid G] (a b : G) :
    (a * b ^ 3) ^ 2 = a ^ 2 * b ^ 6 := by
  rw [mul_pow, ← pow_mul, show 3 * 2 = 6 by norm_num]

/-- **Класс `C_j = g^{2(j−1)}·H₆`** (`j = 1,2,3`) как Finset-образ H₆. -/
def classC (p : ℕ) [Fact p.Prime] (g : (ZMod p)ˣ) (j : ℕ) : Finset (ZMod p)ˣ :=
  (sixthPowerFinset p).image (fun u => g ^ (2 * (j - 1)) * u)

lemma mem_classC {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ} {j : ℕ} {u : (ZMod p)ˣ} :
    u ∈ classC p g j ↔ ∃ h ∈ sixthPowerFinset p, g ^ (2 * (j - 1)) * h = u := by
  rw [classC, Finset.mem_image]

lemma classC_card (p : ℕ) [Fact p.Prime] (g : (ZMod p)ˣ) (j : ℕ) :
    (classC p g j).card = Nat.card (sixthPowerUnits p) := by
  rw [classC, Finset.card_image_of_injOn]
  · exact sixthPowerFinset_card p
  · intro a _ b _ hab
    exact mul_left_cancel hab

/-- Каждый класс `C_j` (`j = 1,2,3`) лежит в квадратах: `g^{2(j−1)}z⁶ = (g^{j−1}z³)²`. -/
lemma classC_subset_squareFinset (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ} {j : ℕ}
    (hj : j = 1 ∨ j = 2 ∨ j = 3) : classC p g j ⊆ squareFinset p := by
  intro u hu
  rw [mem_classC] at hu
  obtain ⟨h, hh, he⟩ := hu
  rw [mem_sixthPowerFinset] at hh
  obtain ⟨z, rfl⟩ := hh
  rw [mem_squareFinset]
  rcases hj with rfl | rfl | rfl
  · refine ⟨z ^ 3, ?_⟩
    rw [← he]
    simpa using mul_cube_sq_eq (1 : (ZMod p)ˣ) z
  · refine ⟨g * z ^ 3, ?_⟩
    rw [← he]
    simpa [show (2 : ℕ) * (2 - 1) = 2 by norm_num] using mul_cube_sq_eq g z
  · refine ⟨g ^ 2 * z ^ 3, ?_⟩
    rw [← he]
    have h42 : ((g ^ 2 : (ZMod p)ˣ)) ^ 2 = g ^ 4 := by
      rw [← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num]
    rw [show (2 : ℕ) * (3 - 1) = 4 by norm_num, ← h42]
    exact mul_cube_sq_eq (g ^ 2) z

/-- **Дизъюнктность классов** `C_j` (`j ∈ {1,2,3}`): если `u ∈ C_j ∩ C_{j'}`, `j ≠ j'`,
то `g^{2(j−j')} ∈ H₆`, а `(g²)^{±1}, (g²)^{±2} ∉ H₆`. -/
lemma classC_disjoint (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ} (hg : orderOf g = p - 1)
    (hp12 : p % 12 = 7) {j j' : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3) (hj1' : 1 ≤ j')
    (hj3' : j' ≤ 3) (hne : j ≠ j') :
    Disjoint (classC p g j) (classC p g j') := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  rw [mem_classC] at hu hu'
  obtain ⟨h₁, hh₁, heq₁⟩ := hu
  obtain ⟨h₂, hh₂, heq₂⟩ := hu'
  rw [sixthPowerFinset, Finset.mem_image] at hh₁ hh₂
  obtain ⟨z₁, _, hz₁⟩ := hh₁
  obtain ⟨z₂, _, hz₂⟩ := hh₂
  have hmain : g ^ (2 * (j - 1)) * z₁ ^ 6 = g ^ (2 * (j' - 1)) * z₂ ^ 6 := by
    rw [hz₁, hz₂]
    exact heq₁.trans heq₂.symm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hk : j' - j = 1 ∨ j' - j = 2 := by omega
    have hfac : g ^ (2 * (j' - 1)) = g ^ (2 * (j - 1)) * (g ^ 2) ^ (j' - j) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hcancel : z₁ ^ 6 = (g ^ 2) ^ (j' - j) * z₂ ^ 6 := by
      have h' : g ^ (2 * (j - 1)) * z₁ ^ 6
          = g ^ (2 * (j - 1)) * ((g ^ 2) ^ (j' - j) * z₂ ^ 6) := by
        rw [hfac] at hmain
        rw [mul_assoc] at hmain
        exact hmain
      exact mul_left_cancel h'
    have hmem : (g ^ 2) ^ (j' - j) ∈ sixthPowerUnits p := by
      rw [mem_sixthPowerUnits]
      refine ⟨z₁ * z₂⁻¹, ?_⟩
      have hinv : z₁ ^ 6 * (z₂ ^ 6)⁻¹ = (g ^ 2) ^ (j' - j) := by
        rw [hcancel, mul_assoc, mul_inv_cancel, mul_one]
      calc (z₁ * z₂⁻¹) ^ 6 = z₁ ^ 6 * (z₂ ^ 6)⁻¹ := by rw [mul_pow, inv_pow]
        _ = (g ^ 2) ^ (j' - j) := hinv
    exact pow_two_pow_not_mem hg hp12 hk hmem
  · have hk : j - j' = 1 ∨ j - j' = 2 := by omega
    have hfac : g ^ (2 * (j - 1)) = g ^ (2 * (j' - 1)) * (g ^ 2) ^ (j - j') := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hcancel : z₂ ^ 6 = (g ^ 2) ^ (j - j') * z₁ ^ 6 := by
      have h' : g ^ (2 * (j' - 1)) * z₂ ^ 6
          = g ^ (2 * (j' - 1)) * ((g ^ 2) ^ (j - j') * z₁ ^ 6) := by
        rw [hfac] at hmain
        rw [mul_assoc] at hmain
        exact hmain.symm
      exact mul_left_cancel h'
    have hmem : (g ^ 2) ^ (j - j') ∈ sixthPowerUnits p := by
      rw [mem_sixthPowerUnits]
      refine ⟨z₂ * z₁⁻¹, ?_⟩
      have hinv : z₂ ^ 6 * (z₁ ^ 6)⁻¹ = (g ^ 2) ^ (j - j') := by
        rw [hcancel, mul_assoc, mul_inv_cancel, mul_one]
      calc (z₂ * z₁⁻¹) ^ 6 = z₂ ^ 6 * (z₁ ^ 6)⁻¹ := by rw [mul_pow, inv_pow]
        _ = (g ^ 2) ^ (j - j') := hinv
    exact pow_two_pow_not_mem hg hp12 hk hmem

/-- **Разбиение квадратов** (§6: «Для `q = 6` группа `H` — шестые степени в `G` и равна
классу `C₁`; `C₂` и `C₃` — смежные классы `H` в группе `H′` квадратов»):
`H′ = C₁ ∪ C₂ ∪ C₃` (дизъюнктное объединение). -/
theorem squareFinset_eq_classes (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : orderOf g = p - 1) (hp12 : p % 12 = 7) :
    squareFinset p = classC p g 1 ∪ classC p g 2 ∪ classC p g 3 := by
  have hs1 : classC p g 1 ⊆ squareFinset p :=
    classC_subset_squareFinset p (Or.inl rfl)
  have hs2 : classC p g 2 ⊆ squareFinset p :=
    classC_subset_squareFinset p (Or.inr (Or.inl rfl))
  have hs3 : classC p g 3 ⊆ squareFinset p :=
    classC_subset_squareFinset p (Or.inr (Or.inr rfl))
  have hsub : classC p g 1 ∪ classC p g 2 ∪ classC p g 3 ⊆ squareFinset p := by
    intro u hu
    rcases Finset.mem_union.mp hu with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact hs1 h1
      · exact hs2 h2
    · exact hs3 h3
  have hd12 : Disjoint (classC p g 1) (classC p g 2) :=
    classC_disjoint p hg hp12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hd13 : Disjoint (classC p g 1) (classC p g 3) :=
    classC_disjoint p hg hp12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hd23 : Disjoint (classC p g 2) (classC p g 3) :=
    classC_disjoint p hg hp12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hdu : Disjoint (classC p g 1 ∪ classC p g 2) (classC p g 3) := by
    rw [Finset.disjoint_left]
    intro u hu hu3
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact (Finset.disjoint_left.mp hd13) h1 hu3
    · exact (Finset.disjoint_left.mp hd23) h2 hu3
  have hcard_rhs : (classC p g 1 ∪ classC p g 2 ∪ classC p g 3).card
      = 3 * Nat.card (sixthPowerUnits p) := by
    rw [Finset.card_union_of_disjoint hdu, Finset.card_union_of_disjoint hd12,
      classC_card p g 1, classC_card p g 2, classC_card p g 3]
    ring
  have hcard_lhs : (squareFinset p).card = 3 * Nat.card (sixthPowerUnits p) := by
    rw [squareFinset_card p, squareUnits_card_mod12 p hp12]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_lhs, hcard_rhs])).symm

-- ============================================================
-- §5. СУММЫ S_j, ДЕВИАЦИИ T_j И АНАЛОГ (24)
-- ============================================================

/-- **`S_j^{(b)} = Σ_{k∈C_j} θ_b(k)`** — сумма функции девиации цифр по классу
`C_j = g^{2(j−1)}H₆` (для `q = 6`, `j = 1,2,3`). -/
def S6 (p b : ℕ) [Fact p.Prime] (g : (ZMod p)ˣ) (j : ℕ) : ℕ :=
  ∑ u ∈ classC p g j, GiriSurvey.theta p b (u : ZMod p).val

/-- **`E^{(b)} = (b−1)(p−1)/12`** — ожидаемое значение `S_j` при `q = 6` (формула (8)). -/
def E6 (p b : ℕ) : ℚ := ((b : ℚ) - 1) * ((p : ℚ) - 1) / 12

/-- **`T_j^{(b)} = S_j^{(b)} − E^{(b)}`** — компоненты вектора девиаций `T^{(b)}` (§6, n = 3). -/
def T6 (p b : ℕ) [Fact p.Prime] (g : (ZMod p)ˣ) (j : ℕ) : ℚ :=
  (S6 p b g j : ℚ) - E6 p b

/-- Вектор девиаций `T^{(b)} : Fin 3 → ℚ`. -/
def T6vec (p b : ℕ) [Fact p.Prime] (g : (ZMod p)ˣ) : Fin 3 → ℚ := fun j => T6 p b g (j + 1)

/-- Квадрат нормы `‖T^{(b)}‖²` (в форме суммы квадратов компонент). -/
def normSq6 (p b : ℕ) [Fact p.Prime] (g : (ZMod p)ˣ) : ℚ :=
  ∑ j : Fin 3, (T6vec p b g j) ^ 2

/-- **Сумма по трём классам = сумма по квадратам**: `S₁ + S₂ + S₃ = Σ_{k∈H′} θ_b(k)`
(следствие разбиения `H′ = C₁ ⊔ C₂ ⊔ C₃`). -/
lemma sum_S6_eq_squareFinset (p b : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : orderOf g = p - 1) (hp12 : p % 12 = 7) :
    S6 p b g 1 + S6 p b g 2 + S6 p b g 3
      = ∑ u ∈ squareFinset p, GiriSurvey.theta p b (u : ZMod p).val := by
  have hpart := squareFinset_eq_classes p hg hp12
  have hd12 : Disjoint (classC p g 1) (classC p g 2) :=
    classC_disjoint p hg hp12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hdu : Disjoint (classC p g 1 ∪ classC p g 2) (classC p g 3) := by
    rw [Finset.disjoint_left]
    intro u hu hu3
    have hd13 : Disjoint (classC p g 1) (classC p g 3) :=
      classC_disjoint p hg hp12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    have hd23 : Disjoint (classC p g 2) (classC p g 3) :=
      classC_disjoint p hg hp12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact (Finset.disjoint_left.mp hd13) h1 hu3
    · exact (Finset.disjoint_left.mp hd23) h2 hu3
  rw [hpart, Finset.sum_union hdu, Finset.sum_union hd12]
  simp only [S6]

-- ============================================================
-- §6. МОСТ К GiriSurvey.Sqr: Σ_{H′} θ_b = S_QR (сумма §4 при q = 2)
-- ============================================================

lemma valU_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (fun u : (ZMod p)ˣ => ((u : ZMod p)).val) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro a b h
  exact Units.ext (ZMod.val_injective p h)

/-- `χ₂(u) = 1` для квадрата `u ∈ H′`. -/
lemma chi2_eq_one_of_mem_squareFinset (p : ℕ) [Fact p.Prime] {u : (ZMod p)ˣ}
    (hu : u ∈ squareFinset p) : GiriSurvey.chi2 p (u : ZMod p) = 1 := by
  rw [mem_squareFinset] at hu
  obtain ⟨v, hv⟩ := hu
  have hvu : (u : ZMod p) = (v : ZMod p) ^ 2 := by
    rw [← hv]
    push_cast
    ring
  rw [hvu, map_pow, pow_two, GiriSurvey.chi2_sq p (Units.ne_zero v)]

/-- Обратно: `χ₂(u) = 1` влечёт `u ∈ H′`. -/
lemma mem_squareFinset_of_chi2_eq_one (p : ℕ) [Fact p.Prime] {u : (ZMod p)ˣ}
    (hu : GiriSurvey.chi2 p (u : ZMod p) = 1) : u ∈ squareFinset p := by
  have hu0 : (u : ZMod p) ≠ 0 := Units.ne_zero u
  have hq : quadraticChar (ZMod p) (u : ZMod p) = 1 := by
    have h' : ((quadraticChar (ZMod p) (u : ZMod p) : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
      simpa [GiriSurvey.chi2_apply] using hu
    exact_mod_cast h'
  obtain ⟨w, hw⟩ := (quadraticChar_one_iff_isSquare hu0).mp hq
  have hw0 : w ≠ 0 := by
    intro h0
    have hzero : (u : ZMod p) = 0 := by
      rw [hw, h0, mul_zero]
    exact hu0 hzero
  rw [mem_squareFinset]
  refine ⟨(isUnit_iff_ne_zero.mpr hw0).unit, ?_⟩
  refine Units.ext ?_
  push_cast
  have hspec : (((isUnit_iff_ne_zero.mpr hw0).unit : ZMod p)) = w := IsUnit.unit_spec _
  rw [hspec, pow_two]
  exact hw.symm

/-- Образ `H′` под `val` — в точности квадратичные вычеты `{k ∈ [1,p−1] : χ₂(k) = 1}`. -/
lemma squareFinset_image_val (p : ℕ) [Fact p.Prime] :
    (squareFinset p).image (fun u : (ZMod p)ˣ => ((u : ZMod p)).val)
      = (Finset.Icc 1 (p - 1)).filter
          (fun k : ℕ => GiriSurvey.chi2 p (k : ZMod p) = 1) := by
  ext k
  constructor
  · intro hk
    rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [Finset.mem_Icc]
      constructor
      · exact Nat.pos_of_ne_zero (by
          rw [ZMod.val_ne_zero]
          exact Units.ne_zero u)
      · have := ZMod.val_lt (u : ZMod p)
        omega
    · have hu1 := chi2_eq_one_of_mem_squareFinset p hu
      simpa [ZMod.natCast_zmod_val] using hu1
  · intro hk
    rw [Finset.mem_filter] at hk
    obtain ⟨hkI, hk1⟩ := hk
    rw [Finset.mem_Icc] at hkI
    obtain ⟨hk_ge, hk_lt⟩ := hkI
    have hk0 : (k : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := Nat.le_of_dvd (by omega) h0
      omega
    have hspec : (((isUnit_iff_ne_zero.mpr hk0).unit : ZMod p)) = (k : ZMod p) :=
      IsUnit.unit_spec _
    have hu : (isUnit_iff_ne_zero.mpr hk0).unit ∈ squareFinset p := by
      apply mem_squareFinset_of_chi2_eq_one
      rw [hspec]
      exact hk1
    refine Finset.mem_image.mpr ⟨(isUnit_iff_ne_zero.mpr hk0).unit, hu, ?_⟩
    rw [hspec, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k < p)]

/-- **Σ_{k∈H′} θ_b(k) = S_QR^{(b)}** — мост к классовой сумме q = 2 из
`giri_survey.lean` (`GiriSurvey.Sqr`). -/
theorem sum_squareFinset_eq_Sqr (p b : ℕ) [Fact p.Prime] :
    (∑ u ∈ squareFinset p, GiriSurvey.theta p b (u : ZMod p).val) = GiriSurvey.Sqr p b := by
  classical
  have hinj : Set.InjOn (fun u : (ZMod p)ˣ => ((u : ZMod p)).val) ↑(squareFinset p) :=
    fun a _ b _ h => valU_injective p h
  have h1 : (∑ u ∈ squareFinset p, GiriSurvey.theta p b (u : ZMod p).val)
      = ∑ k ∈ (squareFinset p).image (fun u : (ZMod p)ˣ => ((u : ZMod p)).val),
          GiriSurvey.theta p b k :=
    (Finset.sum_image (s := squareFinset p)
      (g := fun u : (ZMod p)ˣ => ((u : ZMod p)).val)
      (f := fun k => GiriSurvey.theta p b k)
      (fun a _ b _ h => valU_injective p h)).symm
  rw [h1, squareFinset_image_val p]
  rfl

/-- **Аналог (24) §6**: сумма трёх компонент вектора девиаций `T^{(b)}` равна
`(b − χ₂(b))·B_{χ₂}/2`, т.е. `−c_{χ2}h₂⁻/2` (в форме Бернулли-характера).
Проверено численно для Table 1/2. -/
theorem sum_T6_eq (p b : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : orderOf g = p - 1) (hp12 : p % 12 = 7) (hb : ¬ p ∣ b) :
    ((T6 p b g 1 + T6 p b g 2 + T6 p b g 3 : ℚ) : ℂ)
      = ((b : ℂ) - GiriSurvey.chi2 p (b : ZMod p))
          * GiriSurvey.Bchi p (GiriSurvey.chi2 p) / 2 := by
  have hS := sum_S6_eq_squareFinset p b hg hp12
  have hS2 := sum_squareFinset_eq_Sqr p b
  have hcast : ((S6 p b g 1 + S6 p b g 2 + S6 p b g 3 : ℕ) : ℂ)
      = (GiriSurvey.Sqr p b : ℂ) := by
    rw [hS, hS2]
  calc ((T6 p b g 1 + T6 p b g 2 + T6 p b g 3 : ℚ) : ℂ)
      = ((S6 p b g 1 + S6 p b g 2 + S6 p b g 3 : ℕ) : ℂ)
          - ((b : ℂ) - 1) * ((p : ℂ) - 1) / 4 := by
        unfold T6 E6
        push_cast
        ring_nf
    _ = (GiriSurvey.Sqr p b : ℂ) - ((b : ℂ) - 1) * ((p : ℂ) - 1) / 4 := by rw [hcast]
    _ = ((b : ℂ) - GiriSurvey.chi2 p (b : ZMod p))
          * GiriSurvey.Bchi p (GiriSurvey.chi2 p) / 2 :=
        GiriSurvey.giri_q2_deviation p b hb

end GiriSurvey3
