import Mathlib

/-!
# macmillan_minmax.lean — MacMillan–Sondow: симметрии начальных сумм символа Лежандра

Lean-минимум к статье: **K. MacMillan, J. Sondow, «Initial Sums of the Legendre
Symbol: Is min + max ≥ 0?», Springer Proc. Math. Stat. 220 (2017), 205–214**
(DOI 10.1007/978-3-319-68032-3_14).

## Постановка (по полному абстракту Springer)

Для нечётного простого `p` пусть `χ(a) = (a/p)` — символ Лежандра и

    S(k) = Σ_{a=1}^{k} (a/p),   0 < k < p.

Сондова (вычисления на первых 25000 простых) высказал гипотезу

    min_{0<k<p} S(k) + max_{0<k<p} S(k) ≥ 0,
    причём неравенство строгое ⟺ p ≡ 3 (mod 4).

В статье 2017 г. доказаны:
1. при `p ≡ 1 (mod 4)` — **равенство** `min + max = 0`;
2. при `3 ≠ p ≡ 3 (mod 4)` — `max S(k) > h(−p)` (класс-число `ℚ(√−p)`);
3. расширения на символы Якоби и Кронекера.

Строгое неравенство `min + max > 0` при `p ≡ 3 (mod 4)` (пункт гипотезы)
остаётся **открытым**; статья доказывает лишь частичный результат `max > h(−p)`.

## Что формализовано в этом файле (0 sorry, без axiom / native_decide / unsafe)

* **§2.** Полный период: `Σ_{a=0}^{p−1} (a/p) = 0` (`sum_range_chi_eq_zero`;
  мост `range p ↔ ZMod p` через `Finset.sum_nbij'` и `quadraticChar_sum_zero`).
* **§3.** **Главная лемма — симметрия отражения** (`S_reflect`):

      S(p−1−k) = −(−1/p) · S(k),    0 ≤ k ≤ p−1,

  эквивалентно `S(p−1−k) = −χ(−1)·S(k)`. Элементарное доказательство: `S(p−1) = 0`,
  разложение суммы по `Ico (p−k) p` и подстановка `a ↔ p−1−j`
  (`χ(p−1−j) = χ(−1)·χ(j+1)`), `S(0) = 0`.
* **§4.** Следствия по модулю 4:
  * `p ≡ 1 (mod 4)`: `S(p−1−k) = −S(k)`; в частности **сумма по половине периода
    равна нулю**, `S((p−1)/2) = 0` (`S_half_eq_zero`);
  * `p ≡ 3 (mod 4)`: `S(p−1−k) = S(k)` (палиндромность);
  * значение `χ(−1) = (−1/p) = ±1` вычисляется через `χ₄` (`ZMod.χ₄_nat_*`).
* **§5.** **min + max = 0 при p ≡ 1 (mod 4)** (`min_add_max_eq_zero`) —
  теорема 1 статьи, доказуемая чисто из симметрии: множество значений `S`
  замкнуто относительно `x ↦ −x` (отражение `k ↦ p−1−k`), а для
  конечно-замкнутого множества `min' + max' = 0` (`min_add_max_of_neg`).
  Дополнительно: `min = −max`, `0 ∈ vals`, `min ≤ 0 ≤ max`.
* **§6.** Машинно-проверенные численные свидетели: таблицы `S(k)` для
  `p = 7, 11, 13` (min/max, палиндром/антисимметрия), вычисляемые `decide`.

Замечание о диапазоне: M–S берут `0 < k < p`. Наше множество `vals`
использует `0 ≤ k ≤ p−1`; добавленное значение `S(0) = 0` совпадает с
`S(p−1) = 0`, уже присутствующим при `0 < k < p`, поэтому минимум и максимум
не меняются (см. комментарий у `vals`).

## Что НЕ формализовано (см. TODO в конце файла и отчёт)

* открытая гипотеза `min + max > 0` при `p ≡ 3 (mod 4)`;
* теорема `max S(k) > h(−p)` — требует класс-числа ↔ суммы Дирихле;
* неравенство Дирихле `Σ_{0<a<p/2} (a/p) ≥ 0` (строгое ⟺ `p ≡ 3 (mod 4)`);
* расширения на символы Якоби/Кронекера.
-/

noncomputable section

open scoped BigOperators

set_option linter.style.haveILetI false

namespace MacMillanMinMax

open Finset

variable (p : ℕ) [Fact p.Prime]

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- `chi p a = (a/p)` — символ Лежандра как функция на `ℕ`
(значение `0` при `p ∣ a`). -/
def chi (a : ℕ) : ℤ := legendreSym p (a : ℤ)

/-- Начальная сумма: `S(k) = Σ_{a=0}^{k} (a/p) = Σ_{a=1}^{k} (a/p)`,
`0 ≤ k ≤ p−1` (слагаемое `a = 0` нулевое). -/
def S (k : ℕ) : ℤ := ∑ a ∈ Finset.range (k + 1), chi p a

/-- Множество значений `S(0), …, S(p−1)`. Значение `S(p−1) = 0` уже входит,
поэтому добавление `k = 0` к диапазону `0 < k < p` из M–S не меняет
`min` и `max` (оба множества содержат `0`). -/
def vals : Finset ℤ := (Finset.range p).image (fun k => S p k)

-- ============================================================
-- §2. ПОЛНЫЙ ПЕРИОД: Σ χ(a) = 0
-- ============================================================

/-- Мост: сумма по `ZMod p` (все вычеты) равна сумме по `0 ≤ a < p`. -/
lemma sum_range_cast_eq_sum_univ :
    (∑ a ∈ Finset.range p, quadraticChar (ZMod p) (a : ZMod p))
      = ∑ x : ZMod p, quadraticChar (ZMod p) x := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  refine (Finset.sum_nbij'
    (s := Finset.univ) (t := Finset.range p)
    (f := fun x : ZMod p => quadraticChar (ZMod p) x)
    (g := fun a : ℕ => quadraticChar (ZMod p) (a : ZMod p))
    (fun x : ZMod p => x.val) (fun a : ℕ => (a : ZMod p)) ?_ ?_ ?_ ?_ ?_).symm
  · intro x _
    exact Finset.mem_range.mpr x.val_lt
  · intro a _
    exact Finset.mem_univ _
  · intro x _
    exact ZMod.natCast_zmod_val x
  · intro a ha
    exact ZMod.val_cast_of_lt (Finset.mem_range.mp ha)
  · intro x _
    rw [ZMod.natCast_zmod_val]

/-- `Σ_{a=0}^{p−1} (a/p) = 0` — сумма нетривиального квадратичного
характера по полному периоду (`quadraticChar_sum_zero`). -/
lemma sum_range_chi_eq_zero (hp2 : p ≠ 2) : ∑ a ∈ Finset.range p, chi p a = 0 := by
  have h1 : ∑ a ∈ Finset.range p, chi p a
      = ∑ a ∈ Finset.range p, quadraticChar (ZMod p) (a : ZMod p) := by
    apply Finset.sum_congr rfl
    intro a _
    show legendreSym p (a : ℤ) = quadraticChar (ZMod p) (a : ZMod p)
    unfold legendreSym
    push_cast
    rfl
  rw [h1, sum_range_cast_eq_sum_univ]
  exact quadraticChar_sum_zero (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp2)

-- ============================================================
-- §3. СИММЕТРИЯ ОТРАЖЕНИЯ
-- ============================================================

/-- В `ZMod p`: `p − b ≡ −b` (для `b ≤ p`). -/
lemma natCast_p_sub (b : ℕ) (hb : b ≤ p) :
    ((p - b : ℕ) : ZMod p) = -(b : ZMod p) := by
  have h1 : ((p - b : ℕ) : ZMod p) + (b : ZMod p) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hb, ZMod.natCast_self]
  exact (eq_neg_iff_add_eq_zero).mpr h1

/-- `(p−b / p) = (−b / p)` для `b ≤ p`. -/
lemma legendreSym_p_sub (b : ℕ) (hb : b ≤ p) :
    legendreSym p ((p - b : ℕ) : ℤ) = legendreSym p (-(b : ℤ)) := by
  unfold legendreSym
  have hcast : ((p - b : ℕ) : ZMod p) = -(b : ZMod p) := natCast_p_sub p b hb
  push_cast
  exact congrArg (quadraticCharFun (ZMod p)) (by simpa using hcast)

/-- Терм отражения: `χ(p−1−j) = (−1/p)·χ(j+1)` при `j+1 ≤ p`. -/
lemma chi_reflect (j : ℕ) (hj : j + 1 ≤ p) :
    chi p (p - 1 - j) = legendreSym p (-1) * chi p (j + 1) := by
  have h1 : p - 1 - j = p - (j + 1) := by omega
  have hsym : legendreSym p ((p - (j + 1) : ℕ) : ℤ)
      = legendreSym p (-(↑(j + 1) : ℤ)) := legendreSym_p_sub p (j + 1) hj
  unfold chi
  rw [h1, hsym]
  have hm : (-(↑(j + 1) : ℤ)) = (-1) * (↑(j + 1) : ℤ) := by ring
  rw [hm, legendreSym.mul]

/-- `S(k) = Σ_{j<k} χ(j+1)` (слагаемое `a = 0` нулевое). -/
lemma S_eq_sum_succ (k : ℕ) : S p k = ∑ j ∈ Finset.range k, chi p (j + 1) := by
  unfold S
  rw [Finset.sum_range_succ']
  simp [chi]

/-- **Симметрия отражения MacMillan–Sondow**:
`S(p−1−k) = −(−1/p)·S(k)` для `0 ≤ k ≤ p−1`, `p ≠ 2` простое.

Доказательство: `S(p−1) + 0 = Σ_{a<p} χ(a) = 0` расщепляется
(`sum_range_add_sum_Ico`) на `S(p−1−k) + Σ_{a ∈ Ico (p−k) p} χ(a) = 0`;
замена `a = p−1−j` (`Finset.sum_nbij'`) и `chi_reflect` дают
`Σ_{a ∈ Ico (p−k) p} χ(a) = (−1/p)·S(k)`. -/
theorem S_reflect (hp2 : p ≠ 2) (k : ℕ) (hk : k ≤ p - 1) :
    S p (p - 1 - k) = -legendreSym p (-1) * S p k := by
  have hS : S p k = ∑ j ∈ Finset.range k, chi p (j + 1) := S_eq_sum_succ p k
  have htot : ∑ a ∈ Finset.range p, chi p a = 0 := sum_range_chi_eq_zero p hp2
  have hsplit : S p (p - 1 - k) + ∑ a ∈ Finset.Ico (p - k) p, chi p a = 0 := by
    have h := Finset.sum_range_add_sum_Ico (chi p) (Nat.sub_le p k)
    rw [htot] at h
    rw [show S p (p - 1 - k) = ∑ a ∈ Finset.range (p - k), chi p a from by
      unfold S
      rw [show (p - 1 - k) + 1 = p - k from by
        rw [← Nat.sub_add_comm (n := p - 1) (m := 1) (k := k) hk,
          Nat.sub_add_cancel (Fact.out : p.Prime).one_le]]]
    exact h
  have hIco : ∑ a ∈ Finset.Ico (p - k) p, chi p a
      = ∑ j ∈ Finset.range k, chi p (p - 1 - j) := by
    refine (Finset.sum_nbij' (s := Finset.range k) (t := Finset.Ico (p - k) p)
      (f := fun j : ℕ => chi p (p - 1 - j))
      (g := fun a : ℕ => chi p a)
      (fun j : ℕ => p - 1 - j) (fun a : ℕ => p - 1 - a) ?_ ?_ ?_ ?_ ?_).symm
    · intro j hj
      simp only [Finset.mem_Ico]
      have hj' : j < k := Finset.mem_range.mp hj
      omega
    · intro a ha
      simp only [Finset.mem_range]
      have ha' := Finset.mem_Ico.mp ha
      omega
    · intro j hj
      have hjle : j ≤ p - 1 := by
        have : j < k := Finset.mem_range.mp hj
        omega
      exact Nat.sub_sub_self hjle
    · intro a ha
      have ha' := Finset.mem_Ico.mp ha
      have hale : a ≤ p - 1 := by omega
      exact Nat.sub_sub_self hale
    · intro j _
      rfl
  have hfac : ∑ j ∈ Finset.range k, chi p (p - 1 - j)
      = legendreSym p (-1) * ∑ j ∈ Finset.range k, chi p (j + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j + 1 ≤ p := by
      have : j < k := Finset.mem_range.mp hj
      omega
    exact chi_reflect p j hj'
  rw [hIco, hfac, ← hS] at hsplit
  linarith

-- ============================================================
-- §4. СЛЕДСТВИЯ ПО МОДУЛЮ 4
-- ============================================================

/-- `p ≡ 1 (mod 4)` ⟹ `(−1/p) = 1` (через `χ₄`). -/
lemma legendreSym_neg_one_of_mod_four_one (hp : p % 4 = 1) :
    legendreSym p (-1) = 1 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp
  rw [legendreSym.at_neg_one (p := p) hp2, ZMod.χ₄_nat_one_mod_four hp]

/-- `p ≡ 3 (mod 4)` ⟹ `(−1/p) = −1` (через `χ₄`). -/
lemma legendreSym_neg_one_of_mod_four_three (hp : p % 4 = 3) :
    legendreSym p (-1) = -1 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp
  rw [legendreSym.at_neg_one (p := p) hp2, ZMod.χ₄_nat_three_mod_four hp]

/-- При `p ≡ 1 (mod 4)`: `S(p−1−k) = −S(k)` (антисимметрия блуждания). -/
theorem S_reflect_mod_four_one (hp : p % 4 = 1) (k : ℕ) (hk : k ≤ p - 1) :
    S p (p - 1 - k) = -S p k := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp
  rw [S_reflect p hp2 k hk, legendreSym_neg_one_of_mod_four_one p hp]
  ring

/-- При `p ≡ 3 (mod 4)`: `S(p−1−k) = S(k)` (палиндромность блуждания). -/
theorem S_reflect_mod_four_three (hp : p % 4 = 3) (k : ℕ) (hk : k ≤ p - 1) :
    S p (p - 1 - k) = S p k := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp
  rw [S_reflect p hp2 k hk, legendreSym_neg_one_of_mod_four_three p hp]
  ring

/-- При `p ≡ 1 (mod 4)` сумма по половине периода равна нулю:
`S((p−1)/2) = Σ_{a=1}^{(p−1)/2} (a/p) = 0`.

Прямое следствие антисимметрии в центральной точке `k = (p−1)/2`
(для `p ≡ 1 (mod 4)` величина `(p−1)/2` — целая и `p−1−k = k`):
`S(k) = −S(k) ⟹ 2·S(k) = 0`. Это «равенство сумм половин» из M–S. -/
theorem S_half_eq_zero (hp : p % 4 = 1) : S p ((p - 1) / 2) = 0 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp
  have hk : (p - 1) / 2 ≤ p - 1 := Nat.div_le_self _ _
  have h := S_reflect_mod_four_one p hp ((p - 1) / 2) hk
  have harg : p - 1 - (p - 1) / 2 = (p - 1) / 2 := by
    have hdk : (p - 1) / 2 ≤ p - 1 := Nat.div_le_self _ _
    have hdvd : 2 ∣ p - 1 := by
      obtain ⟨m, hm⟩ : ∃ m, p = 4 * m + 1 :=
        ⟨p / 4, by have hdm := Nat.div_add_mod p 4; omega⟩
      exact ⟨2 * m, by omega⟩
    have h2 : (p - 1) / 2 * 2 = p - 1 := Nat.div_mul_cancel hdvd
    omega
  rw [harg] at h
  linarith

-- ============================================================
-- §5. MIN/MAX: ТЕОРЕМА min + max = 0 ПРИ p ≡ 1 (mod 4)
-- ============================================================

/-- Конечно-замкнутое относительно `x ↦ −x` множество целых имеет
`min' + max' = 0`: `min' ≤ −max'` и `−min' ≤ max'`, откуда равенство. -/
lemma min_add_max_of_neg (s : Finset ℤ) (hne : s.Nonempty)
    (hneg : ∀ x ∈ s, -x ∈ s) : s.min' hne + s.max' hne = 0 := by
  have h1 : s.min' hne ≤ -(s.max' hne) :=
    s.min'_le _ (hneg _ (s.max'_mem hne))
  have h2 : -(s.min' hne) ≤ s.max' hne :=
    s.le_max' _ (hneg _ (s.min'_mem hne))
  linarith

/-- `vals` непусто (`S(0) = 0`). -/
theorem vals_nonempty : (vals p).Nonempty :=
  ⟨S p 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Fact.out : p.Prime).pos, rfl⟩⟩

/-- При `p ≡ 1 (mod 4)` множество значений `S` замкнуто относительно
отрицания: `−S(k) = S(p−1−k)` (отражение `k ↦ p−1−k` переставляет `range p`). -/
theorem vals_neg_closed (hp : p % 4 = 1) {x : ℤ} (hx : x ∈ vals p) :
    -x ∈ vals p := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hk' : k ≤ p - 1 := by
    have := Finset.mem_range.mp hk
    omega
  refine Finset.mem_image.mpr ⟨p - 1 - k, Finset.mem_range.mpr (by omega), ?_⟩
  exact S_reflect_mod_four_one p hp k hk'

/-- **Теорема M–S (2017), случай `p ≡ 1 (mod 4)`: min + max = 0.**

Минимум и максимум берутся по множеству значений `S` на `0 < k < p`
(см. `vals`: добавление `k = 0` не меняет экстремумы). -/
theorem min_add_max_eq_zero (hp : p % 4 = 1) :
    (vals p).min' (vals_nonempty p) + (vals p).max' (vals_nonempty p) = 0 :=
  min_add_max_of_neg (vals p) (vals_nonempty p)
    (fun _ hx => vals_neg_closed p hp hx)

/-- При `p ≡ 1 (mod 4)`: `min = −max`. -/
theorem min_eq_neg_max (hp : p % 4 = 1) :
    (vals p).min' (vals_nonempty p) = -((vals p).max' (vals_nonempty p)) := by
  have h := min_add_max_eq_zero p hp
  linarith

/-- `0 ∈ vals` (значение `S(p−1) = 0`, полный период). -/
theorem zero_mem_vals (hp2 : p ≠ 2) : (0 : ℤ) ∈ vals p := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  refine Finset.mem_image.mpr ⟨p - 1, Finset.mem_range.mpr (by omega), ?_⟩
  have h : S p (p - 1) = 0 := by
    unfold S
    rw [show p - 1 + 1 = p from Nat.sub_add_cancel hp1]
    exact sum_range_chi_eq_zero p hp2
  exact h

/-- `0` лежит между `min` и `max` (для любого нечётного простого `p`). -/
theorem min_le_zero_le_max (hp2 : p ≠ 2) :
    (vals p).min' (vals_nonempty p) ≤ 0 ∧ (0 : ℤ) ≤ (vals p).max' (vals_nonempty p) := by
  have h0 := zero_mem_vals p hp2
  exact ⟨(vals p).min'_le 0 h0, (vals p).le_max' 0 h0⟩

-- ============================================================
-- §6. ЧИСЛЕННЫЕ СВИДЕТЕЛИ (decide)
-- ============================================================

section Witnesses

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- `p = 7` (`p ≡ 3 mod 4`): шаги блуждания. min = 0, max = 2,
`min + max = 2 > 0` (согласуется с гипотезой; теорема даёт `max > h(−7) = 1`). -/
theorem witness_S7 :
    (S 7 0, S 7 1, S 7 2, S 7 3, S 7 4, S 7 5, S 7 6)
      = (0, 1, 2, 1, 2, 1, 0) := by decide

/-- `p = 11` (`p ≡ 3 mod 4`): min = 0, max = 3, `min + max = 3 > 0`. -/
theorem witness_S11 :
    S 11 0 = 0 ∧ S 11 1 = 1 ∧ S 11 2 = 0 ∧ S 11 3 = 1 ∧ S 11 4 = 2 ∧
      S 11 5 = 3 ∧ S 11 6 = 2 ∧ S 11 7 = 1 ∧ S 11 8 = 0 ∧ S 11 9 = 1 ∧
      S 11 10 = 0 := by
  decide

/-- `p = 13` (`p ≡ 1 mod 4`): min = −2, max = 2, `min + max = 0`
(теорема статьи в конкретной точке). -/
theorem witness_S13 :
    S 13 0 = 0 ∧ S 13 1 = 1 ∧ S 13 2 = 0 ∧ S 13 3 = 1 ∧ S 13 4 = 2 ∧
      S 13 5 = 1 ∧ S 13 6 = 0 ∧ S 13 7 = -1 ∧ S 13 8 = -2 ∧ S 13 9 = -1 ∧
      S 13 10 = 0 ∧ S 13 11 = -1 ∧ S 13 12 = 0 := by
  decide

/-- `p = 7`: экстремумы `vals` (min = 0, max = 2). -/
theorem witness_p7_minmax :
    (vals 7).min' (vals_nonempty 7) = 0 ∧ (vals 7).max' (vals_nonempty 7) = 2 := by
  decide

/-- `p = 13`: экстремумы `vals` (min = −2, max = 2). -/
theorem witness_p13_minmax :
    (vals 13).min' (vals_nonempty 13) = -2 ∧ (vals 13).max' (vals_nonempty 13) = 2 := by
  decide

/-- Конкретный случай теоремы: `min + max = 0` для `p = 13`. -/
theorem witness_p13_min_add_max :
    (vals 13).min' (vals_nonempty 13) + (vals 13).max' (vals_nonempty 13) = 0 :=
  min_add_max_eq_zero 13 (by norm_num)

/-- `p = 7`: палиндромность `S(6−k) = S(k)` (случай `p ≡ 3 mod 4`). -/
theorem witness_p7_palindrome :
    ∀ k ∈ Finset.range 7, S 7 (6 - k) = S 7 k := by decide

/-- `p = 13`: антисимметрия `S(12−k) = −S(k)` (случай `p ≡ 1 mod 4`). -/
theorem witness_p13_antisymm :
    ∀ k ∈ Finset.range 13, S 13 (12 - k) = -S 13 k := by decide

end Witnesses

-- ============================================================
-- §7. TODO / ЧЕСТНЫЕ ОГРАНИЧЕНИЯ
-- ============================================================

/-!
## TODO (не формализовано здесь; см. ath/research/macmillan_lean_report.md)

1. **Открытая гипотеза**: `min + max > 0` при `p ≡ 3 (mod 4)` (Сондова;
   численно проверена до `10^5` в проекте, но НЕ доказана — ни в статье
   2017 г., ни здесь). Формализовано только следствие симметрии:
   палиндромность `S(p−1−k) = S(k)`.
2. **Теорема статьи** `max S(k) > h(−p)` при `3 ≠ p ≡ 3 (mod 4)`
   (и вообще связь `h(−p)` с экстремумами) — требует класс-числа `ℚ(√−p)`
   и/или сумм Дирихле; вне рамок этого минимума. В проекте есть
   параллельные результаты о `h(−p)` (`giri_division.lean` и др.), но мост
   к `max S(k)` не построен.
3. **Неравенство Дирихле** `Σ_{0<a<p/2} (a/p) ≥ 0`, строгое ⟺ `p ≡ 3 (mod 4)`
   (цитируется в статье как классическое; для `p ≡ 1 (mod 4)` наше
   `S_half_eq_zero` даёт случай равенства, но положительность при
   `p ≡ 3 (mod 4)` здесь не доказывается — она опирается на распределение
   вычетов в полуинтервале, т.е. на нетривиальную теорию).
4. **Расширения на символы Якоби/Кронекера** (Jacobi `(a/n)`) не
   формализованы.
5. Утверждения `S_reflect` и следствий — для простого `p ≠ 2`; случай `p = 2`
   исключён (полный период не даёт нуля: `quadraticChar_sum_zero` требует
   нечётной характеристики).
-/

end MacMillanMinMax
