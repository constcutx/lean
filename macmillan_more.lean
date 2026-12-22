import macmillan_minmax

/-!
# macmillan_more.lean — MacMillan–Sondow: расширение формализации

Продолжение `macmillan_minmax.lean` (namespace `MacMillanMinMax`): дополнительные
симметрии, глобальные оценки и витрины малых `p`. Основные результаты файла
(namespace `MacmillanMore`, только ядро Lean, machine-checked):

## §1. Арифметика шага блуждания
* `S_succ`: `S(k+1) = S(k) + χ(k+1)`;
* `S_step`: `|S(k+1) − S(k)| = 1` для `k+1 < p` — шаги строго ±1;
* `even_S_sub`: `S(k) ≡ k (mod 2)`, `k ≤ p−1` — чётность высоты;
* `abs_S_le`: `|S(k)| ≤ k`; `abs_S_le_half`: `|S(k)| ≤ (p−1)/2` (шаг ±1 + отражение).

## §2. Точное тождество max = −min и оценки экстремумов
* `max_eq_neg_min` (p ≡ 1 mod 4): `max = −min` — прямое усиление теоремы
  `min_add_max_eq_zero` базового файла;
* `max_le_half`, `neg_half_le_min`: `−(p−1)/2 ≤ min ≤ 0 ≤ max ≤ (p−1)/2`;
* `min_lt_max`: блуждание непостоянно.

## §3. Комплемент и полупериод (аналог «половин» Миди)
* `compl_sum`: `Σ_{a=p−k}^{p−1} χ(a) = χ(−1)·S(k)` — сумма по ДОПОЛНЕНИЮ
  начального отрезка (общая форма ключевого шага `S_reflect`);
* `second_half_eq_zero` (p ≡ 1 mod 4): верхняя половина периода суммируется
  в нуль: `Σ_{a=(p+1)/2}^{p−1} χ(a) = 0` — обе «половины» периода
  сбалансированы (аналог комплемента 9−d в теореме Миди о десятичном периоде
  1/p; у нас комплемент — отражение k ↦ p−1−k).

## §4. Сумма блуждания = −(сумма Дирихле) (комплемент/среднее)
* `dirichletSum p = Σ a·χ(a)`, `hMinus p = −dirichletSum p / p`
  (формула Дирихле: для `p ≡ 3 mod 4` это число классов `h(−p)`);
* `walk_sum_eq_neg_dirichlet` (ГЛОБАЛЬНО): `Σ_{k<p} S(k) = −dirichletSum p` —
  двойной подсчёт: `Σ_k S(k) = Σ_a χ(a)(p−a) = p·Σχ − Σ aχ = −Σ aχ`.
  Среднее значение блуждания `(1/p)Σ_k S(k)` равно «h₋»-сумме Дирихле;
* `dirichlet_sum_eq_zero_of_mod_four_one` (ГЛОБАЛЬНО, p ≡ 1 mod 4):
  `Σ a·χ(a) = 0` (отражение a ↦ p−1−a: χ(p−1−a) = χ(a+1));
* `walk_sum_eq_zero_of_mod_four_one`: `Σ_{k<p} S(k) = 0` при p ≡ 1 mod 4;
* `hMinus_eq_zero_of_mod_four_one`: `hMinus p = 0` при p ≡ 1 mod 4.

## §5. Витрины малых p (decide / norm_num)
* таблицы `S(k)` для p = 17, 19, 23; min/max для 17 (−2, 2), 19 (−1, 3), 23 (0, 5);
* `min+max = 0` для p = 17 (инстанс общей теоремы);
* антисимметрия p = 17, палиндромность p = 19;
* свидетели «max > h(−p)» (теорема 2 статьи M–S для p ≡ 3 mod 4, p ≠ 3):
  p = 7 (2 > 1), 11 (3 > 1), 19 (3 > 1), 23 (5 > 3) — где `hMinus p`
  = 1, 1, 1, 3 соответственно (числа классов h(−7), h(−11), h(−19), h(−23));
* свидетели `Σ_{k<p} S(k) = p·hMinus p` (p = 7, 23) и `= 0` (p = 13, 17).
-/

noncomputable section

open scoped BigOperators

namespace MacmillanMore

open Finset
open MacMillanMinMax

variable (p : ℕ) [Fact p.Prime]

-- ============================================================
-- §1. АРИФМЕТИКА ШАГА БЛУЖДАНИЯ
-- ============================================================

/-- Рекуррентность блуждания: `S(k+1) = S(k) + χ(k+1)`. -/
theorem S_succ (k : ℕ) : S p (k + 1) = S p k + chi p (k + 1) := by
  show (∑ a ∈ Finset.range ((k + 1) + 1), chi p a)
      = (∑ a ∈ Finset.range (k + 1), chi p a) + chi p (k + 1)
  exact Finset.sum_range_succ (chi p) (k + 1)

/-- `χ(p) = 0` (полный период: слагаемое `a = p` нулевое). -/
lemma chi_self : chi p p = 0 := by
  unfold chi
  rw [legendreSym.eq_zero_iff]
  push_cast
  exact ZMod.natCast_self p

/-- Если `p ∤ a`, то `χ(a) = ±1`. -/
lemma chi_eq_one_or_neg_one {a : ℕ} (ha : ¬ p ∣ a) : chi p a = 1 ∨ chi p a = -1 := by
  have h : (((a : ℕ) : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ (a : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (a : ℤ) p).mp h0
    exact ha (by exact_mod_cast hdvd)
  exact legendreSym.eq_one_or_neg_one p h

/-- Шаги блуждания строго `±1`: `|S(k+1) − S(k)| = 1` при `k+1 ≤ p−1`. -/
theorem S_step (k : ℕ) (hk : k + 1 ≤ p - 1) :
    |S p (k + 1) - S p k| = 1 := by
  have hdvd : ¬ p ∣ (k + 1) := by
    intro h
    have hle : p ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) h
    omega
  rw [S_succ p k, add_sub_cancel_left]
  rcases chi_eq_one_or_neg_one p hdvd with h | h <;> rw [h] <;> simp

/-- Чётность высоты: `S(k) ≡ k (mod 2)` для `k ≤ p−1`
(сумма `k` слагаемых ±1). -/
lemma even_S_sub : ∀ k : ℕ, k ≤ p - 1 → Even (S p k - (k : ℤ)) := by
  intro k
  induction k with
  | zero =>
      intro _
      exact ⟨0, by simp [S, chi]⟩
  | succ k ih =>
      intro hk
      have hk' : k ≤ p - 1 := by omega
      have hdvd : ¬ p ∣ (k + 1) := by
        intro h
        have hle : p ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) h
        omega
      rcases chi_eq_one_or_neg_one p hdvd with hχ | hχ
      · have h1 : S p (k + 1) - ((k + 1 : ℕ) : ℤ) = S p k - (k : ℤ) := by
          rw [S_succ p k, hχ]
          push_cast
          ring
        rw [h1]
        exact ih hk'
      · have h1 : S p (k + 1) - ((k + 1 : ℕ) : ℤ) = (S p k - (k : ℤ)) - 2 := by
          rw [S_succ p k, hχ]
          push_cast
          ring
        rw [h1]
        obtain ⟨m, hm⟩ := ih hk'
        refine ⟨m - 1, ?_⟩
        rw [hm]
        ring

/-- Тривиальная оценка: `|S(k)| ≤ k` при `k ≤ p−1` (каждый шаг ±1). -/
lemma abs_S_le : ∀ k : ℕ, k ≤ p - 1 → |S p k| ≤ (k : ℤ) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp [S, chi]
  | succ k ih =>
      intro hk
      have hk' : k ≤ p - 1 := by omega
      have hdvd : ¬ p ∣ (k + 1) := by
        intro h
        have hle : p ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) h
        omega
      have hχ : |chi p (k + 1)| = 1 := by
        rcases chi_eq_one_or_neg_one p hdvd with h | h <;> rw [h] <;> simp
      calc |S p (k + 1)| = |S p k + chi p (k + 1)| := by rw [S_succ p k]
        _ ≤ |S p k| + |chi p (k + 1)| := abs_add_le _ _
        _ = |S p k| + 1 := by rw [hχ]
        _ ≤ (k : ℤ) + 1 := by linarith [ih hk']
        _ = ((k + 1 : ℕ) : ℤ) := by push_cast; ring

/-- Полупериодная оценка: `|S(k)| ≤ (p−1)/2` при `k ≤ p−1`, `p ≠ 2`.
Следует из `|S(k)| ≤ k`, отражения `S(p−1−k) = ±S(k)` и `min(k, p−1−k) ≤ (p−1)/2`. -/
lemma abs_S_le_half (hp2 : p ≠ 2) : ∀ k : ℕ, k ≤ p - 1 →
    |S p k| ≤ (((p - 1) / 2 : ℕ) : ℤ) := by
  intro k hk
  have h1 : |S p k| ≤ (k : ℤ) := abs_S_le p k hk
  have hk2 : p - 1 - k ≤ p - 1 := by omega
  have h2 : |S p (p - 1 - k)| ≤ ((p - 1 - k : ℕ) : ℤ) := abs_S_le p _ hk2
  have hneg : legendreSym p (-1) = 1 ∨ legendreSym p (-1) = -1 := by
    have hne : ((-1 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have h1' : ((1 : ℤ) : ZMod p) = 0 := by
        have hcast : ((-1 : ℤ) : ZMod p) = -(1 : ZMod p) := by norm_num
        rw [hcast] at h0
        simpa using neg_eq_zero.mp h0
      have hdvd : (p : ℤ) ∣ (1 : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (1 : ℤ) p).mp h1'
      exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp (by exact_mod_cast hdvd))
    exact legendreSym.eq_one_or_neg_one p hne
  have habs : |S p (p - 1 - k)| = |S p k| := by
    rw [S_reflect p hp2 k hk]
    rcases hneg with h | h <;> rw [h] <;> simp
  have h2' : |S p k| ≤ ((p - 1 - k : ℕ) : ℤ) := by
    rw [habs] at h2
    exact h2
  have hmin : |S p k| ≤ ((min k (p - 1 - k) : ℕ) : ℤ) := by
    rw [Nat.cast_min]
    exact le_min h1 h2'
  have hle : ((min k (p - 1 - k) : ℕ) : ℤ) ≤ (((p - 1) / 2 : ℕ) : ℤ) := by
    have hnat : min k (p - 1 - k) ≤ (p - 1) / 2 := by omega
    exact_mod_cast hnat
  linarith

-- ============================================================
-- §2. ЭКСТРЕМУМЫ: max = −min И ГЛОБАЛЬНЫЕ ОЦЕНКИ
-- ============================================================

/-- **Точное тождество `max = −min` при `p ≡ 1 (mod 4)`** — усиление
`min_add_max_eq_zero` (следствие: перенос `min` в другую часть равенства). -/
theorem max_eq_neg_min (hp : p % 4 = 1) :
    (vals p).max' (vals_nonempty p) = -((vals p).min' (vals_nonempty p)) := by
  have h := min_add_max_eq_zero p hp
  linarith

/-- Глобальная оценка сверху: `max ≤ (p−1)/2`. -/
theorem max_le_half (hp2 : p ≠ 2) :
    (vals p).max' (vals_nonempty p) ≤ (((p - 1) / 2 : ℕ) : ℤ) := by
  refine Finset.max'_le (vals p) (vals_nonempty p) (((p - 1) / 2 : ℕ) : ℤ)
    fun x hx => ?_
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  have hk' : k ≤ p - 1 := by
    have := Finset.mem_range.mp hk
    omega
  exact (abs_le.mp (abs_S_le_half p hp2 k hk')).2

/-- Глобальная оценка снизу: `−(p−1)/2 ≤ min`. -/
theorem neg_half_le_min (hp2 : p ≠ 2) :
    -(((p - 1) / 2 : ℕ) : ℤ) ≤ (vals p).min' (vals_nonempty p) := by
  refine Finset.le_min' (vals p) (vals_nonempty p) (-(((p - 1) / 2 : ℕ) : ℤ))
    fun x hx => ?_
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  have hk' : k ≤ p - 1 := by
    have := Finset.mem_range.mp hk
    omega
  exact (abs_le.mp (abs_S_le_half p hp2 k hk')).1

/-- Значение `S(1) = 1`. -/
lemma S_one : S p 1 = 1 := by
  simp [S, Finset.sum_range_succ, chi]

/-- Блуждание непостоянно: `min < max` для `p ≠ 2` (`0` и `1` лежат в `vals`). -/
theorem min_lt_max (hp2 : p ≠ 2) :
    (vals p).min' (vals_nonempty p) < (vals p).max' (vals_nonempty p) := by
  have h0 : (0 : ℤ) ∈ vals p := zero_mem_vals p hp2
  have h1 : (1 : ℤ) ∈ vals p := by
    refine Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr ?_, ?_⟩
    · have := (Fact.out : p.Prime).two_le
      omega
    · exact S_one p
  have hmin := (vals p).min'_le (0 : ℤ) h0
  have hmax := (vals p).le_max' (1 : ℤ) h1
  linarith

-- ============================================================
-- §3. КОМПЛЕМЕНТ И ПОЛУПЕРИОД (АНАЛОГ «ПОЛОВИН» МИДИ)
-- ============================================================

/-- **Сумма по дополнению начального отрезка**:
`Σ_{a=p−k}^{p−1} χ(a) = χ(−1)·S(k)` для `k ≤ p−1`, `p ≠ 2`.
(Общий вид ключевого шага `S_reflect`: `S(p−1−k) + дополнение = 0`.) -/
theorem compl_sum (hp2 : p ≠ 2) (k : ℕ) (hk : k ≤ p - 1) :
    ∑ a ∈ Finset.Ico (p - k) p, chi p a = legendreSym p (-1) * S p k := by
  have hstat : S p (p - 1 - k) + ∑ a ∈ Finset.Ico (p - k) p, chi p a = 0 := by
    have htot : ∑ a ∈ Finset.range p, chi p a = 0 := sum_range_chi_eq_zero p hp2
    have h := Finset.sum_range_add_sum_Ico (chi p) (Nat.sub_le p k)
    rw [htot] at h
    rw [show S p (p - 1 - k) = ∑ a ∈ Finset.range (p - k), chi p a from by
      unfold S
      rw [show (p - 1 - k) + 1 = p - k from by
        rw [← Nat.sub_add_comm (n := p - 1) (m := 1) (k := k) hk,
          Nat.sub_add_cancel (Fact.out : p.Prime).one_le]]]
    exact h
  have href := S_reflect p hp2 k hk
  linarith

/-- Арифметика полупериода: `p − (p−1)/2 = (p+1)/2` при `p ≡ 1 (mod 4)`. -/
lemma half_compl_arg (hp : p % 4 = 1) : p - (p - 1) / 2 = (p + 1) / 2 := by
  obtain ⟨m, hm⟩ : ∃ m, p = 4 * m + 1 := ⟨p / 4, by
    have h := Nat.div_add_mod p 4
    omega⟩
  subst hm
  omega

/-- **Баланс половин (аналог комплемента Миди)**: при `p ≡ 1 (mod 4)`
сумма по верхней половине периода равна нулю:
`Σ_{a=(p+1)/2}^{p−1} χ(a) = 0` — согласовано с `S((p−1)/2) = 0`
(обе половины дают нуль). -/
theorem second_half_eq_zero (hp : p % 4 = 1) :
    ∑ a ∈ Finset.Ico ((p + 1) / 2) p, chi p a = 0 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp
  have hk : (p - 1) / 2 ≤ p - 1 := Nat.div_le_self _ _
  have hcompl := compl_sum p hp2 ((p - 1) / 2) hk
  rw [half_compl_arg p hp] at hcompl
  rw [hcompl, legendreSym_neg_one_of_mod_four_one p hp, one_mul, S_half_eq_zero p hp]

-- ============================================================
-- §4. СУММА БЛУЖДАНИЯ = −(СУММА ДИРИХЛЕ)
-- ============================================================

/-- Сумма Дирихле: `Σ a·χ(a)` по полному периоду (слагаемое `a = 0` нулевое). -/
def dirichletSum : ℤ := ∑ a ∈ Finset.range p, (a : ℤ) * chi p a

/-- `h₋(p) = −(1/p)·Σ a·χ(a)` — «h-сумма» Дирихле (для `p ≡ 3 (mod 4)` по
формуле Дирихле равна числу классов `h(−p)` поля `ℚ(√−p)`). -/
def hMinus : ℤ := -dirichletSum p / (p : ℤ)

/-- Переиндексация: `Σ_{j<p} (j+1)·χ(j+1) = Σ_{b<p} b·χ(b)` (слагаемое `b = p`
нулевое, `χ(p) = 0`). -/
lemma sum_succ_mul_chi_eq_dirichletSum :
    (∑ j ∈ Finset.range p, (((j + 1 : ℕ)) : ℤ) * chi p (j + 1)) = dirichletSum p := by
  have h1 : (∑ b ∈ Finset.range (p + 1), ((b : ℕ) : ℤ) * chi p b)
      = (∑ b ∈ Finset.range p, (((b + 1 : ℕ)) : ℤ) * chi p (b + 1))
        + (0 : ℤ) * chi p 0 :=
    Finset.sum_range_succ' (fun b : ℕ => ((b : ℕ) : ℤ) * chi p b) p
  have h2 : (∑ b ∈ Finset.range (p + 1), ((b : ℕ) : ℤ) * chi p b)
      = (∑ b ∈ Finset.range p, ((b : ℕ) : ℤ) * chi p b) + (p : ℤ) * chi p p :=
    Finset.sum_range_succ (fun b : ℕ => ((b : ℕ) : ℤ) * chi p b) p
  have h2' : (∑ b ∈ Finset.range (p + 1), ((b : ℕ) : ℤ) * chi p b)
      = ∑ b ∈ Finset.range p, ((b : ℕ) : ℤ) * chi p b := by
    simpa [chi_self p] using h2
  have h3 : (∑ b ∈ Finset.range p, (((b + 1 : ℕ)) : ℤ) * chi p (b + 1))
        + (0 : ℤ) * chi p 0
      = ∑ b ∈ Finset.range p, ((b : ℕ) : ℤ) * chi p b := h1.symm.trans h2'
  simpa [dirichletSum] using h3

/-- **Глобальное тождество комплемента**: `Σ_{k<p} S(k) = −Σ_a a·χ(a)`.
Двойной подсчёт: `Σ_k S(k) = Σ_a χ(a)·#{k : a ≤ k < p} = Σ_a χ(a)(p−a)`.
Среднее значение блуждания равно h₋-сумме Дирихле `−(1/p)Σ aχ(a)`. -/
theorem walk_sum_eq_neg_dirichlet (hp2 : p ≠ 2) :
    ∑ k ∈ Finset.range p, S p k = -dirichletSum p := by
  have hstep : ∑ k ∈ Finset.range p, S p k
      = ∑ k ∈ Finset.range p, ∑ a ∈ Finset.range p,
          (if a ≤ k then chi p a else 0) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < p := Finset.mem_range.mp hk
    have hfil : (Finset.range p).filter (fun a => a ≤ k) = Finset.range (k + 1) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    calc S p k = ∑ a ∈ Finset.range (k + 1), chi p a := rfl
      _ = ∑ a ∈ (Finset.range p).filter (fun a => a ≤ k), chi p a := by rw [hfil]
      _ = ∑ a ∈ Finset.range p, (if a ≤ k then chi p a else 0) := Finset.sum_filter ..
  rw [hstep, Finset.sum_comm]
  have hinner : ∀ a ∈ Finset.range p,
      (∑ k ∈ Finset.range p, (if a ≤ k then chi p a else 0))
        = ((p - a : ℕ) : ℤ) * chi p a := by
    intro a ha
    have hfil : (Finset.range p).filter (fun k => a ≤ k) = Finset.Ico a p := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [← Finset.sum_filter, hfil, Finset.sum_const, Nat.card_Ico]
    simp
  rw [Finset.sum_congr rfl hinner]
  calc ∑ a ∈ Finset.range p, ((p - a : ℕ) : ℤ) * chi p a
      = ∑ a ∈ Finset.range p, (((p : ℤ) - (a : ℤ)) * chi p a) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Nat.cast_sub (le_of_lt (Finset.mem_range.mp ha))]
    _ = ∑ a ∈ Finset.range p, (((p : ℤ) * chi p a) - ((a : ℤ) * chi p a)) := by
        refine Finset.sum_congr rfl fun a _ => by ring
    _ = (p : ℤ) * (∑ a ∈ Finset.range p, chi p a)
          - ∑ a ∈ Finset.range p, (a : ℤ) * chi p a := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = -dirichletSum p := by
        rw [sum_range_chi_eq_zero p hp2]
        unfold dirichletSum
        ring

/-- **Глобально: `Σ a·χ(a) = 0` при `p ≡ 1 (mod 4)`** (чёрно-белая пара
`a ↔ p−1−a`: `χ(p−1−a) = χ(a+1)`). Эквивалентно `h₋(p) = 0`. -/
theorem dirichlet_sum_eq_zero_of_mod_four_one (hp : p % 4 = 1) :
    dirichletSum p = 0 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp
  have hneg1 : legendreSym p (-1) = 1 := legendreSym_neg_one_of_mod_four_one p hp
  have hchi_sub : ∀ j : ℕ, j ≤ p → chi p (p - j) = chi p j := by
    intro j hj
    have hsym : legendreSym p ((p - j : ℕ) : ℤ) = legendreSym p (-(j : ℤ)) :=
      legendreSym_p_sub p j hj
    calc chi p (p - j) = legendreSym p ((p - j : ℕ) : ℤ) := rfl
      _ = legendreSym p (-(j : ℤ)) := hsym
      _ = legendreSym p ((-1) * (j : ℤ)) := by
            rw [show -(j : ℤ) = (-1) * (j : ℤ) by ring]
      _ = legendreSym p (-1) * legendreSym p (j : ℤ) := legendreSym.mul p _ _
      _ = chi p j := by rw [hneg1, one_mul, chi]
  have hreflect := Finset.sum_range_reflect
    (fun a : ℕ => (((a + 1 : ℕ)) : ℤ) * chi p (a + 1)) p
  have hL : (∑ j ∈ Finset.range p,
        (((p - 1 - j + 1 : ℕ)) : ℤ) * chi p (p - 1 - j + 1))
      = ∑ j ∈ Finset.range p, (((p - j : ℕ)) : ℤ) * chi p j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ p - 1 := by
      have := Finset.mem_range.mp hj
      omega
    have harg : p - 1 - j + 1 = p - j := by omega
    rw [harg, hchi_sub j (by omega)]
  have hE : (∑ j ∈ Finset.range p, (((j + 1 : ℕ)) : ℤ) * chi p (j + 1))
      = ∑ j ∈ Finset.range p, (((p - j : ℕ)) : ℤ) * chi p j :=
    hreflect.symm.trans hL
  have hB := sum_succ_mul_chi_eq_dirichletSum p
  have hR : (∑ j ∈ Finset.range p, (((p - j : ℕ)) : ℤ) * chi p j)
      = -dirichletSum p := by
    calc ∑ j ∈ Finset.range p, (((p - j : ℕ)) : ℤ) * chi p j
        = ∑ j ∈ Finset.range p, (((p : ℤ) - (j : ℤ)) * chi p j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Nat.cast_sub (le_of_lt (Finset.mem_range.mp hj))]
      _ = ∑ j ∈ Finset.range p, (((p : ℤ) * chi p j) - ((j : ℤ) * chi p j)) := by
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = (p : ℤ) * (∑ j ∈ Finset.range p, chi p j)
            - ∑ j ∈ Finset.range p, (j : ℤ) * chi p j := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = -dirichletSum p := by
          rw [sum_range_chi_eq_zero p hp2]
          unfold dirichletSum
          ring
  have hanti : dirichletSum p = -dirichletSum p := by
    calc dirichletSum p
        = ∑ j ∈ Finset.range p, (((j + 1 : ℕ)) : ℤ) * chi p (j + 1) := hB.symm
      _ = ∑ j ∈ Finset.range p, (((p - j : ℕ)) : ℤ) * chi p j := hE
      _ = -dirichletSum p := hR
  linarith

/-- Следствие: при `p ≡ 1 (mod 4)` сумма всех начальных сумм равна нулю. -/
theorem walk_sum_eq_zero_of_mod_four_one (hp : p % 4 = 1) :
    ∑ k ∈ Finset.range p, S p k = 0 := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp
  rw [walk_sum_eq_neg_dirichlet p hp2, dirichlet_sum_eq_zero_of_mod_four_one p hp,
    neg_zero]

/-- Следствие: при `p ≡ 1 (mod 4)` h₋-сумма Дирихле равна нулю. -/
theorem hMinus_eq_zero_of_mod_four_one (hp : p % 4 = 1) : hMinus p = 0 := by
  have hD : dirichletSum p = 0 := dirichlet_sum_eq_zero_of_mod_four_one p hp
  show -dirichletSum p / (p : ℤ) = 0
  rw [hD, neg_zero]
  exact Int.zero_ediv (p : ℤ)

-- ============================================================
-- §5. ВИТРИНЫ МАЛЫХ p (decide / norm_num)
-- ============================================================

section Witnesses

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-- `p = 17` (`p ≡ 1 mod 4`): шаги блуждания
`(0,1,2,1,2,1,0,−1,0,1,0,−1,−2,−1,−2,−1,0)`, min = −2, max = 2. -/
theorem witness_S17 :
    S 17 0 = 0 ∧ S 17 1 = 1 ∧ S 17 2 = 2 ∧ S 17 3 = 1 ∧ S 17 4 = 2 ∧
      S 17 5 = 1 ∧ S 17 6 = 0 ∧ S 17 7 = -1 ∧ S 17 8 = 0 ∧ S 17 9 = 1 ∧
      S 17 10 = 0 ∧ S 17 11 = -1 ∧ S 17 12 = -2 ∧ S 17 13 = -1 ∧
      S 17 14 = -2 ∧ S 17 15 = -1 ∧ S 17 16 = 0 := by
  decide

/-- `p = 19` (`p ≡ 3 mod 4`): шаги блуждания
`(0,1,0,−1,0,1,2,3,2,3,2,3,2,1,0,−1,0,1,0)`, min = −1, max = 3. -/
theorem witness_S19 :
    S 19 0 = 0 ∧ S 19 1 = 1 ∧ S 19 2 = 0 ∧ S 19 3 = -1 ∧ S 19 4 = 0 ∧
      S 19 5 = 1 ∧ S 19 6 = 2 ∧ S 19 7 = 3 ∧ S 19 8 = 2 ∧ S 19 9 = 3 ∧
      S 19 10 = 2 ∧ S 19 11 = 3 ∧ S 19 12 = 2 ∧ S 19 13 = 1 ∧ S 19 14 = 0 ∧
      S 19 15 = -1 ∧ S 19 16 = 0 ∧ S 19 17 = 1 ∧ S 19 18 = 0 := by
  decide

/-- `p = 23` (`p ≡ 3 mod 4`): шаги блуждания
`(0,1,2,3,4,3,4,3,4,5,4,3,4,5,4,3,4,3,4,3,2,1,0)`, min = 0, max = 5. -/
theorem witness_S23 :
    S 23 0 = 0 ∧ S 23 1 = 1 ∧ S 23 2 = 2 ∧ S 23 3 = 3 ∧ S 23 4 = 4 ∧
      S 23 5 = 3 ∧ S 23 6 = 4 ∧ S 23 7 = 3 ∧ S 23 8 = 4 ∧ S 23 9 = 5 ∧
      S 23 10 = 4 ∧ S 23 11 = 3 ∧ S 23 12 = 4 ∧ S 23 13 = 5 ∧ S 23 14 = 4 ∧
      S 23 15 = 3 ∧ S 23 16 = 4 ∧ S 23 17 = 3 ∧ S 23 18 = 4 ∧ S 23 19 = 3 ∧
      S 23 20 = 2 ∧ S 23 21 = 1 ∧ S 23 22 = 0 := by
  decide

/-- `p = 17`: экстремумы `vals` (min = −2, max = 2; `min + max = 0`). -/
theorem witness_p17_minmax :
    (vals 17).min' (vals_nonempty 17) = -2 ∧
      (vals 17).max' (vals_nonempty 17) = 2 := by
  decide

/-- `p = 19`: экстремумы `vals` (min = −1, max = 3; `min + max = 2 > 0`). -/
theorem witness_p19_minmax :
    (vals 19).min' (vals_nonempty 19) = -1 ∧
      (vals 19).max' (vals_nonempty 19) = 3 := by
  decide

/-- `p = 23`: экстремумы `vals` (min = 0, max = 5; `min + max = 5 > 0`). -/
theorem witness_p23_minmax :
    (vals 23).min' (vals_nonempty 23) = 0 ∧
      (vals 23).max' (vals_nonempty 23) = 5 := by
  decide

/-- Конкретный случай теоремы `min + max = 0`: `p = 17`. -/
theorem witness_p17_min_add_max :
    (vals 17).min' (vals_nonempty 17) + (vals 17).max' (vals_nonempty 17) = 0 :=
  min_add_max_eq_zero 17 (by norm_num)

/-- Конкретный случай тождества `max = −min`: `p = 17`. -/
theorem witness_p17_max_eq_neg_min :
    (vals 17).max' (vals_nonempty 17) = -((vals 17).min' (vals_nonempty 17)) :=
  max_eq_neg_min 17 (by norm_num)

/-- Оценка `max ≤ (p−1)/2`: `p = 23` (max = 5 = (23−1)/2). -/
theorem witness_p23_max_le_half :
    (vals 23).max' (vals_nonempty 23) ≤ (((23 - 1) / 2 : ℕ) : ℤ) :=
  max_le_half 23 (by norm_num)

/-- `p = 17`: антисимметрия `S(16−k) = −S(k)` (случай `p ≡ 1 mod 4`). -/
theorem witness_p17_antisymm :
    ∀ k ∈ Finset.range 17, S 17 (16 - k) = -S 17 k := by decide

/-- `p = 19`: палиндромность `S(18−k) = S(k)` (случай `p ≡ 3 mod 4`). -/
theorem witness_p19_palindrome :
    ∀ k ∈ Finset.range 19, S 19 (18 - k) = S 19 k := by decide

-- ---------- h₋-сумма (числа классов) и «max > h(−p)» ----------

theorem dirichletSum_7 : dirichletSum 7 = -7 := by
  unfold dirichletSum chi
  norm_num [Finset.sum_range_succ]

theorem hMinus_7 : hMinus 7 = 1 := by
  unfold hMinus
  rw [dirichletSum_7]
  norm_num

theorem hMinus_11 : hMinus 11 = 1 := by
  unfold hMinus dirichletSum chi
  norm_num [Finset.sum_range_succ]

theorem hMinus_19 : hMinus 19 = 1 := by
  unfold hMinus dirichletSum chi
  norm_num [Finset.sum_range_succ]

theorem hMinus_23 : hMinus 23 = 3 := by
  unfold hMinus dirichletSum chi
  norm_num [Finset.sum_range_succ]

/-- `p = 7`: `max S(k) = 2 > h(−7) = 1` — витрина теоремы 2 статьи M–S
(`max > h(−p)` при `p ≡ 3 mod 4`, `p ≠ 3`). -/
theorem witness_p7_max_gt_hminus :
    hMinus 7 < (vals 7).max' (vals_nonempty 7) := by
  have hmax : (vals 7).max' (vals_nonempty 7) = 2 := by decide
  rw [hmax, hMinus_7]
  norm_num

/-- `p = 11`: `max S(k) = 3 > h(−11) = 1`. -/
theorem witness_p11_max_gt_hminus :
    hMinus 11 < (vals 11).max' (vals_nonempty 11) := by
  have hmax : (vals 11).max' (vals_nonempty 11) = 3 := by decide
  rw [hmax, hMinus_11]
  norm_num

/-- `p = 19`: `max S(k) = 3 > h(−19) = 1`. -/
theorem witness_p19_max_gt_hminus :
    hMinus 19 < (vals 19).max' (vals_nonempty 19) := by
  have hmax : (vals 19).max' (vals_nonempty 19) = 3 := by decide
  rw [hmax, hMinus_19]
  norm_num

/-- `p = 23`: `max S(k) = 5 > h(−23) = 3` (нетривиальное число классов). -/
theorem witness_p23_max_gt_hminus :
    hMinus 23 < (vals 23).max' (vals_nonempty 23) := by
  have hmax : (vals 23).max' (vals_nonempty 23) = 5 := by decide
  rw [hmax, hMinus_23]
  norm_num

-- ---------- сумма блуждания и среднее ----------

/-- `p = 7`: `Σ_{k<7} S(k) = 7 = p·h(−7)`. -/
theorem witness_walk_sum_7 :
    (∑ k ∈ Finset.range 7, S 7 k) = 7 * hMinus 7 := by
  rw [hMinus_7, mul_one]
  decide

/-- `p = 23`: `Σ_{k<23} S(k) = 69 = p·h(−23)`. -/
theorem witness_walk_sum_23 :
    (∑ k ∈ Finset.range 23, S 23 k) = 23 * hMinus 23 := by
  rw [hMinus_23]
  decide

/-- `p = 13`: `Σ_{k<13} S(k) = 0` (инстанс глобальной теоремы, p ≡ 1 mod 4). -/
theorem witness_walk_sum13_eq_zero :
    (∑ k ∈ Finset.range 13, S 13 k) = 0 :=
  walk_sum_eq_zero_of_mod_four_one 13 (by norm_num)

/-- `p = 17`: `Σ_{k<17} S(k) = 0` (инстанс глобальной теоремы). -/
theorem witness_walk_sum17_eq_zero :
    (∑ k ∈ Finset.range 17, S 17 k) = 0 :=
  walk_sum_eq_zero_of_mod_four_one 17 (by norm_num)

/-- `p = 13`: `Σ a·χ(a) = 0` (инстанс глобальной теоремы). -/
theorem witness_dirichlet_sum13_eq_zero : dirichletSum 13 = 0 :=
  dirichlet_sum_eq_zero_of_mod_four_one 13 (by norm_num)

/-- `p = 17`: `hMinus 17 = 0` (инстанс глобальной теоремы). -/
theorem witness_hminus17_eq_zero : hMinus 17 = 0 :=
  hMinus_eq_zero_of_mod_four_one 17 (by norm_num)

end Witnesses

-- ============================================================
-- §6. ЧЕСТНЫЕ ОГРАНИЧЕНИЯ
-- ============================================================

/-!
## Что осталось за рамками (см. также macmillan_lean_report.md)

1. **Открытая гипотеза** `min + max > 0` при `p ≡ 3 (mod 4)` (Сондова) —
   по-прежнему не формализуется ни здесь, ни в литературе.
2. **Глобальная теорема** `max S(k) > h(−p)` (M–S, 2017, п. 2) — в этом файле
   формализованы только ВИТРИНЫ для p = 7, 11, 19, 23 (с численными `hMinus`,
   равными h(−p) по формуле Дирихле). Общий случай требует класс-числовой
   аналитики (`max S(k)` vs `h(−p)`) — вне рамок минимума.
3. Неравенство Дирихле `Σ_{0<a<p/2} χ(a) > 0` при `p ≡ 3 (mod 4)` не
   формализовано (случай p ≡ 1 mod 4 — это `S_half_eq_zero` базового файла,
   верхняя половина — `second_half_eq_zero` здесь).
4. Расширения на символы Якоби/Кронекера — не формализованы.
-/

end MacmillanMore
