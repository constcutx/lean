/-
  pairs_shifts.lean — КРИТЕРИЙ СДВИГОВ СТЫКОВОЧНЫХ ПАР (LEANIFY §85, P2).

  ИСТОЧНИК: ath/research/orbit_pairs_deep.md, §5 («Критерий совпадения сдвигов»);
  численные данные — скан всех 18 474 пар (P, Q = 2P−1) до 10⁸ (orbit_pairs_deep.py).
  СОСЕДНИЙ ФАЙЛ: pairs_criterion.lean (§82 — критерий (Ч), витрины пар, таблица
  сдвигов [0,4,5,2,1,3] для (7,13)).

  ПОСТАНОВКА. Для модуля M и базы b, T = ord_M(b): орбита — значения b^s mod M
  (s = 0..T−1); `ns` — те же значения по возрастанию. Shift-массив:
  shifts_M[r] = s ⟺ ns[r] = b^s mod M. Для пары (P, Q = 2P−1) «сдвиги совпадают»,
  если существует база r (2 ≤ r < P, primitive root mod P), такая что
  shifts_Q (база 10) и shifts_P (база r) — один и тот же массив.

  ЧТО ДОКАЗАНО ЗДЕСЬ (теоретическая часть):
  §1  абстрактное ядро: shift-массив — перестановка Fin T (well-defined из
      строгой монотонности ns и инъективности val); ρ = rank-массив = обратная
      перестановка, вычисляемая подсчётом элементов ниже значения
      (card_filter_lt_index, shift_symm_val_eq_rho);
  §2  ГЛАВНОЕ (§5.2 отчёта): shifts_coincide_iff_rho —
      shift-массивы совпадают ⟺ ∀ s, ρ_Q(s) = (r^s mod P) − 1;
      следствие s = 1: base_eq_rho_one_add_one (база = ρ_Q(1)+1) и
      rho_le_nine_of_val_eq_ten (ρ_Q(1) ≤ 9, значит база ≤ 10);
  §3  витрина (7,13): ρ_13 = [0,4,3,5,1,2] = (5^s mod 7) − 1, таблица сдвигов
      [0,4,5,2,1,3] обслуживает обе стороны, 5 = 10⁻¹ mod 7 (и 5 — единственная
      такая база mod 7), база 12 ≡ 5 (mod 7) даёт тот же паттерн.

  ЭМПИРИКА (НЕ теоремы). «Совпадение есть ТОЛЬКО у (7,13)» — результат скана
  всех 18 474 пар до 10⁸ (питон, §5.4–5.5 отчёта): 18 473 срыва на s = 1 при
  фиксированной базе 10⁻¹ mod P и все 6 970 оставшихся — на s = 2 при свободной
  базе r = ρ_Q(1)+1 ≤ 10; строгого доказательства отсутствия других пар НЕТ
  (открытый вопрос §8.2 отчёта). В Lean формализована лишь теоретическая часть;
  числа 18 474 / 18 473 / 6 970 — вычислительные данные orbit_pairs_deep.py.

  Компиляция (cwd = ath/lean):  python3 m2_compile.py pairs_shifts.lean --olean
  Запрещённых конструкций нет (аудит проекта: 0 вхождений); тяжёлые проверки —
  decide / norm_num (ядро), без внешних решателей.
-/

import Mathlib

set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace PairsShifts

/-! ## §1. Абстрактное ядро: shift-массив и rank-массив -/

/-- Тип «shift-массив»: перестановка шагов `Fin T`; `sh r = s` означает, что
r-й по величине элемент орбиты достигается на шаге `s`. -/
abbrev ShiftArr (T : ℕ) := Equiv.Perm (Fin T)

/-- Rank-массив (в отчёте — ρ): перестановка, обратная к shift-массиву;
`rank s` — место значения шага `s` в возрастающем перечислении орбиты. -/
def rankArr {T : ℕ} (sh : ShiftArr T) : ShiftArr T := sh.symm

/-- Ядро эквивалентности §5.2: для перестановок `shQ`, `shP` (shift-массивы)
равенство shift-массивов равносильно равенству обратных (rank-массивов). -/
theorem shifts_eq_iff_ranks_eq {T : ℕ} (shQ shP : ShiftArr T) :
    shQ = shP ↔ rankArr shQ = rankArr shP := by
  constructor
  · intro h
    rw [h]
  · intro h
    have h' : (rankArr shQ).symm = (rankArr shP).symm := by rw [h]
    simpa [rankArr] using h'

/-- Сортировка и подсчёт: если `ns` — строго возрастающее перечисление значений
и `ns r = v`, то число элементов перечисления, строго меньших `v`, равно `r`. -/
lemma card_filter_lt_index {T : ℕ} {ns : Fin T → ℕ} (hns : StrictMono ns)
    {v : ℕ} {r : Fin T} (hr : ns r = v) :
    (Finset.univ.filter (fun i : Fin T => ns i < v)).card = r.val := by
  rw [← hr]
  have hset : (Finset.univ.filter (fun i : Fin T => ns i < ns r))
      = (Finset.univ.filter (fun i : Fin T => i < r)) := by
    apply Finset.filter_congr
    intro i _
    constructor
    · intro hlt
      by_contra hcon
      exact absurd hlt (not_lt.mpr (hns.monotone (not_lt.mp hcon)))
    · exact fun hlt => hns hlt
  rw [hset]
  rw [← Fintype.card_subtype (fun i : Fin T => i < r)]
  exact Fintype.card_fin_lt_of_le (Nat.le_of_lt r.isLt)

/-- Строгая монотонность `i ↦ i + 1`: перечисление {1,...,T} по возрастанию
(P-сторона: значения primitive root пробегают 1..T). -/
lemma strictMono_succ {T : ℕ} : StrictMono (fun i : Fin T => i.val + 1) := by
  intro a b hab
  show a.val + 1 < b.val + 1
  omega

/-! ## §2. Данные орбиты, ρ и главная эквивалентность -/

/-- Данные орбиты длины T: `val s` — значение на шаге s (b^s mod M),
`ns` — те же значения, перечисленные строго по возрастанию. -/
structure OrbitData (T : ℕ) where
  val : Fin T → ℕ
  ns : Fin T → ℕ
  ns_strictMono : StrictMono ns
  val_injective : Function.Injective val
  val_pos : ∀ s, 1 ≤ val s
  ns_mem : ∀ r, ∃ s, val s = ns r
  val_mem : ∀ s, ∃ r, val s = ns r

namespace OrbitData

variable {T : ℕ}

/-- Shift-массив орбиты: перестановка `Fin T → Fin T`, `shift r` — шаг, на
котором достигается r-й по величине элемент: `val (shift r) = ns r`.
Корректность — из строгой монотонности `ns` и инъективности `val`. -/
noncomputable def shift (D : OrbitData T) : ShiftArr T :=
  Equiv.ofBijective (fun r => Classical.choose (D.ns_mem r)) <| by
    constructor
    · intro r₁ r₂ h
      apply D.ns_strictMono.injective
      rw [← Classical.choose_spec (D.ns_mem r₁),
        ← Classical.choose_spec (D.ns_mem r₂)]
      exact congrArg D.val h
    · intro s
      obtain ⟨r, hr⟩ := D.val_mem s
      exact ⟨r, D.val_injective (by rw [Classical.choose_spec (D.ns_mem r), hr])⟩

/-- Спецификация shift-массива: значение на шаге `shift r` есть r-й по
величине элемент орбиты. -/
lemma shift_spec (D : OrbitData T) (r : Fin T) : D.val (D.shift r) = D.ns r :=
  Classical.choose_spec (D.ns_mem r)

/-- Единственность: любая таблица с `val (t r) = ns r` — это `shift`. -/
lemma eq_shift_of_spec (D : OrbitData T) (t : Fin T → Fin T)
    (ht : ∀ r, D.val (t r) = D.ns r) : t = ⇑D.shift := by
  funext r
  exact D.val_injective (by rw [ht r, D.shift_spec r])

/-- ρ(s): ранг значения шага s в орбите — число элементов орбиты, строго
меньших `val s` (в приложении: ρ_Q(s) = #{y ∈ QR(Q) : y < 10^s mod Q}). -/
def rho (D : OrbitData T) (s : Fin T) : ℕ :=
  (Finset.univ.filter (fun i : Fin T => D.ns i < D.val s)).card

/-- Положительность элементов перечисления. -/
lemma ns_pos (D : OrbitData T) (i : Fin T) : 1 ≤ D.ns i := by
  obtain ⟨s, hs⟩ := D.ns_mem i
  rw [← hs]
  exact D.val_pos s

/-- §5.2, Q-сторона: rank-массив есть ρ-подсчёт: номер обратного элемента
`shift⁻¹ s` равен числу элементов орбиты, меньших значения на шаге s. -/
lemma shift_symm_val_eq_rho (D : OrbitData T) (s : Fin T) :
    (D.shift.symm s).val = D.rho s := by
  obtain ⟨r₀, hr₀⟩ := D.val_mem s
  have hcard : D.rho s = r₀.val := card_filter_lt_index D.ns_strictMono hr₀.symm
  have hs : D.shift.symm s = r₀ := by
    rw [Equiv.symm_apply_eq]
    exact D.val_injective (by rw [D.shift_spec r₀]; exact hr₀)
  rw [hcard, hs]

/-- §5.2, P-сторона: если значения орбиты пробегают ровно {1,...,T}
(база r — primitive root mod full reptend P), то ранг значения равен (val s) − 1:
`(shift⁻¹ s).val = val s − 1`, т.е. ρ_P(s) = (r^s mod P) − 1. -/
lemma shift_symm_val_eq_sub_one (D : OrbitData T)
    (hns : D.ns = fun i : Fin T => i.val + 1) (s : Fin T) :
    (D.shift.symm s).val = D.val s - 1 := by
  have h0 := D.shift_spec (D.shift.symm s)
  rw [Equiv.apply_symm_apply] at h0
  have h : D.val s = (D.shift.symm s).val + 1 := by
    rw [hns] at h0
    simpa using h0
  omega

/-- ГЛАВНАЯ ТЕОРЕМА §5.2 (критерий совпадения сдвигов).
`DQ` — данные Q-орбиты (база 10), `DP` — данные P-орбиты (база r), причём
значения P-стороны пробегают ровно {1,...,T}. Тогда
    shift-массивы совпадают ⟺ ∀ s, ρ_DQ(s) = (r^s mod P) − 1,
где ρ_DQ(s) — число элементов орбиты Q, строго меньших значения на шаге s.
Доказательство: shift-массивы — перестановки, обратные к rank-массивам;
равенство перестановок равносильно равенству обратных, а обратные — это
ρ_DQ(s) и val_DP(s) − 1. -/
theorem shifts_coincide_iff_rho (DQ DP : OrbitData T)
    (hDP : DP.ns = fun i : Fin T => i.val + 1) :
    DQ.shift = DP.shift ↔ ∀ s : Fin T, DQ.rho s = DP.val s - 1 := by
  constructor
  · intro h s
    have hpoint : DQ.shift.symm s = DP.shift.symm s := by rw [h]
    rw [← DQ.shift_symm_val_eq_rho s, hpoint, DP.shift_symm_val_eq_sub_one hDP s]
  · intro h
    rw [shifts_eq_iff_ranks_eq]
    apply Equiv.ext
    intro s
    apply Fin.ext
    change (DQ.shift.symm s).val = (DP.shift.symm s).val
    rw [DQ.shift_symm_val_eq_rho s, DP.shift_symm_val_eq_sub_one hDP s]
    exact h s

/-- Следствие s = 1 (§5.3 отчёта): при совпадении сдвигов база равна ρ(1)+1
(в отчёте: r = ρ_Q(1)+1, откуда в свободном варианте r ≤ 10). -/
theorem base_eq_rho_one_add_one (DQ DP : OrbitData T)
    (hDP : DP.ns = fun i : Fin T => i.val + 1) (hT : 1 < T)
    (hcoincide : DQ.shift = DP.shift) :
    DQ.rho ⟨1, hT⟩ + 1 = DP.val ⟨1, hT⟩ := by
  have h := (shifts_coincide_iff_rho DQ DP hDP).mp hcoincide ⟨1, hT⟩
  obtain ⟨k, hk⟩ := DP.val_mem ⟨1, hT⟩
  have hk' : DP.val ⟨1, hT⟩ = k.val + 1 := by
    rw [hDP] at hk
    simpa using hk
  omega

/-- §5.3, вторая часть: ρ(1) ≤ 9 (считаются положительные остатки, меньшие 10),
так что база r = ρ(1)+1 ≤ 10. -/
lemma rho_le_nine_of_val_eq_ten (D : OrbitData T) (s₀ : Fin T)
    (h10 : D.val s₀ = 10) : D.rho s₀ ≤ 9 := by
  let S : Finset (Fin T) := Finset.univ.filter (fun i => D.ns i < D.val s₀)
  have hS : D.rho s₀ = S.card := rfl
  have himg : S.image D.ns ⊆ Finset.Icc (1 : ℕ) 9 := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    have hlt : D.ns i < D.val s₀ := (Finset.mem_filter.mp hi).2
    have hge : 1 ≤ D.ns i := D.ns_pos i
    exact Finset.mem_Icc.mpr ⟨hge, by omega⟩
  have hcard : S.card = (S.image D.ns).card :=
    (Finset.card_image_of_injective S D.ns_strictMono.injective).symm
  calc D.rho s₀ = S.card := hS
    _ = (S.image D.ns).card := hcard
    _ ≤ (Finset.Icc (1 : ℕ) 9).card := Finset.card_le_card himg
    _ = 9 := by decide

end OrbitData

/-! ## §3. Витрина: пара (7, 13); база 5 = 10⁻¹ mod 7 -/

/-- Орбита 10 mod 13 (значения 10^s mod 13, s = 0..5): [1,10,9,12,3,4]. -/
def vQ13 : Fin 6 → ℕ := fun s => 10 ^ s.val % 13

/-- Та же орбита по возрастанию: [1,3,4,9,10,12]. -/
def nQ13 : Fin 6 → ℕ := ![1, 3, 4, 9, 10, 12]

/-- Орбита 5 mod 7 (значения 5^s mod 7): [1,5,4,6,2,3]. -/
def vP7 : Fin 6 → ℕ := fun s => 5 ^ s.val % 7

/-- Та же орбита по возрастанию: {1,...,6} = [1,2,3,4,5,6]. -/
def nP7 : Fin 6 → ℕ := fun i => i.val + 1

/-- Таблица сдвигов [0,4,5,2,1,3] (отчёт §5.1; ср. pairs_criterion.lean §6). -/
def shTab : Fin 6 → Fin 6 := ![0, 4, 5, 2, 1, 3]

/-- Таблица рангов ρ [0,4,3,5,1,2] (отчёт §5.5: ranks = [0,4,3,5,1,2]). -/
def rhoTab : Fin 6 → Fin 6 := ![0, 4, 3, 5, 1, 2]

/-- Q-орбита (7,13): 10 mod 13 (значения — положительные остатки 1..12). -/
def DQ13 : OrbitData 6 where
  val := vQ13
  ns := nQ13
  ns_strictMono := by decide
  val_injective := by decide
  val_pos := by decide
  ns_mem := by decide
  val_mem := by decide

/-- P-орбита (7,13): 5 mod 7 — база 5 = 10⁻¹ mod 7 (значения пробегают 1..6). -/
def DP7 : OrbitData 6 where
  val := vP7
  ns := nP7
  ns_strictMono := strictMono_succ
  val_injective := by decide
  val_pos := by decide
  ns_mem := by decide
  val_mem := by decide

/-- Таблица [0,4,5,2,1,3] — shift-массив Q-орбиты (7,13). -/
theorem shTab_Q : ∀ r : Fin 6, DQ13.val (shTab r) = DQ13.ns r := by decide

/-- Таблица [0,4,5,2,1,3] — shift-массив P-орбиты (7,13). -/
theorem shTab_P : ∀ r : Fin 6, DP7.val (shTab r) = DP7.ns r := by decide

/-- Сдвиги совпадают: одна таблица [0,4,5,2,1,3] обслуживает обе стороны —
10 mod 13 (база 10) и 5 mod 7 (база 5 = 10⁻¹ mod 7). -/
theorem shifts_match_7_13 : DQ13.shift = DP7.shift := by
  apply Equiv.ext
  intro r
  exact ((congrFun (OrbitData.eq_shift_of_spec DQ13 shTab shTab_Q) r).symm).trans
    (congrFun (OrbitData.eq_shift_of_spec DP7 shTab shTab_P) r)

/-- Q-сторона: ρ_DQ13(s) = [0,4,3,5,1,2] (ранги 10^s среди QR(13)). -/
theorem rho13_table : ∀ s : Fin 6, DQ13.rho s = (rhoTab s).val := by decide

/-- P-сторона: (5^s mod 7) − 1 = [0,4,3,5,1,2]. -/
theorem rho7_table : ∀ s : Fin 6, vP7 s - 1 = (rhoTab s).val := by decide

/-- ГЛАВНАЯ ВИТРИНА: ρ_13(s) = (5^s mod 7) − 1 для всех s = 0..5. -/
theorem rho_match_7_13 : ∀ s : Fin 6, DQ13.rho s = vP7 s - 1 := by
  intro s
  rw [rho13_table s, ← rho7_table s]

/-- Критерий совпадения сдвигов для пары (7,13) — экземпляр главной теоремы. -/
theorem shifts_criterion_7_13 :
    DQ13.shift = DP7.shift ↔ ∀ s : Fin 6, DQ13.rho s = vP7 s - 1 :=
  OrbitData.shifts_coincide_iff_rho DQ13 DP7 rfl

/-- Таблицы [0,4,5,2,1,3] и [0,4,3,5,1,2] — взаимно обратные перестановки:
shifts[r] = s ⟺ ρ(s) = r. -/
theorem shTab_rhoTab_inverse : ∀ r s : Fin 6, shTab r = s ↔ rhoTab s = r := by
  decide

/-- Обратный к shift-массиву: (shift⁻¹ s).val = ρ(s) для (7,13). -/
theorem shift_symm_7_13 : ∀ s : Fin 6, (DQ13.shift.symm s).val = (rhoTab s).val := by
  intro s
  rw [OrbitData.shift_symm_val_eq_rho DQ13 s, rho13_table s]

/-- Ненулевые квадратичные вычеты mod 13 — в точности орбита 10: {1,3,4,9,10,12}
(поэтому ρ — ранг 10^s среди QR(Q), как в определении отчёта). -/
theorem qr13_eq_orbit :
    (Finset.univ.filter (fun y : Fin 13 => ∃ x : Fin 13, x ≠ 0 ∧ x.val * x.val % 13 = y.val))
      = {1, 3, 4, 9, 10, 12} := by decide

/-! ### §3.1. Условие базы: 5 = 10⁻¹ mod 7 -/

/-- УСЛОВИЕ БАЗЫ: 5 = 10⁻¹ mod 7 (10 · 5 = 50 ≡ 1). -/
theorem inv10_mod7 : (10 : ZMod 7) * 5 = 1 := by decide

/-- То же в Nat-форме: 50 mod 7 = 1. -/
theorem inv10_mod7_nat : 10 * 5 % 7 = 1 := by norm_num

/-- 5 — обратный к 10 в ZMod 7. -/
theorem inv10_mod7_eq : (10 : ZMod 7)⁻¹ = 5 :=
  ZMod.inv_eq_of_mul_eq_one 7 10 5 inv10_mod7

/-- 5 — единственная база mod 7 с 10·r ≡ 1 (mod 7). -/
theorem inv10_mod7_unique : ∀ k : Fin 7, 10 * k.val % 7 = 1 → k = 5 := by decide

/-- База 12 даёт тот же shift-паттерн: 12 ≡ 5 (mod 7) (сравнение сдвигов
зависит только от базы mod P). -/
theorem base12_eq_base5 : (12 : ZMod 7) = 5 := by decide

/-! ### §3.2. Витрина s = 1 (отчёт §5.3) -/

/-- ρ_13(1) = 4 (10^1 = 10; меньшие элементы орбиты: 1, 3, 4, 9). -/
theorem rho_one_7_13 : DQ13.rho (1 : Fin 6) = 4 := by decide

/-- Значение базы на шаге 1: 5^1 mod 7 = 5. -/
theorem valP7_one : DP7.val (1 : Fin 6) = 5 := by decide

/-- База (7,13) из следствия s = 1: 5 = ρ_13(1) + 1. -/
theorem base5_7_13 : DQ13.rho (1 : Fin 6) + 1 = DP7.val (1 : Fin 6) :=
  OrbitData.base_eq_rho_one_add_one DQ13 DP7 rfl (by norm_num) shifts_match_7_13

/-! ## §4. ЭМПИРИКА (НЕ теоремы)

Приведённые ниже факты — вычислительные наблюдения отчёта
`ath/research/orbit_pairs_deep.md` (§5.4–5.5) по скану ВСЕХ 18 474 пар
(P, Q = 2P−1) до 10⁸ (скрипт `orbit_pairs_deep.py`); в Lean они НЕ доказаны:

* фиксированная база r = 10⁻¹ mod P: полное совпадение сдвигов — только (7,13);
  все прочие 18 473 пары рушатся уже на s = 1 (ρ_Q(1) ≤ 9 < r − 1; например,
  для (727,1453) цель r − 1 = 508 при фактическом ρ = 50);
* свободная база r = ρ_Q(1)+1 ≤ 10: (7,13) — полное; 11 503 пары срываются на
  s = 1 (r не primitive root mod P: r = 5 — 4037, r = 6 — 5606, r = 9 — 1860);
  оставшиеся 6 970 — на s = 2 (ни одна не проходит числового совпадения
  ρ_Q(2) = r² − 1);
* «только (7,13)» — эмпирический вывод (до 10⁸) + эвристика (вероятность
  случайного совпадения убывает как O(10^{−s/2}) до wrap и ~1/T после);
  строгого доказательства отсутствия других пар НЕТ (открытый вопрос §8.2
  отчёта).

В Lean формализована только теоретическая часть (§1–§3): эквивалентность
«сдвиги ⟺ ρ-условие», следствия s = 1 и витрина минимальной пары (7,13).
-/

end PairsShifts
