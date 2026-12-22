/-
# lps3.lean — LPS-3: ГЕНЕРАЦИЯ витрин (⟨S⟩ = ⊤)

Продолжение `lps2.lean` (LPS-2) по плану `lps2_report.md` §4, пункт 1:
закрыть ПОРОЖДЕНИЕ групп генераторами — «тот самый» LPS-граф как граф Кэли.

  §1  НОРМАЛЬНАЯ ФОРМА класса PGL (масштабная инвариантность, ключи).
  §2  СЛОВА в генераторах: матричный продукт, GL-лифт, PGL-класс (X^{5,13}).
  §3  X^{5,13}: явные элементы порядков 4, 3, 7, 13 в ⟨S⟩.
  §4  1092 = 4·3·7·13 ∣ |⟨S⟩|; |⟨S⟩| = 1092 или 2184 (индекс ≤ 2).
  §5  X^{13,5}: BFS-сертификат из 120 слов ⟹ Subgroup.closure genSet135 = ⊤.
  §6  X^{5,13}: BFS-сертификат из 2184 слов ⟹ Subgroup.closure genSet = ⊤.
  §7  Сводка.

Сертификаты сгенерированы `lps3_gen.py` (BFS по классам PGL).
Сборка (cwd = ath/lean):  python3 m2_compile.py lps3.lean --olean
БЕЗ sorry/axiom/admit/native_decide/unsafe.
-/

import Mathlib
import lps_pilot
import lps2

noncomputable section

open scoped MatrixGroups BigOperators
open Matrix
open LPSPilot
open LPS2

namespace LPS3

set_option maxRecDepth 1000000

set_option maxHeartbeats 8000000

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

-- ============================================================
-- §1. ПСЕВДО-ОБРАТНЫЕ cinv5/cinv13 И НОРМАЛЬНАЯ ФОРМА КЛАССА PGL
-- ============================================================

/-- Обратный элемент в ZMod 5 (вычислимая if-цепочка; 0 ↦ 0). -/
def cinv5 : ZMod 5 → ZMod 5 := fun x =>
  if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 3 else if x = 3 then 2 else 4

theorem cinv5_spec : ∀ x : ZMod 5, x ≠ 0 → cinv5 x * x = 1 := by decide

theorem cinv5_ne_zero : ∀ x : ZMod 5, x ≠ 0 → cinv5 x ≠ 0 := by decide

theorem cinv5_mul : ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 →
    cinv5 (a * b) = cinv5 a * cinv5 b := by decide

/-- Нормальная форма 2×2-матрицы над ZMod 5: первая ненулевая запись
(в порядке (0,0), (0,1)) нормируется в 1 (для det ≠ 0 корректна). -/
def nf5 (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  if M 0 0 ≠ 0 then cinv5 (M 0 0) • M else cinv5 (M 0 1) • M

theorem nf5_of_ne {M : Matrix (Fin 2) (Fin 2) (ZMod 5)} (h : M 0 0 ≠ 0) :
    nf5 M = cinv5 (M 0 0) • M := by
  simp [nf5, h]

theorem nf5_of_eq {M : Matrix (Fin 2) (Fin 2) (ZMod 5)} (h : M 0 0 = 0) :
    nf5 M = cinv5 (M 0 1) • M := by
  simp [nf5, h]

/-- Нормальная форма не меняется при умножении на ненулевой скаляр. -/
theorem nf5_scale {M : Matrix (Fin 2) (Fin 2) (ZMod 5)} (hM : M.det ≠ 0)
    {e : ZMod 5} (he : e ≠ 0) : nf5 (e • M) = nf5 M := by
  by_cases h00 : M 0 0 ≠ 0
  · have hne : (e • M) 0 0 ≠ 0 := by
      rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_ne_zero he h00
    rw [nf5_of_ne hne, nf5_of_ne h00]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [cinv5_mul e (M 0 0) he h00, smul_smul]
    congr 1
    calc (cinv5 e * cinv5 (M 0 0)) * e
        = cinv5 (M 0 0) * (cinv5 e * e) := by ring
      _ = cinv5 (M 0 0) := by rw [cinv5_spec e he, mul_one]
  · have h0 : M 0 0 = 0 := by simpa using h00
    have h01 : M 0 1 ≠ 0 := by
      intro hz
      apply hM
      rw [Matrix.det_fin_two, h0, hz]
      ring
    have hze : (e • M) 0 0 = 0 := by
      rw [Matrix.smul_apply, smul_eq_mul, h0, mul_zero]
    rw [nf5_of_eq hze, nf5_of_eq h0]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [cinv5_mul e (M 0 1) he h01, smul_smul]
    congr 1
    calc (cinv5 e * cinv5 (M 0 1)) * e
        = cinv5 (M 0 1) * (cinv5 e * e) := by ring
      _ = cinv5 (M 0 1) := by rw [cinv5_spec e he, mul_one]

/-- Нормальная форма представима как ненулевой скаляр, умноженный на M. -/
theorem nf5_scale_exists {M : Matrix (Fin 2) (Fin 2) (ZMod 5)} (hM : M.det ≠ 0) :
    ∃ c : ZMod 5, c ≠ 0 ∧ nf5 M = c • M := by
  by_cases h : M 0 0 ≠ 0
  · exact ⟨cinv5 (M 0 0), cinv5_ne_zero (M 0 0) h, nf5_of_ne h⟩
  · have h0 : M 0 0 = 0 := by simpa using h
    have h01 : M 0 1 ≠ 0 := by
      intro hz
      apply hM
      rw [Matrix.det_fin_two, h0, hz]
      ring
    exact ⟨cinv5 (M 0 1), cinv5_ne_zero (M 0 1) h01, nf5_of_eq h0⟩

/-- Ключ класса PGL(2,5): нормальная форма как 4-кортеж. -/
def key5 (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 :=
  (nf5 M 0 0, nf5 M 0 1, nf5 M 1 0, nf5 M 1 1)

/-- Обратный элемент в ZMod 13 (вычислимая if-цепочка; 0 ↦ 0). -/
def cinv13 : ZMod 13 → ZMod 13 := fun x =>
  if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 7 else if x = 3 then 9 else
  if x = 4 then 10 else if x = 5 then 8 else if x = 6 then 11 else if x = 7 then 2 else
  if x = 8 then 5 else if x = 9 then 3 else if x = 10 then 4 else if x = 11 then 6 else 12

theorem cinv13_spec : ∀ x : ZMod 13, x ≠ 0 → cinv13 x * x = 1 := by decide

theorem cinv13_ne_zero : ∀ x : ZMod 13, x ≠ 0 → cinv13 x ≠ 0 := by decide

theorem cinv13_mul : ∀ a b : ZMod 13, a ≠ 0 → b ≠ 0 →
    cinv13 (a * b) = cinv13 a * cinv13 b := by decide

/-- Нормальная форма 2×2-матрицы над ZMod 13. -/
def nf13 (M : Matrix (Fin 2) (Fin 2) (ZMod 13)) : Matrix (Fin 2) (Fin 2) (ZMod 13) :=
  if M 0 0 ≠ 0 then cinv13 (M 0 0) • M else cinv13 (M 0 1) • M

theorem nf13_of_ne {M : Matrix (Fin 2) (Fin 2) (ZMod 13)} (h : M 0 0 ≠ 0) :
    nf13 M = cinv13 (M 0 0) • M := by
  simp [nf13, h]

theorem nf13_of_eq {M : Matrix (Fin 2) (Fin 2) (ZMod 13)} (h : M 0 0 = 0) :
    nf13 M = cinv13 (M 0 1) • M := by
  simp [nf13, h]

theorem nf13_scale {M : Matrix (Fin 2) (Fin 2) (ZMod 13)} (hM : M.det ≠ 0)
    {e : ZMod 13} (he : e ≠ 0) : nf13 (e • M) = nf13 M := by
  by_cases h00 : M 0 0 ≠ 0
  · have hne : (e • M) 0 0 ≠ 0 := by
      rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_ne_zero he h00
    rw [nf13_of_ne hne, nf13_of_ne h00]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [cinv13_mul e (M 0 0) he h00, smul_smul]
    congr 1
    calc (cinv13 e * cinv13 (M 0 0)) * e
        = cinv13 (M 0 0) * (cinv13 e * e) := by ring
      _ = cinv13 (M 0 0) := by rw [cinv13_spec e he, mul_one]
  · have h0 : M 0 0 = 0 := by simpa using h00
    have h01 : M 0 1 ≠ 0 := by
      intro hz
      apply hM
      rw [Matrix.det_fin_two, h0, hz]
      ring
    have hze : (e • M) 0 0 = 0 := by
      rw [Matrix.smul_apply, smul_eq_mul, h0, mul_zero]
    rw [nf13_of_eq hze, nf13_of_eq h0]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [cinv13_mul e (M 0 1) he h01, smul_smul]
    congr 1
    calc (cinv13 e * cinv13 (M 0 1)) * e
        = cinv13 (M 0 1) * (cinv13 e * e) := by ring
      _ = cinv13 (M 0 1) := by rw [cinv13_spec e he, mul_one]

/-- «Матрица скалярна» (класс тривиален в PGL). -/
def Scalar13 (M : Matrix (Fin 2) (Fin 2) (ZMod 13)) : Prop := ∃ c : ZMod 13, M = c • 1

-- ============================================================
-- §2. СЛОВА В ГЕНЕРАТОРАХ X^{5,13}: МАТРИЦА, GL-ЛИФТ, PGL-КЛАСС
-- ============================================================

/-- Матричный продукт слова (X^{5,13}, генераторы ZMod 13). -/
def wordMat13 (w : List (Fin 6)) : Matrix (Fin 2) (Fin 2) (ZMod 13) :=
  (w.map genMat).prod

/-- GL-продукт слова (X^{5,13}). -/
def wordGL13 (w : List (Fin 6)) : GL (Fin 2) (ZMod 13) := (w.map genGL).prod

/-- PGL-продукт слова (X^{5,13}). -/
def wordPGL13 (w : List (Fin 6)) : PGL(2, ZMod 13) := (w.map genPGL).prod

theorem map_prod_genGL13_val (w : List (Fin 6)) :
    (((w.map genGL).prod : GL (Fin 2) (ZMod 13)) : Matrix (Fin 2) (Fin 2) (ZMod 13)) =
      (w.map genMat).prod := by
  induction w with
  | nil => rfl
  | cons i t ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      GeneralLinearGroup.coe_mul, ih, genGL_coe]

theorem map_prod_genGL13_mk (w : List (Fin 6)) :
    ProjGenLinGroup.mk ((w.map genGL).prod) = (w.map genPGL).prod := by
  rw [MonoidHom.map_list_prod, List.map_map]
  rfl

theorem wordMat13_det (w : List (Fin 6)) : (wordMat13 w).det = 5 ^ w.length := by
  have h : ∀ w : List (Fin 6), ((w.map genMat).prod).det = 5 ^ w.length := by
    intro w
    induction w with
    | nil => simp
    | cons i t ih =>
      rw [List.map_cons, List.prod_cons, Matrix.det_mul, genMat_det, ih, List.length_cons,
        pow_succ]
      ring
  simpa [wordMat13] using h w

theorem wordMat13_det_ne_zero (w : List (Fin 6)) : (wordMat13 w).det ≠ 0 := by
  rw [wordMat13_det]
  exact pow_ne_zero _ (by decide : (5 : ZMod 13) ≠ 0)

/-- Замыкание множества генераторов X^{5,13} в PGL(2,13). -/
def H513 : Subgroup (PGL(2, ZMod 13)) := Subgroup.closure (Set.range genPGL)

/-- Слово в генераторах лежит в ⟨S⟩. -/
theorem wordPGL13_mem (w : List (Fin 6)) : wordPGL13 w ∈ H513 := by
  rw [wordPGL13, H513]
  induction w with
  | nil => simpa using Subgroup.one_mem _
  | cons i t ih =>
    rw [List.map_cons, List.prod_cons]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) ih

-- ============================================================
-- §3. X^{5,13}: ПОРЯДКИ ЭЛЕМЕНТОВ ⟨S⟩ — 4, 3, 7, 13
-- ============================================================

/-- Мост: степень класса тривиальна ⟺ матричная степень скалярна. -/
theorem pgl13_pow_eq_one_iff (w : List (Fin 6)) (n : ℕ) :
    (wordPGL13 w) ^ n = 1 ↔ Scalar13 ((wordMat13 w) ^ n) := by
  have hpow : (wordPGL13 w) ^ n = ProjGenLinGroup.mk ((wordGL13 w) ^ n) := by
    rw [wordPGL13, wordGL13, ← map_prod_genGL13_mk w, ← map_pow]
  rw [hpow, ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.center_eq_range_scalar,
    MonoidHom.mem_range]
  constructor
  · rintro ⟨u, hu⟩
    have h2 := congrArg (fun g : GL (Fin 2) (ZMod 13) =>
      (g : Matrix (Fin 2) (Fin 2) (ZMod 13))) hu
    simp only [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← smul_one_eq_diagonal,
      Units.val_pow_eq_pow_val, wordGL13, map_prod_genGL13_val] at h2
    exact ⟨(u : ZMod 13), by simpa [wordMat13] using h2.symm⟩
  · rintro ⟨c, hc⟩
    have hdet : ((wordMat13 w) ^ n).det ≠ 0 := by
      rw [Matrix.det_pow]
      exact pow_ne_zero _ (wordMat13_det_ne_zero w)
    have hc0 : c ≠ 0 := by
      intro hz
      apply hdet
      rw [hc, hz]
      simp [Matrix.det_smul, Matrix.det_one]
    refine ⟨Units.mk0 c hc0, ?_⟩
    apply Units.ext
    simp only [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← smul_one_eq_diagonal,
      Units.val_mk0, Units.val_pow_eq_pow_val, wordGL13, map_prod_genGL13_val]
    simpa [wordMat13] using hc.symm

/-- Слова-свидетели порядков (BFS lps3_gen.py). -/
def w2_13 : List (Fin 6) := [0, 0, 2, 5]

def w3_13 : List (Fin 6) := [0, 0, 0, 0]

def w4_13 : List (Fin 6) := [0, 0, 0]

def w7_13 : List (Fin 6) := [0, 2]

def w13_13 : List (Fin 6) := [0, 0, 0, 0, 2, 2]

theorem order_w2_13 : orderOf (wordPGL13 w2_13) = 2 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 2)]
  constructor
  · rw [pgl13_pow_eq_one_iff]
    refine ⟨(12 : ZMod 13), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  · intro m hm2 hm0
    interval_cases m
    · intro hcon
      rw [pgl13_pow_eq_one_iff] at hcon
      obtain ⟨c, hc⟩ := hcon
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 13) => M 0 1) hc
      have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 13) => M 1 0) hc
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 13) => M 0 0) hc
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 13) => M 1 1) hc
      revert h01 h10 h00 h11
      fin_cases c <;> decide

theorem order_w3_13 : orderOf (wordPGL13 w3_13) = 3 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 3)]
  constructor
  · rw [pgl13_pow_eq_one_iff]
    refine ⟨(1 : ZMod 13), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  · intro m hm3 hm0
    interval_cases m
    all_goals
      intro hcon
      rw [pgl13_pow_eq_one_iff] at hcon
      obtain ⟨c, hc⟩ := hcon
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 13) => M 0 1) hc
      have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 13) => M 1 0) hc
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 13) => M 0 0) hc
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 13) => M 1 1) hc
      revert h01 h10 h00 h11
      fin_cases c <;> decide

theorem order_w4_13 : orderOf (wordPGL13 w4_13) = 4 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 4)]
  constructor
  · rw [pgl13_pow_eq_one_iff]
    refine ⟨(1 : ZMod 13), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  · intro m hm4 hm0
    interval_cases m
    all_goals
      intro hcon
      rw [pgl13_pow_eq_one_iff] at hcon
      obtain ⟨c, hc⟩ := hcon
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 13) => M 0 1) hc
      have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 13) => M 1 0) hc
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 13) => M 0 0) hc
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 13) => M 1 1) hc
      revert h01 h10 h00 h11
      fin_cases c <;> decide

theorem order_w7_13 : orderOf (wordPGL13 w7_13) = 7 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 7)]
  constructor
  · rw [pgl13_pow_eq_one_iff]
    refine ⟨(5 : ZMod 13), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  · intro m hm7 hm0
    interval_cases m
    all_goals
      intro hcon
      rw [pgl13_pow_eq_one_iff] at hcon
      obtain ⟨c, hc⟩ := hcon
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 13) => M 0 1) hc
      have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 13) => M 1 0) hc
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 13) => M 0 0) hc
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 13) => M 1 1) hc
      revert h01 h10 h00 h11
      fin_cases c <;> decide

theorem order_w13_13 : orderOf (wordPGL13 w13_13) = 13 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 13)]
  constructor
  · rw [pgl13_pow_eq_one_iff]
    refine ⟨(8 : ZMod 13), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  · intro m hm13 hm0
    interval_cases m
    all_goals
      intro hcon
      rw [pgl13_pow_eq_one_iff] at hcon
      obtain ⟨c, hc⟩ := hcon
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 13) => M 0 1) hc
      have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 13) => M 1 0) hc
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 13) => M 0 0) hc
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 13) => M 1 1) hc
      revert h01 h10 h00 h11
      fin_cases c <;> decide

-- ============================================================
-- §4. X^{5,13}: 1092 ∣ |⟨S⟩| (индекс ≤ 2)
-- ============================================================

instance instFintypeH513 : Fintype H513 := Fintype.ofFinite _

theorem card_H513_le : Nat.card H513 ≤ 2184 := by
  rw [← card_PGL_2_13]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

/-- Порядок каждого свидетеля делит |⟨S⟩|. -/
theorem dvd_card_of_order {x : PGL(2, ZMod 13)} (hx : x ∈ H513) {n : ℕ}
    (hn : orderOf x = n) : n ∣ Nat.card H513 := by
  have h := orderOf_dvd_card (x := (⟨x, hx⟩ : H513))
  rw [Subgroup.orderOf_mk x hx, hn] at h
  rw [← Nat.card_eq_fintype_card] at h
  exact h

theorem dvd4_card_H513 : 4 ∣ Nat.card H513 :=
  dvd_card_of_order (wordPGL13_mem w4_13) order_w4_13

theorem dvd3_card_H513 : 3 ∣ Nat.card H513 :=
  dvd_card_of_order (wordPGL13_mem w3_13) order_w3_13

theorem dvd7_card_H513 : 7 ∣ Nat.card H513 :=
  dvd_card_of_order (wordPGL13_mem w7_13) order_w7_13

theorem dvd13_card_H513 : 13 ∣ Nat.card H513 :=
  dvd_card_of_order (wordPGL13_mem w13_13) order_w13_13

/-- **1092 = 4·3·7·13 делит |⟨S⟩|** (элементы порядков 4, 3, 7, 13). -/
theorem dvd1092_card_H513 : 1092 ∣ Nat.card H513 := by
  have h1 : Nat.lcm 4 3 ∣ Nat.card H513 := Nat.lcm_dvd dvd4_card_H513 dvd3_card_H513
  have h2 : Nat.lcm (Nat.lcm 4 3) 7 ∣ Nat.card H513 := Nat.lcm_dvd h1 dvd7_card_H513
  have h3 : Nat.lcm (Nat.lcm (Nat.lcm 4 3) 7) 13 ∣ Nat.card H513 :=
    Nat.lcm_dvd h2 dvd13_card_H513
  have hlcm : Nat.lcm (Nat.lcm (Nat.lcm 4 3) 7) 13 = 1092 := by norm_num
  rw [hlcm] at h3
  exact h3

/-- **|⟨S⟩| = 1092 или 2184** — подгруппа, порожденная 6 генераторами X^{5,13},
имеет индекс ≤ 2 в PGL(2,13). -/
theorem card_H513_eq_1092_or_2184 : Nat.card H513 = 1092 ∨ Nat.card H513 = 2184 := by
  obtain ⟨k, hk⟩ := dvd1092_card_H513
  have hpos : 0 < Nat.card H513 := Nat.card_pos
  have hle : 1092 * k ≤ 2184 := hk ▸ card_H513_le
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, mul_zero] at hk
      omega
    · exact h
  have hk2 : k ≤ 2 := by omega
  interval_cases k
  · exact Or.inl hk
  · exact Or.inr hk

-- ============================================================
-- §5. X^{13,5}: 120-СЛОВЕСНЫЙ BFS-СЕРТИФИКАТ ⟹ ⟨S⟩ = ⊤
-- ============================================================

/-- Матричный продукт слова (X^{13,5}, генераторы ZMod 5). -/
def wordMat5 (w : List (Fin 14)) : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  (w.map genMat135).prod

/-- GL-продукт слова (X^{13,5}). -/
def wordGL135 (w : List (Fin 14)) : GL (Fin 2) (ZMod 5) := (w.map genGL135).prod

/-- PGL-продукт слова (X^{13,5}). -/
def wordPGL135 (w : List (Fin 14)) : PGL(2, ZMod 5) := (w.map genPGL135).prod

theorem map_prod_genGL135_val (w : List (Fin 14)) :
    (((w.map genGL135).prod : GL (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)) =
      (w.map genMat135).prod := by
  induction w with
  | nil => rfl
  | cons i t ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      GeneralLinearGroup.coe_mul, ih, genGL135_coe]

theorem map_prod_genGL135_mk (w : List (Fin 14)) :
    ProjGenLinGroup.mk ((w.map genGL135).prod) = (w.map genPGL135).prod := by
  rw [MonoidHom.map_list_prod, List.map_map]
  rfl

theorem wordMat5_det (w : List (Fin 14)) : (wordMat5 w).det = 3 ^ w.length := by
  have h : ∀ w : List (Fin 14), ((w.map genMat135).prod).det = 3 ^ w.length := by
    intro w
    induction w with
    | nil => simp
    | cons i t ih =>
      rw [List.map_cons, List.prod_cons, Matrix.det_mul, genMat135_det, ih, List.length_cons,
        pow_succ]
      ring
  simpa [wordMat5] using h w

theorem wordMat5_det_ne_zero (w : List (Fin 14)) : (wordMat5 w).det ≠ 0 := by
  rw [wordMat5_det]
  exact pow_ne_zero _ (by decide : (3 : ZMod 5) ≠ 0)

/-- Замыкание множества генераторов X^{13,5} в PGL(2,5). -/
def H135 : Subgroup (PGL(2, ZMod 5)) := Subgroup.closure (Set.range genPGL135)

/-- Слово в генераторах лежит в ⟨S⟩. -/
theorem map_prod_genPGL135_mem (w : List (Fin 14)) : wordPGL135 w ∈ H135 := by
  rw [wordPGL135, H135]
  induction w with
  | nil => simpa using Subgroup.one_mem _
  | cons i t ih =>
    rw [List.map_cons, List.prod_cons]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) ih

/-- Равные классы PGL ⟹ равные ключи (nf-инвариантность относительно скаляра). -/
theorem key5_eq_of_pgl_eq {a b : List (Fin 14)}
    (h : wordPGL135 a = wordPGL135 b) : key5 (wordMat5 a) = key5 (wordMat5 b) := by
  have h' : ProjGenLinGroup.mk ((a.map genGL135).prod) =
      ProjGenLinGroup.mk ((b.map genGL135).prod) := by
    rw [map_prod_genGL135_mk, map_prod_genGL135_mk]
    exact h
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp h'
  have hm : (a.map genMat135).prod * ((u : ZMod 5) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))) =
      (b.map genMat135).prod := by
    have h2 := congrArg (fun g : GL (Fin 2) (ZMod 5) =>
      (g : Matrix (Fin 2) (Fin 2) (ZMod 5))) hu
    simpa only [GeneralLinearGroup.coe_mul, map_prod_genGL135_val,
      GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← smul_one_eq_diagonal] using h2
  have hb : (b.map genMat135).prod = (u : ZMod 5) • (a.map genMat135).prod := by
    rw [← hm, Matrix.mul_smul, mul_one]
  have hnf : nf5 ((b.map genMat135).prod) = nf5 ((a.map genMat135).prod) := by
    rw [hb]
    exact nf5_scale (M := (a.map genMat135).prod) (by simpa [wordMat5] using wordMat5_det_ne_zero a)
      (Units.ne_zero u)
  show key5 ((a.map genMat135).prod) = key5 ((b.map genMat135).prod)
  unfold key5
  rw [hnf]

/-- **Сертификат BFS:** для каждой из 120 вершин X^{13,5} — слово в 14
генераторах (длины ≤ 3), сгенерировано `lps3_gen.py`. -/
def certWords135 : List (List (Fin 14)) :=
  [[12,12], [2,9], [0,8], [3,8], [1,9], [0,0,11], [0,1,12], [0], [3], [0,3,10], [0,4,2], [2],
  [0,8,8], [0,4,1], [1], [10,10], [2,8], [0,9], [3,9], [1,8], [], [8], [9], [8,8], [3,7],
  [0,1,13], [0,3,2], [0,6], [2,6], [0,12,12], [0,10,10], [1,4], [1,5], [0,2,12], [0,0,1], [0,5],
  [0,4], [0,2,0], [0,3,11], [2,4], [3,10], [0,2,4], [0,1,2], [4,2], [2,0], [5,7], [0,3,3],
  [0,0,13], [0,1,8], [1,10], [0,0], [0,2,9], [6], [0,6,6], [5,5], [3,0], [0,10], [11], [0,3,7],
  [1,0], [1,12], [0,1,0], [0,1,1], [4,1], [0,2,11], [0,12], [2,2], [0,1,5], [2,12], [13],
  [0,3,9], [0,2], [3,2], [4,5], [0,0,3], [0,1,4], [7], [0,5,7], [4,4], [1,2], [2,13], [0,4,4],
  [0,5,12], [5,0], [4], [0,0,5], [7,7], [2,1], [0,1], [4,11], [0,3,8], [0,0,9], [1,13], [12],
  [0,1,10], [0,13], [0,2,2], [3,13], [1,1], [0,1,11], [0,11], [0,3,13], [0,0,4], [6,0], [3,11],
  [10], [0,5,5], [1,11], [5], [0,2,8], [6,6], [0,3], [0,0,2], [2,11], [3,3], [0,0,0], [1,3],
  [5,12], [0,0,6], [0,2,1]]

theorem certWords135_length : certWords135.length = 120 := by decide

/-- Ключи 120 слов сертификата (ключ слова — нормальная форма его матричного
продукта). -/
def certKeys135 : List (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5) :=
  certWords135.map (fun w => key5 (wordMat5 w))

/-- Все 120 ключей попарно различны (проверка ЯДРОМ). -/
theorem certKeys135_nodup : certKeys135.Nodup := by decide

/-- Различные ключи ⟹ различные классы PGL. -/
theorem nodup_words_of_keys135 {ws : List (List (Fin 14))}
    (h : (ws.map (fun w => key5 (wordMat5 w))).Nodup) : (ws.map wordPGL135).Nodup := by
  induction ws with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨h1, h2⟩ := h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h2⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨x, hx, hxeq⟩ := hmem
    apply h1
    rw [List.mem_map]
    exact ⟨x, hx, key5_eq_of_pgl_eq hxeq⟩

/-- 120 различных элементов PGL(2,5) — образы слов сертификата. -/
theorem certPGL135_nodup : (certWords135.map wordPGL135).Nodup :=
  nodup_words_of_keys135 (by simpa [certKeys135] using certKeys135_nodup)

/-- **ГЛАВНОЕ: ⟨S⟩ = PGL(2,5)** — 120 различных классов из ⟨S⟩ при |PGL| = 120. -/
theorem H135_eq_top : H135 = ⊤ := by
  classical
  have hnodup : (certWords135.map wordPGL135).Nodup := certPGL135_nodup
  have hlen : (certWords135.map wordPGL135).length = 120 := by
    rw [List.length_map, certWords135_length]
  have hmem : ∀ x ∈ certWords135.map wordPGL135, x ∈ H135 := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨w, -, rfl⟩ := hx
    exact map_prod_genPGL135_mem w
  have hcard : 120 ≤ Nat.card H135 := by
    have hinj : Function.Injective
        (fun x : ↑(certWords135.map wordPGL135).toFinset =>
          (⟨x.1, hmem x.1 (List.mem_toFinset.mp x.2)⟩ : H135)) := by
      intro x y hxy
      have h1 : (x.1 : PGL(2, ZMod 5)) = y.1 :=
        congrArg (fun z : H135 => (z : PGL(2, ZMod 5))) hxy
      exact Subtype.ext h1
    have hle := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_eq_fintype_card, Fintype.card_coe,
      List.toFinset_card_of_nodup hnodup, hlen] at hle
    exact hle
  have : Nat.card (PGL(2, ZMod 5)) ≤ Nat.card H135 := by
    rw [card_PGL_2_5]
    exact hcard
  exact Subgroup.eq_top_of_le_card H135 this

/-- **ЗАМЫКАНИЕ ГЕНЕРАТОРОВ X^{13,5} — ВСЯ ГРУППА:** `⟨S⟩ = PGL(2,5)`. -/
theorem closure_genSet135_eq_top :
    Subgroup.closure (genSet135 : Set (PGL(2, ZMod 5))) = ⊤ := by
  have hrange : (genSet135 : Set (PGL(2, ZMod 5))) = Set.range genPGL135 := by
    classical
    rw [genSet135, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [hrange]
  exact H135_eq_top

-- ============================================================
-- §6. X^{5,13}: 2184-СЛОВЕСНЫЙ BFS-СЕРТИФИКАТ ⟹ ⟨S⟩ = ⊤
-- ============================================================

/-- 2184 слова сертификата X^{5,13} (по одному на класс PGL(2,13)), упорядочены
по возрастанию ключа класса (лексикографика компонент val) — так проверка
попарной различности ядром линейна (цепная проверка `chainLt13`, см. §6).
Сгенерировано `lps3_gen.py`. -/
def certWords513 : List (List (Fin 6)) :=
  [[0,2,1,3,0,2], [4,1,1,4], [0,2,5,3,3,5], [0,2,4,3,4,3], [0,0,2,0,5,3], [0,0,0,4,0,3], [3,5,5,2],
  [2,4,4,3], [0,0,0,5,0,2], [0,0,3,0,4,2], [0,2,1,1,5,5], [0,2,0,5,3,1], [5,1,1,5], [2,1,4,2,4],
  [2,1,2,4,0], [2,2,1,1,5], [0,2,1,1,2], [1,3,0,3,3], [0,4,3,3,5], [1,2,1,2,4], [1,3,1,3,5],
  [0,5,2,2,4], [1,2,0,2,2], [0,3,1,1,3], [3,3,1,1,4], [3,1,3,5,0], [1,2,0,5,2,5], [1,1,4,3,3,5],
  [2,2,0,2], [0,2,0,4], [0,0,5,0,5,5], [2,0,4,1], [0,0,3,0,5,0], [0,0,2,0,4,0], [3,0,5,1],
  [0,0,4,0,4,4], [0,3,0,5], [3,3,0,3], [1,1,5,2,2,4], [0,2,0,3,1,2], [5,0,5,5], [0,0,2,4,4,3],
  [0,2,0,4,0,0], [1,2,0,4], [2,0,4,0], [0,3,5,3,5,2], [0,2,4,2,4,3], [3,0,5,0], [1,3,0,5],
  [0,3,0,5,0,0], [0,0,3,5,5,2], [4,0,4,4], [0,0,2,0,3,1,2], [1,3,3,0,3], [0,4,0,4,4], [0,2,0,4,0],
  [1,2,0,4,1], [2,0,4], [0,0,3,0,5,0,0], [0,0,2,0,4,0,0], [3,0,5], [1,3,0,5,1], [0,3,0,5,0],
  [0,5,0,5,5], [1,2,2,0,2], [2,1,3,0,2], [2,0,5,3,1], [0,3,0,4,2], [1,2,4,4,3], [0,0,4,0,3],
  [2,4,3,4,3], [0,5,5,0,5], [0,4,4,0,4], [2,1,1,5,5], [0,0,5,0,2], [1,3,5,5,2], [0,2,0,5,3],
  [2,5,3,3,5], [2,0,5,2,5], [2,0,0,4,3], [1,5,2,2,4], [0,2,0,4,1], [0,3,3,0,3], [2,0,4,1,1],
  [0,0,3,0,5], [0,0,2,0,4], [3,0,5,1,1], [0,2,2,0,2], [0,3,0,5,1], [1,4,3,3,5], [3,0,0,5,2],
  [0,0,2,1,4,2,4], [4,0,3], [0,3,1,3,5], [0,3,0,3,3], [0,0,2,1,2,4,0], [1,4,4,0,4], [1,2,0,5,3],
  [1,3,0,4,2], [1,5,5,0,5], [0,0,3,1,3,5,0], [0,2,0,2,2], [0,2,1,2,4], [5,0,2], [0,2,1,4,2,4],
  [2,1,2,4], [0,3,1,3,5,0], [0,0,4,3,3,5], [0,3,3,1,1,4], [3,0,3,3], [1,4,0,3], [1,5,0,2],
  [2,0,2,2], [0,2,2,1,1,5], [0,0,5,2,2,4], [0,2,1,2,4,0], [3,1,3,5], [1,2,1,3,0,2], [2,0,5,3],
  [0,5,0,2], [4,4,0,4], [0,0,2,1,2,4], [1,1,2,4,4,3], [0,0,2,0,2,2], [0,0,3,0,3,3], [1,1,3,5,5,2],
  [0,0,3,1,3,5], [5,5,0,5], [0,4,0,3], [3,0,4,2], [2,0,3,1,2], [0,3,5,5,2], [0,5,1,1,5],
  [2,4,2,4,3], [1,2,0,4,0], [2,0,4,0,0], [1,5,0,5,5], [1,4,0,4,4], [3,0,5,0,0], [1,3,0,5,0],
  [3,5,3,5,2], [0,4,1,1,4], [0,2,4,4,3], [0,2,0,5,2,5], [0,0,0,3,0,5], [0,3,0,0,5,2],
  [0,2,0,4,1,1], [4,3,3,5], [2,1,1,2], [0,0,3,0,5,1], [0,0,2,0,4,1], [3,1,1,3], [5,2,2,4],
  [0,3,0,5,1,1], [0,2,0,0,4,3], [0,0,0,2,0,4], [], [1,1,1,1,1], [0,0,0,0], [0,0], [0,0,0], [1],
  [0,0,0,0,0], [1,1,1], [1,1,1,1], [1,1], [0], [0,0,0,0,0,0], [0,0,4,2,4,4], [0,0,2,5,5],
  [1,5,3,3], [4,4,2,4], [0,4,1,5,3], [2,0,2,1,4], [1,1,2,2,4], [0,4,4,3,0], [0,4,4,3], [4,3,0,2],
  [2,1,5,0,3], [0,0,2,5,5,1], [0,3,0,3,1,5], [1,3,3,5,0], [4,2,2,1], [0,3,1,4,0,2], [0,5,5,3,5],
  [0,5,2,0,3], [4,2,2], [0,0,5,5,2], [0,0,0,3,4,4], [3,4,3,3], [1,3,1,2,5], [1,3,3,5],
  [0,2,4,0,5,0], [1,5,5,2,0], [3,4,4,1], [0,2,1,4,3,4], [0,2,2,5,2], [0,2,4,0,5], [3,4,4],
  [0,0,2,2,4], [0,0,0,5,3,3], [5,3,5,5], [1,5,1,4,2], [1,5,5,2], [0,0,4,3,0,2], [2,2,4],
  [0,0,4,4,2,4], [2,1,3,4], [1,1,3,4,4], [0,2,5,2,2], [0,5,3,3,1], [1,2,4,0,5], [2,2,4,0],
  [0,0,0,4,4,3], [1,2,2,5,2], [0,5,3,3], [0,0,2,5,2,2], [0,0,5,3,3], [1,3,4,4], [2,2,5,2],
  [0,2,1,3,4], [2,4,0,5,0], [1,1,5,5,2], [0,2,2,4,0], [0,2,2,4], [2,4,0,5], [2,1,4,3,4],
  [0,0,5,3,3,1], [0,0,3,5,0,4], [4,4,3], [0,0,3,3,4,3], [4,1,5,3], [1,1,5,3,3], [0,4,2,4,4],
  [0,2,5,5,1], [1,4,3,0,2], [4,4,3,0], [0,0,0,3,3,5], [1,4,4,2,4], [0,2,5,5], [0,0,2,4,0,5],
  [5,5,2], [0,0,2,2,5,2], [5,1,4,2], [1,1,4,2,2], [0,5,3,5,5], [0,3,4,4,1], [1,5,2,0,3], [5,5,2,0],
  [0,0,0,2,2,4], [1,5,5,3,5], [0,3,4,4], [0,0,3,4,3,3], [0,0,4,2,2], [1,2,5,5], [3,3,4,3],
  [0,3,1,2,5], [3,5,0,4,0], [1,1,4,4,3], [0,3,3,5,0], [0,3,3,5], [3,5,0,4], [3,1,5,2,5],
  [0,0,4,2,2,1], [0,0,5,2,0,3], [3,3,5], [0,0,5,5,3,5], [3,1,2,5], [1,1,2,5,5], [0,3,4,3,3],
  [0,4,2,2,1], [1,3,5,0,4], [3,3,5,0], [0,0,0,5,5,2], [1,3,3,4,3], [0,4,2,2], [0,3,5,0,4,0],
  [1,4,4,3,0], [2,5,5,1], [0,3,1,5,2,5], [0,3,3,4,3], [0,3,5,0,4], [2,5,5], [0,0,3,3,5],
  [0,0,0,4,2,2], [4,2,4,4], [1,4,1,5,3], [1,4,4,3], [0,2,0,2,1,4], [1,2,2,4,0], [5,3,3,1],
  [0,2,1,5,0,3], [0,4,4,2,4], [0,4,3,0,2], [5,3,3], [0,0,4,4,3], [0,0,0,2,5,5], [2,5,2,2],
  [1,2,1,3,4], [1,2,2,4], [0,0,5,3,5,5], [0,0,3,4,4], [1,4,2,2], [5,5,3,5], [0,5,1,4,2],
  [3,0,3,1,5], [1,1,3,3,5], [0,5,5,2,0], [0,5,5,2], [5,2,0,3], [3,1,4,0,2], [0,0,3,4,4,1],
  [0,0,3,0,2,4], [1,2,4,4,0], [2,2,5,1], [4,3,4,4], [0,4,3,4,4], [0,3,0,2,4], [0,2,2,5,1],
  [0,2,4,4,0], [2,4,4,0], [3,0,2,4], [1,4,3,4,4], [0,0,2,2,5,1], [4,0,0,4], [0,0,4,3,5,5],
  [0,0,4,0,0], [0,3,0,3,0,5], [0,0,3,1,5,5], [0,0,0,4,3], [0,4,1,4,0], [2,5,3], [3,0,2], [1,5,5,1],
  [0,5,3,5,3,5], [0,2,1,2,2,5,2], [1,1,3,1,4], [0,0,3,0,3,0], [0,4,3,5], [2,0,2,5,2], [5,1,4,1],
  [3,1], [1,3,1,4,4], [3,0,2,4,4], [0,4,0,0,5], [1,4,0,2,2], [0,3,3,3], [1,1,4,3], [0,0,5,5,1,5],
  [4,3,4], [0,2,0,5,0,5], [3,3,0,0], [4,2,1], [2,5,3,5], [0,3,1,5], [0,5,5,3,3], [0,5,3,5,3],
  [1,1,3,3,3], [1,1,4,3,5], [1,2,4,4,0,4], [5,5,1,5], [0,5,5,1], [1,5,5,3,3], [0,2,2,5,1,4],
  [1,3,1,5], [0,0,2,5,3], [0,4,0,0,5,5], [0,3,3,0,0,4], [0,2,0,2,2,4,2], [0,0,3,0,2], [1,1,4,2,1],
  [0,5,0,5,2], [0,5,5,1,5], [0,0,0,2,5,3], [5,3,5,3], [3,1,5], [1,4,2,1], [1,4,3,4],
  [0,0,2,2,5,1,4], [1,1,1,3,3,3], [5,5,3,3], [1,2,5,3,5], [0,0,5,5,1], [2,0,5,0,5], [0,0,3,1,4],
  [5,3,5,3,5], [1,3,0,2], [4,1,4,0], [0,3,1,5,5], [0,4,0,0], [2,1,2,2,5,2], [1,1,5,5,1], [1,2,5,3],
  [0,0,4,3], [3,0,3,0,5], [0,4,3,5,5], [3,3,0,0,5], [0,2,5,3,5], [2,4,4,0,4], [0,4,2,1], [1,4,3,5],
  [0,3,3,0,0], [1,3,3,3], [1,1,3,1], [2,2,4,4,3], [3,0,3,0], [0,4,3,4], [0,0,3,1,5], [3,1,4],
  [0,4,0,2,2], [0,3,1,4,4], [1,4,3,5,5], [0,3,1,3,1,1], [0,0,0,3,3,3], [2,4,4,2,2], [5,1,1,2],
  [4,3], [0,2,0,5,0], [0,0,3,1], [0,0,0,4,3,5], [1,3,1,4], [0,3,1], [1,4,3], [0,5,1,4,1],
  [0,0,3,3,3], [0,2,0,2,5,2], [4,0,2,2], [0,0,4,3,5], [2,0,5,0], [0,3,0,2,4,4], [3,1,3,1,1],
  [3,1,4,4], [0,3,1,4], [0,2,4,4,2,2], [1,1,2,5,3], [0,0,0,0,3,3,3], [4,0,0], [1,4,1,4,0],
  [0,0,2,0,5,0], [4,3,5,5], [0,4,3], [0,0,3,1,4,4], [3,1,5,5], [0,5,1,1,2], [0,4,0,0,4],
  [0,0,0,0,4,3], [2,0,2,2,4,2], [4,0,0,5,5], [1,1,3,1,5], [2,2,5,1,4], [5,5,1], [5,0,5,2],
  [0,3,0,2], [3,3,0,0,4], [0,2,5,3], [0,0,4,1,4,0], [0,3,3,0,0,5], [3,3,3], [4,0,0,5],
  [0,0,3,3,0,0], [0,0,4,3,4], [4,3,5], [0,3,0,3,0], [0,0,4,2,1], [0,2,2,4,4,3], [0,2,4,4,0,4],
  [1,3,1], [0,0,2,5,3,5], [0,0,2,2,4,2], [0,0,3,3,4], [1,3,3,4], [0,2,1,2,0,5], [1,1,3,3,4],
  [0,2,2,4,2], [3,3,4], [1,2,2,4,2], [0,0,0,3,3,4], [2,2,4,2], [2,1,2,0,5], [0,3,3,4], [3,0,3,4,1],
  [0,2,0,2,0,0], [5,2,4,0], [0,4,2,4,3], [1,4,1,5], [1,2], [3,0,5,5,1], [4,4,3,0,2], [0,5,0,3,1],
  [3,3,0,4,1], [2,2,2,0], [0,0,5,3], [3,4,4,2], [4,4], [1,4,0,4,1], [0,5,1,4,2,2], [0,2,0,5,1,4],
  [0,3,4,2,0], [0,4,4,0,0,5], [0,0,4,0,5,5], [4,1,4,1,4], [0,2,0,3,0], [1,1,1,5,3], [0,2,4,0,4],
  [0,2,1,5,0], [3,0,4,1,3], [2,0,0,5], [5,5,2,2], [0,3,3,1,5], [0,0,0,2], [1,2,4,3,3,5],
  [1,1,1,4,4], [0,5,3,4,1,1], [0,5,2,0], [3,3,5,5,3], [0,2,1,3,3], [1,2,1,5,0], [1,3,3,1,5],
  [2,1,5,5,0], [1,2,1,3,3], [2,1,2,1], [0,0,2,2,2,0], [2,2,2,2,1], [0,4,1,5], [1,5,2,0],
  [2,5,5,1,2], [0,2], [0,0,5,2,4,0], [2,1,5,0], [0,2,2,2,2,1], [5,3,4,1,1], [0,0,0,2,2,2,0],
  [0,0,2], [0,2,1,2,1], [0,2,5,5,1,2], [2,1,3,3], [5,2,0], [0,2,1,5,5,0], [3,3,1,5], [0,0,4,1,5],
  [1,3,0,3,4,1], [1,2,2,2,0], [5,0,3,1], [0,0,0,0,4,4], [0,0,3,4,3], [1,5,2,4,0], [2,0,2,0,0],
  [0,5,3], [0,3,3,0,5,5], [1,4,4,3,0,2], [1,1,2], [4,2,4,3], [0,0,2,1,5,0], [4,0,5,5], [0,0,0,0,2],
  [0,3,3,5,5,3], [0,0,3,3,1,5], [0,0,5,2,0], [0,5,5,2,2], [1,3,4,2,0], [0,2,0,0,5], [1,1,4,4],
  [0,3,0,4,1,3], [2,4,3,3,5], [0,0,3,4,4,2], [3,4,3], [0,2,1,3,4,2], [0,0,4,4], [1,5,3], [2,4,2,5],
  [2,1,4,0], [0,4,0,4,1], [0,2,5,1,5], [2,2,4,4,4], [0,2,5,5,2], [0,2,0,2,1,3], [0,3,4,4,2],
  [2,5,5,2], [2,5,1,5], [1,2,1,4,0], [1,1,5,3], [1,3,4,3], [2,0,2,1,3], [0,4,1,4,1,4], [4,0,4,1],
  [1,2,4,2,5], [0,4,4], [2,1,3,4,2], [0,0,0,3,4,4,2], [0,2,4,2,5], [0,0,2,0,2,1,3], [5,3],
  [0,0,2,5,5,2], [0,0,0,4,4], [0,2,2,4,4,4], [1,1,1,2], [3,3,0,5,5], [0,0,4,0,4,1], [0,3,4,3],
  [0,2,1,4,0], [0,3,0,3,4,1], [2], [0,0,0,5,3], [4,1,5], [0,2,2,2,0], [0,0,4,2,4,3], [0,3,3,0,4,1],
  [0,5,2,4,0], [0,0,5,0,3,1], [0,4,4,3,0,2], [1,2,1,2,1], [0,3,0,5,5,1], [1,3,4,4,2],
  [0,0,0,5,2,0], [0,2,4,3,3,5], [4,4,0,0,5], [2,0,5,1,4], [5,1,4,2,2], [1,4,4], [2,4,0,4],
  [2,0,3,0], [0,4,0,5,5], [3,4,2,0], [0,0,5,5,2,2], [0,0,5,5,2,5], [0,0,4,4,2], [1,4,4,2],
  [0,3,4,1,5,1], [1,1,4,4,2], [0,5,5,2,5], [4,4,2], [1,5,5,2,5], [0,0,0,4,4,2], [5,5,2,5],
  [3,4,1,5,1], [0,4,4,2], [0,0,4,2,2,5], [4,2,4], [0,4,3,5,0,4], [0,0,2,2], [1,3,4], [5,2,5,3],
  [5,1,2,0], [0,2,0,2,1], [0,5,3,1,3], [2,2,2,1,1], [0,5,3,3,5], [0,2,5,5,1,5], [0,2,1,4,3],
  [2,1,4,0,2], [5,0,0,3], [3,3,5,5], [0,4,4,1,3], [0,0,0,5], [1,2,4,0,5,5], [1,1,1,2,2],
  [0,3,4,2,1,1], [0,3,5,0], [2,5,5,2,2], [0,4,4,3,5], [0,2,1,5,1,1], [5], [0,0,0,3,4], [2,1,3],
  [0,2,5,5,5], [0,0,2,5,2,4], [0,4,4,0,2,1], [0,3,5,2,0], [0,0,3,0,4,1], [0,2,2,4,0,5],
  [1,5,1,5,1], [0,2,2,1,5,1], [1,2,1,5,1,1], [1,2,5,5,5], [3,0,4,1], [0,0,0,0,2,2], [0,0,4,2,4],
  [1,3,5,2,0], [2,2,5,2,5], [0,3,4], [0,2,1,5,5,3], [1,2,2,4,0,5], [1,1,5], [2,5,2,4], [2,1,5,1,1],
  [0,2,2,5,2,5], [3,5,2,0], [0,2,5,2,4], [1,2,1,3], [1,5], [2,2,1,5,1], [2,2,4,0,5], [0,3,0,4,1],
  [4,4,0,2,1], [2,5,5,5], [0,0,3,4], [0,4,2,2,5], [5,3,3,5], [5,3,1,3], [1,5,1,2,0], [1,1,3,4],
  [1,4,2,4], [2,5,5,1,5], [0,2,1,2,1,2], [2,0,2,1], [1,5,2,5,3], [0,2,2], [4,3,5,0,4], [1,2,1,4,3],
  [1,4,4,1,3], [2,2,0,4,0], [1,4,4,3,5], [5,1,5,1], [0,0,2,5,5,5], [3,1,3,1,4], [0,2,1,3],
  [1,3,5,0], [3,1,5,0,4], [0,5], [0,0,3,5,2,0], [1,4,2,2,5], [0,0,0,3,5,0], [0,2,4,0,5,5],
  [2,2,0,0,3], [2,1,4,1,1], [3,1,2,5,5], [1,2,2], [5,2,0,2], [5,0,4,0], [0,2,0,3,3], [2,1,5,3],
  [0,0,3,3,5,5], [0,0,2,1,4,3], [2,0,3,3], [0,0,0,0,5], [0,2,5,5,2,2], [0,0,4,4,1,3], [0,0,3,5,0],
  [0,3,3,5,5], [1,2,1,5,3], [0,5,0,0,3], [1,1,2,2], [0,2,1,4,0,2], [2,4,0,5,5], [4,2,2,5], [2,2],
  [1,2,0,2,1], [0,3,1,2,5,5], [0,2,1,4,1,1], [0,2,1,5,3], [0,2,2,0,0,3], [0,0,2,0,3,3],
  [2,1,2,1,2], [0,5,0,4,0], [1,1,1,3,4], [0,5,2,0,2], [0,0,0,4,2,2,5], [0,5,2,5,3],
  [0,0,2,5,5,1,5], [3,4], [0,0,5,3,3,5], [0,0,0,2,2], [0,2,2,2,1,1], [1,1,1,5], [2,1,5,5,3],
  [0,0,2,0,2,1], [0,4,2,4], [0,5,1,2,0], [2,1,4,3], [0,3,1,3,1,4], [3,4,2,1,1], [0,0,0,2,5,5,5],
  [0,0,5], [0,5,1,5,1], [0,3,1,5,0,4], [4,4,3,5], [3,5,0], [0,2,2,0,4,0], [4,4,1,3], [0,0,2,1,3],
  [0,3,0,4,2,4], [4,3,3], [0,0,4,2,1,3], [4,2,1,3], [0,4,2,1,3], [3,0,4,2,4], [1,1,4,3,3],
  [0,0,4,3,3], [0,4,3,3], [0,0,0,4,3,3], [1,4,2,1,3], [1,4,3,3], [5,1,5,5], [1,5,5,0], [0,2,1,1,5],
  [1,2,1,2,2,5], [5,1,2,1], [1,2,4,4,2], [0,2,2,1,5,5], [0,0,2,5,3,3], [0,0,3,4,1,5,5],
  [1,3,5,3,1], [1,3,4,1,1], [0,4,3,4,3], [0,2,0,2,5], [0,2,2,0,5], [0,2,0,4,4], [2,2,1,3,1],
  [1,3,1,3], [0,3,3,3,0,0], [1,3,3,3,3], [2,0,5,2], [0,3,5,1], [0,0,4,0,2], [3,0], [0,4,3,5,0,0],
  [0,2,5,3,5,3], [0,3,5,5,5], [1,4,0,2], [0,0,0,5,5,0], [0,2,5,2,0], [0,3,5,2,1], [0,0,5,0,5],
  [4,2,0], [0,4,4,1,1,5], [0,2,0,2,2,4], [5,1,1], [4,3,5,3], [0,0,5,1,5,5], [0,3,5,3,1],
  [0,2,5,3,1,2], [0,5,5,0], [0,3,4,1,1], [0,3,0,5,0,4], [3,1,1,2], [5,0,5], [0,4,1,4,2],
  [1,3,5,5,5], [0,2,4,4,2], [0,2,1,2,2,5], [2,5,3,5,3], [1,4,3,5,3], [2,0,2,2,4], [1,4,2,0],
  [3,5,2,1], [0,0,5,5,0], [3,5,5,5], [1,5,1,1], [4,4,1,1,5], [0,5,0,5], [2,5,2,0], [0,3,1,1,2],
  [1,5,1,5,5], [0,0,4,3,0,0], [0,3,4,1,5,5], [2,2,1,5,5], [1,5,1,2,1], [0,0,0,3,3,3,3],
  [0,2,2,1,1], [4,3,4,3], [0,0,3,1,5,3], [0,2,5,3,3], [0,0,4,2,5,1], [2,1,1,5], [1,2,0,2,5],
  [0,0,0,5,0,5], [0,0,3,5,2,1], [0,4,3,5,3], [0,0,2,5,2,0], [0,5,1,1], [1,2,0,4,4],
  [0,0,2,0,2,2,4], [4,0,2], [1,2,2,0,5], [0,0,3,5,5,5], [0,4,2,0], [3,0,0,3,1], [2,4,2,4,2],
  [3,1,5,3], [0,3,1,3], [2,2,1,4,0], [0,0,3,0], [0,3,0,3,0,3], [1,2,2,1,1], [4,2,5,1], [4,3,0,0],
  [0,3,3,3,3], [1,2,5,3,3], [0,0,2,0,2,5], [3,3,3,3], [1,4,2,5,1], [3,0,3,0,3], [0,3,0], [3,1,3],
  [0,0,0,4,0,2], [0,2,2,1,3,1], [0,0,3,5,1], [0,0,2,0,4,4], [0,0,2,2,0,5], [0,2,0,5,2],
  [0,3,0,0,3,1], [2,5,3,3], [0,0,0,3,0], [0,0,3,3,3,3], [0,2,2,1,4,0], [0,4,3,0,0], [0,0,3,1,3],
  [0,4,2,5,1], [0,3,1,5,3], [2,2,1,1], [0,2,4,2,4,2], [3,4,1,5,5], [0,5,1,5,5], [2,4,4,2],
  [4,1,4,2], [0,5,1,2,1], [3,4,1,1], [3,5,3,1], [2,1,2,2,5], [1,1,3,5,5,5], [1,5,0,5], [3,0,5,0,4],
  [5,5,0], [2,5,3,1,2], [2,0,2,5], [1,3,0], [3,5,1], [1,2,0,5,2], [3,3,3,0,0], [0,0,4,3,5,3],
  [2,2,0,5], [4,3,5,0,0], [0,4,0,2], [1,1,3,3,3,3], [1,1,3,1,3], [2,0,4,4], [0,0,5,0,4,3],
  [1,4,3,3,0], [4,4,2,1], [3,5,3,3], [0,3,5,3,3], [0,5,0,4,3], [0,4,4,2,1], [0,4,3,3,0], [4,3,3,0],
  [5,0,4,3], [1,3,5,3,3], [0,0,4,4,2,1], [0,2,2,1,2], [0,0,0,4,2,5], [2,5,2,5], [5,1,2], [1,3,4,1],
  [1,3,5,3], [0,0,4,4,2,1,3], [1,1,1,5,5,5], [2,2,5,5], [1,4,2,5,2], [0,0,2,2,1], [2,1,4,1,4],
  [0,5,1,3], [0,2,2,5,5,2], [1,1,4,2,5], [0,0,0,0,5,5,5], [3,0,0], [1,3,1,3,0], [0,0,4,0,2,0],
  [2,2,1,3], [0,3,5], [0,0,2,2,0,4], [5,1,2,2], [0,2,1,1,4], [1,1,5,1,3], [0,0,5,0,5,0], [0,3,5,2],
  [2,1,5,1,4], [2,1,3,1], [5,1], [1,2,2,0,4], [5,0,4,3,3], [0,3,0,0,2], [1,3,0,4,4], [0,5,5,5],
  [1,1,3,5], [2,5,2,5,3], [0,4,2,5,2], [3,1,3,0,2], [0,3,4,1], [1,3,5,2], [0,5,5,0,0], [1,5,5,5],
  [1,1,5,1], [4,4,3,3,5], [5,0,5,0], [0,3,5,3], [0,0,5,1,2], [0,2,5,2,5,3], [5,5,5], [3,0,0,2],
  [0,0,5,5,0,0], [0,0,3,5,3], [3,5,2], [0,5,0,5,0], [0,0,3,4,1], [0,4,4,3,3,5], [0,3,1,3,0,2],
  [1,5,1], [0,0,4,2,5,2], [2,2,1,2], [0,2,2,1], [1,2,2,5,5], [0,4,4,2,1,3], [1,5,1,2], [0,0,4,2,5],
  [0,2,2,5,5,3], [0,2,1,2,2,4], [0,2,1,2,1,2,1], [0,0,5,0,4], [1,1,3,4,1], [0,2,0,2,4], [1,5,1,3],
  [0,5,1], [1,3,5], [0,2,1,3,1], [0,0,5,5,5], [0,2,1,5,1,4], [3,0,4,4], [0,0,3,5,2], [4,0,2,0],
  [0,5,0,4,3,3], [3,3,5,3,5], [2,2,0,4], [3,0,0,3], [0,0,2,2,1,3], [0,0,3,0,0], [0,2,0,4,3,4],
  [0,0,5,1,2,2], [0,0,0,3,5], [0,3,1,3,0], [4,2,5], [5,0,4], [1,2,2,1], [0,2,5,2,5,2],
  [0,2,0,4,4,1,5], [0,0,5,1,3], [2,5,2,5,2], [1,5,0,4], [3,1,3,0], [0,5,1,2,2], [0,3,0,0],
  [2,0,4,4,1,5], [1,1,2,2,1], [1,4,2,5], [0,0,3,5], [2,0,4,3,4], [0,2,2,1,3], [0,3,0,0,3],
  [0,0,0,0,3,5], [2,1,2,1,2,1], [2,2,5,5,3], [1,1,5,1,2], [4,4,2,1,3], [2,2,1], [2,0,2,4],
  [0,5,0,4], [2,1,2,2,4], [0,4,2,5], [0,0,3,1,3,0], [0,0,2,2,1,2], [3,5,3], [0,2,1,4,1,4],
  [5,5,0,0], [3,4,1], [4,2,5,2], [0,5,1,2], [0,2,2,5,5], [0,2,5,2,5], [1,1,5,5,5], [1,1,3,5,2],
  [1,3,1,3,0,2], [5,1,3], [0,3,0,4,4], [0,2,2,0,4], [1,2,2,1,3], [0,3,3,5,3,5], [0,0,0,5,5,5],
  [2,2,5,5,2], [2,1,1,4], [3,5], [0,4,0,2,0], [0,0,5,1], [0,0,0,3,5,2], [0,3,0,5,1,2], [2,4,4],
  [0,0,2,5,1,4], [2,5,1,4], [0,2,5,1,4], [3,0,5,1,2], [1,1,2,4,4], [0,0,2,4,4], [0,2,4,4],
  [0,0,0,2,4,4], [1,2,5,1,4], [1,2,4,4], [2,4,3,3,4], [5,2,5,2,5], [3,0,2,1], [0,4,1,4],
  [5,5,1,2,0], [0,0,4,0], [0,4,0,4,0,4], [1,5,5,1,1], [2,5,3,1], [2,4,0,0], [0,4,4,4,4],
  [1,4,4,0,5], [0,2,1,1,5,3], [0,3,3,3,1], [1,2,0,5], [0,0,0,3,3,0], [0,5,3,5,0], [0,3,0,5,2],
  [0,0,3,0,3], [2,5,0], [0,2,2,1,1,3], [0,2,1,4,2,5], [3,1,1], [2,4,3,4], [0,3,1,3,3], [5,2,2,5],
  [2,1,2,5], [0,3,1,5,1], [4,2,1,1], [4,3,4,1], [3,0,4,3,5], [1,1,3,3,3,1], [1,3,0,3], [2,1,2,4,2],
  [3,3,0], [4,0,5,2,4], [1,3,1,3,3], [0,0,2,4,0,0], [0,2,2,0,3,5], [2,0,4,4,3], [1,3,1,5,1],
  [0,0,0,4,4,4,4], [0,5,5,1,1], [2,4,2,4], [0,0,3,0,2,1], [0,4,4,0,5], [0,0,2,5,3,1], [2,0,0,4],
  [3,1,3,3], [1,3,3,0], [0,2,0,0,4], [1,3,0,4,3,5], [3,1,5,1], [1,5,2,2,5], [0,2,0,4,4,3],
  [0,0,4,4,0,5], [0,0,2,2,0,3,5], [1,4,3,4,1], [1,4,2,1,1], [0,2,4,2,4], [0,0,3,1,4,1], [4,4,4,4],
  [1,2,5,3,1], [4,0,4,0,4], [0,4,0], [4,1,4], [0,0,0,2,0,5], [0,3,3,1,1,5], [0,0,4,3,1],
  [0,0,3,3,1,4], [0,0,5,5,0,3], [0,3,1,2,0], [0,0,3,1,3,3], [0,4,3,4,1], [0,4,0,5,2,4], [0,3,3,0],
  [0,4,2,1,1], [0,2,1,2,4,2], [4,1,1,5], [3,0,3], [0,2,1,2,5], [1,3,3,3,1], [0,5,2,2,5],
  [0,3,0,4,3,5], [3,1,4,1], [1,4,0], [4,3,1], [1,3,1,2,0], [3,3,4,4,4], [0,0,2,4,3,4], [5,5,0,3],
  [2,4,3,0,0], [0,2,0,5], [1,1,4,4,4,4], [1,1,4,1,4], [3,3,1,4], [1,3,1,4,1], [0,0,0,3,0,3],
  [0,0,3,0,5,2], [0,2,4,3,4], [0,0,5,3,5,0], [0,3,1,1], [1,3,3,1,4], [0,0,2,1,4,2,5], [2,0,5],
  [1,5,5,0,3], [0,0,3,3,3,1], [0,2,5,0], [0,3,1,4,1], [0,5,5,0,3], [0,3,3,1,4], [3,3,1,1,5],
  [1,4,1,4], [0,3,3,4,4,4], [1,4,4,4,4], [3,1,2,0], [0,4,3,1], [0,0,2,0,5], [4,0], [0,2,4,3,0,0],
  [0,2,4,3,3,4], [4,4,0,5], [0,0,0,4,0], [0,0,4,4,4,4], [0,5,5,1,2,0], [0,2,4,0,0], [0,0,4,1,4],
  [0,2,5,3,1], [0,3,0,2,1], [5,5,1,1], [0,5,2,5,2,5], [2,2,0,3,5], [2,1,1,5,3], [1,2,4,3,4],
  [2,1,4,2,5], [1,2,5,0], [3,0,5,2], [0,0,3,3,0], [3,3,3,1], [1,3,1,1], [2,2,1,1,3], [0,3,0,3],
  [5,3,5,0], [0,4,1,1,5], [0,2,0,4,1,3], [3,5,5], [0,0,3,4,1,5], [3,4,1,5], [0,3,4,1,5],
  [2,0,4,1,3], [1,1,3,5,5], [0,0,3,5,5], [0,3,5,5], [0,0,0,3,5,5], [1,3,4,1,5], [1,3,5,5],
  [3,1,1,4,2], [1,3,5,2,5], [3,1,5,3,4], [1,3,4,0], [2,0,4,3], [0,0,2,2,0], [2,2,2,1], [1,2,1,1],
  [2,4,4,3,3], [0,2,0,2], [4,2,4,0], [0,5,1,1,4], [0,2,1,4,3,0], [4,2,5,5], [0,0,0,5,0],
  [0,0,5,5,5,5], [0,4,4,1,3,0], [0,3,5,0,0], [0,0,5,1,5], [0,3,4,2,1], [0,2,0,3,1], [4,4,1,1],
  [0,4,3,4,3,4], [2,5,3,3,4], [0,2,1,5,1], [0,4,4,0,2], [0,2,2,1,5], [2,2,1,1,4], [1,5,1,5],
  [0,2,2,5,5,5], [1,5,5,5,5], [2,1,3,0], [0,5,2,1], [0,0,3,0,4], [5,0], [0,3,5,2,0,0], [1,2,1,5,1],
  [0,0,0,2,0,2], [0,0,2,0,4,3], [0,3,5,2,5], [0,0,4,2,4,0], [0,2,1,1], [1,2,2,1,5],
  [0,0,3,1,5,3,4], [3,0,4], [1,4,4,0,2], [0,0,2,2,2,1], [0,3,4,0], [2,1,5,1], [1,5,0], [5,2,1],
  [1,2,1,3,0], [2,2,5,5,5], [0,0,3,5,2,5], [4,4,0,2], [3,5,2,0,0], [0,3,0,4], [1,1,5,5,5,5],
  [1,1,5,1,5], [2,2,1,5], [0,0,2,1,2,2], [0,5,2,5,1], [0,4,2,5,1,4], [0,2,2,0], [0,5,3,1,1],
  [0,3,1,3,5,3], [5,1,1,4], [2,0,2], [0,3,1,3,4], [1,2,2,2,1], [0,4,3,3,4], [0,2,0,5,2,4],
  [0,0,2,1,5,1], [5,5,5,5], [1,3,4,2,1], [5,0,5,0,5], [0,5,0], [5,1,5], [0,0,0,3,0,4],
  [0,2,2,1,1,4], [0,0,5,2,1], [0,0,2,2,1,5], [0,0,4,4,0,2], [0,2,1,3,0], [2,1,2,2], [1,2,2,0],
  [0,3,0,0,5], [1,2,0,5,2,4], [2,1,4,1], [1,4,3,3,4], [0,3,0,5,5,2], [0,0,4,2,5,5],
  [0,0,2,5,3,3,4], [1,5,2,5,1], [1,5,3,1,1], [0,3,5,3,5], [1,2,1,2,2], [0,0,3,5,0,0],
  [0,2,5,3,3,4], [3,0,5,5,2], [1,2,1,4,1], [0,0,0,5,5,5,5], [0,4,4,1,1], [3,5,3,5], [0,0,2,0,3,1],
  [0,4,2,5,5], [0,0,3,4,2,1], [3,0,0,5], [0,2,1,2,2], [4,3,3,4], [3,1,3,4], [0,2,1,4,1], [5,3,1,1],
  [5,2,5,1], [2,0,5,2,4], [1,1,2,2,2,1], [1,2,0,2], [3,1,3,5,3], [2,2,0], [4,2,5,1,4],
  [0,3,1,1,4,2], [0,2,2,2,1], [1,3,0,4], [0,0,0,2,2,0], [0,4,2,4,0], [0,2,0,4,3], [0,0,2,0,2],
  [3,4,0], [0,2,4,4,3,3], [0,3,1,5,3,4], [2,1,1], [3,5,2,5], [2,1,4,3,0], [4,3,4,3,4], [2,0,3,1],
  [0,5,1,5], [4,4,1,3,0], [0,0,5,0], [0,5,0,5,0,5], [1,4,4,1,1], [3,4,2,1], [3,5,0,0], [0,5,5,5,5],
  [1,4,2,5,5], [0,0,4,0,5,2], [1,5,2,2,0], [5,5,3,1], [2,4,2,2], [0,2,4,2,2], [0,4,0,5,2],
  [0,5,5,3,1], [0,5,2,2,0], [5,2,2,0], [4,0,5,2], [1,2,4,2,2], [0,0,5,5,3,1], [4,1,2], [0,2,0,5,5],
  [0,3,3,0,5], [1,2,4,3,3], [0,2,2,4,2,4], [0,0,0,4,4,4], [3,3,4,4,3], [3,1,1,5], [2,4],
  [0,5,0,3,0], [0,0,4,1], [0,0,0,2,4,3], [0,0,3,3,1,3], [2,4,2], [0,2,1,2,1,4], [4,4,0,0], [2,5,1],
  [5,3,4,3], [0,4,1,3], [0,3,3,4,4], [0,3,4,3,4], [1,1,4,4,4], [1,1,2,4,3], [1,2,1,2,0,3],
  [0,2,0,0,2], [0,0,0,0,2,4], [2,1,4,2,5,5], [2,0,0,3,3], [1,1,4,1,3], [5,5,3,1,2], [3,3,1],
  [3,0,3,5], [0,4,0,5], [2,2,0,3,0], [0,5,3,4], [0,0,2,1,2,0], [0,0,4,1,2], [3,4,3,4,3], [1,4,0,5],
  [2,1,2,0], [0,4,1,3,3], [0,2,0,0], [2,0,2,0,2,0], [1,1,3,3,1], [1,5,3,4], [0,0,2,4], [2,2,2,2,0],
  [0,2,4,3,3], [2,0,0,2], [0,0,2,4,3,3], [0,0,2,0,0], [0,2,2,2,2,0], [0,0,4,1,3,3], [0,0,0,2,4],
  [0,2,1,2,0], [5,3,4], [4,0,5], [1,3,3,1], [0,3,4,3,4,3], [0,2,0,2,0,2,0], [1,4,1,2], [0,4,1],
  [1,2,4], [0,3,1,2,1], [0,0,4,4,4], [0,3,1,4,1,5], [2,0,5,5], [0,0,2,4,3], [5,0,3,0],
  [0,4,0,5,2,2], [2,2,4,2,4], [3,3,0,5], [3,3,1,3], [0,3,3,1], [1,3,3,4,4], [0,5,5,3,1,2],
  [1,4,1,3], [0,0,5,3,4], [0,2,0,0,3,3], [0,2,2,0,3,0], [0,2,1,4,2,5,5], [0,0,4,0,5], [1,1,2,5,1],
  [0,3,0,3,5], [0,3,4,3,4,2], [4,4,4], [2,0,0,3], [0,0,4,4,0,0], [0,0,2,4,2], [2,4,3], [0,4,0,4,0],
  [0,0,2,5,1], [0,4,1,1,5,5], [0,2,1,2,0,3], [1,4,1], [0,0,5,3,4,3], [3,4,3,4,2], [0,5,3,4,3],
  [2,1,2,0,3], [0,2,5,1], [1,2,4,3], [0,4,4,0,0], [1,4,4,4], [1,1,4,1], [4,1,1,5,5], [4,0,4,0],
  [0,2,4,2], [0,0,4,1,3], [1,1,4,1,2], [0,0,4,0,4,0], [0,2,4,3], [3,1,4,1,5], [3,1,2,1], [4,1],
  [1,3,3,0,5], [4,0,5,2,2], [0,2,0,0,3], [1,2,0,5,5], [0,4,4,4], [1,1,2,4], [0,4,1,2],
  [0,3,3,4,4,3], [1,1,5,3,4], [0,0,0,0,4,4,4], [2,0,0], [1,2,1,2,0], [0,0,5,0,3,0], [2,4,3,3],
  [0,2,4], [0,0,3,3,0,5], [4,1,3,3], [0,3,1,1,5], [0,3,3,1,3], [0,0,0,5,3,4], [3,4,3,4], [4,1,3],
  [1,2,5,1], [1,2,4,2], [0,0,5,5,3,1,2], [1,1,1,4,4,4], [3,3,4,4], [1,5,3,4,3], [0,0,3,3,1],
  [2,1,2,1,4], [0,2,0,5,3,5], [5,2,2], [0,0,5,3,1,2], [5,3,1,2], [0,5,3,1,2], [2,0,5,3,5],
  [1,1,5,2,2], [0,0,5,2,2], [0,5,2,2], [0,0,0,5,2,2], [1,5,3,1,2], [1,5,2,2], [3,0,3,4], [1,2,0],
  [2,4,1], [1,3,0,4,3], [2,2,2,0,0], [0,0,5,2,4,2], [3,3,0,4], [5,2,4,0,0], [0,5,0,3],
  [1,1,2,2,2,2], [1,1,2,1,2], [3,0,5,5], [0,4,1,4,4], [3,5,5,3], [5,1,5,3], [0,4,1,3,1], [2,5,1,1],
  [2,4,2,1], [2,1,3,0,3], [1,1,2,4,4,4], [1,4,0,4], [2,0,4,0,5], [4,4,0], [2,0,3,5,2],
  [0,2,0,0,2,1], [2,2,0,3], [0,0,0,2,0], [0,0,2,2,2,2], [0,3,3,1,5,0], [0,5,2,0,0], [0,0,2,1,2],
  [0,5,3,4,1], [0,2,1,4,2], [3,3,1,1], [0,3,5,3,5,3], [2,4,4,3,5], [0,0,3,0,3,4], [2,2,2,2],
  [1,5,3,4,1], [2,0,2,0,2], [0,2,0], [2,1,2], [0,0,0,5,0,3], [0,2,0,2,2,5], [0,0,2,4,1],
  [0,0,3,0,5,5], [0,0,3,3,0,4], [0,3,0,4,3], [2,0,0,2,1], [3,5,3,5,3], [2,1,4,2], [0,2,1,2],
  [3,3,1,5,0], [0,0,2,0], [0,2,0,2,0,2], [1,3,3,1,1], [5,3,4,1], [5,2,0,0], [0,2,2,2,2],
  [1,2,2,0,3], [1,3,0,3,4], [0,0,0,4,0,4], [0,0,2,4,3,1], [0,5,2,4,2], [0,0,3,4,3,0], [0,4,1,1],
  [1,3,0,5,5], [0,0,2,0,3,1,3], [5,0,3], [1,3,3,0,4], [0,0,2,4,4,4], [0,5,3,0], [1,4,1,4,4],
  [0,0,5,2,0,0], [0,2,4,4,3,5], [3,3,1,4,4], [1,4,1,3,1], [0,0,0,2,2,2,2], [0,3,3,1,1], [5,2,5,2],
  [0,0,2,1,4,2], [0,2,2,0,3], [0,0,5,3,4,1], [3,1,1,4], [2,0,0,4,4], [1,5,2,4,2], [2,0,3,1,3],
  [1,5,3,0], [2,4,3,1], [0,0,4,4,0], [2,4,4,4], [1,4,1,1], [4,3,3,5,5], [0,4,0,4], [3,4,3,0],
  [0,2,1,1,3], [0,0,4,1,4,4], [0,2,4,2,1], [0,2,0,3,5,2], [0,4,4,0], [0,2,5,1,1], [0,2,0,4,0,5],
  [2,1,1,3], [4,0,4], [0,5,1,5,3], [1,2,4,4,4], [0,3,5,5,3], [0,2,1,3,0,3], [0,2,0,0,4,4],
  [0,2,4,4,4], [1,5,0,3], [0,0,0,4,4,0], [0,3,4,3,0], [0,2,4,3,1], [0,0,4,0,4], [5,3,0],
  [0,4,3,3,5,5], [0,2,0,3,1,3], [4,1,1], [5,2,4,2], [0,3,0,3,4], [0,3,3,0,4], [0,3,0,5,5],
  [2,0,2,2,5], [1,2,1,2], [0,2,2,2,0,0], [1,2,2,2,2], [3,0,4,3], [0,2,4,1], [0,0,5,0,3], [2,0],
  [0,5,2,4,0,0], [4,1,4,4], [1,4,4,0], [0,3,1,1,4], [1,2,1,3,0,3], [4,1,3,1], [1,3,5,5,3],
  [0,3,3,1,4,4], [0,0,2,2,0,3], [0,0,2,4,4,3,5], [1,2,4,2,1], [1,2,5,1,1], [0,5,2,5,2],
  [0,0,4,4,3,4], [0,0,5,5,3], [1,5,5,3], [0,2,5,1,4,1], [1,1,5,5,3], [0,4,4,3,4], [5,5,3],
  [1,4,4,3,4], [0,0,0,5,5,3], [4,4,3,4], [2,5,1,4,1], [0,5,5,3], [3,1,5,2], [0,2,1,2,1,5],
  [2,5,3,1,1], [0,0,0,3,4,4,4], [0,0,4], [0,4,1,4,1], [0,2,1,4,0,5], [4,1,5,5], [2,4,0],
  [0,2,2,5,2,4], [5,5,1,2], [0,0,3,1,2], [0,0,0,5,3,3,4], [0,4,3,4,2], [0,0,3,4,4,1,4], [2,5],
  [0,0,4,2,2,4], [0,0,0,3,3], [0,3,3,3,1,1], [1,1,1,4], [3,1,4,4,2], [0,0,3,0,3,1], [0,5,3,5],
  [0,4,1,3,0], [5,3,3,4], [3,3], [1,3,0,3,1], [0,2,1,3,4,4], [0,2,4,4,0,2], [0,3,1,4,2],
  [0,2,5,5,3,3], [0,0,2,2,5,3], [3,1,3,1,3], [0,4,0,5,0], [1,1,1,2,5], [0,4,3,0,3], [0,0,3,1,5,2],
  [2,2,5,3], [0,0,0,0,4], [0,3,4,4,3,3], [0,0,5,5,1,2], [0,0,2,4,0], [0,2,2,4,4], [1,3,1,4,2],
  [0,4,0,0,2], [1,1,3,3], [0,3,1,5,0,3], [3,4,4,2,5], [1,5,3,3,4], [0,0,0,2,4,0], [0,3,4,4,2,5],
  [2,5,5,3,3], [2,4,4,0,2], [2,1,3,4,4], [1,3,3], [4,3,0,3], [4,0,5,0], [0,2,2,5,3], [3,1,4,2],
  [0,0,2,2,4,4], [1,3,1,5,2], [1,5,5,1,2], [2,2,5,2,4], [1,4,1,5,5], [4,1,4,1], [0,0,3,4,4,4],
  [2,1,2,1,5], [0,3,1,2], [1,2,4,0], [2,1,4,0,5], [0,4], [0,0,2,4,3,0], [0,5,3,3,4], [4,2,2,4],
  [4,2,1,2], [1,4,1,3,0], [1,1,2,5], [1,5,3,5], [3,4,4,1,4], [0,3,1,3,1,3], [3,0,3,1], [1,4,3,4,2],
  [0,3,3], [4,1,5,3,4], [3,1,4,1,1], [0,3,3,4,3,4], [2,4,3,0], [0,3,4,3,5], [1,3,1,2], [1,4],
  [2,2,4,2,5], [3,3,5,0,4], [0,2,0,5,1], [5,5,0,3,1], [3,4,4,4], [0,0,2,5], [1,3,1,4,1,1],
  [1,3,4,4,4], [2,0,5,1], [0,0,0,0,3,3], [0,0,5,3,5], [1,2,4,3,0], [3,3,4,3,4], [0,2,5],
  [0,3,1,4,4,2], [1,3,3,5,0,4], [1,1,4], [3,4,3,5], [0,3,1,4,1,1], [4], [0,0,0,2,5], [3,1,2],
  [0,3,4,4,4], [0,0,3,4,3,5], [0,5,5,0,3,1], [0,2,4,3,0], [0,0,2,0,5,1], [0,3,3,5,0,4],
  [1,4,1,4,1], [0,2,2,4,2,5], [0,3,1,5,2], [3,1,5,0,3], [4,0,0,2], [2,2,4,4], [0,5,5,1,2],
  [0,0,0,4], [1,3,4,4,2,5], [1,1,1,3,3], [0,2,5,3,1,1], [0,2,4,0], [3,4,4,3,3], [0,4,1,5,5],
  [0,0,5,3,3,4], [5,3,5], [0,4,1,5,3,4], [0,0,3,3], [1,2,5], [4,3,4,2], [4,1,3,0], [0,3,0,3,1],
  [0,4,2,1,2], [3,3,3,1,1], [0,4,2,2,4], [0,3,4,4,1,4], [0,0,3,3,5,3], [0,0,2,2,5], [1,2,2,5],
  [0,3,1,3,0,4], [1,1,2,2,5], [0,3,3,5,3], [2,2,5], [1,3,3,5,3], [0,0,0,2,2,5], [3,3,5,3],
  [3,1,3,0,4], [0,2,2,5], [1,2,5,5,3], [0,0,0,4,3,0], [0,2,2,1,3,4], [4,2,2,5,5], [3,0,4,1,5],
  [4,1,5,3,3], [1,5,5], [3,5,0,5], [3,0,2,0], [0,4,4,2,5], [2,5,3,0], [0,0,4,4,3,3], [0,2,0,2,5,1],
  [3], [0,0,0,4,2], [5,1,4], [0,3,3,3,0], [0,0,5,3,5,2], [0,2,2,0,5,1], [0,4,3,5,0], [0,0,4,0,2,1],
  [0,5,5,2,0,3], [1,3,1,3,1], [0,2,0,4,4,1], [0,0,0,2,5,5,3], [0,3,5,3,4], [0,0,3,0,3,1,2], [4,2],
  [0,0,3,4,4,3], [0,0,0,5,5], [0,3,3,5,5,5], [1,1,1,3], [2,2,0,4,4], [0,0,5,0,5,1], [0,2,5,2],
  [0,3,1,5,0], [0,2,5,5,3], [3,4,4,3], [3,4,1,4], [1,3,1,5,0], [1,1,4,2], [1,2,5,2], [3,0,3,1,2],
  [0,5,1,5,1,5], [5,0,5,1], [1,3,5,3,4], [0,5,5], [2,4,3,0,2], [0,0,2,5,5,3], [2,5,2],
  [0,2,4,3,0,2], [0,0,5,5], [1,4,2], [3,5,3,4], [3,1,5,0], [0,5,0,5,1], [0,3,4,1,4], [3,3,5,5,5],
  [0,3,4,4,3], [0,3,0,3,1,2], [0,0,3,1,4,0], [4,4,2,5], [0,0,0,0,3], [0,2,2,4,4,2], [0,0,2,2,1,4],
  [0,0,4,3,0], [0,4,4,3,3], [1,2,5,3,0], [0,3,0,0,4], [1,1,5,5], [0,2,0,5,1,2], [2,2,1,3,4],
  [1,2,0,2,5,1], [1,3,3,3,0], [4,0,2,1], [0,0,0,0,5,5], [0,0,2,5,2], [1,4,3,5,0], [3,0,3,0,0],
  [0,4,2], [0,2,2,0,4,4], [1,5,5,2,0,3], [1,1,3], [5,3,5,2], [3,1,4,0], [0,2,1,5,3,5], [4,2,5,1,1],
  [0,0,0,3,3,3,0], [0,0,3], [0,3,1,3,1], [0,2,0,5,0,0], [2,2,4,3], [4,3,0], [0,3,1,4,4,0],
  [2,2,1,4], [0,0,5,1,4], [1,3,1,4,0], [1,2,2,1,4], [3,1,4,4,0], [1,2,2,4,3], [3,1,3,1],
  [0,0,3,3,3,0], [2,1,5,3,5], [0,5,1,4], [1,4,3,0], [2,0,5,0,0], [0,3], [0,0,4,3,5,0], [0,3,1,4,0],
  [2,0,5,1,2], [3,0,0,4], [4,4,3,3], [0,2,2,1,4], [0,0,0,3], [1,2,2,1,3,4], [1,1,1,5,5],
  [0,4,2,5,1,1], [0,4,3,0], [2,2,4,4,2], [0,2,2,4,3], [2,5,5,3], [5,5], [1,5,0,5,1], [0,4,1,5,3,3],
  [0,3,0,4,1,5], [0,2,5,3,0], [0,4,2,2,5,5], [0,0,4,4,2,5], [5,1,5,1,5], [0,3,0,2,0], [1,1,1,4,2],
  [0,3,5,0,5], [2,0,2,5,1], [0,3,0,3,0,0], [4,3,5,0], [0,5,3,5,2], [1,5,1,4], [1,3], [2,0,4,4,1],
  [5,5,2,0,3], [0,4,0,2,1], [2,2,0,5,1], [3,3,3,0], [0,0,4,2], [0,0,2,0,3,5], [1,3,5,5,0],
  [3,3,4,1], [5,2,5,5], [0,5,2,5,5], [0,2,0,3,5], [0,3,3,4,1], [0,3,5,5,0], [3,5,5,0], [2,0,3,5],
  [1,5,2,5,5], [0,0,3,3,4,1], [0,2,2,0,0,4], [2,2,2], [5,0,0,4], [0,0,2,2,0,0], [0,0,5,2,5],
  [5,2,4], [0,2,0,2,0], [0,0,5,3,1], [0,2,1,1,3,3], [0,3,5,5,0,5], [1,2,1], [0,0,3,4,2,4],
  [0,5,0,0,5], [0,0,0,0,5,2], [2,0,3,1,3,3], [4,4,2,2,5], [1,1,2,1,4], [3,3,4,1,5], [4,4,1],
  [4,0,4,3], [0,2,0,3], [2,2,0,0,5], [0,3,4,2], [0,0,5,1,5,0], [0,2,1,5], [0,3,5,5,3,3],
  [1,1,3,4,2], [0,0,0,0,2,2,2], [5,0,0], [1,5,1,5,0], [0,0,3,0,4,0], [4,4,1,5], [0,5,2],
  [0,0,2,1,5,5], [2,1,4,4], [0,4,1,1,3], [1,2,1,5], [0,2,1], [1,5,2], [0,4,1,5,1], [0,0,2,2,2],
  [0,3,0,3,4,3], [5,0,3,3], [0,0,5,2,4], [3,0,4,0], [0,2,0,3,5,5], [2,1,2,1,1], [2,1,5,5], [2,1,5],
  [0,5,0,3,3], [0,2,1,5,5], [1,4,4,1,5], [0,2,1,2,1,1], [0,0,0,2,2,2], [3,5,5,3,3], [4,1,1,3],
  [5,2], [0,3,0,4,0], [0,0,2,1], [0,0,0,5,2,4], [2,2,0,0,4], [0,3,4,2,4], [3,5,5,0,5], [0,5,3,1],
  [1,5,2,4], [0,2,2,0,0], [1,2,2,2], [1,1,2,1], [2,1,1,3,3], [2,0,2,0], [0,5,2,5], [0,0,2,1,4],
  [0,0,2,1,5], [4,2,4,2,4], [1,2,0,3], [5,1,5,0], [0,2,1,4,4], [0,5,0,0], [2,1,3,0,3,3],
  [1,1,4,4,1], [1,3,4,2], [0,0,5,2], [2,0,2,0,4], [0,4,4,1,5], [0,4,4,1,4], [0,0,0,3,4,2],
  [4,2,4,2], [2,1,4], [1,5,3,1], [1,5,2,5], [0,0,3,3,4,1,5], [1,1,1,2,2,2], [4,4,2,2], [1,3,4,2,4],
  [0,0,4,4,1], [2,0,2,0,5], [4,4,1,4], [0,4,4,1], [1,4,4,2,2], [0,3,3,4,1,5], [1,2,1,4],
  [0,0,3,4,2], [0,4,4,2,2,5], [0,2,2,0,0,5], [0,2,0,3,1,3,3], [0,0,2,0,3], [1,1,5,3,1],
  [0,4,0,4,3], [0,0,4,4,1,4], [5,2,5], [0,2,0,2,0,5], [2,2,0,0], [5,3,1], [3,4,2,4], [0,2,1,4],
  [0,4,4,2,2], [0,4,2,4,2], [1,1,2,2,2], [1,1,5,2,4], [1,3,5,5,0,5], [1,1,2,1,5], [0,0,2,0,2,0],
  [0,5,2,4], [3,0,3,4,3], [4,1,5,1], [2,1], [1,2,1,5,5], [2,0,3,5,5], [0,5,0,0,4], [1,5,0,3,3],
  [0,2,2,2], [1,1,5,2], [5,0,0,5], [0,0,4,4,1,5], [0,0,5,0,0], [0,2,0,2,0,4], [0,0,2,1,4,4],
  [0,0,0,5,2], [0,5,1,5,0], [3,4,2], [2,0,3], [1,4,4,1], [0,4,2,4,2,4], [0,2,1,3,0,3,3]]

theorem certWords513_length : certWords513.length = 2184 := by decide

/-- Ключ класса PGL(2,13): нормальная форма как 4-кортеж. -/
def key13 (M : Matrix (Fin 2) (Fin 2) (ZMod 13)) : ZMod 13 × ZMod 13 × ZMod 13 × ZMod 13 :=
  (nf13 M 0 0, nf13 M 0 1, nf13 M 1 0, nf13 M 1 1)

/-- Лексикографический порядок ключей (по val компонент). -/
def keyLt13 (a b : ZMod 13 × ZMod 13 × ZMod 13 × ZMod 13) : Prop :=
  a.1.val < b.1.val ∨
    (a.1.val = b.1.val ∧
      (a.2.1.val < b.2.1.val ∨
        (a.2.1.val = b.2.1.val ∧
          (a.2.2.1.val < b.2.2.1.val ∨
            (a.2.2.1.val = b.2.2.1.val ∧ a.2.2.2.val < b.2.2.2.val)))))

instance instIrreflKeyLt13 : Std.Irrefl keyLt13 :=
  ⟨by intro a; unfold keyLt13; omega⟩

/-- Решаемость keyLt13 (явный инстанс: синтез через `unfold`). -/
instance instDecidableRelKeyLt13 : DecidableRel keyLt13 := fun a b => by
  unfold keyLt13
  infer_instance

/-- Ключи 2184 слов сертификата. -/
def certKeys513 : List (ZMod 13 × ZMod 13 × ZMod 13 × ZMod 13) :=
  certWords513.map (fun w => key13 (wordMat13 w))

/-- Транзитивность лексикографического порядка ключей. -/
instance instIsTransKeyLt13 : IsTrans (ZMod 13 × ZMod 13 × ZMod 13 × ZMod 13) keyLt13 :=
  ⟨by intro a b c hab hbc
      unfold keyLt13 at *
      omega⟩

/-- Линейная ЦЕПНАЯ проверка строгого возрастания ключей: O(n) сравнений
вместо O(n²) у `Pairwise` (ключи сертификата уже отсортированы `lps3_gen.py`;
наивный `decide` по `Pairwise` упирался в таймаут 500 с на 2184 классах). -/
def chainLt13 : List (ZMod 13 × ZMod 13 × ZMod 13 × ZMod 13) → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (keyLt13 a b) && chainLt13 (b :: t)

/-- Сертификат: строгое возрастание соседних ключей (проверка ЯДРОМ, линейная). -/
theorem certKeys513_chain : chainLt13 certKeys513 = true := by decide

/-- Цепная проверка ⟹ попарная (через транзитивность ключевого порядка). -/
theorem pairwise_of_chainLt13 : ∀ l : List (ZMod 13 × ZMod 13 × ZMod 13 × ZMod 13),
    chainLt13 l = true → l.Pairwise keyLt13
  | [], _ => List.Pairwise.nil
  | [_], _ => by
      rw [List.pairwise_cons]
      exact ⟨by simp, List.Pairwise.nil⟩
  | a :: b :: t, h => by
      have h' : decide (keyLt13 a b) = true ∧ chainLt13 (b :: t) = true := by
        simpa only [chainLt13, Bool.and_eq_true_iff] using h
      exact List.Pairwise.cons_cons_of_trans (of_decide_eq_true h'.1)
        (pairwise_of_chainLt13 (b :: t) h'.2)

/-- Сортировка ключей (из линейной цепной проверки). -/
theorem certKeys513_sorted : certKeys513.Pairwise keyLt13 :=
  pairwise_of_chainLt13 certKeys513 certKeys513_chain

/-- Сортировка ⟹ попарная различность ключей. -/
theorem certKeys513_nodup : certKeys513.Nodup := certKeys513_sorted.nodup

/-- Равные классы PGL ⟹ равные ключи (X^{5,13}). -/
theorem key13_eq_of_pgl_eq {a b : List (Fin 6)}
    (h : wordPGL13 a = wordPGL13 b) : key13 (wordMat13 a) = key13 (wordMat13 b) := by
  have h' : ProjGenLinGroup.mk ((a.map genGL).prod) =
      ProjGenLinGroup.mk ((b.map genGL).prod) := by
    rw [map_prod_genGL13_mk, map_prod_genGL13_mk]
    exact h
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp h'
  have hm : (a.map genMat).prod * ((u : ZMod 13) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 13))) =
      (b.map genMat).prod := by
    have h2 := congrArg (fun g : GL (Fin 2) (ZMod 13) =>
      (g : Matrix (Fin 2) (Fin 2) (ZMod 13))) hu
    simpa only [GeneralLinearGroup.coe_mul, map_prod_genGL13_val,
      GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← smul_one_eq_diagonal] using h2
  have hb : (b.map genMat).prod = (u : ZMod 13) • (a.map genMat).prod := by
    rw [← hm, Matrix.mul_smul, mul_one]
  have hnf : nf13 ((b.map genMat).prod) = nf13 ((a.map genMat).prod) := by
    rw [hb]
    exact nf13_scale (M := (a.map genMat).prod)
      (by simpa [wordMat13] using wordMat13_det_ne_zero a) (Units.ne_zero u)
  show key13 ((a.map genMat).prod) = key13 ((b.map genMat).prod)
  unfold key13
  rw [hnf]

/-- Различные ключи ⟹ различные классы PGL(2,13). -/
theorem nodup_words_of_keys513 {ws : List (List (Fin 6))}
    (h : (ws.map (fun w => key13 (wordMat13 w))).Nodup) : (ws.map wordPGL13).Nodup := by
  induction ws with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨h1, h2⟩ := h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h2⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨x, hx, hxeq⟩ := hmem
    apply h1
    rw [List.mem_map]
    exact ⟨x, hx, key13_eq_of_pgl_eq hxeq⟩

/-- 2184 различных элемента PGL(2,13) из сертификата. -/
theorem certPGL513_nodup : (certWords513.map wordPGL13).Nodup :=
  nodup_words_of_keys513 (by simpa [certKeys513] using certKeys513_nodup)

/-- **⟨S⟩ = PGL(2,13)**: 2184 различных класса из ⟨S⟩ при |PGL| = 2184. -/
theorem H513_eq_top : H513 = ⊤ := by
  classical
  have hnodup : (certWords513.map wordPGL13).Nodup := certPGL513_nodup
  have hlen : (certWords513.map wordPGL13).length = 2184 := by
    rw [List.length_map, certWords513_length]
  have hmem : ∀ x ∈ certWords513.map wordPGL13, x ∈ H513 := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨w, -, rfl⟩ := hx
    exact wordPGL13_mem w
  have hcard : 2184 ≤ Nat.card H513 := by
    have hinj : Function.Injective
        (fun x : ↑(certWords513.map wordPGL13).toFinset =>
          (⟨x.1, hmem x.1 (List.mem_toFinset.mp x.2)⟩ : H513)) := by
      intro x y hxy
      have h1 : (x.1 : PGL(2, ZMod 13)) = y.1 :=
        congrArg (fun z : H513 => (z : PGL(2, ZMod 13))) hxy
      exact Subtype.ext h1
    have hle := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_eq_fintype_card, Fintype.card_coe,
      List.toFinset_card_of_nodup hnodup, hlen] at hle
    exact hle
  have : Nat.card (PGL(2, ZMod 13)) ≤ Nat.card H513 := by
    rw [card_PGL_2_13]
    exact hcard
  exact Subgroup.eq_top_of_le_card H513 this

/-- **ЗАМЫКАНИЕ ГЕНЕРАТОРОВ X^{5,13} — ВСЯ ГРУППА:** `⟨S⟩ = PGL(2,13)`. -/
theorem closure_genSet_eq_top :
    Subgroup.closure (genSet : Set (PGL(2, ZMod 13))) = ⊤ := by
  have hrange : (genSet : Set (PGL(2, ZMod 13))) = Set.range genPGL := by
    classical
    rw [genSet, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [hrange]
  exact H513_eq_top

/-- Следствие: |⟨S⟩| = 2184 (полная генерация). -/
theorem card_H513_eq : Nat.card H513 = 2184 := by
  rw [H513_eq_top, Subgroup.card_top, card_PGL_2_13]

-- ============================================================
-- §7. СВОДКА LPS-3
-- ============================================================

/-- **ИТОГ LPS-3:** (1) X^{13,5}: ⟨S⟩ = PGL(2,5) (120-словесный сертификат);
(2) X^{5,13}: ⟨S⟩ = PGL(2,13) (2184-словесный сертификат; линейная цепная
проверка ключей `chainLt13`); (3) элементы порядков 2, 3, 4, 7, 13 в ⟨S⟩ и
1092 ∣ |⟨S⟩|; (4) |⟨S⟩| = 2184. -/
theorem lps3_showcase :
    Subgroup.closure (genSet135 : Set (PGL(2, ZMod 5))) = ⊤ ∧
      certWords135.length = 120 ∧
      Subgroup.closure (genSet : Set (PGL(2, ZMod 13))) = ⊤ ∧
      certWords513.length = 2184 ∧
      Nat.card H513 = 2184 ∧
      (1092 ∣ Nat.card H513) ∧
      (Nat.card H513 = 1092 ∨ Nat.card H513 = 2184) ∧
      orderOf (wordPGL13 w4_13) = 4 ∧
      orderOf (wordPGL13 w3_13) = 3 ∧
      orderOf (wordPGL13 w7_13) = 7 ∧
      orderOf (wordPGL13 w13_13) = 13 ∧
      orderOf (wordPGL13 w2_13) = 2 :=
  ⟨closure_genSet135_eq_top, certWords135_length, closure_genSet_eq_top,
    certWords513_length, card_H513_eq, dvd1092_card_H513, card_H513_eq_1092_or_2184,
    order_w4_13, order_w3_13, order_w7_13, order_w13_13, order_w2_13⟩

end LPS3
