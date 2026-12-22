/-
# lps5.lean — LPS-5: ГЁРС LPS-витрин формально (короткие циклы, точный гёрс)

Продолжение `lps4.lean` (LPS-4) по плану `lps4_report.md` §6, пункт 1:
формальный гёрс LPS-графов Кэли X^{5,13} (N = 2184, d = 6) и X^{13,5} (N = 120, d = 14).

  §1  Прогулка ↦ слово (общая группа): ребро Кэли даёт множитель из S,
      S = S⁻¹ ⟹ слово вдоль прогулки, префиксы = вершины.
  §2  Цикл ⟹ инъективность вершин (support.dropLast.Nodup).
  §3  Ключевые мосты PGL(2,13)/PGL(2,5): key ↦ класс (обратно к LPS-3).
  §4  Чётность X^{5,13}: нечётные слова в генераторах ≠ 1 (det = 5 — не квадрат).
  §5  Ядерные проверки: нет 4- и 6-циклов у X^{5,13} (префиксные ключи, decide).
  §6  Исключение циклов: длины 3..7 у X^{5,13} и длины 3 у X^{13,5}.
  §7  Главный результат: 8 ≤ egirth(X^{5,13}), 4 ≤ egirth(X^{13,5}).
  §8  Свидетели: явные 4-цикл X^{13,5} и 8-цикл X^{5,13} ⟹ egirth = girth = 4/8.
  §9  Сводка `lps5_showcase`.

Сборка (cwd = ath/lean):  python3 m2_compile.py lps5.lean --olean --timeout 3600
БЕЗ sorry/axiom/admit/native_decide/unsafe.
-/

import Mathlib
import lps_pilot
import lps2
import lps3
import lps4

noncomputable section

open scoped MatrixGroups BigOperators
open Matrix
open LPSPilot
open LPS2
open LPS3
open LPS4

namespace LPS5

set_option maxRecDepth 1000000

set_option maxHeartbeats 8000000

set_option synthInstance.maxSize 4096

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

-- Классические DecidableEq для PGL (равенство классов не вычислимо).
noncomputable local instance instDecEqPGL213 : DecidableEq (PGL(2, ZMod 13)) :=
  Classical.decEq _

noncomputable local instance instDecEqPGL25 : DecidableEq (PGL(2, ZMod 5)) :=
  Classical.decEq _

/-- Граф Кэли X^{5,13}: 6 генераторов в PGL(2,13) (N = 2184, d = 6). -/
abbrev G513 : SimpleGraph (PGL(2, ZMod 13)) :=
  SimpleGraph.mulCayley (genSet : Set (PGL(2, ZMod 13)))

/-- Граф Кэли X^{13,5}: 14 генераторов в PGL(2,5) (N = 120, d = 14). -/
abbrev G135 : SimpleGraph (PGL(2, ZMod 5)) :=
  SimpleGraph.mulCayley (genSet135 : Set (PGL(2, ZMod 5)))

-- ============================================================
-- §1. ПРОГУЛКА ↦ СЛОВО (общая группа: S = S⁻¹, S = образ f)
-- ============================================================

/-- Шаг вдоль ребра Кэли даёт множитель из S (S замкнут по обращению). -/
theorem adj_inv_mul_mem {G : Type*} [Group G] (S : Finset G)
    (hS : ∀ x ∈ S, x⁻¹ ∈ S) {u v : G}
    (h : (SimpleGraph.mulCayley (S : Set G)).Adj u v) : u⁻¹ * v ∈ S := by
  rw [SimpleGraph.mulCayley_adj] at h
  rcases h with ⟨-, h | h⟩
  · exact h
  · have h' := hS _ h
    rwa [_root_.mul_inv_rev, _root_.inv_inv] at h'

/-- **СЛОВО ВДОЛЬ ПРОГУЛКИ:** если S = S⁻¹ и S — образ f, то по прогулке
`p : u → v` строится слово `w` из индексов, у которого частичное произведение
первых m букв равно `u⁻¹ * (вершина на m-м шаге)`. -/
theorem walk_to_word {G : Type*} [Group G] {ι : Type*} (f : ι → G) (S : Finset G)
    (hS : ∀ x ∈ S, x⁻¹ ∈ S) (hsurj : ∀ x ∈ S, ∃ i, f i = x) :
    ∀ {u v : G} (p : (SimpleGraph.mulCayley (S : Set G)).Walk u v),
      ∃ w : List ι, w.length = p.length ∧
        ∀ m ≤ p.length, ((w.take m).map f).prod = u⁻¹ * p.getVert m := by
  intro u v p
  induction p with
  | nil =>
    exact ⟨[], rfl, by
      intro m hm
      have hm0 : m = 0 := by simpa using hm
      subst m
      simp⟩
  | cons h p ih =>
    obtain ⟨w', hw'len, hw'⟩ := ih
    obtain ⟨i, hi⟩ := hsurj _ (adj_inv_mul_mem S hS h)
    refine ⟨i :: w', ?_, ?_⟩
    · simp [hw'len]
    · intro m hm
      cases m with
      | zero => simp
      | succ k =>
        have hk : k ≤ p.length := by
          have h1 : (p.cons h).length = p.length + 1 := rfl
          omega
        rw [List.take_succ_cons, List.map_cons, List.prod_cons, hi, hw' k hk,
          SimpleGraph.Walk.getVert_cons_succ]
        rw [_root_.mul_assoc, _root_.mul_inv_cancel_left]

-- ============================================================
-- §2. ЦИКЛ ⟹ ИНЪЕКТИВНОСТЬ ВЕРШИН
-- ============================================================

/-- У цикла вершины с номерами 1..length попарно различны
(следствие `support.tail.Nodup`, через `dropLast`). -/
theorem getVert_ne_of_isCycle {V : Type*} {G : SimpleGraph V} {v : V} {p : G.Walk v v}
    (hp : p.IsCycle) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ p.length) :
    p.getVert i ≠ p.getVert j := by
  intro he
  have hdrop := hp.nodup_dropLast_support
  have hdl : p.support.dropLast.length = p.length := by
    rw [List.length_dropLast, SimpleGraph.Walk.length_support]
    omega
  have hgi : p.getVert i = p.support.dropLast[i] := by
    rw [List.getElem_dropLast (h := by rw [hdl]; omega)]
    exact (p.support_getElem_eq_getVert (by rw [SimpleGraph.Walk.length_support]; omega)).symm
  rcases lt_or_eq_of_le hj with hj' | hj'
  · have hgj : p.getVert j = p.support.dropLast[j] := by
      rw [List.getElem_dropLast (h := by rw [hdl]; omega)]
      exact (p.support_getElem_eq_getVert
        (by rw [SimpleGraph.Walk.length_support]; omega)).symm
    have he' : p.support.dropLast[i] = p.support.dropLast[j] := by
      rw [← hgi, ← hgj, he]
    exact absurd ((hdrop.getElem_inj_iff (hi := by rw [hdl]; omega)
      (hj := by rw [hdl]; omega)).mp he') (by omega)
  · have hjv : p.getVert j = p.getVert 0 := by
      rw [hj', SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    have hg0 : p.getVert 0 = p.support.dropLast[0] := by
      rw [List.getElem_dropLast (h := by rw [hdl]; omega)]
      exact (p.support_getElem_eq_getVert
        (by rw [SimpleGraph.Walk.length_support]; omega)).symm
    have he' : p.support.dropLast[0] = p.support.dropLast[i] := by
      rw [← hg0, ← hgi, (he.trans hjv).symm]
    exact absurd ((hdrop.getElem_inj_iff (hi := by rw [hdl]; omega)
      (hj := by rw [hdl]; omega)).mp he') (by omega)

-- ============================================================
-- §3. КЛЮЧЕВЫЕ МОСТЫ PGL ↔ key (обратное направление к LPS-3)
-- ============================================================

/-- Нормальная форма представима ненулевым скаляром, умноженным на матрицу
(аналог `nf5_scale_exists` из LPS-3 для ZMod 13). -/
theorem nf13_scale_exists (M : Matrix (Fin 2) (Fin 2) (ZMod 13)) (hM : M.det ≠ 0) :
    ∃ c : ZMod 13, c ≠ 0 ∧ nf13 M = c • M := by
  by_cases h : M 0 0 ≠ 0
  · exact ⟨cinv13 (M 0 0), cinv13_ne_zero (M 0 0) h, nf13_of_ne h⟩
  · have h0 : M 0 0 = 0 := by simpa using h
    have h01 : M 0 1 ≠ 0 := by
      intro hz
      apply hM
      rw [Matrix.det_fin_two, h0, hz]
      ring
    exact ⟨cinv13 (M 0 1), cinv13_ne_zero (M 0 1) h01, nf13_of_eq h0⟩

/-- **МОСТ key ↦ КЛАСС (X^{5,13}):** равные ключи произведений слов ⟹ равные
классы PGL (обратное к `key13_eq_of_pgl_eq` из LPS-3). -/
theorem pgl13_eq_of_key13_eq {a b : List (Fin 6)}
    (h : key13 (wordMat13 a) = key13 (wordMat13 b)) : wordPGL13 a = wordPGL13 b := by
  have hnf : nf13 (wordMat13 a) = nf13 (wordMat13 b) := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [key13] using
        congrArg (fun t : ZMod 13 × ZMod 13 × ZMod 13 × ZMod 13 => t.1) h
    · simpa [key13] using
        congrArg (fun t : ZMod 13 × ZMod 13 × ZMod 13 × ZMod 13 => t.2.1) h
    · simpa [key13] using
        congrArg (fun t : ZMod 13 × ZMod 13 × ZMod 13 × ZMod 13 => t.2.2.1) h
    · simpa [key13] using
        congrArg (fun t : ZMod 13 × ZMod 13 × ZMod 13 × ZMod 13 => t.2.2.2) h
  obtain ⟨ca, hca, hna⟩ := nf13_scale_exists (wordMat13 a) (wordMat13_det_ne_zero a)
  obtain ⟨cb, hcb, hnb⟩ := nf13_scale_exists (wordMat13 b) (wordMat13_det_ne_zero b)
  have hscale : ca • wordMat13 a = cb • wordMat13 b := by rw [← hna, ← hnb, hnf]
  have hb : wordMat13 b = (cb⁻¹ * ca) • wordMat13 a := by
    rw [← _root_.smul_smul, hscale, inv_smul_smul₀ hcb]
  have hk0 : cb⁻¹ * ca ≠ 0 := _root_.mul_ne_zero (_root_.inv_ne_zero hcb) hca
  show (a.map genPGL).prod = (b.map genPGL).prod
  rw [← map_prod_genGL13_mk a, ← map_prod_genGL13_mk b, ProjGenLinGroup.mk_eq_mk_iff]
  refine ⟨Units.mk0 (cb⁻¹ * ca) hk0, ?_⟩
  apply Units.ext
  rw [Units.val_mul, map_prod_genGL13_val, coe_scalar_smul, map_prod_genGL13_val,
    Units.val_mk0]
  show wordMat13 a * ((cb⁻¹ * ca) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 13))) =
    wordMat13 b
  rw [hb, Matrix.mul_smul, Matrix.mul_one]

/-- **МОСТ key ↦ КЛАСС (X^{13,5}):** аналог для PGL(2,5). -/
theorem pgl135_eq_of_key5_eq {a b : List (Fin 14)}
    (h : key5 (wordMat5 a) = key5 (wordMat5 b)) : wordPGL135 a = wordPGL135 b := by
  have hnf : nf5 (wordMat5 a) = nf5 (wordMat5 b) := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [key5] using congrArg (fun t : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 => t.1) h
    · simpa [key5] using congrArg (fun t : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 => t.2.1) h
    · simpa [key5] using congrArg (fun t : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 => t.2.2.1) h
    · simpa [key5] using congrArg (fun t : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 => t.2.2.2) h
  obtain ⟨ca, hca, hna⟩ := nf5_scale_exists (M := wordMat5 a) (wordMat5_det_ne_zero a)
  obtain ⟨cb, hcb, hnb⟩ := nf5_scale_exists (M := wordMat5 b) (wordMat5_det_ne_zero b)
  have hscale : ca • wordMat5 a = cb • wordMat5 b := by rw [← hna, ← hnb, hnf]
  have hb : wordMat5 b = (cb⁻¹ * ca) • wordMat5 a := by
    rw [← _root_.smul_smul, hscale, inv_smul_smul₀ hcb]
  have hk0 : cb⁻¹ * ca ≠ 0 := _root_.mul_ne_zero (_root_.inv_ne_zero hcb) hca
  show (a.map genPGL135).prod = (b.map genPGL135).prod
  rw [← map_prod_genGL135_mk a, ← map_prod_genGL135_mk b, ProjGenLinGroup.mk_eq_mk_iff]
  refine ⟨Units.mk0 (cb⁻¹ * ca) hk0, ?_⟩
  apply Units.ext
  rw [Units.val_mul, map_prod_genGL135_val, coe_scalar_smul5, map_prod_genGL135_val,
    Units.val_mk0]
  show wordMat5 a * ((cb⁻¹ * ca) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))) = wordMat5 b
  rw [hb, Matrix.mul_smul, Matrix.mul_one]

/-- Ключи различны ⟹ классы различны (X^{5,13}). -/
theorem pgl13_ne_of_key13_ne {u v : List (Fin 6)}
    (h : key13 (wordMat13 u) ≠ key13 (wordMat13 v)) : wordPGL13 u ≠ wordPGL13 v :=
  fun hh => h (key13_eq_of_pgl_eq hh)

/-- Ключи различны ⟹ классы различны (X^{13,5}). -/
theorem pgl135_ne_of_key5_ne {u v : List (Fin 14)}
    (h : key5 (wordMat5 u) ≠ key5 (wordMat5 v)) : wordPGL135 u ≠ wordPGL135 v :=
  fun hh => h (key5_eq_of_pgl_eq hh)

-- ============================================================
-- §4. ЧЁТНОСТЬ X^{5,13}: НЕЧЁТНОЕ СЛОВО ≠ 1 (det = 5 — не квадрат)
-- ============================================================

/-- **Нет нечётных слов с произведением 1** (X^{5,13}): если `wordPGL13 w = 1`,
то матрица слова — скаляр, а её детерминант `5^|w|` не является квадратом
при нечётном |w| (5 и −5 — не квадраты по модулю 13). -/
theorem no_odd_word_eq_one_513 (w : List (Fin 6)) (hodd : Odd w.length) :
    wordPGL13 w ≠ 1 := by
  intro hcon
  have hsc : Scalar13 (wordMat13 w) := by
    have h1 := (pgl13_pow_eq_one_iff w 1).mp (by simpa using hcon)
    simpa using h1
  obtain ⟨c, hc⟩ := hsc
  have hsq : (5 : ZMod 13) ^ w.length = c ^ 2 := by
    have h1 : (wordMat13 w).det = 5 ^ w.length := wordMat13_det w
    have h2 : (wordMat13 w).det = c ^ 2 := by
      rw [hc, Matrix.det_smul]
      simp
    rw [← h1, h2]
  obtain ⟨k, hk⟩ := hodd
  rw [hk] at hsq
  have hpow : (5 : ZMod 13) ^ (2 * k + 1) = 5 * (-1) ^ k := by
    rw [pow_succ, pow_mul, show (5 : ZMod 13) ^ 2 = -1 by decide]
    ring
  rw [hpow] at hsq
  have h5 : ∀ x : ZMod 13, x ^ 2 ≠ (5 : ZMod 13) := by decide
  have h5' : ∀ x : ZMod 13, x ^ 2 ≠ -(5 : ZMod 13) := by decide
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [hm, Even.neg_one_pow (show Even (m + m) from ⟨m, rfl⟩), _root_.mul_one] at hsq
    exact h5 c hsq.symm
  · rw [hm, Odd.neg_one_pow (show Odd (2 * m + 1) from ⟨m, rfl⟩), mul_neg,
      _root_.mul_one] at hsq
    exact h5' c hsq.symm

-- ============================================================
-- §5. ЯДЕРНЫЕ ПРОВЕРКИ: НЕТ 4- И 6-ЦИКЛОВ У X^{5,13}
-- ============================================================

/-- Отображение индекса в генератор сюръективно на S (X^{5,13}). -/
theorem genSet_surj513 : ∀ x ∈ genSet, ∃ i : Fin 6, genPGL i = x := by
  intro x hx
  rw [genSet, Finset.mem_image] at hx
  obtain ⟨i, -, hi⟩ := hx
  exact ⟨i, hi⟩

/-- Отображение индекса в генератор сюръективно на S (X^{13,5}). -/
theorem genSet135_surj : ∀ x ∈ genSet135, ∃ i : Fin 14, genPGL135 i = x := by
  intro x hx
  rw [genSet135, Finset.mem_image] at hx
  obtain ⟨i, -, hi⟩ := hx
  exact ⟨i, hi⟩

/-- **ПРОВЕРКА ЯДРОМ (X^{5,13}):** у слова из 4 генераторов с тривиальным
ключом-произведением обязана совпасть пара префиксных ключей
(т.е. вершина цикла повторилась) — 4-цикла нет (перебор ядром). -/
theorem no4_513 (a b c d : Fin 6) :
    key13 (wordMat13 [a, b, c, d]) = key13 (wordMat13 ([] : List (Fin 6))) →
    (key13 (wordMat13 ([] : List (Fin 6))) = key13 (wordMat13 [a]) ∨
     key13 (wordMat13 ([] : List (Fin 6))) = key13 (wordMat13 [a, b]) ∨
     key13 (wordMat13 ([] : List (Fin 6))) = key13 (wordMat13 [a, b, c]) ∨
     key13 (wordMat13 [a]) = key13 (wordMat13 [a, b]) ∨
     key13 (wordMat13 [a]) = key13 (wordMat13 [a, b, c]) ∨
     key13 (wordMat13 [a, b]) = key13 (wordMat13 [a, b, c])) := by
  revert a b c d
  decide
/-- **ПРОВЕРКА ЯДРОМ (X^{5,13}):** у слова из 6 генераторов с тривиальным
ключом-произведением обязана совпасть пара префиксных ключей
(т.е. вершина цикла повторилась) — 6-цикла нет (перебор ядром). -/
theorem no6_513 (a b c d e f : Fin 6) :
    key13 (wordMat13 [a, b, c, d, e, f]) = key13 (wordMat13 ([] : List (Fin 6))) →
    (key13 (wordMat13 ([] : List (Fin 6))) = key13 (wordMat13 [a]) ∨
     key13 (wordMat13 ([] : List (Fin 6))) = key13 (wordMat13 [a, b]) ∨
     key13 (wordMat13 ([] : List (Fin 6))) = key13 (wordMat13 [a, b, c]) ∨
     key13 (wordMat13 ([] : List (Fin 6))) = key13 (wordMat13 [a, b, c, d]) ∨
     key13 (wordMat13 ([] : List (Fin 6))) = key13 (wordMat13 [a, b, c, d, e]) ∨
     key13 (wordMat13 [a]) = key13 (wordMat13 [a, b]) ∨
     key13 (wordMat13 [a]) = key13 (wordMat13 [a, b, c]) ∨
     key13 (wordMat13 [a]) = key13 (wordMat13 [a, b, c, d]) ∨
     key13 (wordMat13 [a]) = key13 (wordMat13 [a, b, c, d, e]) ∨
     key13 (wordMat13 [a, b]) = key13 (wordMat13 [a, b, c]) ∨
     key13 (wordMat13 [a, b]) = key13 (wordMat13 [a, b, c, d]) ∨
     key13 (wordMat13 [a, b]) = key13 (wordMat13 [a, b, c, d, e]) ∨
     key13 (wordMat13 [a, b, c]) = key13 (wordMat13 [a, b, c, d]) ∨
     key13 (wordMat13 [a, b, c]) = key13 (wordMat13 [a, b, c, d, e]) ∨
     key13 (wordMat13 [a, b, c, d]) = key13 (wordMat13 [a, b, c, d, e])) := by
  revert a b c d e f
  decide

/-- Разбор списка длины 3 на буквы. -/
theorem list_eq_three {α : Type*} {w : List α} (h : w.length = 3) :
    ∃ a b c, w = [a, b, c] := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · simp only [List.length_nil] at h; omega
  · simp only [List.length_cons, List.length_nil] at h; omega
  · simp only [List.length_cons, List.length_nil] at h; omega
  · exact ⟨a, b, c, rfl⟩
  · simp only [List.length_cons] at h; omega

/-- Разбор списка длины 4 на буквы. -/
theorem list_eq_four {α : Type*} {w : List α} (h : w.length = 4) :
    ∃ a b c d, w = [a, b, c, d] := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩
  · simp only [List.length_nil] at h; omega
  · simp only [List.length_cons, List.length_nil] at h; omega
  · simp only [List.length_cons, List.length_nil] at h; omega
  · simp only [List.length_cons, List.length_nil] at h; omega
  · exact ⟨a, b, c, d, rfl⟩
  · simp only [List.length_cons] at h; omega

/-- Разбор списка длины 6 на буквы. -/
theorem list_eq_six {α : Type*} {w : List α} (h : w.length = 6) :
    ∃ a b c d e f, w = [a, b, c, d, e, f] := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, t⟩⟩⟩⟩⟩⟩⟩
  · simp only [List.length_nil] at h; omega
  · simp only [List.length_cons, List.length_nil] at h; omega
  · simp only [List.length_cons, List.length_nil] at h; omega
  · simp only [List.length_cons, List.length_nil] at h; omega
  · simp only [List.length_cons, List.length_nil] at h; omega
  · simp only [List.length_cons, List.length_nil] at h; omega
  · exact ⟨a, b, c, d, e, f, rfl⟩
  · simp only [List.length_cons] at h; omega

-- ============================================================
-- §6. ИСКЛЮЧЕНИЕ КОРОТКИХ ЦИКЛОВ
-- ============================================================

/-- **Слово вдоль замкнутой прогулки X^{5,13}:** цикл длины n даёт слово из n
генераторов с произведением 1. -/
theorem cycle_word_513 {v : PGL(2, ZMod 13)} {p : G513.Walk v v} :
    ∃ w : List (Fin 6), w.length = p.length ∧ wordPGL13 w = 1 := by
  obtain ⟨w, hwlen, hw⟩ := walk_to_word genPGL genSet genSet_inv_mem genSet_surj513 p
  refine ⟨w, hwlen, ?_⟩
  have h1 := hw w.length (by omega)
  rw [List.take_length, hwlen, SimpleGraph.Walk.getVert_length] at h1
  simpa [wordPGL13] using h1

/-- То же для X^{13,5}. -/
theorem cycle_word_135 {v : PGL(2, ZMod 5)} {p : G135.Walk v v} :
    ∃ w : List (Fin 14), w.length = p.length ∧ wordPGL135 w = 1 := by
  obtain ⟨w, hwlen, hw⟩ := walk_to_word genPGL135 genSet135 genSet135_inv_mem
    genSet135_surj p
  refine ⟨w, hwlen, ?_⟩
  have h1 := hw w.length (by omega)
  rw [List.take_length, hwlen, SimpleGraph.Walk.getVert_length] at h1
  simpa [wordPGL135] using h1

/-- **Нет циклов нечётной длины у X^{5,13}** (детерминант генератора 5 —
не квадрат по модулю 13). -/
theorem no_odd_cycle_513 {v : PGL(2, ZMod 13)} {p : G513.Walk v v} (hp : p.IsCycle)
    (hodd : Odd p.length) : False := by
  obtain ⟨w, hwlen, hprod⟩ := cycle_word_513 (p := p)
  have hodd' : Odd w.length := by rw [hwlen]; exact hodd
  exact (no_odd_word_eq_one_513 w hodd') hprod

/-- **Нет циклов длины 3 у X^{5,13}** (произведение трёх генераторов ≠ 1, LPS-4). -/
theorem no3_cycle_513 {v : PGL(2, ZMod 13)} {p : G513.Walk v v} (hp : p.IsCycle)
    (h3 : p.length = 3) : False := by
  obtain ⟨w, hwlen, hprod⟩ := cycle_word_513 (p := p)
  have hw3 : w.length = 3 := by rw [hwlen, h3]
  obtain ⟨a, b, c, rfl⟩ := list_eq_three hw3
  exact (no_word3_eq_one_513 a b c) hprod

/-- **Нет циклов длины 3 у X^{13,5}** (нет замкнутых слов длины 3, LPS-4). -/
theorem no3_cycle_135 {v : PGL(2, ZMod 5)} {p : G135.Walk v v} (hp : p.IsCycle)
    (h3 : p.length = 3) : False := by
  obtain ⟨w, hwlen, hprod⟩ := cycle_word_135 (p := p)
  have hw3 : w.length = 3 := by rw [hwlen, h3]
  obtain ⟨a, b, c, rfl⟩ := list_eq_three hw3
  exact (no_word3_eq_one_135 a b c) hprod

/-- **НЕТ 4-ЦИКЛОВ X^{5,13}**: цикл длины 4 дал бы слово из 4 генераторов;
ядерная проверка `no4_513` показывает, что у такого слова с тривиальным
ключом-произведением совпадает пара префиксных ключей, т.е. вершины цикла
совпадают, — противоречие с инъективностью вершин. -/
theorem no4_cycle_513 {v : PGL(2, ZMod 13)} {p : G513.Walk v v} (hp : p.IsCycle)
    (h4 : p.length = 4) : False := by
  obtain ⟨w, hwlen, hw⟩ := walk_to_word genPGL genSet genSet_inv_mem genSet_surj513 p
  have hprod : wordPGL13 w = 1 := by
    have h1 := hw w.length (by omega)
    rw [List.take_length, hwlen, SimpleGraph.Walk.getVert_length] at h1
    simpa [wordPGL13] using h1
  have hw4 : w.length = 4 := by rw [hwlen, h4]
  obtain ⟨a, b, c, d, rfl⟩ := list_eq_four hw4
  have hkey : key13 (wordMat13 [a, b, c, d]) = key13 (wordMat13 ([] : List (Fin 6))) :=
    key13_eq_of_pgl_eq (by simpa [wordPGL13] using hprod)
  have hchk := no4_513 a b c d hkey
  have hP : ∀ m ≤ 4, wordPGL13 ([a, b, c, d].take m) = v⁻¹ * p.getVert m := by
    intro m hm
    have h1 := hw m (by omega)
    simpa [wordPGL13] using h1
  have hpair : ∀ {i j : ℕ}, i ≤ 4 → j ≤ 4 →
      wordPGL13 ([a, b, c, d].take i) = wordPGL13 ([a, b, c, d].take j) →
      p.getVert i = p.getVert j := by
    intro i j hi hj hij
    have e1 := hP i hi
    have e2 := hP j hj
    rw [hij] at e1
    exact _root_.mul_left_cancel (e1.symm.trans e2)
  have h4' : p.getVert 4 = v := by
    rw [← h4]
    exact SimpleGraph.Walk.getVert_length p
  have hkill : ∀ (i j : ℕ), 1 ≤ i → i < j → j ≤ p.length →
      wordPGL13 ([a, b, c, d].take i) = wordPGL13 ([a, b, c, d].take j) → False :=
    fun i j hi hij hj h =>
      (getVert_ne_of_isCycle hp hi hij hj) (hpair (by omega) (by omega) h)
  have hkill0 : ∀ (j : ℕ), 1 ≤ j → j < 4 →
      wordPGL13 ([a, b, c, d].take 0) = wordPGL13 ([a, b, c, d].take j) → False := by
    intro j hj1 hj4 h
    have hx : p.getVert 0 = p.getVert j := hpair (by omega) (by omega) h
    have hx' : p.getVert j = p.getVert 4 := by
      rw [← hx, SimpleGraph.Walk.getVert_zero, h4']
    exact (getVert_ne_of_isCycle hp hj1 hj4 (by omega)) hx'
  rcases hchk with h | h | h | h | h | h
  · exact hkill0 1 (by norm_num) (by norm_num) (by simpa using pgl13_eq_of_key13_eq h)
  · exact hkill0 2 (by norm_num) (by norm_num) (by simpa using pgl13_eq_of_key13_eq h)
  · exact hkill0 3 (by norm_num) (by norm_num) (by simpa using pgl13_eq_of_key13_eq h)
  · exact hkill 1 2 (by norm_num) (by norm_num) (by omega) (by simpa using pgl13_eq_of_key13_eq h)
  · exact hkill 1 3 (by norm_num) (by norm_num) (by omega) (by simpa using pgl13_eq_of_key13_eq h)
  · exact hkill 2 3 (by norm_num) (by norm_num) (by omega) (by simpa using pgl13_eq_of_key13_eq h)

/-- **НЕТ 6-ЦИКЛОВ X^{5,13}** (та же схема; проверка `no6_513` — 15 ветвей). -/
theorem no6_cycle_513 {v : PGL(2, ZMod 13)} {p : G513.Walk v v} (hp : p.IsCycle)
    (h6 : p.length = 6) : False := by
  obtain ⟨w, hwlen, hw⟩ := walk_to_word genPGL genSet genSet_inv_mem genSet_surj513 p
  have hprod : wordPGL13 w = 1 := by
    have h1 := hw w.length (by omega)
    rw [List.take_length, hwlen, SimpleGraph.Walk.getVert_length] at h1
    simpa [wordPGL13] using h1
  have hw6 : w.length = 6 := by rw [hwlen, h6]
  obtain ⟨a, b, c, d, e, f, rfl⟩ := list_eq_six hw6
  have hkey : key13 (wordMat13 [a, b, c, d, e, f]) =
      key13 (wordMat13 ([] : List (Fin 6))) :=
    key13_eq_of_pgl_eq (by simpa [wordPGL13] using hprod)
  have hchk := no6_513 a b c d e f hkey
  have hP : ∀ m ≤ 6, wordPGL13 ([a, b, c, d, e, f].take m) = v⁻¹ * p.getVert m := by
    intro m hm
    have h1 := hw m (by omega)
    simpa [wordPGL13] using h1
  have hpair : ∀ {i j : ℕ}, i ≤ 6 → j ≤ 6 →
      wordPGL13 ([a, b, c, d, e, f].take i) = wordPGL13 ([a, b, c, d, e, f].take j) →
      p.getVert i = p.getVert j := by
    intro i j hi hj hij
    have e1 := hP i hi
    have e2 := hP j hj
    rw [hij] at e1
    exact _root_.mul_left_cancel (e1.symm.trans e2)
  have h6' : p.getVert 6 = v := by
    rw [← h6]
    exact SimpleGraph.Walk.getVert_length p
  have hkill : ∀ (i j : ℕ), 1 ≤ i → i < j → j ≤ p.length →
      wordPGL13 ([a, b, c, d, e, f].take i) = wordPGL13 ([a, b, c, d, e, f].take j) →
      False :=
    fun i j hi hij hj h =>
      (getVert_ne_of_isCycle hp hi hij hj) (hpair (by omega) (by omega) h)
  have hkill0 : ∀ (j : ℕ), 1 ≤ j → j < 6 →
      wordPGL13 ([a, b, c, d, e, f].take 0) =
        wordPGL13 ([a, b, c, d, e, f].take j) → False := by
    intro j hj1 hj6 h
    have hx : p.getVert 0 = p.getVert j := hpair (by omega) (by omega) h
    have hx' : p.getVert j = p.getVert 6 := by
      rw [← hx, SimpleGraph.Walk.getVert_zero, h6']
    exact (getVert_ne_of_isCycle hp hj1 hj6 (by omega)) hx'
  rcases hchk with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact hkill0 1 (by norm_num) (by norm_num) (by simpa using pgl13_eq_of_key13_eq h)
  · exact hkill0 2 (by norm_num) (by norm_num) (by simpa using pgl13_eq_of_key13_eq h)
  · exact hkill0 3 (by norm_num) (by norm_num) (by simpa using pgl13_eq_of_key13_eq h)
  · exact hkill0 4 (by norm_num) (by norm_num) (by simpa using pgl13_eq_of_key13_eq h)
  · exact hkill0 5 (by norm_num) (by norm_num) (by simpa using pgl13_eq_of_key13_eq h)
  · exact hkill 1 2 (by norm_num) (by norm_num) (by omega) (by simpa using pgl13_eq_of_key13_eq h)
  · exact hkill 1 3 (by norm_num) (by norm_num) (by omega) (by simpa using pgl13_eq_of_key13_eq h)
  · exact hkill 1 4 (by norm_num) (by norm_num) (by omega) (by simpa using pgl13_eq_of_key13_eq h)
  · exact hkill 1 5 (by norm_num) (by norm_num) (by omega) (by simpa using pgl13_eq_of_key13_eq h)
  · exact hkill 2 3 (by norm_num) (by norm_num) (by omega) (by simpa using pgl13_eq_of_key13_eq h)
  · exact hkill 2 4 (by norm_num) (by norm_num) (by omega) (by simpa using pgl13_eq_of_key13_eq h)
  · exact hkill 2 5 (by norm_num) (by norm_num) (by omega) (by simpa using pgl13_eq_of_key13_eq h)
  · exact hkill 3 4 (by norm_num) (by norm_num) (by omega) (by simpa using pgl13_eq_of_key13_eq h)
  · exact hkill 3 5 (by norm_num) (by norm_num) (by omega) (by simpa using pgl13_eq_of_key13_eq h)
  · exact hkill 4 5 (by norm_num) (by norm_num) (by omega) (by simpa using pgl13_eq_of_key13_eq h)

-- ============================================================
-- §7. ГЛАВНЫЕ ГРАНИЦЫ ГЁРСА (в форме egirth)
-- ============================================================

/-- **Гёрс X^{5,13} ≥ 8:** у цикла длины < 8 нет шансов — длины 3,4,5,6,7
исключены (нечётные 3,5,7 — чётностью; 4 и 6 — ядерными проверками). -/
theorem eight_le_of_isCycle_513 {v : PGL(2, ZMod 13)} {p : G513.Walk v v}
    (hp : p.IsCycle) : 8 ≤ p.length := by
  have h3 : 3 ≤ p.length := hp.isCircuit.three_le_length
  have hcases : p.length = 3 ∨ p.length = 4 ∨ p.length = 5 ∨
      p.length = 6 ∨ p.length = 7 ∨ 8 ≤ p.length := by omega
  rcases hcases with h | h | h | h | h | h
  · exact (no3_cycle_513 hp h).elim
  · exact (no4_cycle_513 hp h).elim
  · exact (no_odd_cycle_513 hp (by rw [h]; norm_num)).elim
  · exact (no6_cycle_513 hp h).elim
  · exact (no_odd_cycle_513 hp (by rw [h]; norm_num)).elim
  · exact h

/-- **Гёрс X^{13,5} ≥ 4:** цикл короче 4 — только треугольник, а их нет
(длина цикла всегда ≥ 3). -/
theorem four_le_of_isCycle_135 {v : PGL(2, ZMod 5)} {p : G135.Walk v v}
    (hp : p.IsCycle) : 4 ≤ p.length := by
  have h3 : 3 ≤ p.length := hp.isCircuit.three_le_length
  have hcases : p.length = 3 ∨ 4 ≤ p.length := by omega
  rcases hcases with h | h
  · exact (no3_cycle_135 hp h).elim
  · exact h

/-- **8 ≤ egirth X^{5,13}** (гёрс ≥ 8 в форме расширенного гёрса). -/
theorem eight_le_egirth_513 : (8 : ℕ∞) ≤ G513.egirth := by
  rw [SimpleGraph.le_egirth]
  intro a w hw
  exact_mod_cast eight_le_of_isCycle_513 hw

/-- **4 ≤ egirth X^{13,5}** (гёрс ≥ 4). -/
theorem four_le_egirth_135 : (4 : ℕ∞) ≤ G135.egirth := by
  rw [SimpleGraph.le_egirth]
  intro a w hw
  exact_mod_cast four_le_of_isCycle_135 hw

-- ============================================================
-- §8. СВИДЕТЕЛИ: 4-цикл X^{13,5} и 8-цикл X^{5,13} (гёрс сверху)
-- ============================================================

/-- Слово 4-цикла X^{13,5} (численно: (0,0,8,12)). -/
abbrev W135 : List (Fin 14) := [0, 0, 8, 12]

/-- Шаг вдоль слова в X^{5,13}: из `wordPGL13 u` в `wordPGL13 (u ++ [i])`. -/
theorem adj513_append (u : List (Fin 6)) (i : Fin 6) :
    G513.Adj (wordPGL13 u) (wordPGL13 (u ++ [i])) := by
  have h1 : wordPGL13 (u ++ [i]) = wordPGL13 u * genPGL i := by
    simp [wordPGL13, List.map_append, List.prod_append]
  rw [h1]
  exact mulCayley_adj_mul_mem genSet one_not_mem_genSet (genPGL_mem_genSet i) (wordPGL13 u)

/-- Шаг вдоль слова в X^{13,5}. -/
theorem adj135_append (u : List (Fin 14)) (i : Fin 14) :
    G135.Adj (wordPGL135 u) (wordPGL135 (u ++ [i])) := by
  have h1 : wordPGL135 (u ++ [i]) = wordPGL135 u * genPGL135 i := by
    simp [wordPGL135, List.map_append, List.prod_append]
  rw [h1]
  exact mulCayley_adj_mul_mem genSet135 one_not_mem_genSet135 (genPGL135_mem_genSet135 i)
    (wordPGL135 u)

/-- Замыкание 4-цикла X^{13,5}: класс произведения всех четырёх генераторов
совпадает с классом пустого слова. -/
theorem W135_close :
    wordPGL135 ((((W135.take 0 ++ [0]) ++ [0]) ++ [8]) ++ [12]) =
      wordPGL135 (W135.take 0) :=
  pgl135_eq_of_key5_eq (by decide)

/-- **ЯВНЫЙ 4-ЦИКЛ X^{13,5}** (1 → g₀ → g₀g₀ → g₀g₀g₈ → 1). -/
theorem isCycle_cycle4_135 :
    (SimpleGraph.Walk.cons (adj135_append (W135.take 0) 0)
      (SimpleGraph.Walk.cons (adj135_append (W135.take 0 ++ [0]) 0)
        (SimpleGraph.Walk.cons (adj135_append ((W135.take 0 ++ [0]) ++ [0]) 8)
          (SimpleGraph.Walk.cons
            (W135_close ▸ adj135_append (((W135.take 0 ++ [0]) ++ [0]) ++ [8]) 12)
            SimpleGraph.Walk.nil)))).IsCycle := by
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
    have hkeys : ([W135.take 0 ++ [0], (W135.take 0 ++ [0]) ++ [0],
        ((W135.take 0 ++ [0]) ++ [0]) ++ [8], W135.take 0].map
        (fun w => key5 (wordMat5 w))).Nodup := by decide
    have h2 := nodup_words_of_keys135 hkeys
    simpa using h2
  · intro hmem
    have e1 : s(wordPGL135 (W135.take 0), wordPGL135 (W135.take 0 ++ [0])) ≠
        s(wordPGL135 (W135.take 0 ++ [0]),
          wordPGL135 ((W135.take 0 ++ [0]) ++ [0])) := by
      intro hh
      rcases Sym2.eq_iff.mp hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact pgl135_ne_of_key5_ne (u := W135.take 0) (v := W135.take 0 ++ [0])
          (by decide) h1
      · exact pgl135_ne_of_key5_ne (u := W135.take 0)
          (v := (W135.take 0 ++ [0]) ++ [0]) (by decide) h1
    have e2 : s(wordPGL135 (W135.take 0), wordPGL135 (W135.take 0 ++ [0])) ≠
        s(wordPGL135 ((W135.take 0 ++ [0]) ++ [0]),
          wordPGL135 (((W135.take 0 ++ [0]) ++ [0]) ++ [8])) := by
      intro hh
      rcases Sym2.eq_iff.mp hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact pgl135_ne_of_key5_ne (u := W135.take 0)
          (v := (W135.take 0 ++ [0]) ++ [0]) (by decide) h1
      · exact pgl135_ne_of_key5_ne (u := W135.take 0)
          (v := ((W135.take 0 ++ [0]) ++ [0]) ++ [8]) (by decide) h1
    have e3 : s(wordPGL135 (W135.take 0), wordPGL135 (W135.take 0 ++ [0])) ≠
        s(wordPGL135 (((W135.take 0 ++ [0]) ++ [0]) ++ [8]),
          wordPGL135 (W135.take 0)) := by
      intro hh
      rcases Sym2.eq_iff.mp hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact pgl135_ne_of_key5_ne (u := W135.take 0)
          (v := ((W135.take 0 ++ [0]) ++ [0]) ++ [8]) (by decide) h1
      · exact pgl135_ne_of_key5_ne (u := W135.take 0 ++ [0])
          (v := ((W135.take 0 ++ [0]) ++ [0]) ++ [8]) (by decide) h2
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.mem_nil_iff, or_false] at hmem
    rcases hmem with h | h | h
    · exact e1 h
    · exact e2 h
    · exact e3 h

/-- Слово 8-цикла X^{5,13} (численно: (0,0,0,2,1,1,1,4)). -/
abbrev W513 : List (Fin 6) := [0, 0, 0, 2, 1, 1, 1, 4]

/-- Замыкание 8-цикла X^{5,13}. -/
theorem W513_close :
    wordPGL13 ((((((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [1]) ++ [1]) ++ [1])
        ++ [4]) = wordPGL13 (W513.take 0) :=
  pgl13_eq_of_key13_eq (by decide)

/-- **ЯВНЫЙ 8-ЦИКЛ X^{5,13}**: слово (0,0,0,2,1,1,1,4). -/
theorem isCycle_cycle8_513 :
    (SimpleGraph.Walk.cons (adj513_append (W513.take 0) 0)
      (SimpleGraph.Walk.cons (adj513_append (W513.take 0 ++ [0]) 0)
        (SimpleGraph.Walk.cons (adj513_append ((W513.take 0 ++ [0]) ++ [0]) 0)
          (SimpleGraph.Walk.cons (adj513_append (((W513.take 0 ++ [0]) ++ [0]) ++ [0]) 2)
            (SimpleGraph.Walk.cons
              (adj513_append ((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) 1)
              (SimpleGraph.Walk.cons
                (adj513_append (((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [1]) 1)
                (SimpleGraph.Walk.cons
                  (adj513_append ((((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [1])
                    ++ [1]) 1)
                  (SimpleGraph.Walk.cons
                    (W513_close ▸ adj513_append (((((((W513.take 0 ++ [0]) ++ [0]) ++ [0])
                      ++ [2]) ++ [1]) ++ [1]) ++ [1]) 4)
                    SimpleGraph.Walk.nil)))))))).IsCycle := by
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
    have hkeys : ([W513.take 0 ++ [0], (W513.take 0 ++ [0]) ++ [0],
        ((W513.take 0 ++ [0]) ++ [0]) ++ [0], (((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2],
        ((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [1],
        (((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [1]) ++ [1],
        ((((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [1]) ++ [1]) ++ [1],
        W513.take 0].map (fun w => key13 (wordMat13 w))).Nodup := by decide
    have h2 := nodup_words_of_keys513 hkeys
    simpa using h2
  · intro hmem
    have e1 : s(wordPGL13 (W513.take 0), wordPGL13 (W513.take 0 ++ [0])) ≠ s(wordPGL13 (W513.take 0 ++ [0]), wordPGL13 ((W513.take 0 ++ [0]) ++ [0])) := by
      intro hh
      rcases Sym2.eq_iff.mp hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact pgl13_ne_of_key13_ne (u := W513.take 0) (v := W513.take 0 ++ [0]) (by decide) h1
      · exact pgl13_ne_of_key13_ne (u := W513.take 0) (v := (W513.take 0 ++ [0]) ++ [0]) (by decide) h1
    have e2 : s(wordPGL13 (W513.take 0), wordPGL13 (W513.take 0 ++ [0])) ≠ s(wordPGL13 ((W513.take 0 ++ [0]) ++ [0]), wordPGL13 (((W513.take 0 ++ [0]) ++ [0]) ++ [0])) := by
      intro hh
      rcases Sym2.eq_iff.mp hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact pgl13_ne_of_key13_ne (u := W513.take 0) (v := (W513.take 0 ++ [0]) ++ [0]) (by decide) h1
      · exact pgl13_ne_of_key13_ne (u := W513.take 0) (v := ((W513.take 0 ++ [0]) ++ [0]) ++ [0]) (by decide) h1
    have e3 : s(wordPGL13 (W513.take 0), wordPGL13 (W513.take 0 ++ [0])) ≠ s(wordPGL13 (((W513.take 0 ++ [0]) ++ [0]) ++ [0]), wordPGL13 ((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2])) := by
      intro hh
      rcases Sym2.eq_iff.mp hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact pgl13_ne_of_key13_ne (u := W513.take 0) (v := ((W513.take 0 ++ [0]) ++ [0]) ++ [0]) (by decide) h1
      · exact pgl13_ne_of_key13_ne (u := W513.take 0) (v := (((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) (by decide) h1
    have e4 : s(wordPGL13 (W513.take 0), wordPGL13 (W513.take 0 ++ [0])) ≠ s(wordPGL13 ((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]), wordPGL13 (((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [1])) := by
      intro hh
      rcases Sym2.eq_iff.mp hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact pgl13_ne_of_key13_ne (u := W513.take 0) (v := (((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) (by decide) h1
      · exact pgl13_ne_of_key13_ne (u := W513.take 0) (v := ((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [1]) (by decide) h1
    have e5 : s(wordPGL13 (W513.take 0), wordPGL13 (W513.take 0 ++ [0])) ≠ s(wordPGL13 (((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [1]), wordPGL13 ((((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [1]) ++ [1])) := by
      intro hh
      rcases Sym2.eq_iff.mp hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact pgl13_ne_of_key13_ne (u := W513.take 0) (v := ((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [1]) (by decide) h1
      · exact pgl13_ne_of_key13_ne (u := W513.take 0) (v := (((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [1]) ++ [1]) (by decide) h1
    have e6 : s(wordPGL13 (W513.take 0), wordPGL13 (W513.take 0 ++ [0])) ≠ s(wordPGL13 ((((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [1]) ++ [1]), wordPGL13 (((((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [1]) ++ [1]) ++ [1])) := by
      intro hh
      rcases Sym2.eq_iff.mp hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact pgl13_ne_of_key13_ne (u := W513.take 0) (v := (((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [1]) ++ [1]) (by decide) h1
      · exact pgl13_ne_of_key13_ne (u := W513.take 0) (v := ((((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [1]) ++ [1]) ++ [1]) (by decide) h1
    have e7 : s(wordPGL13 (W513.take 0), wordPGL13 (W513.take 0 ++ [0])) ≠ s(wordPGL13 (((((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [1]) ++ [1]) ++ [1]), wordPGL13 (W513.take 0)) := by
      intro hh
      rcases Sym2.eq_iff.mp hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact pgl13_ne_of_key13_ne (u := W513.take 0) (v := ((((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [1]) ++ [1]) ++ [1]) (by decide) h1
      · exact pgl13_ne_of_key13_ne (u := W513.take 0 ++ [0])
          (v := ((((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [1]) ++ [1]) ++ [1])
          (by decide) h2
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.mem_nil_iff, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h
    · exact e1 h
    · exact e2 h
    · exact e3 h
    · exact e4 h
    · exact e5 h
    · exact e6 h
    · exact e7 h

/-- **egirth X^{13,5} = 4** (нижняя граница §7 + явный 4-цикл). -/
theorem egirth_135_eq : G135.egirth = 4 :=
  le_antisymm (SimpleGraph.Walk.IsCycle.egirth_le_length isCycle_cycle4_135)
    four_le_egirth_135

/-- **girth X^{13,5} = 4** — гёрс витрины X^{13,5} формально. -/
theorem girth_135_eq : G135.girth = 4 := by
  rw [SimpleGraph.girth, egirth_135_eq]
  rfl

/-- **egirth X^{5,13} = 8** (нижняя граница §7 + явный 8-цикл). -/
theorem egirth_513_eq : G513.egirth = 8 :=
  le_antisymm (SimpleGraph.Walk.IsCycle.egirth_le_length isCycle_cycle8_513)
    eight_le_egirth_513

/-- **girth X^{5,13} = 8** — гёрс витрины X^{5,13} формально. -/
theorem girth_513_eq : G513.girth = 8 := by
  rw [SimpleGraph.girth, egirth_513_eq]
  rfl

-- ============================================================
-- §9. СВОДКА LPS-5
-- ============================================================

/-- **ИТОГ LPS-5:** у X^{5,13} нет циклов длин 3,4,5,6,7 (нечётные — чётностью,
4 и 6 — ядерными проверками) ⟹ гёрс ≥ 8, и есть явный 8-цикл ⟹ girth = 8;
у X^{13,5} нет треугольников ⟹ гёрс ≥ 4, и есть явный 4-цикл ⟹ girth = 4. -/
theorem lps5_showcase :
    G513.egirth = 8 ∧ G135.egirth = 4 ∧ G513.girth = 8 ∧ G135.girth = 4 ∧
      (∀ {v : PGL(2, ZMod 13)} (p : G513.Walk v v), p.IsCycle → 8 ≤ p.length) ∧
      (∀ {v : PGL(2, ZMod 5)} (p : G135.Walk v v), p.IsCycle → 4 ≤ p.length) ∧
      (∀ {v : PGL(2, ZMod 13)} (p : G513.Walk v v), p.IsCycle → ¬ Odd p.length) ∧
      (∀ {v : PGL(2, ZMod 13)} (p : G513.Walk v v), p.IsCycle → p.length ≠ 4) ∧
      (∀ {v : PGL(2, ZMod 13)} (p : G513.Walk v v), p.IsCycle → p.length ≠ 6) ∧
      (∀ {v : PGL(2, ZMod 5)} (p : G135.Walk v v), p.IsCycle → p.length ≠ 3) :=
  ⟨egirth_513_eq, egirth_135_eq, girth_513_eq, girth_135_eq,
    fun {v} (p : G513.Walk v v) hp => eight_le_of_isCycle_513 hp,
    fun {v} (p : G135.Walk v v) hp => four_le_of_isCycle_135 hp,
    fun {v} (p : G513.Walk v v) hp ho => no_odd_cycle_513 hp ho,
    fun {v} (p : G513.Walk v v) hp h4 => no4_cycle_513 hp h4,
    fun {v} (p : G513.Walk v v) hp h6 => no6_cycle_513 hp h6,
    fun {v} (p : G135.Walk v v) hp h3 => no3_cycle_135 hp h3⟩

end LPS5
