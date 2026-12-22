/-
# lps6.lean — LPS-6: ТОЧНЫЕ ДИАМЕТРЫ LPS-витрин формально + клик-фри

Продолжение `lps5.lean` (LPS-5) по плану `lps5_report.md` §6, пункт 2:
закрыть остаток графового слоя витрин X^{5,13} (N = 2184, d = 6) и X^{13,5}
(N = 120, d = 14) — **точные диаметры** (нижние границы, которых не было
в LPS-4) и **отсутствие клик** (`CliqueFree 3`, то есть кликовое число = 2).

  §1  Свидетели: слово длины 7 у X^{5,13} и слово длины 3 у X^{13,5},
      стоящие на точном расстоянии от 1; ключи-инварианты (1,12,3,3) и (1,4,3,4).
  §2  Разбор коротких списков (длины 1/2/5) — служебные леммы.
  §3  ЧЁТНОСТЬ, поднятая с 1 на произвольную вершину: у X^{5,13} все слова
      с произведением v₇ имеют НЕЧЁТНУЮ длину (обратный ход по `invIdx`
      + детерминантный барьер LPS-5 `no_odd_word_eq_one_513`).
  §4  Ядерные проверки: нет слов длин 1/3/5 (X^{5,13}) и 0/1/2 (X^{13,5})
      с ключом свидетеля — `decide` (перебор 6+216+7776 и 1+14+196 слов).
  §5  Нет коротких слов вообще: `dist ≤ 6 ⟹ ≠ v₇` и `dist ≤ 2 ⟹ ≠ v₃`.
  §6  ТОЧНЫЕ РАССТОЯНИЯ: `dist 1 v₇ = 7`, `dist 1 v₃ = 3`
      (нижние границы §5 + верхние LPS-4).
  §7  ТОЧНЫЕ ДИАМЕТРЫ: `diam = 7/3`, `ediam = 7/3`, эксцентриситеты 1: 7/3.
  §8  КЛИК-ФРИ: `CliqueFree 3` у обоих графов (через 3-циклы LPS-5),
      `CliqueFree n` при n ≥ 3, и `¬ CliqueFree 2` (кликовое число = 2).
  §9  Сводка `lps6_showcase` (+ напоминание гёрса LPS-5).

Сборка (cwd = ath/lean):  python3 m2_compile.py lps6.lean --olean --timeout 3600
БЕЗ sorry/axiom/admit/native_decide/unsafe.
-/

import Mathlib
import lps_pilot
import lps2
import lps3
import lps4
import lps5

noncomputable section

open scoped MatrixGroups BigOperators
open Matrix
open LPSPilot
open LPS2
open LPS3
open LPS4
open LPS5

namespace LPS6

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

/-- Граф Кэли X^{5,13}: 6 генераторов в PGL(2,13) (N = 2184). -/
abbrev G513 : SimpleGraph (PGL(2, ZMod 13)) :=
  SimpleGraph.mulCayley (genSet : Set (PGL(2, ZMod 13)))

/-- Граф Кэли X^{13,5}: 14 генераторов в PGL(2,5) (N = 120). -/
abbrev G135 : SimpleGraph (PGL(2, ZMod 5)) :=
  SimpleGraph.mulCayley (genSet135 : Set (PGL(2, ZMod 5)))

-- ============================================================
-- §1. СВИДЕТЕЛИ ТОЧНЫХ РАССТОЯНИЙ
-- ============================================================

/-- **СВИДЕТЕЛЬ X^{5,13}:** слово длины 7, стоящее на расстоянии ровно 7 от 1
(независимо подтверждено `verify_lps6.py`). -/
abbrev w7 : List (Fin 6) := [0, 0, 0, 0, 2, 2, 2]

/-- **СВИДЕТЕЛЬ X^{13,5}:** слово длины 3, стоящее на расстоянии ровно 3 от 1. -/
abbrev w3 : List (Fin 14) := [0, 0, 0]

/-- Вершина-свидетель X^{5,13}. -/
abbrev v7 : PGL(2, ZMod 13) := wordPGL13 w7

/-- Вершина-свидетель X^{13,5}. -/
abbrev v3 : PGL(2, ZMod 5) := wordPGL135 w3

/-- Ключ-инвариант свидетеля X^{5,13} (= (1,12,3,3)). -/
abbrev k7 : ZMod 13 × ZMod 13 × ZMod 13 × ZMod 13 := key13 (wordMat13 w7)

/-- Ключ-инвариант свидетеля X^{13,5} (= (1,4,3,4)). -/
abbrev k3 : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 := key5 (wordMat5 w3)

theorem w7_length : w7.length = 7 := by decide

theorem w3_length : w3.length = 3 := by decide

theorem k7_val : k7 = (1, 12, 3, 3) := by decide

theorem k3_val : k3 = (1, 4, 3, 4) := by decide

-- ============================================================
-- §2. РАЗБОР КОРОТКИХ СПИСКОВ
-- ============================================================

/-- Разбор списка длины 1 на букву. -/
theorem list_eq_one {α : Type*} {w : List α} (h : w.length = 1) : ∃ a, w = [a] := by
  rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp only [List.length_nil] at h; omega
  · exact ⟨a, rfl⟩
  · simp only [List.length_cons] at h; omega

/-- Разбор списка длины 2 на буквы. -/
theorem list_eq_two {α : Type*} {w : List α} (h : w.length = 2) : ∃ a b, w = [a, b] := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp only [List.length_nil] at h; omega
  · simp only [List.length_cons, List.length_nil] at h; omega
  · exact ⟨a, b, rfl⟩
  · simp only [List.length_cons] at h; omega

/-- Разбор списка длины 5 на буквы. -/
theorem list_eq_five {α : Type*} {w : List α} (h : w.length = 5) :
    ∃ a b c d e, w = [a, b, c, d, e] := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, t⟩⟩⟩⟩⟩⟩
  · simp only [List.length_nil] at h; omega
  · simp only [List.length_cons, List.length_nil] at h; omega
  · simp only [List.length_cons, List.length_nil] at h; omega
  · simp only [List.length_cons, List.length_nil] at h; omega
  · simp only [List.length_cons, List.length_nil] at h; omega
  · exact ⟨a, b, c, d, e, rfl⟩
  · simp only [List.length_cons] at h; omega

-- ============================================================
-- §3. ЧЁТНОСТЬ, ПОДНЯТАЯ НА ВЕРШИНУ v₇ (X^{5,13})
-- ============================================================

/-- Склейка слов: произведение конкатенации = произведение произведений. -/
theorem wordPGL13_append (a b : List (Fin 6)) :
    wordPGL13 (a ++ b) = wordPGL13 a * wordPGL13 b := by
  simp only [wordPGL13, List.map_append, List.prod_append]

/-- **ОБРАТНЫЙ ХОД:** слово из обратных индексов, прочитанное НАЗАД, даёт
обратный элемент (`genPGL_inv_eq` по буквам). -/
theorem wordPGL13_map_invIdx_reverse (w : List (Fin 6)) :
    wordPGL13 ((w.map invIdx).reverse) = (wordPGL13 w)⁻¹ := by
  induction w with
  | nil => simp [wordPGL13]
  | cons i t ih =>
      have h1 : (((i :: t).map invIdx).reverse) =
          ((t.map invIdx).reverse) ++ [invIdx i] := by
        simp
      rw [h1, wordPGL13_append, ih]
      have h2 : wordPGL13 ([invIdx i] : List (Fin 6)) = genPGL (invIdx i) := by
        simp [wordPGL13]
      have h3 : wordPGL13 (i :: t) = genPGL i * wordPGL13 t := by
        simp [wordPGL13]
      rw [h2, ← genPGL_inv_eq, h3, _root_.mul_inv_rev]

/-- **ЧЁТНОСТЬ (X^{5,13}):** у слов с равными произведениями одинаковая
чётность длины (иначе склейка с обратным словом дала бы нечётное слово
с произведением 1 — запрещено `no_odd_word_eq_one_513` из LPS-5). -/
theorem parity_513 {u v : List (Fin 6)} (h : wordPGL13 u = wordPGL13 v) :
    (u.length + v.length) % 2 = 0 := by
  have h1 : wordPGL13 ((u.map invIdx).reverse ++ v) = 1 := by
    rw [wordPGL13_append, wordPGL13_map_invIdx_reverse, h, _root_.inv_mul_cancel]
  have hlen : ((u.map invIdx).reverse ++ v).length = u.length + v.length := by
    rw [List.length_append, List.length_reverse, List.length_map]
  by_contra hne
  have ho : Odd (((u.map invIdx).reverse ++ v).length) := by
    rw [hlen, Nat.odd_iff]
    omega
  exact no_odd_word_eq_one_513 _ ho h1

/-- Чётностный сдвиг: слово с произведением `w₇` имеет длину ≡ 7 (mod 2). -/
theorem parity_of_eq_w7 {u : List (Fin 6)} (h : wordPGL13 u = wordPGL13 w7) :
    (u.length + 7) % 2 = 0 := by
  have hpar := parity_513 h
  rwa [w7_length] at hpar

/-- **НЕЧЁТНОСТЬ ДЛИНЫ:** любое слово, дающее вершину `v₇`, имеет нечётную
длину (в частности, чётные длины 2/4/6 автоматически исключены). -/
theorem odd_length_of_eq_w7 {u : List (Fin 6)} (h : wordPGL13 u = wordPGL13 w7) :
    Odd u.length := by
  have hpar := parity_of_eq_w7 h
  rw [Nat.odd_iff]
  omega

-- ============================================================
-- §4. ЯДЕРНЫЕ ПРОВЕРКИ: НЕТ КОРОТКИХ СЛОВ С КЛЮЧОМ СВИДЕТЕЛЯ
-- ============================================================

/-- Нет слова длины 1 с ключом `k₇` (6 проверок ядром). -/
theorem no_len1_513 (a : Fin 6) : key13 (wordMat13 [a]) ≠ k7 := by
  revert a
  decide

/-- Нет слова длины 3 с ключом `k₇` (216 проверок ядром). -/
theorem no_len3_513 (a b c : Fin 6) : key13 (wordMat13 [a, b, c]) ≠ k7 := by
  revert a b c
  decide

/-- Нет слова длины 5 с ключом `k₇` (7776 проверок ядром). -/
theorem no_len5_513 (a b c d e : Fin 6) : key13 (wordMat13 [a, b, c, d, e]) ≠ k7 := by
  revert a b c d e
  decide

/-- Пустое слово не даёт `k₃` (одна проверка ядром). -/
theorem no_len0_135 : key5 (wordMat5 ([] : List (Fin 14))) ≠ k3 := by
  decide

/-- Нет слова длины 1 с ключом `k₃` (14 проверок ядром). -/
theorem no_len1_135 (a : Fin 14) : key5 (wordMat5 [a]) ≠ k3 := by
  revert a
  decide

/-- Нет слова длины 2 с ключом `k₃` (196 проверок ядром). -/
theorem no_len2_135 (a b : Fin 14) : key5 (wordMat5 [a, b]) ≠ k3 := by
  revert a b
  decide

-- ============================================================
-- §5. НЕТ КОРОТКИХ СЛОВ: dist ≤ 6 ⟹ ≠ v₇, dist ≤ 2 ⟹ ≠ v₃
-- ============================================================

/-- **НИЖНЯЯ ГРАНИЦА X^{5,13}:** любое слово длины ≤ 6 даёт класс ≠ v₇
(чётность §3 оставляет длины 1/3/5, они закрыты §4). -/
theorem no_short_word_513 (w : List (Fin 6)) (h : w.length ≤ 6) :
    wordPGL13 w ≠ wordPGL13 w7 := by
  intro he
  have hodd := odd_length_of_eq_w7 he
  obtain ⟨k, hk⟩ := hodd
  have hk2 : k ≤ 2 := by omega
  have hk7 : key13 (wordMat13 w) = k7 := key13_eq_of_pgl_eq he
  interval_cases k
  · obtain ⟨a, rfl⟩ := list_eq_one (by omega : w.length = 1)
    exact no_len1_513 a hk7
  · obtain ⟨a, b, c, rfl⟩ := list_eq_three (by omega : w.length = 3)
    exact no_len3_513 a b c hk7
  · obtain ⟨a, b, c, d, e, rfl⟩ := list_eq_five (by omega : w.length = 5)
    exact no_len5_513 a b c d e hk7

/-- **НИЖНЯЯ ГРАНИЦА X^{13,5}:** любое слово длины ≤ 2 даёт класс ≠ v₃. -/
theorem no_short_word_135 (w : List (Fin 14)) (h : w.length ≤ 2) :
    wordPGL135 w ≠ wordPGL135 w3 := by
  intro he
  have hk : key5 (wordMat5 w) = k3 := by
    simpa only [k3] using key5_eq_of_pgl_eq he
  have hlen : w.length = 0 ∨ w.length = 1 ∨ w.length = 2 := by omega
  rcases hlen with h0 | h1 | h2
  · have hw : w = [] := List.eq_nil_of_length_eq_zero h0
    rw [hw] at hk
    exact no_len0_135 hk
  · obtain ⟨a, rfl⟩ := list_eq_one h1
    exact no_len1_135 a hk
  · obtain ⟨a, b, rfl⟩ := list_eq_two h2
    exact no_len2_135 a b hk

-- ============================================================
-- §6. ТОЧНЫЕ РАССТОЯНИЯ: dist 1 v₇ = 7, dist 1 v₃ = 3
-- ============================================================

/-- **7 ≤ dist(1, v₇):** если бы было ≤ 6, прогулка дала бы слово длины ≤ 6
с произведением v₇ — запрещено §5. -/
theorem seven_le_dist_513 : (7 : ℕ) ≤ G513.dist 1 v7 := by
  by_contra h
  have hle : G513.dist 1 v7 ≤ 6 := by omega
  obtain ⟨p, hp⟩ := (lps513_preconnected 1 v7).exists_walk_length_eq_dist
  have hp6 : p.length ≤ 6 := by rw [hp]; exact hle
  obtain ⟨w, hwlen, hw⟩ := walk_to_word genPGL genSet genSet_inv_mem genSet_surj513 p
  have hw6 : w.length ≤ 6 := by rw [hwlen]; exact hp6
  have hprod : wordPGL13 w = wordPGL13 w7 := by
    have h1 := hw w.length (by omega)
    rw [List.take_length, hwlen, SimpleGraph.Walk.getVert_length] at h1
    simpa [wordPGL13, v7] using h1
  exact no_short_word_513 w hw6 hprod

/-- **ТОЧНОЕ РАССТОЯНИЕ X^{5,13}:** `dist 1 v₇ = 7` (верхняя граница — LPS-4,
нижняя — §5/§6). -/
theorem dist_513_eq : G513.dist 1 v7 = 7 :=
  le_antisymm (lps513_dist_le 1 v7) seven_le_dist_513

/-- **3 ≤ dist(1, v₃).** -/
theorem three_le_dist_135 : (3 : ℕ) ≤ G135.dist 1 v3 := by
  by_contra h
  have hle : G135.dist 1 v3 ≤ 2 := by omega
  obtain ⟨p, hp⟩ := (lps135_preconnected 1 v3).exists_walk_length_eq_dist
  have hp2 : p.length ≤ 2 := by rw [hp]; exact hle
  obtain ⟨w, hwlen, hw⟩ := walk_to_word genPGL135 genSet135 genSet135_inv_mem
    genSet135_surj p
  have hw2 : w.length ≤ 2 := by rw [hwlen]; exact hp2
  have hprod : wordPGL135 w = wordPGL135 w3 := by
    have h1 := hw w.length (by omega)
    rw [List.take_length, hwlen, SimpleGraph.Walk.getVert_length] at h1
    simpa [wordPGL135, v3] using h1
  exact no_short_word_135 w hw2 hprod

/-- **ТОЧНОЕ РАССТОЯНИЕ X^{13,5}:** `dist 1 v₃ = 3`. -/
theorem dist_135_eq : G135.dist 1 v3 = 3 :=
  le_antisymm (lps135_dist_le 1 v3) three_le_dist_135

-- ============================================================
-- §7. ТОЧНЫЕ ДИАМЕТРЫ И ЭКСЦЕНТРИСИТЕТЫ
-- ============================================================

/-- `ediam ≤ 7` у X^{5,13}: все расстояния ≤ 7 (LPS-4). -/
theorem ediam_513_le_seven : G513.ediam ≤ (7 : ℕ∞) := by
  rw [SimpleGraph.ediam_le_iff]
  intro u v
  rw [← SimpleGraph.Reachable.coe_dist_eq_edist (lps513_preconnected u v)]
  exact ENat.natCast_le_natCast.mpr (lps513_dist_le u v)

/-- `ediam ≤ 3` у X^{13,5}. -/
theorem ediam_135_le_three : G135.ediam ≤ (3 : ℕ∞) := by
  rw [SimpleGraph.ediam_le_iff]
  intro u v
  rw [← SimpleGraph.Reachable.coe_dist_eq_edist (lps135_preconnected u v)]
  exact ENat.natCast_le_natCast.mpr (lps135_dist_le u v)

/-- **ТОЧНЫЙ ЭДИАМЕТР X^{5,13}:** 7 (нижняя граница — свидетель v₇). -/
theorem ediam_513_eq : G513.ediam = 7 := by
  apply le_antisymm ediam_513_le_seven
  have h : (7 : ℕ∞) ≤ G513.edist 1 v7 := by
    rw [← SimpleGraph.Reachable.coe_dist_eq_edist (lps513_preconnected 1 v7)]
    exact ENat.natCast_le_natCast.mpr (le_of_eq dist_513_eq.symm)
  exact le_trans h SimpleGraph.edist_le_ediam

/-- **ТОЧНЫЙ ЭДИАМЕТР X^{13,5}:** 3. -/
theorem ediam_135_eq : G135.ediam = 3 := by
  apply le_antisymm ediam_135_le_three
  have h : (3 : ℕ∞) ≤ G135.edist 1 v3 := by
    rw [← SimpleGraph.Reachable.coe_dist_eq_edist (lps135_preconnected 1 v3)]
    exact ENat.natCast_le_natCast.mpr (le_of_eq dist_135_eq.symm)
  exact le_trans h SimpleGraph.edist_le_ediam

/-- **ТОЧНЫЙ ДИАМЕТР X^{5,13}:** `diam = 7`. -/
theorem diam_513_eq : G513.diam = 7 := by
  have hne : G513.ediam ≠ ⊤ := ne_top_of_le_ne_top (by simp) ediam_513_le_seven
  apply le_antisymm
  · exact ENat.toNat_le_of_le_natCast ediam_513_le_seven
  · have h := SimpleGraph.dist_le_diam (G := G513) hne (u := 1) (v := v7)
    rw [dist_513_eq] at h
    exact h

/-- **ТОЧНЫЙ ДИАМЕТР X^{13,5}:** `diam = 3`. -/
theorem diam_135_eq : G135.diam = 3 := by
  have hne : G135.ediam ≠ ⊤ := ne_top_of_le_ne_top (by simp) ediam_135_le_three
  apply le_antisymm
  · exact ENat.toNat_le_of_le_natCast ediam_135_le_three
  · have h := SimpleGraph.dist_le_diam (G := G135) hne (u := 1) (v := v3)
    rw [dist_135_eq] at h
    exact h

/-- **ЭКСЦЕНТРИСИТЕТ 1 у X^{5,13} равен 7** (глубина BFS от единицы). -/
theorem eccent_513_eq : G513.eccent 1 = (7 : ℕ∞) := by
  apply le_antisymm
  · rw [SimpleGraph.eccent_le_iff]
    intro v
    rw [← SimpleGraph.Reachable.coe_dist_eq_edist (lps513_preconnected 1 v)]
    exact ENat.natCast_le_natCast.mpr (lps513_dist_le 1 v)
  · have h := SimpleGraph.edist_le_eccent (G := G513) (u := 1) (v := v7)
    rw [← SimpleGraph.Reachable.coe_dist_eq_edist (lps513_preconnected 1 v7)] at h
    rw [dist_513_eq] at h
    exact h

/-- **ЭКСЦЕНТРИСИТЕТ 1 у X^{13,5} равен 3.** -/
theorem eccent_135_eq : G135.eccent 1 = (3 : ℕ∞) := by
  apply le_antisymm
  · rw [SimpleGraph.eccent_le_iff]
    intro v
    rw [← SimpleGraph.Reachable.coe_dist_eq_edist (lps135_preconnected 1 v)]
    exact ENat.natCast_le_natCast.mpr (lps135_dist_le 1 v)
  · have h := SimpleGraph.edist_le_eccent (G := G135) (u := 1) (v := v3)
    rw [← SimpleGraph.Reachable.coe_dist_eq_edist (lps135_preconnected 1 v3)] at h
    rw [dist_135_eq] at h
    exact h

-- ============================================================
-- §8. КЛИК-ФРИ: НЕТ ТРЕУГОЛЬНИКОВ, КЛИКОВОЕ ЧИСЛО = 2
-- ============================================================

/-- **НЕТ 3-КЛИК У X^{5,13}** (3-клика дала бы 3-цикл — запрещён LPS-5). -/
theorem cliqueFree_513 : G513.CliqueFree 3 := by
  intro t ht
  obtain ⟨u, p, hcyc, hlen⟩ :=
    SimpleGraph.is3Clique_iff_exists_cycle_length_three.mp ⟨t, ht⟩
  exact no3_cycle_513 hcyc hlen

/-- **НЕТ 3-КЛИК У X^{13,5}.** -/
theorem cliqueFree_135 : G135.CliqueFree 3 := by
  intro t ht
  obtain ⟨u, p, hcyc, hlen⟩ :=
    SimpleGraph.is3Clique_iff_exists_cycle_length_three.mp ⟨t, ht⟩
  exact no3_cycle_135 hcyc hlen

/-- Клик-фри для всех размеров n ≥ 3 (монотонность `CliqueFree`). -/
theorem cliqueFree_513_all {n : ℕ} (h : 3 ≤ n) : G513.CliqueFree n :=
  SimpleGraph.CliqueFree.mono h cliqueFree_513

/-- Клик-фри для всех размеров n ≥ 3 у X^{13,5}. -/
theorem cliqueFree_135_all {n : ℕ} (h : 3 ≤ n) : G135.CliqueFree n :=
  SimpleGraph.CliqueFree.mono h cliqueFree_135

/-- `1` и генератор `g₀` смежны в X^{5,13}. -/
theorem adj_513_one_gen0 : G513.Adj 1 (genPGL 0) := by
  rw [SimpleGraph.mulCayley_adj]
  refine ⟨?_, Or.inl ?_⟩
  · intro h
    have hmem : genPGL 0 ∈ genSet := genPGL_mem_genSet 0
    rw [← h] at hmem
    exact one_not_mem_genSet hmem
  · simpa using genPGL_mem_genSet 0

/-- `1` и генератор `g₀` смежны в X^{13,5}. -/
theorem adj_135_one_gen0 : G135.Adj 1 (genPGL135 0) := by
  rw [SimpleGraph.mulCayley_adj]
  refine ⟨?_, Or.inl ?_⟩
  · intro h
    have hmem : genPGL135 0 ∈ genSet135 := genPGL135_mem_genSet135 0
    rw [← h] at hmem
    exact one_not_mem_genSet135 hmem
  · simpa using genPGL135_mem_genSet135 0

/-- **КЛИКОВОЕ ЧИСЛО X^{5,13} = 2:** есть ребро (клика размера 2) и нет 3-клик. -/
theorem not_cliqueFree_two_513 : ¬ G513.CliqueFree 2 := by
  rw [SimpleGraph.cliqueFree_two]
  intro hbot
  have hadj := adj_513_one_gen0
  rw [hbot] at hadj
  exact (SimpleGraph.bot_adj 1 (genPGL 0)).mp hadj

/-- **КЛИКОВОЕ ЧИСЛО X^{13,5} = 2.** -/
theorem not_cliqueFree_two_135 : ¬ G135.CliqueFree 2 := by
  rw [SimpleGraph.cliqueFree_two]
  intro hbot
  have hadj := adj_135_one_gen0
  rw [hbot] at hadj
  exact (SimpleGraph.bot_adj 1 (genPGL135 0)).mp hadj

-- ============================================================
-- §9. СВОДКА LPS-6
-- ============================================================

/-- **ИТОГ LPS-6:** остаток графового слоя LPS-витрин закрыт формально —
точные диаметры (7 у X^{5,13}, 3 у X^{13,5}), эдиаметры, эксцентриситеты
единицы, кликовое число 2 (нет 3-клик и все n ≥ 3), плюс гёрс LPS-5. -/
theorem lps6_showcase :
    G513.girth = 8 ∧
      G135.girth = 4 ∧
      G513.diam = 7 ∧
      G135.diam = 3 ∧
      G513.ediam = (7 : ℕ∞) ∧
      G135.ediam = (3 : ℕ∞) ∧
      G513.eccent 1 = (7 : ℕ∞) ∧
      G135.eccent 1 = (3 : ℕ∞) ∧
      G513.dist 1 v7 = 7 ∧
      G135.dist 1 v3 = 3 ∧
      (∀ w : List (Fin 6), w.length ≤ 6 → wordPGL13 w ≠ wordPGL13 w7) ∧
      (∀ w : List (Fin 14), w.length ≤ 2 → wordPGL135 w ≠ wordPGL135 w3) ∧
      G513.CliqueFree 3 ∧
      G135.CliqueFree 3 ∧
      (∀ n : ℕ, 3 ≤ n → G513.CliqueFree n) ∧
      (∀ n : ℕ, 3 ≤ n → G135.CliqueFree n) ∧
      ¬ G513.CliqueFree 2 ∧
      ¬ G135.CliqueFree 2 :=
  ⟨girth_513_eq, girth_135_eq, diam_513_eq, diam_135_eq, ediam_513_eq, ediam_135_eq,
    eccent_513_eq, eccent_135_eq, dist_513_eq, dist_135_eq, no_short_word_513,
    no_short_word_135, cliqueFree_513, cliqueFree_135,
    (fun n hn => cliqueFree_513_all hn), (fun n hn => cliqueFree_135_all hn),
    not_cliqueFree_two_513, not_cliqueFree_two_135⟩

end LPS6
