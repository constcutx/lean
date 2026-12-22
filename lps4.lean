/-
# lps4.lean — LPS-4: СВЯЗНОСТЬ витрин X^{5,13} и X^{13,5} (Walk в mulCayley)

Продолжение `lps3.lean` (LPS-3) по плану `lps3_report.md` §6, пункт 1:
формальная СВЯЗНОСТЬ LPS-графов как графов Кэли ПОЛНОЙ группы PGL(2,q).
Обходы строятся прямо по BFS-сертификатам LPS-3 (120 и 2184 слова) — без
ссылки на теорему LPS:

  §1  Общая конструкция обхода по слову: `walkOfWord` (произвольная группа G,
      S : Finset G, f : ι → G со значениями в S) + длина обхода.
  §2  X^{13,5} = mulCayley genSet135: 120 слов сертификата покрывают всю
      PGL(2,5) ⟹ `Reachable u v` ⟹ `Preconnected` / `Connected`.
  §3  X^{5,13} = mulCayley genSet: 2184 слова ⟹ то же для PGL(2,13).
  §4  Диаметр: `dist u v ≤ 3` (X^{13,5}) и `≤ 7` (X^{5,13}) — длины слов
      сертификата; сферы (BFS-уровни 1/14/59/46 и 1/6/30/150/550/890/511/46).
  §5  Нет треугольников: замкнутых слов длины 3 в генераторах нет
      (гёрс ≥ 4; численно гёрс = 4 у X^{13,5} и 8 у X^{5,13} — см. отчёт).
  §6  Сводка `lps4_showcase`.

Сборка (cwd = ath/lean):  python3 m2_compile.py lps4.lean --olean
БЕЗ sorry/axiom/admit/native_decide/unsafe.
-/

import Mathlib
import lps_pilot
import lps2
import lps3

noncomputable section

open scoped MatrixGroups BigOperators
open Matrix
open LPSPilot
open LPS2
open LPS3

namespace LPS4

set_option maxRecDepth 1000000

set_option maxHeartbeats 8000000

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

-- Классические DecidableEq для PGL (равенство классов PGL не вычислимо;
-- нужны для `List.toFinset`/`Finset.univ` в сюръекции сертификатов).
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
-- §1. ОБХОД ПО СЛОВУ: walkOfWord (общая группа)
-- ============================================================

/-- Генератор `genPGL i` лежит в `genSet`. -/
theorem genPGL_mem_genSet (i : Fin 6) : genPGL i ∈ genSet := by
  classical
  rw [genSet, Finset.mem_image]
  exact ⟨i, Finset.mem_univ _, rfl⟩

/-- Генератор `genPGL135 i` лежит в `genSet135`. -/
theorem genPGL135_mem_genSet135 (i : Fin 14) : genPGL135 i ∈ genSet135 := by
  classical
  rw [genSet135, Finset.mem_image]
  exact ⟨i, Finset.mem_univ _, rfl⟩

/-- **ШАГ ОБХОДА:** `g` и `g * s` смежны в графе Кэли (`s ∈ S`, `1 ∉ S`). -/
theorem mulCayley_adj_mul_mem {G : Type*} [Group G] (S : Finset G) (h1 : (1 : G) ∉ S)
    {s : G} (hs : s ∈ S) (g : G) : (SimpleGraph.mulCayley (S : Set G)).Adj g (g * s) := by
  rw [SimpleGraph.mulCayley_adj]
  have hs1 : s ≠ 1 := fun h => h1 (h ▸ hs)
  have hne : g ≠ g * s := by
    intro h
    have h1' : (1 : G) = s := by simpa [mul_assoc] using congrArg (fun x => g⁻¹ * x) h
    exact hs1 h1'.symm
  exact ⟨hne, Or.inl (by rw [← mul_assoc, inv_mul_cancel, one_mul]; exact hs)⟩

/-- **ОБХОД ПО СЛОВУ:** из `g` в `g * (w.map f).prod` шагами `f i ∈ S`.
Индукция по слову: каждый шаг — ребро `mulCayley` (предыдущий §). -/
noncomputable def walkOfWord {G : Type*} [Group G] {ι : Type*} (S : Finset G) (f : ι → G)
    (h1 : (1 : G) ∉ S) (hf : ∀ i, f i ∈ S) :
    (w : List ι) → (g : G) → (SimpleGraph.mulCayley (S : Set G)).Walk g (g * (w.map f).prod)
  | [], g => (SimpleGraph.Walk.nil).copy rfl (by simp)
  | i :: t, g =>
      (SimpleGraph.Walk.cons (mulCayley_adj_mul_mem S h1 (hf i) g)
        (walkOfWord S f h1 hf t (g * f i))).copy rfl (by
          show (g * f i) * (t.map f).prod = g * ((i :: t).map f).prod
          simp [mul_assoc])

/-- Длина обхода по слову равна длине слова. -/
theorem walkOfWord_length {G : Type*} [Group G] {ι : Type*} (S : Finset G) (f : ι → G)
    (h1 : (1 : G) ∉ S) (hf : ∀ i, f i ∈ S) (w : List ι) (g : G) :
    (walkOfWord S f h1 hf w g).length = w.length := by
  induction w generalizing g with
  | nil => simp [walkOfWord]
  | cons i t ih => simp [walkOfWord, SimpleGraph.Walk.length_cons, ih]

-- ============================================================
-- §2. X^{13,5}: 120 СЛОВ ⟹ СВЯЗНОСТЬ
-- ============================================================

/-- Образы 120 слов сертификата — все вершины PGL(2,5) (кардинальность). -/
theorem certPGL135_toFinset_eq_univ :
    (certWords135.map wordPGL135).toFinset = Finset.univ := by
  classical
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup certPGL135_nodup, List.length_map, certWords135_length]
  rw [← Nat.card_eq_fintype_card, card_PGL_2_5]

/-- Сюръекция: каждое `x : PGL(2,5)` — произведение слова сертификата. -/
theorem certPGL135_surj (x : PGL(2, ZMod 5)) :
    ∃ w ∈ certWords135, wordPGL135 w = x := by
  classical
  have hx : x ∈ (certWords135.map wordPGL135).toFinset := by
    rw [certPGL135_toFinset_eq_univ]
    exact Finset.mem_univ x
  rw [List.mem_toFinset, List.mem_map] at hx
  obtain ⟨w, hw, hw'⟩ := hx
  exact ⟨w, hw, hw'⟩

/-- **СВЯЗНОСТЬ X^{13,5}:** любые две вершины соединены путём (перенос
120-словесного сертификата: `wordPGL135 w = u⁻¹ * v`). -/
theorem reachable_135 (u v : PGL(2, ZMod 5)) : G135.Reachable u v := by
  obtain ⟨w, -, hw⟩ := certPGL135_surj (u⁻¹ * v)
  have hw' : (w.map genPGL135).prod = u⁻¹ * v := by simpa only [wordPGL135] using hw
  have hv : u * (w.map genPGL135).prod = v := by rw [hw', mul_inv_cancel_left]
  exact ⟨SimpleGraph.Walk.copy
    (walkOfWord genSet135 genPGL135 one_not_mem_genSet135
      (fun i => genPGL135_mem_genSet135 i) w u) rfl hv⟩

/-- **X^{13,5} предсвязен.** -/
theorem lps135_preconnected : G135.Preconnected := fun u v => reachable_135 u v

/-- **X^{13,5} связен.** -/
theorem lps135_connected : G135.Connected :=
  { preconnected := lps135_preconnected, nonempty := ⟨1⟩ }

-- ============================================================
-- §3. X^{5,13}: 2184 СЛОВА ⟹ СВЯЗНОСТЬ
-- ============================================================

/-- Образы 2184 слов сертификата — все вершины PGL(2,13). -/
theorem certPGL513_toFinset_eq_univ :
    (certWords513.map wordPGL13).toFinset = Finset.univ := by
  classical
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup certPGL513_nodup, List.length_map, certWords513_length]
  rw [← Nat.card_eq_fintype_card, card_PGL_2_13]

/-- Сюръекция: каждое `x : PGL(2,13)` — произведение слова сертификата. -/
theorem certPGL513_surj (x : PGL(2, ZMod 13)) :
    ∃ w ∈ certWords513, wordPGL13 w = x := by
  classical
  have hx : x ∈ (certWords513.map wordPGL13).toFinset := by
    rw [certPGL513_toFinset_eq_univ]
    exact Finset.mem_univ x
  rw [List.mem_toFinset, List.mem_map] at hx
  obtain ⟨w, hw, hw'⟩ := hx
  exact ⟨w, hw, hw'⟩

/-- **СВЯЗНОСТЬ X^{5,13}:** любые две вершины соединены путём. -/
theorem reachable_513 (u v : PGL(2, ZMod 13)) : G513.Reachable u v := by
  obtain ⟨w, -, hw⟩ := certPGL513_surj (u⁻¹ * v)
  have hw' : (w.map genPGL).prod = u⁻¹ * v := by simpa only [wordPGL13] using hw
  have hv : u * (w.map genPGL).prod = v := by rw [hw', mul_inv_cancel_left]
  exact ⟨SimpleGraph.Walk.copy
    (walkOfWord genSet genPGL one_not_mem_genSet (fun i => genPGL_mem_genSet i) w u) rfl hv⟩

/-- **X^{5,13} предсвязен.** -/
theorem lps513_preconnected : G513.Preconnected := fun u v => reachable_513 u v

/-- **X^{5,13} связен.** -/
theorem lps513_connected : G513.Connected :=
  { preconnected := lps513_preconnected, nonempty := ⟨1⟩ }

-- ============================================================
-- §4. ДИАМЕТР И СФЕРЫ (длины слов сертификата)
-- ============================================================

/-- Служебно: если все слова списка имеют длину ≤ n, то и любое слово из него. -/
theorem len_le_of_all {α : Type*} {l : List (List α)} {n : ℕ}
    (h : l.all (fun w => decide (w.length ≤ n)) = true) : ∀ w ∈ l, w.length ≤ n := by
  induction l with
  | nil => intro w hw; simp at hw
  | cons a t ih =>
      intro w hw
      rw [List.all_cons, Bool.and_eq_true_iff] at h
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact of_decide_eq_true h.1
      · exact ih h.2 w hw'

/-- Все слова сертификата X^{13,5} длины ≤ 3 (перебор ядром). -/
theorem certWords135_len_le : certWords135.all (fun w => decide (w.length ≤ 3)) = true := by
  decide

/-- Все слова сертификата X^{5,13} длины ≤ 7 (перебор ядром). -/
theorem certWords513_len_le : certWords513.all (fun w => decide (w.length ≤ 7)) = true := by
  decide

/-- **ДИАМЕТР X^{13,5} ≤ 3**: путь `u → u * (слово для u⁻¹v)` (длина ≤ 3). -/
theorem lps135_dist_le (u v : PGL(2, ZMod 5)) : G135.dist u v ≤ 3 := by
  obtain ⟨w, hwmem, hw⟩ := certPGL135_surj (u⁻¹ * v)
  have hlen : w.length ≤ 3 := len_le_of_all certWords135_len_le w hwmem
  have hw' : (w.map genPGL135).prod = u⁻¹ * v := by simpa only [wordPGL135] using hw
  have hv : u * (w.map genPGL135).prod = v := by rw [hw', mul_inv_cancel_left]
  calc G135.dist u v
      ≤ (SimpleGraph.Walk.copy (walkOfWord genSet135 genPGL135 one_not_mem_genSet135
          (fun i => genPGL135_mem_genSet135 i) w u) rfl hv).length := SimpleGraph.dist_le _
    _ = (walkOfWord genSet135 genPGL135 one_not_mem_genSet135
          (fun i => genPGL135_mem_genSet135 i) w u).length :=
        SimpleGraph.Walk.length_copy _ rfl hv
    _ = w.length := walkOfWord_length genSet135 genPGL135 one_not_mem_genSet135
        (fun i => genPGL135_mem_genSet135 i) w u
    _ ≤ 3 := hlen

/-- **ДИАМЕТР X^{5,13} ≤ 7**. -/
theorem lps513_dist_le (u v : PGL(2, ZMod 13)) : G513.dist u v ≤ 7 := by
  obtain ⟨w, hwmem, hw⟩ := certPGL513_surj (u⁻¹ * v)
  have hlen : w.length ≤ 7 := len_le_of_all certWords513_len_le w hwmem
  have hw' : (w.map genPGL).prod = u⁻¹ * v := by simpa only [wordPGL13] using hw
  have hv : u * (w.map genPGL).prod = v := by rw [hw', mul_inv_cancel_left]
  calc G513.dist u v
      ≤ (SimpleGraph.Walk.copy (walkOfWord genSet genPGL one_not_mem_genSet
          (fun i => genPGL_mem_genSet i) w u) rfl hv).length := SimpleGraph.dist_le _
    _ = (walkOfWord genSet genPGL one_not_mem_genSet
          (fun i => genPGL_mem_genSet i) w u).length :=
        SimpleGraph.Walk.length_copy _ rfl hv
    _ = w.length := walkOfWord_length genSet genPGL one_not_mem_genSet
        (fun i => genPGL_mem_genSet i) w u
    _ ≤ 7 := hlen

/-- **СФЕРЫ X^{13,5}** (BFS-уровни от 1): 1 + 14 + 59 + 46 = 120 = N. -/
theorem certWords135_sizes :
    (certWords135.filter (fun w => w.length == 0)).length = 1 ∧
      (certWords135.filter (fun w => w.length == 1)).length = 14 ∧
      (certWords135.filter (fun w => w.length == 2)).length = 59 ∧
      (certWords135.filter (fun w => w.length == 3)).length = 46 := by
  decide

/-- **СФЕРЫ X^{5,13}** (BFS-уровни от 1): 1 + 6 + 30 + 150 + 550 + 890 + 511 + 46
= 2184 = N (сумма — по `certWords513_length`). -/
theorem certWords513_sizes :
    (certWords513.filter (fun w => w.length == 0)).length = 1 ∧
      (certWords513.filter (fun w => w.length == 1)).length = 6 ∧
      (certWords513.filter (fun w => w.length == 2)).length = 30 ∧
      (certWords513.filter (fun w => w.length == 3)).length = 150 ∧
      (certWords513.filter (fun w => w.length == 4)).length = 550 ∧
      (certWords513.filter (fun w => w.length == 5)).length = 890 ∧
      (certWords513.filter (fun w => w.length == 6)).length = 511 ∧
      (certWords513.filter (fun w => w.length == 7)).length = 46 := by
  decide

-- ============================================================
-- §5. НЕТ ТРЕУГОЛЬНИКОВ: замкнутых слов длины 3 нет (гёрс ≥ 4)
-- ============================================================

/-- Ключи троек генераторов X^{5,13} не равны ключу единицы (перебор 216 ядром). -/
theorem key13_triple_ne (i j k : Fin 6) :
    key13 (wordMat13 [i, j, k]) ≠ key13 (wordMat13 ([] : List (Fin 6))) := by
  revert i j k
  decide

/-- **Нет замкнутых слов длины 3** в генераторах X^{5,13}: `s_i s_j s_k ≠ 1`.
Следствие: в X^{5,13} нет треугольников через 1, а переносом — вообще. -/
theorem no_word3_eq_one_513 (i j k : Fin 6) : wordPGL13 [i, j, k] ≠ 1 := by
  intro h
  have hw : wordPGL13 [i, j, k] = wordPGL13 ([] : List (Fin 6)) := by
    simpa only [wordPGL13, List.map_nil, List.prod_nil] using h
  exact key13_triple_ne i j k (key13_eq_of_pgl_eq hw)

/-- Ключи троек генераторов X^{13,5} не равны ключу единицы (перебор ядром). -/
theorem key5_triple_ne (i j k : Fin 14) :
    key5 (wordMat5 [i, j, k]) ≠ key5 (wordMat5 ([] : List (Fin 14))) := by
  revert i j k
  decide

/-- **Нет замкнутых слов длины 3** в генераторах X^{13,5}. -/
theorem no_word3_eq_one_135 (i j k : Fin 14) : wordPGL135 [i, j, k] ≠ 1 := by
  intro h
  have hw : wordPGL135 [i, j, k] = wordPGL135 ([] : List (Fin 14)) := by
    simpa only [wordPGL135, List.map_nil, List.prod_nil] using h
  exact key5_triple_ne i j k (key5_eq_of_pgl_eq hw)

-- ============================================================
-- §6. СВОДКА LPS-4
-- ============================================================

/-- **ИТОГ LPS-4:** оба LPS-графа Кэли связны (по BFS-сертификатам LPS-3),
диаметры ≤ 3 и ≤ 7, сферы подтверждают покрытие 120/2184, треугольников нет. -/
theorem lps4_showcase :
    G135.Preconnected ∧
      G513.Preconnected ∧
      G135.Connected ∧
      G513.Connected ∧
      (∀ u v : PGL(2, ZMod 5), G135.dist u v ≤ 3) ∧
      (∀ u v : PGL(2, ZMod 13), G513.dist u v ≤ 7) ∧
      (∀ i j k : Fin 6, wordPGL13 [i, j, k] ≠ 1) ∧
      (∀ i j k : Fin 14, wordPGL135 [i, j, k] ≠ 1) ∧
      certWords135.length = 120 ∧
      certWords513.length = 2184 :=
  ⟨lps135_preconnected, lps513_preconnected, lps135_connected, lps513_connected,
    lps135_dist_le, lps513_dist_le, no_word3_eq_one_513, no_word3_eq_one_135,
    certWords135_length, certWords513_length⟩

end LPS4
