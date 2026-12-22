/-
# tmp_lps6_probe.lean — разведка API и тайминга для LPS-6 (точные диаметры)
Служебный файл. Проверяем имена лемм и стоимость `decide`-переборов.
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

namespace LPS6Probe

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

-- 1. Имена API ----------------------------------------------------------
example : SimpleGraph.diam (⊥ : SimpleGraph (Fin 3)) = 0 := by simp
example : ∀ (G : SimpleGraph (Fin 3)), G.ediam ≤ (3 : ℕ∞) ↔ ∀ u v, G.edist u v ≤ 3 :=
  fun G => SimpleGraph.ediam_le_iff
example (n m : ℕ) : (n : ℕ∞) ≤ (m : ℕ∞) ↔ n ≤ m := ENat.natCast_le_natCast
example (m : ℕ∞) (n : ℕ) (h : m ≤ n) : m.toNat ≤ n := ENat.toNat_le_of_le_natCast h
example : ¬ ((⊤ : ℕ∞) ≤ (7 : ℕ∞)) := by simp
example : ¬ (7 : ℕ∞) = ⊤ := by simp
example : (7 : ℕ∞).toNat = 7 := by simp
example {α : Type*} (G : SimpleGraph α) {m n : ℕ} (h : m ≤ n) :
    G.CliqueFree m → G.CliqueFree n := SimpleGraph.CliqueFree.mono h
example (G : SimpleGraph (Fin 4)) (s : Finset (Fin 4)) (h : G.IsNClique 3 s) :
    ¬ G.CliqueFree 3 := SimpleGraph.IsNClique.not_cliqueFree h
example (G : SimpleGraph (Fin 4)) :
    (∃ s : Finset (Fin 4), G.IsNClique 3 s) ↔
      ∃ (u : Fin 4) (w : G.Walk u u), w.IsCycle ∧ w.length = 3 :=
  is3Clique_iff_exists_cycle_length_three
example {α : Type*} (G : SimpleGraph α) (v : α) (k : ℕ∞) :
    G.eccent v ≤ k ↔ ∀ w, G.edist v w ≤ k := fun _ _ => SimpleGraph.eccent_le_iff v k
example {α : Type*} (G : SimpleGraph α) {u v : α} : G.edist u v ≤ G.eccent u :=
  SimpleGraph.edist_le_eccent
example {α : Type*} {l : List α} (h : l.length = 0) : l = [] := List.eq_nil_of_length_eq_zero h
example {α : Type*} (l : List α) (a : α) : (a :: l).reverse = l.reverse ++ [a] :=
  List.reverse_cons
example {M : Type*} [Monoid M] (a b : List M) : (a ++ b).prod = a.prod * b.prod :=
  List.prod_append
example {M : Type*} [Monoid M] (a : List M) : a.length = 1 → ∃ x, a = [x] := by
  intro h
  rcases a with _ | ⟨x, t⟩
  · simp at h
  · refine ⟨x, ?_⟩
    have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    rw [ht]
example {M : Type*} [Group M] {u v w : M} : (u * v)⁻¹ = v⁻¹ * u⁻¹ := _root_.mul_inv_rev u v

-- 2. Свидетели ----------------------------------------------------------
/-- Свидетель X^{5,13}: слово длины 7 с dist = 7 (численно проверено). -/
abbrev w7 : List (Fin 6) := [0, 0, 0, 0, 2, 2, 2]

/-- Свидетель X^{13,5}: слово длины 3 с dist = 3 (численно проверено). -/
abbrev w3 : List (Fin 14) := [0, 0, 0]

/-- Ключ свидетеля X^{5,13}. -/
abbrev k7 : ZMod 13 × ZMod 13 × ZMod 13 × ZMod 13 := key13 (wordMat13 w7)

/-- Ключ свидетеля X^{13,5}. -/
abbrev k3 : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5 := key5 (wordMat5 w3)

example : k7 = (1, 12, 3, 3) := by decide
example : k3 = (1, 4, 3, 4) := by decide

-- 3. Чётность: инверсия слова -------------------------------------------

/-- (w.map invIdx).reverse даёт обратный элемент. -/
theorem wordPGL13_map_invIdx_reverse (w : List (Fin 6)) :
    wordPGL13 ((w.map invIdx).reverse) = (wordPGL13 w)⁻¹ := by
  induction w with
  | nil => simp [wordPGL13]
  | cons i t ih =>
      have h1 : (((i :: t).map invIdx).reverse) = ((t.map invIdx).reverse) ++ [invIdx i] := by
        simp
      rw [h1, wordPGL13, List.map_append, List.map_cons, List.map_nil,
        List.prod_append, List.prod_cons, List.prod_nil, _root_.mul_one]
      have h2 : wordPGL13 (t.map invIdx) = (wordPGL13 t)⁻¹ := by
        have := ih
        simpa [List.map_reverse] using ih
      rw [← h1] at h2
      rw [h2, genPGL_inv_eq]
      show (wordPGL13 t)⁻¹ * (genPGL i)⁻¹ = (genPGL i * wordPGL13 t)⁻¹
      rw [_root_.mul_inv_rev]

-- 4. Ядерные проверки (тайминг) -----------------------------------------

/-- Нет слова длины 1 с ключом k7. -/
theorem no_len1_513 (a : Fin 6) : key13 (wordMat13 [a]) ≠ k7 := by
  revert a
  decide

/-- Нет слова длины 3 с ключом k7. -/
theorem no_len3_513 (a b c : Fin 6) : key13 (wordMat13 [a, b, c]) ≠ k7 := by
  revert a b c
  decide

/-- Нет слова длины 5 с ключом k7. -/
theorem no_len5_513 (a b c d e : Fin 6) : key13 (wordMat13 [a, b, c, d, e]) ≠ k7 := by
  revert a b c d e
  decide

end LPS6Probe
