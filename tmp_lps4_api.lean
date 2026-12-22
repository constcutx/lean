-- tmp_lps4_api.lean — разведка API и конструкции обходов для LPS-4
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

namespace LPS4Probe

#check @SimpleGraph.Walk.length_copy
#check @SimpleGraph.Walk.copy
#check @SimpleGraph.Walk.nil
#check @SimpleGraph.Walk.cons
#check @SimpleGraph.Walk.length_cons
#check @SimpleGraph.dist_le
#check @SimpleGraph.mulCayley_adj
#check @Finset.eq_univ_of_card
#check @List.toFinset_card_of_nodup
#check List.all_cons
#check List.all_nil
#check @List.length_map
#check mul_inv_cancel_left
#check List.prod_cons
#check List.prod_nil
#check @List.mem_toFinset
#check of_decide_eq_true
#check @Nat.card_eq_fintype_card

-- генераторы лежат в S
theorem genPGL_mem_genSet (i : Fin 6) : genPGL i ∈ genSet := by
  classical
  rw [genSet, Finset.mem_image]
  exact ⟨i, Finset.mem_univ _, rfl⟩

theorem genPGL135_mem_genSet135 (i : Fin 14) : genPGL135 i ∈ genSet135 := by
  classical
  rw [genSet135, Finset.mem_image]
  exact ⟨i, Finset.mem_univ _, rfl⟩

-- ШАГ: соседство g и g*s
theorem mulCayley_adj_mul_mem {G : Type*} [Group G] (S : Finset G) (h1 : (1 : G) ∉ S)
    {s : G} (hs : s ∈ S) (g : G) : (SimpleGraph.mulCayley (S : Set G)).Adj g (g * s) := by
  rw [SimpleGraph.mulCayley_adj]
  have hs1 : s ≠ 1 := fun h => h1 (h ▸ hs)
  have hne : g ≠ g * s := by
    intro h
    exact hs1 (by simpa [mul_assoc] using congrArg (fun x => g⁻¹ * x) h)
  exact ⟨hne, Or.inl (by rw [← mul_assoc, inv_mul_cancel, one_mul]; exact hs)⟩

/-- Обход по слову: из g в g * произведение. -/
noncomputable def walkOfWord {G : Type*} [Group G] {ι : Type*} (S : Finset G) (f : ι → G)
    (h1 : (1 : G) ∉ S) (hf : ∀ i, f i ∈ S) :
    (w : List ι) → (g : G) → (SimpleGraph.mulCayley (S : Set G)).Walk g (g * (w.map f).prod)
  | [], g => (SimpleGraph.Walk.nil).copy rfl (by simp)
  | i :: t, g =>
      (SimpleGraph.Walk.cons (mulCayley_adj_mul_mem S h1 (hf i) g)
        (walkOfWord S f h1 hf t (g * f i))).copy rfl (by
          show (g * f i) * (t.map f).prod = g * ((i :: t).map f).prod
          simp [mul_assoc])

theorem walkOfWord_length {G : Type*} [Group G] {ι : Type*} (S : Finset G) (f : ι → G)
    (h1 : (1 : G) ∉ S) (hf : ∀ i, f i ∈ S) (w : List ι) (g : G) :
    (walkOfWord S f h1 hf w g).length = w.length := by
  induction w generalizing g with
  | nil => simp [walkOfWord]
  | cons i t ih => simp [walkOfWord, SimpleGraph.Walk.length_cons, ih]

end LPS4Probe
