import Mathlib

namespace LPS6ListProbe

theorem list_eq_one {α : Type*} {w : List α} (h : w.length = 1) : ∃ a, w = [a] := by
  rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp only [List.length_nil] at h; omega
  · exact ⟨a, rfl⟩
  · simp only [List.length_cons] at h; omega

theorem list_eq_two {α : Type*} {w : List α} (h : w.length = 2) : ∃ a b, w = [a, b] := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp only [List.length_nil] at h; omega
  · simp only [List.length_cons, List.length_nil] at h; omega
  · exact ⟨a, b, rfl⟩
  · simp only [List.length_cons] at h; omega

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

end LPS6ListProbe
