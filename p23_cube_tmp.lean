import WitnessP23
import Mathlib.Tactic

-- ============================================================================
-- p23_cube_tmp.lean : P2³ = (2 − ω) — главный идеал, и [P2]³ = 1.
--
-- МАТЕМАТИКА: в 𝓞 K23, ω² = ω − 6, положим α = 2 − ω. Тогда
--   (1+ω)·α = 8, (ω−3)·α = 4ω, (−(ω+3))·α = 2ω², (3−2ω)·α = ω³,
--   а также α = 2³ + 2²·ω + ω³. Отсюда α ∈ P2³ и все кубические мономы
--   2³, 2²·ω, 2·ω², ω³ лежат в (α): значит P2³ = (α). Далее:
--   absNorm(P2³) = absNorm(P2)³ = 8 ≠ 0 ⟹ P2³ ∈ ⁰, и [P2³] = 1,
--   откуда (по map_pow) [P2]³ = 1. Без аксиом и незавершённых доказательств.
-- ============================================================================

open scoped Polynomial NumberField Matrix nonZeroDivisors Pointwise
open Polynomial

noncomputable section

namespace WitnessP23

-- ============================================================================
-- Тождества в K23 (AdjoinRoot f23, ω² = ω − 6)
-- ============================================================================

/-- ω³ = -5ω - 6 в K23 -/
lemma omega23_cube : omega23 ^ 3 = -(5 : K23) * omega23 - (6 : K23) := by
  calc
    omega23 ^ 3 = omega23 ^ 2 * omega23 := by ring
    _ = (omega23 - 6) * omega23 := by rw [omega23_sq]
    _ = omega23 ^ 2 - 6 * omega23 := by ring
    _ = (omega23 - 6) - 6 * omega23 := by rw [omega23_sq]
    _ = -(5 : K23) * omega23 - 6 := by ring

/-- (1 + ω)(2 - ω) = 8 в K23 -/
lemma alpha_K23_one_add_mul : (1 + omega23) * ((2 : K23) - omega23) = (8 : K23) := by
  calc
    (1 + omega23) * ((2 : K23) - omega23) = 2 + omega23 - omega23 ^ 2 := by ring
    _ = 2 + omega23 - (omega23 - 6) := by rw [omega23_sq]
    _ = (8 : K23) := by ring

/-- (ω - 3)(2 - ω) = 4ω в K23 -/
lemma alpha_K23_omega_sub_three_mul :
    (omega23 - 3) * ((2 : K23) - omega23) = 4 * omega23 := by
  calc
    (omega23 - 3) * ((2 : K23) - omega23) = -6 + 5 * omega23 - omega23 ^ 2 := by ring
    _ = -6 + 5 * omega23 - (omega23 - 6) := by rw [omega23_sq]
    _ = 4 * omega23 := by ring

/-- (-(ω + 3))(2 - ω) = 2ω² в K23 -/
lemma alpha_K23_neg_omega_add_three_mul :
    (-(omega23 + 3)) * ((2 : K23) - omega23) = 2 * omega23 ^ 2 := by
  calc
    (-(omega23 + (3 : K23))) * ((2 : K23) - omega23) = omega23 + omega23 ^ 2 - 6 := by ring
    _ = omega23 + (omega23 - 6) - 6 := by rw [omega23_sq]
    _ = 2 * omega23 - 12 := by ring
    _ = 2 * (omega23 - 6) := by ring
    _ = 2 * omega23 ^ 2 := by rw [← omega23_sq]

/-- (3 - 2ω)(2 - ω) = ω³ в K23 -/
lemma alpha_K23_three_sub_two_omega_mul :
    ((3 : K23) - 2 * omega23) * ((2 : K23) - omega23) = omega23 ^ 3 := by
  calc
    ((3 : K23) - 2 * omega23) * ((2 : K23) - omega23) = 6 - 7 * omega23 + 2 * omega23 ^ 2 := by
      ring
    _ = 6 - 7 * omega23 + 2 * (omega23 - 6) := by rw [omega23_sq]
    _ = -6 - 5 * omega23 := by ring
    _ = omega23 ^ 3 := by
      rw [omega23_cube]
      ring

/-- 2 - ω = 8 + 4ω + ω³ в K23 -/
lemma alpha_K23_eq : (2 : K23) - omega23 = (8 : K23) + 4 * omega23 + omega23 ^ 3 := by
  rw [omega23_cube]
  ring

/-- 2 - ω = 2³ + 2²·ω + ω³ в K23 (разложение по кубическим мономам P2) -/
lemma alpha_K23_cube_decomp :
    (2 : K23) - omega23 = (2 : K23) ^ 3 + (2 : K23) ^ 2 * omega23 + omega23 ^ 3 := by
  calc
    (2 : K23) - omega23 = (8 : K23) + 4 * omega23 + omega23 ^ 3 := alpha_K23_eq
    _ = (2 : K23) ^ 3 + (2 : K23) ^ 2 * omega23 + omega23 ^ 3 := by
      have hsq : (2 : K23) ^ 2 = (4 : K23) := by norm_num
      have hcb : (2 : K23) ^ 3 = (8 : K23) := by norm_num
      rw [hcb, hsq]

-- ============================================================================
-- Те же тождества в кольце целых 𝓞 K23
-- ============================================================================

/-- ω² = ω − 6 в 𝓞 K23 -/
lemma omega23_int_sq : omega23_int ^ 2 = omega23_int - (6 : 𝓞 K23) := by
  apply Subtype.ext
  norm_cast
  exact omega23_sq

-- (omega23_int³ = -5ω - 6 в 𝓞 напрямую не нужно; см. alpha_int_eq)

/-- (1 + ω)(2 - ω) = 8 в 𝓞 K23 -/
lemma alpha_int_one_add_mul :
    (1 + omega23_int) * ((2 : 𝓞 K23) - omega23_int) = (8 : 𝓞 K23) := by
  apply Subtype.ext
  norm_cast
  exact alpha_K23_one_add_mul

/-- (ω - 3)(2 - ω) = 4ω в 𝓞 K23 -/
lemma alpha_int_omega_sub_three_mul :
    (omega23_int - 3) * ((2 : 𝓞 K23) - omega23_int) = 4 * omega23_int := by
  apply Subtype.ext
  norm_cast
  exact alpha_K23_omega_sub_three_mul

/-- (-(ω + 3))(2 - ω) = 2ω² в 𝓞 K23 -/
lemma alpha_int_neg_omega_add_three_mul :
    (-(omega23_int + 3)) * ((2 : 𝓞 K23) - omega23_int) = 2 * omega23_int ^ 2 := by
  apply Subtype.ext
  norm_cast
  exact alpha_K23_neg_omega_add_three_mul

/-- (3 - 2ω)(2 - ω) = ω³ в 𝓞 K23 -/
lemma alpha_int_three_sub_two_omega_mul :
    ((3 : 𝓞 K23) - 2 * omega23_int) * ((2 : 𝓞 K23) - omega23_int) = omega23_int ^ 3 := by
  apply Subtype.ext
  norm_cast
  exact alpha_K23_three_sub_two_omega_mul

/-- 2 - ω = 8 + 4ω + ω³ в 𝓞 K23 -/
lemma alpha_int_eq :
    (2 : 𝓞 K23) - omega23_int = (8 : 𝓞 K23) + 4 * omega23_int + omega23_int ^ 3 := by
  apply Subtype.ext
  norm_cast
  exact alpha_K23_eq

/-- 2 - ω = 2³ + 2²·ω + ω³ в 𝓞 K23 -/
lemma alpha_int_cube_decomp :
    (2 : 𝓞 K23) - omega23_int =
      (2 : 𝓞 K23) ^ 3 + (2 : 𝓞 K23) ^ 2 * omega23_int + omega23_int ^ 3 := by
  calc
    (2 : 𝓞 K23) - omega23_int = (8 : 𝓞 K23) + 4 * omega23_int + omega23_int ^ 3 := alpha_int_eq
    _ = (2 : 𝓞 K23) ^ 3 + (2 : 𝓞 K23) ^ 2 * omega23_int + omega23_int ^ 3 := by
      have hsq : (2 : 𝓞 K23) ^ 2 = (4 : 𝓞 K23) := by norm_num
      have hcb : (2 : 𝓞 K23) ^ 3 = (8 : 𝓞 K23) := by norm_num
      simp [hsq, hcb]

-- ============================================================================
-- Множество генераторов P2 = (2, ω) и тройные произведения
-- ============================================================================

/-- {2, ω} — генераторы P2 -/
abbrev genP2 : Set (𝓞 K23) := {(2 : 𝓞 K23), omega23_int}

/-- P2³ = P2·P2·P2 -/
lemma P2_pow_three : P2 ^ 3 = P2 * P2 * P2 := by
  change (Ideal.span genP2) ^ 3 = (Ideal.span genP2) * (Ideal.span genP2) * (Ideal.span genP2)
  rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, pow_one, pow_two]

/-- P2³ = P2²·P2 -/
lemma P2_pow_sq_mul : P2 ^ 3 = P2 ^ 2 * P2 := by
  calc
    P2 ^ 3 = P2 ^ (2 + 1) := by norm_num
    _ = P2 ^ 2 * P2 ^ 1 := by rw [pow_add]
    _ = P2 ^ 2 * P2 := by rw [pow_one]

/-- P2³ = span произведений трёх генераторов {2, ω} -/
lemma P2_cube_eq_span_gen_triples :
    P2 ^ 3 = Ideal.span (genP2 * genP2 * genP2) := by
  change (Ideal.span genP2) ^ 3 = Ideal.span (genP2 * genP2 * genP2)
  calc
    (Ideal.span genP2) ^ 3 = (Ideal.span genP2) * (Ideal.span genP2) * (Ideal.span genP2) := by
      rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, pow_one, pow_two]
    _ = (Ideal.span (genP2 * genP2)) * Ideal.span genP2 := by rw [Ideal.span_mul_span]
    _ = Ideal.span (genP2 * genP2 * genP2) := by rw [Ideal.span_mul_span]

-- ============================================================================
-- Кубические мономы 2³, 2²ω, 2ω², ω³ принадлежат (2 − ω) = span {α}
-- ============================================================================

/-- 8 ∈ span{α} -/
lemma mem_span_alpha_eight : (8 : 𝓞 K23) ∈
    Ideal.span ({(2 : 𝓞 K23) - omega23_int} : Set (𝓞 K23)) := by
  rw [Ideal.mem_span_singleton']
  exact ⟨1 + omega23_int, alpha_int_one_add_mul⟩

/-- 4ω ∈ span{α} -/
lemma mem_span_alpha_four_omega : (4 : 𝓞 K23) * omega23_int ∈
    Ideal.span ({(2 : 𝓞 K23) - omega23_int} : Set (𝓞 K23)) := by
  rw [Ideal.mem_span_singleton']
  exact ⟨omega23_int - 3, alpha_int_omega_sub_three_mul⟩

/-- 2ω² ∈ span{α} -/
lemma mem_span_alpha_two_omega_sq : (2 : 𝓞 K23) * omega23_int ^ 2 ∈
    Ideal.span ({(2 : 𝓞 K23) - omega23_int} : Set (𝓞 K23)) := by
  rw [Ideal.mem_span_singleton']
  exact ⟨-(omega23_int + 3), alpha_int_neg_omega_add_three_mul⟩

/-- ω³ ∈ span{α} -/
lemma mem_span_alpha_omega_cube : omega23_int ^ 3 ∈
    Ideal.span ({(2 : 𝓞 K23) - omega23_int} : Set (𝓞 K23)) := by
  rw [Ideal.mem_span_singleton']
  exact ⟨(3 : 𝓞 K23) - 2 * omega23_int, alpha_int_three_sub_two_omega_mul⟩

/-- произведение любых трёх элементов из {2, ω} лежит в span{α}, α = 2 - ω -/
lemma prod_three_gen_mem_span_alpha {x y v : 𝓞 K23}
    (hx : x = (2 : 𝓞 K23) ∨ x = omega23_int)
    (hy : y = (2 : 𝓞 K23) ∨ y = omega23_int)
    (hv : v = (2 : 𝓞 K23) ∨ v = omega23_int) :
    x * y * v ∈ Ideal.span ({(2 : 𝓞 K23) - omega23_int} : Set (𝓞 K23)) := by
  rcases hx with hx2 | hxw
  · rcases hy with hy2 | hyw
    · rcases hv with hv2 | hvw
      · rw [hx2, hy2, hv2]
        rw [Ideal.mem_span_singleton']
        exact ⟨1 + omega23_int, by
          rw [alpha_int_one_add_mul]
          ring⟩
      · rw [hx2, hy2, hvw]
        rw [Ideal.mem_span_singleton']
        exact ⟨omega23_int - 3, by
          rw [alpha_int_omega_sub_three_mul]
          ring⟩
    · rcases hv with hv2 | hvw
      · rw [hx2, hyw, hv2]
        rw [Ideal.mem_span_singleton']
        exact ⟨omega23_int - 3, by
          rw [alpha_int_omega_sub_three_mul]
          ring⟩
      · rw [hx2, hyw, hvw]
        rw [Ideal.mem_span_singleton']
        exact ⟨-(omega23_int + 3), by
          rw [alpha_int_neg_omega_add_three_mul]
          ring⟩
  · rcases hy with hy2 | hyw
    · rcases hv with hv2 | hvw
      · rw [hxw, hy2, hv2]
        rw [Ideal.mem_span_singleton']
        exact ⟨omega23_int - 3, by
          rw [alpha_int_omega_sub_three_mul]
          ring⟩
      · rw [hxw, hy2, hvw]
        rw [Ideal.mem_span_singleton']
        exact ⟨-(omega23_int + 3), by
          rw [alpha_int_neg_omega_add_three_mul]
          ring⟩
    · rcases hv with hv2 | hvw
      · rw [hxw, hyw, hv2]
        rw [Ideal.mem_span_singleton']
        exact ⟨-(omega23_int + 3), by
          rw [alpha_int_neg_omega_add_three_mul]
          ring⟩
      · rw [hxw, hyw, hvw]
        rw [Ideal.mem_span_singleton']
        exact ⟨(3 : 𝓞 K23) - 2 * omega23_int, by
          rw [alpha_int_three_sub_two_omega_mul]
          ring⟩

/-- P2³ ≤ span{2 - ω} -/
lemma P2_cube_le_span_alpha :
    P2 ^ 3 ≤ Ideal.span ({(2 : 𝓞 K23) - omega23_int} : Set (𝓞 K23)) := by
  rw [P2_cube_eq_span_gen_triples]
  rw [Ideal.span_le]
  intro t ht
  rcases (Set.mem_mul.mp ht) with ⟨u, hu, v, hv, rfl⟩
  rcases (Set.mem_mul.mp hu) with ⟨x, hx, y, hy, rfl⟩
  simp only [genP2, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hv
  exact prod_three_gen_mem_span_alpha hx hy hv

-- ============================================================================
-- α = 2 - ω ∈ P2³ и обратное включение
-- ============================================================================

/-- α = 2 - ω ∈ P2³ (так как α = 2³ + 2²ω + ω³) -/
lemma alpha_mem_P2_cube : (2 : 𝓞 K23) - omega23_int ∈ P2 ^ 3 := by
  have h1 : (2 : 𝓞 K23) ^ 3 ∈ P2 ^ 3 := Ideal.pow_mem_pow two_mem_P2 3
  have h2 : (2 : 𝓞 K23) ^ 2 * omega23_int ∈ P2 ^ 3 := by
    have h2' : (2 : 𝓞 K23) ^ 2 ∈ P2 ^ 2 := Ideal.pow_mem_pow two_mem_P2 2
    rw [P2_pow_sq_mul]
    exact Ideal.mul_mem_mul h2' omega_mem_P2
  have h3 : omega23_int ^ 3 ∈ P2 ^ 3 := Ideal.pow_mem_pow omega_mem_P2 3
  rw [alpha_int_cube_decomp]
  exact Ideal.add_mem _ (Ideal.add_mem _ h1 h2) h3

/-- span{2 - ω} ≤ P2³ -/
lemma span_alpha_le_P2_cube :
    Ideal.span ({(2 : 𝓞 K23) - omega23_int} : Set (𝓞 K23)) ≤ P2 ^ 3 := by
  rw [Ideal.span_le]
  intro x hx
  have hxeq : x = (2 : 𝓞 K23) - omega23_int := by simpa using hx
  rw [hxeq]
  exact alpha_mem_P2_cube

/-- P2³ = (2 - ω), главный идеал -/
lemma P2_cube_eq_span_alpha :
    Ideal.span ({(2 : 𝓞 K23) - omega23_int} : Set (𝓞 K23)) = P2 ^ 3 := by
  exact le_antisymm span_alpha_le_P2_cube P2_cube_le_span_alpha

/-- P2³ главный (порождён 2 - ω) -/
lemma P2_cube_principal : (P2 ^ 3 : Ideal (𝓞 K23)).IsPrincipal := by
  refine ⟨(2 : 𝓞 K23) - omega23_int, ?_⟩
  exact P2_cube_eq_span_alpha.symm

-- ============================================================================
-- P2³ ≠ 0 (по absNorm) и класс [P2]³ = 1
-- ============================================================================

/-- P2³ ненулевой как элемент моноида ненулевых идеалов -/
lemma P2_cube_mem_nonZeroDivisors : P2 ^ 3 ∈ nonZeroDivisors (Ideal (𝓞 K23)) := by
  rw [← Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors]
  rw [map_pow, P2_absNorm_two]
  norm_num

/-- равенство в моноиде ненулевых идеалов: ⟨P2,h⟩³ = ⟨P2³, mem⟩ -/
lemma P2_submonoid_pow_three :
    (⟨P2, P2_mem_nonZeroDivisors⟩ : nonZeroDivisors (Ideal (𝓞 K23))) ^ 3 =
      ⟨P2 ^ 3, P2_cube_mem_nonZeroDivisors⟩ := by
  apply Subtype.ext
  simp [P2_pow_three]

/-- [P2³] = 1 в группе классов (P2³ главный) -/
lemma mk0_P2_cube_one :
    ClassGroup.mk0 ⟨P2 ^ 3, P2_cube_mem_nonZeroDivisors⟩ = 1 := by
  rw [ClassGroup.mk0_eq_one_iff (hI := P2_cube_mem_nonZeroDivisors)]
  exact P2_cube_principal

/-- [P2]³ = 1 в группе классов (по map_pow: [P2³] = [P2]³) -/
lemma mk0_P2_pow_three_eq_one :
    ClassGroup.mk0 ⟨P2, P2_mem_nonZeroDivisors⟩ ^ 3 = 1 := by
  rw [← map_pow]
  rw [P2_submonoid_pow_three]
  exact mk0_P2_cube_one

end WitnessP23
