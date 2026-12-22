import eb8_crt

set_option maxHeartbeats 1600000
set_option maxRecDepth 60000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

noncomputable section

open scoped BigOperators

namespace BerndtPilot12Probe

open GiriFreq

-- A. Арифметика делений (omega с div/mod по литералу 8)

example (p : ℕ) (hp8 : p % 8 = 3) : 8 * (5 * p / 8 + 1) = 1 + 5 * p := by omega

example (p : ℕ) (hp8 : p % 8 = 3) : 8 * (7 * p / 8 + 1) = 3 + 7 * p := by omega

example (p : ℕ) (hp8 : p % 8 = 3) : 8 * (p / 8 + 1) = 5 + 1 * p := by omega

example (p : ℕ) (hp8 : p % 8 = 3) : 8 * (3 * p / 8 + 1) = 7 + 3 * p := by omega

-- B. Γ ↔ γ

lemma Gamma_eq_gamma_div (p b k : ℕ) [Fact p.Prime] :
    Eb8Crt.Gamma p (k * p / b + 1) = GiriFreq.gamma p b k := by
  unfold Eb8Crt.Gamma GiriFreq.gamma
  rw [Eb8Crt.range_eq_insert_Icc (k * p / b + 1)
    (Nat.succ_le_succ (Nat.zero_le (k * p / b)))]
  rw [Finset.sum_insert (by simp), Eb8Crt.chi_zero p, zero_add]
  rw [Nat.add_sub_cancel]

example (p : ℕ) [Fact p.Prime] : Eb8Crt.Gamma p (p / 8 + 1) = GiriFreq.gamma p 8 1 := by
  simpa using Gamma_eq_gamma_div p 8 1

-- C. Обобщённая KEY-лемма: 8m = a + c·p

lemma key_gen (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a m c : ℕ) (hm : 8 * m = a + c * p) :
    (∑ t ∈ Finset.range p, GiriFreq.chi p (8 * t + a) * ((8 * t + a : ℕ) : ℤ))
      = 8 * GiriFreq.chi p 8 * (GiriFreq.BchiSum p + (p : ℤ) * Eb8Crt.Gamma p m) := by
  have hlin : ∀ t, 8 * (t + m) = c * p + (8 * t + a) := by
    intro t
    have h1 : 8 * (t + m) = 8 * t + 8 * m := by ring
    rw [h1, hm]
    ring
  have hmod : ∀ t, GiriFreq.chi p (8 * t + a) = GiriFreq.chi p (8 * (t + m)) := by
    intro t
    unfold GiriFreq.chi
    rw [legendreSym.mod p ((8 * t + a : ℕ) : ℤ),
      legendreSym.mod p ((8 * (t + m) : ℕ) : ℤ)]
    congr 1
    rw [← Int.natCast_emod (8 * t + a) p, ← Int.natCast_emod (8 * (t + m)) p]
    congr 1
    rw [hlin t, Nat.add_comm (c * p) (8 * t + a)]
    exact (Nat.add_mul_mod_self_right (8 * t + a) c p).symm
  have hweight : ∀ t, ((8 * t + a : ℕ) : ℤ) = ((8 * (t + m) : ℕ) : ℤ) - ((c * p : ℕ) : ℤ) := by
    intro t
    have hZ : ((8 * (t + m) : ℕ) : ℤ) = ((c * p : ℕ) : ℤ) + ((8 * t + a : ℕ) : ℤ) := by
      rw [← Nat.cast_add, ← hlin t]
    linarith
  have hmul8 : ∀ s : ℕ, GiriFreq.chi p (8 * s) = GiriFreq.chi p 8 * GiriFreq.chi p s := by
    intro s
    unfold GiriFreq.chi
    push_cast
    rw [legendreSym.mul]
  have hterm : ∀ t, GiriFreq.chi p (8 * t + a) * ((8 * t + a : ℕ) : ℤ)
      = 8 * GiriFreq.chi p 8 * (GiriFreq.chi p (t + m) * ((t + m : ℕ) : ℤ))
        - GiriFreq.chi p 8 * ((c * p : ℕ) : ℤ) * GiriFreq.chi p (t + m) := by
    intro t
    rw [hmod t, hweight t, hmul8 (t + m)]
    push_cast
    ring
  calc (∑ t ∈ Finset.range p, GiriFreq.chi p (8 * t + a) * ((8 * t + a : ℕ) : ℤ))
      = ∑ t ∈ Finset.range p,
          (8 * GiriFreq.chi p 8 * (GiriFreq.chi p (t + m) * ((t + m : ℕ) : ℤ))
            - GiriFreq.chi p 8 * ((c * p : ℕ) : ℤ) * GiriFreq.chi p (t + m)) :=
        Finset.sum_congr rfl (fun t _ => hterm t)
    _ = 8 * GiriFreq.chi p 8
          * (∑ t ∈ Finset.range p, GiriFreq.chi p (t + m) * ((t + m : ℕ) : ℤ))
        - GiriFreq.chi p 8 * ((c * p : ℕ) : ℤ)
          * (∑ t ∈ Finset.range p, GiriFreq.chi p (t + m)) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = 8 * GiriFreq.chi p 8 * (GiriFreq.BchiSum p + (p : ℤ) * Eb8Crt.Gamma p m)
        - GiriFreq.chi p 8 * ((c * p : ℕ) : ℤ) * 0 := by
        rw [Eb8Crt.chi_shift_mul p hp2 m, Eb8Crt.chi_shift_zero p hp2 m]
    _ = 8 * GiriFreq.chi p 8 * (GiriFreq.BchiSum p + (p : ℤ) * Eb8Crt.Gamma p m) := by ring

end BerndtPilot12Probe
