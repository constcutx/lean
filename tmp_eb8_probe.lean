import k2p_th3_close2

/-! tmp_eb8_probe.lean — isolated check of the `chi_add_mul_p` fix (EB8 attack §1). -/

-- Variant A: explicit `p` argument of `legendreSym.mod`
example (p : ℕ) [Fact p.Prime] (x t : ℕ) : GiriFreq.chi p (x + p * t) = GiriFreq.chi p x := by
  unfold GiriFreq.chi
  rw [legendreSym.mod p ((x + p * t : ℕ) : ℤ), legendreSym.mod p (x : ℤ)]
  congr 1
  rw [← Int.natCast_emod (x + p * t) p, ← Int.natCast_emod x p]
  congr 1
  exact Nat.add_mul_mod_self_left x p t
