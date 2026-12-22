#!/usr/bin/env python3
"""tmp_b6_fix1.py — правки berndt_pilot6.lean после первого полного прогона."""
import sys

PATH = '/home/cc/src/wmw/ath/lean/berndt_pilot6.lean'
t = open(PATH, encoding='utf-8').read()


def rep(old, new, n=1):
    global t
    c = t.count(old)
    assert c == n, ('COUNT MISMATCH %d != %d for: %r' % (c, n, old[:80]))
    t = t.replace(old, new)


# (a) prime_coprime_two
rep("  · exact Nat.odd_iff.mp h", "  · exact h", 1)

# (b) not_two_dvd_of_ne — правильная ориентация dvd_iff_eq
rep("""lemma not_two_dvd_of_ne (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) : ¬ (2 ∣ p) := by
  intro hd
  exact h2 ((Nat.Prime.dvd_iff_eq (by norm_num : Nat.Prime 2)
    (Fact.out : p.Prime).ne_one).mp hd).symm""",
"""lemma not_two_dvd_of_ne (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) : ¬ (2 ∣ p) := by
  intro hd
  exact h2 ((Nat.Prime.dvd_iff_eq (Fact.out : p.Prime)
    (by norm_num : (2 : ℕ) ≠ 1)).mp hd)""")

# (c) not_dvd_two_of_ne
rep("""lemma not_dvd_two_of_ne (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) : ¬ (p ∣ 2) := by
  intro hd
  exact h2 ((Nat.Prime.dvd_iff_eq (Fact.out : p.Prime)
    (by norm_num : (2 : ℕ) ≠ 1)).mp hd)""",
"""lemma not_dvd_two_of_ne (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) : ¬ (p ∣ 2) := by
  intro hd
  exact h2 ((Nat.Prime.dvd_iff_eq (by norm_num : Nat.Prime 2)
    (Fact.out : p.Prime).ne_one).mp hd).symm""")

# (d) not_dvd_five_of_ne + новый not_five_dvd_of_ne
rep("""lemma not_dvd_five_of_ne (p : ℕ) [Fact p.Prime] (h5 : p ≠ 5) : ¬ (p ∣ 5) := by
  intro hd
  exact h5 ((Nat.Prime.dvd_iff_eq (Fact.out : p.Prime)
    (by norm_num : (5 : ℕ) ≠ 1)).mp hd)""",
"""lemma not_dvd_five_of_ne (p : ℕ) [Fact p.Prime] (h5 : p ≠ 5) : ¬ (p ∣ 5) := by
  intro hd
  exact h5 ((Nat.Prime.dvd_iff_eq (by norm_num : Nat.Prime 5)
    (Fact.out : p.Prime).ne_one).mp hd).symm

/-- `¬ 5 ∣ p` для простого p ≠ 5. -/
lemma not_five_dvd_of_ne (p : ℕ) [Fact p.Prime] (h5 : p ≠ 5) : ¬ (5 ∣ p) := by
  intro hd
  exact h5 ((Nat.Prime.dvd_iff_eq (Fact.out : p.Prime)
    (by norm_num : (5 : ℕ) ≠ 1)).mp hd)""")

# (e) prime_coprime_five
rep("""lemma prime_coprime_five (p : ℕ) [Fact p.Prime] (h5 : p ≠ 5) : Nat.Coprime p 5 := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)]
  intro hd
  exact h5 ((Nat.Prime.dvd_iff_eq (p := 5) (a := p) (by norm_num : Nat.Prime 5)
    (Fact.out : p.Prime).ne_one).mp hd).symm""",
"""lemma prime_coprime_five (p : ℕ) [Fact p.Prime] (h5 : p ≠ 5) : Nat.Coprime p 5 := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)]
  intro hd
  exact h5 ((Nat.Prime.dvd_iff_eq (Fact.out : p.Prime)
    (by norm_num : (5 : ℕ) ≠ 1)).mp hd)""")

# (f) chiP_five_swap: нужна ¬5∣p
rep("chiP_sq_one 5 (not_dvd_five_of_ne p hp5)", "chiP_sq_one 5 (not_five_dvd_of_ne p hp5)", 1)

# (g) chi8C_p_three / chi8C_p_seven: rw уже закрывает цель
rep("(ZMod.natCast_eq_natCast_iff' p 3 8).mpr (by rw [hp8]; norm_num)",
    "(ZMod.natCast_eq_natCast_iff' p 3 8).mpr (by rw [hp8]; try norm_num)", 1)
rep("(ZMod.natCast_eq_natCast_iff' p 7 8).mpr (by rw [hp8]; norm_num)",
    "(ZMod.natCast_eq_natCast_iff' p 7 8).mpr (by rw [hp8]; try norm_num)", 1)

# (h) EB2/EB4/EB5: использовать аббревиатуры (чтобы rw лифтов совпадал)
rep("* VarianceTh2.BchiPsi p 2 (OctalSpike.chiP p) (1 : MulChar (ZMod 2) ℂ))",
    "* BchiPsi2_zero p)", 1)
rep("* VarianceTh2.BchiPsi p 4 (OctalSpike.chiP p) (1 : MulChar (ZMod 4) ℂ))",
    "* BchiPsi4_zero p)", 1)
rep("* VarianceTh2.BchiPsi p 5 (OctalSpike.chiP p) (1 : MulChar (ZMod 5) ℂ)",
    "* BchiPsi5_zero p", 3)
rep("* VarianceTh2.BchiPsi p 5 (OctalSpike.chiP p) (OctalSpike.chiP 5))",
    "* BerndtPilot4.BchiPsi5 p)", 3)

# (i) h88: порядок rw (chi8C_mul до нормализации 1*p)
rep("rw [Nat.one_mul, chi8C_mul, chi8C_one, chi8C_p_three p hp8]",
    "rw [chi8C_mul, chi8C_one, chi8C_p_three p hp8]", 1)
rep("rw [Nat.one_mul, chi8C_mul, chi8C_one, chi8C_p_seven p hp8]",
    "rw [chi8C_mul, chi8C_one, chi8C_p_seven p hp8]", 1)

# (j) hp5: не ссылаться на p после rintro rfl (4 места)
rep("  have hp5 : p ≠ 5 := by rintro rfl; norm_num at (Fact.out : p % 4 = 3)",
    "  have hp3' : p % 4 = 3 := Fact.out\n  have hp5 : p ≠ 5 := by rintro rfl; norm_num at hp3'", 4)

# (k) гамма-леммы: направление каста ℚ→ℂ и rw [key] вместо [← key]
for num in ["10 1", "10 3", "5 1", "5 2", "8 1", "8 3"]:
    old = "[show (GiriFreq.gamma p %s : ℂ) = ((GiriFreq.gamma p %s : ℚ) : ℂ) by" % (num, num)
    new = "[show ((GiriFreq.gamma p %s : ℚ) : ℂ) = (GiriFreq.gamma p %s : ℂ) by" % (num, num)
    c = t.count(old)
    assert c >= 1, ('gamma pattern missing: %s (%d)' % (num, c))
    t = t.replace(old, new)
rep(", ← key]", ", key]", 8)

open(PATH, 'w', encoding='utf-8').write(t)
print('OK: all replacements applied')
