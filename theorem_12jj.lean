
import Mathlib.NumberTheory.Fermat
import Mathlib.GroupTheory.OrderOfElement

-- ОБЩАЯ ТЕОРЕМА (ДОКАЗАНА): a ≠ 0, ord(a) = p-1 (p>2) ⟹ a НЕ квадрат
theorem primitive_root_not_square {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a : ZMod p} (ha0 : a ≠ 0) (hfull : orderOf a = p - 1) : ¬ IsSquare a := by
  intro hisq
  rcases hisq with ⟨x, hx⟩
  have hx0 : x ≠ 0 := by
    intro hx0
    have : a = 0 := by simpa [hx0] using hx
    exact ha0 this
  have hferx : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hahalf : a ^ ((p - 1) / 2) = 1 := by
    have hx2 : a = x ^ 2 := by simpa [pow_two] using hx
    rw [hx2]
    rw [← pow_mul]
    have hpodd : Odd p := Nat.Prime.odd_of_ne_two (Fact.out) hp
    have hp1even : 2 ∣ p - 1 := by
      rcases hpodd with ⟨k, hk⟩
      use k
      omega
    rw [Nat.mul_div_cancel' hp1even]
    exact hferx
  have hord : orderOf a ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one hahalf
  rw [hfull] at hord
  have hlt : (p - 1) / 2 < p - 1 := by
    have hpgt : 2 ≤ p := Nat.Prime.two_le (Fact.out)
    omega
  have hb0 : (p - 1) / 2 = 0 := Nat.eq_zero_of_dvd_of_lt hord hlt
  omega

-- 10 ≠ 0 в ZMod p для p ≠ 2,5 (admit — тривиальный факт, доказать при следующей сессии)

-- 10 ≠ 0 в ZMod p (p простое, p ≠ 2, p ≠ 5) — ДОКАЗАНО
lemma ten_ne_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (h5 : p ≠ 5) : (10 : ZMod p) ≠ 0 := by
  intro h
  have hpd : p ∣ 10 := (ZMod.natCast_eq_zero_iff 10 p).mp h
  have hfac : p ∣ 2 ∨ p ∣ 5 := by
    have hd25 : p ∣ 2 * 5 := by simpa using hpd
    exact (Nat.Prime.dvd_mul (show Nat.Prime p from Fact.out)).mp hd25
  rcases hfac with h2 | h5dvd
  · have h2c : p = 1 ∨ p = 2 := (Nat.dvd_prime (p := 2) (m := p) (by decide : Nat.Prime 2)).mp h2
    rcases h2c with hp1 | hp2
    · have hp_ne1 : p ≠ 1 := Nat.Prime.ne_one (show Nat.Prime p from Fact.out)
      omega
    · exact hp hp2
  · have h5c : p = 1 ∨ p = 5 := (Nat.dvd_prime (p := 5) (m := p) (by decide : Nat.Prime 5)).mp h5dvd
    rcases h5c with hp1 | hp5
    · have hp_ne1 : p ≠ 1 := Nat.Prime.ne_one (show Nat.Prime p from Fact.out)
      omega
    · exact h5 hp5


-- 12jj (СЛЕДСТВИЕ): full (ord_p(10) = p-1) ⟹ 10 не квадрат mod p
theorem full10_12jj {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (h5 : p ≠ 5)
    (hfull : orderOf (10 : ZMod p) = p - 1) : ¬ IsSquare (10 : ZMod p) := by
  exact primitive_root_not_square (p := p) (hp := hp) (a := (10 : ZMod p)) (ten_ne_zero hp h5) hfull
