/-
  variance_th1q.lean — VARIANCE-TH1Q: замыкание входа `VarianceFinal.th1Q_goal`
  (дедекиндова часть дисперсии цифр периода 1/p, случай q = 2, p ≡ 3 mod 4).

  Проект ath/lean, Lean 4.34.0-rc2, mathlib @ 5aedf732.  Namespace VarianceTh1Q.

  ГЛАВНЫЙ РЕЗУЛЬТАТ: `th1Q_proof : VarianceFinal.th1Q_goal`, откуда

      variance_th1_goal_unconditional : VarianceStart.variance_th1_goal

  — Теорема 1 статьи [A] (arXiv:2601.08416) для q = 2 доказана БЕЗУСЛОВНО
  (вместе с уже доказанным тождеством остатков `two_mul_giri_R_q2`).

  СТРУКТУРА ДОКАЗАТЕЛЬСТВА (все шаги элементарные; эмпирика — python/Fraction,
  сверено для p = 7, 11, 31, 43, 151 и др.):

  Обозначения: T = {1,…,p−1}, rho k = (b·k) mod p, qd k = ⌊b·k/p⌋,
  A = Σ_{k∈T} ⌊b·k/p⌋² (полная сумма квадратов неполных частных).

  §1: rho — перестановка T (при p ∤ b); Σ f(rho k) = Σ f(k).
  §2: saw-значения + КЛАССИЧЕСКАЯ ФОРМУЛА:
        A = (b²+1)(p−1)(2p−1)/(6p) − 2b·s(b,p) − b(p−1)/2,
      где s(b,p) = DedekindStart.dedekindSum b p; вывод — через тождество
      Σ_{k∈T} k·(bk mod p) = p²·s(b,p) + p²(p−1)/4 (это ровно определение s).
  §3: разбиение T = QR ⊔ (p − QR) при p ≡ 3 mod 4 (используем: −1 ∉ ⟨b⟩,
      ибо l = (p−1)/2 нечётно) даёт  A = 2Q − 2(b−1)S + l(b−1)².
  §4: взаимность Дедекинда переводит s(b,p) в s(p,b) — появляется T(b,p);
      вместе с уже доказанным 2S = (b−1)(l − h₋) алгебра даёт
      Q = l·T(b,p) + (b−1)²(l − 2h₋)/4.

  ВСЁ 0 sorry, rc=0.
-/

import Mathlib
import variance_final

noncomputable section

open scoped BigOperators

namespace VarianceTh1Q

set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

/-! ## §0. Обозначения -/

/-- `rho p b k = (b·k) mod p` — вычет произведения. -/
def rho (p b k : ℕ) : ℕ := (b * k) % p

/-- `qd p b k = ⌊b·k/p⌋` — неполное частное. -/
def qd (p b k : ℕ) : ℕ := (b * k) / p

/-- `Tset p = {1, …, p−1}` — полный набор ненулевых вычетов. -/
def Tset (p : ℕ) : Finset ℕ := Finset.Icc 1 (p - 1)

/-- `Asum p b = Σ_{k=1}^{p−1} ⌊b·k/p⌋²` (в ℚ). -/
def Asum (p b : ℕ) : ℚ := ∑ k ∈ Tset p, ((qd p b k : ℚ)) ^ 2

lemma mem_Tset {p k : ℕ} : k ∈ Tset p ↔ 1 ≤ k ∧ k ≤ p - 1 := by
  simp [Tset]

lemma lt_of_mem_Tset {p k : ℕ} [Fact p.Prime] (hk : k ∈ Tset p) : k < p := by
  have h2 := (mem_Tset.mp hk).2
  have hp1 := (Fact.out : p.Prime).one_le
  omega

lemma pos_of_mem_Tset {p k : ℕ} (hk : k ∈ Tset p) : 0 < k := by
  have h1 := (mem_Tset.mp hk).1
  omega

/-! ## §1. Вычеты `rho`: ненулевые и образуют перестановку `Tset p` -/

lemma hb0_of_coprime {p b : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p) :
    (b : ZMod p) ≠ 0 := by
  intro hz
  have hd : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp hz
  have h1 : p ∣ Nat.gcd b p := Nat.dvd_gcd hd (dvd_refl p)
  rw [hcop.gcd_eq_one] at h1
  have h2 : p ≤ 1 := Nat.le_of_dvd (by norm_num) h1
  have h3 : 2 ≤ p := (Fact.out : p.Prime).two_le
  omega

lemma one_le_of_coprime {p b : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p) : 1 ≤ b := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    have h := hcop.gcd_eq_one
    rw [Nat.gcd_zero_left] at h
    have := (Fact.out : p.Prime).two_le
    omega
  · exact hb

lemma rho_ne_zero {p b k : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hk : k ∈ Tset p) : rho p b k ≠ 0 := by
  unfold rho
  intro h
  have hd : p ∣ b * k := Nat.dvd_of_mod_eq_zero h
  rcases (Fact.out : p.Prime).dvd_mul.mp hd with hb | hk'
  · exact hb0_of_coprime hcop ((ZMod.natCast_eq_zero_iff b p).mpr hb)
  · have hklt : k < p := lt_of_mem_Tset hk
    have hkpos : 0 < k := pos_of_mem_Tset hk
    have h0 : k = 0 := Nat.eq_zero_of_dvd_of_lt hk' hklt
    omega

lemma rho_mem {p b k : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hk : k ∈ Tset p) : rho p b k ∈ Tset p := by
  have hz := rho_ne_zero hcop hk
  have hlt : rho p b k < p := by
    unfold rho; exact Nat.mod_lt _ (Fact.out : p.Prime).pos
  rw [mem_Tset]
  omega

lemma rho_injOn {p b : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p) :
    Set.InjOn (rho p b) ↑(Tset p) := by
  intro k1 hk1 k2 hk2 h
  have hb0 := hb0_of_coprime (p := p) (b := b) hcop
  have hmod : (b * k1) % p = (b * k2) % p := h
  have hcast : ((b * k1 : ℕ) : ZMod p) = ((b * k2 : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' (b * k1) (b * k2) p).mpr hmod
  push_cast at hcast
  have hk : (k1 : ZMod p) = (k2 : ZMod p) := mul_left_cancel₀ hb0 hcast
  have hval := congrArg ZMod.val hk
  have h1 : k1 < p := lt_of_mem_Tset hk1
  have h2 : k2 < p := lt_of_mem_Tset hk2
  rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval

lemma rho_image_eq {p b : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p) :
    (Tset p).image (rho p b) = Tset p := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · rintro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    exact rho_mem hcop hk
  · rw [Finset.card_image_of_injOn (rho_injOn (p := p) (b := b) hcop)]

lemma sum_rho_reindex {p b : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p) (f : ℕ → ℚ) :
    ∑ k ∈ Tset p, f (rho p b k) = ∑ k ∈ Tset p, f k := by
  calc ∑ k ∈ Tset p, f (rho p b k)
      = ∑ x ∈ (Tset p).image (rho p b), f x :=
        (Finset.sum_image (rho_injOn (p := p) (b := b) hcop)).symm
    _ = ∑ x ∈ Tset p, f x := by rw [rho_image_eq (p := p) (b := b) hcop]

/-! ## §2. Значения `saw` и классическая формула для полной суммы `A` -/

lemma saw_k_eq {p k : ℕ} [Fact p.Prime] (hk : k ∈ Tset p) :
    DedekindStart.saw p (k : ℤ) = (k : ℚ) / (p : ℚ) - 1 / 2 := by
  exact DedekindStart.saw_n_cast p k (pos_of_mem_Tset hk)
    (lt_of_mem_Tset hk)

lemma saw_bk_eq {p b k : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hk : k ∈ Tset p) :
    DedekindStart.saw p ((b : ℤ) * (k : ℤ)) = (rho p b k : ℚ) / (p : ℚ) - 1 / 2 := by
  have hz : rho p b k ≠ 0 := rho_ne_zero hcop hk
  have hlt : rho p b k < p := by
    unfold rho; exact Nat.mod_lt _ (Fact.out : p.Prime).pos
  have hcast : (b : ℤ) * (k : ℤ) = ((b * k : ℕ) : ℤ) := by push_cast; ring
  rw [hcast]
  have hdecomp : ((b * k : ℕ) : ℤ)
      = (rho p b k : ℤ) + (p : ℤ) * (((b * k) / p : ℕ) : ℤ) := by
    have h := Nat.div_add_mod (b * k) p
    have h' : (p : ℤ) * (((b * k) / p : ℕ) : ℤ) + (((b * k) % p : ℕ) : ℤ)
        = ((b * k : ℕ) : ℤ) := by
      exact_mod_cast h
    unfold rho
    linarith
  rw [hdecomp, DedekindStart.saw_add_mul]
  exact DedekindStart.saw_n_cast p (rho p b k) (by omega) hlt

/-- **Мост к дедекиндовой сумме:**
`Σ_{k=1}^{p−1} k·(bk mod p) = p²·s(b,p) + p²(p−1)/4`. -/
lemma dedekind_bridge {p b : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p) :
    (∑ k ∈ Tset p, (k : ℚ) * (rho p b k : ℚ))
      = (p : ℚ) ^ 2 * DedekindStart.dedekindSum (b : ℤ) (p : ℤ)
        + (p : ℚ) ^ 2 * ((p : ℚ) - 1) / 4 := by
  have hp := (Fact.out : p.Prime)
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hsumk : (∑ k ∈ Tset p, (k : ℚ)) = (p : ℚ) * ((p : ℚ) - 1) / 2 :=
    DedekindStart.sum_icc_pred_id p hp.one_le
  have hsumrho : (∑ k ∈ Tset p, (rho p b k : ℚ)) = (p : ℚ) * ((p : ℚ) - 1) / 2 := by
    rw [sum_rho_reindex (p := p) (b := b) hcop (fun x => (x : ℚ)), hsumk]
  have hcard : (((Tset p).card : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [Tset, DedekindStart.card_Icc_one, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hs : DedekindStart.dedekindSum (b : ℤ) (p : ℤ)
      = ∑ k ∈ Tset p,
          ((k : ℚ) / (p : ℚ) - 1 / 2) * ((rho p b k : ℚ) / (p : ℚ) - 1 / 2) := by
    rw [DedekindStart.dedekindSum, Int.toNat_natCast]
    exact Finset.sum_congr rfl (fun k hk => by rw [saw_k_eq hk, saw_bk_eq hcop hk])
  have hsum1 : (∑ k ∈ Tset p,
        ((k : ℚ) / (p : ℚ) - 1 / 2) * ((rho p b k : ℚ) / (p : ℚ) - 1 / 2))
      = (1 / (p : ℚ) ^ 2) * (∑ k ∈ Tset p, (k : ℚ) * (rho p b k : ℚ))
        - (1 / (2 * (p : ℚ))) * ((∑ k ∈ Tset p, (k : ℚ))
            + (∑ k ∈ Tset p, (rho p b k : ℚ)))
        + ((p : ℚ) - 1) / 4 := by
    calc (∑ k ∈ Tset p,
          ((k : ℚ) / (p : ℚ) - 1 / 2) * ((rho p b k : ℚ) / (p : ℚ) - 1 / 2))
        = ∑ k ∈ Tset p, ((1 / (p : ℚ) ^ 2) * ((k : ℚ) * (rho p b k : ℚ))
            - (1 / (2 * (p : ℚ))) * ((k : ℚ) + (rho p b k : ℚ)) + 1 / 4) :=
          Finset.sum_congr rfl (fun k _ => by ring)
      _ = (1 / (p : ℚ) ^ 2) * (∑ k ∈ Tset p, (k : ℚ) * (rho p b k : ℚ))
            - (1 / (2 * (p : ℚ))) * (∑ k ∈ Tset p, ((k : ℚ) + (rho p b k : ℚ)))
            + ∑ k ∈ Tset p, ((1 : ℚ) / 4) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
      _ = (1 / (p : ℚ) ^ 2) * (∑ k ∈ Tset p, (k : ℚ) * (rho p b k : ℚ))
            - (1 / (2 * (p : ℚ))) * ((∑ k ∈ Tset p, (k : ℚ))
              + (∑ k ∈ Tset p, (rho p b k : ℚ)))
            + ((p : ℚ) - 1) / 4 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
          ring
  have hfin : (1 / (p : ℚ) ^ 2) * (∑ k ∈ Tset p, (k : ℚ) * (rho p b k : ℚ))
        - ((p : ℚ) - 1) / 4 = DedekindStart.dedekindSum (b : ℤ) (p : ℤ) := by
    rw [hs, hsum1, hsumk, hsumrho]
    field_simp
    ring
  rw [← hfin]
  field_simp
  ring

/-- `(qd p b k : ℚ) = (b·k − (bk mod p))/p`. -/
lemma qd_eq {p b k : ℕ} (hk : k ∈ Tset p) :
    (qd p b k : ℚ) = ((b : ℚ) * (k : ℚ) - (rho p b k : ℚ)) / (p : ℚ) := by
  have hpQ : (p : ℚ) ≠ 0 := by
    have h1 := (mem_Tset.mp hk).1
    have h2 := (mem_Tset.mp hk).2
    have : 0 < p := by omega
    exact_mod_cast (ne_of_gt this)
  have h := Nat.div_add_mod (b * k) p
  have hq : (p : ℚ) * (qd p b k : ℚ) + (rho p b k : ℚ) = (b : ℚ) * (k : ℚ) := by
    have h' := congrArg (fun n : ℕ => (n : ℚ)) h
    push_cast at h'
    unfold qd rho
    linarith
  rw [eq_div_iff hpQ]
  linarith

lemma Asum_eq (p b : ℕ) :
    Asum p b
      = (1 / (p : ℚ) ^ 2)
        * (∑ k ∈ Tset p, ((b : ℚ) * (k : ℚ) - (rho p b k : ℚ)) ^ 2) := by
  unfold Asum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [qd_eq hk]
  ring

/-- **Классическая формула полной суммы:**
`A = (b²+1)(p−1)(2p−1)/(6p) − 2b·s(b,p) − b(p−1)/2`. -/
lemma Asum_formula {p b : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p) :
    Asum p b = ((b : ℚ) ^ 2 + 1) * ((p : ℚ) - 1) * (2 * (p : ℚ) - 1)
        / (6 * (p : ℚ))
      - 2 * (b : ℚ) * DedekindStart.dedekindSum (b : ℤ) (p : ℤ)
      - (b : ℚ) * ((p : ℚ) - 1) / 2 := by
  have hp := (Fact.out : p.Prime)
  rw [Asum_eq]
  have hsq : (∑ k ∈ Tset p, ((b : ℚ) * (k : ℚ) - (rho p b k : ℚ)) ^ 2)
      = (b : ℚ) ^ 2 * (∑ k ∈ Tset p, (k : ℚ) ^ 2)
        - 2 * (b : ℚ) * (∑ k ∈ Tset p, (k : ℚ) * (rho p b k : ℚ))
        + (∑ k ∈ Tset p, (rho p b k : ℚ) ^ 2) := by
    calc (∑ k ∈ Tset p, ((b : ℚ) * (k : ℚ) - (rho p b k : ℚ)) ^ 2)
        = ∑ k ∈ Tset p, ((b : ℚ) ^ 2 * (k : ℚ) ^ 2
            - 2 * (b : ℚ) * ((k : ℚ) * (rho p b k : ℚ)) + (rho p b k : ℚ) ^ 2) :=
          Finset.sum_congr rfl (fun k _ => by ring)
      _ = (b : ℚ) ^ 2 * (∑ k ∈ Tset p, (k : ℚ) ^ 2)
            - 2 * (b : ℚ) * (∑ k ∈ Tset p, (k : ℚ) * (rho p b k : ℚ))
            + (∑ k ∈ Tset p, (rho p b k : ℚ) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
  rw [hsq, sum_rho_reindex (p := p) (b := b) hcop (fun x => (x : ℚ) ^ 2),
    dedekind_bridge (p := p) (b := b) hcop]
  simp only [Tset]
  rw [DedekindStart.sum_icc_pred_sq p hp.one_le]
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp [hpQ]
  ring

/-! ## §4. Разбиение полного набора вычетов: QR ⊔ (p − QR) -/

/-- При p ≡ 3 (mod 4) равенство `r_i + r_j = p` невозможно: иначе `b^i + b^j = 0`
в `ZMod p`, т.е. `b^i = −b^j`; возведение в нечётную степень `l = (p−1)/2`
даёт `1 = −1` (так как `b^l = 1`), т.е. `2 = 0` в `ZMod p`, что невозможно. -/
lemma r3_add_ne {p b : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (_hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = (p - 1) / 2)
    (i j : ℕ) : ConvS3Real.r3_r p b i + ConvS3Real.r3_r p b j ≠ p := by
  intro hsum
  have hmod : (b : ZMod p) ^ i + (b : ZMod p) ^ j = 0 := by
    have hp0 : (p : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff p p).mpr (dvd_refl p)
    have h1 : ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) = (b : ZMod p) ^ i := by
      unfold ConvS3Real.r3_r
      rw [ZMod.natCast_mod]
      push_cast
      rfl
    have h2 : ((ConvS3Real.r3_r p b j : ℕ) : ZMod p) = (b : ZMod p) ^ j := by
      unfold ConvS3Real.r3_r
      rw [ZMod.natCast_mod]
      push_cast
      rfl
    have h3 : ((ConvS3Real.r3_r p b i + ConvS3Real.r3_r p b j : ℕ) : ZMod p)
        = (p : ZMod p) := by
      rw [hsum]
    push_cast at h3
    rw [h1, h2, hp0] at h3
    simpa using h3
  have hlodd : Odd ((p - 1) / 2) := by rw [Nat.odd_iff]; omega
  have hbl : (b : ZMod p) ^ ((p - 1) / 2) = 1 := by
    rw [← hord]; exact pow_orderOf_eq_one _
  have hxi : ((b : ZMod p) ^ i) ^ ((p - 1) / 2) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hbl, one_pow]
  have hxj : ((b : ZMod p) ^ j) ^ ((p - 1) / 2) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hbl, one_pow]
  have hneg : (b : ZMod p) ^ i = -((b : ZMod p) ^ j) :=
    eq_neg_of_add_eq_zero_left hmod
  have hx : ((b : ZMod p) ^ i) ^ ((p - 1) / 2)
      = (-((b : ZMod p) ^ j)) ^ ((p - 1) / 2) := by rw [hneg]
  rw [neg_pow, Odd.neg_one_pow hlodd, hxj, mul_one, hxi] at hx
  have htwo : (2 : ZMod p) = 0 := by
    have hsum2 : (1 : ZMod p) + 1 = 0 := by
      have := congrArg (fun x : ZMod p => x + 1) hx
      simpa using this
    have h2 : (2 : ZMod p) = (1 : ZMod p) + 1 := by norm_num
    rw [h2]
    exact hsum2
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp htwo
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hp3 : 3 ≤ p := by omega
  omega

lemma qrSet_subset_T {p : ℕ} [Fact p.Prime] :
    VarianceFinal.qrSet p ⊆ Tset p := by
  intro y hy
  unfold VarianceFinal.qrSet at hy
  simp only [Finset.mem_filter, Finset.mem_range] at hy
  obtain ⟨hylt, hchi⟩ := hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, legendreSym.at_zero] at hchi
    exact absurd hchi (by norm_num)
  rw [mem_Tset]
  omega

lemma qr_card {p b : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hp4 : p % 4 = 3)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    (VarianceFinal.qrSet p).card = (p - 1) / 2 := by
  have hb0 := hb0_of_coprime (p := p) (b := b) hcop
  rw [← VarianceFinal.image_r3_r_eq_qrSet p b hp4 hp3 hcop hord]
  rw [Finset.card_image_of_injOn
    (VarianceFinal.r3_r_injOn_range p b ((p - 1) / 2) hb0 hord)]
  simp

lemma neg_injOn {p : ℕ} [Fact p.Prime] :
    Set.InjOn (fun r => p - r) ↑(VarianceFinal.qrSet p) := by
  intro r1 hr1 r2 hr2 h
  have h1 := (mem_Tset.mp (qrSet_subset_T hr1)).2
  have h2 := (mem_Tset.mp (qrSet_subset_T hr2)).2
  have h' : p - r1 = p - r2 := h
  omega

lemma neg_image_card {p b : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hp4 : p % 4 = 3)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    ((VarianceFinal.qrSet p).image (fun r => p - r)).card = (p - 1) / 2 := by
  rw [Finset.card_image_of_injOn (neg_injOn (p := p)),
    qr_card (p := p) (b := b) hp3 hp4 hcop hord]

lemma qr_disjoint {p b : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hp4 : p % 4 = 3)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    Disjoint (VarianceFinal.qrSet p) ((VarianceFinal.qrSet p).image (fun r => p - r)) := by
  rw [Finset.disjoint_left]
  intro x hx hx2
  rw [← VarianceFinal.image_r3_r_eq_qrSet p b hp4 hp3 hcop hord] at hx hx2
  rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.mp hx2 with ⟨r, hr, hrx⟩
  rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
  have hjlt : ConvS3Real.r3_r p b j < p := by
    unfold ConvS3Real.r3_r
    exact Nat.mod_lt _ (Fact.out : p.Prime).pos
  have hsum : ConvS3Real.r3_r p b i + ConvS3Real.r3_r p b j = p := by omega
  exact r3_add_ne hp4 hcop hord i j hsum

lemma qr_union_neg {p b : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hp4 : p % 4 = 3)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    VarianceFinal.qrSet p ∪ (VarianceFinal.qrSet p).image (fun r => p - r) = Tset p := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact qrSet_subset_T hx
    · rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      have hrT : r ∈ Tset p := qrSet_subset_T hr
      have h1 := (mem_Tset.mp hrT).1
      have h2 := (mem_Tset.mp hrT).2
      rw [mem_Tset]
      omega
  · rw [Finset.card_union_of_disjoint (qr_disjoint (p := p) (b := b) hp3 hp4 hcop hord),
      qr_card (p := p) (b := b) hp3 hp4 hcop hord,
      neg_image_card (p := p) (b := b) hp3 hp4 hcop hord, Tset,
      DedekindStart.card_Icc_one]
    have h2l : 2 * ((p - 1) / 2) = p - 1 := by omega
    omega

lemma sum_qr_eq_S {p b : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hp4 : p % 4 = 3)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    (∑ x ∈ VarianceFinal.qrSet p, (qd p b x : ℚ))
      = VarianceStart.digitSum ((p - 1) / 2) (ConvS3Real.r3_d p b) := by
  have hb0 := hb0_of_coprime (p := p) (b := b) hcop
  rw [← VarianceFinal.image_r3_r_eq_qrSet p b hp4 hp3 hcop hord]
  rw [Finset.sum_image (VarianceFinal.r3_r_injOn_range p b ((p - 1) / 2) hb0 hord)]
  rfl

lemma sum_qr_sq_eq_Q {p b : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hp4 : p % 4 = 3)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    (∑ x ∈ VarianceFinal.qrSet p, ((qd p b x : ℚ)) ^ 2)
      = VarianceStart.digitSumSq ((p - 1) / 2) (ConvS3Real.r3_d p b) := by
  have hb0 := hb0_of_coprime (p := p) (b := b) hcop
  rw [← VarianceFinal.image_r3_r_eq_qrSet p b hp4 hp3 hcop hord]
  rw [Finset.sum_image (VarianceFinal.r3_r_injOn_range p b ((p - 1) / 2) hb0 hord)]
  rfl

/-- Комплементарность цифр: для `r ∈ QR` выполнено
`⌊b(p−r)/p⌋ = b − 1 − ⌊br/p⌋` (поскольку `b(p−r) = bp − br`, а `br mod p ≠ 0`). -/
lemma qd_neg {p b : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p) {r : ℕ}
    (hr : r ∈ VarianceFinal.qrSet p) :
    (qd p b (p - r) : ℚ) = ((b : ℚ) - 1) - (qd p b r : ℚ) := by
  have hp := (Fact.out : p.Prime)
  have hb1 : 1 ≤ b := one_le_of_coprime hcop
  have hrT : r ∈ Tset p := qrSet_subset_T hr
  have hr1 : 1 ≤ r := (mem_Tset.mp hrT).1
  have hrp : r ≤ p - 1 := (mem_Tset.mp hrT).2
  have hz : (b * r) % p ≠ 0 := rho_ne_zero hcop hrT
  have hlt : (b * r) % p < p := Nat.mod_lt _ hp.pos
  have hqle : (b * r) / p ≤ b - 1 := by
    have hrlt : r < p := by omega
    have hbr : b * r < b * p := Nat.mul_lt_mul_of_pos_left hrlt (by omega)
    have h := (Nat.div_lt_iff_lt_mul hp.pos).mpr hbr
    omega
  have hdecomp : ((p - (b * r) % p) + p * (b - 1 - (b * r) / p) : ℕ) = b * (p - r) := by
    have hbr : ((b * r : ℕ) : ℤ)
        = (((b * r) / p : ℕ) : ℤ) * (p : ℤ) + (((b * r) % p : ℕ) : ℤ) := by
      have h := Nat.div_add_mod (b * r) p
      have h' : (p : ℤ) * (((b * r) / p : ℕ) : ℤ) + (((b * r) % p : ℕ) : ℤ)
          = ((b * r : ℕ) : ℤ) := by exact_mod_cast h
      linarith
    have hZp : (((p - (b * r) % p) + p * (b - 1 - (b * r) / p) : ℕ) : ℤ)
        = ((b * (p - r) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (le_of_lt hlt),
        Nat.cast_sub hqle, Nat.cast_sub hb1, Nat.cast_one]
      have h2 : ((b * (p - r) : ℕ) : ℤ) = (b : ℤ) * (p : ℤ) - (b : ℤ) * (r : ℤ) := by
        rw [Nat.mul_sub_left_distrib,
          Nat.cast_sub (Nat.mul_le_mul_left b (by omega : r ≤ p))]
        push_cast
        ring
      rw [h2]
      have h3 : (b : ℤ) * (r : ℤ)
          = (((b * r) / p : ℕ) : ℤ) * (p : ℤ) + (((b * r) % p : ℕ) : ℤ) := by
        rw [← hbr]
        push_cast
        ring
      rw [h3]
      push_cast
      ring
    exact_mod_cast hZp
  have hkey : (b * (p - r)) / p = b - 1 - (b * r) / p := by
    rw [← hdecomp]
    rw [Nat.add_mul_div_left (p - (b * r) % p) (b - 1 - (b * r) / p) hp.pos]
    rw [Nat.div_eq_of_lt (by omega : p - (b * r) % p < p)]
    omega
  unfold qd
  rw [hkey]
  have h2 : 1 + (b * r) / p ≤ b := by omega
  rw [show b - 1 - (b * r) / p = b - (1 + (b * r) / p) by omega, Nat.cast_sub h2]
  push_cast
  ring

/-- **Разложение полной суммы `A` по половинкам:**
`A = 2Q − 2(b−1)S + l(b−1)²`, `Q = Σd²`, `S = Σd`, `l = (p−1)/2`. -/
lemma Asum_split {p b : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hp4 : p % 4 = 3)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    Asum p b = 2 * VarianceStart.digitSumSq ((p - 1) / 2) (ConvS3Real.r3_d p b)
      - 2 * ((b : ℚ) - 1) * VarianceStart.digitSum ((p - 1) / 2) (ConvS3Real.r3_d p b)
      + ((((p - 1) / 2 : ℕ)) : ℚ) * ((b : ℚ) - 1) ^ 2 := by
  have hunion := qr_union_neg (p := p) (b := b) hp3 hp4 hcop hord
  have hdisj := qr_disjoint (p := p) (b := b) hp3 hp4 hcop hord
  have hS := sum_qr_eq_S (p := p) (b := b) hp3 hp4 hcop hord
  have hQ := sum_qr_sq_eq_Q (p := p) (b := b) hp3 hp4 hcop hord
  have hcard := qr_card (p := p) (b := b) hp3 hp4 hcop hord
  unfold Asum
  rw [← hunion, Finset.sum_union hdisj]
  rw [hQ]
  rw [Finset.sum_image (neg_injOn (p := p))]
  have hpt : (∑ r ∈ VarianceFinal.qrSet p, ((qd p b (p - r) : ℚ)) ^ 2)
      = ∑ r ∈ VarianceFinal.qrSet p, (((b : ℚ) - 1) - (qd p b r : ℚ)) ^ 2 :=
    Finset.sum_congr rfl (fun r hr => by rw [qd_neg (p := p) (b := b) hcop hr])
  rw [hpt]
  have hexp : (∑ r ∈ VarianceFinal.qrSet p, (((b : ℚ) - 1) - (qd p b r : ℚ)) ^ 2)
      = ((((VarianceFinal.qrSet p).card : ℕ)) : ℚ) * ((b : ℚ) - 1) ^ 2
        - 2 * ((b : ℚ) - 1) * (∑ r ∈ VarianceFinal.qrSet p, (qd p b r : ℚ))
        + (∑ r ∈ VarianceFinal.qrSet p, ((qd p b r : ℚ)) ^ 2) := by
    calc (∑ r ∈ VarianceFinal.qrSet p, (((b : ℚ) - 1) - (qd p b r : ℚ)) ^ 2)
        = ∑ r ∈ VarianceFinal.qrSet p, (((b : ℚ) - 1) ^ 2
            - (2 * ((b : ℚ) - 1)) * (qd p b r : ℚ) + (qd p b r : ℚ) ^ 2) :=
          Finset.sum_congr rfl (fun r _ => by ring)
      _ = ((((VarianceFinal.qrSet p).card : ℕ)) : ℚ) * ((b : ℚ) - 1) ^ 2
            - 2 * ((b : ℚ) - 1) * (∑ r ∈ VarianceFinal.qrSet p, (qd p b r : ℚ))
            + (∑ r ∈ VarianceFinal.qrSet p, ((qd p b r : ℚ)) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, ← Finset.mul_sum]
  rw [hexp, hS, hQ, hcard]
  ring

/-! ## §5. Mean value, взаимность и главная теорема -/

/-- Форма mean value при q = 2: `S = (b−1)(l − h₋)/2`. -/
lemma S_hminus {p b : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (hp7 : 7 ≤ p)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    VarianceStart.digitSum ((p - 1) / 2) (ConvS3Real.r3_d p b)
      = ((b : ℚ) - 1) * ((((p - 1) / 2 : ℕ)) : ℚ) / 2
        - ((b : ℚ) - 1) * (WitnessHminus.wh_hminus p : ℚ) / 2 := by
  have h2 := VarianceFinal.giri_S_q2_unconditional p b hp4 hp7 hcop hord
  have h2Q : (2 : ℚ) * (GiriMean.giri_S p b ((p - 1) / 2) : ℚ)
      = ((b : ℚ) - 1) * (((((p - 1) / 2 : ℕ)) : ℚ)
          - (WitnessHminus.wh_hminus p : ℚ)) := by
    have := congrArg (fun z : ℤ => (z : ℚ)) h2
    push_cast at this
    exact this
  rw [VarianceStart.digitSum_r3d]
  linarith

/-- Взаимность Дедекинда в «решённой» форме: `s(p,b)` через `s(b,p)`. -/
lemma recip_step {p b : ℕ} [Fact p.Prime] (hcop : Nat.Coprime b p) :
    DedekindStart.dedekindSum (p : ℤ) (b : ℤ)
      = -1 / 4 + ((b : ℚ) ^ 2 + (p : ℚ) ^ 2 + 1) / (12 * (b : ℚ) * (p : ℚ))
        - DedekindStart.dedekindSum (b : ℤ) (p : ℤ) := by
  have hp := (Fact.out : p.Prime)
  have hb1 : 1 ≤ b := one_le_of_coprime hcop
  have hbpos : (0 : ℤ) < (b : ℤ) := by exact_mod_cast (by omega : 0 < b)
  have hppos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hcopI : IsCoprime (b : ℤ) (p : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa using hcop
  have h := DedekindStart.dedekindSum_reciprocity (b : ℤ) (p : ℤ) hbpos hppos hcopI
  push_cast at h
  linarith [h]

/-- **ГЛАВНАЯ ТЕОРЕМА: замыкание `VarianceFinal.th1Q_goal`.**
`Q = l·T(b,p) + (b−1)²(l − 2h₋)/4` для всех простых `p ≡ 3 (mod 4)`, `p > 3`,
и `b` с `ord_p(b) = (p−1)/2`. -/
theorem th1Q_proof : VarianceFinal.th1Q_goal := by
  intro p b hprime hp3 hp4 hcop hord
  haveI : Fact p.Prime := hprime
  have hp : p.Prime := hprime.out
  have hp7 : 7 ≤ p := by omega
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have h2 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 1 < p)
    linarith
  have hbQ : (b : ℚ) ≠ 0 := by
    have hb1 : 1 ≤ b := one_le_of_coprime hcop
    exact_mod_cast (by omega : b ≠ 0)
  have hAsum := Asum_formula (p := p) (b := b) hcop
  have hsplit := Asum_split (p := p) (b := b) hp3 hp4 hcop hord
  have hS := S_hminus (p := p) (b := b) hp4 hp7 hcop hord
  have hrec := recip_step (p := p) (b := b) hcop
  have hl2 : ((((p - 1) / 2 : ℕ)) : ℚ) = ((p : ℚ) - 1) / 2 := by
    have h : 2 * ((p - 1) / 2) = p - 1 := by omega
    have hc := congrArg (fun n : ℕ => (n : ℚ)) h
    push_cast at hc
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hc
    linarith
  have step1 : (2 : ℚ) * VarianceStart.digitSumSq ((p - 1) / 2) (ConvS3Real.r3_d p b)
      = ((b : ℚ) ^ 2 + 1) * ((p : ℚ) - 1) * (2 * (p : ℚ) - 1) / (6 * (p : ℚ))
        - 2 * (b : ℚ) * DedekindStart.dedekindSum (b : ℤ) (p : ℤ)
        - (b : ℚ) * ((p : ℚ) - 1) / 2
        - ((b : ℚ) - 1) ^ 2 * (WitnessHminus.wh_hminus p : ℚ) := by
    rw [hS] at hsplit
    linarith [hAsum, hsplit]
  have step2 : (2 : ℚ) * (((((p - 1) / 2 : ℕ)) : ℚ) * VarianceStart.T b p
        + ((b : ℚ) - 1) ^ 2
          * (((((p - 1) / 2 : ℕ)) : ℚ)
            - 2 * (WitnessHminus.wh_hminus p : ℚ)) / 4)
      = ((b : ℚ) ^ 2 + 1) * ((p : ℚ) - 1) * (2 * (p : ℚ) - 1) / (6 * (p : ℚ))
        - 2 * (b : ℚ) * DedekindStart.dedekindSum (b : ℤ) (p : ℤ)
        - (b : ℚ) * ((p : ℚ) - 1) / 2
        - ((b : ℚ) - 1) ^ 2 * (WitnessHminus.wh_hminus p : ℚ) := by
    unfold VarianceStart.T
    rw [hrec, hl2]
    field_simp [hpQ, hp1, hbQ]
    ring
  linarith [step1, step2]

/-- **Теорема 1 статьи [A] для q = 2 — БЕЗУСЛОВНО:**
`σ² = T(b,p) − (b−1)²h(−p)²/(p−1)²` для всех простых `p ≡ 3 (mod 4)`, `p > 3`,
и всех `b` с `ord_p(b) = (p−1)/2`. -/
theorem variance_th1_goal_unconditional : VarianceStart.variance_th1_goal :=
  VarianceFinal.variance_th1_goal_of_th1Q th1Q_proof

/-- Замыкание исходной def-цели (синоним для ссылок). -/
theorem th1Q_goal_closed : VarianceFinal.th1Q_goal := th1Q_proof

end VarianceTh1Q
