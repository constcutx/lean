import x_alt_kn

/-!
# x_alt_kn_final.lean — ⭐ ФИНАЛ DFT-3: ОБЩАЯ (1/k)-ТЕОРЕМА ДЛЯ ПРОИЗВОЛЬНОГО k
#   X_k = (1/k)·Σ_{j=0}^{k−1} B₁,ψ^{1+2j}·(b − ψ(b)^{1+2j})   (namespace XAltKnFinal, M3)

k-й рептенд: простое p, ord_p(b) = T := (p−1)/k (k ≥ 1, k | p−1), T чётно,
период 1/p в базе b длины T: r_i = b^i mod p (i = 0..T−1), d_i = ⌊b·r_i/p⌋;
X_k := Σ_{i<T} (−1)^i·d_i (XAltKn.xkn_X), S_H := Σ_{i<T} (−1)^i·r_i
(XAltKn.xkn_SH). ψ : MulChar (ZMod p) ℂ — характер ПОРЯДКА 2k (hψord) с
ψ(b) = −1 (hψb). ДОКАЗЫВАЕМ (обобщение DFT-3 (b),(c),(d) на произвольный k;
теоремы.md разд. IV DFT-3; вывод — x_alt_theorem_proof.md):

    X_k = ((b+1:ℕ):ℂ)·((k:ℂ)⁻¹)·Σ_{j<k} B₁,ψ^{1+2j},
    B₁,χ := (1/p)·Σ_{a:ZMod p} χ(a)·a.val

(реестровая форма (1/k)·Σ_j B₁,ψ^{1+2j}·(b − ψ(b)^{1+2j}) при ψ(b) = −1 даёт
множитель (b − (−1)^{1+2j}) = b+1).

СБОРКА (шаги 1–6):
  Шаг 1 (kn_convolve, XAltKn, ГОТОВ):  (p:ℤ)·X_k = ((b+1:ℕ):ℤ)·S_H.
  Шаг 2 (xkf_SHimg_eq_SH):  S_H = S_H,ψ := Σ_{a∈H} ψ(a)·a.val
     — ψ(r_i) = ψ(b)^i = (−1)^i (xkf_psi_class) + биекция i ↦ r_i
     (xkf_cast_injOn: injOn из orderOf b = T).
  Шаги 3–5 (xkf_char_sum_mem/not_mem + xkf_Sψk_eq_k_mul_SHimg):
     Σ_{a} val(a)·Σ_{j<k} ψ(a)^{1+2j} = k·S_H,ψ:
     • a ∈ H = {r_i}: ψ(a) = ±1 ⟹ ψ(a)^{1+2j} = ψ(a) для всех j;
     • a ∉ H (гипотеза ker hψker: (ψ²)(a) = 1 ⟺ a ∈ H): (ψ a)² =: q ≠ 1,
       q^k = (ψ a)^{2k} = 1 (порядок ψ = 2k) ⟹ Σ_j q^j = 0 (геометрическая
       сумма xkf_geom_sum_zero) ⟹ ψ(a)·Σ_j q^j = 0; a = 0: val = 0.
  Шаг 5' (xkf_Sψk_eq_p_mul_sum_B1, Фубини): Σ_j S_all,ψ^{1+2j} = p·Σ_j B₁,ψ^{1+2j}.
  Шаг 6 (kn_main): X = (b+1)·S_H/p = (b+1)·(1/k)·Σ_j B₁,ψ^{1+2j}.

Гипотеза hψker (ядро ψ² = H) НЕ снимается в этом файле (нужна цикличность
(ZMod p)ˣ и выражение ψ через генератор — план снятия: комментарий в конце);
все остальные шаги — безусловные следствия hψb/hψord/hord.

Численные проверки (python, tmp_check_kn.py): (k,p,b) = (3,43,2), (4,281,2),
(2,13,10), (1,23,5), (5,11,10), (5,31,6/26) — X = (b+1)/k·Σ_j B₁,ψ^{1+2j} для
ВСЕХ s (ψ(g) = ζ_{2k}^s, gcd(s,2k)=1, ψ(b) = −1). В Lean: k=5-свидетель
(xkn_X 5 11 10 = −9, применение kn_convolve).

0 sorry/axiom/admit. Только полные имена.
-/

noncomputable section

open scoped BigOperators

namespace XAltKnFinal

set_option linter.style.haveILetI false

-- ============================================================
-- 1. ОПРЕДЕЛЕНИЯ (общие для произвольного k)
-- ============================================================

/-- H := {r_i : i < T} ⊆ ZMod p — множество остатков k-го рептенда (T = (p−1)/k,
представители подгруппы ⟨b⟩ порядка T). -/
def xkf_Himg (k p b : ℕ) : Finset (ZMod p) :=
  (Finset.range (XAltKn.xkn_T p k)).image
    (fun i : ℕ => (ConvS3Real.r3_r p b i : ZMod p))

/-- S_H,ψ := Σ_{a ∈ H} ψ(a)·(a.val) — ψ-сумма по подгруппе остатков. -/
def xkf_SHimg (k p b : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) : ℂ :=
  ∑ a ∈ xkf_Himg k p b, ψ a * (a.val : ℂ)

/-- B₁,χ := (1/p)·Σ_{a ∈ ZMod p} χ(a)·(a.val) — первое обобщённое число Бернулли
(обобщение XAltHalf.xah_B1 на произвольный характер χ; χ(0) = 0 автоматически,
слагаемое a = 0 равно нулю). -/
def xkn_B1 (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ a : ZMod p, χ a * (a.val : ℂ)

/-- S_all,χ := Σ_{a ∈ ZMod p} χ(a)·(a.val) — полная χ-сумма (p·B₁,χ). -/
def xkn_Sall (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) : ℂ :=
  ∑ a : ZMod p, χ a * (a.val : ℂ)

/-- Sψk := Σ_{a ∈ ZMod p} (Σ_{j<k} ψ(a)^{1+2j})·a.val — «проекция» полной суммы
на подгруппу H через сумму по нечётным степеням ψ^{1}, ψ^{3}, …, ψ^{2k−1}. -/
def xkf_Sψk (k p : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) : ℂ :=
  ∑ a : ZMod p, (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a) * (a.val : ℂ)

-- ============================================================
-- 2. ШАГ 2: ψ(r_i) = (−1)^i и МОСТ S_H = S_H,ψ
-- ============================================================

/-- ψ(r_i) = (−1)^i: значение характера на остатке периода (ψ(b) = −1). -/
lemma xkf_psi_class (p b i : ℕ) (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1) :
    ψ ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) = (-1 : ℂ) ^ i := by
  calc
    ψ ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) = ψ ((b : ZMod p) ^ i) := by
      rw [XAltKn.xkn_r_class p b i]
    _ = ψ (b : ZMod p) ^ i := by rw [map_pow]
    _ = (-1 : ℂ) ^ i := by rw [hψb]

/-- ((−1 : ℂ)^i)² = 1. -/
lemma xkf_sgn_c_sq (i : ℕ) : ((-1 : ℂ) ^ i) ^ 2 = 1 := by
  calc
    ((-1 : ℂ) ^ i) ^ 2 = (-1 : ℂ) ^ (i + i) := by rw [pow_two, ← pow_add]
    _ = (-1 : ℂ) ^ (2 * i) := by congr 1; omega
    _ = ((-1 : ℂ) ^ 2) ^ i := by rw [← pow_mul]
    _ = 1 := by simp

/-- Инъективность степеней: g^i = g^j, i,j < T ⟹ i = j (порядок g равен T;
T = (p−1)/k > 0 из 1 ≤ k и k | p−1). -/
lemma xkf_pow_inj (p b k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / k) {i j : ℕ}
    (hi : i < XAltKn.xkn_T p k) (hj : j < XAltKn.xkn_T p k)
    (h : (b : ZMod p) ^ i = (b : ZMod p) ^ j) : i = j := by
  have hTpos : 0 < XAltKn.xkn_T p k := XAltKn.xkn_T_pos p k hk hkp
  have hfin : IsOfFinOrder (b : ZMod p) := by
    rw [← orderOf_pos_iff, hord]
    simpa [XAltKn.xkn_T] using hTpos
  have hcong : i ≡ j [MOD XAltKn.xkn_T p k] := by
    simpa [XAltKn.xkn_T, hord] using (hfin.pow_eq_pow_iff_modEq).mp h
  exact Nat.ModEq.eq_of_lt_of_lt hcong hi hj

/-- Инъективность остатков: r_i = r_j, i,j < T ⟹ i = j. -/
lemma xkf_r_inj (p b k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / k) {i j : ℕ}
    (hi : i < XAltKn.xkn_T p k) (hj : j < XAltKn.xkn_T p k)
    (h : ConvS3Real.r3_r p b i = ConvS3Real.r3_r p b j) : i = j := by
  have hz0 : ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) = ((ConvS3Real.r3_r p b j : ℕ) : ZMod p) :=
    congrArg (fun t : ℕ => (t : ZMod p)) h
  have hpow : (b : ZMod p) ^ i = (b : ZMod p) ^ j := by
    simpa [XAltKn.xkn_r_class] using hz0
  exact xkf_pow_inj p b k hk hkp hord hi hj hpow

/-- Set.InjOn-форма инъективности i ↦ (r_i : ZMod p) на range T. -/
lemma xkf_cast_injOn (p b k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / k) :
    Set.InjOn (fun i : ℕ => (ConvS3Real.r3_r p b i : ZMod p))
      (Finset.range (XAltKn.xkn_T p k) : Set ℕ) := by
  intro i hi j hj h
  have hi' : i < XAltKn.xkn_T p k := by simpa using hi
  have hj' : j < XAltKn.xkn_T p k := by simpa using hj
  have hr : ConvS3Real.r3_r p b i = ConvS3Real.r3_r p b j := by
    have hv := congrArg ZMod.val h
    have hp : 0 < p := (Fact.out : p.Prime).pos
    simpa [XAltHalf.xah_r_val p b i hp, XAltHalf.xah_r_val p b j hp] using hv
  exact xkf_r_inj p b k hk hkp hord hi' hj' hr

/-- **(Шаг 2: мост)** S_H,ψ = S_H (в ℂ): ψ-сумма по подгруппе остатков равна
знакопеременной сумме остатков: переиндексация i ↦ r_i (биекция на range T,
xkf_cast_injOn) + ψ(r_i) = (−1)^i (xkf_psi_class). -/
theorem xkf_SHimg_eq_SH (k p b : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / k) (ψ : MulChar (ZMod p) ℂ)
    (hψb : ψ (b : ZMod p) = -1) :
    xkf_SHimg k p b ψ = (XAltKn.xkn_SH k p b : ℂ) := by
  unfold xkf_SHimg
  calc
    (∑ a ∈ xkf_Himg k p b, ψ a * (a.val : ℂ))
        = ∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            ψ ((ConvS3Real.r3_r p b i : ℕ) : ZMod p)
              * (((ConvS3Real.r3_r p b i : ℕ) : ZMod p).val : ℂ) := by
          rw [xkf_Himg]
          exact (Finset.sum_image
            (f := fun a : ZMod p => ψ a * (a.val : ℂ))
            (g := fun i : ℕ => (ConvS3Real.r3_r p b i : ZMod p))
            (s := Finset.range (XAltKn.xkn_T p k))
            (xkf_cast_injOn p b k hk hkp hord))
    _ = ∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            ψ ((ConvS3Real.r3_r p b i : ℕ) : ZMod p)
              * ((ConvS3Real.r3_r p b i : ℕ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro i _hi
          have hp : 0 < p := (Fact.out : p.Prime).pos
          rw [XAltHalf.xah_r_val p b i hp]
    _ = ∑ i ∈ Finset.range (XAltKn.xkn_T p k),
            ((ConvS3Real.s3_sgn i : ℤ) : ℂ) * ((ConvS3Real.r3_r p b i : ℕ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [xkf_psi_class p b i ψ hψb, ← XAltHalf.xah_sgn_c_cast i]
    _ = (XAltKn.xkn_SH k p b : ℂ) := by
          unfold XAltKn.xkn_SH
          rw [Int.cast_sum]
          apply Finset.sum_congr rfl
          intro i _hi
          norm_num

-- ============================================================
-- 3. ШАГ 3 (маленькие леммы): значения и геометрическая сумма в ℂ
-- ============================================================

/-- Показатель 1+2j не равен нулю (для MulChar.pow_apply'). -/
lemma xkf_exp_ne_zero (j : ℕ) : 1 + 2 * j ≠ 0 := by omega

/-- 2·k ≠ 0 при 1 ≤ k. -/
lemma xkf_two_mul_ne_zero {k : ℕ} (hk : 1 ≤ k) : 2 * k ≠ 0 := by omega

/-- z² = 1 ⟹ z^{1+2j} = z (j — любое). -/
lemma xkf_odd_pow_eq_self {z : ℂ} (hz : z ^ 2 = 1) (j : ℕ) : z ^ (1 + 2 * j) = z := by
  have hs : z ^ (2 * j) = (z ^ 2) ^ j := pow_mul z 2 j
  calc
    z ^ (1 + 2 * j) = z * z ^ (2 * j) := by rw [pow_add, pow_one]
    _ = z * (z ^ 2) ^ j := by rw [hs]
    _ = z * 1 ^ j := by rw [hz]
    _ = z := by simp

/-- Разложение нечётной степени: z^{1+2j} = z·(z²)^j (всегда). -/
lemma xkf_odd_pow_split (z : ℂ) (j : ℕ) : z ^ (1 + 2 * j) = z * (z ^ 2) ^ j := by
  have hs : z ^ (2 * j) = (z ^ 2) ^ j := pow_mul z 2 j
  calc
    z ^ (1 + 2 * j) = z * z ^ (2 * j) := by rw [pow_add, pow_one]
    _ = z * (z ^ 2) ^ j := by rw [hs]

/-- Геометрическая сумма (в ℂ): (Σ_{j<n} q^j)·(1 − q) = 1 − q^n. -/
lemma xkf_geom_sum_mul (q : ℂ) (n : ℕ) :
    (∑ j ∈ Finset.range n, q ^ j) * (1 - q) = 1 - q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      rw [pow_succ]
      rw [add_mul, ih]
      ring

/-- q^k = 1, q ≠ 1 ⟹ Σ_{j<k} q^j = 0 (в ℂ: (1−q)·Σ = 1−q^k = 0; k = 0:
пустая сумма тоже 0). -/
lemma xkf_geom_sum_zero {k : ℕ} {q : ℂ} (hq : q ≠ 1) (hqk : q ^ k = 1) :
    (∑ j ∈ Finset.range k, q ^ j) = 0 := by
  have hm := xkf_geom_sum_mul q k
  have h1mq : 1 - q ≠ 0 := by
    intro h
    exact hq (Eq.symm (sub_eq_zero.mp h))
  have hz : (∑ j ∈ Finset.range k, q ^ j) * (1 - q) = 0 := by
    rw [hm, hqk]
    norm_num
  exact (mul_eq_zero.mp hz).resolve_right h1mq

-- ============================================================
-- 4. ШАГ 3 (поэлементно): Σ_{j<k} ψ(a)^{1+2j} = k·ψ(a) на H, = 0 вне H
-- ============================================================

/-- Значения ψ на H: (ψ a)² = 1 (ψ(r_i) = (−1)^i). -/
lemma xkf_mem_psi_sq (p b k : ℕ) (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1)
    {a : ZMod p} (ha : a ∈ xkf_Himg k p b) : (ψ a) ^ 2 = 1 := by
  rcases Finset.mem_image.mp ha with ⟨i, _hi, rfl⟩
  have hpsi := xkf_psi_class p b i ψ hψb
  rw [hpsi]
  exact xkf_sgn_c_sq i

/-- **(Шаг 3, на H)** Σ_{j<k} (ψ^{1+2j})(a) = k·ψ(a) для a ∈ H: все значения
ψ(a)^{1+2j} = ψ(a) (так как (ψ a)² = 1). -/
lemma xkf_char_sum_mem (p b k : ℕ) (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1)
    {a : ZMod p} (ha : a ∈ xkf_Himg k p b) :
    (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a) = (k : ℂ) * ψ a := by
  have hz2 : (ψ a) ^ 2 = 1 := xkf_mem_psi_sq p b k ψ hψb ha
  calc
    (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a)
        = ∑ j ∈ Finset.range k, ψ a := by
          apply Finset.sum_congr rfl
          intro j _hj
          calc
            (ψ ^ (1 + 2 * j)) a = (ψ a) ^ (1 + 2 * j) :=
              MulChar.pow_apply' ψ (xkf_exp_ne_zero j) a
            _ = ψ a := xkf_odd_pow_eq_self hz2 j
    _ = (k : ℂ) * ψ a := by
          rw [Finset.sum_const, Finset.card_range]
          simp [nsmul_eq_mul]

/-- **(Шаг 3, вне H)** Σ_{j<k} (ψ^{1+2j})(a) = 0 для a ∉ H, a ≠ 0:
q := (ψ a)² ≠ 1 (hψker: ядро ψ² = H), q^k = (ψ a)^{2k} = 1 (порядок ψ = 2k)
⟹ геометрическая сумма равна 0, и ψ(a)·Σ_j q^j = 0. -/
lemma xkf_char_sum_not_mem (p b k : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (ψ : MulChar (ZMod p) ℂ)
    (hψker : ∀ a : ZMod p, (ψ ^ 2) a = 1 ↔ a ∈ xkf_Himg k p b)
    (hψord : orderOf ψ = 2 * k)
    {a : ZMod p} (ha0 : a ≠ 0) (ha : a ∉ xkf_Himg k p b) :
    (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a) = 0 := by
  have hn2 : ¬ (ψ ^ 2) a = 1 := by
    intro h
    exact ha ((hψker a).mp h)
  have hq : (ψ a) ^ 2 ≠ 1 := by
    intro hq1
    apply hn2
    rw [MulChar.pow_apply' ψ (by norm_num : (2 : ℕ) ≠ 0) a]
    exact hq1
  have hqk : ((ψ a) ^ 2) ^ k = 1 := by
    calc
      ((ψ a) ^ 2) ^ k = (ψ a) ^ (2 * k) := by rw [pow_mul]
      _ = (ψ ^ (2 * k)) a := (MulChar.pow_apply' ψ (xkf_two_mul_ne_zero hk) a).symm
      _ = 1 := by
            have hp1 : ψ ^ (2 * k) = 1 := by
              simpa [hψord] using (pow_orderOf_eq_one (x := ψ))
            have hval : (ψ ^ (2 * k)) a = (1 : MulChar (ZMod p) ℂ) a :=
              congrArg (fun χ : MulChar (ZMod p) ℂ => χ a) hp1
            rw [hval]
            change MulChar.trivial (ZMod p) ℂ a = 1
            rw [MulChar.trivial_apply]
            simp [ha0]
  have hsum0 : (∑ j ∈ Finset.range k, ((ψ a) ^ 2) ^ j) = 0 :=
    xkf_geom_sum_zero (k := k) (q := (ψ a) ^ 2) hq hqk
  calc
    (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a)
        = ∑ j ∈ Finset.range k, (ψ a) ^ (1 + 2 * j) := by
          apply Finset.sum_congr rfl
          intro j _hj
          exact MulChar.pow_apply' ψ (xkf_exp_ne_zero j) a
    _ = ∑ j ∈ Finset.range k, (ψ a) * ((ψ a) ^ 2) ^ j := by
          apply Finset.sum_congr rfl
          intro j _hj
          exact xkf_odd_pow_split (ψ a) j
    _ = (ψ a) * (∑ j ∈ Finset.range k, ((ψ a) ^ 2) ^ j) := by
          rw [Finset.mul_sum]
    _ = 0 := by rw [hsum0]; ring

-- ============================================================
-- 5. ШАГ 4–5: Sψk = k·S_H,ψ и Фубини Sψk = p·Σ_j B₁,ψ^{1+2j}
-- ============================================================

/-- **(Шаги 3–5)** Sψk := Σ_a (Σ_{j<k} ψ(a)^{1+2j})·a.val = k·S_H,ψ:
разбиение Σ_a на a ∈ H (вклад k·ψ(a)·a.val) и дополнение (вклад 0:
a = 0 — val = 0; a ≠ 0 — xkf_char_sum_not_mem). -/
theorem xkf_Sψk_eq_k_mul_SHimg (k p b : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1)
    (hψker : ∀ a : ZMod p, (ψ ^ 2) a = 1 ↔ a ∈ xkf_Himg k p b)
    (hψord : orderOf ψ = 2 * k) :
    xkf_Sψk k p ψ = (k : ℂ) * xkf_SHimg k p b ψ := by
  classical
  unfold xkf_Sψk
  have hsplit (F : ZMod p → ℂ) :
      (∑ a : ZMod p, F a) =
        (∑ a ∈ xkf_Himg k p b, F a)
          + ∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ xkf_Himg k p b)), F a := by
    exact XAltHalf.xah_sum_split p (xkf_Himg k p b) F
  have hH : (∑ a ∈ xkf_Himg k p b,
        (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a) * (a.val : ℂ))
      = (k : ℂ) * xkf_SHimg k p b ψ := by
    calc
      (∑ a ∈ xkf_Himg k p b,
            (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a) * (a.val : ℂ))
          = ∑ a ∈ xkf_Himg k p b, (k : ℂ) * (ψ a * (a.val : ℂ)) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [xkf_char_sum_mem p b k ψ hψb ha]
            ring
      _ = (k : ℂ) * (∑ a ∈ xkf_Himg k p b, ψ a * (a.val : ℂ)) := by
            rw [Finset.mul_sum]
      _ = (k : ℂ) * xkf_SHimg k p b ψ := by rfl
  have hC : (∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ xkf_Himg k p b)),
        (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a) * (a.val : ℂ)) = 0 := by
    rw [Finset.sum_eq_zero]
    intro a ha
    have haC : a ∉ xkf_Himg k p b := (Finset.mem_filter.mp ha).2
    by_cases ha0 : a = 0
    · subst a
      simp
    · rw [xkf_char_sum_not_mem p b k hk ψ hψker hψord ha0 haC]
      ring
  calc
    (∑ a : ZMod p, (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a) * (a.val : ℂ))
        = (∑ a ∈ xkf_Himg k p b,
              (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a) * (a.val : ℂ))
          + ∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ xkf_Himg k p b)),
              (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a) * (a.val : ℂ) :=
            hsplit (fun a : ZMod p =>
              (∑ j ∈ Finset.range k, (ψ ^ (1 + 2 * j)) a) * (a.val : ℂ))
    _ = (k : ℂ) * xkf_SHimg k p b ψ + 0 := by rw [hH, hC]
    _ = (k : ℂ) * xkf_SHimg k p b ψ := by ring

/-- S_all,χ = p·B₁,χ. -/
lemma xkf_sall_eq_p_mul_B1 (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) :
    xkn_Sall p χ = (p : ℂ) * xkn_B1 p χ := by
  unfold xkn_Sall xkn_B1
  have hpz : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  rw [← mul_assoc, mul_inv_cancel₀ hpz, one_mul]

/-- **(Шаг 5: Фубини)** Sψk = p·Σ_{j<k} B₁,ψ^{1+2j}: перестановка сумм
Σ_a Σ_j = Σ_j Σ_a и S_all,χ = p·B₁,χ для χ = ψ^{1+2j}. -/
theorem xkf_Sψk_eq_p_mul_sum_B1 (p k : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) :
    xkf_Sψk k p ψ =
      (p : ℂ) * (∑ j ∈ Finset.range k, xkn_B1 p (ψ ^ (1 + 2 * j))) := by
  have hsw : (∑ a : ZMod p, ∑ j ∈ Finset.range k,
        (ψ ^ (1 + 2 * j)) a * (a.val : ℂ))
      = ∑ j ∈ Finset.range k, (∑ a : ZMod p,
          (ψ ^ (1 + 2 * j)) a * (a.val : ℂ)) := by
    simpa using (Finset.sum_comm (s := (Finset.univ : Finset (ZMod p)))
      (t := Finset.range k)
      (f := fun a : ZMod p => fun j : ℕ =>
        (ψ ^ (1 + 2 * j)) a * (a.val : ℂ)))
  calc
    xkf_Sψk k p ψ
        = ∑ a : ZMod p, (∑ j ∈ Finset.range k,
            (ψ ^ (1 + 2 * j)) a * (a.val : ℂ)) := by
          unfold xkf_Sψk
          apply Finset.sum_congr rfl
          intro a _ha
          rw [Finset.sum_mul]
    _ = ∑ j ∈ Finset.range k, (∑ a : ZMod p,
          (ψ ^ (1 + 2 * j)) a * (a.val : ℂ)) := hsw
    _ = ∑ j ∈ Finset.range k, xkn_Sall p (ψ ^ (1 + 2 * j)) := by rfl
    _ = ∑ j ∈ Finset.range k, (p : ℂ) * xkn_B1 p (ψ ^ (1 + 2 * j)) := by
          apply Finset.sum_congr rfl
          intro j _hj
          exact xkf_sall_eq_p_mul_B1 p (ψ ^ (1 + 2 * j))
    _ = (p : ℂ) * (∑ j ∈ Finset.range k, xkn_B1 p (ψ ^ (1 + 2 * j))) := by
          rw [Finset.mul_sum]

-- ============================================================
-- 6. ШАГ 6 (ФИНАЛ): kn_main — (1/k)-теорема DFT-3
-- ============================================================

/-- **(ФИНАЛ DFT-3, ОБЩАЯ (1/k)-теорема для произвольного k)**: для k-го
рептенда 1/p (ord_p(b) = T = (p−1)/k, T чётно, 1 ≤ k, k | p−1) и комплексного
характера ψ ПОРЯДКА 2k (hψord) с ψ(b) = −1 (hψb) и ядром ψ² равным подгруппе
остатков (hψker: (ψ²)(a) = 1 ⟺ a ∈ {r_i}):

    X_k = Σ_{i<T} (−1)^i·d_i = ((b+1:ℕ):ℂ)·((k:ℂ)⁻¹)·Σ_{j<k} B₁,ψ^{1+2j},
    B₁,χ = (1/p)·Σ_a χ(a)·a.val.

(Это — реестровая форма DFT-3  X = (1/k)·Σ_j B₁,ψ^{1+2j}·(b − ψ(b)^{1+2j})
с ψ(b)^{1+2j} = −1:  b − (−1) = b+1.)
Цепочка: p·X = (b+1)·S_H (XAltKn.kn_convolve); S_H = S_H,ψ (xkf_SHimg_eq_SH);
k·S_H,ψ = Sψk (xkf_Sψk_eq_k_mul_SHimg); Sψk = p·Σ_j B₁,ψ^{1+2j}
(xkf_Sψk_eq_p_mul_sum_B1). -/
theorem kn_main (k p b : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hT : Even (XAltKn.xkn_T p k))
    (hord : orderOf (b : ZMod p) = (p - 1) / k)
    (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1)
    (hψker : ∀ a : ZMod p, (ψ ^ 2) a = 1 ↔ a ∈ xkf_Himg k p b)
    (hψord : orderOf ψ = 2 * k) :
    (XAltKn.xkn_X k p b : ℂ) =
      ((b + 1 : ℕ) : ℂ) * ((k : ℂ)⁻¹) *
        (∑ j ∈ Finset.range k, xkn_B1 p (ψ ^ (1 + 2 * j))) := by
  have hpz : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  have hkz : (k : ℂ) ≠ 0 := by
    have hk0 : k ≠ 0 := by omega
    exact_mod_cast hk0
  have h1 : (p : ℂ) * (XAltKn.xkn_X k p b : ℂ) =
      ((b + 1 : ℕ) : ℂ) * (XAltKn.xkn_SH k p b : ℂ) := by
    exact_mod_cast (XAltKn.kn_convolve k p b hk hkp hT hord)
  have hSH : xkf_SHimg k p b ψ = (XAltKn.xkn_SH k p b : ℂ) :=
    xkf_SHimg_eq_SH k p b hk hkp hord ψ hψb
  have hSk : xkf_Sψk k p ψ = (k : ℂ) * xkf_SHimg k p b ψ :=
    xkf_Sψk_eq_k_mul_SHimg k p b hk ψ hψb hψker hψord
  have hFu : xkf_Sψk k p ψ =
      (p : ℂ) * (∑ j ∈ Finset.range k, xkn_B1 p (ψ ^ (1 + 2 * j))) :=
    xkf_Sψk_eq_p_mul_sum_B1 p k ψ
  have hSk' : xkf_SHimg k p b ψ = (k : ℂ)⁻¹ * xkf_Sψk k p ψ := by
    rw [hSk]
    field_simp [hkz]
  have hM : (p : ℂ) * (XAltKn.xkn_X k p b : ℂ) =
      (p : ℂ) * ((((b + 1 : ℕ) : ℂ) * ((k : ℂ)⁻¹)) *
        (∑ j ∈ Finset.range k, xkn_B1 p (ψ ^ (1 + 2 * j)))) := by
    calc
      (p : ℂ) * (XAltKn.xkn_X k p b : ℂ)
          = ((b + 1 : ℕ) : ℂ) * (XAltKn.xkn_SH k p b : ℂ) := h1
      _ = ((b + 1 : ℕ) : ℂ) * xkf_SHimg k p b ψ := by rw [← hSH]
      _ = ((b + 1 : ℕ) : ℂ) * ((k : ℂ)⁻¹ * xkf_Sψk k p ψ) := by rw [hSk']
      _ = ((b + 1 : ℕ) : ℂ) * ((k : ℂ)⁻¹ *
            ((p : ℂ) * (∑ j ∈ Finset.range k,
              xkn_B1 p (ψ ^ (1 + 2 * j))))) := by rw [hFu]
      _ = (p : ℂ) * ((((b + 1 : ℕ) : ℂ) * ((k : ℂ)⁻¹)) *
            (∑ j ∈ Finset.range k, xkn_B1 p (ψ ^ (1 + 2 * j)))) := by ring
  have hX : (XAltKn.xkn_X k p b : ℂ) =
      (((b + 1 : ℕ) : ℂ) * ((k : ℂ)⁻¹)) *
        (∑ j ∈ Finset.range k, xkn_B1 p (ψ ^ (1 + 2 * j))) :=
    mul_left_cancel₀ hpz hM
  exact hX

-- ============================================================
-- 7. СВИДЕТЕЛЬ k = 5 (p = 11, b = 10): T = 2 (новое k = 5, вне x_alt_kn)
-- ============================================================

instance xkf_instPrime11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- Чётность T для (k = 5, p = 11): T = (11−1)/5 = 2 = 1 + 1. -/
lemma xkf_Even_T_11_5 : Even (XAltKn.xkn_T 11 5) := by
  unfold XAltKn.xkn_T
  exact ⟨1, by norm_num⟩

/-- ord_11(10) = 2: 10² = 1, а 10^1 ≠ 1 (mod 11). -/
lemma xkf_hord_11_10 : orderOf (10 : ZMod 11) = 2 := by
  refine XAltKn.xkn_orderOf_eq_of_pow (p := 11) (b := 10) (N := 2) (by norm_num) ?_ ?_
  · decide
  · intro d hd hlt
    have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num : (0 : ℕ) < 2) hd
    have hcases : d = 0 ∨ d = 1 := by omega
    rcases hcases with hd0 | hd1
    · subst d
      norm_num at hd
    · subst d
      decide

/-- Свидетель (k = 5, p = 11, b = 10): T = 2, X_5 = Σ_{i<2} (−1)^i·d_i = −9
(период 1/11 в базе 10: 09: цифры 0, 9). -/
example : XAltKn.xkn_X 5 11 10 = -9 := by
  decide

/-- Свидетель S_H(11, 10) = 1 − 10 = −9. -/
example : XAltKn.xkn_SH 5 11 10 = -9 := by
  decide

/-- Применение kn_convolve (k = 5, p = 11, b = 10): 11·X_5 = 11·S_H. -/
example : (11 : ℤ) * XAltKn.xkn_X 5 11 10 = (11 : ℤ) * XAltKn.xkn_SH 5 11 10 := by
  exact XAltKn.kn_convolve 5 11 10 (by norm_num) (by norm_num) xkf_Even_T_11_5 xkf_hord_11_10

-- ============================================================
-- 8. ПЛАН СНЯТИЯ hψker (НЕ доказано в этом файле — требует цикличности)
-- ============================================================
/-!
План (для будущего файла; 0 sorry — здесь только формулировка-комментарий):

ker(ψ²) = H:  (ψ²)(a) = 1 ⟺ a ∈ H = {r_i} для всех a : ZMod p.
(a) H ⊆ ker: a = r_i ⟹ ψ(a) = ψ(b)^i = (−1)^i ⟹ (ψ²)(a) = 1 — уже доказано
    (xkf_mem_psi_sq + pow_apply').
(b) ker ⊆ H: пусть a ≠ 0 (случай 0: (ψ²)(0) = 0 ≠ 1, 0 ∉ H — xah-леммы
    xah_zero_not_mem_Himg-типа), a = g^i для генератора g единиц
    (ZMod.isCyclic_units_prime (Fact.out : p.Prime) ⟹ IsCyclic.exists_generator).
    b = g^{k·e'} (порядок b = T = (p−1)/k: выразить b через g и показать
    делимость показателя на k: orderOf (g^e) = (p−1)/gcd(p−1,e) = (p−1)/k
    ⟹ gcd(p−1,e) = k — арифметика ℕ).
    ψ(g) =: ζ, порядок ζ = 2k (ψ(g) имеет тот же порядок: если бы (ψ(g))^m = 1,
    m < 2k, то ψ^m тривиален на ⟨g⟩ = все единицы ⟹ ψ^m = 1 ⟹ 2k | m).
    (ψ²)(a) = ψ(a)² = ζ^{2si} = 1 ⟺ 2k | 2si ⟺ k | si ⟺ k | i (gcd(s,k) = 1,
    т.к. порядок ζ^{2s} равен k) ⟺ a ∈ ⟨g^k⟩ = ⟨b⟩ = H.
  Ключевые кирпичи mathlib: ZMod.isCyclic_units_prime, IsCyclic.exists_generator,
  MulChar.eq_iff (равенство характеров по генератору), Subgroup.zpowers,
  orderOf-арифметика, ZMod.card_units.
-/

-- ============================================================
-- 9. СНЯТИЕ ГИПОТЕЗЫ hψker: ker(ψ²) = H из цикличности (ZMod p)ˣ
-- ============================================================
/-!
(Добавлено 08.09.2026, M3.) Реализация плана раздела 8. МАТЕМАТИКА:
  G = (ZMod p)ˣ циклическая: g — генератор (IsCyclic.exists_generator),
  orderOf (g : ZMod p) = p−1 (xknf_gen_order_monoid, xah11-паттерн).
  T := xkn_T p k = (p−1)/k, Himg = {r_i : i < T} = {b^i : i < T} — подгруппа ⟨b⟩.
  Доказываем равенство Finset'ов Himg = A := {g^{k·j} : j < T}:
    • b = g^{n0} (b — единица: zpowers-членство генератора, int→nat);
      k | n0: b^T = g^{n0·T} = 1 и orderOf g = p−1 = k·T ⟹ k·T | n0·T
      ⟹ (сокращение на T) k | n0 ⟹ b = (g^k)^{m0} ⟹ {b^i} ⊆ A
      (показатель m0·i редуцируется по mod T: (g^k)^T = 1);
    • |Himg| = T (xkf_cast_injOn), |A| = T (инъективность j ↦ g^{k·j} на
      j < T: orderOf g = p−1 и k·j < k·T = p−1 + ModEq.eq_of_lt_of_lt)
      ⟹ равенство (Finset.eq_of_subset_of_card_le).
  Порядок значения на генераторе: orderOf (ψ(g : ZMod p)) = orderOf ψ = 2k
  (z^m = 1 ⟺ ψ^m = 1 на генераторе — MulChar.eq_iff: xknf_psi_gen_order).
  ker ⊆ H: (ψ²)(a) = 1, a ≠ 0 (ψ(0) = 0), a = g^n (xknf_unit_pow_rep),
  ζ := ψ(g): (ψa)² = (ζ^n)² = ζ^{2n} = 1 ⟹ 2k | 2n ⟹ k | n ⟹ a = (g^k)^m
  ⟹ a = (g^k)^r, r < T (редукция mod T) ⟹ a ∈ A = Himg.
  H ⊆ ker: a ∈ Himg ⟹ (ψa)² = 1 (xkf_mem_psi_sq: ψ(r_i) = (−1)^i).
  0-случай: (ψ²)(0) = 0 ≠ 1, 0 ∉ Himg (b^i ≠ 0).
  ИТОГ: kn_main_ker — hψker-вывод; kn_main_clean — kn_main без hψker.
0 sorry/axiom/admit. Только полные имена.
-/

set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

/-- Порядок генератора g в группе единиц равен p−1. -/
lemma xknf_gen_order (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) : orderOf g = p - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers hg]
  rw [Nat.card_eq_fintype_card]
  exact ZMod.card_units p

/-- Порядок (g : ZMod p) в моноиде поля равен p−1. -/
lemma xknf_gen_order_monoid (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) : orderOf (g : ZMod p) = p - 1 := by
  rw [orderOf_units]
  exact xknf_gen_order p hg

/-- Значение единичного характера на единице: (1-характер)(g) = 1. -/
lemma xknf_trivial_val (p : ℕ) [Fact p.Prime] (g : (ZMod p)ˣ) :
    (1 : MulChar (ZMod p) ℂ) (g : ZMod p) = 1 := by
  change MulChar.trivial (ZMod p) ℂ (g : ZMod p) = 1
  rw [MulChar.trivial_apply]
  have hgne : (g : ZMod p) ≠ 0 := (isUnit_iff_ne_zero).mp ⟨g, rfl⟩
  simp [hgne]

/-- Порядок значения характера на генераторе: orderOf (ψ (g : ZMod p)) = orderOf ψ
(характер определяется значением на генераторе: z^m = 1 ⟹ ψ^m = 1 по MulChar.eq_iff). -/
lemma xknf_psi_gen_order (p k : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) (ψ : MulChar (ZMod p) ℂ)
    (hψord : orderOf ψ = 2 * k) : orderOf (ψ (g : ZMod p)) = 2 * k := by
  have hz2k : (ψ (g : ZMod p)) ^ (2 * k) = 1 := by
    have hp1 : ψ ^ (2 * k) = 1 := by
      simpa [hψord] using (pow_orderOf_eq_one (x := ψ))
    calc
      (ψ (g : ZMod p)) ^ (2 * k) = (ψ ^ (2 * k)) (g : ZMod p) :=
        (MulChar.pow_apply_coe ψ (2 * k) g).symm
      _ = 1 := by
        rw [hp1]
        exact xknf_trivial_val p g
  have hA : orderOf (ψ (g : ZMod p)) ∣ 2 * k :=
    (orderOf_dvd_iff_pow_eq_one (x := ψ (g : ZMod p))).mpr hz2k
  let m : ℕ := orderOf (ψ (g : ZMod p))
  have hB : 2 * k ∣ m := by
    have hzm : (ψ (g : ZMod p)) ^ m = 1 := by
      dsimp [m]
      exact pow_orderOf_eq_one (x := ψ (g : ZMod p))
    have hmain : (ψ ^ m) (g : ZMod p) = (1 : MulChar (ZMod p) ℂ) (g : ZMod p) := by
      calc
        (ψ ^ m) (g : ZMod p) = (ψ (g : ZMod p)) ^ m := MulChar.pow_apply_coe ψ m g
        _ = 1 := hzm
        _ = (1 : MulChar (ZMod p) ℂ) (g : ZMod p) := (xknf_trivial_val p g).symm
    have hψm : ψ ^ m = 1 := by
      exact (MulChar.eq_iff (R := ZMod p) (R' := ℂ) hg (ψ ^ m)
        (1 : MulChar (ZMod p) ℂ)).mpr hmain
    have hd : orderOf ψ ∣ m := (orderOf_dvd_iff_pow_eq_one (x := ψ)).mpr hψm
    simpa [hψord] using hd
  exact Nat.dvd_antisymm hA (by simpa [m] using hB)

/-- Представление степенями генератора: каждая единица x (как элемент ZMod p)
есть натуральная степень (g : ZMod p)^n (перевод ℤ-показателя zpowers-членства
в натуральный: положительный — напрямую, отрицательный — через g⁻¹ = g^{p−2}). -/
lemma xknf_unit_pow_rep (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) (x : (ZMod p)ˣ) :
    ∃ n : ℕ, (x : ZMod p) = (g : ZMod p) ^ n := by
  rcases hg x with ⟨m, hm⟩
  rcases Int.eq_nat_or_neg m with ⟨t, mt | mt⟩
  · subst m
    refine ⟨t, ?_⟩
    calc
      (x : ZMod p) = ((g ^ (t : ℤ) : (ZMod p)ˣ) : ZMod p) := by rw [← hm]
      _ = (g : ZMod p) ^ t := by
        rw [zpow_natCast]
        exact Units.val_pow_eq_pow_val (a := g) (n := t)
  · subst m
    have hgord : orderOf g = p - 1 := xknf_gen_order p hg
    refine ⟨(p - 2) * t, ?_⟩
    have hgt : g ^ (p - 1) = 1 := by
      simpa [hgord] using (pow_orderOf_eq_one (x := g))
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hginv : g⁻¹ = g ^ (p - 2) := by
      apply inv_eq_of_mul_eq_one_right
      calc
        g * g ^ (p - 2) = g ^ 1 * g ^ (p - 2) := by rw [pow_one]
        _ = g ^ (1 + (p - 2)) := by rw [pow_add]
        _ = g ^ (p - 1) := by congr 1; omega
        _ = 1 := hgt
    calc
      (x : ZMod p) = ((g ^ (-(t : ℤ)) : (ZMod p)ˣ) : ZMod p) := by rw [← hm]
      _ = (g : ZMod p) ^ ((p - 2) * t) := by
        have hgu : g ^ (-(t : ℤ)) = g ^ ((p - 2) * t) := by
          calc
            g ^ (-(t : ℤ)) = (g ^ t)⁻¹ := by rw [zpow_neg, zpow_natCast]
            _ = (g⁻¹) ^ t := (inv_pow g t).symm
            _ = (g ^ (p - 2)) ^ t := by rw [hginv]
            _ = g ^ ((p - 2) * t) := by rw [pow_mul]
        rw [hgu]
        exact Units.val_pow_eq_pow_val (a := g) (n := (p - 2) * t)

/-- Редукция показателя по модулю T при x^T = 1: x^m = x^{m % T}. -/
lemma xknf_pow_mod {M : Type*} [Monoid M] (x : M) (T m : ℕ) (hT : x ^ T = 1) :
    x ^ m = x ^ (m % T) := by
  calc
    x ^ m = x ^ ((m / T) * T + m % T) := by
      congr 1
      calc
        m = T * (m / T) + m % T := (Nat.div_add_mod m T).symm
        _ = (m / T) * T + m % T := by rw [Nat.mul_comm]
    _ = x ^ ((m / T) * T) * x ^ (m % T) := by rw [pow_add]
    _ = 1 * x ^ (m % T) := by
      congr 1
      calc
        x ^ ((m / T) * T) = x ^ (T * (m / T)) := by congr 1; exact Nat.mul_comm (m / T) T
        _ = (x ^ T) ^ (m / T) := pow_mul x T (m / T)
        _ = 1 ^ (m / T) := by rw [hT]
        _ = 1 := by simp
    _ = x ^ (m % T) := by simp

/-- A := {g^{k·j} : j < T} — «g^k-подгруппа» в виде Finset'а степеней ZMod p. -/
def xknf_gen_sub (p k : ℕ) (g : (ZMod p)ˣ) : Finset (ZMod p) :=
  (Finset.range (XAltKn.xkn_T p k)).image (fun j : ℕ => (g : ZMod p) ^ (k * j))

/-- (b : ZMod p) ≠ 0: b^T = 1 и T > 0 (порядок b равен T = (p−1)/k). -/
lemma xknf_b_ne_zero (p b k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / k) : (b : ZMod p) ≠ 0 := by
  have hTpos : 0 < XAltKn.xkn_T p k := XAltKn.xkn_T_pos p k hk hkp
  intro hz
  have hbT : (b : ZMod p) ^ XAltKn.xkn_T p k = 1 := by
    simpa [XAltKn.xkn_T, hord] using (pow_orderOf_eq_one (x := (b : ZMod p)))
  rw [hz] at hbT
  rw [zero_pow (ne_of_gt hTpos)] at hbT
  haveI : Fact (1 < p) := ⟨Nat.Prime.one_lt (Fact.out : p.Prime)⟩
  exact one_ne_zero hbT.symm

/-- 0 ∉ Himg: все r_i = b^i ≠ 0 (b ≠ 0). -/
lemma xknf_zero_not_mem_Himg (p b k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / k) : (0 : ZMod p) ∉ xkf_Himg k p b := by
  intro hz
  rcases Finset.mem_image.mp hz with ⟨i, _hi, hfi⟩
  have hpow : (b : ZMod p) ^ i ≠ 0 := pow_ne_zero i (xknf_b_ne_zero p b k hk hkp hord)
  apply hpow
  calc
    (b : ZMod p) ^ i = ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) :=
      (XAltKn.xkn_r_class p b i).symm
    _ = 0 := hfi

/-- |Himg| = T: инъективность i ↦ r_i на range T (xkf_cast_injOn). -/
lemma xknf_Himg_card (p b k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / k) :
    (xkf_Himg k p b).card = XAltKn.xkn_T p k := by
  classical
  unfold xkf_Himg
  rw [Finset.card_image_of_injOn (xkf_cast_injOn p b k hk hkp hord)]
  exact Finset.card_range (XAltKn.xkn_T p k)

/-- (g^k)^T = 1: (g^k)^T = g^{k·T} = g^{p−1} = 1 (orderOf (g : ZMod p) = p−1,
k·T = p−1 из k | p−1). -/
lemma xknf_gk_pow_T (p k : ℕ) [Fact p.Prime] (hkp : k ∣ p - 1)
    {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    ((g : ZMod p) ^ k) ^ XAltKn.xkn_T p k = 1 := by
  have hgord : orderOf (g : ZMod p) = p - 1 := xknf_gen_order_monoid p hg
  have hTk : XAltKn.xkn_T p k * k = p - 1 := by
    unfold XAltKn.xkn_T
    exact Nat.div_mul_cancel hkp
  calc
    ((g : ZMod p) ^ k) ^ XAltKn.xkn_T p k = (g : ZMod p) ^ (k * XAltKn.xkn_T p k) :=
      (pow_mul (g : ZMod p) k (XAltKn.xkn_T p k)).symm
    _ = (g : ZMod p) ^ (p - 1) := by
      congr 1
      rw [Nat.mul_comm]
      exact hTk
    _ = 1 := by
      simpa [hgord] using (pow_orderOf_eq_one (x := (g : ZMod p)))

/-- |A| = T: инъективность j ↦ (g : ZMod p)^{k·j} на j < T (orderOf g = p−1,
k·j < k·T = p−1, pow_eq_pow_iff_modEq + ModEq.eq_of_lt_of_lt). -/
lemma xknf_gen_sub_card (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    (xknf_gen_sub p k g).card = XAltKn.xkn_T p k := by
  classical
  unfold xknf_gen_sub
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range (XAltKn.xkn_T p k)
  · intro i hi j hj h
    have hgord : orderOf (g : ZMod p) = p - 1 := xknf_gen_order_monoid p hg
    have hfin : IsOfFinOrder (g : ZMod p) := by
      rw [← orderOf_pos_iff, hgord]
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      omega
    have hcong : k * i ≡ k * j [MOD p - 1] := by
      simpa [hgord] using ((hfin.pow_eq_pow_iff_modEq).mp h)
    have hb1 : k * i < p - 1 := by
      have hi' : i < XAltKn.xkn_T p k := by simpa using hi
      have hlt : k * i < k * XAltKn.xkn_T p k :=
        Nat.mul_lt_mul_of_pos_left hi' (by omega : k > 0)
      have hTk : XAltKn.xkn_T p k * k = p - 1 := by
        unfold XAltKn.xkn_T
        exact Nat.div_mul_cancel hkp
      rwa [Nat.mul_comm k (XAltKn.xkn_T p k), hTk] at hlt
    have hb2 : k * j < p - 1 := by
      have hj' : j < XAltKn.xkn_T p k := by simpa using hj
      have hlt : k * j < k * XAltKn.xkn_T p k :=
        Nat.mul_lt_mul_of_pos_left hj' (by omega : k > 0)
      have hTk : XAltKn.xkn_T p k * k = p - 1 := by
        unfold XAltKn.xkn_T
        exact Nat.div_mul_cancel hkp
      rwa [Nat.mul_comm k (XAltKn.xkn_T p k), hTk] at hlt
    have heq : k * i = k * j := Nat.ModEq.eq_of_lt_of_lt hcong hb1 hb2
    exact Nat.mul_left_cancel (by omega : 0 < k) heq

/-- Himg ⊆ A: b = g^{n0} (zpowers), k | n0 (b^T = g^{n0·T} = 1, p−1 = k·T | n0·T
⟹ сокращение на T), b = (g^k)^{m0} ⟹ b^i = (g^k)^{m0·i} = (g^k)^{(m0·i)%T} ∈ A. -/
lemma xknf_Himg_sub_gen_sub (p b k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / k) {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    xkf_Himg k p b ⊆ xknf_gen_sub p k g := by
  classical
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨i, _hi, hfi⟩
  have hTpos : 0 < XAltKn.xkn_T p k := XAltKn.xkn_T_pos p k hk hkp
  have hbne : (b : ZMod p) ≠ 0 := xknf_b_ne_zero p b k hk hkp hord
  rcases xknf_unit_pow_rep p hg (Units.mk0 (b : ZMod p) hbne) with ⟨n0, hn0⟩
  have hn0' : (b : ZMod p) = (g : ZMod p) ^ n0 := by simpa using hn0
  have hkn0 : k ∣ n0 := by
    have hbT : (b : ZMod p) ^ XAltKn.xkn_T p k = 1 := by
      simpa [XAltKn.xkn_T, hord] using (pow_orderOf_eq_one (x := (b : ZMod p)))
    have hpowT : (g : ZMod p) ^ (n0 * XAltKn.xkn_T p k) = 1 := by
      have h1 : ((g : ZMod p) ^ n0) ^ XAltKn.xkn_T p k = 1 := by
        rwa [hn0'] at hbT
      simpa [pow_mul] using h1
    have hd : p - 1 ∣ n0 * XAltKn.xkn_T p k := by
      have hd0 : orderOf (g : ZMod p) ∣ n0 * XAltKn.xkn_T p k :=
        (orderOf_dvd_iff_pow_eq_one (x := (g : ZMod p))).mpr hpowT
      rwa [xknf_gen_order_monoid p hg] at hd0
    have hTk : XAltKn.xkn_T p k * k = p - 1 := by
      unfold XAltKn.xkn_T
      exact Nat.div_mul_cancel hkp
    have hd' : XAltKn.xkn_T p k * k ∣ XAltKn.xkn_T p k * n0 := by
      rw [← hTk] at hd
      rwa [Nat.mul_comm n0 (XAltKn.xkn_T p k)] at hd
    exact Nat.dvd_of_mul_dvd_mul_left hTpos hd'
  rcases hkn0 with ⟨m0, hm0⟩
  have hbkm : (b : ZMod p) = ((g : ZMod p) ^ k) ^ m0 := by
    calc
      (b : ZMod p) = (g : ZMod p) ^ n0 := hn0'
      _ = (g : ZMod p) ^ (k * m0) := by rw [hm0]
      _ = ((g : ZMod p) ^ k) ^ m0 := pow_mul (g : ZMod p) k m0
  have hai : a = (b : ZMod p) ^ i := by
    rw [← hfi]
    exact XAltKn.xkn_r_class p b i
  have hkT : ((g : ZMod p) ^ k) ^ XAltKn.xkn_T p k = 1 := xknf_gk_pow_T p k hkp hg
  let r : ℕ := (m0 * i) % XAltKn.xkn_T p k
  have hrlt : r < XAltKn.xkn_T p k := by
    simpa [r] using Nat.mod_lt (m0 * i) hTpos
  have hred : ((g : ZMod p) ^ k) ^ (m0 * i) = ((g : ZMod p) ^ k) ^ r := by
    simpa [r] using xknf_pow_mod ((g : ZMod p) ^ k) (XAltKn.xkn_T p k) (m0 * i) hkT
  have har : (g : ZMod p) ^ (k * r) = a := by
    calc
      (g : ZMod p) ^ (k * r) = ((g : ZMod p) ^ k) ^ r := pow_mul (g : ZMod p) k r
      _ = ((g : ZMod p) ^ k) ^ (m0 * i) := hred.symm
      _ = (((g : ZMod p) ^ k) ^ m0) ^ i := pow_mul ((g : ZMod p) ^ k) m0 i
      _ = (b : ZMod p) ^ i := by rw [hbkm]
      _ = a := hai.symm
  unfold xknf_gen_sub
  exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hrlt, har⟩

/-- Himg = A: включение (xknf_Himg_sub_gen_sub) + равные кардинальности T. -/
theorem xknf_Himg_eq_gen_sub (p b k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / k) {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    xkf_Himg k p b = xknf_gen_sub p k g := by
  classical
  have hsub := xknf_Himg_sub_gen_sub p b k hk hkp hord hg
  have hcard : (xknf_gen_sub p k g).card ≤ (xkf_Himg k p b).card := by
    rw [xknf_gen_sub_card p k hk hkp hg, xknf_Himg_card p b k hk hkp hord]
  exact Finset.eq_of_subset_of_card_le hsub hcard

/-- **(hψker-вывод)** Для характера ψ ПОРЯДКА 2k (hψord) с ψ(b) = −1 (hψb) и
ord_p(b) = T = (p−1)/k (hord, 1 ≤ k, k | p−1):

    ker(ψ²) = H:  ∀ a : ZMod p,  (ψ²)(a) = 1 ⟺ a ∈ xkf_Himg k p b.

Доказательство (генератор g группы (ZMod p)ˣ): ker ⊆ H — a = g^n
(xknf_unit_pow_rep), ζ := ψ(g) с orderOf ζ = 2k (xknf_psi_gen_order):
(ψa)² = ζ^{2n} = 1 ⟹ 2k | 2n ⟹ k | n ⟹ a = (g^k)^r, r < T (xknf_pow_mod)
⟹ a ∈ A = Himg (xknf_Himg_eq_gen_sub); H ⊆ ker — xkf_mem_psi_sq;
случай a = 0: ψ(0) = 0 и 0 ∉ Himg (xknf_zero_not_mem_Himg). -/
theorem kn_main_ker (k p b : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / k) (ψ : MulChar (ZMod p) ℂ)
    (hψb : ψ (b : ZMod p) = -1) (hψord : orderOf ψ = 2 * k) :
    ∀ a : ZMod p, (ψ ^ 2) a = 1 ↔ a ∈ xkf_Himg k p b := by
  classical
  intro a
  constructor
  · intro ha1
    have ha0 : a ≠ 0 := by
      intro hz
      subst hz
      have hm : (ψ ^ 2) (0 : ZMod p) = 0 :=
        MulChar.map_nonunit (ψ ^ 2) (by simp : ¬ IsUnit (0 : ZMod p))
      rw [hm] at ha1
      exact zero_ne_one (α := ℂ) ha1
    letI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime (Fact.out : p.Prime)
    rcases IsCyclic.exists_generator (α := (ZMod p)ˣ) with ⟨g, hg⟩
    have hzord : orderOf (ψ (g : ZMod p)) = 2 * k := xknf_psi_gen_order p k hg ψ hψord
    rcases xknf_unit_pow_rep p hg (Units.mk0 a ha0) with ⟨n, hn⟩
    have han : a = (g : ZMod p) ^ n := by simpa using hn
    have hz2n : (ψ (g : ZMod p)) ^ (2 * n) = 1 := by
      calc
        (ψ (g : ZMod p)) ^ (2 * n) = ((ψ (g : ZMod p)) ^ 2) ^ n :=
          pow_mul (ψ (g : ZMod p)) 2 n
        _ = ((ψ ^ 2) (g : ZMod p)) ^ n := by
              congr 1
              exact (MulChar.pow_apply' ψ (by norm_num : (2 : ℕ) ≠ 0) (g : ZMod p)).symm
        _ = 1 := by
              calc
                ((ψ ^ 2) (g : ZMod p)) ^ n = (ψ ^ 2) ((g : ZMod p) ^ n) :=
                  (map_pow (ψ ^ 2) (g : ZMod p) n).symm
                _ = (ψ ^ 2) a := by rw [← han]
                _ = 1 := ha1
    have hdvd : 2 * k ∣ 2 * n := by
      have hd : orderOf (ψ (g : ZMod p)) ∣ 2 * n :=
        (orderOf_dvd_iff_pow_eq_one (x := ψ (g : ZMod p))).mpr hz2n
      rwa [hzord] at hd
    have hkn : k ∣ n := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hq' : 2 * n = 2 * (k * q) := by
        calc
          2 * n = (2 * k) * q := hq
          _ = 2 * (k * q) := by rw [Nat.mul_assoc]
      exact mul_left_cancel₀ (by norm_num : (2 : ℕ) ≠ 0) hq'
    rcases hkn with ⟨m, hm⟩
    have ham : a = ((g : ZMod p) ^ k) ^ m := by
      calc
        a = (g : ZMod p) ^ n := han
        _ = (g : ZMod p) ^ (k * m) := by rw [hm]
        _ = ((g : ZMod p) ^ k) ^ m := pow_mul (g : ZMod p) k m
    have hTpos : 0 < XAltKn.xkn_T p k := XAltKn.xkn_T_pos p k hk hkp
    let r : ℕ := m % XAltKn.xkn_T p k
    have hrlt : r < XAltKn.xkn_T p k := by
      simpa [r] using Nat.mod_lt m hTpos
    have hkT : ((g : ZMod p) ^ k) ^ XAltKn.xkn_T p k = 1 := xknf_gk_pow_T p k hkp hg
    have hmr : a = ((g : ZMod p) ^ k) ^ r := by
      have hred : ((g : ZMod p) ^ k) ^ m = ((g : ZMod p) ^ k) ^ (m % XAltKn.xkn_T p k) :=
        xknf_pow_mod ((g : ZMod p) ^ k) (XAltKn.xkn_T p k) m hkT
      calc
        a = ((g : ZMod p) ^ k) ^ m := ham
        _ = ((g : ZMod p) ^ k) ^ r := by simpa [r] using hred
    have hEq : xkf_Himg k p b = xknf_gen_sub p k g := xknf_Himg_eq_gen_sub p b k hk hkp hord hg
    rw [hEq]
    unfold xknf_gen_sub
    refine Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hrlt, ?_⟩
    calc
      (g : ZMod p) ^ (k * r) = ((g : ZMod p) ^ k) ^ r := pow_mul (g : ZMod p) k r
      _ = a := hmr.symm
  · intro hmem
    calc
      (ψ ^ 2) a = (ψ a) ^ 2 := MulChar.pow_apply' ψ (by norm_num : (2 : ℕ) ≠ 0) a
      _ = 1 := xkf_mem_psi_sq p b k ψ hψb hmem

/-- **(ЧИСТЫЙ ФИНАЛ DFT-3, ОБЩАЯ (1/k)-теорема для произвольного k)**: гипотеза
hψker снята — для характера ψ ПОРЯДКА 2k (hψord) с ψ(b) = −1 (hψb) и
ord_p(b) = T = (p−1)/k (hord), T чётно (hT), 1 ≤ k, k | p−1:

    X_k = Σ_{i<T} (−1)^i·d_i = ((b+1:ℕ):ℂ)·((k:ℂ)⁻¹)·Σ_{j<k} B₁,ψ^{1+2j}.

Сборка: kn_main_ker (hψker из hψord) + kn_main (разделы 2–6). -/
theorem kn_main_clean (k p b : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hkp : k ∣ p - 1)
    (hT : Even (XAltKn.xkn_T p k))
    (hord : orderOf (b : ZMod p) = (p - 1) / k)
    (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1)
    (hψord : orderOf ψ = 2 * k) :
    (XAltKn.xkn_X k p b : ℂ) =
      ((b + 1 : ℕ) : ℂ) * ((k : ℂ)⁻¹) *
        (∑ j ∈ Finset.range k, xkn_B1 p (ψ ^ (1 + 2 * j))) := by
  exact kn_main k p b hk hkp hT hord ψ hψb
    (kn_main_ker k p b hk hkp hord ψ hψb hψord) hψord

end XAltKnFinal
