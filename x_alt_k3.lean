import Mathlib

import x_alt_half
import x_alt_half_pre
import conv_s3_real
import x_alt_hminus
import witness_k3

/-!
# x_alt_k3.lean — ТЕОРЕМА (k=3, полный 3-рептенд): X = (b+1)·(2·Re B₁,ψ₆ − h₋)/3

Контекст (задача res-B3, M1, новизна k=3): p ≡ 7 (mod 12) простое, b —
основание периода дроби 1/p длины T = ord_p(b) = (p−1)/3 («полный 3-рептенд»,
T ≡ 2 (mod 4)), ψ₆ — характер порядка 6 по модулю p со значением ψ₆(b) = −1.
Цифры периода d_i = ⌊b·r_i/p⌋ (r_i = b^i mod p, i < T) и знакопеременная сумма
    X = Σ_{i<T} d_i·(−1)^i = Σ_{i<T} d_i·ψ₆(r_i)   (ψ₆(b) = −1)
связаны с обобщённым числом Бернулли B₁,ψ₆ = (1/p)·Σ_{r=1}^{p−1} ψ₆(r)·r и
классовым числом h₋(p) = −(1/p)·Σ_{r=1}^{p−1} (r/p)·r (сумма Дирихле):
    X = (b+1)·(2·Re B₁,ψ₆ − h₋(p))/3 .
Численная проверка (witness_k3.lean, b = 10): p = 103: X = −11 = 11·(2·1−5)/3,
p = 127: X = −33 = 11·(2·(−2)−5)/3, p = 139: X = 11 = 11·(2·3−3)/3. ✓

МЕХАНИКА (переиспользуется; файлы read-only):
  • x_alt_half_pre.lean (XAltHalfPre.b2a_*): АБСТРАКТНАЯ свёртка для ЛЮБОГО
    характера ψ с аксиомами b2a_char (hmod/hmul/hne0):
      b2a_convolve p b ψ = Σ_{r∈Icc 1 (p−1)} ψ(r)·⌊b·r/p⌋,
      b2a_main / b2a_convolve_formula: C = B₁,ψ·(b − ψ(b)⁻¹);
      b2a_half_bern: при ψ(b) = −1: C = B₁,ψ·(b+1).   — ГОТОВО и для k=3
      (у ψ₆ тоже ψ₆(b) = −1, так что (p:ℂ)·C = (b+1)·S_ψ₆).
  • conv_s3_real.lean (ConvS3Real): остатки периода r_i = b^i mod p (r3_r) и
    цифры d_i = (b·r_i)/p (r3_d) — те же функции годятся для T = (p−1)/3.
  • witness_k3.lean (WitnessK3): численные свидетели (импортирован для того,
    чтобы «сшивка» с числами p = 103/127/139 была проверяемой при сборке).

ОТЛИЧИЕ ОТ k=2 (x_alt_half.lean) — «Re-проекция» ИНАЯ:
  k=2 (half, ψ₄): ⟨b⟩ = QR — половина вычетов; ψ₄ = ±1 на ⟨b⟩ и Reψ₄ = 0 вне
  орбиты ⟹ Rê(C) = Σ_{r∈⟨b⟩}ψ₄(r)·⌊br/p⌋ = X (аксиомы hOrb/hNRe в xh_*).
  k=3 (ψ₆): ψ₆ на ОРБИТЕ принимает ±1 (ψ₆(b) = −1 ⟹ ψ₆(b^i) = (−1)^i — здесь
  это ДОКАЗЫВАЕТСЯ из b2a_char, леммы x3_psi_*), но Re ψ₆ НЕ зануляется вне
  орбиты (значения ζ^j, j = 1,2,4,5 — Re ≠ 0). Поэтому X ≠ Rê(C), и в формулу
  входит компенсирующий член −h₋:
    3·X = 2·Re(C) + E,   E := Σ_{r=1}^{p−1} (r/p)·⌊b·r/p⌋ = −(b+1)·h₋(p).
  (На классах g^j·⟨b⟩ (g — примитивный корень, ⟨b⟩ = ⟨g³⟩ = кубы) для
  ψ₆(g) = ζ, ζ⁶ = 1: 2·Re(ζ^j·w) + ζ^{3j}·w = 3w при j = 0 и 0 при j = 1, 2
  (w = ψ₆(x) = ±1 на орбите) — «характерное тождество» этапа 3, см. план.)

СТАТУС ФАЙЛА (этапы, rc=0, БЕЗ sorry):
  ЭТАП 1 (сделан): x3_* — орбита ⟨b⟩ = {b^i mod p : i < (p−1)/3} и переиндексация
    x3_X_eq_orbit: Σ_{i<T} d_i·ψ(r_i) = Σ_{r∈⟨b⟩} ψ(r)·⌊b·r/p⌋ (инъективность
    i ↦ r_i на i < T из orderOf b = (p−1)/3; копия xh_X_eq_orbit_sum с T = /3).
  ЭТАП 2 (сделан): (а) значения характера на орбите: x3_psi_one/x3_psi_pow/
    x3_psi_r3_r_eq_sgn: ψ(r_i) = (−1)^i (ДОКАЗАНО из b2a_char + ψ(b) = −1, без
    аксиом) и x3_X_sgn_eq_orbit — X в «классической» записи Σ d_i·(−1)^i;
    (б) разложение свёртки x3_convolve_split: C = ⟨b⟩-часть + остаток;
    (в) классы-смежные x3_cls j = g^j·⟨b⟩ (как Finset ℕ-вычетов) + их
    принадлежность Icc 1 (p−1), x3_cls_0_eq_orbit (C₀ = орбита), мощность.
  ЭТАП 3 (ПОЛНОСТЬЮ, rc=0 — §3 «часть A» и §4 «часть B» в конце файла): x3_main
    X = (b+1)(2ReB₁,ψ₆ − h₋)/3. Часть A (§3): сумма Эйзенштейна
    E = −(b+1)h₋ (k=1-механика conv_s4/XAltHminus с χ = Лежандр:
    x3_E/x3_E_eq_sum/x3_chi2_b_neg_psi3/x3_E_via_psi3 + x3_E_eq_neg_hminus).
    Часть B (§4, ФИНАЛ): при аксиомах-связях hpsi3 (ψ³ = χ₂) и hre_off
    (2·Re ψ + χ₂ = 0 вне орбиты ⟨b⟩): x3_chi2_on_orbit (χ₂ = ψ на орбите),
    x3_re_orbit / x3_off_re (Rê-члены), x3_identity_3X (3X = 2·Rê C + E),
    x3_main (X = (b+1)(2·Re B₁,ψ − h₋)/3). Формализация hre_off/hpsi3 через
    примитивный корень и классы g^j·⟨b⟩ — отдельная задача (старый план).

САМОДОСТАТОЧНОСТЬ: import Mathlib + x_alt_half (XAltHalf.xh_rehat и Rê-леммы)
+ x_alt_half_pre (XAltHalfPre.b2a_*) + conv_s3_real (ConvS3Real.r3_r/r3_d/
r3_r_pos/r3_r_lt + a2_*) + witness_k3 (WitnessK3 — свидетели; не используется
в доказательствах, только проверка сборки с числами); namespace XAltK3,
префикс x3_. БЕЗ sorry.
-/

noncomputable section

open scoped BigOperators

namespace XAltK3

-- ============================================================
-- §0. ОРБИТА ТРЕТИ ПЕРИОДА: ⟨b⟩ = {b^i mod p : i < (p−1)/3}, T = (p−1)/3
-- ============================================================

/-- 0 < (p−1)/3 из p % 12 = 7 (p = 12·q + 7 ⟹ (p−1)/3 = 4q + 2). -/
lemma x3_pos_third (p : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7) : 0 < (p - 1) / 3 := by
  have hdm : 12 * (p / 12) + p % 12 = p := Nat.div_add_mod p 12
  have hge : 7 ≤ p := by
    rw [← hdm, hp12]
    exact Nat.le_add_left 7 (12 * (p / 12))
  omega

/-- Орбита b по mod p размера (p−1)/3 (случай полного 3-рептенда): ⟨b⟩ =
{r_i = b^i mod p : i < (p−1)/3}. -/
def x3_orbit (p b : ℕ) : Finset ℕ :=
  (Finset.range ((p - 1) / 3)).image (ConvS3Real.r3_r p b)

/-- Инъективность степеней: из (b : ZMod p)^i = (b : ZMod p)^j и
i, j < (p−1)/3 следует i = j (копия XAltHalf.xh_pow_inj с модулем (p−1)/3:
порядок (p−1)/3 конечен — 0 < (p−1)/3 из p % 12 = 7). -/
theorem x3_pow_inj (p b : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hord : orderOf (b : ZMod p) = (p - 1) / 3) {i j : ℕ}
    (hi : i < (p - 1) / 3) (hj : j < (p - 1) / 3)
    (h : (b : ZMod p) ^ i = (b : ZMod p) ^ j) : i = j := by
  have hfin : IsOfFinOrder (b : ZMod p) := by
    rw [← orderOf_pos_iff, hord]
    exact x3_pos_third p hp12
  have hcong : i ≡ j [MOD (p - 1) / 3] := by
    simpa [hord] using (hfin.pow_eq_pow_iff_modEq).mp h
  exact Nat.ModEq.eq_of_lt_of_lt hcong hi hj

/-- Инъективность отображения i ↦ r_i = b^i mod p на range ((p−1)/3). -/
lemma x3_injOn (p b : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hord : orderOf (b : ZMod p) = (p - 1) / 3) :
    Set.InjOn (fun i : ℕ => ConvS3Real.r3_r p b i) (Finset.range ((p - 1) / 3) : Set ℕ) := by
  intro i hi j hj h
  have hi' : i < (p - 1) / 3 := by simpa using hi
  have hj' : j < (p - 1) / 3 := by simpa using hj
  have hz0 : ((b ^ i % p : ℕ) : ZMod p) = ((b ^ j % p : ℕ) : ZMod p) := by
    exact congrArg (fun x : ℕ => (x : ZMod p)) (by simpa [ConvS3Real.r3_r] using h)
  have hz1 : ((b ^ i : ℕ) : ZMod p) = ((b ^ j : ℕ) : ZMod p) := by
    simpa [ConvS3Real.r3_zmod_mod_natCast] using hz0
  have hpow : (b : ZMod p) ^ i = (b : ZMod p) ^ j := by
    simpa using hz1
  exact x3_pow_inj p b hp12 hord hi' hj' hpow

/-- Остатки орбиты лежат в Icc 1 (p−1). -/
lemma x3_orbit_mem_Icc (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) :
    ∀ r : ℕ, r ∈ x3_orbit p b → r ∈ Finset.Icc 1 (p - 1) := by
  intro r hr
  rw [x3_orbit, Finset.mem_image] at hr
  rcases hr with ⟨i, _hi, rfl⟩
  rw [Finset.mem_Icc]
  constructor
  · exact ConvS3Real.r3_r_pos p b hcop i
  · have h1p : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
    have hlt : ConvS3Real.r3_r p b i < p := ConvS3Real.r3_r_lt p b i (by omega)
    omega

/-- Icc-фильтр по орбите — сама орбита (орбита ⊆ Icc 1 (p−1)). -/
lemma x3_orbit_eq_Icc_filter (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) :
    (Finset.Icc 1 (p - 1)).filter (fun r : ℕ => r ∈ x3_orbit p b) = x3_orbit p b := by
  ext r
  by_cases hr : r ∈ x3_orbit p b
  · have hIcc := x3_orbit_mem_Icc p b hcop r hr
    simp [Finset.mem_filter, hr, hIcc]
  · simp [Finset.mem_filter, hr]

-- ============================================================
-- ЭТАП 1 (ШАГ 2 k=2-механики, обобщение на T = (p−1)/3):
-- X = Σ_{r∈⟨b⟩} ψ(r)·⌊b·r/p⌋ — переиндексация суммы по орбите
-- ============================================================

/-- X = Σ_{i<T} d_i·ψ(r_i) = Σ_{r∈⟨b⟩} ψ(r)·⌊b·r/p⌋, где T = (p−1)/3,
r_i = b^i mod p, d_i = (b·r_i)/p (цифры деления в столбик 1/p в базе b).
Доказательство — копия XAltHalf.xh_X_eq_orbit_sum: поточечно d_i = (b·r_i)/p
(ConvS3Real.r3_d) и переиндексация Σ_{i<T} по образу (Finset.sum_image,
инъективность x3_injOn из orderOf (b : ZMod p) = (p−1)/3). Никаких аксиом
на ψ не нужно. -/
theorem x3_X_eq_orbit (p b : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (_hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = (p - 1) / 3)
    (ψ : ℕ → ℂ) :
    (∑ i ∈ Finset.range ((p - 1) / 3),
        (ConvS3Real.r3_d p b i : ℂ) * ψ (ConvS3Real.r3_r p b i))
      = ∑ r ∈ x3_orbit p b, ψ r * (((b * r) / p : ℕ) : ℂ) := by
  calc
    (∑ i ∈ Finset.range ((p - 1) / 3),
        (ConvS3Real.r3_d p b i : ℂ) * ψ (ConvS3Real.r3_r p b i))
        = ∑ i ∈ Finset.range ((p - 1) / 3),
            ψ (ConvS3Real.r3_r p b i) * (((b * ConvS3Real.r3_r p b i) / p : ℕ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [ConvS3Real.r3_d]
          ring
    _ = ∑ r ∈ (Finset.range ((p - 1) / 3)).image (ConvS3Real.r3_r p b),
          ψ r * (((b * r) / p : ℕ) : ℂ) := by
          exact (Finset.sum_image (s := Finset.range ((p - 1) / 3))
            (f := fun r : ℕ => ψ r * (((b * r) / p : ℕ) : ℂ))
            (g := ConvS3Real.r3_r p b) (x3_injOn p b hp12 hord)).symm
    _ = ∑ r ∈ x3_orbit p b, ψ r * (((b * r) / p : ℕ) : ℂ) := rfl

-- ============================================================
-- ЭТАП 2 (а): ЗНАЧЕНИЯ ХАРАКТЕРА НА ОРБИТЕ — ψ(r_i) = (−1)^i ИЗ b2a_char
-- (в k=2 это была аксиома hOrb; здесь ДОКАЗЫВАЕТСЯ: hmod + hmul + ψ(b) = −1)
-- ============================================================

/-- ψ(1) = 1: из ψ(1) = ψ(1)·ψ(1) (hmul, 1 — вычет-единица) и ψ(1) ≠ 0 (hne0). -/
lemma x3_psi_one (p : ℕ) [Fact p.Prime] {ψ : ℕ → ℂ} (hψ : XAltHalfPre.b2a_char p ψ) :
    ψ 1 = 1 := by
  have h1u : (1 : ℕ) % p ≠ 0 := by
    have h1lt : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
    rw [Nat.mod_eq_of_lt h1lt]
    norm_num
  have hsq : ψ 1 = ψ 1 * ψ 1 := by
    calc
      ψ 1 = ψ (1 * 1) := by norm_num
      _ = ψ 1 * ψ 1 := XAltHalfPre.b2a_char_mul p hψ h1u h1u
  have hnz : ψ 1 ≠ 0 := XAltHalfPre.b2a_char_ne_zero p hψ 1 h1u
  have h : ψ 1 * (1 - ψ 1) = 0 := by
    calc
      ψ 1 * (1 - ψ 1) = ψ 1 - ψ 1 * ψ 1 := by ring
      _ = 0 := by
        rw [← hsq]
        ring
  have hsub : 1 - ψ 1 = 0 := (mul_eq_zero.mp h).resolve_left hnz
  exact (sub_eq_zero.mp hsub).symm

/-- ψ(x^k) = ψ(x)^k для x — вычета-единицы (hcop : Nat.Coprime x p):
индукция с мультипликативностью hmul (x^k и x — единицы mod p). -/
lemma x3_psi_pow (p : ℕ) [Fact p.Prime] {ψ : ℕ → ℂ} (hψ : XAltHalfPre.b2a_char p ψ)
    {x : ℕ} (hcop : Nat.Coprime x p) (k : ℕ) : ψ (x ^ k) = ψ x ^ k := by
  induction k with
  | zero =>
      simp [x3_psi_one p hψ]
  | succ k ih =>
      calc
        ψ (x ^ (k + 1)) = ψ (x ^ k * x) := by rw [Nat.pow_succ]
        _ = ψ (x ^ k) * ψ x := by
          exact XAltHalfPre.b2a_char_mul p hψ
            (XAltHalfPre.b2a_coprime_mod_ne_zero p (hcop.pow_left k))
            (XAltHalfPre.b2a_coprime_mod_ne_zero p hcop)
        _ = ψ x ^ k * ψ x := by rw [ih]
        _ = ψ x ^ (k + 1) := by rw [pow_succ]

/-- (ψ b)^i = (−1)^i при ψ(b) = −1 (переписывание внутри степени). -/
lemma x3_psi_b_pow_neg_one {ψ : ℕ → ℂ} (hψb : ψ b = -1) (i : ℕ) :
    (ψ b) ^ i = (-1 : ℂ) ^ i := by
  rw [hψb]

/-- КЛЮЧЕВОЕ значение на орбите: ψ(r_i) = (−1)^i, r_i = b^i mod p
(цепочка: ψ((b^i) % p) = ψ(b^i) [hmod] = ψ(b)^i [x3_psi_pow] = (−1)^i).
Отсюда орбитальный член Σ d_i·ψ(r_i) — в точности знакопеременная сумма X. -/
theorem x3_psi_r3_r_eq_sgn (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    {ψ : ℕ → ℂ} (hψ : XAltHalfPre.b2a_char p ψ) (hψb : ψ b = -1) (i : ℕ) :
    ψ (ConvS3Real.r3_r p b i) = (-1 : ℂ) ^ i := by
  calc
    ψ (ConvS3Real.r3_r p b i) = ψ (b ^ i) := by
      unfold ConvS3Real.r3_r
      rw [XAltHalfPre.b2a_char_mod p hψ (b ^ i)]
    _ = ψ b ^ i := x3_psi_pow p hψ hcop i
    _ = (-1 : ℂ) ^ i := x3_psi_b_pow_neg_one hψb i

/-- (−1)^i ∈ {1, −1} (в ℂ). -/
lemma x3_neg_one_pow_two_valued (i : ℕ) : (-1 : ℂ) ^ i = 1 ∨ (-1 : ℂ) ^ i = -1 := by
  induction i with
  | zero =>
      left
      norm_num
  | succ i ih =>
      rcases ih with h1 | h2
      · right
        rw [pow_succ, h1]
        norm_num
      · left
        rw [pow_succ, h2]
        norm_num

/-- Значения ψ на орбите вещественны: ψ(r) = 1 ∨ ψ(r) = −1 (r ∈ ⟨b⟩)
— аналог аксиомы hOrb файла x_alt_half.lean, здесь ВЫВЕДЕН из b2a_char и
ψ(b) = −1. -/
lemma x3_psi_orbit_two_valued (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    {ψ : ℕ → ℂ} (hψ : XAltHalfPre.b2a_char p ψ) (hψb : ψ b = -1)
    (r : ℕ) (hr : r ∈ x3_orbit p b) : ψ r = 1 ∨ ψ r = -1 := by
  rw [x3_orbit, Finset.mem_image] at hr
  rcases hr with ⟨i, _hi, rfl⟩
  rw [x3_psi_r3_r_eq_sgn p b hcop hψ hψb i]
  exact x3_neg_one_pow_two_valued i

-- ============================================================
-- ЭТАП 2 (б): X В «КЛАССИЧЕСКОЙ» ЗАПИСИ — Σ_{i<T} d_i·(−1)^i = орбитальная
-- сумма (из x3_psi_r3_r_eq_sgn поточечно + ЭТАП 1)
-- ============================================================

/-- X = Σ_{i<T} (d_i:ℂ)·(−1)^i = Σ_{r∈⟨b⟩} ψ(r)·⌊b·r/p⌋ — классическая
знакопеременная сумма цифр периода (с ψ(r_i) = (−1)^i). Это «X» в целевой
формуле x3_main (ЭТАП 3). -/
theorem x3_X_sgn_eq_orbit (p b : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = (p - 1) / 3)
    {ψ : ℕ → ℂ} (hψ : XAltHalfPre.b2a_char p ψ) (hψb : ψ b = -1) :
    (∑ i ∈ Finset.range ((p - 1) / 3),
        (ConvS3Real.r3_d p b i : ℂ) * ((-1 : ℂ) ^ i))
      = ∑ r ∈ x3_orbit p b, ψ r * (((b * r) / p : ℕ) : ℂ) := by
  calc
    (∑ i ∈ Finset.range ((p - 1) / 3),
        (ConvS3Real.r3_d p b i : ℂ) * ((-1 : ℂ) ^ i))
        = ∑ i ∈ Finset.range ((p - 1) / 3),
            (ConvS3Real.r3_d p b i : ℂ) * ψ (ConvS3Real.r3_r p b i) := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [x3_psi_r3_r_eq_sgn p b hcop hψ hψb i]
    _ = ∑ r ∈ x3_orbit p b, ψ r * (((b * r) / p : ℕ) : ℂ) :=
          x3_X_eq_orbit p b hp12 hcop hord ψ

-- ============================================================
-- ЭТАП 2 (в): РАЗЛОЖЕНИЕ СВЁРТКИ НА ОРБИТУ И ОСТАТОК
-- (каркас Re-проекции ЭТАПА 3: Rê(C) = орбита + классы g·⟨b⟩, g²·⟨b⟩)
-- ============================================================

/-- Разложение свёртки C = Σ_{Icc} ψ·⌊⌋ на сумму по орбите ⟨b⟩ и остаток
(вне орбиты; в k=3 остаток НЕ зануляется под Re — это классы g·⟨b⟩ ⊔ g²·⟨b⟩). -/
lemma x3_convolve_split (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) (ψ : ℕ → ℂ) :
    XAltHalfPre.b2a_convolve p b ψ
      = (∑ r ∈ x3_orbit p b, ψ r * (((b * r) / p : ℕ) : ℂ))
        + ∑ r ∈ Finset.Icc 1 (p - 1) with r ∉ x3_orbit p b,
            ψ r * (((b * r) / p : ℕ) : ℂ) := by
  classical
  unfold XAltHalfPre.b2a_convolve
  have hs := Finset.sum_filter_add_sum_filter_not
    (s := Finset.Icc 1 (p - 1))
    (p := fun r : ℕ => r ∈ x3_orbit p b)
    (f := fun r : ℕ => ψ r * (((b * r) / p : ℕ) : ℂ))
  have hf : (Finset.Icc 1 (p - 1)).filter (fun r : ℕ => r ∈ x3_orbit p b) = x3_orbit p b :=
    x3_orbit_eq_Icc_filter p b hcop
  rw [hf] at hs
  exact hs.symm

-- ============================================================
-- ЭТАП 2 (г): КЛАССЫ-СМЕЖНЫЕ C_j = g^j·⟨b⟩ (j-й смежный класс орбиты)
-- ============================================================

/-- j-й класс: C_j = {g^j·r mod p : r ∈ ⟨b⟩} — умножение орбиты ⟨b⟩ на g^j.
При гипотезах этапа 3 (hg : orderOf (g : ZMod p) = p−1 — g примитивный корень,
hb3 : (b : ZMod p) = (g : ZMod p)^3, откуда ⟨b⟩ = ⟨g³⟩ = {x³ : единицы} —
кубы) это в точности три смежных класса C_0, C_1, C_2 подгруппы кубов
(индекс 3) группы единиц, разбивающие все вычеты Icc 1 (p−1). -/
def x3_cls (p b g : ℕ) (j : ℕ) : Finset ℕ :=
  (x3_orbit p b).image (fun r : ℕ => (g ^ j * r) % p)

/-- (a·b) % p ≠ 0 из a % p ≠ 0 и b % p ≠ 0 (p простое: p ∣ a·b ⟹ p∣a или p∣b). -/
lemma x3_mul_mod_ne_zero (p : ℕ) [Fact p.Prime] {a b : ℕ} (ha : a % p ≠ 0)
    (hb : b % p ≠ 0) : (a * b) % p ≠ 0 := by
  intro hz
  have hd : p ∣ a * b := Nat.dvd_of_mod_eq_zero hz
  have hd' : p ∣ a ∨ p ∣ b := (Nat.Prime.dvd_mul (Fact.out : p.Prime)).mp hd
  rcases hd' with hda | hdb
  · exact ha (Nat.mod_eq_zero_of_dvd hda)
  · exact hb (Nat.mod_eq_zero_of_dvd hdb)

/-- g^j — вычет-единица mod p из g % p ≠ 0 (индукция: (g^j·g)%p ≠ 0). -/
lemma x3_g_pow_mod_ne_zero (p : ℕ) [Fact p.Prime] {g : ℕ} (hg0 : g % p ≠ 0)
    (j : ℕ) : (g ^ j) % p ≠ 0 := by
  induction j with
  | zero =>
      have h1lt : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
      rw [pow_zero]
      rw [Nat.mod_eq_of_lt h1lt]
      norm_num
  | succ j ih =>
      rw [pow_succ]
      exact x3_mul_mod_ne_zero p ih hg0

/-- Примитивный корень g (порядок p−1) — вычет-единица: g % p ≠ 0
(иначе (g : ZMod p) = 0 и 0^(p−1) = 0 ≠ 1 = g^(p−1)). -/
lemma x3_g_mod_ne_zero_of_primitive (p : ℕ) [Fact p.Prime] {g : ℕ}
    (hg : orderOf (g : ZMod p) = p - 1) : g % p ≠ 0 := by
  intro hz
  have hg0 : (g : ZMod p) = 0 := by
    have hcast : ((g % p : ℕ) : ZMod p) = (g : ZMod p) := by
      exact (ZMod.natCast_eq_natCast_iff (g % p) g p).mpr (Nat.mod_modEq g p)
    simpa [hz] using hcast.symm
  have hpow : (g : ZMod p) ^ (p - 1) = 1 := by
    simpa [hg] using (pow_orderOf_eq_one (x := (g : ZMod p)))
  have hp1 : 0 < p - 1 := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hzpow : (0 : ZMod p) ^ (p - 1) = 0 := zero_pow (ne_of_gt hp1)
  have hone : (1 : ZMod p) ≠ 0 := ConvS3Real.a2_one_ne_zero_zmod p
  exact hone (by rw [← hpow, hg0, hzpow])

/-- Элементы класса C_j = g^j·⟨b⟩ — вычеты Icc 1 (p−1) (класс ⊆ единицы). -/
lemma x3_cls_mem_Icc (p b g : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hg0 : g % p ≠ 0) (j : ℕ) : ∀ r : ℕ, r ∈ x3_cls p b g j → r ∈ Finset.Icc 1 (p - 1) := by
  intro r hr
  rw [x3_cls, Finset.mem_image] at hr
  rcases hr with ⟨x, hx, rfl⟩
  rw [Finset.mem_Icc]
  constructor
  · have hxI := x3_orbit_mem_Icc p b hcop x hx
    have hne : (g ^ j * x) % p ≠ 0 := x3_mul_mod_ne_zero p
      (x3_g_pow_mod_ne_zero p hg0 j)
      (XAltHalfPre.b2a_mem_Icc_mod_ne_zero p hxI)
    have hpos : 0 < (g ^ j * x) % p := Nat.pos_of_ne_zero hne
    omega
  · have h1p : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
    have hlt : (g ^ j * x) % p < p := Nat.mod_lt (g ^ j * x) (by omega)
    omega

/-- C₀ = ⟨b⟩: умножение на g⁰ = 1 не меняет вычеты орбиты (r < p). -/
lemma x3_cls_0_eq_orbit (p b g : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) :
    x3_cls p b g 0 = x3_orbit p b := by
  ext r
  constructor
  · intro hr
    rw [x3_cls, Finset.mem_image] at hr
    rcases hr with ⟨x, hx, hrx⟩
    have hxI := x3_orbit_mem_Icc p b hcop x hx
    have hxlt : x < p := by
      have hxle : x ≤ p - 1 := (Finset.mem_Icc.mp hxI).2
      have h1p : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
      omega
    have hrx' : r = x := by
      calc
        r = (g ^ 0 * x) % p := hrx.symm
        _ = (1 * x) % p := by rw [pow_zero]
        _ = x % p := by rw [one_mul]
        _ = x := Nat.mod_eq_of_lt hxlt
    rw [hrx']
    exact hx
  · intro hr
    rw [x3_cls, Finset.mem_image]
    refine ⟨r, hr, ?_⟩
    have hrI := x3_orbit_mem_Icc p b hcop r hr
    have hrlt : r < p := by
      have hle : r ≤ p - 1 := (Finset.mem_Icc.mp hrI).2
      have h1p : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
      omega
    calc
      (g ^ 0 * r) % p = (1 * r) % p := by rw [pow_zero]
      _ = r % p := by rw [one_mul]
      _ = r := Nat.mod_eq_of_lt hrlt

/-- Мощность класса: card C_j = card ⟨b⟩ = (p−1)/3 (умножение на g^j —
инъекция на орбите: сокращение в поле ZMod p на g^j ≠ 0, r₁, r₂ < p). -/
lemma x3_cls_card (p b g : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = (p - 1) / 3)
    (hg : orderOf (g : ZMod p) = p - 1) (j : ℕ) :
    (x3_cls p b g j).card = (p - 1) / 3 := by
  have hg0 : g % p ≠ 0 := x3_g_mod_ne_zero_of_primitive p hg
  have hinj : Set.InjOn (fun r : ℕ => (g ^ j * r) % p) (x3_orbit p b : Set ℕ) := by
    intro r1 hr1 r2 hr2 h
    have hr1I := x3_orbit_mem_Icc p b hcop r1 hr1
    have hr2I := x3_orbit_mem_Icc p b hcop r2 hr2
    -- (g^j·r1) % p = (g^j·r2) % p → в ZMod p: g^j·r1 = g^j·r2 → r1 = r2 (поле)
    have h' : (g ^ j * r1) % p = (g ^ j * r2) % p := by
      simpa using h
    have hz : (((g ^ j * r1) % p : ℕ) : ZMod p) = (((g ^ j * r2) % p : ℕ) : ZMod p) := by
      exact congrArg (fun x : ℕ => (x : ZMod p)) h'
    have hz1 : ((g ^ j * r1 : ℕ) : ZMod p) = ((g ^ j * r2 : ℕ) : ZMod p) := by
      rw [← ConvS3Real.r3_zmod_mod_natCast p (g ^ j * r1)]
      rw [← ConvS3Real.r3_zmod_mod_natCast p (g ^ j * r2)]
      exact hz
    have hz2 : (g : ZMod p) ^ j * (r1 : ZMod p) = (g : ZMod p) ^ j * (r2 : ZMod p) := by
      simpa [Nat.cast_mul, Nat.cast_pow] using hz1
    have hgj0 : (g : ZMod p) ^ j ≠ 0 := by
      -- g — примитивный корень: (g : ZMod p)^(p−1) = 1, если g^j = 0 → 0 = 1
      have hpow : (g : ZMod p) ^ (p - 1) = 1 := by
        simpa [hg] using (pow_orderOf_eq_one (x := (g : ZMod p)))
      have hp1 : 0 < p - 1 := by
        have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
        omega
      intro h0
      have hzpow : ((g : ZMod p) ^ j) ^ (p - 1) = 0 := by
        rw [h0]
        exact zero_pow (ne_of_gt hp1)
      have hpow' : ((g : ZMod p) ^ j) ^ (p - 1) = 1 := by
        calc
          ((g : ZMod p) ^ j) ^ (p - 1) = (g : ZMod p) ^ (j * (p - 1)) := by rw [pow_mul]
          _ = (g : ZMod p) ^ ((p - 1) * j) := by rw [mul_comm j (p - 1)]
          _ = ((g : ZMod p) ^ (p - 1)) ^ j := by rw [← pow_mul]
          _ = 1 ^ j := by rw [hpow]
          _ = 1 := by simp
      have hone : (1 : ZMod p) ≠ 0 := ConvS3Real.a2_one_ne_zero_zmod p
      exact hone (hpow'.symm.trans hzpow)
    have hr1z : (r1 : ZMod p) = (r2 : ZMod p) := mul_left_cancel₀ hgj0 hz2
    -- r1, r2 ∈ Icc 1 (p−1): оба < p ⟹ равенство классов = равенство чисел (val)
    have hr1lt : r1 < p := by
      have hle : r1 ≤ p - 1 := (Finset.mem_Icc.mp hr1I).2
      have h1p : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
      omega
    have hr2lt : r2 < p := by
      have hle : r2 ≤ p - 1 := (Finset.mem_Icc.mp hr2I).2
      have h1p : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
      omega
    have hv1 : (r1 : ZMod p).val = r1 := by
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt hr1lt]
    have hv2 : (r2 : ZMod p).val = r2 := by
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt hr2lt]
    have hval : (r1 : ZMod p).val = (r2 : ZMod p).val := congrArg ZMod.val hr1z
    exact hv1.symm.trans (hval.trans hv2)
  calc
    (x3_cls p b g j).card = (x3_orbit p b).card := by
      unfold x3_cls
      exact Finset.card_image_of_injOn hinj
    _ = (p - 1) / 3 := by
      unfold x3_orbit
      rw [Finset.card_image_of_injOn]
      · simp
      · exact x3_injOn p b hp12 hord

-- ============================================================
-- §3. ЭТАП 3 (ЧАСТЬ A): СУММА ЭЙЗЕНШТЕЙНА E = Σ χ₂(r)·⌊b·r/p⌋ = −(b+1)·h₋
-- (χ₂ — символ Лежандра в ℂ; E-часть формулы x3_main Готова на уровне ℂ)
-- ============================================================

/-- χ₂(r) = (r/p) — символ Лежандра, значениями в ℂ (χ₂ = ψ₆³ в контексте
k=3; для конкретного ψ₆ связь ψ(r)³ = χ₂(r) даётся аксиомой hpsi3). -/
def x3_chi2 (p : ℕ) [Fact p.Prime] (r : ℕ) : ℂ :=
  (legendreSym p (r : ℤ) : ℂ)

/-- E = Σ_{r∈Icc 1 (p−1)} χ₂(r)·⌊b·r/p⌋ — сумма Эйзенштейна (в ℂ).
Определена как каст ℤ-свёртки ConvS4.s4_E (там символ Лежандра принимает
значения в ℤ) — так E наследует s4_main без переписывания b2a-механики. -/
def x3_E (p b : ℕ) [Fact p.Prime] : ℂ :=
  (ConvS4.s4_E p b : ℂ)

/-- p % 12 = 7 ⟹ p ≥ 5 (нужно для XAltHminus.a1_hminus_int). -/
lemma x3_five_le_of_mod12 (p : ℕ) (hp12 : p % 12 = 7) : 5 ≤ p := by
  have hdm : 12 * (p / 12) + p % 12 = p := Nat.div_add_mod p 12
  rw [hp12] at hdm
  omega

/-- Поточечный каст слагаемого s4_E: (↑(s4_ls p r · ⌊b·r/p⌋ : ℤ) : ℂ) =
(χ₂(r):ℂ)·(⌊b·r/p⌋:ℂ) (Int.cast_mul → s4_ls-unfold → Int.cast_natCast). -/
lemma x3_s4_summand_c (p b : ℕ) [Fact p.Prime] (r : ℕ) :
    ((ConvS4.s4_ls p r * (((b * r) / p : ℕ) : ℤ) : ℤ) : ℂ)
      = (legendreSym p (r : ℤ) : ℂ) * (((b * r) / p : ℕ) : ℂ) := by
  rw [Int.cast_mul]
  rw [ConvS4.s4_ls]
  rw [Int.cast_natCast]

/-- Мост «ℤ-форма ↔ ℂ-форма»: x3_E = Σ_{r∈Icc} (χ₂(r):ℂ)·(⌊b·r/p⌋:ℂ).
Перевод каста суммы: Int.cast_sum + поточечные касты (x3_s4_summand_c). -/
lemma x3_E_eq_sum (p b : ℕ) [Fact p.Prime] :
    x3_E p b =
      ∑ r ∈ Finset.Icc 1 (p - 1), x3_chi2 p r * (((b * r) / p : ℕ) : ℂ) := by
  unfold x3_E ConvS4.s4_E
  calc
    ((∑ r ∈ Finset.Icc 1 (p - 1),
        ConvS4.s4_ls p r * (((b * r) / p : ℕ) : ℤ) : ℤ) : ℂ)
        = ∑ r ∈ Finset.Icc 1 (p - 1),
            ((ConvS4.s4_ls p r * (((b * r) / p : ℕ) : ℤ) : ℤ) : ℂ) := by
          exact Int.cast_sum (R := ℂ) (Finset.Icc 1 (p - 1))
            (fun r : ℕ => ConvS4.s4_ls p r * (((b * r) / p : ℕ) : ℤ))
    _ = ∑ r ∈ Finset.Icc 1 (p - 1),
          (legendreSym p (r : ℤ) : ℂ) * (((b * r) / p : ℕ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro r _hr
          exact x3_s4_summand_c p b r
    _ = ∑ r ∈ Finset.Icc 1 (p - 1), x3_chi2 p r * (((b * r) / p : ℕ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro r _hr
          rfl

/-- Мост: ConvS4.s4_S p = XAltHminus.dirichletSum p (та же сумма Дирихле в двух
записях: по Icc 1 (p−1) [s4_S_eq_range] и по range p [dirichletSum]). -/
lemma x3_s4_S_eq_dirichlet (p : ℕ) [Fact p.Prime] :
    ConvS4.s4_S p = XAltHminus.dirichletSum p := by
  calc
    ConvS4.s4_S p = ∑ a ∈ Finset.range p, ConvS4.s4_ls p a * (a : ℤ) :=
      ConvS4.s4_S_eq_range p
    _ = ∑ a ∈ Finset.range p, legendreSym p (a : ℤ) * (a : ℤ) := by
          apply Finset.sum_congr rfl
          intro a _ha
          change legendreSym p (a : ℤ) * (a : ℤ) = legendreSym p (a : ℤ) * (a : ℤ)
          rfl
    _ = XAltHminus.dirichletSum p := rfl

/-- dirichletSum p = −(p:ℤ)·h₋(p) — «честная целостность» XAltHminus.a1_hminus_int
(p ≥ 5), переписанная через hminus p (без экзистенциала). -/
lemma x3_dirichlet_neg (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    XAltHminus.dirichletSum p = -(p : ℤ) * XAltHminus.hminus p := by
  rcases XAltHminus.a1_hminus_int p hp5 with ⟨h, hh, hd⟩
  rw [← hh] at hd
  exact hd

/-- (s4_S p : ℂ) = −(p:ℂ)·(h₋(p):ℂ): каст дирихлевой целостности в ℂ. -/
lemma x3_s4_S_c_neg (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    (ConvS4.s4_S p : ℂ) = -(p : ℂ) * (XAltHminus.hminus p : ℂ) := by
  rw [x3_s4_S_eq_dirichlet p]
  rw [x3_dirichlet_neg p hp5]
  rw [Int.cast_mul, Int.cast_neg]
  have hnn : (((p : ℕ) : ℤ) : ℂ) = (p : ℂ) := by rw [Int.cast_natCast]
  rw [hnn]

/-- КЛЮЧЕВАЯ E-ТЕОРЕМА (в ℂ, χ = символ Лежандра): при χ₂(b) = −1
    E = Σ_{r∈Icc 1 (p−1)} χ₂(r)·⌊b·r/p⌋ = −(b+1)·h₋(p).
Цепочка: x3_E = (s4_E : ℂ) [опр.] → каст ConvS4.s4_main: (p:ℂ)·E =
(b+1:ℂ)·(s4_S:ℂ) → s4_S = dirichletSum = −p·h₋ [x3_s4_S_c_neg] → сокращение
на p ≠ 0 в ℂ. -/
theorem x3_E_eq_neg_hminus (p b : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hcop : Nat.Coprime b p) (hχb : legendreSym p (b : ℤ) = -1) :
    x3_E p b = ((b : ℂ) + 1) * (-(XAltHminus.hminus p : ℂ)) := by
  have hp5 : 5 ≤ p := x3_five_le_of_mod12 p hp12
  have hmain := ConvS4.s4_main p b hcop hχb
  have hmain_c := congrArg (fun z : ℤ => (z : ℂ)) hmain
  have hpcast : (p : ℂ) = (((p : ℕ) : ℤ) : ℂ) := by rw [Int.cast_natCast]
  have hEq : (p : ℂ) * x3_E p b = ((b : ℂ) + 1) * (ConvS4.s4_S p : ℂ) := by
    calc
      (p : ℂ) * x3_E p b = (p : ℂ) * (ConvS4.s4_E p b : ℂ) := rfl
      _ = (((p : ℕ) : ℤ) : ℂ) * (ConvS4.s4_E p b : ℂ) := by rw [hpcast]
      _ = ((((p : ℕ) : ℤ) * ConvS4.s4_E p b : ℤ) : ℂ) := by rw [← Int.cast_mul]
      _ = ((((b + 1 : ℕ) : ℤ) * ConvS4.s4_S p : ℤ) : ℂ) := by
            simpa using hmain_c
      _ = (((b + 1 : ℕ) : ℤ) : ℂ) * (ConvS4.s4_S p : ℂ) := by rw [Int.cast_mul]
      _ = ((b : ℂ) + 1) * (ConvS4.s4_S p : ℂ) := by
            simp [Int.cast_natCast, Nat.cast_add]
  have hEq2 : (p : ℂ) * x3_E p b =
      (p : ℂ) * (((b : ℂ) + 1) * (-(XAltHminus.hminus p : ℂ))) := by
    rw [hEq]
    rw [x3_s4_S_c_neg p hp5]
    ring
  have hp0 : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  exact mul_left_cancel₀ hp0 hEq2

/-- χ₂(b) = −1 из ψ(b) = −1 и ψ³ = χ₂ (аксиома hpsi3): (ψ b)³ = (−1)³ = −1,
но (ψ b)³ = (χ₂(b):ℂ) — значение Лежандра восстанавливается из ℂ по
инъективности каста ℤ → ℂ. -/
lemma x3_chi2_b_neg_psi3 (p b : ℕ) [Fact p.Prime] {ψ : ℕ → ℂ}
    (hψb : ψ b = -1) (hpsi3 : ∀ r : ℕ, (ψ r) ^ 3 = (legendreSym p (r : ℤ) : ℂ)) :
    legendreSym p (b : ℤ) = -1 := by
  have hc : ((legendreSym p (b : ℤ) : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by
    calc
      ((legendreSym p (b : ℤ) : ℤ) : ℂ) = (ψ b) ^ 3 := (hpsi3 b).symm
      _ = (-1 : ℂ) ^ 3 := by rw [hψb]
      _ = -1 := by norm_num
      _ = ((-1 : ℤ) : ℂ) := by norm_num
  exact_mod_cast hc

/-- E-СУММА В ФОРМЕ ψ³ (готовый «кирпич» (3) плана x3_main): при ψ(b) = −1 и
ψ³ = χ₂ (hpsi3 — аксиома-связь, в теории ψ₆³ = χ₂) выполнено
    Σ_{r∈Icc 1 (p−1)} ψ(r)³·⌊b·r/p⌋ = −(b+1)·h₋(p)   (в ℂ).
Доказательство: поточечная замена ψ(r)³ ↦ χ₂(r) [hpsi3] → x3_E_eq_sum →
x3_E_eq_neg_hminus (χ₂(b) = −1 из x3_chi2_b_neg_psi3). -/
theorem x3_E_via_psi3 (p b : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hcop : Nat.Coprime b p) {ψ : ℕ → ℂ} (hψb : ψ b = -1)
    (hpsi3 : ∀ r : ℕ, (ψ r) ^ 3 = (legendreSym p (r : ℤ) : ℂ)) :
    (∑ r ∈ Finset.Icc 1 (p - 1), (ψ r) ^ 3 * (((b * r) / p : ℕ) : ℂ))
      = ((b : ℂ) + 1) * (-(XAltHminus.hminus p : ℂ)) := by
  have hχb : legendreSym p (b : ℤ) = -1 := x3_chi2_b_neg_psi3 (p := p) (b := b) hψb hpsi3
  calc
    (∑ r ∈ Finset.Icc 1 (p - 1), (ψ r) ^ 3 * (((b * r) / p : ℕ) : ℂ))
        = ∑ r ∈ Finset.Icc 1 (p - 1), x3_chi2 p r * (((b * r) / p : ℕ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro r _hr
          rw [hpsi3 r]
          rfl
    _ = x3_E p b := (x3_E_eq_sum p b).symm
    _ = ((b : ℂ) + 1) * (-(XAltHminus.hminus p : ℂ)) :=
          x3_E_eq_neg_hminus p b hp12 hcop hχb

-- ============================================================
-- §4. ЭТАП 3 (ЧАСТЬ B): Re-ПРОЕКЦИЯ И СБОРКА x3_main (ФИНАЛ k=3)
-- ============================================================

/-!
Вход ФИНАЛА (аксиома-«характерное тождество», заменяет формализацию
разбиения на классы g^j·⟨b⟩ — см. старый план в git-истории файла):
  hre_off: вне орбиты 2·Re ψ(r) + χ₂(r) = 0 (χ₂ = символ Лежандра в ℂ),
  hpsi3:   ψ(r)³ = χ₂(r) (ψ₆³ = χ₂ в теории; ⟹ на орбите χ₂ = ψ³ = ψ,
           т.к. там ψ = ±1 — x3_psi_orbit_two_valued);
Rê := XAltHalf.xh_rehat (как в x_alt_half.lean; импортирован).
Механика: C = b2a_convolve (по ВСЕМ r ∈ Icc 1 (p−1)), E = x3_E (та же
свёртка с χ₂ = ψ³). Поточечно на Icc: 2·Rê(ψ(r)⌊br/p⌋) + χ₂(r)⌊br/p⌋ =
3·ψ(r)⌊br/p⌋ на орбите и 0 вне ⟹ 2·Rê C + E = 3·X (x3_identity_3X);
затем b2a_half_bern (C = B₁,ψ·(b+1), ψ(b) = −1) + xh_rehat_bern_mul_b_add_one
(Rê(B·(b+1)) = (b+1)·Re B₁,ψ) и x3_E_eq_neg_hminus (E = −(b+1)·h₋) дают
x3_main: X = (b+1)·(2·Re B₁,ψ − h₋)/3. БЕЗ sorry.
-/

/-- Rê(w·⌊n⌋) = ↑(Re w)·⌊n⌋ для n : ℕ — вынос вещественного каста n из Re
(обобщение XAltHalf.xh_rehat_mul_ofNat_zero на ненулевую вещественную часть:
(⌊n⌋ : ℂ) = ((n : ℝ) : ℂ), затем xh_rehat_mul_real). -/
lemma x3_re_mul_ofNat (w : ℂ) (n : ℕ) :
    XAltHalf.xh_rehat (w * ((n : ℕ) : ℂ)) = (Complex.re w : ℂ) * ((n : ℕ) : ℂ) := by
  have hn : ((n : ℕ) : ℂ) = ((n : ℝ) : ℂ) := (Complex.ofReal_natCast n).symm
  calc
    XAltHalf.xh_rehat (w * ((n : ℕ) : ℂ)) = XAltHalf.xh_rehat (w * ((n : ℝ) : ℂ)) := by
          rw [hn]
    _ = (Complex.re w : ℂ) * ((n : ℝ) : ℂ) := XAltHalf.xh_rehat_mul_real w (n : ℝ)
    _ = (Complex.re w : ℂ) * ((n : ℕ) : ℂ) := by rw [← hn]

/-- ШАГ 1: НА ОРБИТЕ χ₂ = ψ (χ₂(r) = (r/p) в ℂ): из ψ³ = χ₂ (hpsi3) и
ψ = ±1 на орбите (x3_psi_orbit_two_valued: ψ(b^i) = (−1)^i из b2a_char
и ψ(b) = −1) получаем χ₂(r) = ψ(r)³ = ψ(r). -/
lemma x3_chi2_on_orbit (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    {ψ : ℕ → ℂ} (hψ : XAltHalfPre.b2a_char p ψ) (hψb : ψ b = -1)
    (hpsi3 : ∀ r : ℕ, (ψ r) ^ 3 = (legendreSym p (r : ℤ) : ℂ))
    (r : ℕ) (hr : r ∈ x3_orbit p b) :
    (legendreSym p (r : ℤ) : ℂ) = ψ r := by
  have h2v := x3_psi_orbit_two_valued p b hcop hψ hψb r hr
  rcases h2v with h1 | hneg1
  · calc
      (legendreSym p (r : ℤ) : ℂ) = (ψ r) ^ 3 := (hpsi3 r).symm
      _ = ψ r := by rw [h1]; norm_num
  · calc
      (legendreSym p (r : ℤ) : ℂ) = (ψ r) ^ 3 := (hpsi3 r).symm
      _ = ψ r := by rw [hneg1]; norm_num

/-- ШАГ 2: Rê-ЧЛЕНЫ ОРБИТЫ НЕ МЕНЯЮТСЯ: Rê(ψ(r)·⌊br/p⌋) = ψ(r)·⌊br/p⌋ для
r ∈ ⟨b⟩ (значения ψ на орбите = ±1 — XAltHalf.xh_rehat_two_valued). -/
lemma x3_re_orbit (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    {ψ : ℕ → ℂ} (hψ : XAltHalfPre.b2a_char p ψ) (hψb : ψ b = -1)
    (r : ℕ) (hr : r ∈ x3_orbit p b) :
    XAltHalf.xh_rehat (ψ r * (((b * r) / p : ℕ) : ℂ))
      = ψ r * (((b * r) / p : ℕ) : ℂ) := by
  exact XAltHalf.xh_rehat_two_valued (ψ r)
    (x3_psi_orbit_two_valued p b hcop hψ hψb r hr) (b * r / p)

/-- ШАГ 3: Rê-ЧЛЕНЫ ВНЕ ОРБИТЫ: Rê(ψ(r)·⌊br/p⌋) = −(1/2)·χ₂(r)·⌊br/p⌋
(в записи деления: = −(χ₂(r)·⌊br/p⌋)/2). Из hre_off (2·Re ψ(r)+χ₂(r)=0):
Re ψ(r) = −χ₂(r)/2, и x3_re_mul_ofNat выносит ⌊br/p⌋ из Rê. -/
lemma x3_off_re (p b : ℕ) [Fact p.Prime] {ψ : ℕ → ℂ}
    (hre_off : ∀ r : ℕ, r ∉ x3_orbit p b →
      (2 : ℂ) * (Complex.re (ψ r) : ℂ) + (legendreSym p (r : ℤ) : ℂ) = 0)
    (r : ℕ) (hr : r ∉ x3_orbit p b) :
    XAltHalf.xh_rehat (ψ r * (((b * r) / p : ℕ) : ℂ))
      = -(x3_chi2 p r * (((b * r) / p : ℕ) : ℂ)) / 2 := by
  have h2nz : (2 : ℂ) ≠ 0 := by norm_num
  have hh' : (2 : ℂ) * (Complex.re (ψ r) : ℂ) + x3_chi2 p r = 0 := by
    simpa [x3_chi2] using hre_off r hr
  have hA : (2 : ℂ) * (Complex.re (ψ r) : ℂ) = -x3_chi2 p r := by
    calc
      (2 : ℂ) * (Complex.re (ψ r) : ℂ)
          = ((2 : ℂ) * (Complex.re (ψ r) : ℂ) + x3_chi2 p r) - x3_chi2 p r := by ring
      _ = -x3_chi2 p r := by rw [hh']; ring
  have hcoef : (Complex.re (ψ r) : ℂ) = -x3_chi2 p r / 2 := by
    calc
      (Complex.re (ψ r) : ℂ) = ((2 : ℂ) * (Complex.re (ψ r) : ℂ)) / 2 := by
            field_simp [h2nz]
      _ = -x3_chi2 p r / 2 := by rw [hA]
  calc
    XAltHalf.xh_rehat (ψ r * (((b * r) / p : ℕ) : ℂ))
        = (Complex.re (ψ r) : ℂ) * (((b * r) / p : ℕ) : ℂ) :=
          x3_re_mul_ofNat (ψ r) ((b * r) / p)
    _ = (-x3_chi2 p r / 2) * (((b * r) / p : ℕ) : ℂ) := by rw [hcoef]
    _ = -(x3_chi2 p r * (((b * r) / p : ℕ) : ℂ)) / 2 := by
          field_simp [h2nz]

/-- ШАГ 4 (СБОРКА-ТОЖДЕСТВО): 3·X = 2·Rê C + E в ℂ, где X = Σ_{r∈⟨b⟩}ψ(r)·⌊br/p⌋,
C = b2a_convolve (свёртка по ВСЕМ r ∈ Icc 1 (p−1)), E = x3_E (сумма Эйзенштейна
с χ₂ в ℂ). Доказательство поточечно: Rê аддитивен (map_sum по Icc);
на орбите 2·Rê-член + χ₂·⌊⌋ = 2·ψ⌊⌋ + ψ⌊⌋ = 3·ψ⌊⌋ (x3_re_orbit +
x3_chi2_on_orbit); вне орбиты 2·Rê-член + χ₂·⌊⌋ = 0 (x3_re_mul_ofNat +
hre_off). Суммирование: 2·Rê C = 2·(Σ_⟨b⟩ Rê + Σ_вне Rê) [x3_convolve_split],
E = Σ_⟨b⟩ χ₂⌊⌋ + Σ_вне χ₂⌊⌋ [x3_E_eq_sum + фильтр-разбиение], Σ_⟨b⟩ χ₂⌊⌋ = X,
и «внешние» части гасят друг друга (2·(−χ₂/2) + χ₂ = 0). -/
theorem x3_identity_3X (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    {ψ : ℕ → ℂ} (hψ : XAltHalfPre.b2a_char p ψ) (hψb : ψ b = -1)
    (hpsi3 : ∀ r : ℕ, (ψ r) ^ 3 = (legendreSym p (r : ℤ) : ℂ))
    (hre_off : ∀ r : ℕ, r ∉ x3_orbit p b →
      (2 : ℂ) * (Complex.re (ψ r) : ℂ) + (legendreSym p (r : ℤ) : ℂ) = 0) :
    (3 : ℂ) * (∑ r ∈ x3_orbit p b, ψ r * (((b * r) / p : ℕ) : ℂ))
      = (2 : ℂ) * XAltHalf.xh_rehat (XAltHalfPre.b2a_convolve p b ψ) + x3_E p b := by
  classical
  let G : ℕ → ℂ := fun r => ψ r * (((b * r) / p : ℕ) : ℂ)
  let K : ℕ → ℂ := fun r => x3_chi2 p r * (((b * r) / p : ℕ) : ℂ)
  let Off : Finset ℕ := (Finset.Icc 1 (p - 1)).filter (fun r : ℕ => r ∉ x3_orbit p b)
  have hCsplit : XAltHalfPre.b2a_convolve p b ψ
      = (∑ r ∈ x3_orbit p b, G r) + ∑ r ∈ Off, G r := by
    simpa [G, Off] using x3_convolve_split p b hcop ψ
  have hReC : XAltHalf.xh_rehat (XAltHalfPre.b2a_convolve p b ψ)
      = (∑ r ∈ x3_orbit p b, G r) + ∑ r ∈ Off, XAltHalf.xh_rehat (G r) := by
    calc
      XAltHalf.xh_rehat (XAltHalfPre.b2a_convolve p b ψ)
          = XAltHalf.xh_rehat ((∑ r ∈ x3_orbit p b, G r) + ∑ r ∈ Off, G r) := by
            rw [hCsplit]
      _ = XAltHalf.xh_rehat (∑ r ∈ x3_orbit p b, G r)
            + XAltHalf.xh_rehat (∑ r ∈ Off, G r) := by rw [map_add]
      _ = (∑ r ∈ x3_orbit p b, G r) + XAltHalf.xh_rehat (∑ r ∈ Off, G r) := by
            congr 1
            calc
              XAltHalf.xh_rehat (∑ r ∈ x3_orbit p b, G r)
                  = ∑ r ∈ x3_orbit p b, XAltHalf.xh_rehat (G r) := by
                    exact map_sum XAltHalf.xh_rehat G (x3_orbit p b)
              _ = ∑ r ∈ x3_orbit p b, G r := by
                    apply Finset.sum_congr rfl
                    intro r hr
                    dsimp [G]
                    exact x3_re_orbit p b hcop hψ hψb r hr
      _ = (∑ r ∈ x3_orbit p b, G r) + ∑ r ∈ Off, XAltHalf.xh_rehat (G r) := by
            congr 1
            exact map_sum XAltHalf.xh_rehat G Off
  have hE : x3_E p b = (∑ r ∈ x3_orbit p b, K r) + ∑ r ∈ Off, K r := by
    have hEsum : x3_E p b = ∑ r ∈ Finset.Icc 1 (p - 1), K r := by
      simpa [K] using x3_E_eq_sum p b
    have hs := Finset.sum_filter_add_sum_filter_not
      (s := Finset.Icc 1 (p - 1))
      (p := fun r : ℕ => r ∈ x3_orbit p b)
      (f := K)
    have hf : (Finset.Icc 1 (p - 1)).filter (fun r : ℕ => r ∈ x3_orbit p b)
        = x3_orbit p b := x3_orbit_eq_Icc_filter p b hcop
    rw [hf] at hs
    calc
      x3_E p b = ∑ r ∈ Finset.Icc 1 (p - 1), K r := hEsum
      _ = (∑ r ∈ x3_orbit p b, K r) + ∑ r ∈ Off, K r := by
            simpa [Off] using hs.symm
  have hKorb : (∑ r ∈ x3_orbit p b, K r) = ∑ r ∈ x3_orbit p b, G r := by
    apply Finset.sum_congr rfl
    intro r hr
    dsimp [K, G, x3_chi2]
    rw [x3_chi2_on_orbit p b hcop hψ hψb hpsi3 r hr]
  have hOff : (2 : ℂ) * (∑ r ∈ Off, XAltHalf.xh_rehat (G r)) + ∑ r ∈ Off, K r = 0 := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun r hr => by
      have hro : r ∉ x3_orbit p b := (Finset.mem_filter.mp hr).2
      have hre : XAltHalf.xh_rehat (G r)
          = (Complex.re (ψ r) : ℂ) * (((b * r) / p : ℕ) : ℂ) := by
        dsimp [G]
        exact x3_re_mul_ofNat (ψ r) ((b * r) / p)
      have hzero : (2 : ℂ) * (Complex.re (ψ r) : ℂ) + x3_chi2 p r = 0 := by
        simpa [x3_chi2] using hre_off r hro
      calc
        (2 : ℂ) * XAltHalf.xh_rehat (G r) + K r
            = (2 : ℂ) * ((Complex.re (ψ r) : ℂ) * (((b * r) / p : ℕ) : ℂ)) + K r := by
              rw [hre]
        _ = ((2 : ℂ) * (Complex.re (ψ r) : ℂ) + x3_chi2 p r)
              * (((b * r) / p : ℕ) : ℂ) := by
              dsimp [K]
              ring
        _ = 0 := by rw [hzero]; ring)
  have hmain : (2 : ℂ) * XAltHalf.xh_rehat (XAltHalfPre.b2a_convolve p b ψ) + x3_E p b
      = 3 * (∑ r ∈ x3_orbit p b, G r) := by
    calc
      (2 : ℂ) * XAltHalf.xh_rehat (XAltHalfPre.b2a_convolve p b ψ) + x3_E p b
          = (2 : ℂ) * ((∑ r ∈ x3_orbit p b, G r) + ∑ r ∈ Off, XAltHalf.xh_rehat (G r))
              + ((∑ r ∈ x3_orbit p b, K r) + ∑ r ∈ Off, K r) := by
            rw [hReC, hE]
      _ = (3 : ℂ) * (∑ r ∈ x3_orbit p b, G r)
            + ((2 : ℂ) * (∑ r ∈ Off, XAltHalf.xh_rehat (G r)) + ∑ r ∈ Off, K r) := by
            rw [hKorb]
            ring
      _ = (3 : ℂ) * (∑ r ∈ x3_orbit p b, G r) + 0 := by rw [hOff]
      _ = 3 * (∑ r ∈ x3_orbit p b, G r) := by ring
  calc
    3 * (∑ r ∈ x3_orbit p b, ψ r * (((b * r) / p : ℕ) : ℂ))
        = 3 * (∑ r ∈ x3_orbit p b, G r) := by simp [G]
    _ = (2 : ℂ) * XAltHalf.xh_rehat (XAltHalfPre.b2a_convolve p b ψ) + x3_E p b :=
          hmain.symm

/-- ШАГ 5 (ФИНАЛ k=3): X = Σ_{i<T} d_i·(−1)^i = (b+1)·(2·Re B₁,ψ − h₋)/3 для
полного 3-рептенда p ≡ 7 (mod 12) (T = ord_p(b) = (p−1)/3), характера ψ
(b2a_char) с ψ(b) = −1, ψ³ = χ₂ (hpsi3: аксиома-связь ψ₆³ = Лежандр) и
«характерного тождества вне орбиты» hre_off (2·Re ψ(r) + χ₂(r) = 0, r ∉ ⟨b⟩).
Цепочка: x3_X_sgn_eq_orbit (X = Σ_⟨b⟩ ψ⌊⌋) → x3_identity_3X (3X = 2·Rê C + E)
→ b2a_half_bern + xh_rehat_bern_mul_b_add_one (2·Rê C = (b+1)·2·Re B₁,ψ,
(b:ℂ)+1 — вещественный скаляр) → x3_E_eq_neg_hminus (E = −(b+1)·h₋,
χ₂(b) = −1 из ψ(b) = −1 и ψ³ = χ₂) → деление на 3 в ℂ. -/
theorem x3_main (p b : ℕ) [Fact p.Prime] (hp12 : p % 12 = 7)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = (p - 1) / 3)
    {ψ : ℕ → ℂ} (hψ : XAltHalfPre.b2a_char p ψ) (hψb : ψ b = -1)
    (hpsi3 : ∀ r : ℕ, (ψ r) ^ 3 = (legendreSym p (r : ℤ) : ℂ))
    (hre_off : ∀ r : ℕ, r ∉ x3_orbit p b →
      (2 : ℂ) * (Complex.re (ψ r) : ℂ) + (legendreSym p (r : ℤ) : ℂ) = 0) :
    (∑ i ∈ Finset.range ((p - 1) / 3),
        (ConvS3Real.r3_d p b i : ℂ) * ((-1 : ℂ) ^ i))
      = (((b : ℂ) + 1) * (2 * (Complex.re (XAltHalfPre.b2a_bern p ψ) : ℂ)
          - (XAltHminus.hminus p : ℂ))) / 3 := by
  have hX := x3_X_sgn_eq_orbit p b hp12 hcop hord hψ hψb
  have hId := x3_identity_3X p b hcop hψ hψb hpsi3 hre_off
  have hReC : XAltHalf.xh_rehat (XAltHalfPre.b2a_convolve p b ψ)
      = ((b : ℂ) + 1) * (Complex.re (XAltHalfPre.b2a_bern p ψ) : ℂ) := by
    calc
      XAltHalf.xh_rehat (XAltHalfPre.b2a_convolve p b ψ)
          = XAltHalf.xh_rehat (XAltHalfPre.b2a_bern p ψ * ((b : ℂ) + 1)) := by
            congr 1
            rw [XAltHalfPre.b2a_half_bern p b hcop hψ hψb]
      _ = ((b : ℂ) + 1) * (Complex.re (XAltHalfPre.b2a_bern p ψ) : ℂ) :=
            XAltHalf.xh_rehat_bern_mul_b_add_one (XAltHalfPre.b2a_bern p ψ) b
  have hχb : legendreSym p (b : ℤ) = -1 := x3_chi2_b_neg_psi3 p b hψb hpsi3
  have hE : x3_E p b = ((b : ℂ) + 1) * (-(XAltHminus.hminus p : ℂ)) :=
    x3_E_eq_neg_hminus p b hp12 hcop hχb
  have hR : (2 : ℂ) * XAltHalf.xh_rehat (XAltHalfPre.b2a_convolve p b ψ) + x3_E p b
      = ((b : ℂ) + 1) * (2 * (Complex.re (XAltHalfPre.b2a_bern p ψ) : ℂ)
          - (XAltHminus.hminus p : ℂ)) := by
    rw [hReC, hE]
    ring
  have hEq : (3 : ℂ) * (∑ r ∈ x3_orbit p b, ψ r * (((b * r) / p : ℕ) : ℂ))
      = ((b : ℂ) + 1) * (2 * (Complex.re (XAltHalfPre.b2a_bern p ψ) : ℂ)
          - (XAltHminus.hminus p : ℂ)) := hId.trans hR
  have h3nz : (3 : ℂ) ≠ 0 := by norm_num
  calc
    (∑ i ∈ Finset.range ((p - 1) / 3),
        (ConvS3Real.r3_d p b i : ℂ) * ((-1 : ℂ) ^ i))
        = ∑ r ∈ x3_orbit p b, ψ r * (((b * r) / p : ℕ) : ℂ) := hX
    _ = ((3 : ℂ) * (∑ r ∈ x3_orbit p b, ψ r * (((b * r) / p : ℕ) : ℂ))) / 3 := by
          field_simp [h3nz]
    _ = (((b : ℂ) + 1) * (2 * (Complex.re (XAltHalfPre.b2a_bern p ψ) : ℂ)
          - (XAltHminus.hminus p : ℂ))) / 3 := by rw [hEq]

/-!
СТАТУС ФИНАЛА: x3_main rc=0 (см. дату компиляции). Шаги 1-3 — кирпичи
x3_chi2_on_orbit / x3_re_orbit / x3_off_re; сборка — x3_identity_3X;
финал — x3_main. Остаток плана (разбиение единиц на классы g^j·⟨b⟩ и
ВЫВОД hre_off/hpsi3 из примитивного корня) — отдельная задача (см. отчёт).
-/

end XAltK3
