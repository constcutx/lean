import Mathlib

import conv_s4

/-!
# x_alt_half_pre.lean — РАЗВЕДКА (B2a): свёртка с характером ψ порядка 4 (k=2, half)

Цель (подготовка к B2 — общей теореме X = (b+1)·Re B₁,ψ₄ для half-reptend
p ≡ 5 (mod 8), ord_p(b) = (p−1)/2, ψ = ψ₄(g) = i). Здесь формализуем
КОМПЛЕКСНЫЙ ФУНДАМЕНТ — абстрактную свёртку с характером:

    C_ψ(b) := Σ_{r=1}^{p−1} ψ(r)·⌊b·r/p⌋ ,   ψ : ℕ → ℂ
    S_ψ     := Σ_{r=1}^{p−1} ψ(r)·r          («сумма Дирихле» в ℂ)
    B₁,ψ    := S_ψ / p                        (обобщённое число Бернулли)

ТЕОРЕМА (b2a_convolve_formula): для простого p, gcd(b,p) = 1 и ψ,
удовлетворяющей аксиомам b2a_char:
    C_ψ(b) = B₁,ψ · (b − ψ(b)⁻¹) ,
где ψ(b)⁻¹ — обратный элемент в ℂ (для характеров = сопряжённый ψ̄(b);
формула Гирстмайра–Миди: Σ χ(r)⌊br/p⌋ = B₁,χ·(b − χ̄(b)) — theorems.md;
для χ порядка 4 она доказана в conv_s3_real.lean/conv_s4.lean (s4_main)).

ВЫВОД ДЛЯ k=2 (half, p ≡ 5 mod 8): там ψ₄(b) = −1 (b порождает подгруппу
QR порядка (p−1)/2, ψ₄(b)² = χ(b) = 1 и b ∉ 4-х степеней ⟹ ψ₄(b) = −1),
поэтому ψ(b)⁻¹ = −1 и C = B₁,ψ₄·(b+1) — структурный аналог s4_main:
    (p:ℂ)·C = ((b:ℂ)+1)·S_ψ     (b2a_main_half).
(Численная проверка b=10, p = 13,157,197,293,373,557: сходится, Re B₁,ψ₄ =
−1,−1,1,−3,−3,1 = X/11 — согласуется с witness_half.lean.)

О РОЛИ АКСИОМ (разведка: минимальность гипотез). Для самой свёртки нужны
только три свойства ψ : ℕ → ℂ (b2a_char):
  (1) hmod — инвариантность к классу mod p: ψ(x % p) = ψ x;
  (2) hmul — мультипликативность на вычетах-единицах: x,y ≠ 0 (mod p) ⟹
      ψ(x·y) = ψ x · ψ y;
  (3) hne0 — ψ не зануляется на единицах (даёт ψ(b)⁻¹ корректно).
Свойства ψ⁴ = 1 и ψ² = χ_Legendre ДЛЯ САМОЙ СВЁРТКИ НЕ НУЖНЫ — они войдут
на шаге B2 (Re-проекция: (B₁,ψ + B₁,ψ̄)/2, и вычисление ψ₄(b) = −1).
Конструкция конкретного ψ₄ на (ZMod p)ˣ (по примитивному g: ψ₄(g^j) = i^j)
и проверка b2a_char для неё — тоже задача B2 (в этом файле ψ абстрактна).

ПЛАН ДЛЯ B2 (x_alt_half.lean) по этому каркасу:
  1) ψ₄ : ℕ → ℂ (ψ₄(r) = i^{индекс j}, r = g^j mod p) + b2a_char для ψ₄;
  2) b2a_main_half даёт (p:ℂ)·Σψ₄(r)⌊br/p⌋ = (b+1)·S_{ψ₄};
  3) та же теорема для ψ̄₄ (или сопряжение обеих частей);
  4) полусумма: (1/2)(B_{ψ₄}+B_{ψ̄₄}) = Re B₁,ψ₄, а левая часть после
     перехода от всех r к орбите b^i (i < (p−1)/2) даёт знакопеременную
     сумму цифр X = Σ_i (−1)^i d_i (как в conv_s3_real/conv_s4: длинное
     деление + биекция r_i = b^i mod p, уже формализованные там).

САМОДОСТАТОЧНОСТЬ: import Mathlib + import conv_s4 (переиспользуем только
НАТУРАЛЬНО-ЗНАЧНЫЕ леммы: деление в столбик s4_term_floor_mod_eq и биекцию
φ(x) = (b·x) % p на Icc 1 (p−1): s4_phi_mem/s4_phi_inj/s4_phi_surj);
namespace XAltHalfPre, префикс b2a_. БЕЗ sorry.
-/

noncomputable section

open scoped BigOperators

namespace XAltHalfPre

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ (ℂ-версия свёртки/сумм Бернулли)
-- ============================================================

/-- Свёртка с характером ψ : ℕ → ℂ (значения в ℂ): C = Σ_{r∈Icc 1 (p−1)} ψ(r)·⌊b·r/p⌋. -/
def b2a_convolve (p b : ℕ) (ψ : ℕ → ℂ) : ℂ :=
  ∑ r ∈ Finset.Icc 1 (p - 1), ψ r * (((b * r) / p : ℕ) : ℂ)

/-- Сумма Дирихле (в ℂ): S_ψ = Σ_{r∈Icc 1 (p−1)} ψ(r)·r (ср. s4_S в conv_s4.lean,
там же в ℤ с χ; здесь — с абстрактным ψ в ℂ). -/
def b2a_dirsum (p : ℕ) (ψ : ℕ → ℂ) : ℂ :=
  ∑ r ∈ Finset.Icc 1 (p - 1), ψ r * (r : ℂ)

/-- Обобщённое число Бернулли: B₁,ψ = S_ψ / p (в ℂ; p : ℕ кастуется в ℂ). -/
def b2a_bern (p : ℕ) (ψ : ℕ → ℂ) : ℂ :=
  b2a_dirsum p ψ / (p : ℂ)

-- ============================================================
-- §2. МИНИМАЛЬНЫЕ АКСИОМЫ «ХАРАКТЕРА» ψ : ℕ → ℂ
-- ============================================================

/-- Аксиомы характера (достаточные для свёртки; см. шапку — обсуждение):
hmod — зависимость только от класса по mod p; hmul — мультипликативность на
вычетах-единицах; hne0 — невырожденность на единицах. -/
def b2a_char (p : ℕ) (ψ : ℕ → ℂ) : Prop :=
  (∀ x : ℕ, ψ (x % p) = ψ x) ∧
    (∀ ⦃x y : ℕ⦄, x % p ≠ 0 → y % p ≠ 0 → ψ (x * y) = ψ x * ψ y) ∧
      ∀ x : ℕ, x % p ≠ 0 → ψ x ≠ 0

/-- Извлечение (1): ψ(x % p) = ψ x. -/
lemma b2a_char_mod (p : ℕ) {ψ : ℕ → ℂ} (hψ : b2a_char p ψ) (x : ℕ) :
    ψ (x % p) = ψ x :=
  (hψ.1 x)

/-- Извлечение (2): мультипликативность на единицах. -/
lemma b2a_char_mul (p : ℕ) {ψ : ℕ → ℂ} (hψ : b2a_char p ψ) ⦃x y : ℕ⦄
    (hx : x % p ≠ 0) (hy : y % p ≠ 0) :
    ψ (x * y) = ψ x * ψ y :=
  (hψ.2.1 hx hy)

/-- Извлечение (3): ψ x ≠ 0 для вычета-единицы x. -/
lemma b2a_char_ne_zero (p : ℕ) {ψ : ℕ → ℂ} (hψ : b2a_char p ψ) (x : ℕ)
    (hx : x % p ≠ 0) : ψ x ≠ 0 :=
  (hψ.2.2 x hx)

-- ============================================================
-- §3. ВСПОМОГАТЕЛЬНАЯ АРИФМЕТИКА
-- ============================================================

/-- Из Nat.Coprime a p (p простое) следует a % p ≠ 0 (иначе p ∣ a ∣ gcd). -/
lemma b2a_coprime_mod_ne_zero (p : ℕ) [Fact p.Prime] {a : ℕ}
    (hcop : Nat.Coprime a p) : a % p ≠ 0 := by
  intro hz
  have hpd : p ∣ a := Nat.dvd_of_mod_eq_zero hz
  have hg : p ∣ Nat.gcd a p := Nat.dvd_gcd hpd (dvd_refl p)
  have h1 : p ∣ 1 := by simpa [hcop] using hg
  have hp1 : p = 1 := Nat.dvd_one.mp h1
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
  omega

/-- Вычет r ∈ Icc 1 (p−1) — единица по mod p: r % p ≠ 0 (r < p и 1 ≤ r). -/
lemma b2a_mem_Icc_mod_ne_zero (p : ℕ) [Fact p.Prime] {r : ℕ}
    (hr : r ∈ Finset.Icc 1 (p - 1)) : r % p ≠ 0 := by
  rcases Finset.mem_Icc.mp hr with ⟨h1, hle⟩
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
  have hrp : r < p := by omega
  have hrp' : r % p = r := Nat.mod_eq_of_lt hrp
  rw [hrp']
  omega

/-- Точное равенство в ℂ (аналог ConvS4.s4_term_floor_mod_eq, rc=0; в ℤ-версии
mod_cast не проходит из-за Int.subNatNat — кастуем ℕ-тождество Nat.div_add_mod):
p·⌊b·r/p⌋ = b·r − (b·r mod p) (все числа кастуются в ℂ). -/
theorem b2a_term_floor_mod_eq (p b r : ℕ) :
    (p : ℂ) * (((b * r) / p : ℕ) : ℂ) = ((b * r : ℕ) : ℂ) - (((b * r) % p : ℕ) : ℂ) := by
  have hnat : (b * r) % p + p * ((b * r) / p) = b * r := by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc] using (Nat.div_add_mod (b * r) p)
  have hz : (((b * r) % p : ℕ) : ℂ) + (p : ℂ) * (((b * r) / p : ℕ) : ℂ)
      = ((b * r : ℕ) : ℂ) := by
    exact_mod_cast hnat
  calc
    (p : ℂ) * (((b * r) / p : ℕ) : ℂ)
        = (((b * r) % p : ℕ) : ℂ) + (p : ℂ) * (((b * r) / p : ℕ) : ℂ)
            - (((b * r) % p : ℕ) : ℂ) := by
          ring
    _ = ((b * r : ℕ) : ℂ) - (((b * r) % p : ℕ) : ℂ) := by
          rw [hz]

-- ============================================================
-- §4. БИЕКЦИЯ φ(x) = (b·x) % p НА Icc 1 (p−1) И ПЕРЕИНДЕКСАЦИЯ
-- (натуральные факты φ — из ConvS4: s4_phi_mem/inj/surj, rc=0)
-- ============================================================

/-- Переиндексация: Σ_{x∈Icc} G((b·x)%p) = Σ_{y∈Icc} G y (φ — биекция Icc;
доказательство — Finset.sum_bij по образцу s4_sum_bij_phi/ConvS4). -/
theorem b2a_sum_bij_phi (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (G : ℕ → ℂ) :
    (∑ x ∈ Finset.Icc 1 (p - 1), G ((b * x) % p)) = ∑ y ∈ Finset.Icc 1 (p - 1), G y := by
  classical
  exact Finset.sum_bij (s := Finset.Icc 1 (p - 1)) (t := Finset.Icc 1 (p - 1))
    (f := fun x : ℕ => G ((b * x) % p)) (g := G) (fun x hx => (b * x) % p)
    (by
      intro x hx
      exact ConvS4.s4_phi_mem p b hcop hx)
    (by
      intro x₁ hx₁ x₂ hx₂ h
      exact ConvS4.s4_phi_inj p b hcop hx₁ hx₂ h)
    (by
      intro y hy
      rcases ConvS4.s4_phi_surj p b hcop y hy with ⟨x, hx, hxy⟩
      exact ⟨x, hx, hxy⟩)
    (by
      intro x hx
      rfl)

-- ============================================================
-- §5. ХАРАКТЕРНЫЕ ТОЖДЕСТВА НА СЛАГАЕМЫХ
-- ============================================================

/-- КЛЮЧЕВОЕ тождество (мультипликативность на вычетах): для единиц b
(hcop) и r ∈ Icc: ψ(φ(r)) = ψ(b)·ψ(r), φ(r) = (b·r) % p.
Цепочка: hmod возвращает ψ((b·r)%p) = ψ(b·r) [класс], затем hmul (b, r —
единицы). -/
theorem b2a_psi_phi_mul (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    {ψ : ℕ → ℂ} (hψ : b2a_char p ψ) {r : ℕ} (hr : r ∈ Finset.Icc 1 (p - 1)) :
    ψ ((b * r) % p) = ψ b * ψ r := by
  have hb0 : b % p ≠ 0 := b2a_coprime_mod_ne_zero (p := p) (a := b) hcop
  have hr0 : r % p ≠ 0 := b2a_mem_Icc_mod_ne_zero p hr
  calc
    ψ ((b * r) % p) = ψ (b * r) := by
      rw [b2a_char_mod p hψ (b * r)]
    _ = ψ b * ψ r := by
      exact b2a_char_mul p hψ hb0 hr0

/-- Обращённая форма: ψ(r) = ψ(b)⁻¹·ψ(φ(r)) (в ℂ; из b2a_psi_phi_mul и
ψ(b) ≠ 0 — hne0). Нужна для «выноса» ψ(b)⁻¹ из второй суммы свёртки. -/
lemma b2a_psi_r_inv (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    {ψ : ℕ → ℂ} (hψ : b2a_char p ψ) {r : ℕ} (hr : r ∈ Finset.Icc 1 (p - 1)) :
    ψ r = (ψ b)⁻¹ * ψ ((b * r) % p) := by
  have hb0 : b % p ≠ 0 := b2a_coprime_mod_ne_zero (p := p) (a := b) hcop
  have hψb0 : ψ b ≠ 0 := b2a_char_ne_zero p hψ b hb0
  calc
    ψ r = (ψ b)⁻¹ * ψ b * ψ r := by
      rw [inv_mul_cancel₀ hψb0]
      ring
    _ = (ψ b)⁻¹ * (ψ b * ψ r) := by
      ring
    _ = (ψ b)⁻¹ * ψ ((b * r) % p) := by
      rw [b2a_psi_phi_mul p b hcop hψ hr]

-- ============================================================
-- §6. РАЗЛОЖЕНИЕ: (p:ℂ)·C = Σ ψ(r)·(b·r − (b·r)%p) = b·S_ψ − T₂
-- ============================================================

/-- Шаг (а): (p:ℂ)·C = Σ_{r∈Icc} ψ(r)·((b·r:ℂ) − ((b·r)%p:ℂ)) — вносим
(p:ℂ) под сумму и применяем поточечно b2a_term_floor_mod_eq. -/
theorem b2a_p_mul_convolve (p b : ℕ) (ψ : ℕ → ℂ) :
    (p : ℂ) * b2a_convolve p b ψ =
      ∑ r ∈ Finset.Icc 1 (p - 1),
        ψ r * (((b * r : ℕ) : ℂ) - (((b * r) % p : ℕ) : ℂ)) := by
  unfold b2a_convolve
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hd := b2a_term_floor_mod_eq p b r
  calc
    (p : ℂ) * (ψ r * (((b * r) / p : ℕ) : ℂ))
        = ψ r * ((p : ℂ) * (((b * r) / p : ℕ) : ℂ)) := by
          ring
    _ = ψ r * (((b * r : ℕ) : ℂ) - (((b * r) % p : ℕ) : ℂ)) := by
          rw [hd]

/-- Первая сумма из разложения: Σ ψ(r)·(b·r:ℂ) = (b:ℂ)·S_ψ. -/
theorem b2a_first_b (p b : ℕ) (ψ : ℕ → ℂ) :
    (∑ r ∈ Finset.Icc 1 (p - 1), ψ r * ((b * r : ℕ) : ℂ)) = (b : ℂ) * b2a_dirsum p ψ := by
  unfold b2a_dirsum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Nat.cast_mul]
  ring

/-- Шаг (б): расщепление суммы на (b:ℂ)·S_ψ и «вторую сумму» T₂ =
Σ ψ(r)·((b·r)%p:ℂ) (субтракция сумм + b2a_first_b). -/
theorem b2a_split (p b : ℕ) (ψ : ℕ → ℂ) :
    (∑ r ∈ Finset.Icc 1 (p - 1),
        ψ r * (((b * r : ℕ) : ℂ) - (((b * r) % p : ℕ) : ℂ)))
      = (b : ℂ) * b2a_dirsum p ψ
        - ∑ r ∈ Finset.Icc 1 (p - 1), ψ r * (((b * r) % p : ℕ) : ℂ) := by
  calc
    (∑ r ∈ Finset.Icc 1 (p - 1),
        ψ r * (((b * r : ℕ) : ℂ) - (((b * r) % p : ℕ) : ℂ)))
        = ∑ r ∈ Finset.Icc 1 (p - 1),
            (ψ r * ((b * r : ℕ) : ℂ) - ψ r * (((b * r) % p : ℕ) : ℂ)) := by
          apply Finset.sum_congr rfl
          intro r hr
          ring
    _ = (∑ r ∈ Finset.Icc 1 (p - 1), ψ r * ((b * r : ℕ) : ℂ))
        - ∑ r ∈ Finset.Icc 1 (p - 1), ψ r * (((b * r) % p : ℕ) : ℂ) := by
          rw [Finset.sum_sub_distrib]
    _ = (b : ℂ) * b2a_dirsum p ψ
        - ∑ r ∈ Finset.Icc 1 (p - 1), ψ r * (((b * r) % p : ℕ) : ℂ) := by
          rw [b2a_first_b p b ψ]

-- ============================================================
-- §7. ВТОРАЯ СУММА: T₂ = Σ ψ(r)·((b·r)%p:ℂ) = ψ(b)⁻¹·S_ψ
-- ============================================================

/-- Вторая сумма свёртки: T₂ = ψ(b)⁻¹·S_ψ. Шаги: поточечно ψ(r) =
ψ(b)⁻¹·ψ(φ(r)) (b2a_psi_r_inv); выносим ψ(b)⁻¹ (Finset.mul_sum);
переиндексация y = φ(r) (b2a_sum_bij_phi); остаётся S_ψ по определению. -/
theorem b2a_second (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    {ψ : ℕ → ℂ} (hψ : b2a_char p ψ) :
    (∑ r ∈ Finset.Icc 1 (p - 1), ψ r * (((b * r) % p : ℕ) : ℂ))
      = (ψ b)⁻¹ * b2a_dirsum p ψ := by
  calc
    (∑ r ∈ Finset.Icc 1 (p - 1), ψ r * (((b * r) % p : ℕ) : ℂ))
        = ∑ r ∈ Finset.Icc 1 (p - 1),
            (ψ b)⁻¹ * (ψ ((b * r) % p) * (((b * r) % p : ℕ) : ℂ)) := by
          apply Finset.sum_congr rfl
          intro r hr
          calc
            ψ r * (((b * r) % p : ℕ) : ℂ)
                = ((ψ b)⁻¹ * ψ ((b * r) % p)) * (((b * r) % p : ℕ) : ℂ) := by
                  rw [b2a_psi_r_inv p b hcop hψ hr]
            _ = (ψ b)⁻¹ * (ψ ((b * r) % p) * (((b * r) % p : ℕ) : ℂ)) := by
                  ring
    _ = (ψ b)⁻¹ * (∑ r ∈ Finset.Icc 1 (p - 1),
            ψ ((b * r) % p) * (((b * r) % p : ℕ) : ℂ)) := by
          rw [Finset.mul_sum]
    _ = (ψ b)⁻¹ * (∑ y ∈ Finset.Icc 1 (p - 1), ψ y * (y : ℂ)) := by
          rw [b2a_sum_bij_phi p b hcop (fun t : ℕ => ψ t * (t : ℂ))]
    _ = (ψ b)⁻¹ * b2a_dirsum p ψ := by
          rfl

-- ============================================================
-- §8. ГЛАВНЫЕ ТЕОРЕМЫ (свёртка = B₁,ψ·(b − ψ(b)⁻¹))
-- ============================================================

/-- ЯДРО: (p:ℂ)·C_ψ(b) = (b − ψ(b)⁻¹)·S_ψ — комплексный аналог s4_main
(p·E = (b+1)·S в ℤ; здесь — для абстрактного характера, «b − ψ(b)⁻¹» вместо
«b+1»). Цепочка: разложение → расщепление → вторая сумма → ring. -/
theorem b2a_main (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    {ψ : ℕ → ℂ} (hψ : b2a_char p ψ) :
    (p : ℂ) * b2a_convolve p b ψ = ((b : ℂ) - (ψ b)⁻¹) * b2a_dirsum p ψ := by
  calc
    (p : ℂ) * b2a_convolve p b ψ
        = ∑ r ∈ Finset.Icc 1 (p - 1),
            ψ r * (((b * r : ℕ) : ℂ) - (((b * r) % p : ℕ) : ℂ)) :=
          b2a_p_mul_convolve p b ψ
    _ = (b : ℂ) * b2a_dirsum p ψ
        - ∑ r ∈ Finset.Icc 1 (p - 1), ψ r * (((b * r) % p : ℕ) : ℂ) :=
          b2a_split p b ψ
    _ = (b : ℂ) * b2a_dirsum p ψ - (ψ b)⁻¹ * b2a_dirsum p ψ := by
          rw [b2a_second p b hcop hψ]
    _ = ((b : ℂ) - (ψ b)⁻¹) * b2a_dirsum p ψ := by
          ring

/-- Мост: S_ψ = (p:ℂ)·B₁,ψ (B₁,ψ = S_ψ/p; p ≠ 0 в ℂ — p простое). -/
theorem b2a_dirsum_eq (p : ℕ) [Fact p.Prime] (ψ : ℕ → ℂ) :
    b2a_dirsum p ψ = (p : ℂ) * b2a_bern p ψ := by
  unfold b2a_bern
  have hp0 : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  field_simp [hp0]

/-- ФИНАЛ РАЗВЕДКИ (B-форма): C_ψ(b) = B₁,ψ·(b − ψ(b)⁻¹).
Из b2a_main: (p:ℂ)·C = (b−ψ(b)⁻¹)·S_ψ; S_ψ = (p:ℂ)·B₁,ψ; распределяем и
сокращаем на (p:ℂ) ≠ 0. -/
theorem b2a_convolve_formula (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    {ψ : ℕ → ℂ} (hψ : b2a_char p ψ) :
    b2a_convolve p b ψ = b2a_bern p ψ * ((b : ℂ) - (ψ b)⁻¹) := by
  have hp0 : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  have hEq : (p : ℂ) * b2a_convolve p b ψ
      = (p : ℂ) * (b2a_bern p ψ * ((b : ℂ) - (ψ b)⁻¹)) := by
    calc
      (p : ℂ) * b2a_convolve p b ψ
          = ((b : ℂ) - (ψ b)⁻¹) * b2a_dirsum p ψ :=
            b2a_main p b hcop hψ
      _ = ((b : ℂ) - (ψ b)⁻¹) * ((p : ℂ) * b2a_bern p ψ) := by
            rw [b2a_dirsum_eq p ψ]
      _ = (p : ℂ) * (b2a_bern p ψ * ((b : ℂ) - (ψ b)⁻¹)) := by
            ring
  exact mul_left_cancel₀ hp0 hEq

-- ============================================================
-- §9. СПЕЦИАЛИЗАЦИЯ ДЛЯ k=2 (half): ψ(b) = −1 ⟹ C = B₁,ψ·(b+1)
-- ============================================================

/-- (p-форма, half): при ψ(b) = −1 выполнено (p:ℂ)·C = ((b:ℂ)+1)·S_ψ —
ТОЧНЫЙ структурный аналог ConvS4.s4_main: (p:ℤ)·E = ((b+1:ℕ):ℤ)·S.
Для ψ₄ (порядка 4) и b порядка (p−1)/2 при p ≡ 5 (mod 8) условие ψ(b) = −1
выполнено (см. шапку) — это вход B2. -/
theorem b2a_main_half (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    {ψ : ℕ → ℂ} (hψ : b2a_char p ψ) (hψb : ψ b = -1) :
    (p : ℂ) * b2a_convolve p b ψ = ((b : ℂ) + 1) * b2a_dirsum p ψ := by
  have hmain := b2a_main p b hcop hψ
  calc
    (p : ℂ) * b2a_convolve p b ψ = ((b : ℂ) - (ψ b)⁻¹) * b2a_dirsum p ψ := hmain
    _ = ((b : ℂ) - ((-1 : ℂ)⁻¹)) * b2a_dirsum p ψ := by
          rw [hψb]
    _ = ((b : ℂ) + 1) * b2a_dirsum p ψ := by
          have hinv : ((-1 : ℂ)⁻¹) = -1 := by norm_num
          rw [hinv]
          ring

/-- (B-форма, half): при ψ(b) = −1: C_ψ(b) = B₁,ψ·(b+1) — именно эта форма
даёт в B2 (после ψ̄₄-пары и Re-проекции) X = (b+1)·Re B₁,ψ₄. -/
theorem b2a_half_bern (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    {ψ : ℕ → ℂ} (hψ : b2a_char p ψ) (hψb : ψ b = -1) :
    b2a_convolve p b ψ = b2a_bern p ψ * ((b : ℂ) + 1) := by
  have hformula := b2a_convolve_formula p b hcop hψ
  calc
    b2a_convolve p b ψ = b2a_bern p ψ * ((b : ℂ) - (ψ b)⁻¹) := hformula
    _ = b2a_bern p ψ * ((b : ℂ) - ((-1 : ℂ)⁻¹)) := by
          rw [hψb]
    _ = b2a_bern p ψ * ((b : ℂ) + 1) := by
          have hinv : ((-1 : ℂ)⁻¹) = -1 := by norm_num
          rw [hinv]
          ring

end XAltHalfPre
