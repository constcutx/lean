import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# giri_survey.lean — GIRI-SURVEY: Theorem 1 из обзора Girstmair, arXiv:2509.21094

Машино-проверяемая формализация **Theorem 1** обзора
K. Girstmair, «Power residues, digit expansions and relative class numbers»,
arXiv:2509.21094 (2025), §2 «The `b`-deviation vector» и §3 «Characters and Bernoulli
numbers», а также её следствия §4 «Quadratic residues» (q = 2).

## Точные обозначения статьи (§2–§3)

* `p` — простое, `q` — чётный делитель `p−1`, `H ⊆ G = (Z/pZ)^×` — единственная
  подгруппа индекса `q`; `(k)_p ∈ {0,…,p−1}` — представитель `k mod p`.
* **функция девиации цифр** (6):  `θ_b(k) = (b·(k)_p − (b·k)_p) / p`
  (для `k ∈ {1,…,p−1}` это `⌊b·k/p⌋` — наши floor-twist объекты `d_i` из
  `ath/lean/x_alt_convolve.lean`, где `X = Σ_i (−1)^i·d_i`).
  В файле: `theta p b k` (периодическая по `k mod p`, как в статье).
* (7): `θ_b(k) + θ_b(p−k) = b−1`.
* класс-суммы `S_C^(b) = Σ_{k∈C} θ_b(k)`, ожидание (8) `E^(b) = (b−1)(p−1)/(2q)`,
  девиация `T_C^(b) = S_C^(b) − E^(b)`, вектор `T^(b) = (T_1,…,T_n)`, `n = q/2`.
* **числа Бернулли** (§3): `B_χ = (1/p)·Σ_{k=1}^{p−1} χ(k)·k`
  (в файле: `Bchi p χ = p⁻¹ · Ssum p χ`, `Ssum p χ = Σ_{k=1}^{p−1} k·χ(k)`).
* **Theorem 1** (§3): для `χ ∈ X⁻` (нечётного характера `G/H`; после отождествления
  χ с вектором `(χ(C_j))` и эрмитова скалярного произведения)
    `⟨T^(b), χ⟩ = (b − χ(b))·B_χ̄ / 2`,  `χ̄` — сопряжённый характер.
  Вычисление в файле — для линейного спаривания над `χ` (без сопряжения):
    `Σ_{k=1}^{p−1} θ_b(k)·χ(k) = (b − χ(b)⁻¹)·S(χ)/p = (b − χ(b)⁻¹)·B_χ`
  (эквивалентно: та же теорема для `χ̄` даёт `(b − χ(b))·B_χ̄`, т.к. `(χ̄)⁻¹ = χ`).

## Что доказано (без sorry/axiom/admit/unsafe)

* `theta_spec`, `theta_of_lt`, `theta_paper` — точное соответствие определению (6);
* `giri_core_p` — **ядро Theorem 1**: `p·Σ_{k} θ_b(k)χ(k) = (b − χ(b)⁻¹)·S(χ)`
  для **любого** характера `χ : MulChar (ZMod p) ℂ` (любого порядка; нечётность,
  константность на классах, факторизация через `G/H` не требуются на этом шаге —
  они нужны лишь для перехода от суммы по `k` к вектору `T` по классам);
* `giri_thm1_core` — форма `Σθχ = (b − χ(b)⁻¹)·B_χ`;
* `giri_thm1_core_mul` — безинверсная форма `χ(b)·Σθχ = (b·χ(b) − 1)·B_χ`;
* `chi2` — квадратичный (лежандров) характер как `MulChar (ZMod p) ℂ`;
* `giri_thm1_q2` — **случай q = 2**: `p·Σ_k χ₂(k)θ_b(k) = (b − χ₂(b))·S(χ₂)`
  (χ₂ веществен: `χ₂(b)⁻¹ = χ₂(b)`);
* `sum_theta_total` — `2·Σ_{k=1}^{p−1} θ_b(k) = (b−1)(p−1)`;
* `giri_q2_deviation` — **следствие (11) §4** в форме
  `S_QR − (b−1)(p−1)/4 = (b − χ₂(b))·B_{χ₂}/2`
  (ср. статью: `T_C = −(b−χ₂(b))h₂⁻/2`, где `B_{χ₂} = −h₂⁻`).

## Численная проверка (python3, вне Lean)

Соотношения проверены для p = 7, 11, 13, 19, b = 2..12 и всех нечётных характеров
порядков q | p−1: ядро `Σθχ = (b−χ(b)⁻¹)B_χ` выполнялось **всегда**;
векторная форма `⟨T,χ⟩ = (b−χ(b))B_χ̄/2` — при `p ≡ q+1 (mod 2q)` и `q ≡ 2 (mod 4)`
(при `q ≡ 0 (mod 4)` выбор «половины» классов `g^{2(j−1)}` в статье не даёт по одному
классу из пары `C, −C`: например p = 13, q = 4, и векторная формула в буквальной
форме статьи нарушается — ядро при этом верно).

## Связь с нашим аппаратом

`θ_b(k) = ⌊b·k/p⌋` — в точности `r3_d p b i` (и `s4_E`-свёртка) из
`x_alt_convolve.lean`/`conv_s4.lean`, а `xac_main` (`X = −(b+1)h₋`) — это случай
`q = 2` Theorem 1 при `χ₂(b) = −1` (`b` — первообразный корень) и `B_{χ₂} = −h₋`;
см. `giri_thm1_q2` + `sum_bij_phi` (наша переиндексация `r ↦ (b·r) mod p` — тот же
шаг, что `s4_second`/`s4_sum_bij_phi` в `conv_s4.lean`).
-/

noncomputable section

open scoped BigOperators

namespace GiriSurvey

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ (§2–§3 статьи)
-- ============================================================

/-- **Функция девиации цифр** Girstmair (6):
`θ_b(k) = (b·(k)_p − (b·k)_p)/p`, где `(n)_p = n % p` — представитель `n mod p`.
Эквивалентно `θ_b(k) = b·(k % p) / p` (Nat-деление = floor); ср. `theta_paper`. -/
def theta (p b k : ℕ) : ℕ := b * (k % p) / p

/-- Сумма Дирихле `S(χ) = Σ_{k=1}^{p−1} χ(k)·k` — «числитель» `B_χ`
(ср. `dirichletSum` в `x_alt_hminus.lean` и `xkn_Sall` в `x_alt_kn.lean`). -/
def Ssum (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 (p - 1), (k : ℂ) * χ (k : ZMod p)

/-- **Обобщённое число Бернулли** (§3 статьи): `B_χ = (1/p)·Σ_{k=1}^{p−1} χ(k)·k`. -/
def Bchi (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) : ℂ :=
  (p : ℂ)⁻¹ * Ssum p χ

/-- «Полная floor-twist χ-сумма»
`A_b(χ) = Σ_{k=1}^{p−1} θ_b(k)·χ(k) = Σ_{k=1}^{p−1} ⌊b·k/p⌋·χ(k)`.
Ср. статью: `2⟨T^(b),χ⟩ = Σ_{C∈G/H} S_C^(b)χ(C) − E^(b)·Σ_C χ(C) =
A_b(χ)` при `χ ≠ 1` (второй член исчезает по ортогональности). -/
def Atheta (p b : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 (p - 1), (theta p b k : ℂ) * χ (k : ZMod p)

-- ============================================================
-- §2. θ_b: ЭЛЕМЕНТАРНЫЕ СВОЙСТВА
-- ============================================================

/-- `(b·(k)_p) mod p = (b·k) mod p`: остаток не меняется при замене `k` на `k mod p`. -/
lemma mul_mod_eq (p b k : ℕ) : (b * (k % p)) % p = (b * k) % p := by
  conv_rhs => rw [← Nat.mod_add_div k p]
  rw [Nat.mul_add, Nat.mul_left_comm b p (k / p)]
  rw [Nat.add_mul_mod_self_left]

/-- Тождество деления (Nat-форма (6)): `b·(k)_p = p·θ_b(k) + (b·k)_p`. -/
lemma theta_spec_nat (p b k : ℕ) : b * (k % p) = p * theta p b k + (b * k) % p := by
  have h : (b * (k % p)) % p + p * ((b * (k % p)) / p) = b * (k % p) := by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_comm, Nat.mul_left_comm,
      Nat.mul_assoc] using (Nat.div_add_mod (b * (k % p)) p)
  rw [mul_mod_eq p b k] at h
  unfold theta
  rw [Nat.add_comm]
  exact h.symm

/-- Точная форма (6) в `ℤ`: `p·θ_b(k) = b·(k)_p − (b·k)_p`. -/
lemma theta_spec (p b k : ℕ) :
    (p : ℤ) * (theta p b k : ℤ) = (b : ℤ) * ((k % p : ℕ) : ℤ) - (((b * k) % p : ℕ) : ℤ) := by
  have h := theta_spec_nat p b k
  have hz : (p : ℤ) * (theta p b k : ℤ) + (((b * k) % p : ℕ) : ℤ)
      = (b : ℤ) * ((k % p : ℕ) : ℤ) := by
    have hz' : ((p * theta p b k + (b * k) % p : ℕ) : ℤ) = ((b * (k % p) : ℕ) : ℤ) := by
      rw [h]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at hz'
    exact hz'
  rw [eq_sub_iff_add_eq]
  exact hz

/-- Формула статьи (6) буквально: `θ_b(k) = (b·(k)_p − (b·k)_p)/p`. -/
lemma theta_paper (p b k : ℕ) (hp : 0 < p) :
    theta p b k = (b * (k % p) - (b * k) % p) / p := by
  have h : b * (k % p) - (b * k) % p = p * (b * (k % p) / p) := by
    have h0 : (b * (k % p)) % p + p * (b * (k % p) / p) = b * (k % p) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_comm, Nat.mul_left_comm,
        Nat.mul_assoc] using (Nat.div_add_mod (b * (k % p)) p)
    rw [← mul_mod_eq p b k]
    exact (Nat.eq_sub_of_add_eq' h0).symm
  unfold theta
  rw [h, Nat.mul_comm p (b * (k % p) / p)]
  exact (Nat.mul_div_left (b * (k % p) / p) hp).symm

/-- Для `k < p`: `θ_b(k) = ⌊b·k/p⌋` — в точности наши floor-twist цифры `d` из
`x_alt_convolve.lean` (`r3_d p b i = (b·r_i)/p`). -/
lemma theta_of_lt (p b k : ℕ) (hk : k < p) : theta p b k = b * k / p := by
  unfold theta
  rw [Nat.mod_eq_of_lt hk]

/-- Версия `theta_spec` для `k < p` (используется в суммах по `Icc 1 (p−1)`). -/
lemma theta_spec_lt (p b k : ℕ) (hk : k < p) :
    (p : ℤ) * (theta p b k : ℤ) = (b : ℤ) * (k : ℤ) - (((b * k) % p : ℕ) : ℤ) := by
  have h := theta_spec p b k
  rw [Nat.mod_eq_of_lt hk] at h
  exact h

-- ============================================================
-- §3. ZMOD-ВСПОМОГАТЕЛЬНОЕ
-- ============================================================

/-- Каст остатка: `((a % p : ℕ) : ZMod p) = (a : ZMod p)`. -/
lemma zmod_mod_natCast (p a : ℕ) : ((a % p : ℕ) : ZMod p) = (a : ZMod p) :=
  (ZMod.natCast_eq_natCast_iff (a % p) a p).mpr (Nat.mod_modEq a p)

/-- Из `¬ p ∣ b` (при простом `p`): `(b : ZMod p) ≠ 0`. -/
lemma zmod_natCast_ne_zero (p b : ℕ) [Fact p.Prime] (hb : ¬ p ∣ b) : (b : ZMod p) ≠ 0 := by
  intro hz
  have hval : b % p = 0 := by
    have := congrArg ZMod.val hz
    simpa [ZMod.val_natCast] using this
  exact hb (Nat.dvd_of_mod_eq_zero hval)

-- ============================================================
-- §4. ПЕРЕИНДЕКСАЦИЯ φ(k) = (b·k) mod p НА Icc 1 (p−1)
-- (ср. conv_s4.lean §6: s4_phi_mem / s4_phi_inj / s4_phi_surj / s4_sum_bij_phi)
-- ============================================================

/-- `(b·x) mod p ≠ 0` для `1 ≤ x ≤ p−1` при `p ∤ b`. -/
lemma phi_ne_zero (p b : ℕ) [Fact p.Prime] (hb : ¬ p ∣ b) {x : ℕ}
    (hx1 : 1 ≤ x) (hxp : x ≤ p - 1) : (b * x) % p ≠ 0 := by
  intro hz
  have hp : p.Prime := Fact.out
  have hpbx : p ∣ b * x := Nat.dvd_of_mod_eq_zero hz
  rcases hp.dvd_mul.mp hpbx with hb' | hx'
  · exact hb hb'
  · have hxpos : 0 < x := by omega
    have hle : p ≤ x := Nat.le_of_dvd hxpos hx'
    omega

/-- φ отображает `Icc 1 (p−1)` в себя. -/
lemma phi_mem (p b : ℕ) [Fact p.Prime] (hb : ¬ p ∣ b) {x : ℕ}
    (hx : x ∈ Finset.Icc 1 (p - 1)) : (b * x) % p ∈ Finset.Icc 1 (p - 1) := by
  have hp0 : 0 < p := Nat.Prime.pos (Fact.out : p.Prime)
  rcases Finset.mem_Icc.mp hx with ⟨hx1, hx2⟩
  have hne : (b * x) % p ≠ 0 := phi_ne_zero p b hb hx1 hx2
  have hlt : (b * x) % p < p := Nat.mod_lt (b * x) hp0
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- φ инъективен на `Icc 1 (p−1)` (сокращение на `b ≠ 0` в поле `ZMod p`). -/
lemma phi_inj (p b : ℕ) [Fact p.Prime] (hb : ¬ p ∣ b) {x₁ x₂ : ℕ}
    (hx₁ : x₁ ∈ Finset.Icc 1 (p - 1)) (hx₂ : x₂ ∈ Finset.Icc 1 (p - 1))
    (h : (b * x₁) % p = (b * x₂) % p) : x₁ = x₂ := by
  have hb0 : (b : ZMod p) ≠ 0 := zmod_natCast_ne_zero p b hb
  have hz0 := congrArg (fun t : ℕ => (t : ZMod p)) h
  rw [zmod_mod_natCast p (b * x₁), zmod_mod_natCast p (b * x₂)] at hz0
  rw [Nat.cast_mul, Nat.cast_mul] at hz0
  have hxy : (x₁ : ZMod p) = (x₂ : ZMod p) := mul_left_cancel₀ hb0 hz0
  have hv := congrArg ZMod.val hxy
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  rcases Finset.mem_Icc.mp hx₁ with ⟨_, hx₁p⟩
  rcases Finset.mem_Icc.mp hx₂ with ⟨_, hx₂p⟩
  rw [Nat.mod_eq_of_lt (by omega : x₁ < p), Nat.mod_eq_of_lt (by omega : x₂ < p)] at hv
  exact hv

/-- φ сюръективен на `Icc 1 (p−1)`: прообраз `y` — `((b : ZMod p)⁻¹·y).val`. -/
lemma phi_surj (p b : ℕ) [Fact p.Prime] (hb : ¬ p ∣ b) :
    ∀ y, y ∈ Finset.Icc 1 (p - 1) → ∃ x, x ∈ Finset.Icc 1 (p - 1) ∧ (b * x) % p = y := by
  intro y hy
  have hp0 : 0 < p := Nat.Prime.pos (Fact.out : p.Prime)
  rcases Finset.mem_Icc.mp hy with ⟨hy1, hy2⟩
  have hylt : y < p := by omega
  have hypos : 0 < y := by omega
  have hpd : ¬ p ∣ y := by
    intro hd
    have hle : p ≤ y := Nat.le_of_dvd hypos hd
    omega
  have hy0 : (y : ZMod p) ≠ 0 := fun hz => hpd ((ZMod.natCast_eq_zero_iff y p).mp hz)
  have hb0 : (b : ZMod p) ≠ 0 := zmod_natCast_ne_zero p b hb
  let x0 : ZMod p := (b : ZMod p)⁻¹ * (y : ZMod p)
  have hx0 : x0 ≠ 0 := mul_ne_zero (inv_ne_zero hb0) hy0
  let x : ℕ := x0.val
  refine ⟨x, ?_, ?_⟩
  · have hxv : x0.val ≠ 0 := by
      intro hv0
      apply hx0
      calc x0 = (x0.val : ZMod p) := (ZMod.natCast_zmod_val x0).symm
        _ = 0 := by rw [hv0]; norm_num
    have hxge1 : 1 ≤ x := by omega
    have hxlt : x < p := ZMod.val_lt x0
    exact Finset.mem_Icc.mpr ⟨hxge1, by omega⟩
  · have hxdef : (x : ZMod p) = x0 := by
      dsimp [x]
      exact ZMod.natCast_zmod_val x0
    have hmain : (((b * x) % p : ℕ) : ZMod p) = ((y : ℕ) : ZMod p) := by
      calc (((b * x) % p : ℕ) : ZMod p) = ((b * x : ℕ) : ZMod p) :=
            zmod_mod_natCast p (b * x)
        _ = (b : ZMod p) * (x : ZMod p) := by rw [Nat.cast_mul]
        _ = (b : ZMod p) * x0 := by rw [hxdef]
        _ = (b : ZMod p) * ((b : ZMod p)⁻¹ * (y : ZMod p)) := rfl
        _ = ((b : ZMod p) * (b : ZMod p)⁻¹) * (y : ZMod p) := by rw [← mul_assoc]
        _ = (y : ZMod p) := by rw [mul_inv_cancel₀ hb0, one_mul]
    have hv := congrArg ZMod.val hmain
    rw [ZMod.val_natCast, ZMod.val_natCast] at hv
    have hltφ : (b * x) % p < p := Nat.mod_lt (b * x) hp0
    rw [Nat.mod_eq_of_lt hltφ, Nat.mod_eq_of_lt hylt] at hv
    exact hv

/-- **Переиндексация** (биекция φ): `Σ_{k∈Icc} g((b·k) mod p) = Σ_{y∈Icc} g(y)`. -/
lemma sum_bij_phi (p b : ℕ) [Fact p.Prime] (hb : ¬ p ∣ b) {M : Type*} [AddCommMonoid M]
    (g : ℕ → M) :
    (∑ k ∈ Finset.Icc 1 (p - 1), g ((b * k) % p)) = ∑ y ∈ Finset.Icc 1 (p - 1), g y := by
  classical
  exact Finset.sum_bij (s := Finset.Icc 1 (p - 1)) (t := Finset.Icc 1 (p - 1))
    (f := fun k : ℕ => g ((b * k) % p)) (g := g)
    (fun x _ => (b * x) % p)
    (by intro x hx; exact phi_mem p b hb hx)
    (by intro x₁ hx₁ x₂ hx₂ h; exact phi_inj p b hb hx₁ hx₂ h)
    (by
      intro y hy
      rcases phi_surj p b hb y hy with ⟨x, hx, hxy⟩
      exact ⟨x, hx, hxy⟩)
    (by intro x _; rfl)

-- ============================================================
-- §5. ЯДРО THEOREM 1: РАЗЛОЖЕНИЕ Σθχ И ПЕРЕИНДЕКСАЦИЯ
-- ============================================================

/-- **(L1) Разложение**: `p·A_b(χ) = b·S(χ) − Σ_k ((b·k) mod p)·χ(k)`
(умножаем (6) на `χ(k)` и суммируем — первый шаг вычисления в доказательстве
Theorem 1 статьи). -/
theorem theta_decomp (p b : ℕ) [Fact p.Prime] (_hb : ¬ p ∣ b)
    (χ : MulChar (ZMod p) ℂ) :
    (p : ℂ) * Atheta p b χ
      = (b : ℂ) * Ssum p χ
        - ∑ k ∈ Finset.Icc 1 (p - 1), (((b * k) % p : ℕ) : ℂ) * χ (k : ZMod p) := by
  have hp2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
  calc (p : ℂ) * Atheta p b χ
      = ∑ k ∈ Finset.Icc 1 (p - 1), (p : ℂ) * ((theta p b k : ℂ) * χ (k : ZMod p)) := by
          unfold Atheta
          rw [Finset.mul_sum]
    _ = ∑ k ∈ Finset.Icc 1 (p - 1),
          ((b : ℂ) * ((k : ℂ) * χ (k : ZMod p))
            - (((b * k) % p : ℕ) : ℂ) * χ (k : ZMod p)) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hklt : k < p := by
            rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
            omega
          have hspec := theta_spec_lt p b k hklt
          have hspecC : (p : ℂ) * (theta p b k : ℂ)
              = (b : ℂ) * (k : ℂ) - (((b * k) % p : ℕ) : ℂ) := by
            have := congrArg (fun z : ℤ => (z : ℂ)) hspec
            push_cast at this
            exact this
          calc (p : ℂ) * ((theta p b k : ℂ) * χ (k : ZMod p))
              = ((p : ℂ) * (theta p b k : ℂ)) * χ (k : ZMod p) := by ring
            _ = ((b : ℂ) * (k : ℂ) - (((b * k) % p : ℕ) : ℂ)) * χ (k : ZMod p) := by
                  rw [hspecC]
            _ = (b : ℂ) * ((k : ℂ) * χ (k : ZMod p))
                  - (((b * k) % p : ℕ) : ℂ) * χ (k : ZMod p) := by ring
    _ = (∑ k ∈ Finset.Icc 1 (p - 1), (b : ℂ) * ((k : ℂ) * χ (k : ZMod p)))
          - ∑ k ∈ Finset.Icc 1 (p - 1), (((b * k) % p : ℕ) : ℂ) * χ (k : ZMod p) := by
          rw [Finset.sum_sub_distrib]
    _ = (b : ℂ) * (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℂ) * χ (k : ZMod p))
          - ∑ k ∈ Finset.Icc 1 (p - 1), (((b * k) % p : ℕ) : ℂ) * χ (k : ZMod p) := by
          rw [Finset.mul_sum]
    _ = (b : ℂ) * Ssum p χ
          - ∑ k ∈ Finset.Icc 1 (p - 1), (((b * k) % p : ℕ) : ℂ) * χ (k : ZMod p) := rfl

/-- **(L2) Переиндексация второй суммы** (ключевой шаг статьи:
`χ(k) = χ(b)⁻¹·χ((b·k)_p)` + биекция `k ↦ (b·k) mod p`):
`Σ_k ((b·k) mod p)·χ(k) = χ(b)⁻¹·S(χ)`. -/
theorem theta_reindex (p b : ℕ) [Fact p.Prime] (hb : ¬ p ∣ b)
    (χ : MulChar (ZMod p) ℂ) :
    (∑ k ∈ Finset.Icc 1 (p - 1), (((b * k) % p : ℕ) : ℂ) * χ (k : ZMod p))
      = (χ (b : ZMod p))⁻¹ * Ssum p χ := by
  have hb0 : (b : ZMod p) ≠ 0 := zmod_natCast_ne_zero p b hb
  have hχb0 : χ (b : ZMod p) ≠ 0 :=
    MulChar.apply_ne_zero_iff.mpr ⟨Units.mk0 (b : ZMod p) hb0, rfl⟩
  have hchi_phi : ∀ k : ℕ, χ (((b * k) % p : ℕ) : ZMod p)
      = χ (b : ZMod p) * χ (k : ZMod p) := by
    intro k
    rw [← map_mul]
    congr 1
    rw [zmod_mod_natCast, Nat.cast_mul]
  have hchi_step : ∀ k : ℕ, χ (k : ZMod p)
      = (χ (b : ZMod p))⁻¹ * χ (((b * k) % p : ℕ) : ZMod p) := by
    intro k
    rw [hchi_phi k, ← mul_assoc, inv_mul_cancel₀ hχb0, one_mul]
  calc (∑ k ∈ Finset.Icc 1 (p - 1), (((b * k) % p : ℕ) : ℂ) * χ (k : ZMod p))
      = ∑ k ∈ Finset.Icc 1 (p - 1),
          (((b * k) % p : ℕ) : ℂ)
            * ((χ (b : ZMod p))⁻¹ * χ (((b * k) % p : ℕ) : ZMod p)) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [hchi_step k]
    _ = (χ (b : ZMod p))⁻¹
          * ∑ k ∈ Finset.Icc 1 (p - 1),
              (((b * k) % p : ℕ) : ℂ) * χ (((b * k) % p : ℕ) : ZMod p) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
    _ = (χ (b : ZMod p))⁻¹
          * ∑ y ∈ Finset.Icc 1 (p - 1), (y : ℂ) * χ (y : ZMod p) := by
          rw [sum_bij_phi p b hb (fun y : ℕ => (y : ℂ) * χ (y : ZMod p))]
    _ = (χ (b : ZMod p))⁻¹ * Ssum p χ := rfl

-- ============================================================
-- §6. THEOREM 1 (§3): Σθχ = (b − χ(b)⁻¹)·B_χ
-- ============================================================

/-- **Ядро Theorem 1** (форма с `p`): для любого характера `χ : MulChar (ZMod p) ℂ`
(в статье — для нечётных `χ` классов `G/H`; на шаге суммирования по `k` это
не требуется) и `p ∤ b`:
`p · Σ_{k=1}^{p−1} θ_b(k)·χ(k) = (b − χ(b)⁻¹)·S(χ)`,
т.е. `Σθχ = (b − χ(b)⁻¹)·B_χ`. -/
theorem giri_core_p (p b : ℕ) [Fact p.Prime] (hb : ¬ p ∣ b)
    (χ : MulChar (ZMod p) ℂ) :
    (p : ℂ) * Atheta p b χ
      = ((b : ℂ) - (χ (b : ZMod p))⁻¹) * Ssum p χ := by
  rw [theta_decomp p b hb χ, theta_reindex p b hb χ]
  ring

/-- **Theorem 1** (Girstmair arXiv:2509.21094, §3) в линейной форме:
`Σ_{k=1}^{p−1} θ_b(k)·χ(k) = (b − χ(b)⁻¹)·B_χ`,
где `B_χ = (1/p)Σ χ(k)k`. Это `(b − χ̄(b))·B_χ`, т.е. сопряжённая форма
напечатанного `⟨T^(b),χ⟩ = (b − χ(b))·B_χ̄/2` (эрмитово спаривание вектора
девиаций с вектором характера; ср. доказательство статьи, где суммирование по
классам `G/H` даёт `2⟨T,χ⟩ = Σ_k θ_b(k)χ(k)` при `Σ_C χ(C) = 0`). -/
theorem giri_thm1_core (p b : ℕ) [Fact p.Prime] (hb : ¬ p ∣ b)
    (χ : MulChar (ZMod p) ℂ) :
    Atheta p b χ = ((b : ℂ) - (χ (b : ZMod p))⁻¹) * Bchi p χ := by
  have hp0 : (p : ℂ) ≠ 0 := by
    have := (Fact.out : p.Prime).ne_zero
    exact_mod_cast this
  have h := giri_core_p p b hb χ
  have hBS : (p : ℂ) * Bchi p χ = Ssum p χ := by
    unfold Bchi
    rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
  calc Atheta p b χ
      = (p : ℂ)⁻¹ * ((p : ℂ) * Atheta p b χ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hp0, one_mul]
    _ = (p : ℂ)⁻¹ * (((b : ℂ) - (χ (b : ZMod p))⁻¹) * Ssum p χ) := by rw [h]
    _ = ((b : ℂ) - (χ (b : ZMod p))⁻¹) * Bchi p χ := by
          calc (p : ℂ)⁻¹ * (((b : ℂ) - (χ (b : ZMod p))⁻¹) * Ssum p χ)
              = ((b : ℂ) - (χ (b : ZMod p))⁻¹) * ((p : ℂ)⁻¹ * Ssum p χ) := by ring
            _ = ((b : ℂ) - (χ (b : ZMod p))⁻¹) * Bchi p χ := by
                  rw [show Bchi p χ = (p : ℂ)⁻¹ * Ssum p χ from rfl]

/-- Theorem 1, безинверсная форма: `χ(b)·Σθχ = (b·χ(b) − 1)·B_χ`. -/
theorem giri_thm1_core_mul (p b : ℕ) [Fact p.Prime] (hb : ¬ p ∣ b)
    (χ : MulChar (ZMod p) ℂ) :
    χ (b : ZMod p) * Atheta p b χ
      = ((b : ℂ) * χ (b : ZMod p) - 1) * Bchi p χ := by
  have hb0 : (b : ZMod p) ≠ 0 := zmod_natCast_ne_zero p b hb
  have hχb0 : χ (b : ZMod p) ≠ 0 :=
    MulChar.apply_ne_zero_iff.mpr ⟨Units.mk0 (b : ZMod p) hb0, rfl⟩
  have h := giri_thm1_core p b hb χ
  calc χ (b : ZMod p) * Atheta p b χ
      = χ (b : ZMod p) * (((b : ℂ) - (χ (b : ZMod p))⁻¹) * Bchi p χ) := by rw [h]
    _ = ((b : ℂ) * χ (b : ZMod p) - 1) * Bchi p χ := by
          rw [sub_mul, mul_sub]
          rw [show χ (b : ZMod p) * ((b : ℂ) * Bchi p χ)
                = (b : ℂ) * χ (b : ZMod p) * Bchi p χ by ring]
          rw [show χ (b : ZMod p) * ((χ (b : ZMod p))⁻¹ * Bchi p χ) = Bchi p χ by
                rw [← mul_assoc, mul_inv_cancel₀ hχb0, one_mul]]
          ring

-- ============================================================
-- §7. КВАДРАТИЧНЫЙ ХАРАКТЕР χ₂ (Лежандр) СО ЗНАЧЕНИЯМИ В ℂ
-- ============================================================

/-- χ₂ — квадратичный (лежандров) характер `ZMod p → ℂ`; на `x` значение
`quadraticChar (ZMod p) x ∈ {0, ±1}` (`= legendreSym p x`), вложенное в `ℂ`. -/
def chi2 (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ where
  toFun a := (quadraticChar (ZMod p) a : ℂ)
  map_one' := by simp
  map_mul' a b := by
    rw [map_mul]
    norm_num
  map_nonunit' a ha := by
    rw [MulChar.map_nonunit (quadraticChar (ZMod p)) ha]
    norm_num

/-- Значение χ₂ на элементе: `χ₂(a) = ((quadraticChar (ZMod p) a : ℤ) : ℂ)`. -/
lemma chi2_apply (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    chi2 p a = (quadraticChar (ZMod p) a : ℂ) := rfl

/-- `χ₂(a)² = 1` для `a ≠ 0`. -/
lemma chi2_sq (p : ℕ) [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    chi2 p a * chi2 p a = 1 := by
  have h := quadraticChar_sq_one (F := ZMod p) ha
  rw [sq] at h
  calc chi2 p a * chi2 p a
      = ((quadraticChar (ZMod p) a * quadraticChar (ZMod p) a : ℤ) : ℂ) := by
        rw [chi2_apply]
        push_cast
        ring
    _ = 1 := by rw [h, Int.cast_one]

/-- Диxотомия: `χ₂(a) = 1` или `χ₂(a) = −1` для `a ≠ 0`. -/
lemma chi2_dichotomy (p : ℕ) [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    chi2 p a = 1 ∨ chi2 p a = -1 := by
  rcases quadraticChar_dichotomy (F := ZMod p) ha with h | h
  · left
    rw [chi2_apply, h, Int.cast_one]
  · right
    rw [chi2_apply, h, Int.cast_neg, Int.cast_one]

-- ============================================================
-- §8. СЛУЧАЙ q = 2 (§4): p·Σ χ₂(k)θ_b(k) = (b − χ₂(b))·S(χ₂)
-- ============================================================

/-- **Theorem 1 при q = 2** (χ = χ₂ — квадратичный характер; ср. §4 статьи):
`p · Σ_{k=1}^{p−1} χ₂(k)·θ_b(k) = (b − χ₂(b))·S(χ₂)`,
т.е. `Σ_k χ₂(k)θ_b(k) = (b − χ₂(b))·B_{χ₂}` — форма, из которой статья выводит
(11): `T_C = −(b − χ₂(b))h₂⁻/2` (так как `B_{χ₂} = −h₂⁻`). -/
theorem giri_thm1_q2 (p b : ℕ) [Fact p.Prime] (hb : ¬ p ∣ b) :
    (p : ℂ) * Atheta p b (chi2 p)
      = ((b : ℂ) - chi2 p (b : ZMod p)) * Ssum p (chi2 p) := by
  have hb0 : (b : ZMod p) ≠ 0 := zmod_natCast_ne_zero p b hb
  have hsq : chi2 p (b : ZMod p) * chi2 p (b : ZMod p) = 1 := chi2_sq p hb0
  have hinv : (chi2 p (b : ZMod p))⁻¹ = chi2 p (b : ZMod p) :=
    inv_eq_of_mul_eq_one_left hsq
  have h := giri_core_p p b hb (chi2 p)
  rw [hinv] at h
  exact h

-- ============================================================
-- §9. ПОЛНАЯ θ-СУММА И СЛЕДСТВИЕ (11) §4 ДЛЯ КЛАССА QR
-- ============================================================

/-- Полная θ-сумма `Σ_{k=1}^{p−1} θ_b(k)` (в ℂ). -/
def Tsum (p b : ℕ) : ℂ := ∑ k ∈ Finset.Icc 1 (p - 1), (theta p b k : ℂ)

/-- `S_C` для `q = 2`, `C = QR`: сумма `θ_b` по квадратичным вычетам
(класс `C = C_1 = H` §4 статьи). -/
def Sqr (p b : ℕ) [Fact p.Prime] : ℕ :=
  ∑ k ∈ (Finset.Icc 1 (p - 1)).filter (fun k : ℕ => chi2 p (k : ZMod p) = 1), theta p b k

/-- `S_{−C}` для `q = 2` (`−C` = невычеты): сумма `θ_b` по квадратичным невычетам. -/
def Sqnr (p b : ℕ) [Fact p.Prime] : ℕ :=
  ∑ k ∈ (Finset.Icc 1 (p - 1)).filter (fun k : ℕ => ¬ (chi2 p (k : ZMod p) = 1)), theta p b k

/-- Сумма по QR-части: `Σ_{QR} θ·χ₂ = Σ_{QR} θ` (χ₂ = 1 на QR). -/
lemma sum_pos_part (p b : ℕ) [Fact p.Prime] :
    (∑ k ∈ (Finset.Icc 1 (p - 1)).filter (fun k : ℕ => chi2 p (k : ZMod p) = 1),
        (theta p b k : ℂ) * chi2 p (k : ZMod p))
      = ∑ k ∈ (Finset.Icc 1 (p - 1)).filter (fun k : ℕ => chi2 p (k : ZMod p) = 1),
          (theta p b k : ℂ) := by
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : chi2 p (k : ZMod p) = 1
  · rw [if_pos h, if_pos h, h, mul_one]
  · rw [if_neg h, if_neg h]

/-- Сумма по QNR-части: `Σ_{QNR} θ·χ₂ = −Σ_{QNR} θ` (χ₂ = −1 на невычетах). -/
lemma sum_neg_part (p b : ℕ) [Fact p.Prime] :
    (∑ k ∈ (Finset.Icc 1 (p - 1)).filter (fun k : ℕ => ¬ (chi2 p (k : ZMod p) = 1)),
        (theta p b k : ℂ) * chi2 p (k : ZMod p))
      = -(∑ k ∈ (Finset.Icc 1 (p - 1)).filter (fun k : ℕ => ¬ (chi2 p (k : ZMod p) = 1)),
          (theta p b k : ℂ)) := by
  have hpt : ∀ k ∈ (Finset.Icc 1 (p - 1)).filter (fun k : ℕ => ¬ (chi2 p (k : ZMod p) = 1)),
      (theta p b k : ℂ) * chi2 p (k : ZMod p) = -(theta p b k : ℂ) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkI, hkneg⟩
    have hk0 : (k : ZMod p) ≠ 0 := by
      intro hz
      have hkdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp hz
      rcases Finset.mem_Icc.mp hkI with ⟨hk1, _⟩
      have hle : p ≤ k := Nat.le_of_dvd (by omega) hkdvd
      omega
    rcases chi2_dichotomy p hk0 with h | h
    · exact absurd h hkneg
    · rw [h]
      ring
  calc (∑ k ∈ (Finset.Icc 1 (p - 1)).filter (fun k : ℕ => ¬ (chi2 p (k : ZMod p) = 1)),
        (theta p b k : ℂ) * chi2 p (k : ZMod p))
      = ∑ k ∈ (Finset.Icc 1 (p - 1)).filter (fun k : ℕ => ¬ (chi2 p (k : ZMod p) = 1)),
          (-(theta p b k : ℂ)) := Finset.sum_congr rfl hpt
    _ = -(∑ k ∈ (Finset.Icc 1 (p - 1)).filter (fun k : ℕ => ¬ (chi2 p (k : ZMod p) = 1)),
          (theta p b k : ℂ)) := Finset.sum_neg_distrib (fun k : ℕ => (theta p b k : ℂ))

/-- **Разложение `A_b(χ₂) = S_QR − S_QNR`** (q = 2). -/
lemma Atheta_q2_split (p b : ℕ) [Fact p.Prime] (_hb : ¬ p ∣ b) :
    Atheta p b (chi2 p) = (Sqr p b : ℂ) - (Sqnr p b : ℂ) := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.Icc 1 (p - 1))
    (p := fun k : ℕ => chi2 p (k : ZMod p) = 1)
    (f := fun k => (theta p b k : ℂ) * chi2 p (k : ZMod p))).symm
  calc Atheta p b (chi2 p)
      = (∑ k ∈ (Finset.Icc 1 (p - 1)).filter (fun k : ℕ => chi2 p (k : ZMod p) = 1),
            (theta p b k : ℂ) * chi2 p (k : ZMod p))
        + ∑ k ∈ (Finset.Icc 1 (p - 1)).filter (fun k : ℕ => ¬ (chi2 p (k : ZMod p) = 1)),
            (theta p b k : ℂ) * chi2 p (k : ZMod p) := hsplit
    _ = (Sqr p b : ℂ) - (Sqnr p b : ℂ) := by
          rw [sum_pos_part, sum_neg_part]
          unfold Sqr Sqnr
          rw [Nat.cast_sum, Nat.cast_sum]
          ring

/-- `Tsum = S_QR + S_QNR`. -/
lemma Tsum_eq_Sqr_add_Sqnr (p b : ℕ) [Fact p.Prime] :
    Tsum p b = (Sqr p b : ℂ) + (Sqnr p b : ℂ) := by
  have hnat : (∑ k ∈ Finset.Icc 1 (p - 1), theta p b k) = Sqr p b + Sqnr p b := by
    unfold Sqr Sqnr
    exact (Finset.sum_filter_add_sum_filter_not (s := Finset.Icc 1 (p - 1))
      (p := fun k : ℕ => chi2 p (k : ZMod p) = 1) (f := fun k => theta p b k)).symm
  unfold Tsum
  rw [← Nat.cast_sum, hnat, Nat.cast_add]

/-- `Σ_{k=1}^{p−1} k = p(p−1)/2` в ℂ (через `Finset.sum_range_id_mul_two`). -/
lemma two_mul_sum_Icc_id (p : ℕ) [Fact p.Prime] :
    2 * (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℂ)) = (p : ℂ) * ((p : ℂ) - 1) := by
  have hp1 : 1 ≤ p := Nat.Prime.one_le (Fact.out : p.Prime)
  have h1 : (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℂ)) = ∑ k ∈ Finset.range p, (k : ℂ) := by
    have h0 : ((0 : ℕ) : ℂ) = 0 := by norm_num
    -- пере-выводим s4_sum_Icc_eq_range для ℂ
    have hset : (Finset.range p : Finset ℕ) = insert 0 (Finset.Icc 1 (p - 1)) := by
      ext r
      constructor
      · intro hmem
        have hrp : r < p := Finset.mem_range.mp hmem
        by_cases hr : r = 0
        · subst r; simp
        · simp [hr]
          omega
      · intro hmem
        rw [Finset.mem_range]
        rcases Finset.mem_insert.mp hmem with h0mem | hicc
        · subst r; omega
        · rw [Finset.mem_Icc] at hicc; omega
    rw [hset, Finset.sum_insert (by simp), h0]
    simp
  rw [h1, ← Nat.cast_sum]
  calc 2 * ((∑ k ∈ Finset.range p, k : ℕ) : ℂ)
      = ((2 * ∑ k ∈ Finset.range p, k : ℕ) : ℂ) := by push_cast; ring
    _ = (((∑ k ∈ Finset.range p, k) * 2 : ℕ) : ℂ) := by rw [Nat.mul_comm]
    _ = ((p * (p - 1) : ℕ) : ℂ) := by rw [Finset.sum_range_id_mul_two p]
    _ = (p : ℂ) * ((p : ℂ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub hp1]
          norm_num

/-- **Полная θ-сумма** (ср. формулу (8) при суммировании по всем классам):
`2·Σ_{k=1}^{p−1} θ_b(k) = (b−1)(p−1)`. -/
lemma sum_theta_total (p b : ℕ) [Fact p.Prime] (hb : ¬ p ∣ b) :
    2 * Tsum p b = ((b : ℂ) - 1) * ((p : ℂ) - 1) := by
  have hp0 : (p : ℂ) ≠ 0 := by
    have := (Fact.out : p.Prime).ne_zero
    exact_mod_cast this
  have hmain : (p : ℂ) * Tsum p b = ((b : ℂ) - 1) * (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℂ)) := by
    calc (p : ℂ) * Tsum p b
        = ∑ k ∈ Finset.Icc 1 (p - 1), (p : ℂ) * (theta p b k : ℂ) := by
            unfold Tsum
            rw [Finset.mul_sum]
      _ = ∑ k ∈ Finset.Icc 1 (p - 1),
            ((b : ℂ) * (k : ℂ) - (((b * k) % p : ℕ) : ℂ)) := by
            apply Finset.sum_congr rfl
            intro k hk
            have hklt : k < p := by
              rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
              omega
            have hspec := theta_spec_lt p b k hklt
            have := congrArg (fun z : ℤ => (z : ℂ)) hspec
            push_cast at this
            exact this
      _ = (b : ℂ) * (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℂ))
            - ∑ k ∈ Finset.Icc 1 (p - 1), (((b * k) % p : ℕ) : ℂ) := by
            rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = (b : ℂ) * (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℂ))
            - ∑ k ∈ Finset.Icc 1 (p - 1), (k : ℂ) := by
            rw [sum_bij_phi p b hb (fun y : ℕ => (y : ℂ))]
      _ = ((b : ℂ) - 1) * (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℂ)) := by ring
  have h3 : (p : ℂ) * (2 * Tsum p b) = (p : ℂ) * (((b : ℂ) - 1) * ((p : ℂ) - 1)) := by
    calc (p : ℂ) * (2 * Tsum p b)
        = 2 * ((p : ℂ) * Tsum p b) := by ring
      _ = 2 * (((b : ℂ) - 1) * (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℂ))) := by rw [hmain]
      _ = ((b : ℂ) - 1) * (2 * (∑ k ∈ Finset.Icc 1 (p - 1), (k : ℂ))) := by ring
      _ = ((b : ℂ) - 1) * ((p : ℂ) * ((p : ℂ) - 1)) := by rw [two_mul_sum_Icc_id p]
      _ = (p : ℂ) * (((b : ℂ) - 1) * ((p : ℂ) - 1)) := by ring
  exact mul_left_cancel₀ hp0 h3

/-- **Следствие (11) §4** (q = 2, `C = QR`), в форме с `B_{χ₂}`:
`S_QR − (b−1)(p−1)/4 = (b − χ₂(b))·B_{χ₂}/2`
(в статье: `T_C = −(b − χ₂(b))h₂⁻/2`, т.к. `B_{χ₂} = −h₂⁻`). -/
theorem giri_q2_deviation (p b : ℕ) [Fact p.Prime] (hb : ¬ p ∣ b) :
    (Sqr p b : ℂ) - ((b : ℂ) - 1) * ((p : ℂ) - 1) / 4
      = ((b : ℂ) - chi2 p (b : ZMod p)) * Bchi p (chi2 p) / 2 := by
  have hp0 : (p : ℂ) ≠ 0 := by
    have := (Fact.out : p.Prime).ne_zero
    exact_mod_cast this
  -- A = (b − χ₂(b))·B_{χ₂}
  have hA : Atheta p b (chi2 p) = ((b : ℂ) - chi2 p (b : ZMod p)) * Bchi p (chi2 p) := by
    have hb0 : (b : ZMod p) ≠ 0 := zmod_natCast_ne_zero p b hb
    have hsq : chi2 p (b : ZMod p) * chi2 p (b : ZMod p) = 1 := chi2_sq p hb0
    have hinv : (chi2 p (b : ZMod p))⁻¹ = chi2 p (b : ZMod p) :=
      inv_eq_of_mul_eq_one_left hsq
    have hcore := giri_core_p p b hb (chi2 p)
    rw [hinv] at hcore
    have hBS : (p : ℂ) * (((b : ℂ) - chi2 p (b : ZMod p)) * Bchi p (chi2 p))
        = ((b : ℂ) - chi2 p (b : ZMod p)) * Ssum p (chi2 p) := by
      unfold Bchi
      rw [show (p : ℂ) * (((b : ℂ) - chi2 p (b : ZMod p)) * ((p : ℂ)⁻¹ * Ssum p (chi2 p)))
            = ((b : ℂ) - chi2 p (b : ZMod p)) * ((p : ℂ) * ((p : ℂ)⁻¹ * Ssum p (chi2 p)))
            by ring]
      rw [← mul_assoc (p : ℂ) (p : ℂ)⁻¹ (Ssum p (chi2 p)), mul_inv_cancel₀ hp0, one_mul]
    exact mul_left_cancel₀ hp0 (hcore.trans hBS.symm)
  -- 2·S_QR = A + Tsum
  have h2S : 2 * (Sqr p b : ℂ) = Atheta p b (chi2 p) + Tsum p b := by
    rw [Atheta_q2_split p b hb, Tsum_eq_Sqr_add_Sqnr]
    ring
  -- 2·Tsum = (b−1)(p−1)  ⟹  Tsum = (b−1)(p−1)/2
  have hTh : 2 * Tsum p b = ((b : ℂ) - 1) * ((p : ℂ) - 1) := sum_theta_total p b hb
  have hThalf : Tsum p b = ((b : ℂ) - 1) * ((p : ℂ) - 1) / 2 := by
    rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)]
    rw [mul_comm]
    exact hTh
  rw [← hA]
  linear_combination (1 / 2) * h2S + (1 / 2) * hThalf

end GiriSurvey
