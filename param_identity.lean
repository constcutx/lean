import param_ground
import analytic_factor
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic

/-!
# param_identity.lean — ПАРАМЕТРИЧЕСКАЯ СБОРКА coefficient-identity (namespace `ParamIdentity`)

Параметрическая версия §3-сборки конвейеров K11/K7/K23
(`coeff_identity_final.lean` §3, `coeff_identity7_final.lean` §3b) для
ПРОИЗВОЛЬНОГО простого p ≡ 3 (mod 4): K_p = ℚ(ω_p) = `ParamGround.KP p`,
𝓞 K_p = ℤ[ω_p], и коэффициентное тождество

    G5:  ∀ n ≠ 0:  a_n(K_p) = Σ_{d | n} χ_p(d),        χ_p = (·/p)

(в форме `AnalyticFactor.zetaCoeff (KP p) n = ∑ d ∈ n.divisors, chiNat p d`,
χ_p(d) = `chiNat p d` = (d/p)-Лежандр для p ∤ d, 0 для p ∣ d — ровно
`def chiParam (p d) : ℤ := if p ∣ d then 0 else legendreSym p (d : ℤ)` из
ТЗ, см. `AnalyticFactor.chiNat_eq_legendreSym`).

КАРКАСНАЯ СТРАТЕГИЯ: §3-сборка НЕ зависит от конкретного p — она требует лишь
ДВА кирпича (def-цели, закрываются волной param_kd/param_power ПОЗЖЕ):

  * `local_power_goal p` (G4-форма, гипотеза `hpow`): локальные формулы
    простых степеней: ∀ q простое, ∀ k:
      zetaCoeff (KP p) (q^k) = Σ_{i=0}^{k} χ_p(q)^i
    (эквивалентно hloc-форме Σ χ_p(q^i) через `chiNat_pow`);
  * `aK_mul_goal p` (гипотеза `hmul`): мультипликативность коэффициентов по
    взаимно простым: ∀ m n, Nat.Coprime m n →
      aK (KP p) (m·n) = aK (KP p) m · aK (KP p) n
    (общий UFD-порт PowerCoeff-механики — для ЛЮБОГО NumberField, см.
    PARAM_AUDIT (2e)/(iv): не нужен ни UFD, ни h = 1).

Доказательство — дословный перенос §3 конвейеров с заменой 11/7 ↦ p:
  (1) Σ_{d|n} χ_p(d) мультипликативна по взаимно простым m, n
      (`divisorSumChi_mul_param` через `Nat.Coprime.divisors_mul` +
      полная мультипликативность χ_p: `chiNat_mul` — χ_p = χ_p (mod p),
      гомоморфизм моноидов, ЛЮБОЙ p [Fact p.Prime]);
  (2) простые степени: из hpow — форма суммы по делителям q^k
      (`primePow_identity_param`: `Nat.sum_divisors_prime_pow` +
      `AnalyticFactor.chiNat_pow`);
  (3) сильная индукция по n (n = m·q^e, q | n простое,
      e = n.factorization q, m = n/q^e; gcd(m, q^e) = 1; m < n):
      zetaCoeff n = (aK n : ℂ) → hmul-разбиение → IH(m) + hpow(q^e)
      → divisorSumChi_mul (ровно текст coeffIdentity_ind конвейеров).

ИТОГ: `theorem coeff_identity_param (p) [Fact p.Prime] [Fact (p % 4 = 3)] :
  local_power_goal p → aK_mul_goal p → identity_goal p`.

Соглашение об hp3: во ВСЕХ формулировках ниже предположение p ≡ 3 (mod 4)
входит как типкласс `[Fact (p % 4 = 3)]` (не как обычная гипотеза `hp3`):
это необходимо, чтобы элаборация `zetaCoeff (KP p)`/`aK (KP p)` синтезировала
инстансы `Field`/`NumberField (KP p)` (они строятся из
`ParamGround.fQ_irreducible_fact : Fact (Irreducible (fQ p))`, которому нужны
именно `[Fact p.Prime] [Fact (p % 4 = 3)]`). В точке применения пишут
`haveI : Fact (p % 4 = 3) := ⟨hp3⟩`.

Связь с def-целями param_audit: `local_power_goal` = G4local_power
(инстанцированный K := KP p), `identity_goal` = G5coeff_identity (там же);
минимальные многочлены/exponent-гипотезы (minpoly ℤ ω = fpZ p и т.п.) в
каркас НЕ входят — они нужны только для замыкания кирпичей (волна позже).

0 sorry/axiom/admit/unsafe. Компиляция (cwd = ath/lean):
  LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . param_identity.lean
-/

set_option linter.style.haveILetI false

noncomputable section

open scoped BigOperators Polynomial NumberField
open AnalyticFactor ParamGround

namespace ParamIdentity

-- =====================================================================
-- §0. def-цели-кирпичи и итоговая def-цель (формы G4/G5 для K_p)
-- =====================================================================

/-- G4-кирпич (гипотеза `hpow`): локальные формулы простых степеней K_p:
∀ простое q, ∀ k:  zetaCoeff (KP p) (q^k) = Σ_{i=0}^{k} χ_p(q)^i,
где χ_p = `chiNat p` — квадратичный характер Дирихле mod p (χ_p(d) = (d/p)
для p ∤ d, 0 для p ∣ d). Разбор q = p / χ(q)=1 / χ(q)=−1 — как в конвейерах
(`localPowerCoeff_general`), закрывается волной param_kd + param_power. -/
def local_power_goal (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  ∀ q : ℕ, q.Prime → ∀ k : ℕ,
    zetaCoeff (KP p) (q ^ k) = ∑ i ∈ Finset.range (k + 1), (chiNat p q) ^ i

/-- кирпич `hmul`: мультипликативность aK(K_p) по взаимно простым m, n
(общий UFD-порт: `aK_mul_of_coprime`-механика для любого NumberField;
конвейерная форма: AnalyticCoeff.aK_mul_of_coprime / PowerCoeff7.aK_mul_of_coprime). -/
def aK_mul_goal (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  ∀ m n : ℕ, Nat.Coprime m n →
    aK (KP p) (m * n) = aK (KP p) m * aK (KP p) n

/-- ИТОГОВАЯ def-ЦЕЛЬ КАРКАСА (G5, форма для K_p): ∀ n ≠ 0:
a_n(K_p) = Σ_{d | n} χ_p(d)  (χ_p(d) = 0 при p ∣ d, иначе (d/p)). -/
def identity_goal (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : Prop :=
  ∀ n : ℕ, n ≠ 0 → zetaCoeff (KP p) n = ∑ d ∈ n.divisors, chiNat p d

-- =====================================================================
-- §1. МУЛЬТИПЛИКАТИВНОСТЬ χ_p И СУММЫ ПО ДЕЛИТЕЛЯМ (перенос §3(i))
-- =====================================================================

/-- χ_p ПОЛНОСТЬЮ мультипликативен: χ_p(d₁·d₂) = χ_p(d₁)·χ_p(d₂) для ЛЮБЫХ
d₁, d₂ (χ_p — гомоморфизм моноидов (ZMod p, ·) → (ℂ, ·): значение зависит
только от d mod p; «аккуратно с нулями» не нужно: p ∣ d₁d₂ ⟹ p ∣ d₁ или
p ∣ d₂ (p простое), обе стороны 0 — это автоматически в образе χ_p(0) = 0). -/
lemma chiNat_mul_param (p : ℕ) [Fact p.Prime] (m n : ℕ) :
    chiNat p (m * n) = chiNat p m * chiNat p n := by
  unfold chiNat
  rw [Nat.cast_mul]
  exact map_mul (AnalyticL.chi_p p) (m : ZMod p) (n : ZMod p)

/-- Σ_{d | 1} χ_p(d) = 1 (правые части при n = 1). -/
lemma divisorSumChi_one (p : ℕ) [Fact p.Prime] :
    ∑ d ∈ (1 : ℕ).divisors, chiNat p d = (1 : ℂ) := by
  simp [chiNat]

/-- мультипликативность суммы по делителям: gcd(m,n) = 1 ⟹
Σ_{d | m·n} χ_p(d) = (Σ_{d | m} χ_p(d))·(Σ_{d | n} χ_p(d)) — через
`Nat.Coprime.divisors_mul` (делители m·n = попарные произведения делителей
m и n). -/
lemma divisorSumChi_mul_param {p : ℕ} [Fact p.Prime] {m n : ℕ} (hcop : Nat.Coprime m n) :
    (∑ d ∈ (m * n).divisors, chiNat p d) =
      (∑ d ∈ m.divisors, chiNat p d) * (∑ d ∈ n.divisors, chiNat p d) := by
  rw [Nat.Coprime.divisors_mul hcop]
  rw [Finset.sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach, chiNat p (x.val.1 * x.val.2)) =
    (∑ d ∈ m.divisors, chiNat p d) * (∑ d ∈ n.divisors, chiNat p d)
  calc
    (∑ x ∈ (m.divisors ×ˢ n.divisors).attach, chiNat p (x.val.1 * x.val.2))
        = ∑ x ∈ (m.divisors ×ˢ n.divisors), chiNat p (x.1 * x.2) := by
          exact Finset.sum_attach (s := (m.divisors ×ˢ n.divisors))
            (fun w : ℕ × ℕ => chiNat p (w.1 * w.2))
    _ = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, chiNat p (a * b) := by
          rw [Finset.sum_product]
    _ = (∑ a ∈ m.divisors, chiNat p a) * (∑ b ∈ n.divisors, chiNat p b) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b hb
          exact chiNat_mul_param p a b

-- =====================================================================
-- §2. ПРОСТЫЕ СТЕПЕНИ ИЗ КИРПИЧА hpow: форма суммы по делителям q^k
-- =====================================================================

/-- из локального кирпича hpow (G4-форма) — форма суммы по делителям:
делители q^k суть q⁰..q^k (`Nat.sum_divisors_prime_pow`), и
χ_p(q^i) = χ_p(q)^i (`AnalyticFactor.chiNat_pow`). Эквивалент
`primePow_identity` конвейеров (там из `localPowerCoeff_general`). -/
lemma primePow_identity_param {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
    (hpow : ∀ q : ℕ, q.Prime → ∀ k : ℕ,
      zetaCoeff (KP p) (q ^ k) = ∑ i ∈ Finset.range (k + 1), (chiNat p q) ^ i)
    (q : ℕ) (hq : q.Prime) (k : ℕ) :
    zetaCoeff (KP p) (q ^ k) = ∑ d ∈ (q ^ k).divisors, chiNat p d := by
  rw [hpow q hq k]
  rw [Nat.sum_divisors_prime_pow hq]
  refine Finset.sum_congr rfl (fun i _hi => ?_)
  exact (chiNat_pow p q i).symm

-- =====================================================================
-- §3. СБОРКА: ∀ n ≠ 0: zetaCoeff (KP p) n = Σ_{d | n} χ_p(d)
--      при кирпичах hpow (G4) и hmul (мультипликативность aK)
--      (перенос §3 coeff_identity_final / §3b coeff_identity7_final;
--      индукционный текст НЕ зависит от p — заменены только 11/7 ↦ p и
--      aK_mul_of_coprime ↦ гипотеза hmul)
-- =====================================================================
--
-- индукция по n: n = q^e·m, где q | n — простое, e = n.factorization q,
-- m = n / q^e (тогда q^e | n по `Prime.pow_dvd_iff_le_factorization`,
-- gcd(q^e, m) = 1 по `factorization_mul`+`coprime_iff_not_dvd`,
-- m < n по `Nat.div_lt_self`); левая часть: hmul + hpow (через
-- `primePow_identity_param`); правая: `divisorSumChi_mul_param` + hpow.

/-- индукционный шаг сборки (сильная индукция по n) — приватная версия
`coeffIdentity_ind` конвейеров с кирпичами-гипотезами -/
private theorem coeffIdentity_ind_param {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
    (hpow : ∀ q : ℕ, q.Prime → ∀ k : ℕ,
      zetaCoeff (KP p) (q ^ k) = ∑ i ∈ Finset.range (k + 1), (chiNat p q) ^ i)
    (hmul : ∀ m n : ℕ, Nat.Coprime m n →
      aK (KP p) (m * n) = aK (KP p) m * aK (KP p) n) :
    ∀ n : ℕ, n ≠ 0 →
      zetaCoeff (KP p) n = ∑ d ∈ n.divisors, chiNat p d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · -- n = 1: a_1 = 1 = Σ_{d | 1} χ_p(d)
        subst n
        rw [zetaCoeff_one (K := (KP p))]
        exact (divisorSumChi_one p).symm
      · -- n > 1: q | n простое, e = n.factorization q, m = n/q^e, n = m·q^e
        rcases Nat.exists_prime_and_dvd hn1 with ⟨q, hq, hqdvd⟩
        haveI : Fact q.Prime := ⟨hq⟩
        let e := n.factorization q
        let m := n / q ^ e
        have hqe_dvd : q ^ e ∣ n := by
          dsimp [e]
          exact (hq.pow_dvd_iff_le_factorization hn).2 le_rfl
        have hnm : m * q ^ e = n := by
          dsimp [m]
          exact Nat.div_mul_cancel hqe_dvd
        have hepos : 0 < e := by
          have h1 : 1 ≤ n.factorization q := (hq.dvd_iff_one_le_factorization hn).mp hqdvd
          dsimp [e]
          omega
        have hqe0 : q ^ e ≠ 0 := pow_ne_zero e hq.ne_zero
        have hm0 : m ≠ 0 := by
          intro hmz
          apply hn
          rw [← hnm]
          simp [hmz]
        have hqnm : ¬ q ∣ m := by
          intro hqm
          have hmfac1 : 1 ≤ m.factorization q := (hq.dvd_iff_one_le_factorization hm0).mp hqm
          have hfacn : n.factorization q = m.factorization q + e := by
            rw [← hnm]
            rw [Nat.factorization_mul hm0 hqe0]
            rw [Finsupp.add_apply, Nat.factorization_pow_self hq]
          have hcon : e = m.factorization q + e := by
            simpa [e] using hfacn
          omega
        have hqcm : Nat.Coprime q m := (hq.coprime_iff_not_dvd).mpr hqnm
        have hcop : Nat.Coprime (q ^ e) m :=
          (Nat.coprime_pow_left_iff (n := e) hepos q m).mpr hqcm
        have hqe1 : 1 < q ^ e := by
          have hq1 : 1 ≤ q := Nat.Prime.one_le hq
          have hpow1 : q ^ 1 ≤ q ^ e := pow_le_pow_right' hq1 hepos
          have hqgt1 : 1 < q := lt_of_lt_of_le (by norm_num) (Nat.Prime.two_le hq)
          have hqege : q ≤ q ^ e := by simpa using hpow1
          exact lt_of_lt_of_le hqgt1 hqege
        have hmlt : m < n := by
          dsimp [m]
          exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) hqe1
        calc
          zetaCoeff (KP p) n = ((aK (KP p) (m * q ^ e) : ℕ) : ℂ) := by
            unfold zetaCoeff
            rw [← hnm]
          _ = ((aK (KP p) m * aK (KP p) (q ^ e) : ℕ) : ℂ) := by
            rw [hmul m (q ^ e) hcop.symm]
          _ = ((aK (KP p) m : ℂ) * (aK (KP p) (q ^ e) : ℂ)) := by
            norm_num
          _ = zetaCoeff (KP p) m * zetaCoeff (KP p) (q ^ e) := by
            simp [zetaCoeff]
          _ = (∑ d ∈ m.divisors, chiNat p d) * (∑ d ∈ (q ^ e).divisors, chiNat p d) := by
            rw [ih m hmlt hm0]
            rw [primePow_identity_param hpow q hq e]
          _ = ∑ d ∈ (m * q ^ e).divisors, chiNat p d := by
            exact (divisorSumChi_mul_param (m := m) (n := q ^ e) hcop.symm).symm
          _ = ∑ d ∈ n.divisors, chiNat p d := by
            rw [hnm]

/-- ГЛАВНАЯ ТЕОРЕМА-КАРКАС: при кирпичах G4 (локальные формулы простых
степеней, `local_power_goal`) и hmul (мультипликативность aK по взаимно
простым, `aK_mul_goal`) ИТОГОВАЯ def-цель `identity_goal` закрыта для
ЛЮБОГО простого p ≡ 3 (mod 4) — дословный перенос §3-сборки конвейеров. -/
theorem coeff_identity_param (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    local_power_goal p → aK_mul_goal p → identity_goal p := by
  intro hpow hmul
  -- def-цели редуцируемы: exact проверяет с точностью до определения
  exact coeffIdentity_ind_param hpow hmul

end ParamIdentity
