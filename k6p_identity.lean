import k6p_power
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic

/-!
# k6p_identity.lean — ПОЛНОЕ коэффициентное тождество для K6p = ℚ(√−6p)
(namespace `K6pIdentity`; шестой файл K6p-конвейера; mathlib @5aedf732;
0 sorry/axiom/admit/unsafe)

ЗАКРЫВАЕТ остаток §5 `k6p_power.lean` — итоговую def-цель `coeff_identity_goal_K6p`:

    ∀ n ≠ 0:  zetaCoeff (K6P p) n = Σ_{d | n} χ_{−24p}(d),
    χ_{−24p}(d) = χ₄(d)·χ₈(d)·(d/3)·(d/p) = `K6pGround.chi6p p (d : ℤ)`

(ℂ-форма: слагаемые `(chi6p p (d : ℤ) : ℂ)`), вместе с закрытием заготовок §5
`k6p_basis_close` — `identity_chi_mul_goal` (полная мультипликативность χ_{−24p})
и `identity_chi_period_goal` (периодичность mod 24p). Оба коэффициентных кирпича
БЫЛИ ЗАКРЫТЫ в k6p_power:

  * `K6pPower.local_power_goal_K6p_proved` (G4; требует p ≠ 3):
      ∀ q простое, k:  zetaCoeff (K6P p) (q^k) = Σ_{i=0}^{k} χ_{−24p}(q)^i;
  * `K6pPower.aK_mul_goal_K6p_proved` (hmul): мультипликативность aK6p по
      взаимно простым (общий UFD-слой, безусловная форма).

Новой теории полей/идеалов в этом файле НЕТ: перенос §1–3 сборки
`param_identity.lean` на характер χ_{−24p} = chi6p (композит 24p = 8·3·p) —
как §1–3 `k5p_identity.lean` для χ_{−5p} и `k2p_identity.lean` для χ_{−8p},
но с ЧЕТЫРЬМЯ множителями χ₄·χ₈·(·/3)·(·/p):

  §1 `chi4_mul`/`chi8_mul` (MulChar.map_mul для ZMod 4/ZMod 8 — перенос
      `k2p_identity.chi8_mul`, здесь ещё и χ₄), `chi6p_mul`/`chi6p_pow` —
      полная мультипликативность χ_{−24p} (нули автоматичны: χ₄/χ₈ обнуляются
      на чётных, p | m·n ⟹ p | m или p | n; то же для 3);
  §2 `chi6pC` (ℂ-версия на ℕ), `chi6pC_mul`/`chi6pC_pow` (аналог chiNat);
  §3 `divisorSumChi6p_one`/`divisorSumChi6p_mul` (копия `divisorSumChi_mul_param`:
      `Nat.Coprime.divisors_mul` + `Finset.sum_product`);
  §4 `primePow_identity_K6p` — форма суммы по делителям q^k из G4-кирпича
      (через hpow — ПАРАМЕТРИЧЕСКИ, чтобы §6 не зависел от p ≠ 3);
  §5 `aK_mul_K6p` — hmul в чистой форме;
  §6 сильная индукция по n = q^e·m (`coeffIdentity_ind_K6p`, параметрическая
      по hpow/hmul): дословный перенос §3 param_identity с chiNat ↦ chi6pC;
  §7 ГЛАВНАЯ ТЕОРЕМА `coeff_identity_K6p_proved` (при p ≠ 3) + закрытие def-целей
      k6p_power: `coeff_identity_goal_K6p_proved` (p ≠ 3) и
      `coeff_identity_reduction_goal_K6p_proved` (БЕЗУСЛОВНО — сборка §6
      параметрична по кирпичам; гипотезы даны и закрыты);
  §7b заготовки §5 `k6p_basis_close` ЗАКРЫТЫ: `identity_chi_mul_goal_proved`,
      `identity_chi_period_goal_proved` (χ(a + 24p) = χ(a): χ₄/χ₈ — MulChar'ы,
      аргумент приводится к a в ZMod 4/ZMod 8; легендры mod 3/p — значения
      `quadraticChar` на равных классах), `next_file_goals_proved`;
  §8 витрины p = 7: тождество для n = 1..20 (таблица
      1,1,1,1,0,1,1,1,1,0,0,1,2,1,0,1,2,1,0,0 — правые части посчитаны в ядре
      (`decide`), левые даёт ГЛАВНАЯ ТЕОРЕМА §7; сверено независимым перебором
      идеалов 𝓞 = ℤ[ω], ω² = −42: решётки индекса n, замкнутые по умножению
      на ω, python 2026-09-13), χ-витрины (χ(5) = −1 инерция, χ(13) = 1
      расщепление), мультипликативность/степени/период, двойные сверки
      aK(13) = 2, aK(5) = 0, aK(17) = 2, aK(26) = 2, витрины p = 11/23.

ПОЧЕМУ `hp3' : p ≠ 3`. При p = 3 K6P 3 = ℚ(√−18) = ℚ(√−2), 𝓞 = ℤ[√−2], и 3
РАСЩЕПЛЯЕТСЯ ((−8/3) = 1): aK(3) = 2, тогда как Σ_{d|3} χ_{−72}(d) = 1
(χ_{−72}(3) = 0: множитель (·/3) входит дважды). Тождество с характером χ_{−24p}
при p = 3 ЛОЖНО — поэтому §7 несёт hp3', согласованно с k6p_kd/k6p_power/
k6p_basis_close (6·3 = 18 не бесквадратно; ℤ[√−18] ≠ 𝓞(ℚ(√−2))).

Компиляция (cwd = ath/lean):
  python3 ath/lean/m2_compile.py k6p_identity --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators Polynomial NumberField
open AnalyticFactor
open K6pGround
open K6pPower

namespace K6pIdentity

-- =====================================================================
-- §1. ПОЛНАЯ МУЛЬТИПЛИКАТИВНОСТЬ χ_{−24p} = χ₄·χ₈·(·/3)·(·/p)
-- =====================================================================

/-- χ₄ ПОЛНОСТЬЮ мультипликативен: χ₄(m·n) = χ₄(m)·χ₄(n) для ЛЮБЫХ m, n : ℤ.
`ZMod.χ₄ : MulChar (ZMod 4) ℤ` расширяет `MonoidHom`, поэтому это `map_mul`
после переноса каста через произведение. Чётные аргументы автоматичны:
обе стороны зануляются (χ₄(even) = 0). НОВОЕ vs k2p (там χ₄ не нужен: у χ_{−8p}
только χ₈ и лежандр). -/
lemma chi4_mul (m n : ℤ) :
    ZMod.χ₄ ((m * n : ℤ) : ZMod 4) =
      ZMod.χ₄ (m : ZMod 4) * ZMod.χ₄ (n : ZMod 4) := by
  push_cast
  exact map_mul ZMod.χ₄ (m : ZMod 4) (n : ZMod 4)

/-- χ₈ ПОЛНОСТЬЮ мультипликативен (перенос `k2p_identity.chi8_mul`). -/
lemma chi8_mul (m n : ℤ) :
    ZMod.χ₈ ((m * n : ℤ) : ZMod 8) =
      ZMod.χ₈ (m : ZMod 8) * ZMod.χ₈ (n : ZMod 8) := by
  push_cast
  exact map_mul ZMod.χ₈ (m : ZMod 8) (n : ZMod 8)

/-- χ_{−24p} = `chi6p p` ПОЛНОСТЬЮ мультипликативен:
χ(m·n) = χ(m)·χ(n) для ЛЮБЫХ m, n : ℤ (произведение четырёх множителей:
`chi4_mul` + `chi8_mul` + `legendreSym.mul` отдельно для mod 3 и mod p).
Нули не требуют отдельного разбора: χ₄/χ₈ обнуляются на чётных, а 3 | m·n
(или p | m·n) ⟹ 3 | m или 3 | n (p простое) — обе стороны зануляются. -/
lemma chi6p_mul (p : ℕ) [Fact p.Prime] (m n : ℤ) :
    chi6p p (m * n) = chi6p p m * chi6p p n := by
  unfold chi6p
  rw [chi4_mul, chi8_mul, legendreSym.mul, legendreSym.mul]
  ring

/-- Степенная форма мультипликативности: χ(a^k) = χ(a)^k (аналог
`AnalyticFactor.chiNat_pow`/`chi5p_pow`/`chi2p_pow` для χ_{−24p}). -/
lemma chi6p_pow (p : ℕ) [Fact p.Prime] (a : ℤ) (k : ℕ) :
    chi6p p (a ^ k) = (chi6p p a) ^ k := by
  induction k with
  | zero => simp [chi6p]
  | succ k ih =>
      rw [pow_succ, pow_succ, chi6p_mul p (a ^ k) a, ih]

-- =====================================================================
-- §2. ℂ-ВЕРСИЯ χ_{−24p} НА ℕ (аналог chiNat) И ЕЁ МУЛЬТИПЛИКАТИВНОСТЬ
-- =====================================================================

/-- ℂ-значная версия χ_{−24p} на натуральных d — аналог `AnalyticFactor.chiNat`
для составного характера (модуль 24p = 8·3·p, ЧЁТНЫЙ):
chi6pC p d = (chi6p p (d : ℤ) : ℂ). -/
def chi6pC (p : ℕ) [Fact p.Prime] (d : ℕ) : ℂ := (chi6p p (d : ℤ) : ℂ)

/-- Мультипликативность ℂ-версии по натуральным сомножителям
(перенос `chiNat_mul_param`/`chi5pC_mul`/`chi2pC_mul`). -/
lemma chi6pC_mul (p : ℕ) [Fact p.Prime] (m n : ℕ) :
    chi6pC p (m * n) = chi6pC p m * chi6pC p n := by
  unfold chi6pC
  rw [Nat.cast_mul, chi6p_mul, Int.cast_mul]

/-- Степенная форма ℂ-версии: chi6pC (n^k) = chi6pC n ^ k
(аналог `AnalyticFactor.chiNat_pow`). -/
lemma chi6pC_pow (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    chi6pC p (n ^ k) = (chi6pC p n) ^ k := by
  unfold chi6pC
  rw [Nat.cast_pow, chi6p_pow, Int.cast_pow]

-- =====================================================================
-- §3. СУММЫ ПО ДЕЛИТЕЛЯМ (перенос §1 param_identity с χ_p ↦ chi6pC)
-- =====================================================================

/-- Σ_{d | 1} χ_{−24p}(d) = 1 (правые части при n = 1). -/
lemma divisorSumChi6p_one (p : ℕ) [Fact p.Prime] :
    ∑ d ∈ (1 : ℕ).divisors, chi6pC p d = (1 : ℂ) := by
  rw [Nat.divisors_one, Finset.sum_singleton]
  show (chi6p p 1 : ℂ) = 1
  norm_num [chi6p]

/-- Мультипликативность суммы по делителям: gcd(m,n) = 1 ⟹
Σ_{d | m·n} χ(d) = (Σ_{d | m} χ(d))·(Σ_{d | n} χ(d)) — копия
`divisorSumChi_mul_param` с chi6pC (`Nat.Coprime.divisors_mul` +
`Finset.sum_product`; χ-мультипликативность — `chi6pC_mul`). -/
lemma divisorSumChi6p_mul {p : ℕ} [Fact p.Prime] {m n : ℕ} (hcop : Nat.Coprime m n) :
    (∑ d ∈ (m * n).divisors, chi6pC p d) =
      (∑ d ∈ m.divisors, chi6pC p d) * (∑ d ∈ n.divisors, chi6pC p d) := by
  rw [Nat.Coprime.divisors_mul hcop]
  rw [Finset.sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach, chi6pC p (x.val.1 * x.val.2)) =
    (∑ d ∈ m.divisors, chi6pC p d) * (∑ d ∈ n.divisors, chi6pC p d)
  calc
    (∑ x ∈ (m.divisors ×ˢ n.divisors).attach, chi6pC p (x.val.1 * x.val.2))
        = ∑ x ∈ (m.divisors ×ˢ n.divisors), chi6pC p (x.1 * x.2) := by
          exact Finset.sum_attach (s := (m.divisors ×ˢ n.divisors))
            (fun w : ℕ × ℕ => chi6pC p (w.1 * w.2))
    _ = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, chi6pC p (a * b) := by
          rw [Finset.sum_product]
    _ = (∑ a ∈ m.divisors, chi6pC p a) * (∑ b ∈ n.divisors, chi6pC p b) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b hb
          exact chi6pC_mul p a b

-- =====================================================================
-- §4. ПРОСТЫЕ СТЕПЕНИ: СУММА ПО ДЕЛИТЕЛЯМ q^k ИЗ G4-КИРПИЧА k6p_power
-- =====================================================================

/-- Из ЗАКРЫТОГО кирпича G4 (`K6pPower.local_power_goal_K6p_proved`, доказан
через KD-классификацию k6p_kd и QR-мосты k6p_qr) — форма суммы по делителям:
делители q^k суть q⁰..q^k (`Nat.sum_divisors_prime_pow`), и
χ(q^i) = χ(q)^i (`chi6pC_pow`). Форма ПАРАМЕТРИЧЕСКАЯ по гипотезе hpow — это
позволяет §6/§7 закрыть `coeff_identity_reduction_goal_K6p` без p ≠ 3;
аналог `primePow_identity_param`. -/
lemma primePow_identity_K6p {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
    (hpow : local_power_goal_K6p p) (q : ℕ) (hq : q.Prime) (k : ℕ) :
    zetaCoeff (K6P p) (q ^ k) = ∑ d ∈ (q ^ k).divisors, chi6pC p d := by
  rw [hpow q hq k]
  rw [Nat.sum_divisors_prime_pow hq]
  refine Finset.sum_congr rfl (fun i _hi => ?_)
  exact (chi6pC_pow p q i).symm

-- =====================================================================
-- §5. КИРПИЧ hmul В ЧИСТОЙ ФОРМЕ (инстанцирование def-цели k6p_power)
-- =====================================================================

/-- Мультипликативность aK6p по взаимно простым — чистая форма def-цели
`K6pPower.aK_mul_goal_K6p` (ЗАКРЫТА в k6p_power как
`aK_mul_goal_K6p_proved`; случаи нулей учтены там же: Coprime 0 n ⟹ n = 1). -/
lemma aK_mul_K6p {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] {m n : ℕ}
    (hcop : Nat.Coprime m n) :
    aK (K6P p) (m * n) = aK (K6P p) m * aK (K6P p) n :=
  aK_mul_goal_K6p_proved (p := p) m n hcop

-- =====================================================================
-- §6. СБОРКА: ∀ n ≠ 0: zetaCoeff (K6P p) n = Σ_{d | n} χ_{−24p}(d)
--     (дословный перенос §3 param_identity: n = q^e·m, hmul + §4 + IH)
-- =====================================================================
--
-- индукция по n: n = q^e·m, где q | n — простое, e = n.factorization q,
-- m = n / q^e (q^e | n по `Prime.pow_dvd_iff_le_factorization`,
-- gcd(q^e, m) = 1 по `factorization_mul`+`coprime_iff_not_dvd`,
-- m < n по `Nat.div_lt_self`); левая часть: hmul + §4; правая:
-- `divisorSumChi6p_mul` + §4. Текст индукции НЕ зависит от характера —
-- заменены только chiNat ↦ chi6pC и гипотезы hpow/hmul (параметры).

/-- Индукционный шаг сборки — приватная ПАРАМЕТРИЧЕСКАЯ версия
`coeffIdentity_ind_param` с χ_{−24p} = chi6pC (кирпичи hpow/hmul — гипотезы,
поэтому утверждение не требует p ≠ 3). -/
private theorem coeffIdentity_ind_K6p {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
    (hpow : local_power_goal_K6p p) (hmul : aK_mul_goal_K6p p) :
    ∀ n : ℕ, n ≠ 0 →
      zetaCoeff (K6P p) n = ∑ d ∈ n.divisors, chi6pC p d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · -- n = 1: a_1 = 1 = Σ_{d | 1} χ(d)
        subst n
        rw [zetaCoeff_one (K := (K6P p))]
        exact (divisorSumChi6p_one p).symm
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
          zetaCoeff (K6P p) n = ((aK (K6P p) (m * q ^ e) : ℕ) : ℂ) := by
            unfold zetaCoeff
            rw [← hnm]
          _ = ((aK (K6P p) m * aK (K6P p) (q ^ e) : ℕ) : ℂ) := by
            rw [hmul m (q ^ e) hcop.symm]
          _ = ((aK (K6P p) m : ℂ) * (aK (K6P p) (q ^ e) : ℂ)) := by
            push_cast
            ring
          _ = zetaCoeff (K6P p) m * zetaCoeff (K6P p) (q ^ e) := by
            simp [zetaCoeff]
          _ = (∑ d ∈ m.divisors, chi6pC p d) * (∑ d ∈ (q ^ e).divisors, chi6pC p d) := by
            rw [ih m hmlt hm0]
            rw [primePow_identity_K6p (p := p) hpow q hq e]
          _ = ∑ d ∈ (m * q ^ e).divisors, chi6pC p d := by
            exact (divisorSumChi6p_mul (p := p) hcop.symm).symm
          _ = ∑ d ∈ n.divisors, chi6pC p d := by
            rw [hnm]

-- =====================================================================
-- §7. ГЛАВНАЯ ТЕОРЕМА И ЗАКРЫТИЕ DEF-ЦЕЛЕЙ k6p_power
-- =====================================================================

/-- ГЛАВНАЯ ТЕОРЕМА: coefficient identity для K6p = ℚ(√−6p) для ЛЮБОГО
простого p ≡ 3 (mod 4), p ≠ 3:  ∀ n ≠ 0:  a_n(K6p) = Σ_{d | n} χ_{−24p}(d),
χ_{−24p}(d) = χ₄(d)·χ₈(d)·(d/3)·(d/p). Оба кирпича закрыты ранее и ИСПОЛЬЗОВАНЫ:
G4 — `K6pPower.local_power_goal_K6p_proved` (через §4; требует p ≠ 3),
hmul — `K6pPower.aK_mul_goal_K6p_proved` (через `aK_mul_K6p`, §5; безусловно).
Гипотеза p ≠ 3 существенна: при p = 3 тождество ЛОЖНО (см. шапку файла). -/
theorem coeff_identity_K6p_proved (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) :
    ∀ n : ℕ, n ≠ 0 →
      zetaCoeff (K6P p) n = ∑ d ∈ n.divisors, (chi6p p (d : ℤ) : ℂ) :=
  coeffIdentity_ind_K6p (p := p)
    (local_power_goal_K6p_proved (p := p) hp3')
    (aK_mul_goal_K6p_proved (p := p))

/-- ИТОГОВАЯ def-ЦЕЛЬ k6p_power `coeff_identity_goal_K6p` — ЗАКРЫТА
(при p ≠ 3 — области применимости кирпича G4). -/
theorem coeff_identity_goal_K6p_proved {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) :
    coeff_identity_goal_K6p p :=
  coeff_identity_K6p_proved p hp3'

/-- ОСТАТОЧНАЯ ЦЕЛЬ k6p_power `coeff_identity_reduction_goal_K6p` — ЗАКРЫТА
БЕЗУСЛОВНО: сборка §6 параметрична по кирпичам hpow/hmul, поэтому импликация
«G4 ∧ hmul ⟹ coefficient identity» доказана дословно (без p ≠ 3). -/
theorem coeff_identity_reduction_goal_K6p_proved {p : ℕ} [Fact p.Prime]
    [Fact (p % 4 = 3)] :
    coeff_identity_reduction_goal_K6p p :=
  fun hpow hmul => coeffIdentity_ind_K6p hpow hmul

-- =====================================================================
-- §7b. ЗАГОТОВКИ §5 k6p_basis_close: МУЛЬТИПЛИКАТИВНОСТЬ И ПЕРИОД mod 24p
-- =====================================================================

section BasisCloseGoals

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ЦЕЛЬ k6p_identity №1 из k6p_basis_close — ЗАКРЫТА: χ_{−24p} полностью
мультипликативен (это ровно `chi6p_mul`). -/
lemma identity_chi_mul_goal_proved :
    K6pBasisClose.identity_chi_mul_goal (p := p) :=
  chi6p_mul p

/-- Приведение аргумента в ZMod n по делимости: a + D ≡ a (mod n) при n | D. -/
private lemma intCast_add_of_dvd (a D : ℤ) {n : ℕ} (h : (n : ℤ) ∣ D) :
    ((a + D : ℤ) : ZMod n) = (a : ZMod n) := by
  push_cast
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd D n).mpr h, add_zero]

/-- Лежандр по r периодичен с любым периодом D, кратным r (значение
`quadraticChar (ZMod r)` зависит только от класса вычета). -/
private lemma legendreSym_add_of_dvd {r : ℕ} [Fact r.Prime] (a D : ℤ)
    (h : (r : ℤ) ∣ D) :
    legendreSym r (a + D) = legendreSym r a := by
  have hc : ((a + D : ℤ) : ZMod r) = (a : ZMod r) := by
    push_cast
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd D r).mpr h, add_zero]
  change quadraticChar (ZMod r) ((a + D : ℤ) : ZMod r) =
    quadraticChar (ZMod r) ((a : ℤ) : ZMod r)
  rw [hc]

/-- ЦЕЛЬ k6p_identity №2 из k6p_basis_close — ЗАКРЫТА: χ_{−24p} периодичен
по модулю 24p: χ(a + 24p) = χ(a). Все четыре множителя: χ₄ (24p кратно 4),
χ₈ (24p кратно 8), (·/3) (24p кратно 3), (·/p) (24p кратно p). -/
lemma identity_chi_period_goal_proved :
    K6pBasisClose.identity_chi_period_goal (p := p) := by
  intro a
  unfold chi6p
  have h4 : ((a + ((24 * p : ℕ) : ℤ) : ℤ) : ZMod 4) = (a : ZMod 4) :=
    intCast_add_of_dvd a ((24 * p : ℕ) : ℤ) (by
      refine ⟨6 * (p : ℤ), ?_⟩
      push_cast
      ring)
  have h8 : ((a + ((24 * p : ℕ) : ℤ) : ℤ) : ZMod 8) = (a : ZMod 8) :=
    intCast_add_of_dvd a ((24 * p : ℕ) : ℤ) (by
      refine ⟨3 * (p : ℤ), ?_⟩
      push_cast
      ring)
  have hl3 : legendreSym 3 (a + ((24 * p : ℕ) : ℤ)) = legendreSym 3 a :=
    legendreSym_add_of_dvd a ((24 * p : ℕ) : ℤ) (by
      refine ⟨8 * (p : ℤ), ?_⟩
      push_cast
      ring)
  have hlp : legendreSym p (a + ((24 * p : ℕ) : ℤ)) = legendreSym p a :=
    legendreSym_add_of_dvd a ((24 * p : ℕ) : ℤ) (by
      refine ⟨24, ?_⟩
      push_cast
      ring)
  rw [h4, h8, hl3, hlp]

/-- ПАКЕТ `K6pBasisClose.next_file_goals` (§5 k6p_basis_close) — ЗАКРЫТ
ЦЕЛИКОМ: мультипликативность + периодичность χ_{−24p}. -/
theorem next_file_goals_proved :
    K6pBasisClose.next_file_goals (p := p) :=
  ⟨identity_chi_mul_goal_proved, identity_chi_period_goal_proved⟩

end BasisCloseGoals

-- =====================================================================
-- §8. ЧИСЛЕННЫЕ ВИТРИНЫ p = 7 (тождество для n = 1..20), χ-ВИТРИНЫ, p = 11/23
-- =====================================================================
--
-- Таблица aK = zetaCoeff (K6P 7) n, n = 1..20 (независимый перебор идеалов
-- 𝓞 = ℤ[ω], ω² = −42 в HNF-базисе: решётки индекса n, замкнутые по умножению
-- на ω (M(x,y) = (−42y, x)); python 2026-09-13, совпала с правыми частями):
--   1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 2, 1, 0, 1, 2, 1, 0, 0
-- (для n ≤ 8 и n = 13, 25, 26 совпадает с витринами k6p_power §6: разветвления
-- 2, 3, 7 (aK = 1), 5 инертно (aK(5) = 0, aK(25) = 1), 13 расщепляется
-- (aK = 2), aK(26) = aK(2)·aK(13) = 2); правые части Σ_{d|n} χ_{−24p}(d)
-- посчитаны в ядре Lean (`decide`), левые даёт ГЛАВНАЯ ТЕОРЕМА §7.

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (23 % 4 = 3) := ⟨by norm_num⟩

/-- ℤ-сумма по делителям → ℂ-сумма (через `map_sum` кольцевого гомоморфизма),
для любого простого p (в k6p — с четырёхмножительным chi6p). -/
private lemma cast_divisorSum (p : ℕ) [Fact p.Prime] (n m : ℕ)
    (h : (∑ d ∈ n.divisors, chi6p p (d : ℤ)) = (m : ℤ)) :
    (∑ d ∈ n.divisors, (chi6p p (d : ℤ) : ℂ)) = (m : ℂ) := by
  have hmap : (Int.castRingHom ℂ) (∑ d ∈ n.divisors, chi6p p (d : ℤ)) =
      ∑ d ∈ n.divisors, (chi6p p (d : ℤ) : ℂ) :=
    map_sum (Int.castRingHom ℂ) (fun d : ℕ => chi6p p (d : ℤ)) n.divisors
  rw [← hmap, h]
  simp

-- Сверка «левая часть = таблица» для n = 1..20: правые части каждой строки
-- посчитаны ядром Lean (`decide`), левые даёт ГЛАВНАЯ ТЕОРЕМА §7.

example : zetaCoeff (K6P 7) 1 = (1 : ℂ) := by
  rw [coeff_identity_K6p_proved 7 (by norm_num) 1 (by norm_num)]
  simpa using cast_divisorSum 7 1 1 (by decide)

example : zetaCoeff (K6P 7) 2 = (1 : ℂ) := by
  rw [coeff_identity_K6p_proved 7 (by norm_num) 2 (by norm_num)]
  simpa using cast_divisorSum 7 2 1 (by decide)

example : zetaCoeff (K6P 7) 3 = (1 : ℂ) := by
  rw [coeff_identity_K6p_proved 7 (by norm_num) 3 (by norm_num)]
  simpa using cast_divisorSum 7 3 1 (by decide)

example : zetaCoeff (K6P 7) 4 = (1 : ℂ) := by
  rw [coeff_identity_K6p_proved 7 (by norm_num) 4 (by norm_num)]
  simpa using cast_divisorSum 7 4 1 (by decide)

example : zetaCoeff (K6P 7) 5 = (0 : ℂ) := by
  rw [coeff_identity_K6p_proved 7 (by norm_num) 5 (by norm_num)]
  simpa using cast_divisorSum 7 5 0 (by decide)

example : zetaCoeff (K6P 7) 6 = (1 : ℂ) := by
  rw [coeff_identity_K6p_proved 7 (by norm_num) 6 (by norm_num)]
  simpa using cast_divisorSum 7 6 1 (by decide)

example : zetaCoeff (K6P 7) 7 = (1 : ℂ) := by
  rw [coeff_identity_K6p_proved 7 (by norm_num) 7 (by norm_num)]
  simpa using cast_divisorSum 7 7 1 (by decide)

example : zetaCoeff (K6P 7) 8 = (1 : ℂ) := by
  rw [coeff_identity_K6p_proved 7 (by norm_num) 8 (by norm_num)]
  simpa using cast_divisorSum 7 8 1 (by decide)

example : zetaCoeff (K6P 7) 9 = (1 : ℂ) := by
  rw [coeff_identity_K6p_proved 7 (by norm_num) 9 (by norm_num)]
  simpa using cast_divisorSum 7 9 1 (by decide)

example : zetaCoeff (K6P 7) 10 = (0 : ℂ) := by
  rw [coeff_identity_K6p_proved 7 (by norm_num) 10 (by norm_num)]
  simpa using cast_divisorSum 7 10 0 (by decide)

example : zetaCoeff (K6P 7) 11 = (0 : ℂ) := by
  rw [coeff_identity_K6p_proved 7 (by norm_num) 11 (by norm_num)]
  simpa using cast_divisorSum 7 11 0 (by decide)

example : zetaCoeff (K6P 7) 12 = (1 : ℂ) := by
  rw [coeff_identity_K6p_proved 7 (by norm_num) 12 (by norm_num)]
  simpa using cast_divisorSum 7 12 1 (by decide)

example : zetaCoeff (K6P 7) 13 = (2 : ℂ) := by
  rw [coeff_identity_K6p_proved 7 (by norm_num) 13 (by norm_num)]
  simpa using cast_divisorSum 7 13 2 (by decide)

example : zetaCoeff (K6P 7) 14 = (1 : ℂ) := by
  rw [coeff_identity_K6p_proved 7 (by norm_num) 14 (by norm_num)]
  simpa using cast_divisorSum 7 14 1 (by decide)

example : zetaCoeff (K6P 7) 15 = (0 : ℂ) := by
  rw [coeff_identity_K6p_proved 7 (by norm_num) 15 (by norm_num)]
  simpa using cast_divisorSum 7 15 0 (by decide)

example : zetaCoeff (K6P 7) 16 = (1 : ℂ) := by
  rw [coeff_identity_K6p_proved 7 (by norm_num) 16 (by norm_num)]
  simpa using cast_divisorSum 7 16 1 (by decide)

example : zetaCoeff (K6P 7) 17 = (2 : ℂ) := by
  rw [coeff_identity_K6p_proved 7 (by norm_num) 17 (by norm_num)]
  simpa using cast_divisorSum 7 17 2 (by decide)

example : zetaCoeff (K6P 7) 18 = (1 : ℂ) := by
  rw [coeff_identity_K6p_proved 7 (by norm_num) 18 (by norm_num)]
  simpa using cast_divisorSum 7 18 1 (by decide)

example : zetaCoeff (K6P 7) 19 = (0 : ℂ) := by
  rw [coeff_identity_K6p_proved 7 (by norm_num) 19 (by norm_num)]
  simpa using cast_divisorSum 7 19 0 (by decide)

example : zetaCoeff (K6P 7) 20 = (0 : ℂ) := by
  rw [coeff_identity_K6p_proved 7 (by norm_num) 20 (by norm_num)]
  simpa using cast_divisorSum 7 20 0 (by decide)

-- ---------------------------------------------------------------------
-- ДВОЙНЫЕ СВЕРКИ С k6p_power §6 (значения aK извлечены из тождества §7)
-- ---------------------------------------------------------------------

/-- ДВОЙНАЯ СВЕРКА: aK(13) = 2 (13 расщепляется, χ(13) = +1) — как в k6p_power §6. -/
example : aK (K6P 7) 13 = 2 := by
  have h : zetaCoeff (K6P 7) 13 = (2 : ℂ) := by
    rw [coeff_identity_K6p_proved 7 (by norm_num) 13 (by norm_num)]
    simpa using cast_divisorSum 7 13 2 (by decide)
  unfold zetaCoeff at h
  exact_mod_cast h

/-- ДВОЙНАЯ СВЕРКА: aK(5) = 0 (5 инертно, χ(5) = −1) — как в k6p_power §6. -/
example : aK (K6P 7) 5 = 0 := by
  have h : zetaCoeff (K6P 7) 5 = (0 : ℂ) := by
    rw [coeff_identity_K6p_proved 7 (by norm_num) 5 (by norm_num)]
    simpa using cast_divisorSum 7 5 0 (by decide)
  unfold zetaCoeff at h
  exact_mod_cast h

/-- ДВОЙНАЯ СВЕРКА: aK(17) = 2 (17 расщепляется; 17 ≡ 1 (mod 4), ≡ 1 (mod 8)). -/
example : aK (K6P 7) 17 = 2 := by
  have h : zetaCoeff (K6P 7) 17 = (2 : ℂ) := by
    rw [coeff_identity_K6p_proved 7 (by norm_num) 17 (by norm_num)]
    simpa using cast_divisorSum 7 17 2 (by decide)
  unfold zetaCoeff at h
  exact_mod_cast h

/-- ДВОЙНАЯ СВЕРКА: aK(26) = 2 (мультипликативность 2·13: aK(2) = 1, aK(13) = 2). -/
example : aK (K6P 7) 26 = 2 := by
  have h : zetaCoeff (K6P 7) 26 = (2 : ℂ) := by
    rw [coeff_identity_K6p_proved 7 (by norm_num) 26 (by norm_num)]
    simpa using cast_divisorSum 7 26 2 (by decide)
  unfold zetaCoeff at h
  exact_mod_cast h

-- ---------------------------------------------------------------------
-- χ-ВИТРИНЫ (значения и структурные свойства)
-- ---------------------------------------------------------------------

/-- Витрина p = 7: χ_{−168}(5) = (+1)(−1)(−1)(−1) = −1 — инерция. -/
example : chi6p 7 (5 : ℤ) = -1 := by norm_num [chi6p]

/-- Витрина p = 7: χ_{−168}(13) = (+1)(−1)(+1)(−1) = 1 — расщепление. -/
example : chi6p 7 (13 : ℤ) = 1 := by norm_num [chi6p]

/-- Витрина мультипликативности χ_{−24p}: χ(3·5) = χ(3)·χ(5). -/
example : chi6p 7 ((3 : ℤ) * 5) = chi6p 7 3 * chi6p 7 5 := chi6p_mul 7 3 5

/-- Витрина степени: χ(5²) = χ(5)² = 1. -/
example : chi6p 7 ((5 : ℤ) ^ 2) = (chi6p 7 5) ^ 2 := chi6p_pow 7 5 2

/-- Витрина ℂ-версии: chi6pC 7 25 = chi6pC 7 (5²) = 1. -/
example : chi6pC 7 25 = (1 : ℂ) := by
  rw [show (25 : ℕ) = 5 ^ 2 by norm_num, chi6pC_pow]
  norm_num [chi6pC, chi6p]

/-- Витрина ℂ-мультипликативности: chi6pC 7 6 = chi6pC 7 2 · chi6pC 7 3 (= 0). -/
example : chi6pC 7 6 = chi6pC 7 2 * chi6pC 7 3 := chi6pC_mul 7 2 3

-- ---------------------------------------------------------------------
-- ВИТРИНЫ §7b: ЗАГОТОВКИ k6p_basis_close
-- ---------------------------------------------------------------------

/-- Витрина периода (заготовка №2 закрыта): χ_{−168}(13 + 168) = χ_{−168}(13) = 1. -/
example : chi6p 7 (13 + ((24 * 7 : ℕ) : ℤ)) = 1 := by
  rw [identity_chi_period_goal_proved (p := 7) 13]
  norm_num [chi6p]

/-- Витрина закрытой цели №1: χ_{−24p} полностью мультипликативен (p = 7). -/
example : K6pBasisClose.identity_chi_mul_goal (p := 7) :=
  identity_chi_mul_goal_proved (p := 7)

/-- Витрина закрытой цели №2: χ_{−24p} периодичен mod 24p (p = 7). -/
example : K6pBasisClose.identity_chi_period_goal (p := 7) :=
  identity_chi_period_goal_proved (p := 7)

/-- Витрина: ВЕСЬ пакет `next_file_goals` (§5 k6p_basis_close) закрыт при p = 7. -/
example : K6pBasisClose.next_file_goals (p := 7) :=
  next_file_goals_proved (p := 7)

-- ---------------------------------------------------------------------
-- ВИТРИНЫ p = 11, 23 (тождество на отдельных n)
-- ---------------------------------------------------------------------

/-- Витрина p = 11: zetaCoeff (5) = Σ_{d|5} χ_{−264}(d) = 1 + χ(5) = 2. -/
example : zetaCoeff (K6P 11) 5 = (2 : ℂ) := by
  rw [coeff_identity_K6p_proved 11 (by norm_num) 5 (by norm_num)]
  simpa using cast_divisorSum 11 5 2 (by decide)

/-- Витрина p = 11: zetaCoeff (3) = 1 (разветвление 3, χ_{−264}(3) = 0). -/
example : zetaCoeff (K6P 11) 3 = (1 : ℂ) := by
  rw [coeff_identity_K6p_proved 11 (by norm_num) 3 (by norm_num)]
  simpa using cast_divisorSum 11 3 1 (by decide)

/-- Витрина p = 23: zetaCoeff (5) = 1 + χ_{−552}(5) = 1 − 1 = 0 (инерция 5). -/
example : zetaCoeff (K6P 23) 5 = (0 : ℂ) := by
  rw [coeff_identity_K6p_proved 23 (by norm_num) 5 (by norm_num)]
  simpa using cast_divisorSum 23 5 0 (by decide)

/-- Коллизия-контроль: 24p ≡ 0 (mod 4), (mod 8), (mod 3) и (mod p) для p = 7
— вход периодичности §7b. -/
example : ((24 * 7 : ℕ)) % 4 = 0 := by norm_num
example : ((24 * 7 : ℕ)) % 8 = 0 := by norm_num
example : ((24 * 7 : ℕ)) % 3 = 0 := by norm_num
example : ((24 * 7 : ℕ)) % 7 = 0 := by norm_num

end Showcases

end K6pIdentity
