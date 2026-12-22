import k2p_power
import k2p_qr
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic

/-!
# k2p_identity.lean — ПОЛНОЕ коэффициентное тождество для K2p = ℚ(√−2p)
(namespace `K2pIdentity`; восьмой файл K2p-конвейера; mathlib @5aedf732;
0 sorry/axiom/admit/unsafe)

ЗАКРЫВАЕТ остаток §5 `k2p_power.lean` — итоговую def-цель `coeff_identity_goal_K2p`:

    ∀ n ≠ 0:  zetaCoeff (K2P p) n = Σ_{d | n} χ_{−8p}(d),
    χ_{−8p}(d) = χ₈(d)·(d/p) = `K2pGround.chi2p p (d : ℤ)`

(ℂ-форма: слагаемые `(chi2p p (d : ℤ) : ℂ)`). Оба кирпича БЫЛИ ЗАКРЫТЫ в k2p_power:

  * `K2pPower.local_power_goal_K2p_proved` (G4):
      ∀ q простое, k:  zetaCoeff (K2P p) (q^k) = Σ_{i=0}^{k} χ_{−8p}(q)^i;
  * `K2pPower.aK_mul_goal_K2p_proved` (hmul): мультипликативность aK2p по
      взаимно простым (общий UFD-слой, безусловная форма).

Новой теории полей/идеалов в этом файле НЕТ: перенос §1–3 сборки
`param_identity.lean` на характер χ_{−8p} = chi2p (композит 8p, ЧЁТНЫЙ модуль) —
как §1–3 `k5p_identity.lean` для χ_{−5p}, но с ДВУМЯ отличиями:

  (1) МУЛЬТИПЛИКАТИВНОСТЬ χ_{−8p} (§1) собирается из ДВУХ характеров:
      χ_{−8p} = χ₈·(·/p). Второй — обычный `legendreSym.mul` (как в k5p);
      первый — `ZMod.χ₈ : MulChar (ZMod 8) ℤ` (в mathlib это MulChar,
      расширяющий MonoidHom), мультипликативность даёт `map_mul` (лемма
      `chi8_mul`). Тонкость элаборации: χ₈ принимает `ZMod 8`, поэтому
      `ZMod.χ₈ (m * n)` с ожидаемым типом `ZMod 8` раскрывается как
      `χ₈ (↑m * ↑n)`; лемма сформулирована через ЯВНЫЙ каст `((m*n : ℤ) : ZMod 8)`,
      чтобы `rw` срабатывал в `chi2p p (m*n)`;
  (2) ℂ-версия на ℕ `chi2pC` и суммы по делителям §3 — дословный перенос
      (χ₂-ветвь не нужна: chi2p сам обнуляется на чётных: χ₈(even) = 0).

ИНДУКЦИОННАЯ СБОРКА §6 (n = q^e·m) — дословный перенос §3 `param_identity.lean`
и §6 `k5p_identity.lean` с заменой `chiNat p`/`chi5pC` ↦ `chi2pC`,
`K5P` ↦ `K2P`; кирпичи hpow/hmul — вызовы ЗАКРЫТЫХ теорем k2p_power
(свободных гипотез не остаётся):

  §1 `chi8_mul`/`chi2p_mul`/`chi2p_pow` — полная мультипликативность χ_{−8p}
      (χ₈ через `MulChar.map_mul`, (·/p) через `legendreSym.mul`; нули
      автоматичны: χ₈(чётное) = 0, p ∣ m·n ⟹ p ∣ m или p ∣ n);
  §2 `chi2pC` (ℂ-версия на ℕ), `chi2pC_mul`/`chi2pC_pow` (аналог `chiNat_pow`);
  §3 `divisorSumChi2p_one`/`divisorSumChi2p_mul` (копия `divisorSumChi_mul_param`:
      `Nat.Coprime.divisors_mul` + `Finset.sum_product`);
  §4 `primePow_identity_K2p` — форма суммы по делителям q^k из G4-кирпича
      (`K2pPower.zetaCoeff2p_local` + `Nat.sum_divisors_prime_pow`);
  §5 `aK_mul_K2p` — hmul в чистой форме (`aK_mul_goal_K2p_proved`);
  §6 сильная индукция по n = q^e·m (`coeffIdentity_ind_K2p`): дословный перенос
      §3 param_identity, hmul = `aK_mul_K2p`, hpow = §4;
  §7 ГЛАВНАЯ ТЕОРЕМА `coeff_identity_K2p_proved` + закрытие def-целей k2p_power:
      `coeff_identity_goal_K2p_proved`, `coeff_identity_reduction_goal_K2p_proved`;
  §8 витрины p = 7: тождество для n = 1..20 (таблица
      1,1,2,1,2,2,1,1,3,2,0,2,2,1,4,1,0,3,2,2 — правые части посчитаны в ядре
      (`decide`), левые даёт главная теорема; таблица совпала с витринами
      k2p_power §6 для n ≤ 8 и сверена НЕЗАВИСИМЫМ перебором решёток индекса n
      в ℤ[ω], ω² = −14, инвариантных относительно умножения на ω — python,
      2026-09-11), таблица χ₈ (residues 0..7), витрины мультипликативности
      chi2p/chi2pC и «двойные сверки» aK(3) = 2, aK(11) = 0.

ОСТАТОК конвейера (вне этого файла): аналитический слой
ζ_{K2p}(s) = ζ(s)·L(s, χ_{−8p}) при ЧЁТНОМ модуле 8p (другое glue, чем у K5p:
χ обнуляется на чётных — надстройка над glueM, риск №2 OCTAL_CONDUIT_PLAN §2.3)
и геометрическая сборка `k2p_final` (residue = πh/√(8p), discr = −8p).
UFD/KD-часть после этого файла закрыта полностью.

Компиляция (cwd = ath/lean):
  env LEAN_PATH=/home/cc/src/wmw/ath/lean /home/cc/.elan/bin/lake env lean -R . k2p_identity.lean
-/

set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators Polynomial NumberField
open AnalyticFactor
open K2pGround
open K2pPower

namespace K2pIdentity

-- =====================================================================
-- §1. ПОЛНАЯ МУЛЬТИПЛИКАТИВНОСТЬ χ_{−8p} = χ₈·χ_p
-- =====================================================================

/-- χ₈ ПОЛНОСТЬЮ мультипликативен: χ₈(m·n) = χ₈(m)·χ₈(n) для ЛЮБЫХ m, n : ℤ.
`ZMod.χ₈ : MulChar (ZMod 8) ℤ` (mathlib) расширяет `MonoidHom`, поэтому это
лемма `map_mul` после переноса каста через произведение. Чётные аргументы
автоматичны: обе стороны зануляются (χ₈(even) = 0). НОВОЕ vs K5p: в
χ_{−5p} = (·/5)(·/p) оба множителя — `legendreSym`; здесь первый множитель —
χ₈, для которого в mathlib НЕТ готовой леммы мультипликативности «на ℤ»,
собираем её из `MulChar`-структуры. Тонкость элаборации: `ZMod.χ₈ (m * n)`
с ожидаемым типом `ZMod 8` раскрывается как `χ₈ (↑m * ↑n)`, поэтому каст
записан ЯВНО: `((m*n : ℤ) : ZMod 8)`. -/
lemma chi8_mul (m n : ℤ) :
    ZMod.χ₈ ((m * n : ℤ) : ZMod 8) = ZMod.χ₈ (m : ZMod 8) * ZMod.χ₈ (n : ZMod 8) := by
  push_cast
  exact map_mul ZMod.χ₈ (m : ZMod 8) (n : ZMod 8)

/-- χ_{−8p} = `chi2p p` ПОЛНОСТЬЮ мультипликативен:
χ(m·n) = χ(m)·χ(n) для ЛЮБЫХ m, n : ℤ (произведение χ₈ и лежандра:
`chi8_mul` + `legendreSym.mul`; нули не требуют отдельного разбора). -/
lemma chi2p_mul (p : ℕ) [Fact p.Prime] (m n : ℤ) :
    chi2p p (m * n) = chi2p p m * chi2p p n := by
  unfold chi2p
  rw [chi8_mul, legendreSym.mul]
  ring

/-- Степенная форма мультипликативности: χ(a^k) = χ(a)^k (аналог
`AnalyticFactor.chiNat_pow`/`chi5p_pow` для χ_{−8p}). -/
lemma chi2p_pow (p : ℕ) [Fact p.Prime] (a : ℤ) (k : ℕ) :
    chi2p p (a ^ k) = (chi2p p a) ^ k := by
  induction k with
  | zero => simp [chi2p]
  | succ k ih =>
      rw [pow_succ, pow_succ, chi2p_mul p (a ^ k) a, ih]

-- =====================================================================
-- §2. ℂ-ВЕРСИЯ χ_{−8p} НА ℕ (аналог chiNat) И ЕЁ МУЛЬТИПЛИКАТИВНОСТЬ
-- =====================================================================

/-- ℂ-значная версия χ_{−8p} на натуральных d — аналог `AnalyticFactor.chiNat`
для составного (ЧЁТНОГО) модуля 8p: chi2pC p d = (chi2p p (d : ℤ) : ℂ). -/
def chi2pC (p : ℕ) [Fact p.Prime] (d : ℕ) : ℂ := (chi2p p (d : ℤ) : ℂ)

/-- Мультипликативность ℂ-версии по натуральным сомножителям
(перенос `chiNat_mul_param`). -/
lemma chi2pC_mul (p : ℕ) [Fact p.Prime] (m n : ℕ) :
    chi2pC p (m * n) = chi2pC p m * chi2pC p n := by
  unfold chi2pC
  rw [Nat.cast_mul, chi2p_mul, Int.cast_mul]

/-- Степенная форма ℂ-версии: chi2pC (n^k) = chi2pC n ^ k
(аналог `AnalyticFactor.chiNat_pow`). -/
lemma chi2pC_pow (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    chi2pC p (n ^ k) = (chi2pC p n) ^ k := by
  unfold chi2pC
  rw [Nat.cast_pow, chi2p_pow, Int.cast_pow]

-- =====================================================================
-- §3. СУММЫ ПО ДЕЛИТЕЛЯМ (перенос §1 param_identity с χ_p ↦ chi2pC)
-- =====================================================================

/-- Σ_{d | 1} χ_{−8p}(d) = 1 (правые части при n = 1). -/
lemma divisorSumChi2p_one (p : ℕ) [Fact p.Prime] :
    ∑ d ∈ (1 : ℕ).divisors, chi2pC p d = (1 : ℂ) := by
  simp [chi2pC, chi2p]

/-- Мультипликативность суммы по делителям: gcd(m,n) = 1 ⟹
Σ_{d | m·n} χ(d) = (Σ_{d | m} χ(d))·(Σ_{d | n} χ(d)) — копия
`divisorSumChi_mul_param` с chi2pC (`Nat.Coprime.divisors_mul` +
`Finset.sum_product`). -/
lemma divisorSumChi2p_mul {p : ℕ} [Fact p.Prime] {m n : ℕ} (hcop : Nat.Coprime m n) :
    (∑ d ∈ (m * n).divisors, chi2pC p d) =
      (∑ d ∈ m.divisors, chi2pC p d) * (∑ d ∈ n.divisors, chi2pC p d) := by
  rw [Nat.Coprime.divisors_mul hcop]
  rw [Finset.sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach, chi2pC p (x.val.1 * x.val.2)) =
    (∑ d ∈ m.divisors, chi2pC p d) * (∑ d ∈ n.divisors, chi2pC p d)
  calc
    (∑ x ∈ (m.divisors ×ˢ n.divisors).attach, chi2pC p (x.val.1 * x.val.2))
        = ∑ x ∈ (m.divisors ×ˢ n.divisors), chi2pC p (x.1 * x.2) := by
          exact Finset.sum_attach (s := (m.divisors ×ˢ n.divisors))
            (fun w : ℕ × ℕ => chi2pC p (w.1 * w.2))
    _ = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, chi2pC p (a * b) := by
          rw [Finset.sum_product]
    _ = (∑ a ∈ m.divisors, chi2pC p a) * (∑ b ∈ n.divisors, chi2pC p b) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b hb
          exact chi2pC_mul p a b

-- =====================================================================
-- §4. ПРОСТЫЕ СТЕПЕНИ: СУММА ПО ДЕЛИТЕЛЯМ q^k ИЗ G4-КИРПИЧА k2p_power
-- =====================================================================

/-- Из ЗАКРЫТОГО кирпича G4 (`K2pPower.zetaCoeff2p_local`, доказан через
встроенную KD-классификацию k2p_power §3 и QR-мосты k2p_qr) — форма суммы
по делителям: делители q^k суть q⁰..q^k (`Nat.sum_divisors_prime_pow`), и
χ(q^i) = χ(q)^i (`chi2pC_pow`). Аналог `primePow_identity_param`. -/
lemma primePow_identity_K2p {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
    (q : ℕ) (hq : q.Prime) (k : ℕ) :
    zetaCoeff (K2P p) (q ^ k) = ∑ d ∈ (q ^ k).divisors, chi2pC p d := by
  rw [zetaCoeff2p_local (p := p) q hq k]
  rw [Nat.sum_divisors_prime_pow hq]
  refine Finset.sum_congr rfl (fun i _hi => ?_)
  exact (chi2pC_pow p q i).symm

-- =====================================================================
-- §5. КИРПИЧ hmul В ЧИСТОЙ ФОРМЕ (инстанцирование def-цели k2p_power)
-- =====================================================================

/-- Мультипликативность aK2p по взаимно простым — чистая форма def-цели
`K2pPower.aK_mul_goal_K2p` (ЗАКРЫТА в k2p_power как
`aK_mul_goal_K2p_proved`; случаи нулей учтены там же). -/
lemma aK_mul_K2p {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] {m n : ℕ}
    (hcop : Nat.Coprime m n) :
    aK (K2P p) (m * n) = aK (K2P p) m * aK (K2P p) n :=
  aK_mul_goal_K2p_proved (p := p) m n hcop

-- =====================================================================
-- §6. СБОРКА: ∀ n ≠ 0: zetaCoeff (K2P p) n = Σ_{d | n} χ_{−8p}(d)
--     (дословный перенос §3 param_identity: n = q^e·m, hmul + §4 + IH)
-- =====================================================================
--
-- индукция по n: n = q^e·m, где q | n — простое, e = n.factorization q,
-- m = n / q^e (q^e | n по `Prime.pow_dvd_iff_le_factorization`,
-- gcd(q^e, m) = 1 по `factorization_mul`+`coprime_iff_not_dvd`,
-- m < n по `Nat.div_lt_self`); левая часть: hmul + §4; правая:
-- `divisorSumChi2p_mul` + §4. Текст индукции НЕ зависит от характера —
-- заменены только chiNat ↦ chi2pC и гипотезы hpow/hmul ↦ ЗАКРЫТЫЕ теоремы.

/-- Индукционный шаг сборки (приватная версия `coeffIdentity_ind_param`
конвейера param_identity с χ_{−8p} = chi2pC) -/
private theorem coeffIdentity_ind_K2p {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] :
    ∀ n : ℕ, n ≠ 0 →
      zetaCoeff (K2P p) n = ∑ d ∈ n.divisors, chi2pC p d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · -- n = 1: a_1 = 1 = Σ_{d | 1} χ(d)
        subst n
        rw [zetaCoeff_one (K := (K2P p))]
        exact (divisorSumChi2p_one p).symm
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
          zetaCoeff (K2P p) n = ((aK (K2P p) (m * q ^ e) : ℕ) : ℂ) := by
            unfold zetaCoeff
            rw [← hnm]
          _ = ((aK (K2P p) m * aK (K2P p) (q ^ e) : ℕ) : ℂ) := by
            rw [aK_mul_K2p (p := p) hcop.symm]
          _ = ((aK (K2P p) m : ℂ) * (aK (K2P p) (q ^ e) : ℂ)) := by
            push_cast
            ring
          _ = zetaCoeff (K2P p) m * zetaCoeff (K2P p) (q ^ e) := by
            simp [zetaCoeff]
          _ = (∑ d ∈ m.divisors, chi2pC p d) * (∑ d ∈ (q ^ e).divisors, chi2pC p d) := by
            rw [ih m hmlt hm0]
            rw [primePow_identity_K2p (p := p) q hq e]
          _ = ∑ d ∈ (m * q ^ e).divisors, chi2pC p d := by
            exact (divisorSumChi2p_mul (p := p) hcop.symm).symm
          _ = ∑ d ∈ n.divisors, chi2pC p d := by
            rw [hnm]

-- =====================================================================
-- §7. ГЛАВНАЯ ТЕОРЕМА И ЗАКРЫТИЕ DEF-ЦЕЛЕЙ k2p_power
-- =====================================================================

/-- ГЛАВНАЯ ТЕОРЕМА: coefficient identity для K2p = ℚ(√−2p) для ЛЮБОГО
простого p ≡ 3 (mod 4):  ∀ n ≠ 0:  a_n(K2p) = Σ_{d | n} χ_{−8p}(d),
χ_{−8p}(d) = χ₈(d)·(d/p). Оба кирпича закрыты ранее и ИСПОЛЬЗОВАНЫ:
G4 — `K2pPower.local_power_goal_K2p_proved` (через §4),
hmul — `K2pPower.aK_mul_goal_K2p_proved` (через `aK_mul_K2p`, §5). -/
theorem coeff_identity_K2p_proved (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    ∀ n : ℕ, n ≠ 0 →
      zetaCoeff (K2P p) n = ∑ d ∈ n.divisors, (chi2p p (d : ℤ) : ℂ) :=
  coeffIdentity_ind_K2p

/-- ИТОГОВАЯ def-ЦЕЛЬ k2p_power `coeff_identity_goal_K2p` — ЗАКРЫТА. -/
theorem coeff_identity_goal_K2p_proved {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] :
    coeff_identity_goal_K2p p :=
  coeff_identity_K2p_proved p

/-- ОСТАТОЧНАЯ ЦЕЛЬ k2p_power `coeff_identity_reduction_goal_K2p` — ЗАКРЫТА
(оба кирпича даны и закрыты; математического остатка в UFD-части нет). -/
theorem coeff_identity_reduction_goal_K2p_proved {p : ℕ} [Fact p.Prime]
    [Fact (p % 4 = 3)] :
    coeff_identity_reduction_goal_K2p p :=
  fun _ _ => coeff_identity_K2p_proved p

-- =====================================================================
-- §8. ЧИСЛЕННЫЕ ВИТРИНЫ p = 7 (тождество для n = 1..20) И χ₈-ВИТРИНЫ
-- =====================================================================
--
-- Таблица aK = zetaCoeff (K2P 7) n, n = 1..20:
--   1, 1, 2, 1, 2, 2, 1, 1, 3, 2, 0, 2, 2, 1, 4, 1, 0, 3, 2, 2
-- (для n ≤ 8 совпадает с витринами k2p_power §6: 1,1,2,1,2,2,1,1;
-- независимая сверка, python 2026-09-11: перебор решёток L = ⟨(a,b),(0,d)⟩,
-- a·d = n, в ℤ[ω], ω² = −14, инвариантных относительно умножения на ω —
-- число идеалов нормы n совпало с Σ_{d|n} χ_{−56}(d) для всех n ≤ 20);
-- правые части Σ_{d|n} χ_{−8p}(d) посчитаны в ядре Lean (`decide`),
-- левые даёт ГЛАВНАЯ ТЕОРЕМА §7.

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩

/-- ℤ-сумма по делителям → ℂ-сумма (через `map_sum` кольцевого гомоморфизма). -/
private lemma cast_divisorSum7 (n m : ℕ)
    (h : (∑ d ∈ n.divisors, chi2p 7 (d : ℤ)) = (m : ℤ)) :
    (∑ d ∈ n.divisors, (chi2p 7 (d : ℤ) : ℂ)) = (m : ℂ) := by
  have hmap : (Int.castRingHom ℂ) (∑ d ∈ n.divisors, chi2p 7 (d : ℤ)) =
      ∑ d ∈ n.divisors, (chi2p 7 (d : ℤ) : ℂ) :=
    map_sum (Int.castRingHom ℂ) (fun d : ℕ => chi2p 7 (d : ℤ)) n.divisors
  rw [← hmap, h]
  simp

-- Сверка «левая часть = таблица» для n = 1..20: правые части каждой строки
-- посчитаны ядром Lean (`decide`), левые даёт ГЛАВНАЯ ТЕОРЕМА §7.

example : zetaCoeff (K2P 7) 1 = (1 : ℂ) := by
  rw [coeff_identity_K2p_proved 7 1 (by norm_num)]
  simpa using cast_divisorSum7 1 1 (by decide)

example : zetaCoeff (K2P 7) 2 = (1 : ℂ) := by
  rw [coeff_identity_K2p_proved 7 2 (by norm_num)]
  simpa using cast_divisorSum7 2 1 (by decide)

example : zetaCoeff (K2P 7) 3 = (2 : ℂ) := by
  rw [coeff_identity_K2p_proved 7 3 (by norm_num)]
  simpa using cast_divisorSum7 3 2 (by decide)

example : zetaCoeff (K2P 7) 4 = (1 : ℂ) := by
  rw [coeff_identity_K2p_proved 7 4 (by norm_num)]
  simpa using cast_divisorSum7 4 1 (by decide)

example : zetaCoeff (K2P 7) 5 = (2 : ℂ) := by
  rw [coeff_identity_K2p_proved 7 5 (by norm_num)]
  simpa using cast_divisorSum7 5 2 (by decide)

example : zetaCoeff (K2P 7) 6 = (2 : ℂ) := by
  rw [coeff_identity_K2p_proved 7 6 (by norm_num)]
  simpa using cast_divisorSum7 6 2 (by decide)

example : zetaCoeff (K2P 7) 7 = (1 : ℂ) := by
  rw [coeff_identity_K2p_proved 7 7 (by norm_num)]
  simpa using cast_divisorSum7 7 1 (by decide)

example : zetaCoeff (K2P 7) 8 = (1 : ℂ) := by
  rw [coeff_identity_K2p_proved 7 8 (by norm_num)]
  simpa using cast_divisorSum7 8 1 (by decide)

example : zetaCoeff (K2P 7) 9 = (3 : ℂ) := by
  rw [coeff_identity_K2p_proved 7 9 (by norm_num)]
  simpa using cast_divisorSum7 9 3 (by decide)

example : zetaCoeff (K2P 7) 10 = (2 : ℂ) := by
  rw [coeff_identity_K2p_proved 7 10 (by norm_num)]
  simpa using cast_divisorSum7 10 2 (by decide)

example : zetaCoeff (K2P 7) 11 = (0 : ℂ) := by
  rw [coeff_identity_K2p_proved 7 11 (by norm_num)]
  simpa using cast_divisorSum7 11 0 (by decide)

example : zetaCoeff (K2P 7) 12 = (2 : ℂ) := by
  rw [coeff_identity_K2p_proved 7 12 (by norm_num)]
  simpa using cast_divisorSum7 12 2 (by decide)

example : zetaCoeff (K2P 7) 13 = (2 : ℂ) := by
  rw [coeff_identity_K2p_proved 7 13 (by norm_num)]
  simpa using cast_divisorSum7 13 2 (by decide)

example : zetaCoeff (K2P 7) 14 = (1 : ℂ) := by
  rw [coeff_identity_K2p_proved 7 14 (by norm_num)]
  simpa using cast_divisorSum7 14 1 (by decide)

example : zetaCoeff (K2P 7) 15 = (4 : ℂ) := by
  rw [coeff_identity_K2p_proved 7 15 (by norm_num)]
  simpa using cast_divisorSum7 15 4 (by decide)

example : zetaCoeff (K2P 7) 16 = (1 : ℂ) := by
  rw [coeff_identity_K2p_proved 7 16 (by norm_num)]
  simpa using cast_divisorSum7 16 1 (by decide)

example : zetaCoeff (K2P 7) 17 = (0 : ℂ) := by
  rw [coeff_identity_K2p_proved 7 17 (by norm_num)]
  simpa using cast_divisorSum7 17 0 (by decide)

example : zetaCoeff (K2P 7) 18 = (3 : ℂ) := by
  rw [coeff_identity_K2p_proved 7 18 (by norm_num)]
  simpa using cast_divisorSum7 18 3 (by decide)

example : zetaCoeff (K2P 7) 19 = (2 : ℂ) := by
  rw [coeff_identity_K2p_proved 7 19 (by norm_num)]
  simpa using cast_divisorSum7 19 2 (by decide)

example : zetaCoeff (K2P 7) 20 = (2 : ℂ) := by
  rw [coeff_identity_K2p_proved 7 20 (by norm_num)]
  simpa using cast_divisorSum7 20 2 (by decide)

/-- ДВОЙНАЯ СВЕРКА с витринами k2p_power §6: aK(3) = 2 (3 расщепляется,
χ_{−56}(3) = 1); значение извлечено из тождества §7. -/
example : aK (K2P 7) 3 = 2 := by
  have h : zetaCoeff (K2P 7) 3 = (2 : ℂ) := by
    rw [coeff_identity_K2p_proved 7 3 (by norm_num)]
    simpa using cast_divisorSum7 3 2 (by decide)
  unfold zetaCoeff at h
  exact_mod_cast h

/-- ДВОЙНАЯ СВЕРКА: aK(11) = 0 при p = 7 (11 инертно, χ_{−56}(11) = −1);
сверено с витриной k2p_kd §6 (χ(11) = −1). -/
example : aK (K2P 7) 11 = 0 := by
  have h : zetaCoeff (K2P 7) 11 = (0 : ℂ) := by
    rw [coeff_identity_K2p_proved 7 11 (by norm_num)]
    simpa using cast_divisorSum7 11 0 (by decide)
  unfold zetaCoeff at h
  exact_mod_cast h

-- ---------------------------------------------------------------------
-- χ₈-таблица и мультипликативность χ_{−8p} в ядре Lean
-- ---------------------------------------------------------------------

/-- Витрина χ₈ (residue −1 ≡ 7 mod 8): χ₈(7) = 1. -/
example : ZMod.χ₈ (7 : ℤ) = 1 := by decide

/-- Витрина χ₈ (residue 3 mod 8): χ₈(3) = −1. -/
example : ZMod.χ₈ (3 : ℤ) = -1 := by decide

/-- Витрина χ₈ (residue 5 mod 8): χ₈(5) = −1. -/
example : ZMod.χ₈ (5 : ℤ) = -1 := by decide

/-- Витрина χ₈ на чётном: χ₈(2) = 0 (нуль на чётных — chi2p обнуляется). -/
example : ZMod.χ₈ (2 : ℤ) = 0 := by decide

/-- Витрина χ₈-мультипликативности: χ₈(3·5) = χ₈(3)·χ₈(5) = 1. -/
example : ZMod.χ₈ ((3 : ℤ) * (5 : ℤ)) =
    ZMod.χ₈ (3 : ZMod 8) * ZMod.χ₈ (5 : ZMod 8) :=
  chi8_mul 3 5

/-- Витрина мультипликативности χ_{−8p}: χ(15) = χ(3)·χ(5) = 1·1 = 1. -/
example : chi2p 7 (15 : ℤ) = chi2p 7 3 * chi2p 7 5 := chi2p_mul 7 3 5

/-- Витрина χ(15) в числах: χ_{−56}(15) = χ₈(15)·(15/7) = (+1)·(+1) = 1
(15 ≡ 7 mod 8: χ₈ = 1; 15 ≡ 1 mod 7: (1/7) = 1; ср. строку n = 15). -/
example : chi2p 7 (15 : ℤ) = 1 := by norm_num [chi2p]

/-- Витрина степени: χ(3²) = χ(3)² = 1. -/
example : chi2p 7 ((3 : ℤ) ^ 2) = (chi2p 7 3) ^ 2 := chi2p_pow 7 3 2

/-- Витрина ℂ-версии: chi2pC 7 9 = chi2pC 7 (3²) = 1. -/
example : chi2pC 7 9 = (1 : ℂ) := by
  rw [show (9 : ℕ) = 3 ^ 2 by norm_num, chi2pC_pow]
  norm_num [chi2pC, chi2p]

/-- Витрина ℂ-мультипликативности: chi2pC 7 15 = chi2pC 7 3 · chi2pC 7 5. -/
example : chi2pC 7 15 = chi2pC 7 3 * chi2pC 7 5 := chi2pC_mul 7 3 5

end Showcases

end K2pIdentity
