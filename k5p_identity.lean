import k5p_power
import k5p_qr
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic

/-!
# k5p_identity.lean — ПОЛНОЕ коэффициентное тождество для K5p = ℚ(√−5p)
(namespace `K5pIdentity`; седьмой файл K5p-конвейера; mathlib @5aedf732;
0 sorry/axiom/admit/unsafe)

ЗАКРЫВАЕТ остаток §5 `k5p_power.lean` — итоговую def-цель `coeff_identity_goal_K5p`:

    ∀ n ≠ 0:  zetaCoeff (K5P p) n = Σ_{d | n} χ_{−5p}(d),   χ_{−5p}(d) = (d/5)·(d/p)

(ℂ-форма: слагаемые `(chi5p p (d : ℤ) : ℂ)`). Оба кирпича БЫЛИ ЗАКРЫТЫ в k5p_power:

  * `K5pPower.local_power_goal_K5p_proved` (G4):
      ∀ q простое, k:  zetaCoeff (K5P p) (q^k) = Σ_{i=0}^{k} χ_{−5p}(q)^i;
  * `K5pPower.aK_mul_goal_K5p_proved` (hmul): мультипликативность aK5p по
      взаимно простым (общий UFD-слой, безусловная форма).

Новой теории полей/идеалов в этом файле НЕТ: только перенос §1–3 сборки
`param_identity.lean` на характер χ_{−5p} = `chi5p p` (композит 5·p).

МЕХАНИЗМ (почему ПОРТ, а не инстанцирование). `ParamIdentity.lean` параметричен
по простому p, НО характер в нём жёстко χ_p = `AnalyticFactor.chiNat p`
(Лежандр mod p); χ_{−5p} — характер СОСТАВНОГО модуля 5p и не сводится к
chiNat. Поэтому переносится χ-интерфейс (мультипликативность, суммы по
делителям), а индукционная сборка §3 param_identity копируется дословно с
заменой `chiNat p` ↦ `chi5pC p`; кирпичи hpow/hmul — вызовы ЗАКРЫТЫХ теорем
k5p_power (свободных гипотез не остаётся):

  §1 `chi5p_mul`/`chi5p_pow` — полная мультипликативность χ_{−5p}:
      `legendreSym.mul` отдельно для mod 5 и mod p (нули автоматичны);
  §2 `chi5pC` (ℂ-версия на ℕ), `chi5pC_mul`/`chi5pC_pow` (аналог `chiNat_pow`);
  §3 `divisorSumChi5p_one`/`divisorSumChi5p_mul` (копия `divisorSumChi_mul_param`:
      `Nat.Coprime.divisors_mul` + `Finset.sum_product`);
  §4 `primePow_identity_K5p` — форма суммы по делителям q^k из G4-кирпича
      (`K5pPower.zetaCoeff5p_local` + `Nat.sum_divisors_prime_pow`);
  §5 сильная индукция по n = q^e·m (`coeffIdentity_ind_K5p`): дословный перенос
      §3 param_identity, hmul = `aK_mul_goal_K5p_proved`, hpow = §4;
  §6 ГЛАВНАЯ ТЕОРЕМА `coeff_identity_K5p_proved` + закрытие def-целей k5p_power:
      `coeff_identity_goal_K5p_proved`, `coeff_identity_reduction_goal_K5p_proved`;
  §7 витрины p = 7: тождество для n = 1..20, правые части посчитаны в ядре
      (`decide`); таблица значений сверена независимым перебором идеалов
      в HNF-базисе (python-проверка вне Lean) и согласована с витринами
      k5p_power §6 для n ≤ 8.

ОСТАТОК конвейера (вне этого файла): аналитический слой
ζ_{K5p}(s) = ζ(s)·L(s, χ_{−5p}) при СОСТАВНОМ модуле 5p (glueM/psiCRTGen,
риск №2 OCTAL_CONDUIT_PLAN §2.3) и геометрическая сборка `k5p_final`
(residue = πh/√(5p)). UFD/KD-часть после этого файла закрыта полностью.

Компиляция (cwd = ath/lean):
  LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . k5p_identity.lean
-/

set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators Polynomial NumberField
open AnalyticFactor
open K5pGround
open K5pPower

namespace K5pIdentity

-- =====================================================================
-- §1. ПОЛНАЯ МУЛЬТИПЛИКАТИВНОСТЬ χ_{−5p} = χ₅·χ_p
-- =====================================================================

/-- χ_{−5p} = `chi5p p` ПОЛНОСТЬЮ мультипликативен:
χ(m·n) = χ(m)·χ(n) для ЛЮБЫХ m, n : ℤ (перенос `chiNat_mul_param` на
композит 5p: два `legendreSym.mul` — для mod 5 и mod p). Нули не требуют
отдельного разбора: `chi5p p 0 = 0`, и p ∣ m·n ⟹ p ∣ m или p ∣ n
(аналогично для 5); в равенстве обе стороны зануляются автоматически. -/
lemma chi5p_mul (p : ℕ) [Fact p.Prime] (m n : ℤ) :
    chi5p p (m * n) = chi5p p m * chi5p p n := by
  unfold chi5p
  rw [legendreSym.mul, legendreSym.mul]
  ring

/-- Степенная форма мультипликативности: χ(a^k) = χ(a)^k (аналог
`AnalyticFactor.chiNat_pow` для составного характера). -/
lemma chi5p_pow (p : ℕ) [Fact p.Prime] (a : ℤ) (k : ℕ) :
    chi5p p (a ^ k) = (chi5p p a) ^ k := by
  induction k with
  | zero => simp [chi5p]
  | succ k ih =>
      rw [pow_succ, pow_succ, chi5p_mul p (a ^ k) a, ih]

-- =====================================================================
-- §2. ℂ-ВЕРСИЯ χ_{−5p} НА ℕ (аналог chiNat) И ЕЁ МУЛЬТИПЛИКАТИВНОСТЬ
-- =====================================================================

/-- ℂ-значная версия χ_{−5p} на натуральных d — аналог `AnalyticFactor.chiNat`
для составного характера: chi5pC p d = (chi5p p (d : ℤ) : ℂ). -/
def chi5pC (p : ℕ) [Fact p.Prime] (d : ℕ) : ℂ := (chi5p p (d : ℤ) : ℂ)

/-- Мультипликативность ℂ-версии по натуральным сомножителям
(перенос `chiNat_mul_param`). -/
lemma chi5pC_mul (p : ℕ) [Fact p.Prime] (m n : ℕ) :
    chi5pC p (m * n) = chi5pC p m * chi5pC p n := by
  unfold chi5pC
  rw [Nat.cast_mul, chi5p_mul, Int.cast_mul]

/-- Степенная форма ℂ-версии: chi5pC (n^k) = chi5pC n ^ k
(аналог `AnalyticFactor.chiNat_pow`). -/
lemma chi5pC_pow (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    chi5pC p (n ^ k) = (chi5pC p n) ^ k := by
  unfold chi5pC
  rw [Nat.cast_pow, chi5p_pow, Int.cast_pow]

-- =====================================================================
-- §3. СУММЫ ПО ДЕЛИТЕЛЯМ (перенос §1 param_identity с χ_p ↦ chi5pC)
-- =====================================================================

/-- Σ_{d | 1} χ_{−5p}(d) = 1 (правые части при n = 1). -/
lemma divisorSumChi5p_one (p : ℕ) [Fact p.Prime] :
    ∑ d ∈ (1 : ℕ).divisors, chi5pC p d = (1 : ℂ) := by
  simp [chi5pC, chi5p]

/-- Мультипликативность суммы по делителям: gcd(m,n) = 1 ⟹
Σ_{d | m·n} χ(d) = (Σ_{d | m} χ(d))·(Σ_{d | n} χ(d)) — копия
`divisorSumChi_mul_param` с chi5pC (`Nat.Coprime.divisors_mul` +
`Finset.sum_product`). -/
lemma divisorSumChi5p_mul {p : ℕ} [Fact p.Prime] {m n : ℕ} (hcop : Nat.Coprime m n) :
    (∑ d ∈ (m * n).divisors, chi5pC p d) =
      (∑ d ∈ m.divisors, chi5pC p d) * (∑ d ∈ n.divisors, chi5pC p d) := by
  rw [Nat.Coprime.divisors_mul hcop]
  rw [Finset.sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach, chi5pC p (x.val.1 * x.val.2)) =
    (∑ d ∈ m.divisors, chi5pC p d) * (∑ d ∈ n.divisors, chi5pC p d)
  calc
    (∑ x ∈ (m.divisors ×ˢ n.divisors).attach, chi5pC p (x.val.1 * x.val.2))
        = ∑ x ∈ (m.divisors ×ˢ n.divisors), chi5pC p (x.1 * x.2) := by
          exact Finset.sum_attach (s := (m.divisors ×ˢ n.divisors))
            (fun w : ℕ × ℕ => chi5pC p (w.1 * w.2))
    _ = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, chi5pC p (a * b) := by
          rw [Finset.sum_product]
    _ = (∑ a ∈ m.divisors, chi5pC p a) * (∑ b ∈ n.divisors, chi5pC p b) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b hb
          exact chi5pC_mul p a b

-- =====================================================================
-- §4. ПРОСТЫЕ СТЕПЕНИ: СУММА ПО ДЕЛИТЕЛЯМ q^k ИЗ G4-КИРПИЧА k5p_power
-- =====================================================================

/-- Из ЗАКРЫТОГО кирпича G4 (`K5pPower.zetaCoeff5p_local`, доказан через
KD-классификацию k5p_kd и QR-мосты k5p_qr) — форма суммы по делителям:
делители q^k суть q⁰..q^k (`Nat.sum_divisors_prime_pow`), и
χ(q^i) = χ(q)^i (`chi5pC_pow`). Аналог `primePow_identity_param`. -/
lemma primePow_identity_K5p {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
    (q : ℕ) (hq : q.Prime) (k : ℕ) :
    zetaCoeff (K5P p) (q ^ k) = ∑ d ∈ (q ^ k).divisors, chi5pC p d := by
  rw [zetaCoeff5p_local (p := p) q hq k]
  rw [Nat.sum_divisors_prime_pow hq]
  refine Finset.sum_congr rfl (fun i _hi => ?_)
  exact (chi5pC_pow p q i).symm

-- =====================================================================
-- §5. КИРПИЧ hmul В ЧИСТОЙ ФОРМЕ (инстанцирование def-цели k5p_power)
-- =====================================================================

/-- Мультипликативность aK5p по взаимно простым — чистая форма def-цели
`K5pPower.aK_mul_goal_K5p` (ЗАКРЫТА в k5p_power как
`aK_mul_goal_K5p_proved`; случаи нулей учтены там же). -/
lemma aK_mul_K5p {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] {m n : ℕ}
    (hcop : Nat.Coprime m n) :
    aK (K5P p) (m * n) = aK (K5P p) m * aK (K5P p) n :=
  aK_mul_goal_K5p_proved (p := p) m n hcop

-- =====================================================================
-- §6. СБОРКА: ∀ n ≠ 0: zetaCoeff (K5P p) n = Σ_{d | n} χ_{−5p}(d)
--     (дословный перенос §3 param_identity: n = q^e·m, hmul + §4 + IH)
-- =====================================================================
--
-- индукция по n: n = q^e·m, где q | n — простое, e = n.factorization q,
-- m = n / q^e (q^e | n по `Prime.pow_dvd_iff_le_factorization`,
-- gcd(q^e, m) = 1 по `factorization_mul`+`coprime_iff_not_dvd`,
-- m < n по `Nat.div_lt_self`); левая часть: hmul + §4; правая:
-- `divisorSumChi5p_mul` + §4. Текст индукции НЕ зависит от характера —
-- заменены только chiNat ↦ chi5pC и гипотезы hpow/hmul ↦ ЗАКРЫТЫЕ теоремы.

/-- Индукционный шаг сборки (приватная версия `coeffIdentity_ind_param`
конвейера param_identity с χ_{−5p} = chi5pC) -/
private theorem coeffIdentity_ind_K5p {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] :
    ∀ n : ℕ, n ≠ 0 →
      zetaCoeff (K5P p) n = ∑ d ∈ n.divisors, chi5pC p d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · -- n = 1: a_1 = 1 = Σ_{d | 1} χ(d)
        subst n
        rw [zetaCoeff_one (K := (K5P p))]
        exact (divisorSumChi5p_one p).symm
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
          zetaCoeff (K5P p) n = ((aK (K5P p) (m * q ^ e) : ℕ) : ℂ) := by
            unfold zetaCoeff
            rw [← hnm]
          _ = ((aK (K5P p) m * aK (K5P p) (q ^ e) : ℕ) : ℂ) := by
            rw [aK_mul_K5p (p := p) hcop.symm]
          _ = ((aK (K5P p) m : ℂ) * (aK (K5P p) (q ^ e) : ℂ)) := by
            norm_num
          _ = zetaCoeff (K5P p) m * zetaCoeff (K5P p) (q ^ e) := by
            simp [zetaCoeff]
          _ = (∑ d ∈ m.divisors, chi5pC p d) * (∑ d ∈ (q ^ e).divisors, chi5pC p d) := by
            rw [ih m hmlt hm0]
            rw [primePow_identity_K5p (p := p) q hq e]
          _ = ∑ d ∈ (m * q ^ e).divisors, chi5pC p d := by
            exact (divisorSumChi5p_mul (p := p) hcop.symm).symm
          _ = ∑ d ∈ n.divisors, chi5pC p d := by
            rw [hnm]

-- =====================================================================
-- §7. ГЛАВНАЯ ТЕОРЕМА И ЗАКРЫТИЕ DEF-ЦЕЛЕЙ k5p_power
-- =====================================================================

/-- ГЛАВНАЯ ТЕОРЕМА: coefficient identity для K5p = ℚ(√−5p) для ЛЮБОГО
простого p ≡ 3 (mod 4):  ∀ n ≠ 0:  a_n(K5p) = Σ_{d | n} χ_{−5p}(d),
χ_{−5p}(d) = (d/5)·(d/p). Оба кирпича закрыты ранее и ИСПОЛЬЗОВАНЫ:
G4 — `K5pPower.local_power_goal_K5p_proved` (через §4),
hmul — `K5pPower.aK_mul_goal_K5p_proved` (через `aK_mul_K5p`, §5). -/
theorem coeff_identity_K5p_proved (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    ∀ n : ℕ, n ≠ 0 →
      zetaCoeff (K5P p) n = ∑ d ∈ n.divisors, (chi5p p (d : ℤ) : ℂ) :=
  coeffIdentity_ind_K5p

/-- ИТОГОВАЯ def-ЦЕЛЬ k5p_power `coeff_identity_goal_K5p` — ЗАКРЫТА. -/
theorem coeff_identity_goal_K5p_proved {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] :
    coeff_identity_goal_K5p p :=
  coeff_identity_K5p_proved p

/-- ОСТАТОЧНАЯ ЦЕЛЬ k5p_power `coeff_identity_reduction_goal_K5p` — ЗАКРЫТА
(оба кирпича даны и закрыты; математического остатка в UFD-части нет). -/
theorem coeff_identity_reduction_goal_K5p_proved {p : ℕ} [Fact p.Prime]
    [Fact (p % 4 = 3)] :
    coeff_identity_reduction_goal_K5p p :=
  fun _ _ => coeff_identity_K5p_proved p

-- =====================================================================
-- §8. ЧИСЛЕННЫЕ ВИТРИНЫ p = 7 (тождество для n = 1..20)
-- =====================================================================
--
-- Таблица aK = zetaCoeff (K5P 7) n, n = 1..20 (независимый перебор идеалов
-- 𝓞 = ℤ[ω] в HNF-базисе (a, b+ω), N(I) = a·(b²+b+9), и сверка с UFD-формулами
-- k5p_power: 1, 0, 2, 1, 1, 0, 1, 0, 3, 0, 2, 2, 2, 0, 2, 1, 2, 0, 0, 1;
-- правые части Σ_{d|n} χ_{−5p}(d) посчитаны в ядре (`decide`) и совпадают.

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩

/-- ℤ-сумма по делителям → ℂ-сумма (через `map_sum` кольцевого гомоморфизма). -/
private lemma cast_divisorSum7 (n m : ℕ)
    (h : (∑ d ∈ n.divisors, chi5p 7 (d : ℤ)) = (m : ℤ)) :
    (∑ d ∈ n.divisors, (chi5p 7 (d : ℤ) : ℂ)) = (m : ℂ) := by
  have hmap : (Int.castRingHom ℂ) (∑ d ∈ n.divisors, chi5p 7 (d : ℤ)) =
      ∑ d ∈ n.divisors, (chi5p 7 (d : ℤ) : ℂ) :=
    map_sum (Int.castRingHom ℂ) (fun d : ℕ => chi5p 7 (d : ℤ)) n.divisors
  rw [← hmap, h]
  simp

-- Сверка «левая часть = таблица» для n = 1..20: правые части каждой строки
-- посчитаны ядром Lean (`decide`), левые даёт ГЛАВНАЯ ТЕОРЕМА §7.

example : zetaCoeff (K5P 7) 1 = (1 : ℂ) := by
  rw [coeff_identity_K5p_proved 7 1 (by norm_num)]
  simpa using cast_divisorSum7 1 1 (by decide)

example : zetaCoeff (K5P 7) 2 = (0 : ℂ) := by
  rw [coeff_identity_K5p_proved 7 2 (by norm_num)]
  simpa using cast_divisorSum7 2 0 (by decide)

example : zetaCoeff (K5P 7) 3 = (2 : ℂ) := by
  rw [coeff_identity_K5p_proved 7 3 (by norm_num)]
  simpa using cast_divisorSum7 3 2 (by decide)

example : zetaCoeff (K5P 7) 4 = (1 : ℂ) := by
  rw [coeff_identity_K5p_proved 7 4 (by norm_num)]
  simpa using cast_divisorSum7 4 1 (by decide)

example : zetaCoeff (K5P 7) 5 = (1 : ℂ) := by
  rw [coeff_identity_K5p_proved 7 5 (by norm_num)]
  simpa using cast_divisorSum7 5 1 (by decide)

example : zetaCoeff (K5P 7) 6 = (0 : ℂ) := by
  rw [coeff_identity_K5p_proved 7 6 (by norm_num)]
  simpa using cast_divisorSum7 6 0 (by decide)

example : zetaCoeff (K5P 7) 7 = (1 : ℂ) := by
  rw [coeff_identity_K5p_proved 7 7 (by norm_num)]
  simpa using cast_divisorSum7 7 1 (by decide)

example : zetaCoeff (K5P 7) 8 = (0 : ℂ) := by
  rw [coeff_identity_K5p_proved 7 8 (by norm_num)]
  simpa using cast_divisorSum7 8 0 (by decide)

example : zetaCoeff (K5P 7) 9 = (3 : ℂ) := by
  rw [coeff_identity_K5p_proved 7 9 (by norm_num)]
  simpa using cast_divisorSum7 9 3 (by decide)

example : zetaCoeff (K5P 7) 10 = (0 : ℂ) := by
  rw [coeff_identity_K5p_proved 7 10 (by norm_num)]
  simpa using cast_divisorSum7 10 0 (by decide)

example : zetaCoeff (K5P 7) 11 = (2 : ℂ) := by
  rw [coeff_identity_K5p_proved 7 11 (by norm_num)]
  simpa using cast_divisorSum7 11 2 (by decide)

example : zetaCoeff (K5P 7) 12 = (2 : ℂ) := by
  rw [coeff_identity_K5p_proved 7 12 (by norm_num)]
  simpa using cast_divisorSum7 12 2 (by decide)

example : zetaCoeff (K5P 7) 13 = (2 : ℂ) := by
  rw [coeff_identity_K5p_proved 7 13 (by norm_num)]
  simpa using cast_divisorSum7 13 2 (by decide)

example : zetaCoeff (K5P 7) 14 = (0 : ℂ) := by
  rw [coeff_identity_K5p_proved 7 14 (by norm_num)]
  simpa using cast_divisorSum7 14 0 (by decide)

example : zetaCoeff (K5P 7) 15 = (2 : ℂ) := by
  rw [coeff_identity_K5p_proved 7 15 (by norm_num)]
  simpa using cast_divisorSum7 15 2 (by decide)

example : zetaCoeff (K5P 7) 16 = (1 : ℂ) := by
  rw [coeff_identity_K5p_proved 7 16 (by norm_num)]
  simpa using cast_divisorSum7 16 1 (by decide)

example : zetaCoeff (K5P 7) 17 = (2 : ℂ) := by
  rw [coeff_identity_K5p_proved 7 17 (by norm_num)]
  simpa using cast_divisorSum7 17 2 (by decide)

example : zetaCoeff (K5P 7) 18 = (0 : ℂ) := by
  rw [coeff_identity_K5p_proved 7 18 (by norm_num)]
  simpa using cast_divisorSum7 18 0 (by decide)

example : zetaCoeff (K5P 7) 19 = (0 : ℂ) := by
  rw [coeff_identity_K5p_proved 7 19 (by norm_num)]
  simpa using cast_divisorSum7 19 0 (by decide)

example : zetaCoeff (K5P 7) 20 = (1 : ℂ) := by
  rw [coeff_identity_K5p_proved 7 20 (by norm_num)]
  simpa using cast_divisorSum7 20 1 (by decide)

/-- Витрина мультипликативности χ_{−5p}: χ(6) = χ(2)·χ(3) = (−1)·1 = −1. -/
example : chi5p 7 (6 : ℤ) = -1 := by
  rw [show (6 : ℤ) = 2 * 3 by norm_num, chi5p_mul]
  norm_num [chi5p]

/-- Витрина степени: χ(2²) = χ(2)² = 1. -/
example : chi5p 7 ((2 : ℤ) ^ 2) = 1 := by
  rw [chi5p_pow]
  norm_num [chi5p]

/-- Витрина ℂ-версии: chi5pC 7 4 = 1. -/
example : chi5pC 7 4 = (1 : ℂ) := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, chi5pC_pow]
  norm_num [chi5pC, chi5p]

end Showcases

end K5pIdentity
