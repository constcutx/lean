import k3p_power
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic

/-!
# k3p_identity.lean — ПОЛНОЕ коэффициентное тождество для K3p = ℚ(√−3p)
(namespace `K3pIdentity`; шестой файл K3p-конвейера; mathlib @5aedf732;
0 sorry/axiom/admit/unsafe)

ЗАКРЫВАЕТ остаток §5 `k3p_power.lean` — итоговую def-цель `coeff_identity_goal_K3p`:

    ∀ n ≠ 0:  zetaCoeff (K3P p) n = Σ_{d | n} χ_{−12p}(d),
    χ_{−12p}(d) = χ₄(d)·(d/3)·(d/p) = `K3pGround.chi3p p (d : ℤ)`

(ℂ-форма: слагаемые `(chi3p p (d : ℤ) : ℂ)`), вместе с закрытием заготовок §5
`k3p_basis_close` — `identity_chi_mul_goal` (полная мультипликативность χ_{−12p})
и `identity_chi_period_goal` (периодичность mod 12p). Оба коэффициентных кирпича
БЫЛИ ЗАКРЫТЫ в k3p_power:

  * `K3pPower.local_power_goal_K3p_proved` (G4; требует p ≠ 3):
      ∀ q простое, k:  zetaCoeff (K3P p) (q^k) = Σ_{i=0}^{k} χ_{−12p}(q)^i;
  * `K3pPower.aK_mul_goal_K3p_proved` (hmul): мультипликативность aK3p по
      взаимно простым (общий UFD-слой, безусловная форма).

ОСОБЫЕ СЛУЧАИ q = 2 И q = 3 — ИЗ KD (`k3p_kd`, инстанцировано в §3–§4 k3p_power):
кирпич G4 разбирает их KD-классификацией — q = 2 разветвлено с двойным корнем
x = 1 (f3 ≡ X²+1 ≡ (X−1)² mod 2, 𝔭₂ = PramTwoKD = (2, ω−1); НОВАЯ ветвь vs k6p,
где корень 0), q = 3 — «слой тройки» (f3 ≡ X² mod 3, двойной корень 0,
𝔭₃ = PramThreeKD = (3, ω)), q = p — 𝔭_p = PramPKD = (p, ω). Во всех трёх
χ_{−12p}(q) = 0 (`K3pQR.chi3p_two/three/self`) и aK(q^k) = 1
(`aK3p_two_pow/three_pow/p_pow`). В этом файле они ИСПОЛЬЗУЮТСЯ через
`local_power_goal_K3p_proved` (§4 — только форма суммы по делителям q^k);
отдельные витрины особых случаев 2 и 3 — в §8.

Новой теории полей/идеалов в этом файле НЕТ: перенос §1–3 сборки
`param_identity.lean` на характер χ_{−12p} = chi3p (композит 12p = 4·3·p) —
как §1–3 `k5p_identity.lean` для χ_{−5p} и `k2p_identity.lean` для χ_{−8p},
но с ТРЕМЯ множителями χ₄·(·/3)·(·/p):

  §1 `chi4_mul` (`MulChar.map_mul` для ZMod 4), `chi3p_mul`/`chi3p_pow` —
      полная мультипликативность χ_{−12p} (нули автоматичны: χ₄ обнуляется
      на чётных, 3 | m·n ⟹ 3 | m или 3 | n; то же для p);
  §2 `chi3pC` (ℂ-версия на ℕ), `chi3pC_mul`/`chi3pC_pow` (аналог chiNat);
  §3 `divisorSumChi3p_one`/`divisorSumChi3p_mul` (копия `divisorSumChi_mul_param`:
      `Nat.Coprime.divisors_mul` + `Finset.sum_product`);
  §4 `primePow_identity_K3p` — форма суммы по делителям q^k из G4-кирпича
      (через hpow — ПАРАМЕТРИЧЕСКИ, чтобы §6 не зависел от p ≠ 3);
  §5 `aK_mul_K3p` — hmul в чистой форме;
  §6 сильная индукция по n = q^e·m (`coeffIdentity_ind_K3p`, параметрическая
      по hpow/hmul): дословный перенос §3 param_identity с chiNat ↦ chi3pC;
  §7 ГЛАВНАЯ ТЕОРЕМА `coeff_identity_K3p_proved` (при p ≠ 3) + закрытие def-целей
      k3p_power: `coeff_identity_goal_K3p_proved` (p ≠ 3) и
      `coeff_identity_reduction_goal_K3p_proved` (БЕЗУСЛОВНО — сборка §6
      параметрична по кирпичам; гипотезы даны и закрыты);
  §7b заготовки §5 `k3p_basis_close` ЗАКРЫТЫ: `identity_chi_mul_goal_proved`,
      `identity_chi_period_goal_proved` (χ(a + 12p) = χ(a): аргумент χ₄ приводится
      к a в ZMod 4; легендры mod 3/p — значения `quadraticChar` на равных классах),
      `next_file_goals_proved`;
  §7c КАЛИБР конвейера (Lean-версия численной сверки k3p_reassess §3 блок 6):
      `chi3p_eq_chi6p_mul_chi8`: χ_{−12p}(a) = χ_{−24p}(a)·χ₈(a) для ВСЕХ a : ℤ —
      характеры K3p и K6p согласованы (χ₈² = 1 на нечётных, чётные зануляют χ₄);
  §8 витрины p = 7: тождество для n = 1..20 (таблица
      1,1,1,1,2,1,1,1,1,2,2,1,0,1,2,1,2,1,2,2 — правые части посчитаны в ядре
      (`decide`), левые даёт ГЛАВНАЯ ТЕОРЕМА §7; таблица совпадает с независимым
      перебором идеалов `k3p_power_report.md` §3: aK(5) = 2 — 5 расщепляется,
      aK(13) = 0 — инерция, aK(2) = aK(3) = aK(4) = aK(7) = 1 — разветвления),
      особые случаи 2/3 (KD), χ-витрины, период mod 12p, калибр; p = 11/19.

ПОЧЕМУ `hp3' : p ≠ 3`. При p = 3 K3P 3 = ℚ(√−9) = ℚ(i), 𝓞 = ℤ[i] ≠ ℤ[√−9]:
спуск/KD-слой требуют бесквадратности 3p (3·3 = 9 не бесквадратно), а тождество
с χ_{−36} ЛОЖНО: a_3(ℚ(i)) = 1 + χ₄(3) = 0, тогда как
Σ_{d|3} χ_{−36}(d) = 1 + 0 = 1 (χ_{−36}(3) = 0 — множитель (·/3) входит дважды).
Поэтому §7 несёт hp3', согласованно с k3p_ground/k3p_kd/k3p_power/k3p_basis_close.

Компиляция (cwd = ath/lean):
  python3 ath/lean/m2_compile.py k3p_identity --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open scoped BigOperators Polynomial NumberField
open AnalyticFactor
open K3pGround
open K3pPower

namespace K3pIdentity

-- =====================================================================
-- §1. ПОЛНАЯ МУЛЬТИПЛИКАТИВНОСТЬ χ_{−12p} = χ₄·(·/3)·(·/p)
-- =====================================================================

/-- χ₄ ПОЛНОСТЬЮ мультипликативен: χ₄(m·n) = χ₄(m)·χ₄(n) для ЛЮБЫХ m, n : ℤ.
`ZMod.χ₄ : MulChar (ZMod 4) ℤ` расширяет `MonoidHom`, поэтому это `map_mul`
после переноса каста через произведение. Чётные аргументы автоматичны:
обе стороны зануляются (χ₄(even) = 0). Перенос `k6p_identity.chi4_mul`. -/
lemma chi4_mul (m n : ℤ) :
    ZMod.χ₄ ((m * n : ℤ) : ZMod 4) =
      ZMod.χ₄ (m : ZMod 4) * ZMod.χ₄ (n : ZMod 4) := by
  push_cast
  exact map_mul ZMod.χ₄ (m : ZMod 4) (n : ZMod 4)

/-- χ_{−12p} = `chi3p p` ПОЛНОСТЬЮ мультипликативен:
χ(m·n) = χ(m)·χ(n) для ЛЮБЫХ m, n : ℤ (ТРИ множителя: `chi4_mul` +
`legendreSym.mul` отдельно для mod 3 и mod p). Нули не требуют отдельного
разбора: χ₄ обнуляется на чётных, а 3 | m·n (или p | m·n) ⟹ 3 | m или 3 | n
(p простое) — обе стороны зануляются. Отличие от k6p: нет множителя χ₈. -/
lemma chi3p_mul (p : ℕ) [Fact p.Prime] (m n : ℤ) :
    chi3p p (m * n) = chi3p p m * chi3p p n := by
  unfold chi3p
  rw [chi4_mul, legendreSym.mul, legendreSym.mul]
  ring

/-- Степенная форма мультипликативности: χ(a^k) = χ(a)^k (аналог
`AnalyticFactor.chiNat_pow`/`chi5p_pow`/`chi6p_pow` для χ_{−12p}). -/
lemma chi3p_pow (p : ℕ) [Fact p.Prime] (a : ℤ) (k : ℕ) :
    chi3p p (a ^ k) = (chi3p p a) ^ k := by
  induction k with
  | zero => simp [chi3p]
  | succ k ih =>
      rw [pow_succ, pow_succ, chi3p_mul p (a ^ k) a, ih]

-- =====================================================================
-- §2. ℂ-ВЕРСИЯ χ_{−12p} НА ℕ (аналог chiNat) И ЕЁ МУЛЬТИПЛИКАТИВНОСТЬ
-- =====================================================================

/-- ℂ-значная версия χ_{−12p} на натуральных d — аналог `AnalyticFactor.chiNat`
для составного характера (модуль 12p = 4·3·p, ЧЁТНЫЙ):
chi3pC p d = (chi3p p (d : ℤ) : ℂ). -/
def chi3pC (p : ℕ) [Fact p.Prime] (d : ℕ) : ℂ := (chi3p p (d : ℤ) : ℂ)

/-- Мультипликативность ℂ-версии по натуральным сомножителям
(перенос `chiNat_mul_param`/`chi5pC_mul`/`chi6pC_mul`). -/
lemma chi3pC_mul (p : ℕ) [Fact p.Prime] (m n : ℕ) :
    chi3pC p (m * n) = chi3pC p m * chi3pC p n := by
  unfold chi3pC
  rw [Nat.cast_mul, chi3p_mul, Int.cast_mul]

/-- Степенная форма ℂ-версии: chi3pC (n^k) = chi3pC n ^ k
(аналог `AnalyticFactor.chiNat_pow`). -/
lemma chi3pC_pow (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    chi3pC p (n ^ k) = (chi3pC p n) ^ k := by
  unfold chi3pC
  rw [Nat.cast_pow, chi3p_pow, Int.cast_pow]

-- =====================================================================
-- §3. СУММЫ ПО ДЕЛИТЕЛЯМ (перенос §1 param_identity с χ_p ↦ chi3pC)
-- =====================================================================

/-- Σ_{d | 1} χ_{−12p}(d) = 1 (правые части при n = 1). -/
lemma divisorSumChi3p_one (p : ℕ) [Fact p.Prime] :
    ∑ d ∈ (1 : ℕ).divisors, chi3pC p d = (1 : ℂ) := by
  rw [Nat.divisors_one, Finset.sum_singleton]
  show (chi3p p 1 : ℂ) = 1
  norm_num [chi3p]

/-- Мультипликативность суммы по делителям: gcd(m,n) = 1 ⟹
Σ_{d | m·n} χ(d) = (Σ_{d | m} χ(d))·(Σ_{d | n} χ(d)) — копия
`divisorSumChi_mul_param` с chi3pC (`Nat.Coprime.divisors_mul` +
`Finset.sum_product`; χ-мультипликативность — `chi3pC_mul`). -/
lemma divisorSumChi3p_mul {p : ℕ} [Fact p.Prime] {m n : ℕ} (hcop : Nat.Coprime m n) :
    (∑ d ∈ (m * n).divisors, chi3pC p d) =
      (∑ d ∈ m.divisors, chi3pC p d) * (∑ d ∈ n.divisors, chi3pC p d) := by
  rw [Nat.Coprime.divisors_mul hcop]
  rw [Finset.sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach, chi3pC p (x.val.1 * x.val.2)) =
    (∑ d ∈ m.divisors, chi3pC p d) * (∑ d ∈ n.divisors, chi3pC p d)
  calc
    (∑ x ∈ (m.divisors ×ˢ n.divisors).attach, chi3pC p (x.val.1 * x.val.2))
        = ∑ x ∈ (m.divisors ×ˢ n.divisors), chi3pC p (x.1 * x.2) := by
          exact Finset.sum_attach (s := (m.divisors ×ˢ n.divisors))
            (fun w : ℕ × ℕ => chi3pC p (w.1 * w.2))
    _ = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, chi3pC p (a * b) := by
          rw [Finset.sum_product]
    _ = (∑ a ∈ m.divisors, chi3pC p a) * (∑ b ∈ n.divisors, chi3pC p b) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b hb
          exact chi3pC_mul p a b

-- =====================================================================
-- §4. ПРОСТЫЕ СТЕПЕНИ: СУММА ПО ДЕЛИТЕЛЯМ q^k ИЗ G4-КИРПИЧА k3p_power
-- =====================================================================

/-- Из ЗАКРЫТОГО кирпича G4 (`K3pPower.local_power_goal_K3p_proved`, доказан
через KD-классификацию k3p_kd и QR-мосты k3p_qr; ОСОБЫЕ СЛУЧАИ q = 2 и q = 3 —
из KD: двойной корень 1 у ветви 2 (PramTwoKD) и «слой тройки» у 3
(PramThreeKD, двойной корень 0)) — форма суммы по делителям:
делители q^k суть q⁰..q^k (`Nat.sum_divisors_prime_pow`), и
χ(q^i) = χ(q)^i (`chi3pC_pow`). Форма ПАРАМЕТРИЧЕСКАЯ по гипотезе hpow — это
позволяет §6/§7 закрыть `coeff_identity_reduction_goal_K3p` без p ≠ 3;
аналог `primePow_identity_param`. -/
lemma primePow_identity_K3p {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
    (hpow : local_power_goal_K3p p) (q : ℕ) (hq : q.Prime) (k : ℕ) :
    zetaCoeff (K3P p) (q ^ k) = ∑ d ∈ (q ^ k).divisors, chi3pC p d := by
  rw [hpow q hq k]
  rw [Nat.sum_divisors_prime_pow hq]
  refine Finset.sum_congr rfl (fun i _hi => ?_)
  exact (chi3pC_pow p q i).symm

-- =====================================================================
-- §5. КИРПИЧ hmul В ЧИСТОЙ ФОРМЕ (инстанцирование def-цели k3p_power)
-- =====================================================================

/-- Мультипликативность aK3p по взаимно простым — чистая форма def-цели
`K3pPower.aK_mul_goal_K3p` (ЗАКРЫТА в k3p_power как
`aK_mul_goal_K3p_proved`; случаи нулей учтены там же: Coprime 0 n ⟹ n = 1). -/
lemma aK_mul_K3p {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] {m n : ℕ}
    (hcop : Nat.Coprime m n) :
    aK (K3P p) (m * n) = aK (K3P p) m * aK (K3P p) n :=
  aK_mul_goal_K3p_proved (p := p) m n hcop

-- =====================================================================
-- §6. СБОРКА: ∀ n ≠ 0: zetaCoeff (K3P p) n = Σ_{d | n} χ_{−12p}(d)
--     (дословный перенос §3 param_identity: n = q^e·m, hmul + §4 + IH)
-- =====================================================================
--
-- индукция по n: n = q^e·m, где q | n — простое, e = n.factorization q,
-- m = n / q^e (q^e | n по `Prime.pow_dvd_iff_le_factorization`,
-- gcd(q^e, m) = 1 по `factorization_mul`+`coprime_iff_not_dvd`,
-- m < n по `Nat.div_lt_self`); левая часть: hmul + §4; правая:
-- `divisorSumChi3p_mul` + §4. Текст индукции НЕ зависит от характера —
-- заменены только chiNat ↦ chi3pC и гипотезы hpow/hmul (параметры).

/-- Индукционный шаг сборки — приватная ПАРАМЕТРИЧЕСКАЯ версия
`coeffIdentity_ind_param` с χ_{−12p} = chi3pC (кирпичи hpow/hmul — гипотезы,
поэтому утверждение не требует p ≠ 3). -/
private theorem coeffIdentity_ind_K3p {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
    (hpow : local_power_goal_K3p p) (hmul : aK_mul_goal_K3p p) :
    ∀ n : ℕ, n ≠ 0 →
      zetaCoeff (K3P p) n = ∑ d ∈ n.divisors, chi3pC p d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · -- n = 1: a_1 = 1 = Σ_{d | 1} χ(d)
        subst n
        rw [zetaCoeff_one (K := (K3P p))]
        exact (divisorSumChi3p_one p).symm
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
          zetaCoeff (K3P p) n = ((aK (K3P p) (m * q ^ e) : ℕ) : ℂ) := by
            unfold zetaCoeff
            rw [← hnm]
          _ = ((aK (K3P p) m * aK (K3P p) (q ^ e) : ℕ) : ℂ) := by
            rw [hmul m (q ^ e) hcop.symm]
          _ = ((aK (K3P p) m : ℂ) * (aK (K3P p) (q ^ e) : ℂ)) := by
            push_cast
            ring
          _ = zetaCoeff (K3P p) m * zetaCoeff (K3P p) (q ^ e) := by
            simp [zetaCoeff]
          _ = (∑ d ∈ m.divisors, chi3pC p d) * (∑ d ∈ (q ^ e).divisors, chi3pC p d) := by
            rw [ih m hmlt hm0]
            rw [primePow_identity_K3p (p := p) hpow q hq e]
          _ = ∑ d ∈ (m * q ^ e).divisors, chi3pC p d := by
            exact (divisorSumChi3p_mul (p := p) hcop.symm).symm
          _ = ∑ d ∈ n.divisors, chi3pC p d := by
            rw [hnm]

-- =====================================================================
-- §7. ГЛАВНАЯ ТЕОРЕМА И ЗАКРЫТИЕ DEF-ЦЕЛЕЙ k3p_power
-- =====================================================================

/-- ГЛАВНАЯ ТЕОРЕМА: coefficient identity для K3p = ℚ(√−3p) для ЛЮБОГО
простого p ≡ 3 (mod 4), p ≠ 3:  ∀ n ≠ 0:  a_n(K3p) = Σ_{d | n} χ_{−12p}(d),
χ_{−12p}(d) = χ₄(d)·(d/3)·(d/p). Оба кирпича закрыты ранее и ИСПОЛЬЗОВАНЫ:
G4 — `K3pPower.local_power_goal_K3p_proved` (через §4; требует p ≠ 3; особые
случаи q = 2 (корень 1) и q = 3 («слой тройки») взяты из KD k3p_kd),
hmul — `K3pPower.aK_mul_goal_K3p_proved` (через `aK_mul_K3p`, §5; безусловно).
Гипотеза p ≠ 3 существенна: при p = 3 тождество ЛОЖНО (см. шапку файла). -/
theorem coeff_identity_K3p_proved (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) :
    ∀ n : ℕ, n ≠ 0 →
      zetaCoeff (K3P p) n = ∑ d ∈ n.divisors, (chi3p p (d : ℤ) : ℂ) :=
  coeffIdentity_ind_K3p (p := p)
    (local_power_goal_K3p_proved (p := p) hp3')
    (aK_mul_goal_K3p_proved (p := p))

/-- ИТОГОВАЯ def-ЦЕЛЬ k3p_power `coeff_identity_goal_K3p` — ЗАКРЫТА
(при p ≠ 3 — области применимости кирпича G4). -/
theorem coeff_identity_goal_K3p_proved {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
    (hp3' : p ≠ 3) :
    coeff_identity_goal_K3p p :=
  coeff_identity_K3p_proved p hp3'

/-- ОСТАТОЧНАЯ ЦЕЛЬ k3p_power `coeff_identity_reduction_goal_K3p` — ЗАКРЫТА
БЕЗУСЛОВНО: сборка §6 параметрична по кирпичам hpow/hmul, поэтому импликация
«G4 ∧ hmul ⟹ coefficient identity» доказана дословно (без p ≠ 3). -/
theorem coeff_identity_reduction_goal_K3p_proved {p : ℕ} [Fact p.Prime]
    [Fact (p % 4 = 3)] :
    coeff_identity_reduction_goal_K3p p :=
  fun hpow hmul => coeffIdentity_ind_K3p hpow hmul

-- =====================================================================
-- §7b. ЗАГОТОВКИ §5 k3p_basis_close: МУЛЬТИПЛИКАТИВНОСТЬ И ПЕРИОД mod 12p
-- =====================================================================

section BasisCloseGoals

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ЦЕЛЬ k3p_identity №1 из k3p_basis_close — ЗАКРЫТА: χ_{−12p} полностью
мультипликативен (это ровно `chi3p_mul`). -/
lemma identity_chi_mul_goal_proved :
    K3pBasisClose.identity_chi_mul_goal (p := p) :=
  chi3p_mul p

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

/-- ЦЕЛЬ k3p_identity №2 из k3p_basis_close — ЗАКРЫТА: χ_{−12p} периодичен
по модулю 12p: χ(a + 12p) = χ(a). Все три множителя: χ₄ (12p кратно 4),
(·/3) (12p кратно 3), (·/p) (12p кратно p). Период 12p — вдвое короче
k6p-периода 24p (нет множителя χ₈, требующего кратности 8). -/
lemma identity_chi_period_goal_proved :
    K3pBasisClose.identity_chi_period_goal (p := p) := by
  intro a
  unfold chi3p
  have h4 : ((a + ((12 * p : ℕ) : ℤ) : ℤ) : ZMod 4) = (a : ZMod 4) :=
    intCast_add_of_dvd a ((12 * p : ℕ) : ℤ) (by
      refine ⟨3 * (p : ℤ), ?_⟩
      push_cast
      ring)
  have hl3 : legendreSym 3 (a + ((12 * p : ℕ) : ℤ)) = legendreSym 3 a :=
    legendreSym_add_of_dvd a ((12 * p : ℕ) : ℤ) (by
      refine ⟨4 * (p : ℤ), ?_⟩
      push_cast
      ring)
  have hlp : legendreSym p (a + ((12 * p : ℕ) : ℤ)) = legendreSym p a :=
    legendreSym_add_of_dvd a ((12 * p : ℕ) : ℤ) (by
      refine ⟨12, ?_⟩
      push_cast
      ring)
  rw [h4, hl3, hlp]

/-- ПАКЕТ `K3pBasisClose.next_file_goals` (§5 k3p_basis_close) — ЗАКРЫТ
ЦЕЛИКОМ: мультипликативность + периодичность χ_{−12p}. -/
theorem next_file_goals_proved :
    K3pBasisClose.next_file_goals (p := p) :=
  ⟨identity_chi_mul_goal_proved, identity_chi_period_goal_proved⟩

end BasisCloseGoals

-- =====================================================================
-- §7c. КАЛИБР: χ_{−12p} = χ_{−24p}·χ₈ (согласование K3p- и K6p-характеров)
-- =====================================================================

/-- КАЛИБР конвейера (Lean-версия численной сверки `k3p_reassess.md` §3 блок 6;
`k3p_ground` шапка: «χ_{−12p} = χ_{−24p}·χ₈, НЕ χ₄»):
χ_{−12p}(a) = χ_{−24p}(a)·χ₈(a) для ВСЕХ a : ℤ.
Раскрытие: χ₄·(·/3)·(·/p) = χ₄·χ₈·(·/3)·(·/p)·χ₈ — на нечётных a множитель
χ₈² = 1 (χ₈(a) = ±1), на чётных обе стороны зануляются χ₄ (а также χ₈(a) = 0).
Следствие: L-слои/ζ-тождества K3p (модуль 12p) и K6p (модуль 24p) согласованы
на одном и том же характере χ_{−12p}. -/
lemma chi3p_eq_chi6p_mul_chi8 (p : ℕ) [Fact p.Prime] (a : ℤ) :
    chi3p p a = K6pGround.chi6p p a * ZMod.χ₈ (a : ZMod 8) := by
  have hmain : K6pGround.chi6p p a = chi3p p a * ZMod.χ₈ (a : ZMod 8) := by
    unfold chi3p K6pGround.chi6p
    ring
  rw [hmain]
  by_cases h4 : ZMod.χ₄ (a : ZMod 4) = 0
  · -- чётное a: χ₄ = 0 зануляет обе стороны
    unfold chi3p
    rw [h4]
    ring
  · -- нечётное a: χ₈(a) = ±1, значит χ₈(a)·χ₈(a) = 1
    have hne : ¬ (a % 2 = 0) := by
      intro h2
      apply h4
      rw [ZMod.χ₄_int_eq_if_mod_four, h2]
      simp
    have h8 : ZMod.χ₈ (a : ZMod 8) = 1 ∨ ZMod.χ₈ (a : ZMod 8) = -1 := by
      rw [ZMod.χ₈_int_eq_if_mod_eight]
      by_cases h : a % 8 = 1 ∨ a % 8 = 7
      · left
        simp [hne, h]
      · right
        simp [hne, h]
    rcases h8 with h8 | h8 <;> rw [h8] <;> ring

-- =====================================================================
-- §8. ЧИСЛЕННЫЕ ВИТРИНЫ p = 7 (тождество для n = 1..20), ОСОБЫЕ СЛУЧАИ 2/3,
--     χ-ВИТРИНЫ, ПЕРИОД, КАЛИБР, p = 11/19
-- =====================================================================
--
-- Таблица aK = zetaCoeff (K3P 7) n, n = 1..20 (независимый перебор идеалов
-- 𝓞 = ℤ[ω], ω² = −21 в HNF-базисе: решётки индекса n, замкнутые по умножению
-- на ω (M(x,y) = (−21y, x)); `k3p_power_report.md` §3, совпала с правыми
-- частями Σ_{d|n} χ_{−84}(d)):
--   1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 2, 1, 0, 1, 2, 1, 2, 1, 2, 2
-- (aK(5) = 2 — 5 расщепляется, x = 2: 4+21 = 25; aK(13) = 0 — инерция,
-- aK(17) = 2; aK(2) = aK(3) = aK(4) = aK(7) = 1 — разветвления; ОСОБЫЕ
-- СЛУЧАИ 2 и 3 — из KD: 𝔭₂ = (2, ω−1) с двойным корнем 1, 𝔭₃ = (3, ω));
-- правые части Σ_{d|n} χ_{−12p}(d) посчитаны в ядре Lean (`decide`), левые
-- даёт ГЛАВНАЯ ТЕОРЕМА §7.

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (11 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩

/-- ℤ-сумма по делителям → ℂ-сумма (через `map_sum` кольцевого гомоморфизма),
для любого простого p (в k3p — с трёхмножительным chi3p). -/
private lemma cast_divisorSum (p : ℕ) [Fact p.Prime] (n m : ℕ)
    (h : (∑ d ∈ n.divisors, chi3p p (d : ℤ)) = (m : ℤ)) :
    (∑ d ∈ n.divisors, (chi3p p (d : ℤ) : ℂ)) = (m : ℂ) := by
  have hmap : (Int.castRingHom ℂ) (∑ d ∈ n.divisors, chi3p p (d : ℤ)) =
      ∑ d ∈ n.divisors, (chi3p p (d : ℤ) : ℂ) :=
    map_sum (Int.castRingHom ℂ) (fun d : ℕ => chi3p p (d : ℤ)) n.divisors
  rw [← hmap, h]
  simp

-- Сверка «левая часть = таблица» для n = 1..20: правые части каждой строки
-- посчитаны ядром Lean (`decide`), левые даёт ГЛАВНАЯ ТЕОРЕМА §7.

example : zetaCoeff (K3P 7) 1 = (1 : ℂ) := by
  rw [coeff_identity_K3p_proved 7 (by norm_num) 1 (by norm_num)]
  simpa using cast_divisorSum 7 1 1 (by decide)

example : zetaCoeff (K3P 7) 2 = (1 : ℂ) := by
  rw [coeff_identity_K3p_proved 7 (by norm_num) 2 (by norm_num)]
  simpa using cast_divisorSum 7 2 1 (by decide)

example : zetaCoeff (K3P 7) 3 = (1 : ℂ) := by
  rw [coeff_identity_K3p_proved 7 (by norm_num) 3 (by norm_num)]
  simpa using cast_divisorSum 7 3 1 (by decide)

example : zetaCoeff (K3P 7) 4 = (1 : ℂ) := by
  rw [coeff_identity_K3p_proved 7 (by norm_num) 4 (by norm_num)]
  simpa using cast_divisorSum 7 4 1 (by decide)

example : zetaCoeff (K3P 7) 5 = (2 : ℂ) := by
  rw [coeff_identity_K3p_proved 7 (by norm_num) 5 (by norm_num)]
  simpa using cast_divisorSum 7 5 2 (by decide)

example : zetaCoeff (K3P 7) 6 = (1 : ℂ) := by
  rw [coeff_identity_K3p_proved 7 (by norm_num) 6 (by norm_num)]
  simpa using cast_divisorSum 7 6 1 (by decide)

example : zetaCoeff (K3P 7) 7 = (1 : ℂ) := by
  rw [coeff_identity_K3p_proved 7 (by norm_num) 7 (by norm_num)]
  simpa using cast_divisorSum 7 7 1 (by decide)

example : zetaCoeff (K3P 7) 8 = (1 : ℂ) := by
  rw [coeff_identity_K3p_proved 7 (by norm_num) 8 (by norm_num)]
  simpa using cast_divisorSum 7 8 1 (by decide)

example : zetaCoeff (K3P 7) 9 = (1 : ℂ) := by
  rw [coeff_identity_K3p_proved 7 (by norm_num) 9 (by norm_num)]
  simpa using cast_divisorSum 7 9 1 (by decide)

example : zetaCoeff (K3P 7) 10 = (2 : ℂ) := by
  rw [coeff_identity_K3p_proved 7 (by norm_num) 10 (by norm_num)]
  simpa using cast_divisorSum 7 10 2 (by decide)

example : zetaCoeff (K3P 7) 11 = (2 : ℂ) := by
  rw [coeff_identity_K3p_proved 7 (by norm_num) 11 (by norm_num)]
  simpa using cast_divisorSum 7 11 2 (by decide)

example : zetaCoeff (K3P 7) 12 = (1 : ℂ) := by
  rw [coeff_identity_K3p_proved 7 (by norm_num) 12 (by norm_num)]
  simpa using cast_divisorSum 7 12 1 (by decide)

example : zetaCoeff (K3P 7) 13 = (0 : ℂ) := by
  rw [coeff_identity_K3p_proved 7 (by norm_num) 13 (by norm_num)]
  simpa using cast_divisorSum 7 13 0 (by decide)

example : zetaCoeff (K3P 7) 14 = (1 : ℂ) := by
  rw [coeff_identity_K3p_proved 7 (by norm_num) 14 (by norm_num)]
  simpa using cast_divisorSum 7 14 1 (by decide)

example : zetaCoeff (K3P 7) 15 = (2 : ℂ) := by
  rw [coeff_identity_K3p_proved 7 (by norm_num) 15 (by norm_num)]
  simpa using cast_divisorSum 7 15 2 (by decide)

example : zetaCoeff (K3P 7) 16 = (1 : ℂ) := by
  rw [coeff_identity_K3p_proved 7 (by norm_num) 16 (by norm_num)]
  simpa using cast_divisorSum 7 16 1 (by decide)

example : zetaCoeff (K3P 7) 17 = (2 : ℂ) := by
  rw [coeff_identity_K3p_proved 7 (by norm_num) 17 (by norm_num)]
  simpa using cast_divisorSum 7 17 2 (by decide)

example : zetaCoeff (K3P 7) 18 = (1 : ℂ) := by
  rw [coeff_identity_K3p_proved 7 (by norm_num) 18 (by norm_num)]
  simpa using cast_divisorSum 7 18 1 (by decide)

example : zetaCoeff (K3P 7) 19 = (2 : ℂ) := by
  rw [coeff_identity_K3p_proved 7 (by norm_num) 19 (by norm_num)]
  simpa using cast_divisorSum 7 19 2 (by decide)

example : zetaCoeff (K3P 7) 20 = (2 : ℂ) := by
  rw [coeff_identity_K3p_proved 7 (by norm_num) 20 (by norm_num)]
  simpa using cast_divisorSum 7 20 2 (by decide)

-- ---------------------------------------------------------------------
-- ОСОБЫЕ СЛУЧАИ 2 И 3 (СВЕРКА С KD k3p_kd; использованы через кирпич G4 §4)
--   q = 2: двойной корень x = 1 (f3 ≡ X²+1 ≡ (X−1)² mod 2, НОВАЯ ветвь vs k6p),
--          𝔭₂ = PramTwoKD = (2, ω−1), N = 2, aK(2^k) = 1, χ_{−84}(2) = 0;
--   q = 3: «слой тройки» (f3 ≡ X² mod 3, двойной корень 0), 𝔭₃ = (3, ω),
--          N = 3, aK(3^k) = 1, χ_{−84}(3) = 0.
-- ---------------------------------------------------------------------

/-- ОСОБЫЙ СЛУЧАЙ 2 (KD): aK(2) = 1 — 𝔭₂ = (2, ω−1) с двойным корнем 1
(χ(2) = 0, ветвь разветвления; НОВАЯ vs k6p). Из ГЛАВНОЙ ТЕОРЕМЫ §7. -/
example : aK (K3P 7) 2 = 1 := by
  have h : zetaCoeff (K3P 7) 2 = (1 : ℂ) := by
    rw [coeff_identity_K3p_proved 7 (by norm_num) 2 (by norm_num)]
    simpa using cast_divisorSum 7 2 1 (by decide)
  unfold zetaCoeff at h
  exact_mod_cast h

/-- ОСОБЫЙ СЛУЧАЙ 3 (KD): aK(3) = 1 — 𝔭₃ = (3, ω), «слой тройки»
(f3 ≡ X² mod 3, двойной корень 0; χ(3) = 0). -/
example : aK (K3P 7) 3 = 1 := by
  have h : zetaCoeff (K3P 7) 3 = (1 : ℂ) := by
    rw [coeff_identity_K3p_proved 7 (by norm_num) 3 (by norm_num)]
    simpa using cast_divisorSum 7 3 1 (by decide)
  unfold zetaCoeff at h
  exact_mod_cast h

/-- ДВОЙНАЯ СВЕРКА: aK(4) = 1 (2²: единственный идеал 𝔭₂²). -/
example : aK (K3P 7) 4 = 1 := by
  have h : zetaCoeff (K3P 7) 4 = (1 : ℂ) := by
    rw [coeff_identity_K3p_proved 7 (by norm_num) 4 (by norm_num)]
    simpa using cast_divisorSum 7 4 1 (by decide)
  unfold zetaCoeff at h
  exact_mod_cast h

/-- ДВОЙНАЯ СВЕРКА: aK(5) = 2 (5 расщепляется, χ(5) = +1; x = 2 — корень
X²+21 ≡ X²+1 mod 5: 4+21 = 25) — как в k3p_power §6. -/
example : aK (K3P 7) 5 = 2 := by
  have h : zetaCoeff (K3P 7) 5 = (2 : ℂ) := by
    rw [coeff_identity_K3p_proved 7 (by norm_num) 5 (by norm_num)]
    simpa using cast_divisorSum 7 5 2 (by decide)
  unfold zetaCoeff at h
  exact_mod_cast h

/-- ДВОЙНАЯ СВЕРКА: aK(7) = 1 (p = 7 разветвлено, 𝔭₇ = (7, ω), χ(7) = 0). -/
example : aK (K3P 7) 7 = 1 := by
  have h : zetaCoeff (K3P 7) 7 = (1 : ℂ) := by
    rw [coeff_identity_K3p_proved 7 (by norm_num) 7 (by norm_num)]
    simpa using cast_divisorSum 7 7 1 (by decide)
  unfold zetaCoeff at h
  exact_mod_cast h

/-- ДВОЙНАЯ СВЕРКА: aK(13) = 0 (13 инертно, χ(13) = −1). -/
example : aK (K3P 7) 13 = 0 := by
  have h : zetaCoeff (K3P 7) 13 = (0 : ℂ) := by
    rw [coeff_identity_K3p_proved 7 (by norm_num) 13 (by norm_num)]
    simpa using cast_divisorSum 7 13 0 (by decide)
  unfold zetaCoeff at h
  exact_mod_cast h

/-- ДВОЙНАЯ СВЕРКА: aK(17) = 2 (17 расщепляется; 17 ≡ 1 (mod 4), ≡ 1 (mod 8)). -/
example : aK (K3P 7) 17 = 2 := by
  have h : zetaCoeff (K3P 7) 17 = (2 : ℂ) := by
    rw [coeff_identity_K3p_proved 7 (by norm_num) 17 (by norm_num)]
    simpa using cast_divisorSum 7 17 2 (by decide)
  unfold zetaCoeff at h
  exact_mod_cast h

/-- ДВОЙНАЯ СВЕРКА: aK(26) = aK(2)·aK(13) = 1·0 = 0 (мультипликативность
2·13: 2 — разветвление, 13 — инерция). -/
example : aK (K3P 7) 26 = 0 := by
  have h : zetaCoeff (K3P 7) 26 = (0 : ℂ) := by
    rw [coeff_identity_K3p_proved 7 (by norm_num) 26 (by norm_num)]
    simpa using cast_divisorSum 7 26 0 (by decide)
  unfold zetaCoeff at h
  exact_mod_cast h

-- ---------------------------------------------------------------------
-- χ-ВИТРИНЫ (значения и структурные свойства; особые случаи 2/3 — из k3p_qr)
-- ---------------------------------------------------------------------

/-- Витрина p = 7 (ОСОБЫЙ СЛУЧАЙ 2): χ_{−84}(2) = χ₄(2)·… = 0 — разветвление 2
(корень 1! — НОВАЯ ветвь vs k6p). -/
example : chi3p 7 (2 : ℤ) = 0 := K3pQR.chi3p_two (p := 7)

/-- Витрина p = 7 (ОСОБЫЙ СЛУЧАЙ 3): χ_{−84}(3) = …·(3/3)·… = 0 — разветвление 3. -/
example : chi3p 7 (3 : ℤ) = 0 := K3pQR.chi3p_three (p := 7)

/-- Витрина p = 7: χ_{−84}(7) = …·(7/7) = 0 — разветвление p. -/
example : chi3p 7 (7 : ℤ) = 0 := K3pQR.chi3p_self (p := 7)

/-- Витрина p = 7: χ_{−84}(5) = (+1)(−1)(−1) = 1 — расщепление. -/
example : chi3p 7 (5 : ℤ) = 1 := by norm_num [chi3p]

/-- Витрина p = 7: χ_{−84}(13) = (+1)(+1)(−1) = −1 — инерция. -/
example : chi3p 7 (13 : ℤ) = -1 := by norm_num [chi3p]

/-- Витрина мультипликативности χ_{−12p}: χ(3·5) = χ(3)·χ(5). -/
example : chi3p 7 ((3 : ℤ) * 5) = chi3p 7 3 * chi3p 7 5 := chi3p_mul 7 3 5

/-- Витрина степени: χ(5²) = χ(5)² = 1. -/
example : chi3p 7 ((5 : ℤ) ^ 2) = (chi3p 7 5) ^ 2 := chi3p_pow 7 5 2

/-- Витрина ℂ-версии: chi3pC 7 25 = chi3pC 7 (5²) = 1. -/
example : chi3pC 7 25 = (1 : ℂ) := by
  rw [show (25 : ℕ) = 5 ^ 2 by norm_num, chi3pC_pow]
  norm_num [chi3pC, chi3p]

/-- Витрина ℂ-мультипликативности: chi3pC 7 6 = chi3pC 7 2 · chi3pC 7 3 (= 0). -/
example : chi3pC 7 6 = chi3pC 7 2 * chi3pC 7 3 := chi3pC_mul 7 2 3

-- ---------------------------------------------------------------------
-- ВИТРИНЫ §7b: ЗАГОТОВКИ k3p_basis_close (период mod 12p)
-- ---------------------------------------------------------------------

/-- Витрина периода (заготовка №2 закрыта): χ_{−84}(13 + 84) = χ_{−84}(13) = −1. -/
example : chi3p 7 (13 + ((12 * 7 : ℕ) : ℤ)) = -1 := by
  rw [identity_chi_period_goal_proved (p := 7) 13]
  norm_num [chi3p]

/-- Витрина закрытой цели №1: χ_{−12p} полностью мультипликативен (p = 7). -/
example : K3pBasisClose.identity_chi_mul_goal (p := 7) :=
  identity_chi_mul_goal_proved (p := 7)

/-- Витрина закрытой цели №2: χ_{−12p} периодичен mod 12p (p = 7). -/
example : K3pBasisClose.identity_chi_period_goal (p := 7) :=
  identity_chi_period_goal_proved (p := 7)

/-- Витрина: ВЕСЬ пакет `next_file_goals` (§5 k3p_basis_close) закрыт при p = 7. -/
example : K3pBasisClose.next_file_goals (p := 7) :=
  next_file_goals_proved (p := 7)

-- ---------------------------------------------------------------------
-- ВИТРИНЫ §7c: КАЛИБР χ_{−12p} = χ_{−24p}·χ₈
-- ---------------------------------------------------------------------

/-- Витрина калибра p = 7, a = 5: χ_{−84}(5) = χ_{−168}(5)·χ₈(5) = (−1)·(−1) = 1. -/
example : chi3p 7 (5 : ℤ) = K6pGround.chi6p 7 (5 : ℤ) * ZMod.χ₈ (5 : ZMod 8) :=
  chi3p_eq_chi6p_mul_chi8 7 5

/-- Витрина калибра p = 11, a = 7: χ_{−132}(7) = χ_{−264}(7)·χ₈(7) = 1·(−1) = −1. -/
example : chi3p 11 (7 : ℤ) = K6pGround.chi6p 11 (7 : ℤ) * ZMod.χ₈ (7 : ZMod 8) :=
  chi3p_eq_chi6p_mul_chi8 11 7

/-- Витрина калибра на чётном a (обе стороны зануляются χ₄): p = 7, a = 2. -/
example : chi3p 7 (2 : ℤ) = K6pGround.chi6p 7 (2 : ℤ) * ZMod.χ₈ (2 : ZMod 8) :=
  chi3p_eq_chi6p_mul_chi8 7 2

-- ---------------------------------------------------------------------
-- ВИТРИНЫ p = 11, 19 (тождество на отдельных n; особые случаи 3/5)
-- ---------------------------------------------------------------------

/-- Витрина p = 11: zetaCoeff (5) = Σ_{d|5} χ_{−132}(d) = 1 + χ(5) = 0
(5 инертно: X²+33 ≡ X²+3 mod 5 — 2, 3 не квадраты mod 5). -/
example : zetaCoeff (K3P 11) 5 = (0 : ℂ) := by
  rw [coeff_identity_K3p_proved 11 (by norm_num) 5 (by norm_num)]
  simpa using cast_divisorSum 11 5 0 (by decide)

/-- Витрина p = 11: zetaCoeff (7) = 1 + χ_{−132}(7) = 2 (расщепление, x = 3:
9+33 = 42 = 6·7). -/
example : zetaCoeff (K3P 11) 7 = (2 : ℂ) := by
  rw [coeff_identity_K3p_proved 11 (by norm_num) 7 (by norm_num)]
  simpa using cast_divisorSum 11 7 2 (by decide)

/-- Витрина p = 11: zetaCoeff (3) = 1 (разветвление 3, χ_{−132}(3) = 0). -/
example : zetaCoeff (K3P 11) 3 = (1 : ℂ) := by
  rw [coeff_identity_K3p_proved 11 (by norm_num) 3 (by norm_num)]
  simpa using cast_divisorSum 11 3 1 (by decide)

/-- Витрина p = 19: zetaCoeff (11) = 1 + χ_{−228}(11) = 2 (расщепление, x = 3:
9+57 = 66 = 6·11). -/
example : zetaCoeff (K3P 19) 11 = (2 : ℂ) := by
  rw [coeff_identity_K3p_proved 19 (by norm_num) 11 (by norm_num)]
  simpa using cast_divisorSum 19 11 2 (by decide)

-- ---------------------------------------------------------------------
-- Коллизия-контроль: 12p кратно 4, 3, p (вход периодичности §7b; в k6p
-- требовалась ещё кратность 8 — χ₈)
-- ---------------------------------------------------------------------

example : ((12 * 7 : ℕ)) % 4 = 0 := by norm_num
example : ((12 * 7 : ℕ)) % 3 = 0 := by norm_num
example : ((12 * 7 : ℕ)) % 7 = 0 := by norm_num

end Showcases

end K3pIdentity
