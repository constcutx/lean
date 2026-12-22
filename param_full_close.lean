import param_final
import param_power
import param_kd
import param_basis_close
import param_identity
import param_qr

/-!
# param_full_close.lean — 🏆 ФИНАЛЬНОЕ ЗАМЫКАНИЕ: classNumber K_p = h₋(p) БЕЗУСЛОВНО
(namespace `ParamFullClose`; импорты: param_final + param_power + param_kd +
param_basis_close + param_identity + param_qr; mathlib @5aedf732; 0 sorry/axiom/admit/unsafe)

Для ПРОИЗВОЛЬНОГО простого p ≡ 3 (mod 4), p ≥ 7:
K_p = `ParamGround.KP p` = ℚ(ω_p) = ℚ(√−p) и

  🎯 classNumber (KP p) = hMinus p = −(XAltHminus.dirichletSum p)/p  (h₋(p)).

Закрываются кирпичи-гипотезы каркаса param_final.lean (СВОДКА там):
  (1) `ParamIdentity.local_power_goal p` (G4): локальные формулы простых
      степеней zetaCoeff (KP p) (q^k) = Σ_{i=0}^k χ_p(q)^i — инстанцирование
      `ParamPower.aK_pow_split/inert/ramified` данными `ParamKD` (PsplitA/B,
      PinertKD, PramifiedKD: нормы q/q²/p, единственность простых над (q),
      QR-дихотомия legendreSym = ±1 через `legendreSym.eq_one_or_neg_one` +
      мосты `ParamKD.split_root_iff_qr`/`inert_iff_qr`);
  (2) `ParamIdentity.aK_mul_goal p`: мультипликативность aK по взаимно
      простым — `ParamPower.PowerCoeff.aK_mul_of_coprime_general` (+ вырожденные
      m = 0/n = 0: из Coprime следует другой сомножитель = 1);
  (3) `ParamIdentity.identity_goal p` (G5): `ParamIdentity.coeff_identity_param`.
  (4) геометрия K_p (порты ed19_* witness-механики на параметр p):
      (а) torsionOrder = 2 при p ≥ 7: единицы 𝓞 K_p суть ±1 — норма единицы
          N(a+b·ω_p) = a²+ab+c_p·b² (матрица левого умножения в ℚ-базисе
          (1,ω_p) = `qB` — локализация ℤ-базиса `ParamBasisClose.obasis`),
          |N| = 1 ⟹ 4N = (2a+b)² + p·b² = 4 ⟹ b = 0, a = ±1 (p ≥ 7);
      (б) nrRealPlaces = 0 ((2ω_p−1)² = −p < 0 ⟹ нет ℝ-вложений),
          nrComplexPlaces = 1 (0 + 2·r₂ = finrank = 2);
      (в) regulator = 1 (rank = 0: один бесконечный место, карта пуста);
      (г) discr = −p (`ParamGround.discr_field_of_obasis` на `obasis`);
  (5) 🏆 `main_theorem`: hfac = `ParamFinal.zeta_factor_param` (из identity) +
      геометрия ⟹ `ParamFinal.hminus_eq_classNumber_param` ⟹ hminus_goal;
  (6) витрины p = 7, p = 11 (hminus_goal; для 7 дополнительно classNumber = 1).

Компиляция (cwd = ath/lean; olean-цепочка собрана: param_qr → param_ground →
param_kd → param_power → param_basis_close → param_identity → param_final):
  LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . param_full_close.lean
-/

set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

noncomputable section

open scoped BigOperators Polynomial NumberField
open Polynomial
open Complex
open ParamGround AnalyticFactor

namespace ParamFullClose

-- глобальные Fact-инстансы для витрин p = 7/11 (для элаборации утверждений):
instance pfc_fact7_mod4 : Fact (7 % 4 = 3) := ⟨by norm_num⟩
instance pfc_fact11_mod4 : Fact (11 % 4 = 3) := ⟨by norm_num⟩

-- =====================================================================
-- §0. МЕЛКИЕ ЛЕММЫ: χ_p(p) = 0, суммы нулей/±1, aK 1 = 1, cover-конверсии
-- =====================================================================

/-- χ_p(p) = 0 (p ≡ 0 mod p; квадратичный характер обнуляется на нуле). -/
lemma chiNat_self_zero (p : ℕ) [Fact p.Prime] : chiNat p p = 0 := by
  unfold chiNat
  rw [AnalyticL.chi_p_apply]
  rw [ZMod.natCast_self p]
  simp

/-- Σ_{i=0}^k 0^i = 1 (0⁰ = 1; остальные члены нулевые). -/
lemma sum_zero_pow_range (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (0 : ℂ) ^ i) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp [pow_succ]

/-- a_1(K) = 1 (из zetaCoeff_one: (aK K 1 : ℂ) = 1). -/
lemma aK_one_lemma (K : Type*) [Field K] [NumberField K] : aK K 1 = 1 := by
  have h := zetaCoeff_one (K := K)
  unfold zetaCoeff at h
  exact_mod_cast h

/-- cover-конверсия РАСЩЕПЛЕНИЯ: любой простой Q над (q) есть PsplitA или PsplitB
(из `ParamKD.primesOver_split_eq`; тип `OverQ`-элемент собирается из (Q, IsPrime, LiesOver)). -/
lemma cover_split_of_kd {p q : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] [Fact q.Prime]
    {x : ZMod q} (hx : x ^ 2 - x + (cP p : ZMod q) = 0) (Q : Ideal (𝓞 (KP p)))
    (hpr : Q.IsPrime) (hlie : Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ))) :
    Q = ((ParamKD.PsplitA (q := q) hx : ParamKD.OverQ p q) : Ideal (𝓞 (KP p))) ∨
      Q = ((ParamKD.PsplitB (q := q) hx : ParamKD.OverQ p q) : Ideal (𝓞 (KP p))) := by
  rcases ParamKD.primesOver_split_eq (q := q) hx (⟨Q, hpr, hlie⟩ : ParamKD.OverQ p q)
    with hA | hB
  · left
    exact congrArg (fun t : ParamKD.OverQ p q => (t : Ideal (𝓞 (KP p)))) hA
  · right
    exact congrArg (fun t : ParamKD.OverQ p q => (t : Ideal (𝓞 (KP p)))) hB

/-- cover-конверсия ИНЕРЦИИ: любой простой Q над (q) равен PinertKD. -/
lemma cover_inert_of_kd {p q : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)] [Fact q.Prime]
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (cP p : ZMod q) = 0) (Q : Ideal (𝓞 (KP p)))
    (hpr : Q.IsPrime) (hlie : Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ))) :
    Q = ((ParamKD.PinertKD (q := q) hnroot : ParamKD.OverQ p q) : Ideal (𝓞 (KP p))) := by
  have hQ' : (⟨Q, hpr, hlie⟩ : ParamKD.OverQ p q) = ParamKD.PinertKD (q := q) hnroot :=
    ParamKD.primesOver_inert_eq (q := q) hnroot (⟨Q, hpr, hlie⟩ : ParamKD.OverQ p q)
  exact congrArg (fun t : ParamKD.OverQ p q => (t : Ideal (𝓞 (KP p)))) hQ'

/-- cover-конверсия РАЗВЕТВЛЕНИЯ: любой простой Q над (p) равен PramifiedKD. -/
lemma cover_ramified_of_kd {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]
    (r : ZMod p) (hr : (X - C r) ^ 2 = ParamKD.fZmod p p) (Q : Ideal (𝓞 (KP p)))
    (hpr : Q.IsPrime) (hlie : Q.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))) :
    Q = ((ParamKD.PramifiedKD (p := p) r hr : ParamKD.OverQ p p) : Ideal (𝓞 (KP p))) := by
  have hQ' : (⟨Q, hpr, hlie⟩ : ParamKD.OverQ p p) = ParamKD.PramifiedKD (p := p) r hr :=
    ParamKD.primesOver_ram_eq (p := p) r hr (⟨Q, hpr, hlie⟩ : ParamKD.OverQ p p)
  exact congrArg (fun t : ParamKD.OverQ p p => (t : Ideal (𝓞 (KP p)))) hQ'

-- =====================================================================
-- §1. (ШАГ 1) ЛОКАЛЬНЫЕ ФОРМУЛЫ: zetaCoeff (KP p) (q^k) = Σ_{i=0}^k χ_p(q)^i
--      (разбор: q = p (разветвлён, χ = 0); χ(q) = 1 (расщепление, A ≠ B);
--       χ(q) = −1 (инерция)) — инстанцирование aK_pow_split/inert/ramified
-- =====================================================================

/-- ШАГ 1 ЗАКРЫТ: `ParamIdentity.local_power_goal p` (G4) для ЛЮБОГО
простого p ≡ 3 (mod 4) (гипотеза p ≥ 7 не нужна: только для единиц §4). -/
theorem local_power_goal_closed (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    ParamIdentity.local_power_goal p := by
  intro q hq k
  by_cases hpq : q = p
  · -- q = p: разветвление (χ_p(p) = 0): aK (p^k) = 1, сумма = 1
    subst q
    have hχ0 : chiNat p p = 0 := chiNat_self_zero p
    rcases ParamKD.double_root_mod_p (p := p) with ⟨r, hr⟩
    let P : Ideal (𝓞 (KP p)) :=
      ((ParamKD.PramifiedKD r hr : ParamKD.OverQ p p) : Ideal (𝓞 (KP p)))
    have hPnorm : Ideal.absNorm P = p := by
      simpa [P] using (ParamKD.PramifiedKD_norm (p := p) r hr)
    have hPcover : ∀ (Q : Ideal (𝓞 (KP p))), Q.IsPrime →
        Q.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) → Q = P := by
      intro Q hpr hlie
      simpa [P] using (cover_ramified_of_kd (p := p) r hr Q hpr hlie)
    have hz : zetaCoeff (KP p) (p ^ k) = (1 : ℂ) := by
      unfold zetaCoeff
      rw [ParamPower.aK_pow_ramified (p := p) k P hPnorm hPcover]
      norm_num
    calc
      zetaCoeff (KP p) (p ^ k) = (1 : ℂ) := hz
      _ = ∑ i ∈ Finset.range (k + 1), (chiNat p p) ^ i := by
        rw [hχ0]
        exact (sum_zero_pow_range k).symm
  · -- q ≠ p: дихотомия (q/p) = ±1 (Лежандр: значения ±1 для p ∤ q)
    have hpq' : p ≠ q := by
      intro h
      exact hpq h.symm
    haveI : Fact q.Prime := ⟨hq⟩
    have hzn : (q : ZMod p) ≠ 0 := by
      intro hz
      have hdn : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp hz
      have hpeq : q = p :=
        (Nat.Prime.dvd_iff_eq (p := q) (a := p) hq (Nat.Prime.ne_one (Fact.out : p.Prime))).mp hdn
      exact hpq hpeq
    rcases legendreSym.eq_one_or_neg_one (p := p) (a := (q : ℤ))
      (by exact_mod_cast hzn : ((q : ℤ) : ZMod p) ≠ 0) with hχ1 | hχm1
    · -- (q/p) = 1: расщепление: ровно два простых A ≠ B нормы q ⟹ aK (q^k) = k+1
      have hroot : ∃ x : ZMod q, x ^ 2 - x + (cP p : ZMod q) = 0 :=
        (ParamKD.split_root_iff_qr (p := p) (q := q) hpq').mpr hχ1
      rcases hroot with ⟨x, hx⟩
      have hχ1c : chiNat p q = (1 : ℂ) := by
        rw [chiNat_eq_legendreSym p q, hχ1]
        norm_num
      let A : Ideal (𝓞 (KP p)) :=
        ((ParamKD.PsplitA (q := q) hx : ParamKD.OverQ p q) : Ideal (𝓞 (KP p)))
      let B : Ideal (𝓞 (KP p)) :=
        ((ParamKD.PsplitB (q := q) hx : ParamKD.OverQ p q) : Ideal (𝓞 (KP p)))
      have hAnorm : Ideal.absNorm A = q := by
        simpa [A] using (ParamKD.PsplitA_norm (q := q) hx)
      have hBnorm : Ideal.absNorm B = q := by
        simpa [B] using (ParamKD.PsplitB_norm (q := q) hx)
      have hApr : A.IsPrime := by
        simpa [A] using (ParamKD.PsplitA (q := q) hx : ParamKD.OverQ p q).2.1
      have hBpr : B.IsPrime := by
        simpa [B] using (ParamKD.PsplitB (q := q) hx : ParamKD.OverQ p q).2.1
      have hAB : A ≠ B := by
        simpa [A, B] using (ParamKD.PsplitA_ne_PsplitB (q := q) hpq hx)
      have hcover : ∀ (Q : Ideal (𝓞 (KP p))), Q.IsPrime →
          Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = A ∨ Q = B := by
        intro Q hpr hlie
        rcases cover_split_of_kd (q := q) hx Q hpr hlie with hQA | hQB
        · left
          simpa [A] using hQA
        · right
          simpa [B] using hQB
      have ha : aK (KP p) (q ^ k) = k + 1 := by
        exact ParamPower.aK_pow_split (p := p) (q := q) hq k A B hAnorm hBnorm hAB hApr
          hBpr hcover
      calc
        zetaCoeff (KP p) (q ^ k) = ((k + 1 : ℕ) : ℂ) := by
          unfold zetaCoeff
          rw [ha]
        _ = ∑ i ∈ Finset.range (k + 1), (chiNat p q) ^ i := by
          rw [hχ1c]
          simp
    · -- (q/p) = −1: инерция: один простой P нормы q² ⟹ zetaCoeff = (1+(−1)^k)/2
      have hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (cP p : ZMod q) = 0 :=
        (ParamKD.inert_iff_qr (p := p) (q := q) hpq').mp hχm1
      have hχm1c : chiNat p q = (-1 : ℂ) := by
        rw [chiNat_eq_legendreSym p q, hχm1]
        norm_num
      let P : Ideal (𝓞 (KP p)) :=
        ((ParamKD.PinertKD (q := q) hnroot : ParamKD.OverQ p q) : Ideal (𝓞 (KP p)))
      have hPnorm : Ideal.absNorm P = q ^ 2 := by
        simpa [P] using (ParamKD.PinertKD_norm (q := q) hnroot)
      have hPcover : ∀ (Q : Ideal (𝓞 (KP p))), Q.IsPrime →
          Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P := by
        intro Q hpr hlie
        simpa [P] using (cover_inert_of_kd (q := q) hnroot Q hpr hlie)
      have hz : zetaCoeff (KP p) (q ^ k) = (1 + (-1 : ℂ) ^ k) / 2 :=
        ParamPower.zetaCoeff_pow_inert (p := p) hq P hPnorm hPcover k
      calc
        zetaCoeff (KP p) (q ^ k) = (1 + (-1 : ℂ) ^ k) / 2 := hz
        _ = ∑ i ∈ Finset.range (k + 1), (-1 : ℂ) ^ i := (sum_negOne_pow_range k).symm
        _ = ∑ i ∈ Finset.range (k + 1), (chiNat p q) ^ i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hχm1c]

-- =====================================================================
-- §2. (ШАГ 2) МУЛЬТИПЛИКАТИВНОСТЬ aK ПО ВЗАИМНО ПРОСТЫМ
-- =====================================================================

/-- ШАГ 2 ЗАКРЫТ: `ParamIdentity.aK_mul_goal p` (общий UFD-порт
`ParamPower.PowerCoeff.aK_mul_of_coprime_general`; вырожденные случаи m = 0
или n = 0: Coprime даёт второй сомножитель = 1 и aK 1 = 1). -/
theorem aK_mul_goal_closed (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    ParamIdentity.aK_mul_goal p := by
  intro m n hcop
  by_cases hm0 : m = 0
  · subst m
    have hn1 : n = 1 := (Nat.coprime_zero_left n).mp hcop
    subst n
    have ha1 : aK (KP p) 1 = 1 := aK_one_lemma (K := (KP p))
    simp [ha1]
  · by_cases hn0 : n = 0
    · subst n
      have hm1 : m = 1 := (Nat.coprime_zero_right m).mp hcop
      subst m
      have ha1 : aK (KP p) 1 = 1 := aK_one_lemma (K := (KP p))
      simp [ha1]
    · exact ParamPower.PowerCoeff.aK_mul_of_coprime_general (K := (KP p)) hm0 hn0 hcop

-- =====================================================================
-- §3. (ШАГ 3) IDENTITY (G5): zetaCoeff (KP p) n = Σ_{d | n} χ_p(d)
-- =====================================================================

/-- ШАГ 3 ЗАКРЫТ: `ParamIdentity.identity_goal p` из кирпичей 1–2
(каркас `ParamIdentity.coeff_identity_param`). -/
theorem identity_goal_closed (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    ParamIdentity.identity_goal p :=
  ParamIdentity.coeff_identity_param p (local_power_goal_closed p) (aK_mul_goal_closed p)

-- =====================================================================
-- §4. ГЕОМЕТРИЯ K_p: единицы = ±1 (p ≥ 7) ⟹ torsionOrder = 2; места
--      (r1 = 0, r2 = 1); regulator = 1; discr = −p (порты ed19-механики
--      witness_p19/analytic_ed7_11_19 на параметр p)
-- =====================================================================

section geometry

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ℚ-базис (1, ω_p) поля K_p (локализация ℤ-базиса 𝓞: `obasis`). -/
noncomputable def qB : Module.Basis (Fin 2) ℚ (KP p) :=
  (ParamBasisClose.obasis (p := p)).localizationLocalization ℚ (nonZeroDivisors ℤ) (KP p)

@[simp] lemma qB_zero : qB 0 = (1 : KP p) := by
  simpa [qB] using (ParamBasisClose.coe_obasis_zero (p := p))

@[simp] lemma qB_one : qB 1 = omegaP p := by
  simpa [qB] using (ParamBasisClose.coe_obasis_one (p := p))

/-- координаты в ℚ-базисе (1, ω): z = u·1 + v·ω ⟹ (u, v). -/
lemma qB_repr_coord {z : KP p} {u v : ℚ}
    (hz : z = u • (1 : KP p) + v • omegaP p) :
    qB.repr z 0 = u ∧ qB.repr z 1 = v := by
  let c : Fin 2 →₀ ℚ := Finsupp.single 0 u + Finsupp.single 1 v
  have hrepr : qB.repr z = c := by
    calc
      qB.repr z = qB.repr (u • (1 : KP p) + v • omegaP p) := by rw [hz]
      _ = u • qB.repr (1 : KP p) + v • qB.repr (omegaP p) := by
        rw [map_add]
        rw [map_smul]
        rw [map_smul]
      _ = u • Finsupp.single 0 (1 : ℚ) + v • Finsupp.single 1 (1 : ℚ) := by
        rw [show qB.repr (1 : KP p) = Finsupp.single 0 (1 : ℚ) by
          rw [← qB_zero]
          exact qB.repr_self 0]
        rw [show qB.repr (omegaP p) = Finsupp.single 1 (1 : ℚ) by
          rw [show omegaP p = qB 1 by exact (qB_one).symm]
          exact qB.repr_self 1]
      _ = c := by
        rw [Finsupp.smul_single, Finsupp.smul_single]
        simp [c, smul_eq_mul]
  constructor
  · rw [hrepr]
    simp [c]
  · rw [hrepr]
    simp [c]

/-- alg-форма координат = smul-форма. -/
lemma alg_coord_smul (a b : ℚ) :
    algebraMap ℚ (KP p) a + algebraMap ℚ (KP p) b * omegaP p =
      a • (1 : KP p) + b • omegaP p := by
  rw [Algebra.smul_def, Algebra.smul_def]
  simp

/-- ω² = ω − c_p (рациональная форма). -/
lemma omegaP_sq_map : omegaP p ^ 2 = omegaP p - algebraMap ℚ (KP p) (cP p : ℚ) := by
  calc
    omegaP p ^ 2 = omegaP p - (cP p : KP p) := ParamGround.omegaP_sq (p := p)
    _ = omegaP p - algebraMap ℚ (KP p) (cP p : ℚ) := by
      rw [← ParamGround.natCast_eq_ratCast (p := p) (cP p)]

/-- (u + v·ω)·ω = −c_p·v + (u+v)·ω (координатное умножение на ω). -/
lemma mul_omega_coord (u v : ℚ) :
    (algebraMap ℚ (KP p) u + algebraMap ℚ (KP p) v * omegaP p) * omegaP p =
      algebraMap ℚ (KP p) (-((cP p : ℚ) * v)) +
        algebraMap ℚ (KP p) (u + v) * omegaP p := by
  calc
    (algebraMap ℚ (KP p) u + algebraMap ℚ (KP p) v * omegaP p) * omegaP p
        = algebraMap ℚ (KP p) u * omegaP p + algebraMap ℚ (KP p) v * (omegaP p ^ 2) := by ring
    _ = algebraMap ℚ (KP p) u * omegaP p + algebraMap ℚ (KP p) v *
        (omegaP p - algebraMap ℚ (KP p) (cP p : ℚ)) := by
        rw [omegaP_sq_map]
    _ = algebraMap ℚ (KP p) (-((cP p : ℚ) * v)) +
        algebraMap ℚ (KP p) (u + v) * omegaP p := by
        rw [mul_sub]
        have hm : algebraMap ℚ (KP p) v * algebraMap ℚ (KP p) (cP p : ℚ) =
            algebraMap ℚ (KP p) ((cP p : ℚ) * v) := by
          rw [← map_mul]
          congr 1
          ring
        rw [hm]
        rw [map_neg, map_add]
        ring

/-- Норма единицы x = a + b·ω_p: N(x) = a² + a·b + c_p·b² (детерминант
матрицы левого умножения в ℚ-базисе (1, ω_p); порт ed19_norm_coord). -/
lemma unit_norm_quad {x : (𝓞 (KP p))ˣ} {a b : ℤ}
    (hab : (x : KP p) = algebraMap ℚ (KP p) (a : ℚ) + algebraMap ℚ (KP p) (b : ℚ) * omegaP p) :
    Algebra.norm ℚ (x : KP p) =
      (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (cP p : ℚ) * (b : ℚ) ^ 2 := by
  rw [Algebra.norm_eq_matrix_det qB]
  have hsmul : (x : KP p) = (a : ℚ) • (1 : KP p) + (b : ℚ) • omegaP p := by
    calc
      (x : KP p) = algebraMap ℚ (KP p) (a : ℚ) + algebraMap ℚ (KP p) (b : ℚ) * omegaP p := hab
      _ = (a : ℚ) • (1 : KP p) + (b : ℚ) • omegaP p := alg_coord_smul (a : ℚ) (b : ℚ)
  have hmul : (x : KP p) * omegaP p =
      algebraMap ℚ (KP p) (-((cP p : ℚ) * (b : ℚ))) +
        algebraMap ℚ (KP p) ((a : ℚ) + (b : ℚ)) * omegaP p := by
    rw [hab]
    exact mul_omega_coord (a : ℚ) (b : ℚ)
  have hrx : qB.repr (x : KP p) 0 = (a : ℚ) ∧ qB.repr (x : KP p) 1 = (b : ℚ) :=
    qB_repr_coord hsmul
  have hrm : qB.repr ((x : KP p) * omegaP p) 0 = -((cP p : ℚ) * (b : ℚ)) ∧
      qB.repr ((x : KP p) * omegaP p) 1 = (a : ℚ) + (b : ℚ) := by
    have hsm : (x : KP p) * omegaP p =
        (-((cP p : ℚ) * (b : ℚ))) • (1 : KP p) + ((a : ℚ) + (b : ℚ)) • omegaP p :=
      hmul.trans (alg_coord_smul (-((cP p : ℚ) * (b : ℚ))) ((a : ℚ) + (b : ℚ)))
    exact qB_repr_coord hsm
  have hM : Algebra.leftMulMatrix qB (x : KP p) =
      !![(a : ℚ), -((cP p : ℚ) * (b : ℚ)); (b : ℚ), (a : ℚ) + (b : ℚ)] := by
    ext i j <;> fin_cases i <;> fin_cases j
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hrx.1]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hrm.1]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hrx.2]
    · simp [Algebra.leftMulMatrix_eq_repr_mul, hrm.2]
  rw [hM]
  simp [Matrix.det_fin_two]
  ring

/-- КАЖДАЯ единица 𝓞 K_p (p ≥ 7) равна ±1: |N(x)| = 1 (единица),
N = a²+ab+c_p·b² ≥ 0 ⟹ N = 1; 4N = (2a+b)² + p·b² = 4 и p ≥ 7 ⟹ b = 0,
a² = 1 (порт ed19_unit_eq_one_or_neg_one; p = 3 исключён: hp7). -/
theorem unit_eq_one_or_neg_one (hp7 : 7 ≤ p) (x : (𝓞 (KP p))ˣ) : x = 1 ∨ x = -1 := by
  classical
  rcases ParamKD.integral_basis_internal (p := p) (x : 𝓞 (KP p)) with ⟨a, b, hab0⟩
  have hab : (x : KP p) = algebraMap ℚ (KP p) (a : ℚ) + algebraMap ℚ (KP p) (b : ℚ) * omegaP p := by
    have hc := congrArg (fun t : 𝓞 (KP p) => (t : KP p)) hab0
    simpa using hc
  have hN : Algebra.norm ℚ (x : KP p) =
      (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (cP p : ℚ) * (b : ℚ) ^ 2 :=
    unit_norm_quad hab
  have hnorm1 : |Algebra.norm ℚ (x : KP p)| = 1 := by
    simpa using (NumberField.Units.norm (K := KP p) x)
  have hc4 : (4 : ℚ) * (cP p : ℚ) = (p : ℚ) + 1 := by
    exact_mod_cast (ParamGround.c_mul4_eq (Fact.out : p % 4 = 3))
  have hquad : (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (cP p : ℚ) * (b : ℚ) ^ 2 = 1 := by
    have h4 : (4 : ℚ) * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (cP p : ℚ) * (b : ℚ) ^ 2) =
        (2 * (a : ℚ) + (b : ℚ)) ^ 2 + (p : ℚ) * (b : ℚ) ^ 2 := by
      nlinarith
    have hp0 : 0 ≤ (p : ℚ) := by exact_mod_cast (Nat.zero_le p)
    have hS : 0 ≤ (2 * (a : ℚ) + (b : ℚ)) ^ 2 + (p : ℚ) * (b : ℚ) ^ 2 := by
      nlinarith [sq_nonneg (2 * (a : ℚ) + (b : ℚ)), sq_nonneg (b : ℚ), hp0]
    have hnonneg : 0 ≤ (a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (cP p : ℚ) * (b : ℚ) ^ 2 := by
      have hq4 : 0 ≤ (4 : ℚ) * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (cP p : ℚ) * (b : ℚ) ^ 2) := by
        nlinarith [h4, hS]
      nlinarith [hq4, (by norm_num : (0 : ℚ) < 4)]
    rw [hN] at hnorm1
    rw [abs_of_nonneg hnonneg] at hnorm1
    exact hnorm1
  have hb : b = 0 := by
    have h4 : (2 * (a : ℚ) + (b : ℚ)) ^ 2 + (p : ℚ) * (b : ℚ) ^ 2 = 4 := by
      have h4' : (4 : ℚ) * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (cP p : ℚ) * (b : ℚ) ^ 2) =
          (2 * (a : ℚ) + (b : ℚ)) ^ 2 + (p : ℚ) * (b : ℚ) ^ 2 := by
        nlinarith
      calc
        (2 * (a : ℚ) + (b : ℚ)) ^ 2 + (p : ℚ) * (b : ℚ) ^ 2
            = 4 * ((a : ℚ) ^ 2 + (a : ℚ) * (b : ℚ) + (cP p : ℚ) * (b : ℚ) ^ 2) := h4'.symm
        _ = 4 := by
          rw [hquad]
          norm_num
    have hle : (p : ℚ) * (b : ℚ) ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg (2 * (a : ℚ) + (b : ℚ)), h4]
    by_contra hb0
    have hcases : (1 : ℤ) ≤ b ∨ b ≤ -1 := by omega
    rcases hcases with hbpos | hbneg
    · have hbq : (1 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hbpos
      have hsq : (1 : ℚ) ≤ (b : ℚ) ^ 2 := by
        nlinarith [sq_nonneg ((b : ℚ) - 1)]
      have hp7q : (7 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp7
      have hp0 : 0 ≤ (p : ℚ) := by exact_mod_cast (Nat.zero_le p)
      nlinarith
    · have hbq : (b : ℚ) ≤ -1 := by exact_mod_cast hbneg
      have hsq : (1 : ℚ) ≤ (b : ℚ) ^ 2 := by
        nlinarith [sq_nonneg ((b : ℚ) + 1)]
      have hp7q : (7 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp7
      have hp0 : 0 ≤ (p : ℚ) := by exact_mod_cast (Nat.zero_le p)
      nlinarith
  subst b
  have ha2 : (a : ℚ) ^ 2 = 1 := by
    simpa using hquad
  have ha : a = 1 ∨ a = -1 := by
    rcases (sq_eq_one_iff.mp ha2) with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  rcases ha with ha1 | ha2
  · left
    have hxK : (x : KP p) = 1 := by
      rw [ha1] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)
  · right
    have hxK : (x : KP p) = -1 := by
      rw [ha2] at hab
      simpa using hab
    exact Units.ext (Subtype.ext hxK)

/-- torsion-элементы K_p: только ±1 (следствие классификации единиц). -/
lemma torsion_eq_one_or_neg_one (hp7 : 7 ≤ p) (x : NumberField.Units.torsion (KP p)) :
    (x : (𝓞 (KP p))ˣ) = 1 ∨ (x : (𝓞 (KP p))ˣ) = -1 :=
  unit_eq_one_or_neg_one hp7 x.1

/-- torsionOrder K_p = 2 (p ≥ 7): torsion-подгруппа = {±1}
(структура как в mathlib `Units.torsionOrder_eq_two_of_odd_finrank`). -/
theorem torsionOrder_eq_two (hp7 : 7 ≤ p) :
    NumberField.Units.torsionOrder (KP p) = 2 := by
  classical
  letI : Fintype (NumberField.Units.torsion (KP p)) := Fintype.ofFinite _
  rw [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card]
  refine (Finset.card_eq_two.2
    ⟨1, ⟨-1, ?mem⟩, ?hne, Finset.ext (fun x ↦ ⟨fun _ ↦ ?memIn, fun _ ↦ Finset.mem_univ _⟩)⟩)
  · rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, by ext <;> norm_num⟩
  · simp [← Subtype.coe_ne_coe]
  · rw [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, ← Subtype.val_inj]
    exact torsion_eq_one_or_neg_one hp7 x

/-- гомоморфизм в ℝ сохраняет целые числа. -/
lemma ringHom_intCast_p (ρ : KP p →+* ℝ) (n : ℤ) : ρ (n : KP p) = (n : ℝ) := by
  simpa using congrArg (fun f : ℤ →+* ℝ => f n)
    (RingHom.ext_int (ρ.comp (Int.castRingHom (KP p))) (Int.castRingHom ℝ))

/-- нет вещественных вложений K_p: (2ω_p−1)² = −p < 0 (p ≥ 2). -/
lemma no_real_embedding_p (φ : KP p →+* ℂ) (hφ : NumberField.ComplexEmbedding.IsReal φ) : False := by
  let ρ : KP p →+* ℝ := hφ.embedding
  have hpos : 0 ≤ ρ ((2 * omegaP p - 1) ^ 2) := by
    rw [map_pow]
    exact sq_nonneg (ρ (2 * omegaP p - 1))
  have hEq : (2 * omegaP p - 1) ^ 2 = -((p : ℕ) : KP p) := by
    calc
      (2 * omegaP p - 1) ^ 2 = algebraMap ℚ (KP p) (-(p : ℚ)) := ParamGround.delta_sq_p (p := p)
      _ = -(algebraMap ℚ (KP p) (p : ℚ)) := by rw [map_neg]
      _ = -((p : ℕ) : KP p) := by
        apply congrArg Neg.neg
        exact ParamGround.natCast_eq_ratCast (p := p) p
  have hρp : ρ ((p : ℕ) : KP p) = (p : ℝ) := by
    calc
      ρ ((p : ℕ) : KP p) = ρ (((p : ℤ) : KP p)) := by simp
      _ = ((p : ℤ) : ℝ) := ringHom_intCast_p ρ (p : ℤ)
      _ = (p : ℝ) := by simp
  have hneg : ρ ((2 * omegaP p - 1) ^ 2) = -((p : ℕ) : ℝ) := by
    rw [hEq, map_neg, hρp]
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Nat.Prime.pos (Fact.out : p.Prime))
  linarith

/-- вещественных бесконечных мест нет: nrRealPlaces = 0. -/
lemma nrRealPlaces_zero_p : NumberField.InfinitePlace.nrRealPlaces (KP p) = 0 := by
  classical
  haveI : IsEmpty {φ : KP p →+* ℂ // NumberField.ComplexEmbedding.IsReal φ} :=
    ⟨fun ⟨φ, hφ⟩ => no_real_embedding_p φ hφ⟩
  rw [← NumberField.InfinitePlace.card_real_embeddings (K := KP p)]
  rw [Fintype.card_eq_zero_iff]
  infer_instance

/-- ровно одно комплексное место: nrComplexPlaces = 1
(0 + 2·r₂ = [K_p : ℚ] = 2). -/
lemma nrComplexPlaces_one_p : NumberField.InfinitePlace.nrComplexPlaces (KP p) = 1 := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (KP p)
  rw [nrRealPlaces_zero_p (p := p), ParamGround.finrank_KP (p := p)] at h
  omega

/-- регулятор K_p = 1: одно бесконечное место ⟹ rank = 0; матрица
регулятора индексирована пустым типом, детерминант = 1 (порт ed19_regulator). -/
theorem regulator_eq_one_p : NumberField.Units.regulator (KP p) = 1 := by
  classical
  have hcard : Fintype.card (NumberField.InfinitePlace (KP p)) = 1 := by
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    rw [nrRealPlaces_zero_p (p := p), nrComplexPlaces_one_p (p := p)]
  let e0 : NumberField.InfinitePlace (KP p) ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
  let w' : NumberField.InfinitePlace (KP p) := e0.symm 0
  have hw : ∀ w : NumberField.InfinitePlace (KP p), w = w' := by
    intro w
    apply e0.injective
    have hlt1 : (e0 w).val < 1 := (e0 w).isLt
    have hlt2 : (e0 w').val < 1 := (e0 w').isLt
    apply Fin.ext
    omega
  haveI : IsEmpty {w : NumberField.InfinitePlace (KP p) // w ≠ w'} := by
    refine ⟨fun x => ?_⟩
    exact x.2 (hw x.1)
  have hrank : NumberField.Units.rank (KP p) = 0 := by
    change Fintype.card (NumberField.InfinitePlace (KP p)) - 1 = 0
    rw [hcard]
  haveI : IsEmpty (Fin (NumberField.Units.rank (KP p))) := by
    rw [hrank]
    exact ⟨fun i => (Nat.not_lt_zero i.val) i.isLt⟩
  let e : {w : NumberField.InfinitePlace (KP p) // w ≠ w'} ≃
      Fin (NumberField.Units.rank (KP p)) := Equiv.equivOfIsEmpty _ _
  rw [NumberField.Units.regulator_eq_det (K := KP p) w' e]
  simp

/-- discr K_p = −p: `discr_field_of_obasis` на ℤ-базисе (1, ω_p) = `obasis`. -/
theorem discr_eq_neg_p : NumberField.discr (KP p) = -((p : ℕ) : ℤ) := by
  exact ParamGround.discr_field_of_obasis (p := p) (b := ParamBasisClose.obasis (p := p))
    (ParamBasisClose.coe_obasis_zero (p := p)) (ParamBasisClose.coe_obasis_one (p := p))

end geometry

-- =====================================================================
-- §5. 🏆 ГЛАВНАЯ ТЕОРЕМА: classNumber K_p = hMinus p (h₋(p)) БЕЗУСЛОВНО
--      для ВСЕХ простых p ≡ 3 (mod 4), p ≥ 7
-- =====================================================================

/-- 🏆 БЕЗУСЛОВНОЕ ЗАМЫКАНИЕ: hfac из identity_goal (шаг 3) + геометрия (шаг 4)
⟹ `ParamFinal.hminus_eq_classNumber_param` ⟹ hminus_goal p. -/
theorem main_theorem (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (hp7 : 7 ≤ p) :
    ParamFinal.hminus_goal p := by
  exact ParamFinal.hminus_eq_classNumber_param p
    (ParamFinal.zeta_factor_param p (identity_goal_closed p))
    (torsionOrder_eq_two hp7) (regulator_eq_one_p (p := p))
    (nrRealPlaces_zero_p (p := p)) (nrComplexPlaces_one_p (p := p))
    (discr_eq_neg_p (p := p))

-- =====================================================================
-- §6. ЧИСЛЕННЫЕ ВИТРИНЫ: p = 7, p = 11 (инстансы главной теоремы)
-- =====================================================================

/-- Витрина p = 7: classNumber (KP 7) = hMinus 7. -/
theorem p7_hminus : ParamFinal.hminus_goal 7 := by
  exact main_theorem (p := 7) (by norm_num)

/-- Витрина p = 11: classNumber (KP 11) = hMinus 11. -/
theorem p11_hminus : ParamFinal.hminus_goal 11 := by
  exact main_theorem (p := 11) (by norm_num)

/-- hMinus 7 = −(dirichletSum 7)/7 = −(−7)/7 = 1 (DirichletFormula.dirichletSum_7). -/
theorem p7_hMinus_value : ParamFinal.hMinus 7 = 1 := by
  unfold ParamFinal.hMinus
  rw [DirichletFormula.dirichletSum_7]
  norm_num

/-- classNumber (KP 7) = 1 (сверка с witness_p7/coeff_identity7_final). -/
theorem p7_classNumber_eq_one : (NumberField.classNumber (KP 7) : ℤ) = 1 := by
  have h := p7_hminus
  unfold ParamFinal.hminus_goal at h
  rw [h, p7_hMinus_value]

end ParamFullClose
