import param_kd
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# param_basis_close.lean — ЗАКРЫТИЕ ℤ-БАЗИСНЫХ И IDEAL-ЦЕЛЕЙ параметрического конвейера
(namespace `ParamBasisClose`; импорты: param_kd (→ param_ground, param_qr); mathlib @5aedf732)

ЗАКРЫВАЕТСЯ (0 sorry/axiom/admit/unsafe):
  §1. `ParamGround.ground_goal_obasis`: (1, ω_p) — ℤ-базис 𝓞(KP p) (линейная
      независимость: спуск в K_p + ℚ-базис PowerBasis; порождение: спуск
      `ParamGround.integral_basis_coord`); базис `obasis` с b 0 = 1, b 1 = ω_p.
  §2. `finrank ℤ (𝓞 (KP p)) = 2` (следствие базиса).
  §3. |𝓞/q𝓞| = q² (для любого q: через `Ideal.absNorm_span_natCast` = q^{finrank};
      `absNorm_span_intCast` — absNorm есть кардинальность фактор-кольца
      `Ideal.absNorm_apply` = Submodule.cardQuot).
  §4. ФОРМЫ РАЗЛОЖЕНИЙ (def-цели §6 param_kd):
      * расщепление  q ≠ p, x — корень f_p mod q:  q·𝓞 = 𝔭₁·𝔭₂
        (`split_ideal_form_closed`, 𝔭ᵢ = PsplitA/PsplitB: инерция 1, норма q,
        единственность простых над (q) — primesOver_split_eq);
      * инерция (нет корней mod q): q·𝓞 = 𝔭 (`inert_ideal_form_closed`,
        𝔭 = PinertKD: единственный простой над (q), инерция 2, норма q²);
      * разветвление q = p: p·𝓞 = 𝔭² (`ramified_ideal_form_closed`,
        𝔭 = PramifiedKD (doubleRoot p): KD-span-формула 𝔭 = (p, ω_p−r),
        явное вычисление (ω_p−r)² = p·(c_p−ω_p) ∈ (p));
      и `ParamGround.ramified_goal` (тот же Prop).
  МЕХАНИКА равенства идеалов: `eq_of_le_of_absNorm_eq` — в дедекиндовом кольце
  из I ≤ J (J ∣ I в UFD-моноиде идеалов: `Ideal.dvd_iff_le`) и равенства
  absNorm-ов следует I = J (I = J·K, absNorm K = 1 → K = ⊤).

Компиляция (cwd = ath/lean):
  LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . param_basis_close.lean
-/

set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

noncomputable section

open scoped BigOperators Polynomial NumberField
open Polynomial ParamGround

namespace ParamBasisClose

-- =====================================================================
-- §1. ℤ-БАЗИС (1, ω_p) кольца целых 𝓞(KP p)
-- =====================================================================

section obasis

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- ℤ-скаляр на 𝓞-элементе при вложении в K_p: n•x ↦ alg(n)·x -/
lemma coe_zsmul (n : ℤ) (x : 𝓞 (KP p)) :
    (((n : ℤ) • x : 𝓞 (KP p)) : KP p) = algebraMap ℚ (KP p) (n : ℚ) * (x : KP p) := by
  have hx : IsIntegral ℤ (x : KP p) := x.2
  change (((n : ℤ) • (x : 𝓞 (KP p)) : 𝓞 (KP p)) : KP p) =
    algebraMap ℚ (KP p) (n : ℚ) * (x : KP p)
  rw [Algebra.smul_def]
  change ((algebraMap ℤ (𝓞 (KP p)) n * x : 𝓞 (KP p)) : KP p) =
    algebraMap ℚ (KP p) (n : ℚ) * (x : KP p)
  rw [show (algebraMap ℤ (𝓞 (KP p)) n * x : 𝓞 (KP p)) =
      ⟨algebraMap ℤ (KP p) n * (x : KP p), by
        exact IsIntegral.mul (isIntegral_algebraMap (R := ℤ) (A := KP p) (x := n)) hx⟩ by
    rfl]
  change algebraMap ℤ (KP p) n * (x : KP p) =
    algebraMap ℚ (KP p) (n : ℚ) * (x : KP p)
  congr 1

/-- ℤ-скаляр на 1 при вложении -/
lemma coe_zsmul_one (n : ℤ) :
    (((n : ℤ) • ParamGround.Oe0 p : 𝓞 (KP p)) : KP p) =
      algebraMap ℚ (KP p) (n : ℚ) := by
  rw [coe_zsmul, coe_Oe0, mul_one]

/-- ℤ-скаляр на ω_p при вложении -/
lemma coe_zsmul_omega (n : ℤ) :
    (((n : ℤ) • omegaP_int p : 𝓞 (KP p)) : KP p) =
      algebraMap ℚ (KP p) (n : ℚ) * omegaP p := by
  rw [coe_zsmul, coe_omegaP_int]

/-- ℤ- и ℚ-действия на K_p согласованы -/
lemma zsmul_eq_rat (n : ℤ) (x : KP p) : (n : ℤ) • x = (n : ℚ) • x := by
  rw [Algebra.smul_def, Algebra.smul_def]
  congr 1

/-- семейство векторов ℤ-базиса (1, ω_p) в 𝓞(KP p) -/
def bvec (i : Fin 2) : 𝓞 (KP p) := ![ParamGround.Oe0 p, omegaP_int p] i

@[simp] lemma bvec_zero : bvec 0 = ParamGround.Oe0 p := by simp [bvec]
@[simp] lemma bvec_one : bvec 1 = omegaP_int p := by simp [bvec]

/-- ℚ-линейная независимость (1, ω_p) в K_p (PowerBasis AdjoinRoot fQ) -/
lemma linIndep_Q_one_omega :
    LinearIndependent ℚ (fun i : Fin 2 => ![((1 : KP p)), omegaP p] i) := by
  let pb : PowerBasis ℚ (KP p) := AdjoinRoot.powerBasis (K := ℚ) (f := fQ p)
    (fQ_ne_zero (Fact.out : p % 4 = 3))
  have hdim : pb.dim = 2 := by
    change (AdjoinRoot.powerBasis (K := ℚ) (f := fQ p)
      (fQ_ne_zero (Fact.out : p % 4 = 3))).dim = 2
    rw [AdjoinRoot.powerBasis_dim]
    exact fQ_natDegree (Fact.out : p % 4 = 3)
  let e : Fin pb.dim ≃ Fin 2 := finCongr hdim
  let b : Module.Basis (Fin 2) ℚ (KP p) := pb.basis.reindex e
  have hb0 : b 0 = (1 : KP p) := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (0 : Fin 2) = ⟨0, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow]
    simp
  have hb1 : b 1 = omegaP p := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (1 : Fin 2) = ⟨1, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow, pow_one]
    change AdjoinRoot.root (fQ p) = omegaP p
    rfl
  have hfun : (fun i : Fin 2 => ![((1 : KP p)), omegaP p] i) = (fun i : Fin 2 => b i) := by
    funext i
    fin_cases i <;> simp [hb0, hb1]
  rw [hfun]
  exact b.linearIndependent

/-- ℚ-соотношение между 1 и ω_p тривиально -/
lemma q_coord_eq_zero {u v : ℚ} (h : u • (1 : KP p) + v • omegaP p = 0) : u = 0 ∧ v = 0 := by
  have hsum : (∑ i ∈ (Finset.univ : Finset (Fin 2)),
      (fun i : Fin 2 => ![u, v] i) i •
        (fun i : Fin 2 => ![((1 : KP p)), omegaP p] i) i) = 0 := by
    rw [Fin.sum_univ_two]
    simpa using h
  have hLI : ∀ (s : Finset (Fin 2)) (g : Fin 2 → ℚ),
      (∑ i ∈ s, g i • (fun i : Fin 2 => ![((1 : KP p)), omegaP p] i) i) = 0 →
        ∀ i ∈ s, g i = 0 :=
    (linearIndependent_iff'.1 linIndep_Q_one_omega)
  let g : Fin 2 → ℚ := fun i => ![u, v] i
  have hg0 : g 0 = 0 := hLI Finset.univ g hsum 0 (by simp)
  have hg1 : g 1 = 0 := hLI Finset.univ g hsum 1 (by simp)
  exact ⟨by simpa [g] using hg0, by simpa [g] using hg1⟩

/-- ℤ-соотношение между 1 и ω_p тривиально -/
lemma z_coord_eq_zero {a b : ℤ} (h : (a : ℤ) • (1 : KP p) + (b : ℤ) • omegaP p = 0) :
    a = 0 ∧ b = 0 := by
  have hQ : (a : ℚ) • (1 : KP p) + (b : ℚ) • omegaP p = 0 := by
    rw [← zsmul_eq_rat a (1 : KP p), ← zsmul_eq_rat b (omegaP p)]
    exact h
  rcases q_coord_eq_zero hQ with ⟨ha, hb⟩
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

/-- ℤ-линейная независимость семейства (1,ω_p), смотрящего в K_p -/
lemma linIndep_Z_coe :
    LinearIndependent ℤ (fun i : Fin 2 => (bvec (p := p) i : KP p)) := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro f g hfg
  have hz : (∑ i : Fin 2, (f - g) i • (bvec (p := p) i : KP p)) = 0 := by
    have hL : Fintype.linearCombination ℤ (fun i : Fin 2 => (bvec (p := p) i : KP p)) (f - g) = 0 := by
      rw [map_sub, hfg, sub_self]
    rw [Fintype.linearCombination_apply] at hL
    exact hL
  rw [Fin.sum_univ_two] at hz
  have hz' : ((f - g) 0 : ℤ) • (1 : KP p) + ((f - g) 1 : ℤ) • omegaP p = 0 := by
    simpa [bvec] using hz
  rcases z_coord_eq_zero hz' with ⟨h0, h1⟩
  funext i
  fin_cases i
  · exact sub_eq_zero.mp (by simpa [Pi.sub_apply] using h0)
  · exact sub_eq_zero.mp (by simpa [Pi.sub_apply] using h1)

/-- (Oe0, omegaP_int) ℤ-линейно независимы в 𝓞(KP p) -/
lemma linIndep_bvec : LinearIndependent ℤ (bvec (p := p)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have hzK : ((g 0 : ℤ) • (1 : KP p) + (g 1 : ℤ) • omegaP p) = 0 := by
    have hco := congrArg (fun t : 𝓞 (KP p) => (t : KP p)) hg
    simpa [bvec, coe_Oe0, coe_omegaP_int] using hco
  rcases z_coord_eq_zero hzK with ⟨h0, h1⟩
  fin_cases i <;> assumption

/-- 𝓞(KP p) порождается (Oe0, omegaP_int) как ℤ-модуль -/
lemma span_bvec_top : ⊤ ≤ Submodule.span ℤ (Set.range (bvec (p := p))) := by
  intro x hx
  rcases ParamGround.integral_basis_coord (p := p) x with ⟨a, b, hz⟩
  have hspan0 : (a : ℤ) • ParamGround.Oe0 p ∈ Submodule.span ℤ (Set.range (bvec (p := p))) := by
    exact Submodule.smul_mem _ (a : ℤ) (Submodule.subset_span ⟨0, by simp [bvec]⟩)
  have hspan1 : (b : ℤ) • omegaP_int p ∈ Submodule.span ℤ (Set.range (bvec (p := p))) := by
    exact Submodule.smul_mem _ (b : ℤ) (Submodule.subset_span ⟨1, by simp [bvec]⟩)
  have hsum : (a : ℤ) • ParamGround.Oe0 p + (b : ℤ) • omegaP_int p ∈
      Submodule.span ℤ (Set.range (bvec (p := p))) :=
    Submodule.add_mem _ hspan0 hspan1
  have hxeq : x = (a : ℤ) • ParamGround.Oe0 p + (b : ℤ) • omegaP_int p := by
    apply Subtype.ext
    calc
      (x : KP p) = algebraMap ℚ (KP p) (a : ℚ) + algebraMap ℚ (KP p) (b : ℚ) * omegaP p := hz
      _ = (((a : ℤ) • ParamGround.Oe0 p : 𝓞 (KP p)) : KP p) +
          (((b : ℤ) • omegaP_int p : 𝓞 (KP p)) : KP p) := by
        rw [coe_zsmul_one, coe_zsmul_omega]
      _ = (((a : ℤ) • ParamGround.Oe0 p + (b : ℤ) • omegaP_int p : 𝓞 (KP p)) : KP p) := by
        simp
  exact hxeq ▸ hsum

/-- (1, ω_p) — ℤ-базис 𝓞(KP p): b 0 = 1, b 1 = ω_p (коэффициенты-проекции в K_p) -/
noncomputable def obasis : Module.Basis (Fin 2) ℤ (𝓞 (KP p)) :=
  Module.Basis.mk linIndep_bvec span_bvec_top

@[simp] lemma coe_obasis_zero : ((obasis (p := p) 0 : 𝓞 (KP p)) : KP p) = 1 := by
  simp [obasis, Module.Basis.mk_apply, bvec]

@[simp] lemma coe_obasis_one : ((obasis (p := p) 1 : 𝓞 (KP p)) : KP p) = omegaP p := by
  simp [obasis, Module.Basis.mk_apply, bvec]

/-- ЗАКРЫТИЕ `ParamGround.ground_goal_obasis`: ∃ ℤ-базис (1, ω_p) -/
theorem ground_obasis_closed : ParamGround.ground_goal_obasis (p := p) := by
  unfold ParamGround.ground_goal_obasis
  refine ⟨obasis (p := p), ?_, ?_⟩
  · simpa using (coe_obasis_zero (p := p))
  · simpa using (coe_obasis_one (p := p))

/-- СЛЕДСТВИЕ: finrank ℤ (𝓞(KP p)) = 2 -/
theorem finrank_ringOfIntegers : Module.finrank ℤ (𝓞 (KP p)) = 2 := by
  rw [Module.finrank_eq_card_basis (obasis (p := p))]
  simp

end obasis

-- =====================================================================
-- §2. |𝓞/q𝓞| = q² (через ℤ-базис: absNorm (q) = q^{finrank} = q²)
-- =====================================================================

section cardinality

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- главный идеал (q) в 𝓞(KP p) (intCast-форма, как в def-целях) -/
def qIdeal (q : ℕ) : Ideal (𝓞 (KP p)) :=
  Ideal.span ({((q : ℤ) : 𝓞 (KP p))} : Set (𝓞 (KP p)))

/-- ((q : ℤ) : 𝓞) = (q : 𝓞) -/
lemma intCastElem_eq (q : ℕ) : ((q : ℤ) : 𝓞 (KP p)) = (q : 𝓞 (KP p)) := by simp

/-- qIdeal q = span {(q : ℕ)-каст} -/
lemma qIdeal_eq_natCast_span (q : ℕ) :
    qIdeal q = Ideal.span ({(q : 𝓞 (KP p))} : Set (𝓞 (KP p))) := by
  unfold qIdeal
  apply congrArg Ideal.span
  ext x
  constructor <;> intro hx <;> simpa [intCastElem_eq q] using hx

/-- |𝓞/q𝓞| = q² в терминах absNorm: absNorm = кардинальность фактор-кольца
(`Ideal.absNorm_apply`: absNorm I = Submodule.cardQuot I = Nat.card (S ⧸ I)) -/
theorem absNorm_span_intCast (q : ℕ) :
    Ideal.absNorm (qIdeal (p := p) q) = q ^ 2 := by
  rw [qIdeal_eq_natCast_span (p := p) q]
  rw [Ideal.absNorm_span_natCast]
  rw [finrank_ringOfIntegers (p := p)]

end cardinality

-- =====================================================================
-- §3. ОБЩАЯ МЕХАНИКА РАВЕНСТВА ИДЕАЛОВ (Dedekind: I ≤ J + absNorm ⟹ =)
-- =====================================================================

section ideal_eq

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- I ≤ J и absNorm I = absNorm J (I ≠ ⊥) ⟹ I = J:
J ∣ I (dvd_iff_le), I = J·K; absNorm K = 1 ⟹ K = ⊤ -/
private lemma eq_of_le_of_absNorm_eq {I J : Ideal (𝓞 (KP p))} (hIJ : I ≤ J) (hI0 : I ≠ ⊥)
    (habs : Ideal.absNorm I = Ideal.absNorm J) : I = J := by
  have hJdvd : J ∣ I := Ideal.dvd_iff_le.mpr hIJ
  rcases hJdvd with ⟨K, hK⟩
  have hJabs_ne0 : Ideal.absNorm J ≠ 0 := by
    intro hz
    apply hI0
    exact (Ideal.absNorm_eq_zero_iff.mp (by rw [habs]; exact hz))
  have hmul' : Ideal.absNorm J * Ideal.absNorm K = Ideal.absNorm J := by
    rw [← (by rw [hK, map_mul] : Ideal.absNorm I = Ideal.absNorm J * Ideal.absNorm K), habs]
  have hcancel : Ideal.absNorm K = 1 := by
    apply mul_right_cancel₀ hJabs_ne0
    calc
      Ideal.absNorm K * Ideal.absNorm J = Ideal.absNorm J * Ideal.absNorm K := by rw [mul_comm]
      _ = Ideal.absNorm J := hmul'
      _ = 1 * Ideal.absNorm J := by rw [one_mul]
  have hKtop : K = ⊤ := Ideal.absNorm_eq_one_iff.mp hcancel
  calc
    I = J * K := hK
    _ = J := by rw [hKtop]; simp

/-- главный идеал (q) ненулевой (q простое) -/
private lemma qIdeal_ne_bot_of_prime {q : ℕ} [Fact q.Prime] : qIdeal (p := p) q ≠ ⊥ := by
  intro h0
  have hz : Ideal.absNorm (qIdeal (p := p) q) = 0 := by
    rw [h0]
    exact Ideal.absNorm_bot
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 (by exact (Fact.out : Nat.Prime q).ne_zero)
  exact hq2 (by rwa [absNorm_span_intCast (p := p) q] at hz)

/-- простой идеал P над (q): элемент (q : 𝓞) ∈ P -/
private lemma intCast_mem_of_liesOver {P : Ideal (𝓞 (KP p))} {q : ℕ}
    (hP : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ))) : ((q : ℤ) : 𝓞 (KP p)) ∈ P := by
  have hq : (q : ℤ) ∈ (Ideal.span ({(q : ℤ)} : Set ℤ) : Ideal ℤ) := Ideal.subset_span (by simp)
  letI : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := hP
  simpa using
    ((Ideal.mem_of_liesOver (p := (Ideal.span ({(q : ℤ)} : Set ℤ) : Ideal ℤ)) (P := P)
      (x := (q : ℤ))).mp hq)

/-- простой идеал P над (q): (q) ≤ P -/
private lemma qIdeal_le_of_liesOver {P : Ideal (𝓞 (KP p))} {q : ℕ}
    (hP : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ))) : qIdeal q ≤ P := by
  change (Ideal.span ({((q : ℤ) : 𝓞 (KP p))} : Set (𝓞 (KP p))) : Ideal (𝓞 (KP p))) ≤ P
  rw [Ideal.span_le]
  intro x hx
  simp at hx
  subst hx
  exact intCast_mem_of_liesOver hP

/-- простой идеал над (q) ненулевой (absNorm = q^{inertia} ≠ 0) -/
private lemma over_not_bot {q : ℕ} [Fact q.Prime] (P : ParamKD.OverQ p q) :
    (P : Ideal (𝓞 (KP p))) ≠ ⊥ := by
  haveI : (P : Ideal (𝓞 (KP p))).IsPrime := P.2.1
  haveI : (P : Ideal (𝓞 (KP p))).LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := P.2.2
  intro h0
  have habs : Ideal.absNorm (P : Ideal (𝓞 (KP p))) = 0 := by
    rw [h0]
    exact Ideal.absNorm_bot
  have hpow := Ideal.pow_inertiaDeg (p := q) (P : Ideal (𝓞 (KP p)))
  have : q ^ (P : Ideal (𝓞 (KP p))).inertiaDeg ℤ = 0 := by
    rwa [← hpow] at habs
  exact (pow_ne_zero _ (by exact (Fact.out : Nat.Prime q).ne_zero)) this

/-- простой идеал над (q) максимален (кольцо целых числового поля) -/
private lemma isMaximal_of_over {q : ℕ} [Fact q.Prime] (P : ParamKD.OverQ p q) :
    (P : Ideal (𝓞 (KP p))).IsMaximal := by
  haveI : (P : Ideal (𝓞 (KP p))).IsPrime := P.2.1
  exact Ideal.isMaximal_of_isPrime_of_ne_bot (P : Ideal (𝓞 (KP p))) (over_not_bot P)

end ideal_eq

-- =====================================================================
-- §4. ФОРМЫ РАЗЛОЖЕНИЙ ГЛАВНЫХ ИДЕАЛОВ (def-цели §6 param_kd)
-- =====================================================================

section ideal_forms

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- РАСЩЕПЛЕНИЕ: q ≠ p, x — корень f_p mod q ⟹ q·𝓞 = 𝔭₁·𝔭₂
(𝔭₁ = PsplitA hx, 𝔭₂ = PsplitB hx; инерция 1, норма q; единственные простые
над (q) — `ParamKD.primesOver_split_eq`) -/
theorem split_ideal_form_closed {q : ℕ} [Fact q.Prime] (hpq : q ≠ p) {x : ZMod q}
    (hx : x ^ 2 - x + (cP p : ZMod q) = 0) :
    ParamKD.split_ideal_form (p := p) (q := q) := by
  let P₁ : ParamKD.OverQ p q := ParamKD.PsplitA (p := p) (q := q) (x := x) hx
  let P₂ : ParamKD.OverQ p q := ParamKD.PsplitB (p := p) (q := q) (x := x) hx
  let 𝔭₁ : Ideal (𝓞 (KP p)) := (P₁ : ParamKD.OverQ p q)
  let 𝔭₂ : Ideal (𝓞 (KP p)) := (P₂ : ParamKD.OverQ p q)
  have hP1 : 𝔭₁.IsPrime := P₁.2.1
  have hP2 : 𝔭₂.IsPrime := P₂.2.1
  have hne : 𝔭₁ ≠ 𝔭₂ := by
    simpa [𝔭₁, 𝔭₂, P₁, P₂] using
      (ParamKD.PsplitA_ne_PsplitB (p := p) (q := q) hpq hx)
  have hmax1 : 𝔭₁.IsMaximal := isMaximal_of_over P₁
  have hmax2 : 𝔭₂.IsMaximal := isMaximal_of_over P₂
  have hle1 : qIdeal q ≤ 𝔭₁ := by
    simpa [𝔭₁, P₁] using (qIdeal_le_of_liesOver (p := p) (q := q) P₁.2.2)
  have hle2 : qIdeal q ≤ 𝔭₂ := by
    simpa [𝔭₂, P₂] using (qIdeal_le_of_liesOver (p := p) (q := q) P₂.2.2)
  have hle : qIdeal q ≤ 𝔭₁ ⊓ 𝔭₂ := le_inf hle1 hle2
  have hinf : 𝔭₁ * 𝔭₂ = 𝔭₁ ⊓ 𝔭₂ := by
    have hcop : 𝔭₁ ⊔ 𝔭₂ = ⊤ := Ideal.IsMaximal.coprime_of_ne hmax1 hmax2 hne
    calc
      𝔭₁ * 𝔭₂ = (𝔭₁ ⊔ 𝔭₂) * (𝔭₁ ⊓ 𝔭₂) := by rw [Ideal.sup_mul_inf]
      _ = 𝔭₁ ⊓ 𝔭₂ := by rw [hcop]; simp
  have hleJ : qIdeal q ≤ 𝔭₁ * 𝔭₂ := by
    rw [hinf]
    exact hle
  have hnormI : Ideal.absNorm (qIdeal q) = q ^ 2 := absNorm_span_intCast (p := p) q
  have hnormJ : Ideal.absNorm (𝔭₁ * 𝔭₂) = q ^ 2 := by
    rw [map_mul]
    rw [ParamKD.PsplitA_norm (p := p) (q := q) hx, ParamKD.PsplitB_norm (p := p) (q := q) hx]
    rw [pow_two]
  have heq : qIdeal q = 𝔭₁ * 𝔭₂ :=
    eq_of_le_of_absNorm_eq hleJ (qIdeal_ne_bot_of_prime (p := p) (q := q))
      (hnormI.trans hnormJ.symm)
  unfold ParamKD.split_ideal_form
  refine ⟨𝔭₁, 𝔭₂, hP1, hP2, hne, ?_⟩
  change qIdeal q = 𝔭₁ * 𝔭₂
  exact heq

/-- ИНЕРЦИЯ: нет корней f_p mod q ⟹ q·𝓞 = 𝔭 (𝔭 = PinertKD: инерция 2, норма q²) -/
theorem inert_ideal_form_closed {q : ℕ} [Fact q.Prime]
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (cP p : ZMod q) = 0) :
    ParamKD.inert_ideal_form (p := p) (q := q) := by
  let P : ParamKD.OverQ p q := ParamKD.PinertKD (p := p) (q := q) hnroot
  let 𝔭 : Ideal (𝓞 (KP p)) := (P : ParamKD.OverQ p q)
  have hP1 : 𝔭.IsPrime := P.2.1
  have hle : qIdeal q ≤ 𝔭 := by
    simpa [𝔭, P] using (qIdeal_le_of_liesOver (p := p) (q := q) P.2.2)
  have hnormI : Ideal.absNorm (qIdeal q) = q ^ 2 := absNorm_span_intCast (p := p) q
  have hnormJ : Ideal.absNorm 𝔭 = q ^ 2 := by
    simpa [𝔭, P] using (ParamKD.PinertKD_norm (p := p) (q := q) hnroot)
  have heq : qIdeal q = 𝔭 :=
    eq_of_le_of_absNorm_eq hle (qIdeal_ne_bot_of_prime (p := p) (q := q))
      (hnormI.trans hnormJ.symm)
  unfold ParamKD.inert_ideal_form
  refine ⟨𝔭, hP1, ?_⟩
  change qIdeal q = 𝔭
  exact heq

/-- РАЗВЕТВЛЕНИЕ: p·𝓞 = 𝔭², 𝔭 = (p, ω_p − r), r = doubleRoot p
(KD-формула `primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span`;
(ω_p − r)² = p·(c_p − ω_p) ∈ (p)) -/
theorem ramified_ideal_form_closed : ParamKD.ramified_ideal_form (p := p) := by
  let r : ZMod p := (ParamKD.doubleRoot p : ZMod p)
  let hr : (X - C r) ^ 2 = ParamKD.fZmod p p := ParamKD.fp_sq_double_root (p := p)
  let P : ParamKD.OverQ p p := ParamKD.PramifiedKD (p := p) r hr
  let 𝔭 : Ideal (𝓞 (KP p)) := (P : ParamKD.OverQ p p)
  have hIsPrime : 𝔭.IsPrime := P.2.1
  -- норма 𝔭 = p (инерция 1)
  have hnorm𝔭 : Ideal.absNorm 𝔭 = p := by
    simpa [𝔭, P, r, hr] using
      (ParamKD.PramifiedKD_norm (p := p) (r := r) hr)
  have hnormJ : Ideal.absNorm (𝔭 ^ 2) = p ^ 2 := by
    rw [map_pow, hnorm𝔭]
  -- KD-формула: 𝔭 = (p, ω_p − r) (span-форма)
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := KP p)
    (θ := omegaP_int p) (p := p) (ParamKD.exponent_theta_not_dvd (p := p) (q := p))
  have hQ : (X - C (ParamKD.doubleRoot p : ℤ) : ℤ[X]).map (Int.castRingHom (ZMod p)) ∈
      RingOfIntegers.monicFactorsMod (omegaP_int p) p := by
    simpa using (ParamKD.ram_factor_mem (p := p) (r := (ParamKD.doubleRoot p : ZMod p))
      (ParamKD.fp_sq_double_root (p := p)))
  have hspan := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    (K := KP p) (θ := omegaP_int p) (p := p)
    (ParamKD.exponent_theta_not_dvd (p := p) (q := p))
    (Q := (X - C (ParamKD.doubleRoot p : ℤ) : ℤ[X])) hQ
  have h𝔭_span : 𝔭 = Ideal.span
      ({(p : 𝓞 (KP p)), omegaP_int p - (ParamKD.doubleRoot p : 𝓞 (KP p))} : Set (𝓞 (KP p))) := by
    calc
      𝔭 = ↑(e.symm ⟨(X - C r : (ZMod p)[X]),
            ParamKD.ram_factor_mem (p := p) r hr⟩) := by
        dsimp [𝔭, P]
        rfl
      _ = ↑(e.symm ⟨(X - C (ParamKD.doubleRoot p : ℤ) : ℤ[X]).map
            (Int.castRingHom (ZMod p)), hQ⟩) := by
        rw [show (⟨(X - C r : (ZMod p)[X]), ParamKD.ram_factor_mem (p := p) r hr⟩ :
            {Q : (ZMod p)[X] // Q ∈ RingOfIntegers.monicFactorsMod (omegaP_int p) p}) =
            ⟨(X - C (ParamKD.doubleRoot p : ℤ) : ℤ[X]).map
              (Int.castRingHom (ZMod p)), hQ⟩ by
          apply Subtype.ext
          simp [r]]
      _ = Ideal.span ({(p : 𝓞 (KP p)),
            omegaP_int p - (ParamKD.doubleRoot p : 𝓞 (KP p))} : Set (𝓞 (KP p))) := by
        simpa using hspan
  -- (ω_p − r)² ∈ (p) (элементарное вычисление в 𝓞)
  let a : 𝓞 (KP p) := (ParamKD.doubleRoot p : 𝓞 (KP p))
  let θ : 𝓞 (KP p) := omegaP_int p
  have hA : (2 : 𝓞 (KP p)) * a = (p : 𝓞 (KP p)) + 1 := by
    have h := congrArg (fun n : ℕ => (n : 𝓞 (KP p)))
      (by
        have hp3 : p % 4 = 3 := Fact.out
        unfold ParamKD.doubleRoot
        exact Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) :
          2 * ParamKD.doubleRoot p = p + 1)
    simpa [a] using h
  have hB : a ^ 2 = (cP p : 𝓞 (KP p)) * ((p : 𝓞 (KP p)) + 1) := by
    have h := congrArg (fun z : ℤ => (z : 𝓞 (KP p)))
      (by
        have hp3 : p % 4 = 3 := Fact.out
        have h1 : (2 : ℤ) * (ParamKD.doubleRoot p : ℤ) = (p : ℤ) + 1 := by
          have h := congrArg (fun n : ℕ => (n : ℤ))
            (by unfold ParamKD.doubleRoot
                exact Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) :
              2 * ParamKD.doubleRoot p = p + 1)
          simpa using h
        have hc : (4 : ℤ) * (cP p : ℤ) = (p : ℤ) + 1 := by
          have h := congrArg (fun n : ℕ => (n : ℤ))
            (ParamGround.c_mul4_eq (Fact.out : p % 4 = 3))
          simpa using h
        nlinarith : (ParamKD.doubleRoot p : ℤ) ^ 2 = (cP p : ℤ) * ((p : ℤ) + 1))
    simpa [a] using h
  have hth : θ ^ 2 = θ - (cP p : 𝓞 (KP p)) := by
    have hz := ParamKD.aeval_theta_fZ (p := p)
    have hz' : θ ^ 2 - θ + (cP p : 𝓞 (KP p)) = 0 := by
      simpa [θ, fZ, Polynomial.aeval_def] using hz
    apply eq_sub_of_add_eq
    calc
      θ ^ 2 + (cP p : 𝓞 (KP p)) = (θ ^ 2 - θ + (cP p : 𝓞 (KP p))) + θ := by ring
      _ = θ := by rw [hz', zero_add]
  have h1 : (1 : 𝓞 (KP p)) - (2 : 𝓞 (KP p)) * a = -((p : 𝓞 (KP p))) := by
    rw [hA]
    ring
  have hprod : (θ - a) ^ 2 = (p : 𝓞 (KP p)) * ((cP p : 𝓞 (KP p)) - θ) := by
    calc
      (θ - a) ^ 2 = θ ^ 2 - (2 : 𝓞 (KP p)) * a * θ + a ^ 2 := by ring
      _ = (θ - (cP p : 𝓞 (KP p))) - (2 : 𝓞 (KP p)) * a * θ +
          (cP p : 𝓞 (KP p)) * ((p : 𝓞 (KP p)) + 1) := by rw [hth, hB]
      _ = ((1 : 𝓞 (KP p)) - (2 : 𝓞 (KP p)) * a) * θ +
          (cP p : 𝓞 (KP p)) * ((p : 𝓞 (KP p)) + 1) - (cP p : 𝓞 (KP p)) := by ring
      _ = (p : 𝓞 (KP p)) * ((cP p : 𝓞 (KP p)) - θ) := by rw [h1]; ring
  have hmem22 : (omegaP_int p - a) ^ 2 ∈ qIdeal p := by
    rw [qIdeal_eq_natCast_span p, Ideal.mem_span_singleton]
    refine ⟨(cP p : 𝓞 (KP p)) - θ, ?_⟩
    simpa [θ, a] using hprod
  have hmem11 : (p : 𝓞 (KP p)) * (p : 𝓞 (KP p)) ∈ qIdeal p := by
    rw [qIdeal_eq_natCast_span p, Ideal.mem_span_singleton]
    refine ⟨(p : 𝓞 (KP p)), ?_⟩
    simp
  have hmem12 : (p : 𝓞 (KP p)) * (omegaP_int p - a) ∈ qIdeal p := by
    rw [qIdeal_eq_natCast_span p, Ideal.mem_span_singleton]
    refine ⟨omegaP_int p - a, ?_⟩
    simp
  have hmem21 : (omegaP_int p - a) * (p : 𝓞 (KP p)) ∈ qIdeal p := by
    rw [qIdeal_eq_natCast_span p, Ideal.mem_span_singleton]
    refine ⟨omegaP_int p - a, ?_⟩
    rw [mul_comm]
  have hmem22' : (omegaP_int p - (ParamKD.doubleRoot p : 𝓞 (KP p))) ^ 2 ∈ qIdeal p := by
    simpa [a] using hmem22
  have hleJ : 𝔭 ^ 2 ≤ qIdeal p := by
    rw [h𝔭_span]
    rw [pow_two]
    rw [Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    intro z hz
    rcases hz with ⟨x, hx, y, hy, rfl⟩
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hmem11
    · exact hmem12
    · exact hmem21
    · simpa [pow_two] using hmem22'
  have hJ0 : 𝔭 ^ 2 ≠ ⊥ := by
    intro h0
    have hz : Ideal.absNorm (𝔭 ^ 2) = 0 := by
      rw [h0]
      exact Ideal.absNorm_bot
    have hq : p ^ 2 ≠ 0 := pow_ne_zero 2 (by exact (Fact.out : Nat.Prime p).ne_zero)
    exact hq (by rwa [hnormJ] at hz)
  have heq : 𝔭 ^ 2 = qIdeal p :=
    eq_of_le_of_absNorm_eq hleJ hJ0 (hnormJ.trans (absNorm_span_intCast (p := p) p).symm)
  unfold ParamKD.ramified_ideal_form
  refine ⟨𝔭, hIsPrime, ?_⟩
  change qIdeal p = 𝔭 ^ 2
  exact heq.symm

/-- ЗАКРЫТИЕ `ParamGround.ramified_goal` (тот же Prop, что ramified_ideal_form) -/
theorem ground_ramified_goal_closed : ParamGround.ramified_goal (p := p) := by
  unfold ParamGround.ramified_goal
  exact ramified_ideal_form_closed (p := p)

end ideal_forms

end ParamBasisClose
