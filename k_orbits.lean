import Mathlib
import orbit_symmetry
import orbit_classes
import k_delta_rule

/-!
# k_orbits.lean — K-орбиты: действия ×g, ×m и критерий m^T = −1 (LEANIFY, п.31)

**Источник:** `ath/research/k_orbits_research.md` §2 (B2): численно 744 + 720
проверок, 0 нарушений; суммарно 55 558 проверок по всем блокам, 0 нарушений.

## Постановка

p — простое, b = 10, T = ord_p(b), k = (p−1)/T, g — образующий (ZMod p)ˣ,
O_j = g^j·⟨b⟩ (j = 0..k−1) — K-орбиты (классы циклических сдвигов периода).
Файл `k_delta_rule.lean` уже даёт δ-правило (отражение n ↦ p−n: O_j → O_{j+δ}).

Настоящий файл — «K-ORBITS»:

* ×g: O_j → O_{j+1}; цикл возвращается: O_{j+k} = O_j (период k);
* ×m для m ∈ O_t: O_j → O_{j+t}; цепочка ×m^r: O_j → O_{j + r·t}, период
  обхода — k/gcd(k,t) (m^r·O_j = O_j ⟺ k | r·t);
* ГЛАВНОЕ: m^T = −1 ⟺ t = k/2 (k чётно); при нечётном k решения нет.
  Вывод из k_delta_rule: m^T = γ^{tT}·(b^T)^u = γ^{tT}, и γ^{tT} = −1 =
  γ^{(p−1)/2} ⟺ tT ≡ (p−1)/2 (mod kT) ⟺ 2t = k.

## Что формализовано (0 заглушек, 0 аксиом, 0 нативных решателей)

§1 переупаковка действий (из k_delta_rule): ×g, ×γ^m, ×m (m ∈ O_t);
§2 стабильность под ×b и ×b^s;
§3 индексная лемма γ^m ∈ ⟨b⟩ ⟺ k | m и период O_{j+k} = O_j;
§4 цепочка ×m^r и период обхода (k | r·t; через gcd — k/gcd(k,t));
§5 критерий m^T = −1 ⟺ t = k/2 (и следствие t = k/2 при чётном k);
§6 витрины: k=2 (p=13, m=2: t=1), k=4 (p=53, m=4: t=2), k=3 (p=103 —
нечётное k: m^T = −1 невозможно).

## Что НЕ формализовано (точные цели — §7, TODO)

Полиномиальная/цифровая интерпретация цепочек, fold-случаи (открытая
проблема §35 плана), связь с X-инвариантами (п.32).
-/

namespace KOrbits

open KDelta

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЕ ОРБИТЫ И ПЕРЕУПАКОВКА ДЕЙСТВИЙ
-- ============================================================

/-- K-орбита O_j = γ^j·⟨β⟩ (определение — `KDelta.kd_coset`). -/
abbrev ko_O {p : ℕ} (γ β : (ZMod p)ˣ) (j T : ℕ) : Set (ZMod p)ˣ := KDelta.kd_coset γ β j T

/-- ×γ: O_j → O_{j+1} (сдвиг номера орбиты на 1). -/
theorem ko_mul_g {p : ℕ} (γ β : (ZMod p)ˣ) (j T : ℕ) :
    (fun x => γ * x) '' ko_O γ β j T = ko_O γ β (j + 1) T :=
  KDelta.kd_coset_mul_g γ β j T

/-- ×γ^m: O_j → O_{j+m}. -/
theorem ko_mul_gpow {p : ℕ} {γ β : (ZMod p)ˣ} {T j m : ℕ} (hβT : β ^ T = 1)
    (hT : 0 < T) : (fun x => γ ^ m * x) '' ko_O γ β j T = ko_O γ β (j + m) T :=
  KDelta.kd_coset_gpow_mul hβT hT

/-- ×m для m ∈ O_t: O_j → O_{j+t}. -/
theorem ko_mul_mem {p : ℕ} {γ β m : (ZMod p)ˣ} {t T j : ℕ}
    (hm : m ∈ ko_O γ β t T) (hβT : β ^ T = 1) (hT : 0 < T) :
    (fun x => m * x) '' ko_O γ β j T = ko_O γ β (j + t) T :=
  KDelta.kd_coset_mul_mem hm hβT hT

-- ============================================================
-- §2. СТАБИЛЬНОСТЬ ПОД ×β И ×β^s
-- ============================================================

/-- ×β сохраняет каждую орбиту: O_j → O_{j+0} = O_j (β ∈ O_0). -/
theorem ko_mul_beta {p : ℕ} {γ β : (ZMod p)ˣ} {T j : ℕ} (hβT : β ^ T = 1)
    (hT1 : 1 < T) : (fun x => β * x) '' ko_O γ β j T = ko_O γ β j T := by
  have hmem : β ∈ ko_O γ β 0 T :=
    ⟨1, hT1, by rw [pow_zero, pow_one, one_mul]⟩
  have := KDelta.kd_coset_mul_mem (j := j) hmem hβT (by omega)
  simpa using this

/-- ×β^s сохраняет каждую орбиту. -/
theorem ko_mul_betapow {p : ℕ} {γ β : (ZMod p)ˣ} {T j : ℕ} (hβT : β ^ T = 1)
    (hT1 : 1 < T) (s : ℕ) : (fun x => β ^ s * x) '' ko_O γ β j T = ko_O γ β j T := by
  induction s with
  | zero => simp
  | succ s ih =>
      have hcomp : (fun x => β ^ (s + 1) * x) = (fun x => β ^ s * x) ∘ (fun x => β * x) := by
        funext x
        show β ^ (s + 1) * x = β ^ s * (β * x)
        rw [pow_succ, mul_assoc]
      rw [hcomp, Set.image_comp, ko_mul_beta hβT hT1, ih]

-- ============================================================
-- §3. ИНДЕКСНАЯ ЛЕММА И ПЕРИОД O_{j+k} = O_j
-- ============================================================

/-- ИНДЕКСНАЯ ЛЕММА: γ^m ∈ ⟨β⟩ ⟺ k | m (то есть γ^m лежит в той же орбите
только при m, кратном k: номера орбит — в точности Z/k). -/
theorem ko_gpow_mem_zpowers_iff {p : ℕ} {γ β : (ZMod p)ˣ} {k T : ℕ} (hk : 0 < k)
    (hγ : orderOf γ = k * T) (hzp : Subgroup.zpowers β = Subgroup.zpowers (γ ^ k))
    (hβT : orderOf β = T) : γ ^ m ∈ Subgroup.zpowers β ↔ k ∣ m := by
  constructor
  · intro hm
    rw [hzp] at hm
    have hγk : orderOf (γ ^ k) = T := KDelta.kd_orderOf_gpow hk hγ
    obtain ⟨s, hs, hsp⟩ := KDelta.kd_exists_pow_lt_of_mem_zpowers hγk hm
    have hmul : γ ^ m = γ ^ (k * s) := by rw [hsp, pow_mul]
    have hmod : m % (k * T) = (k * s) % (k * T) := by
      have h := pow_inj_mod.mp hmul
      rwa [hγ] at h
    have hkey : (k * s) % (k * T) = k * (s % T) := Nat.mul_mod_mul_left k s T
    have h := Nat.div_add_mod m (k * T)
    rw [hmod, hkey] at h
    refine ⟨m / (k * T) * T + s % T, ?_⟩
    calc m = k * T * (m / (k * T)) + k * (s % T) := h.symm
      _ = k * (m / (k * T) * T + s % T) := by ring
  · intro hd
    obtain ⟨w, rfl⟩ := hd
    rw [pow_mul, hzp]
    exact Subgroup.mem_zpowers_iff.mpr ⟨(w : ℤ), by rw [zpow_natCast]⟩

/-- Период: O_{j+k} = O_j (γ^k ∈ ⟨β⟩; ×γ^k = ×β^s — стабилизатор). -/
theorem ko_coset_add_k {p : ℕ} {γ β : (ZMod p)ˣ} {k T j : ℕ}
    (hzp : Subgroup.zpowers β = Subgroup.zpowers (γ ^ k)) (hβT : orderOf β = T)
    (hβsum : β ^ T = 1) (hT1 : 1 < T) : ko_O γ β (j + k) T = ko_O γ β j T := by
  have hmemk : γ ^ k ∈ Subgroup.zpowers β := by
    rw [hzp]
    exact Subgroup.mem_zpowers_iff.mpr ⟨(1 : ℤ), by rw [zpow_one]⟩
  obtain ⟨s, hs, hsp⟩ := KDelta.kd_exists_pow_lt_of_mem_zpowers hβT hmemk
  have hgk : γ ^ k ∈ ko_O γ β k T := ⟨0, by omega, by rw [pow_zero, mul_one]⟩
  have h1 : (fun x => γ ^ k * x) '' ko_O γ β j T = ko_O γ β (j + k) T :=
    KDelta.kd_coset_mul_mem hgk hβsum (by omega)
  have h2 : (fun x => γ ^ k * x) '' ko_O γ β j T = ko_O γ β j T := by
    have hs' : (fun x => γ ^ k * x) = fun x => β ^ s * x := by funext x; rw [hsp]
    rw [hs']
    exact ko_mul_betapow hβsum hT1 s
  rw [← h1, h2]

/-- Период с кратностью: O_{j + m·k} = O_j. -/
theorem ko_coset_add_mul_k {p : ℕ} {γ β : (ZMod p)ˣ} {k T j : ℕ}
    (hzp : Subgroup.zpowers β = Subgroup.zpowers (γ ^ k)) (hβT : orderOf β = T)
    (hβsum : β ^ T = 1) (hT1 : 1 < T) (m : ℕ) :
    ko_O γ β (j + m * k) T = ko_O γ β j T := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hstep : j + (m + 1) * k = (j + m * k) + k := by ring
      rw [hstep, ko_coset_add_k hzp hβT hβsum hT1, ih]

-- ============================================================
-- §4. ЦЕПОЧКА ×m^r И ПЕРИОД ОБХОДА ОРБИТ
-- ============================================================

/-- Цепочка ×m^r для m ∈ O_t: O_j → O_{j + r·t}. -/
theorem ko_mul_pow_mem {p : ℕ} {γ β m : (ZMod p)ˣ} {t T j : ℕ}
    (hm : m ∈ ko_O γ β t T) (hβT : β ^ T = 1) (hT : 0 < T) (r : ℕ) :
    (fun x => m ^ r * x) '' ko_O γ β j T = ko_O γ β (j + r * t) T := by
  induction r generalizing j with
  | zero =>
      have hfun : (fun x => m ^ 0 * x) = id := by
        funext x
        show m ^ 0 * x = x
        rw [pow_zero, one_mul]
      rw [hfun, Set.image_id, Nat.zero_mul, Nat.add_zero]
  | succ r ih =>
      have hcomp : (fun x => m ^ (r + 1) * x) =
          (fun x => m ^ r * x) ∘ (fun x => m * x) := by
        funext x
        show m ^ (r + 1) * x = m ^ r * (m * x)
        rw [pow_succ, mul_assoc]
      rw [hcomp, Set.image_comp, ko_mul_mem hm hβT hT, ih (j := j + t)]
      congr 1
      ring

/-- ПЕРИОД ОБХОДА: цепочка ×m^r возвращает орбиту O_j ⟺ k | r·t. -/
theorem ko_chain_coset_eq_iff {p : ℕ} {γ β : (ZMod p)ˣ} {k T t j r : ℕ} (hk : 0 < k)
    (hγ : orderOf γ = k * T) (hzp : Subgroup.zpowers β = Subgroup.zpowers (γ ^ k))
    (hβT : orderOf β = T) (hβsum : β ^ T = 1) (hT1 : 1 < T) :
    ko_O γ β (j + r * t) T = ko_O γ β j T ↔ k ∣ r * t := by
  constructor
  · intro h
    have hmem : γ ^ (j + r * t) ∈ ko_O γ β j T := by
      rw [← h]
      exact ⟨0, by omega, by rw [pow_zero, mul_one]⟩
    obtain ⟨s, hs, hsp⟩ := hmem
    have heq : γ ^ j * γ ^ (r * t) = γ ^ j * β ^ s := by
      rw [← pow_add, hsp]
    have hstep : γ ^ (r * t) = β ^ s := mul_left_cancel heq
    have hmem' : γ ^ (r * t) ∈ Subgroup.zpowers β := by
      rw [hstep]
      exact Subgroup.mem_zpowers_iff.mpr ⟨(s : ℤ), by rw [zpow_natCast]⟩
    exact (ko_gpow_mem_zpowers_iff hk hγ hzp hβT).mp hmem'
  · intro hd
    obtain ⟨w, hw⟩ := hd
    rw [hw, Nat.mul_comm k w]
    exact ko_coset_add_mul_k hzp hβT hβsum hT1 w

/-- АРИФМЕТИКА ЦИКЛА: k | r·t ⟺ (k / gcd(k,t)) | r (k > 0; взаимная простота
k/gcd(k,t) и t/gcd(k,t) — стандартный факт mathlib `Nat.coprime_div_gcd_div_gcd`). -/
theorem ko_dvd_mul_iff_div_gcd_dvd {k t r : ℕ} (hk : 0 < k)
    (hcop : (k / k.gcd t).Coprime (t / k.gcd t)) :
    k ∣ r * t ↔ k / k.gcd t ∣ r := by
  set g := k.gcd t with hg_def
  have hcop' : (k / g).Coprime (t / g) := by simpa [← hg_def] using hcop
  have hgk : g ∣ k := by rw [hg_def]; exact Nat.gcd_dvd_left k t
  have hgt : g ∣ t := by rw [hg_def]; exact Nat.gcd_dvd_right k t
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgk hk
  have hk_eq : k = k / g * g := (Nat.div_mul_cancel hgk).symm
  have ht_eq : t = t / g * g := (Nat.div_mul_cancel hgt).symm
  constructor
  · intro hd
    have hrt : r * t = r * (t / g) * g := by
      have h1 : t / g * g = t := Nat.div_mul_cancel hgt
      calc r * t = r * (t / g * g) := by rw [h1]
        _ = r * (t / g) * g := by ring
    have hd1 : k ∣ r * (t / g) * g := by rwa [← hrt]
    have hd2 : k / g * g ∣ r * (t / g) * g := by rwa [← hk_eq]
    have hd3 : k / g ∣ r * (t / g) := (Nat.mul_dvd_mul_iff_right hgpos).mp hd2
    exact hcop'.dvd_of_dvd_mul_right hd3
  · intro hd
    obtain ⟨c, rfl⟩ := hd
    refine ⟨c * (t / g), ?_⟩
    calc k / g * c * t
        = k / g * c * (t / g * g) := by
            have h2 : t / g * g = t := Nat.div_mul_cancel hgt
            rw [h2]
      _ = k / g * g * (c * (t / g)) := by ring
      _ = k * (c * (t / g)) := by rw [← hk_eq]

-- ============================================================
-- §5. КРИТЕРИЙ m^T = −1 ⟺ t = k/2
-- ============================================================

/-- ГЛАВНАЯ ТЕОРЕМА §31: для m ∈ O_t (0 ≤ t < k) при orderOf γ = k·T,
β^T = 1, −1 = γ^{(p−1)/2}:

    m^T = −1  ⟺  2·t = k   (⟺ t = k/2 при чётном k).

При нечётном k правой части нет — m^T = −1 невозможно. -/
theorem ko_mT_eq_neg_one_iff {p : ℕ} [Fact p.Prime] {γ β m : (ZMod p)ˣ} {k T t u : ℕ}
    (hp2 : p ≠ 2) (hkT : k * T = p - 1) (hγ : orderOf γ = k * T) (hβT : β ^ T = 1)
    (hneg : (-1 : (ZMod p)ˣ) = γ ^ ((p - 1) / 2)) (hm : m = γ ^ t * β ^ u) (ht : t < k) :
    m ^ T = -1 ↔ 2 * t = k := by
  have hp3 : 3 ≤ p := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
    · exact absurd h hp2
    · have h2 := (Fact.out : p.Prime).two_le
      omega
  have hTpos : 0 < T := by
    by_contra h0
    have hT0 : T = 0 := by omega
    rw [hT0, mul_zero] at hkT
    omega
  have hp1 : (p - 1) / 2 < k * T := by omega
  have hmT : m ^ T = γ ^ (t * T) := by
    rw [hm]
    calc (γ ^ t * β ^ u) ^ T = (γ ^ t) ^ T * (β ^ u) ^ T := mul_pow _ _ _
      _ = γ ^ (t * T) * (β ^ u) ^ T := by rw [pow_mul γ t T]
      _ = γ ^ (t * T) * β ^ (u * T) := by rw [pow_mul β u T]
      _ = γ ^ (t * T) * β ^ (T * u) := by rw [Nat.mul_comm u T]
      _ = γ ^ (t * T) * (β ^ T) ^ u := by rw [pow_mul β T u]
      _ = γ ^ (t * T) * 1 := by rw [hβT, one_pow]
      _ = γ ^ (t * T) := by rw [mul_one]
  constructor
  · intro h
    have h1 : γ ^ (t * T) = γ ^ ((p - 1) / 2) := by
      calc γ ^ (t * T) = m ^ T := hmT.symm
        _ = -1 := h
        _ = γ ^ ((p - 1) / 2) := hneg
    have h2 : t * T % (k * T) = (p - 1) / 2 % (k * T) := by
      have h := pow_inj_mod.mp h1
      rwa [hγ] at h
    have htlt : t * T < k * T := (Nat.mul_lt_mul_right hTpos).mpr ht
    rw [Nat.mod_eq_of_lt htlt, Nat.mod_eq_of_lt hp1] at h2
    have h4 : (2 * t) * T = k * T := by
      calc (2 * t) * T = 2 * (t * T) := by ring
        _ = 2 * ((p - 1) / 2) := by rw [h2]
        _ = p - 1 := by
              obtain ⟨c, hc⟩ : ∃ c, p = 2 * c + 1 :=
                Nat.odd_iff.mpr ((Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2)
              have h : p - 1 = 2 * c := by omega
              rw [h, KDelta.kd_half_two_mul c]
        _ = k * T := hkT.symm
    exact Nat.mul_right_cancel hTpos h4
  · intro h2t
    rw [hmT, hneg]
    congr 1
    have h2e : p - 1 = 2 * (t * T) := by
      rw [← hkT]
      calc k * T = (2 * t) * T := by rw [h2t]
        _ = 2 * (t * T) := by ring
    rw [h2e, KDelta.kd_half_two_mul]

/-- Форма t = k/2 (чётное k). -/
theorem ko_mT_eq_neg_one_iff_half {p : ℕ} [Fact p.Prime] {γ β m : (ZMod p)ˣ}
    {k T t u : ℕ} (hp2 : p ≠ 2) (hkT : k * T = p - 1) (hγ : orderOf γ = k * T)
    (hβT : β ^ T = 1) (hneg : (-1 : (ZMod p)ˣ) = γ ^ ((p - 1) / 2))
    (hm : m = γ ^ t * β ^ u) (ht : t < k) :
    m ^ T = -1 ↔ k % 2 = 0 ∧ t = k / 2 := by
  rw [ko_mT_eq_neg_one_iff hp2 hkT hγ hβT hneg hm ht]
  constructor
  · intro h
    have hk2 : k % 2 = 0 := by omega
    refine ⟨hk2, ?_⟩
    have h2k : 2 * (k / 2) = k := KDelta.kd_two_mul_div_two hk2
    omega
  · rintro ⟨hk2, ht2⟩
    rw [ht2]
    exact KDelta.kd_two_mul_div_two hk2

/-- Нечётное k: m^T = −1 невозможно (нет t с 2t = k). -/
theorem ko_mT_ne_neg_one_of_odd {p : ℕ} [Fact p.Prime] {γ β m : (ZMod p)ˣ} {k T t u : ℕ}
    (hp2 : p ≠ 2) (hkT : k * T = p - 1) (hγ : orderOf γ = k * T) (hβT : β ^ T = 1)
    (hneg : (-1 : (ZMod p)ˣ) = γ ^ ((p - 1) / 2)) (hm : m = γ ^ t * β ^ u) (ht : t < k)
    (hk : k % 2 = 1) : m ^ T ≠ -1 := by
  intro h
  have := (ko_mT_eq_neg_one_iff hp2 hkT hγ hβT hneg hm ht).mp h
  omega

-- ============================================================
-- §6. ВИТРИНЫ (K-ORBITS)
-- ============================================================

namespace KOrbitsWitness

/-- ord_13(2) = 12 — 2 примитивен mod 13 (g = 2). -/
theorem w13_gord : orderOf (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 13)) = 12 := by
  refine (orderOf_eq_iff (by norm_num : 0 < 12)).mpr ⟨by decide, ?_⟩
  intro m hm1 hm2
  interval_cases m <;> decide

/-- p = 13, k = 2, T = 6: m = 2 ∈ O_1 (t = 1 = k/2): 2^6 = −1 (mod 13). -/
theorem w13_m2 : (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 13)) ^ 6 = -1 := by
  decide

/-- p = 13: −1 = 2^6 (γ = 2 ∈ (ZMod 13)ˣ, (p−1)/2 = 6, k = 2). -/
theorem w13_hneg : (-1 : (ZMod 13)ˣ) =
    (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 13)) ^ ((13 - 1) / 2) := by
  decide

/-- p = 13: полный критерий m^T = −1 ⟺ t = 1 для m = 2^t·10^u (t < 2). -/
theorem w13_mT_iff (t u : ℕ) (ht : t < 2) :
    ((ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 13)) ^ t *
        (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 13)) ^ u) ^ 6 = -1 ↔
      2 * t = 2 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact ko_mT_eq_neg_one_iff (p := 13) (γ := ZMod.unitOfCoprime 2 (by norm_num))
    (β := ZMod.unitOfCoprime 10 (by norm_num)) (k := 2) (T := 6) (t := t) (u := u)
    (by norm_num) (by norm_num) w13_gord
    (by rw [← KDelta.KDeltaWitness.w13_T]; exact pow_orderOf_eq_one _)
    w13_hneg rfl ht

/-- p = 13: ×g-цикл в действии — O_0 → O_1, O_1 → O_0 (k = 2). -/
theorem w13_mul_g :
    (fun x => (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 13)) * x) ''
        ko_O (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 13))
          (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 13)) 0 6 =
      ko_O (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 13))
        (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 13)) 1 6 :=
  ko_mul_g _ _ 0 6

/-- ord_53(2) = 52 — 2 примитивен mod 53 (g = 2). -/
theorem w53_gord : orderOf (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 53)) = 52 := by
  refine (orderOf_eq_iff (by norm_num : 0 < 52)).mpr ⟨by decide, ?_⟩
  intro m hm1 hm2
  interval_cases m <;> decide

/-- p = 53, k = 4, T = 13: порядок γ^4 = 16 равен 13 (=T); ср. k_delta_rule. -/
theorem w53_gk : orderOf ((ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 53)) ^ 4) = 13 :=
  KDelta.KDeltaWitness.w53_gk

/-- p = 53: m = 4 = γ^2 ∈ O_2 (t = 2 = k/2): 4^13 = −1 (mod 53). -/
theorem w53_m4 : (ZMod.unitOfCoprime 4 (by norm_num : Nat.Coprime 4 53)) ^ 13 = -1 := by
  decide

/-- p = 53: −1 = 2^26 (γ = 2 ∈ (ZMod 53)ˣ, (p−1)/2 = 26, k = 4). -/
theorem w53_hneg : (-1 : (ZMod 53)ˣ) =
    (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 53)) ^ ((53 - 1) / 2) := by
  decide

/-- p = 53: критерий m^T = −1 ⟺ t = 2 для m = 2^t·10^u (t < 4). -/
theorem w53_mT_iff (t u : ℕ) (ht : t < 4) :
    ((ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 53)) ^ t *
        (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 53)) ^ u) ^ 13 = -1 ↔
      2 * t = 4 := by
  haveI : Fact (Nat.Prime 53) := ⟨by norm_num⟩
  exact ko_mT_eq_neg_one_iff (p := 53) (γ := ZMod.unitOfCoprime 2 (by norm_num))
    (β := ZMod.unitOfCoprime 10 (by norm_num)) (k := 4) (T := 13) (t := t) (u := u)
    (by norm_num) (by norm_num) w53_gord
    (by rw [← KDelta.KDeltaWitness.w53_T]; exact pow_orderOf_eq_one _)
    w53_hneg rfl ht

/-- p = 103, k = 3 (нечётное k): m = 2 ∈ O_t, но m^34 ≠ −1 (нет t с 2t = 3). -/
theorem w103_m2 : (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 103)) ^ 34 ≠ -1 := by
  decide

end KOrbitsWitness

-- ============================================================
-- §7. TODO: ТОЧНЫЕ ЦЕЛИ (без заглушек)
-- ============================================================

/-!
### TODO-1 (gcd-форма периода ×m)

Период обхода орбит под ×m (m ∈ O_t) равен k/gcd(k,t): в файле доказано
`ko_chain_coset_eq_iff` (O_{j+r·t} = O_j ⟺ k | r·t) и арифметика
`ko_dvd_mul_iff_div_gcd_dvd` (k | r·t ⟺ k/gcd(k,t) | r — при гипотезе
взаимной простоты k/gcd(k,t) и t/gcd(k,t), которую даёт mathlib-факт
`Nat.coprime_div_gcd_div_gcd`). Сводная цель:

  `ko_chain_period (hk : 0 < k) … :
      ko_O γ β (j + r * t) T = ko_O γ β j T ↔ k / k.gcd t ∣ r`

(собирается из двух лемм + `Nat.coprime_div_gcd_div_gcd`; точное имя
гипотезы у этой леммы mathlib уточнить при сборке — в файле
`Mathlib/Data/Nat/GCD/Basic.lean`.)

### TODO-2 (цифровые цепочки ×m на уровне периодов)

×m переводит период орбиты O_j в период орбиты O_{j+t} (цифровая версия
действия §4): для m = g^t·b^u ⊆ числителей

  `ko_digits_chain (hm : m % p ∈ …) (n) : period (m·n mod p) = period (n) сдвинут на u`,
  `ko_orbit_index_mul : oc_orbit p b (m·n mod p) T = oc_orbit p b (g^t mod p · n mod p) T`

Требуется связка `oc_in_orbit`/`oc_orbit_eq_of_shift` (orbit_classes.lean) с
умножением на m — ср. `ko_mul_mem` (теоремный слой уже готов).

### TODO-3 (fold-случаи, п.35 плана — открытая проблема)

Равенство сумм/спектров разных орбит (p=103: S_j равны у всех 3 орбит) —
критерий НЕ известен; в Lean не берём (research-задача).

### TODO-4 (X-инварианты, п.32 плана)

X(m·n) для m ∈ O_t: при чётном T X инвариантна по сдвигу внутри орбиты с
точностью до знака (−1)^{u} — отдельный файл (машинерия знакопеременных сумм).
-/

end KOrbits
