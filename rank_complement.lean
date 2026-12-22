import Mathlib
import midy_general
import orbit_symmetry

/-!
# rank_complement.lean — ОБЩАЯ АНТИСИММЕТРИЯ РАНГОВ ПЕРИОДА (комплемент Миди → ранги)

(продолжение px6_lean.lean §13: там rankOf/антисимметрия rank(i+3)=7−rank i
только для T=6 и шести цифр формулы; здесь — для ПРОИЗВОЛЬНОГО чётного
T = 2m и произвольной период-функции d.)

МАТЕМАТИКА. Ранг цифры в rankDigit-стиле:
    rank_i = 1 + #{j < T : d_j < d_i}.
Пусть период имеет чётную длину T = 2m и цифры поразрядно комплементарны:
    d_{j+m} = (b−1) − d_j  (0 ≤ j < m)          (обобщённый Миди)
и все цифры d_0..d_{T−1} попарно различны. Тогда
    rank(d_{(i+m) mod T}) = T + 1 − rank(d_i)   (для любого i < T).
Доказательство: d_{(j+m) mod T} = (b−1)−d_j для ВСЕХ j < T (комплемент-цикл:
для j ≥ m — дважды применённый комплемент с инволюцией x ↦ b−1−x). Сдвиг
j ↦ (j+m) mod T — биекция {0..T−1} (rc_sum_cyclic — та же механика, что
ur_sum_cyclic в unfolded_reverse.lean), поэтому
    #{j < T : d_j < d_{(i+m) mod T}}
      = #{j < T : (b−1)−d_j < (b−1)−d_i}          (реиндексация + комплемент)
      = #{j < T : d_i < d_j}                       (комплемент меняет порядок)
      = T − 1 − #{j < T : d_j < d_i}               (различность цифр)
и rank_{(i+m) mod T} = 1 + (T−1−#{<}) = T+1−rank_i. ✓

ФОРМАЛИЗАЦИЯ (namespace RankComplement, префикс rc_; самодостаточная механика
переиндексации скопирована из unfolded_reverse.lean: rc_sum_cyclic ↔ ur_sum_cyclic,
rc_card_filter_sum ↔ ur_card_filter_sum). Всё на ℕ; доказано БЕЗ sorry:
  * rc_rank        — def: ранг (rankDigit-стиль, обобщение rankOf из px6 §13);
  * rc_sum_cyclic  — циклическая переиндексация Σ_j G((j+s)%T) = Σ_j G j;
  * rc_comp_cycle  — комплемент-цикл: d((j+m)%T) = (b−1)−d_j для всех j < T
                     (из поразрядного комплемента d_{j+m} = b−1−d_j, j<m, и
                     ограниченности цифр d_j ≤ b−1);
  * rc_lt_add_gt   — #{<} + #{>} = T−1 при попарно различных цифрах;
  * rc_rank_complement — ГЛАВНАЯ: rc_rank d T ((i+m)%T) = T+1−rc_rank d T i;
  * rc_rank_complement_low/high — двухветвевая форма (i<m / m≤i);
  * rc_witness_7_* — свидетель 1/7 в базе 10 (цифры 142857, T=6, m=3):
                     ранг 8-ки на позиции 3 равен 6 = 7 − ранг 1-цы;
  * rc_os_d_rank_complement — применение к РЕАЛЬНЫМ цифрам периода 1/P
                     (9-симметрия OrbitSymmetry.os_nine_sym даёт hcomp);
  * rc_mg_rank_complement — применение к ПРОИЗВОЛЬНОМУ n-периоду n/P
                     (поразрядный комплемент MidyGeneral.mg_complement).
Гипотезы (минимальные, ℕ-уровень): hT: T = 2m; hcomp: поразрядный комплемент
первой половины; hle: цифры ≤ b−1; hdist: попарная различность цифр периода
(для реальных цифр не следует из периодичности: 1/13 в базе 4: 0,1,0,3,2,3 —
дубликаты; см. комментарий в witness-секции).
-/

namespace RankComplement

-- ============================================================
-- 1. РАНГ ЦИФРЫ (rankDigit-стиль) и механика переиндексации
-- ============================================================

/-- Ранг цифры d_i среди первых T цифр период-функции d:
rk i = 1 + #{j < T : d_j < d_i} (1-based «какой по счёту наименьший»;
обобщение rankOf из px6_lean.lean §13 на произвольный период T). -/
def rc_rank (d : ℕ → ℕ) (T : ℕ) (i : ℕ) : ℕ :=
  1 + ((Finset.range T).filter (fun j => d j < d i)).card

/-- Кардинал фильтра как сумма индикаторов. -/
lemma rc_card_filter_sum (s : Finset ℕ) (q : ℕ → Prop) [DecidablePred q] :
    (s.filter q).card = ∑ a ∈ s, (if q a then 1 else 0) := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- Каст остатка в ZMod: ((a % n : ℕ) : ZMod n) = (a : ZMod n). -/
lemma rc_zmod_mod_natCast (n a : ℕ) : ((a % n : ℕ) : ZMod n) = (a : ZMod n) := by
  exact (ZMod.natCast_eq_natCast_iff (a % n) a n).mpr (Nat.mod_modEq a n)

/-- Инъективность сдвига с wrap-ом: (i+s) mod T = (j+s) mod T, i,j < T ⟹ i = j. -/
lemma rc_add_mod_inj (T s : ℕ) {i j : ℕ} (hi : i < T) (hj : j < T)
    (h : (i + s) % T = (j + s) % T) : i = j := by
  have hcast : ((i + s) % T : ZMod T) = ((j + s) % T : ZMod T) :=
    congrArg (fun x : ℕ => (x : ZMod T)) h
  have h1 : ((i + s) : ZMod T) = ((j + s) : ZMod T) := by
    simpa [rc_zmod_mod_natCast] using hcast
  have h1' : (i : ZMod T) + (s : ZMod T) = (j : ZMod T) + (s : ZMod T) := by
    simpa [Nat.cast_add] using h1
  have h2 : (i : ZMod T) = (j : ZMod T) := add_right_cancel h1'
  have hmod : i ≡ j [MOD T] := (ZMod.natCast_eq_natCast_iff i j T).mp h2
  exact Nat.ModEq.eq_of_lt_of_lt hmod hi hj

/-- Циклическая переиндексация: i ↦ (i+s) mod T — биекция range T:
Σ_{i<T} G ((i+s) % T) = Σ_{j<T} G j.
[механика: unfolded_reverse.lean ur_sum_cyclic, rc=0] -/
lemma rc_sum_cyclic (T s : ℕ) (G : ℕ → ℕ) (hTpos : 0 < T) :
    (∑ i ∈ Finset.range T, G ((i + s) % T)) = ∑ j ∈ Finset.range T, G j := by
  classical
  exact Finset.sum_bij (s := Finset.range T) (t := Finset.range T)
    (f := fun i : ℕ => G ((i + s) % T)) (g := G)
    (fun i hi => (i + s) % T)
    (by
      intro i hi
      exact Finset.mem_range.mpr (Nat.mod_lt (i + s) hTpos))
    (by
      intro i hi j hj h
      exact rc_add_mod_inj T s (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h)
    (by
      intro j hj
      let S : Finset ℕ := (Finset.range T).image (fun a : ℕ => (a + s) % T)
      have hSsub : S ⊆ Finset.range T := by
        intro y hy
        rw [Finset.mem_image] at hy
        rcases hy with ⟨a, ha, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt (a + s) hTpos)
      have hInj : Set.InjOn (fun a : ℕ => (a + s) % T) (Finset.range T : Set ℕ) := by
        intro a ha b hb h
        exact rc_add_mod_inj T s (Finset.mem_range.mp (by simpa using ha))
          (Finset.mem_range.mp (by simpa using hb)) h
      have hcardS : S.card = T := by
        unfold S
        exact (Finset.card_image_of_injOn hInj).trans (Finset.card_range T)
      have hEq : S = Finset.range T := by
        exact Finset.eq_of_subset_of_card_le hSsub (by rw [Finset.card_range, hcardS])
      have hjS : j ∈ S := by simpa [hEq] using hj
      rw [Finset.mem_image] at hjS
      rcases hjS with ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩)
    (by
      intro i hi
      rfl)

-- ============================================================
-- 2. АРИФМЕТИКА КОМПЛЕМЕНТА: инволюция и обращение порядка
-- ============================================================

/-- Инволюция комплемента на [0, c]: c − (c − x) = x при x ≤ c. -/
lemma rc_sub_sub_cancel {x c : ℕ} (h : x ≤ c) : c - (c - x) = x := by
  omega

/-- Комплемент x ↦ u−x на [0, u] меняет порядок: (u−x < u−y) ⟺ y < x. -/
lemma rc_sub_lt_iff {u x y : ℕ} (hx : x ≤ u) (hy : y ≤ u) : (u - x < u - y ↔ y < x) := by
  constructor
  · intro h
    have hz : ((u - x : ℕ) : ℤ) < ((u - y : ℕ) : ℤ) := by exact_mod_cast h
    rw [Nat.cast_sub hx, Nat.cast_sub hy] at hz
    have hyx : (y : ℤ) < (x : ℤ) := by linarith
    exact_mod_cast hyx
  · intro h
    have hz : ((y : ℕ) : ℤ) < ((x : ℕ) : ℤ) := by exact_mod_cast h
    have hlt : ((u : ℤ) - (x : ℤ)) < ((u : ℤ) - (y : ℤ)) := by linarith
    have hz2 : ((u - x : ℕ) : ℤ) < ((u - y : ℕ) : ℤ) := by
      rwa [Nat.cast_sub hx, Nat.cast_sub hy]
    exact_mod_cast hz2

/-- Редукция индекса i+m по модулю T = 2m при m ≤ i < T: (i+m)%T = i−m. -/
lemma rc_mod_add_m_of_ge (T m : ℕ) (hT : T = 2 * m) {i : ℕ} (hm : m ≤ i)
    (hi : i < T) : (i + m) % T = i - m := by
  have hsub : i - m + T = i + m := by omega
  have hlt : i - m < T := by omega
  calc
    (i + m) % T = (i - m + T) % T := by rw [hsub]
    _ = (i - m) % T := by
      rw [Nat.add_mod, Nat.mod_self]
      simp
    _ = i - m := Nat.mod_eq_of_lt hlt

/-- КОМПЛЕМЕНТ-ЦИКЛ: из поразрядного комплемента первой половины периода
(d_{j+m} = (b−1)−d_j для j < m) и ограниченности цифр (d_j ≤ b−1) получаем
комплемент на ВСЕЙ длине периода: d_{c(j)} = (b−1)−d_j, c(j) = (j+m)%T.
Для j ≥ m: d_j = (b−1)−d_{j−m} (комплемент на позиции j−m < m) и
(b−1)−d_j = (b−1)−((b−1)−d_{j−m}) = d_{j−m} (инволюция) = d_{(j+m)%T}. -/
lemma rc_comp_cycle {d : ℕ → ℕ} {T B m : ℕ} (hT : T = 2 * m)
    (hcomp : ∀ j, j < m → d (j + m) = (B - 1) - d j)
    (hle : ∀ j, j < T → d j ≤ B - 1) :
    ∀ j, j < T → d ((j + m) % T) = (B - 1) - d j := by
  intro j hj
  by_cases hjm : j < m
  · have hmod : (j + m) % T = j + m := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    exact hcomp j hjm
  · have hmj : m ≤ j := by omega
    have hjmm : j - m < m := by omega
    have hltT : j - m < T := by omega
    have hmod : (j + m) % T = j - m := rc_mod_add_m_of_ge T m hT hmj hj
    rw [hmod]
    have h1 : d j = (B - 1) - d (j - m) := by
      have hc := hcomp (j - m) hjmm
      simpa [Nat.sub_add_cancel hmj] using hc
    calc
      d (j - m) = (B - 1) - ((B - 1) - d (j - m)) :=
        (rc_sub_sub_cancel (hle (j - m) hltT)).symm
      _ = (B - 1) - d j := by rw [h1]

-- ============================================================
-- 3. СЧЁТ: #{j<T : d_j < d_i} + #{j<T : d_i < d_j} = T − 1 (различность)
-- ============================================================

/-- При попарно различных цифрах d_0..d_{T−1} счётчики «меньше» и «больше»
в сумме дают T−1: для j ≠ i ровно одно из d_j < d_i, d_i < d_j истинно,
а j = i не даёт вклада. -/
lemma rc_lt_add_gt {d : ℕ → ℕ} {T i : ℕ}
    (hdist : ∀ j k, j < T → k < T → j ≠ k → d j ≠ d k) (hi : i < T) :
    (∑ j ∈ Finset.range T, (if d j < d i then 1 else 0)) +
      (∑ j ∈ Finset.range T, (if d i < d j then 1 else 0)) = T - 1 := by
  classical
  calc
    (∑ j ∈ Finset.range T, (if d j < d i then 1 else 0)) +
        (∑ j ∈ Finset.range T, (if d i < d j then 1 else 0))
        = ∑ j ∈ Finset.range T, ((if d j < d i then 1 else 0) + (if d i < d j then 1 else 0)) := by
            rw [Finset.sum_add_distrib]
    _ = ∑ j ∈ Finset.range T, (if j = i then 0 else 1) := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hji : j = i
            · subst j
              simp
            · have hdi : d j ≠ d i := hdist j i (Finset.mem_range.mp hj) hi hji
              rcases lt_or_gt_of_ne hdi with hlt | hgt
              · have hnd : ¬ d i < d j := by omega
                simp [hlt, hnd, hji]
              · have hnd : ¬ d j < d i := by omega
                simp [hgt, hnd, hji]
    _ = T - 1 := by
            have hf : (Finset.range T).filter (fun j : ℕ => j ≠ i) = (Finset.range T).erase i := by
              ext x
              simp [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
              tauto
            calc
              (∑ j ∈ Finset.range T, (if j = i then 0 else 1))
                  = ∑ j ∈ Finset.range T, (if j ≠ i then 1 else 0) := by
                      apply Finset.sum_congr rfl
                      intro j hj
                      by_cases hji : j = i <;> simp [hji]
              _ = ((Finset.range T).filter (fun j : ℕ => j ≠ i)).card := by
                      exact Finset.sum_boole (fun j : ℕ => j ≠ i) (Finset.range T)
              _ = T - 1 := by
                      rw [hf, Finset.card_erase_of_mem (Finset.mem_range.mpr hi), Finset.card_range]

-- ============================================================
-- 4. ГЛАВНАЯ ТЕОРЕМА: АНТИСИММЕТРИЯ РАНГОВ ПРИ КОМПЛЕМЕНТЕ ЦИФР
-- ============================================================

/-- ОБЩАЯ АНТИСИММЕТРИЯ РАНГОВ ПЕРИОДА (rankDigit-стиль, T = 2m):
если d_{j+m} = (b−1) − d_j для j < m (поразрядный комплемент — следствие
обобщённого Миди), цифры d_0..d_{T−1} ≤ b−1 и попарно различны, то
    rank(d_{(i+m) mod T}) = T + 1 − rank(d_i)   (для любого i < T).
Доказательство: комплемент-цикл (rc_comp_cycle) + циклическая переиндексация
j ↦ (j+m)%T (rc_sum_cyclic): #{j : d_j < d_{c(i)}} = #{j : d_i < d_j}
(комплемент обращает порядок) = T−1−#{j : d_j < d_i} (rc_lt_add_gt). -/
theorem rc_rank_complement {d : ℕ → ℕ} {T B m : ℕ} {i : ℕ} (hT : T = 2 * m)
    (hcomp : ∀ j, j < m → d (j + m) = (B - 1) - d j)
    (hle : ∀ j, j < T → d j ≤ B - 1)
    (hdist : ∀ j k, j < T → k < T → j ≠ k → d j ≠ d k) (hi : i < T) :
    rc_rank d T ((i + m) % T) = T + 1 - rc_rank d T i := by
  classical
  have hTpos : 0 < T := lt_of_le_of_lt (Nat.zero_le i) hi
  have hcc : ∀ j : ℕ, j < T → d ((j + m) % T) = (B - 1) - d j :=
    rc_comp_cycle (T := T) (B := B) (m := m) hT hcomp hle
  have hX : d ((i + m) % T) = (B - 1) - d i := hcc i hi
  let slt : ℕ := ∑ j ∈ Finset.range T, (if d j < d i then 1 else 0)
  let sgt : ℕ := ∑ j ∈ Finset.range T, (if d i < d j then 1 else 0)
  have hpair : slt + sgt = T - 1 := by
    dsimp [slt, sgt]
    exact rc_lt_add_gt (d := d) (T := T) (i := i) hdist hi
  have hgt : sgt = (T - 1) - slt := by omega
  have hsle : slt ≤ T - 1 := by omega
  have hcnt : ((Finset.range T).filter (fun j => d j < d ((i + m) % T))).card = (T - 1) - slt := by
    calc
      ((Finset.range T).filter (fun j => d j < d ((i + m) % T))).card
          = ∑ j ∈ Finset.range T, (if d j < d ((i + m) % T) then 1 else 0) := by
              exact rc_card_filter_sum (Finset.range T) (fun j => d j < d ((i + m) % T))
      _ = ∑ j ∈ Finset.range T, (if d j < (B - 1) - d i then 1 else 0) := by
              apply Finset.sum_congr rfl
              intro j hj
              exact congrArg (fun y : ℕ => (if d j < y then 1 else 0)) hX
      _ = ∑ j ∈ Finset.range T, (if d ((j + m) % T) < (B - 1) - d i then 1 else 0) := by
              exact (rc_sum_cyclic T m (fun u : ℕ => if d u < (B - 1) - d i then 1 else 0) hTpos).symm
      _ = ∑ j ∈ Finset.range T, (if (B - 1) - d j < (B - 1) - d i then 1 else 0) := by
              apply Finset.sum_congr rfl
              intro j hj
              exact congrArg (fun y : ℕ => if y < (B - 1) - d i then 1 else 0)
                (hcc j (Finset.mem_range.mp hj))
      _ = ∑ j ∈ Finset.range T, (if d i < d j then 1 else 0) := by
              apply Finset.sum_congr rfl
              intro j hj
              exact if_congr (rc_sub_lt_iff (u := B - 1) (x := d j) (y := d i)
                (hle j (Finset.mem_range.mp hj)) (hle i hi)) rfl rfl
      _ = sgt := by dsimp [sgt]
      _ = (T - 1) - slt := hgt
  calc
    rc_rank d T ((i + m) % T) = 1 + (T - 1 - slt) := by
        unfold rc_rank
        rw [hcnt]
    _ = T + 1 - (1 + slt) := by omega
    _ = T + 1 - rc_rank d T i := by
        have hr : rc_rank d T i = 1 + slt := by
          unfold rc_rank
          dsimp [slt]
          exact congrArg (fun z : ℕ => 1 + z)
            (rc_card_filter_sum (Finset.range T) (fun j => d j < d i))
        rw [hr]

-- ============================================================
-- 5. ДВУХВЕТВЕВАЯ ФОРМА (индекс комплемента без mod)
-- ============================================================

/-- Ветвь i < m: индекс комплемента i+m лежит в периоде, и
rank(d_{i+m}) = (T+1) − rank(d_i). -/
theorem rc_rank_complement_low {d : ℕ → ℕ} {T B m : ℕ} {i : ℕ} (hT : T = 2 * m)
    (hcomp : ∀ j, j < m → d (j + m) = (B - 1) - d j)
    (hle : ∀ j, j < T → d j ≤ B - 1)
    (hdist : ∀ j k, j < T → k < T → j ≠ k → d j ≠ d k) (hi : i < m) :
    rc_rank d T (i + m) = T + 1 - rc_rank d T i := by
  have him : i < T := by omega
  have h := rc_rank_complement (d := d) (T := T) (B := B) (m := m) (i := i)
    hT hcomp hle hdist him
  have hmod : (i + m) % T = i + m := Nat.mod_eq_of_lt (by omega)
  rwa [hmod] at h

/-- Ветвь m ≤ i: комплемент позиции i — это i−m (i = (i−m)+m), и
rank(d_{i−m}) = (T+1) − rank(d_i). -/
theorem rc_rank_complement_high {d : ℕ → ℕ} {T B m : ℕ} {i : ℕ} (hT : T = 2 * m)
    (hcomp : ∀ j, j < m → d (j + m) = (B - 1) - d j)
    (hle : ∀ j, j < T → d j ≤ B - 1)
    (hdist : ∀ j k, j < T → k < T → j ≠ k → d j ≠ d k) (hi0 : m ≤ i) (hi : i < T) :
    rc_rank d T (i - m) = T + 1 - rc_rank d T i := by
  have h := rc_rank_complement (d := d) (T := T) (B := B) (m := m) (i := i)
    hT hcomp hle hdist hi
  have hmod : (i + m) % T = i - m := rc_mod_add_m_of_ge T m hT hi0 hi
  rwa [hmod] at h

-- ============================================================
-- 6. СВИДЕТЕЛЬ: период 1/7 в базе 10 (цифры 1 4 2 8 5 7, T = 6, m = 3,
--    b = 10: комплемент 9−x: 1↔8, 4↔5, 2↔7)
-- ============================================================

/-- Цифры периода 1/7 в базе 10: d = 142857 (значения при i ≥ 6 не участвуют
в rc_rank d 6 — период длины T = 6). -/
def rc_digits_7 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 2
  | 3 => 8
  | 4 => 5
  | 5 => 7
  | _ => 0

/-- Ранг цифры на позиции 0 (цифра 1): 1 — наименьшая. -/
theorem rc_witness_7_rank_zero : rc_rank rc_digits_7 6 0 = 1 := by
  decide

/-- Ранг цифры на позиции 3 (цифра 8): 6 — наибольшая (1+4+2+5+7 = 5 меньших). -/
theorem rc_witness_7_rank_three : rc_rank rc_digits_7 6 3 = 6 := by
  decide

/-- Цифры комплементарны: d_3 = 8 = 9 − d_0 = 9 − 1. -/
theorem rc_witness_7_complement : rc_digits_7 3 = (10 - 1) - rc_digits_7 0 := by
  decide

/-- СВИДЕТЕЛЬ антисимметрии рангов (mod-форма, i = 0): для периода 1/7 в базе
10 (T = 6 = 2·3) ранг цифры на позиции (0+3)%6 = 3 равен T+1−rank_0 = 7−1. -/
theorem rc_witness_7_rank_complement :
    rc_rank rc_digits_7 6 ((0 + 3) % 6) = 6 + 1 - rc_rank rc_digits_7 6 0 := by
  have hcomp : ∀ j, j < 3 → rc_digits_7 (j + 3) = (10 - 1) - rc_digits_7 j := by
    intro j hj
    interval_cases j <;> decide
  have hle : ∀ j, j < 6 → rc_digits_7 j ≤ 10 - 1 := by
    intro j hj
    interval_cases j <;> decide
  have hdist : ∀ j k, j < 6 → k < 6 → j ≠ k → rc_digits_7 j ≠ rc_digits_7 k := by
    intro j k hj hk hne
    have hj' : j ∈ Finset.range 6 := Finset.mem_range.mpr hj
    have hk' : k ∈ Finset.range 6 := Finset.mem_range.mpr hk
    fin_cases hj' <;> fin_cases hk' <;> simp [rc_digits_7] at hne ⊢
  exact rc_rank_complement (d := rc_digits_7) (T := 6) (B := 10) (m := 3) (i := 0)
    (by norm_num) hcomp hle hdist (by norm_num)

/-- Свидетель в позиционной форме (без mod): rc_rank d 6 3 = 7 − rc_rank d 6 0.
(напоминание: rank(d_3 = 8) = 6, rank(d_0 = 1) = 1, 6 = 7−1 — ср. px6 §13:
rank(i+3) = 7−rank i при T=6.) -/
theorem rc_witness_7_rank_complement_pos :
    rc_rank rc_digits_7 6 3 = 6 + 1 - rc_rank rc_digits_7 6 0 := by
  have h := rc_witness_7_rank_complement
  norm_num at h
  exact h

-- ============================================================
-- 7. ПРИМЕНЕНИЕ К РЕАЛЬНЫМ ЦИФРАМ ПЕРИОДА 1/P (OrbitSymmetry.os_d)
--    (комплемент цифр — теорема H: os_nine_sym, b^{T/2} ≡ −1 mod P)
-- ============================================================

/-- Цифра периода 1/p ограничена: os_d p b i ≤ b−1 (0 < b, 0 < p). -/
lemma rc_os_d_le (p b i : ℕ) (hb : 0 < b) (hp : 0 < p) :
    OrbitSymmetry.os_d p b i ≤ b - 1 := by
  have hd : OrbitSymmetry.os_d p b i < b := by
    unfold OrbitSymmetry.os_d
    have hrm : OrbitSymmetry.os_r p b i < p := OrbitSymmetry.os_r_lt p b i hp
    have hb1 : b * OrbitSymmetry.os_r p b i < b * p := (Nat.mul_lt_mul_left hb).mpr hrm
    have hb2 : b * OrbitSymmetry.os_r p b i < p * b := by simpa [Nat.mul_comm] using hb1
    exact Nat.div_lt_of_lt_mul hb2
  omega

/-- ПРИМЕНЕНИЕ (2): антисимметрия рангов реальных цифр периода 1/P (P простое,
gcd(b,P)=1, T = ord_P(b) = 2m — чётный порядок). Теорема H (os_nine_sym:
b^m ≡ −1 (mod P) ⟹ d_{i+m} = b−1−d_i) даёт поразрядный комплемент, откуда
rc_rank (os_d p b) T ((i+m)%T) = T+1 − rc_rank (os_d p b) T i при попарно
различных цифрах периода (hdist — существенная гипотеза: для реальных цифр
она НЕ следует из одной лишь периодичности, ср. 1/13 в базе 4: 0,1,0,3,2,3). -/
theorem rc_os_d_rank_complement (p b T m i : ℕ) [Fact p.Prime]
    (hcop : Nat.Coprime b p) (hb1 : 0 < b) (hord : orderOf (b : ZMod p) = T)
    (hT : T = 2 * m) (hpos : 0 < m)
    (hdist : ∀ j k, j < T → k < T → j ≠ k →
      OrbitSymmetry.os_d p b j ≠ OrbitSymmetry.os_d p b k) (hi : i < T) :
    rc_rank (OrbitSymmetry.os_d p b) T ((i + m) % T) =
      T + 1 - rc_rank (OrbitSymmetry.os_d p b) T i := by
  have hp : 0 < p := by
    have h2 : 2 ≤ p := Nat.Prime.two_le (Fact.out : p.Prime)
    omega
  have hcomp : ∀ j, j < m → OrbitSymmetry.os_d p b (j + m) = (b - 1) - OrbitSymmetry.os_d p b j := by
    intro j hj
    have hjm : j + m < T := by omega
    exact OrbitSymmetry.os_nine_sym p b T m hcop hb1 hord hT hpos hjm
  have hle : ∀ j, j < T → OrbitSymmetry.os_d p b j ≤ b - 1 := by
    intro j hj
    exact rc_os_d_le p b j hb1 hp
  exact rc_rank_complement (d := OrbitSymmetry.os_d p b) (T := T) (B := b) (m := m) (i := i)
    hT hcomp hle hdist hi

-- ============================================================
-- 8. ПРИМЕНЕНИЕ К ПРОИЗВОЛЬНОМУ n-ПЕРИОДУ n/P (MidyGeneral.mg_d)
--    (поразрядный комплемент — mg_complement; посылка hres/r_{m+i} = p−r_i
--    следует из b^m ≡ −1 (mod p) через mg_rest_half)
-- ============================================================

/-- ПРИМЕНЕНИЕ (3): антисимметрия рангов периода ЛЮБОЙ дроби n/p при
комплементарных остатках r_{m+j} = p − r_j (обобщённый Миди, midy_general):
mg_complement выводит поразрядный комплемент цифр d_{m+j} = (b−1)−d_j
(mg_digit_le даёт ограниченность), и главная теорема даёт
rank(d_{(i+m) mod T}) = T+1 − rank(d_i), T = 2m (hdist — как выше). -/
theorem rc_mg_rank_complement (p b n m i : ℕ) (hb : 0 < b) (hp : 0 < p)
    (hres : ∀ j, j < m → MidyGeneral.mg_r p b n (m + j) = p - MidyGeneral.mg_r p b n j)
    (hpos : ∀ j, j < m + 1 → 0 < MidyGeneral.mg_r p b n j)
    (hdist : ∀ j k, j < 2 * m → k < 2 * m → j ≠ k →
      MidyGeneral.mg_d p b n j ≠ MidyGeneral.mg_d p b n k) (hi : i < 2 * m) :
    rc_rank (MidyGeneral.mg_d p b n) (2 * m) ((i + m) % (2 * m)) =
      2 * m + 1 - rc_rank (MidyGeneral.mg_d p b n) (2 * m) i := by
  have hcomp : ∀ j, j < m → MidyGeneral.mg_d p b n (j + m) = (b - 1) - MidyGeneral.mg_d p b n j := by
    intro j hj
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (MidyGeneral.mg_complement p b n m hb hp hres hpos j hj)
  have hle : ∀ j, j < 2 * m → MidyGeneral.mg_d p b n j ≤ b - 1 := by
    intro j hj
    exact MidyGeneral.mg_digit_le p b n j hb hp
  exact rc_rank_complement (d := MidyGeneral.mg_d p b n) (T := 2 * m) (B := b) (m := m) (i := i)
    (by rfl) hcomp hle hdist hi

end RankComplement
