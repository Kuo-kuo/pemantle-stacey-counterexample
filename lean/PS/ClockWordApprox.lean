import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-! Reading chronological labels from grid counts. The decoder only uses
the occupied bin-label pairs. All statements here are deterministic. -/
namespace PS.ClockWordApprox

open Filter
open scoped Topology

variable {A B : Type*}

noncomputable def index (d x : ℝ) : ℤ := ⌈x/d⌉

theorem index_eq_iff {d x : ℝ} (hd : 0 < d) (j : ℤ) :
    index d x = j ↔ ((j:ℝ)-1)*d < x ∧ x ≤ (j:ℝ)*d := by
  rw [index, le_antisymm_iff, Int.ceil_le, Int.le_ceil_iff,
    div_le_iff₀ hd, lt_div_iff₀ hd]
  exact and_comm

theorem index_strict {d x y : ℝ} (hd : 0 < d) (h : d ≤ y-x) :
    index d x < index d y := by
  have hxy : x/d+1 ≤ y/d := by
    rw [le_div_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne', one_mul]
    linarith
  have hm := Int.ceil_mono hxy
  rw [Int.ceil_add_one] at hm
  exact (Int.lt_add_one_iff.mpr (le_refl (index d x))).trans_le hm

/-- Finite lists of times have a positive lower bound on all their positive
pair gaps. The bound can depend on the realized list. -/
theorem finite_gap (w : List (ℝ × A)) :
    ∃ e > (0:ℝ), ∀ x ∈ w, ∀ y ∈ w, x.1 < y.1 → e ≤ y.1-x.1 := by
  classical
  let P := (w.toFinset ×ˢ w.toFinset).filter (fun p => p.1.1 < p.2.1)
  let D := P.image (fun p => p.2.1-p.1.1)
  by_cases hD : D.Nonempty
  · refine ⟨D.min' hD, ?_, ?_⟩
    · obtain ⟨p,hp,he⟩ := Finset.mem_image.mp (Finset.min'_mem D hD)
      rw [← he]
      exact sub_pos.mpr (Finset.mem_filter.mp hp).2
    · intro x hx y hy hxy
      have hp : (x,y) ∈ P :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hx, List.mem_toFinset.mpr hy⟩, hxy⟩
      exact Finset.min'_le D _ (Finset.mem_image_of_mem _ hp)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx y hy hxy
    have hp : (x,y) ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hx, List.mem_toFinset.mpr hy⟩, hxy⟩
    exact (hD ⟨_, Finset.mem_image_of_mem _ hp⟩).elim

theorem sufficiently_fine (w : List (ℝ × A))
    (hw : w.Pairwise (fun a b => a.1 < b.1)) :
    ∃ e > (0:ℝ), ∀ d, 0 < d → d ≤ e →
      (w.map (fun p => (index d p.1,p.2))).Pairwise (fun a b => a.1 < b.1) := by
  obtain ⟨e,he,hgap⟩ := finite_gap w
  refine ⟨e,he,fun d hd hde => List.pairwise_map.mpr ?_⟩
  apply hw.imp_of_mem
  intro x y hx hy hxy
  exact index_strict hd (hde.trans (hgap x hx y hy hxy))

theorem dyadic_eventually_fine (w : List (ℝ × A))
    (hw : w.Pairwise (fun a b => a.1 < b.1)) :
    ∀ᶠ k : ℕ in atTop,
      (w.map (fun p => (index ((1/2:ℝ)^k) p.1,p.2))).Pairwise (fun a b => a.1 < b.1) := by
  obtain ⟨e,he,hf⟩ := sufficiently_fine w hw
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  filter_upwards [hlim.eventually_lt_const he] with k hk
  exact hf _ (pow_pos (by norm_num) _) hk.le

variable [LinearOrder B]

def gridValid (c : B → A → ℕ) (v : List (B × A)) : Prop :=
  v.Pairwise (fun a b => a.1 < b.1) ∧ ∀ p, p ∈ v ↔ 0 < c p.1 p.2

theorem gridValid_unique {c : B → A → ℕ} {v w : List (B × A)}
    (hv : gridValid c v) (hw : gridValid c w) : v = w := by
  let R : (B × A) → (B × A) → Prop := fun a b => a.1 < b.1
  letI : IsAntisymm (B × A) R := ⟨fun _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim⟩
  letI : IsIrrefl (B × A) R := ⟨fun x h => (lt_irrefl x.1) h⟩
  exact List.Sorted.eq_of_mem_iff (r := R) hv.1 hw.1
    (fun x => (hv.2 x).trans (hw.2 x).symm)

noncomputable def readCounts (c : B → A → ℕ) : List A := by
  classical
  exact if h : ∃ v, gridValid c v then h.choose.map Prod.snd else []

theorem readCounts_exact {c : B → A → ℕ} {v : List (B × A)}
    (hv : gridValid c v) : readCounts c = v.map Prod.snd := by
  classical
  have h : ∃ z, gridValid c z := ⟨v,hv⟩
  rw [readCounts, dif_pos h, gridValid_unique h.choose_spec hv]

def listCounts [DecidableEq A] (v : List (B × A)) (i : B) (e : A) : ℕ := v.count (i,e)

theorem readCounts_list [DecidableEq A] (v : List (B × A))
    (hv : v.Pairwise (fun a b => a.1 < b.1)) :
    readCounts (listCounts v) = v.map Prod.snd := by
  apply readCounts_exact
  exact ⟨hv, fun p => List.count_pos_iff.symm⟩

/-- Once the mesh is sufficiently fine, the grid count vector recovers the
chronological labels exactly, not just in distribution. -/
theorem dyadic_eventually_read [DecidableEq A] (w : List (ℝ × A))
    (hw : w.Pairwise (fun a b => a.1 < b.1)) :
    ∀ᶠ k : ℕ in atTop,
      readCounts (listCounts (w.map (fun p => (index ((1/2:ℝ)^k) p.1,p.2)))) =
        w.map Prod.snd := by
  filter_upwards [dyadic_eventually_fine w hw] with k hk
  rw [readCounts_list _ hk, List.map_map]
  rfl

/-- Equal-width right-closed finite grid on the positive horizon. -/
def bin (t : ℝ) {K : ℕ} (i : Fin K) : Set ℝ :=
  Set.Ioc ((i.val:ℝ)*(t/K)) (((i.val:ℝ)+1)*(t/K))

theorem mem_bin_index (t : ℝ) {K : ℕ} (ht : 0 < t) (i : Fin K) (x : ℝ) :
    x ∈ bin t i ↔ index (t/K) x = (i.val:ℤ)+1 := by
  have hK : (0:ℝ) < K := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  rw [index_eq_iff (div_pos ht hK)]
  simp [bin]

theorem bin_unique (t : ℝ) {K : ℕ} (ht : 0 < t) {i j : Fin K} {x : ℝ}
    (hi : x ∈ bin t i) (hj : x ∈ bin t j) : i = j := by
  have he := ((mem_bin_index t ht i x).mp hi).symm.trans ((mem_bin_index t ht j x).mp hj)
  exact Fin.ext (by omega)

theorem exists_bin (t : ℝ) {K : ℕ} (hK : 0 < K) (ht : 0 < t) {x : ℝ}
    (hx : x ∈ Set.Ioc 0 t) : ∃ i : Fin K, x ∈ bin t i := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hd : 0 < t/(K:ℝ) := div_pos ht hK'
  let j := index (t/K) x
  have hj1 : 1 ≤ j := Int.one_le_ceil_iff.mpr (div_pos hx.1 hd)
  have hjK : j ≤ K := by
    apply Int.ceil_le.mpr
    push_cast
    rw [div_le_iff₀ hd]
    have hm : (K:ℝ)*(t/K) = t := by field_simp
    rw [hm]
    exact hx.2
  let i : Fin K := ⟨(j-1).toNat, by omega⟩
  refine ⟨i, (mem_bin_index t ht i x).mpr ?_⟩
  dsimp [i]
  omega

/-- The (optional) finite bin index is measurable. Points outside the
covered horizon may be sent to a separate overflow class. -/
noncomputable def classify (t : ℝ) (K : ℕ) (x : ℝ) : Option (Fin K) := by
  classical
  exact if h : ∃ i : Fin K, x ∈ bin t i then some h.choose else none

theorem classify_some_iff {t : ℝ} (ht : 0 < t) {K : ℕ} {x : ℝ} {i : Fin K} :
    classify t K x = some i ↔ x ∈ bin t i := by
  classical
  unfold classify
  split
  · rename_i h
    constructor
    · intro he
      have he' := Option.some.inj he
      exact he' ▸ h.choose_spec
    · intro hi
      exact congrArg some (bin_unique t ht h.choose_spec hi)
  · rename_i hn
    exact ⟨fun h => (Option.noConfusion h), fun h => (hn ⟨i,h⟩).elim⟩

theorem classify_measurable {t : ℝ} (ht : 0 < t) (K : ℕ)
    [MeasurableSpace (Option (Fin K))] [DiscreteMeasurableSpace (Option (Fin K))] :
    Measurable (classify t K) := by
  apply measurable_to_countable'
  intro o
  cases o with
  | some i =>
      change MeasurableSet {x | classify t K x = some i}
      rw [show {x | classify t K x = some i} = bin t i from Set.ext (fun _ => classify_some_iff ht)]
      exact measurableSet_Ioc
  | none =>
      have he : {x | classify t K x = none} = (⋃ i : Fin K, bin t i)ᶜ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, ← classify_some_iff ht]
        cases classify t K x <;> simp
      change MeasurableSet {x | classify t K x = none}
      rw [he]
      exact (MeasurableSet.iUnion (fun _ => measurableSet_Ioc)).compl

noncomputable def binStamps (t : ℝ) (K : ℕ) (w : List (ℝ × A)) : List (Fin K × A) :=
  w.filterMap (fun p => (classify t K p.1).map (fun i => (i,p.2)))

theorem binStamps_labels (t : ℝ) {K : ℕ} (hK : 0 < K) (ht : 0 < t)
    (w : List (ℝ × A)) (hw : ∀ p ∈ w, p.1 ∈ Set.Ioc 0 t) :
    (binStamps t K w).map Prod.snd = w.map Prod.snd := by
  rw [binStamps, List.map_filterMap, List.filterMap_eq_map_iff_forall_eq_some]
  intro p hp
  obtain ⟨i,hi⟩ := exists_bin t hK ht (hw p hp)
  rw [(classify_some_iff ht).mpr hi]
  rfl

theorem binStamps_sorted (t : ℝ) {K : ℕ} (ht : 0 < t) (w : List (ℝ × A))
    (h : w.Pairwise (fun p q => index (t/K) p.1 < index (t/K) q.1)) :
    (binStamps t K w).Pairwise (fun p q => p.1 < q.1) := by
  rw [binStamps, List.pairwise_filterMap]
  apply h.imp
  intro p q hp u hu v hv
  have hh1 : classify t K p.1 = some u.1 := by
    cases h':classify t K p.1 with
    | none => simp [h'] at hu
    | some i =>
        simp [h'] at hu
        rw [← hu]
  have hh2 : classify t K q.1 = some v.1 := by
    cases h':classify t K q.1 with
    | none => simp [h'] at hv
    | some i =>
        simp [h'] at hv
        rw [← hv]
  rw [(mem_bin_index t ht _ _).mp ((classify_some_iff ht).mp hh1),
    (mem_bin_index t ht _ _).mp ((classify_some_iff ht).mp hh2)] at hp
  have hlt : (u.1.val:ℤ) < (v.1.val:ℤ) := by omega
  change u.1.val < v.1.val
  exact_mod_cast hlt

/-- A finite grid count vector for the actual horizon, with no integer
indices outside the finite alphabet, eventually reads the same word. -/
theorem dyadic_horizon_read [DecidableEq A] (t : ℝ) (ht : 0 < t)
    (w : List (ℝ × A)) (hw : w.Pairwise (fun p q => p.1 < q.1))
    (hin : ∀ p ∈ w, p.1 ∈ Set.Ioc 0 t) :
    ∀ᶠ k : ℕ in atTop,
      readCounts (listCounts (binStamps t (2^k) w)) = w.map Prod.snd := by
  obtain ⟨e,he,hfine⟩ := sufficiently_fine w hw
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).const_mul t
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually_lt_const he] with k hk
  have hK : 0 < (2:ℕ)^k := by positivity
  have heq : t / ((↑((2:ℕ)^k)):ℝ) = t * (1/2:ℝ)^k := by
    push_cast
    rw [one_div, inv_pow, div_eq_mul_inv]
  have hs : w.Pairwise (fun p q => index (t / ((↑((2:ℕ)^k)):ℝ)) p.1 <
      index (t / ((↑((2:ℕ)^k)):ℝ)) q.1) := by
    have hde : t / ((↑((2:ℕ)^k)):ℝ) ≤ e := by rw [heq]; exact hk.le
    have H := hfine _ (by positivity) hde
    simpa only [List.pairwise_map] using H
  rw [readCounts_list _ (binStamps_sorted t ht w hs), binStamps_labels t hK ht w hin]

end PS.ClockWordApprox
