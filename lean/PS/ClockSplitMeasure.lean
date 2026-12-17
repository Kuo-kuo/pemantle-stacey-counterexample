import PS.ClockSpace
import PS.ClockAssignment
import PS.PoissonPartition
import Mathlib.Data.Finset.Powerset

/-! Thinning the actual unit-cell location sample by a deterministic measurable cut.
The probability of each finite location pattern is evaluated before mixing the total count. -/
namespace PS.ClockSplitMeasure
open ClockSpace Set Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
noncomputable section

def pattern (A : Set ℝ) (n : ℕ) (s : Finset ℕ) : Set (ℕ → ℝ) :=
  Set.pi (↑(range n) : Set ℕ) (fun i => if i ∈ s then A else Aᶜ)

def hits (A : Set ℝ) (n : ℕ) (q : ℕ → ℝ) : Finset ℕ :=
  (range n).filter fun i => q i ∈ A

theorem mem_pattern (A : Set ℝ) {n : ℕ} {s : Finset ℕ} (hs : s ⊆ range n)
    (q : ℕ → ℝ) : q ∈ pattern A n s ↔ hits A n q = s := by
  constructor
  · intro h
    ext i
    by_cases hi : i ∈ range n
    · have hh := h i hi
      by_cases his : i ∈ s <;> simp [hits, hi, his, pattern] at hh ⊢ <;> assumption
    · simp [hits, hi, show i ∉ s from fun h' => hi (hs h')]
  · intro h i hi
    change i ∈ range n at hi
    have hh : i ∈ s ↔ q i ∈ A := by rw [← h]; simp [hits, hi]
    by_cases his : i ∈ s
    · simpa [his] using hh.mp his
    · have hn : q i ∉ A := fun ha => his (hh.mpr ha)
      simpa [his] using hn

theorem measurable_pattern {A : Set ℝ} (hA : MeasurableSet A) (n : ℕ) (s : Finset ℕ) :
    MeasurableSet (pattern A n s) := by
  apply MeasurableSet.pi (to_countable _)
  intro i _
  split
  · exact hA
  · exact hA.compl

theorem pattern_mass {A : Set ℝ} (hA : MeasurableSet A) {n : ℕ} {s : Finset ℕ}
    (hs : s ⊆ range n) :
    locations (pattern A n s) = uniform A ^ s.card * uniform Aᶜ ^ (n - s.card) := by
  rw [pattern, location_cylinder _ _ (fun i _ => by split; exact hA; exact hA.compl)]
  rw [← Finset.prod_sdiff hs]
  have ha : ∏ i ∈ s, uniform (if i ∈ s then A else Aᶜ) = uniform A ^ s.card :=
    calc
      _ = ∏ _i ∈ s, uniform A := Finset.prod_congr rfl fun i hi => by rw [if_pos hi]
      _ = _ := Finset.prod_const _
  have hb : ∏ i ∈ range n \ s, uniform (if i ∈ s then A else Aᶜ) =
      uniform Aᶜ ^ (n-s.card) := by
    have he : (range n \ s).card = n-s.card := by simpa using Finset.card_sdiff hs
    rw [← he]
    calc
      _ = ∏ _i ∈ range n \ s, uniform Aᶜ := Finset.prod_congr rfl fun i hi => by
        rw [if_neg (Finset.mem_sdiff.mp hi).2]
      _ = _ := Finset.prod_const _
  rw [ha,hb,mul_comm]

theorem hits_union (A : Set ℝ) (n k : ℕ) :
    {q : ℕ → ℝ | (hits A n q).card = k} =
      ⋃ s ∈ (range n).powersetCard k, pattern A n s := by
  ext q
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_powersetCard]
  constructor
  · intro h
    have hs : hits A n q ⊆ range n := filter_subset _ _
    exact ⟨hits A n q, ⟨hs,h⟩, (mem_pattern A hs q).2 rfl⟩
  · rintro ⟨s,⟨hs,hk⟩,hq⟩
    rw [(mem_pattern A hs q).1 hq,hk]

theorem hits_mass {A : Set ℝ} (hA : MeasurableSet A) (n k : ℕ) :
    locations {q : ℕ → ℝ | (hits A n q).card = k} =
      (n.choose k : ℝ≥0∞) * (uniform A ^ k * uniform Aᶜ ^ (n-k)) := by
  rw [hits_union, measure_biUnion_finset]
  · calc
      _ = ∑ _s ∈ (range n).powersetCard k, uniform A ^ k * uniform Aᶜ ^ (n-k) := by
        apply Finset.sum_congr rfl
        intro s hs
        obtain ⟨hsub,hk⟩ := Finset.mem_powersetCard.mp hs
        rw [pattern_mass hA hsub,hk]
      _ = _ := by simp [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  · intro s hs t ht hne
    apply Set.disjoint_left.mpr
    intro q hqs hqt
    exact hne (((mem_pattern A (Finset.mem_powersetCard.mp hs).1 q).1 hqs).symm.trans
      ((mem_pattern A (Finset.mem_powersetCard.mp ht).1 q).1 hqt))
  · intro s _
    exact measurable_pattern hA _ _

/-- Joint mass before mixing. This statement uses the actual Poisson count
and sampled locations on the existing Cell measure. -/
theorem fixed_total_hits_mass (u : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A)
    (n k : ℕ) :
    cellLaw u {w : Cell | w.1 = n ∧ (hits A n w.2).card = k} =
      poissonPMF u n * ((n.choose k : ℝ≥0∞) * (uniform A ^ k * uniform Aᶜ ^ (n-k))) := by
  have h : {w : Cell | w.1 = n ∧ (hits A n w.2).card = k} =
      ({n} : Set ℕ) ×ˢ {q : ℕ → ℝ | (hits A n q).card = k} := by ext; rfl
  rw [h,cellLaw,Measure.prod_prod,poissonMeasure,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    hits_mass hA]


def splitCounts (A : Set ℝ) (w : Cell) : ℕ × ℕ :=
  let k := (hits A w.1 w.2).card
  (k, w.1 - k)

theorem split_fiber (A : Set ℝ) (k l : ℕ) :
    {w : Cell | splitCounts A w = (k,l)} =
      {w : Cell | w.1 = k+l ∧ (hits A (k+l) w.2).card = k} := by
  ext w
  have hs : (hits A w.1 w.2).card ≤ w.1 := by
    have h := Finset.card_le_card (show hits A w.1 w.2 ⊆ range w.1 from filter_subset _ _)
    simpa using h
  simp only [Set.mem_setOf_eq, splitCounts, Prod.mk.injEq]
  constructor
  · rintro ⟨hk,hl⟩
    have ht : w.1 = k+l := by omega
    exact ⟨ht, ht ▸ hk⟩
  · rintro ⟨ht,hk⟩
    rw [ht]
    exact ⟨hk, by rw [hk]; omega⟩

theorem split_fiber_mass (u : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A) (k l : ℕ) :
    cellLaw u {w : Cell | splitCounts A w = (k,l)} =
      poissonPMF u (k+l) * (((k+l).choose k : ℝ≥0∞) * (uniform A ^ k * uniform Aᶜ ^ l)) := by
  rw [split_fiber, fixed_total_hits_mass u hA]
  simp

theorem measurable_splitCounts {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (splitCounts A) := by
  apply measurable_to_countable' (fun p => ?_)
  rcases p with ⟨k,l⟩
  change MeasurableSet {w : Cell | splitCounts A w = (k,l)}
  rw [split_fiber]
  change MeasurableSet (({k+l} : Set ℕ) ×ˢ {q : ℕ → ℝ | (hits A (k+l) q).card = k})
  apply (measurableSet_singleton _).prod
  rw [hits_union]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun s _ => measurable_pattern hA _ _


/-- The actual two split counts are independent Poisson variables. -/
theorem split_map (u : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A) :
    Measure.map (splitCounts A) (cellLaw u) =
      (poissonMeasure (u * (uniform A).toNNReal)).prod
        (poissonMeasure (u * (1 - (uniform A).toNNReal))) := by
  let p := (uniform A).toNNReal
  have hpE : (p:ℝ≥0∞) = uniform A := ENNReal.coe_toNNReal (measure_ne_top _ _)
  have hp : p ≤ 1 := by
    rw [← ENNReal.coe_le_coe, hpE, ENNReal.coe_one, ← measure_univ (μ := uniform)]
    exact measure_mono (Set.subset_univ _)
  have hc : uniform Aᶜ = ((1-p : ℝ≥0) : ℝ≥0∞) := by
    rw [measure_compl hA (measure_ne_top _ _), measure_univ, ENNReal.coe_sub, ENNReal.coe_one, hpE]
  apply Measure.ext_of_singleton
  rintro ⟨k,l⟩
  rw [Measure.map_apply (measurable_splitCounts hA) (measurableSet_singleton _)]
  change cellLaw u {w : Cell | splitCounts A w = (k,l)} = _
  rw [split_fiber_mass u hA, ← hpE, hc, ← Set.singleton_prod_singleton, Measure.prod_prod,
    poissonMeasure, poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simpa only [mul_assoc, ENNReal.toNNReal_coe] using
    PoissonPartition.binary_massENNReal u p hp k l

section Many
open ClockAssignment
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def readWord (f : ℝ → ι) (n : ℕ) (q : ℕ → ℝ) : Fin n → ι :=
  fun i => f (q i)

omit [Fintype ι] [DecidableEq ι] in
theorem word_measure (f : ℝ → ι)
    (hf : ∀ c, MeasurableSet {x | f x = c}) (n : ℕ) (w : Fin n → ι) :
    locations {q | readWord f n q = w} = ∏ i : Fin n, uniform {x | f x = w i} := by
  let A (i : ℕ) : Set ℝ := if hi : i < n then {x | f x = w ⟨i,hi⟩} else Set.univ
  have he : {q | readWord f n q = w} = Set.pi (↑(range n) : Set ℕ) A := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_pi]
    constructor
    · intro h i hi
      have hh : i < n := Finset.mem_range.mp hi
      simpa [A, hh, readWord] using congrFun h (⟨i,hh⟩ : Fin n)
    · intro h
      funext i
      have hh := h i (show (i:ℕ) ∈ range n from Finset.mem_range.mpr i.isLt)
      simpa [A, i.isLt, readWord] using hh
  rw [he, location_cylinder _ _ (fun i hi => by simpa [A, Finset.mem_range.mp hi] using hf (w ⟨i,Finset.mem_range.mp hi⟩)),
    ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  simp [A, i.isLt]

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_word_fiber (f : ℝ → ι)
    (hf : ∀ c, MeasurableSet {x | f x = c}) (n : ℕ) (w : Fin n → ι) :
    MeasurableSet {q | readWord f n q = w} := by
  have he : {q | readWord f n q = w} = ⋂ i : Fin n, {q : ℕ → ℝ | f (q i) = w i} := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  rw [he]
  apply MeasurableSet.iInter
  intro i
  change MeasurableSet ((fun q : ℕ → ℝ => q i) ⁻¹' {x : ℝ | f x = w i})
  exact (measurable_pi_apply (i:ℕ)) (hf (w i))

omit [Fintype ι] in
theorem count_fiber_eq_iUnion (f : ℝ → ι) (n : ℕ) (k : ι → ℕ) :
    {q | ∀ a, ClockAssignment.count (readWord f n q) a = k a} =
      ⋃ w : WordsWith n k, {q | readWord f n q = w.val} := by
  ext q
  simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  exact ⟨fun h => ⟨⟨readWord f n q,h⟩,rfl⟩, fun ⟨w,h⟩ => h.symm ▸ w.property⟩

theorem counts_measure (f : ℝ → ι) (hf : ∀ c, MeasurableSet {x | f x = c})
    (n : ℕ) (k : ι → ℕ) :
    locations {q | ∀ a, ClockAssignment.count (readWord f n q) a = k a} =
      (Fintype.card (WordsWith n k) : ℝ≥0∞) * ∏ a, uniform {x | f x = a} ^ k a := by
  rw [count_fiber_eq_iUnion, measure_iUnion]
  · simp_rw [word_measure f hf]
    have h (w : WordsWith n k) : (∏ i : Fin n, uniform {x | f x = w.val i}) =
        ∏ a, uniform {x | f x = a} ^ k a := by
      rw [← prod_fiberwise' (s := (univ : Finset (Fin n))) w.val (fun a => uniform {x | f x = a})]
      apply prod_congr rfl
      intro a _
      simp [← w.property a, ClockAssignment.count]
    simp [h, tsum_fintype, sum_const, nsmul_eq_mul]
  · intro a b hab
    exact Set.disjoint_left.mpr fun _ ha hb => hab (Subtype.ext (ha.symm.trans hb))
  · exact fun w => measurable_word_fiber f hf n w.val


def allCounts (f : ℝ → ι) (w : Cell) (a : ι) : ℕ :=
  ClockAssignment.count (readWord f w.1 w.2) a

theorem allCounts_fiber (f : ℝ → ι) (k : ι → ℕ) :
    {w : Cell | allCounts f w = k} =
      ({∑ a, k a} : Set ℕ) ×ˢ {q | ∀ a, ClockAssignment.count (readWord f (∑ a, k a) q) a = k a} := by
  ext w
  constructor
  · intro h
    change allCounts f w = k at h
    have ht : w.1 = ∑ a, k a := by
      rw [← h]
      exact (ClockAssignment.sum_count (readWord f w.1 w.2)).symm
    exact ⟨ht, fun a => ht ▸ congrFun h a⟩
  · rintro ⟨ht,h⟩
    change w.1 = ∑ a, k a at ht
    change allCounts f w = k
    funext a
    change ClockAssignment.count (readWord f w.1 w.2) a = k a
    rw [ht]
    exact h a

theorem measurable_allCounts (f : ℝ → ι)
    (hf : ∀ c, MeasurableSet {x | f x = c}) :
    Measurable (allCounts f) := by
  apply measurable_to_countable'
  intro k
  change MeasurableSet {w : Cell | allCounts f w = k}
  rw [allCounts_fiber]
  apply (measurableSet_singleton _).prod
  rw [count_fiber_eq_iUnion]
  exact MeasurableSet.iUnion (fun w => measurable_word_fiber f hf _ w.val)

def proportion (f : ℝ → ι) (a : ι) : ℝ≥0 := (uniform {x | f x = a}).toNNReal

omit [Fintype ι] [DecidableEq ι] in
theorem proportion_coe (f : ℝ → ι) (a : ι) :
    (proportion f a : ℝ≥0∞) = uniform {x | f x = a} :=
  ENNReal.coe_toNNReal (measure_ne_top _ _)

omit [DecidableEq ι] in
theorem proportion_sum (f : ℝ → ι) (hf : ∀ c, MeasurableSet {x | f x = c}) :
    ∑ a, proportion f a = 1 := by
  rw [← ENNReal.coe_inj, ENNReal.coe_finset_sum, ENNReal.coe_one]
  simp_rw [proportion_coe]
  have he : (⋃ a, {x | f x = a}) = (Set.univ : Set ℝ) := by
    ext x
    simp
  rw [← tsum_fintype, ← measure_iUnion, he, measure_univ]
  · intro a b hab
    exact Set.disjoint_left.mpr fun _ h1 h2 => hab (h1.symm.trans h2)
  · exact hf

/-- A deterministic measurable partition into finitely many bins splits
the existing cell's Poisson variable into independent Poisson counts.
Each count is computed from the actual prefix of the cell's iid locations. -/
theorem allCounts_map (u : ℝ≥0) (f : ℝ → ι)
    (hf : ∀ c, MeasurableSet {x | f x = c}) :
    Measure.map (allCounts f) (cellLaw u) =
      Measure.pi (fun a => poissonMeasure (u * proportion f a)) := by
  apply Measure.ext_of_singleton
  intro k
  rw [Measure.map_apply (measurable_allCounts f hf) (measurableSet_singleton _)]
  have he : {k} = Set.pi Set.univ (fun a => {k a}) := by
    ext w
    simp [funext_iff]
  rw [he, Measure.pi_pi]
  -- Restore the input singleton without rewriting any product factors.
  rw [← he]
  change cellLaw u {w : Cell | allCounts f w = k} = _
  rw [allCounts_fiber, cellLaw, Measure.prod_prod, poissonMeasure,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), counts_measure f hf,
    ClockAssignment.card_words_multinomial k rfl]
  simp_rw [poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ← proportion_coe]
  have H := PoissonPartition.product_massENNReal Finset.univ u (proportion f)
    (proportion_sum f hf) k
  simp only [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _),
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg (NNReal.coe_nonneg _) _),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), poissonPMF]
  simpa only [mul_assoc, ENNReal.ofReal_mul poissonPMFReal_nonneg] using H

end Many

/-- A unit-cell cut has the actual elapsed length as its uniform mass. -/
theorem uniform_Iic {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    uniform (Iic x) = ENNReal.ofReal x := by
  rcases hu.eq_or_lt with rfl|hu
  · rw [uniform, Measure.restrict_apply measurableSet_Iic,
      inter_eq_right.mpr (fun y hy => hy.2.le)]
    simp [Real.volume_Ioo]
  · rw [uniform, Measure.restrict_apply measurableSet_Iic]
    have he : Iic x ∩ Ioo 0 1 = Ioc 0 x := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
      exact ⟨fun ⟨hb,ha,_⟩ => ⟨ha,hb⟩, fun ⟨ha,hb⟩ => ⟨hb,ha,hb.trans_lt hu⟩⟩
    rw [he,Real.volume_Ioc,sub_zero]

theorem unit_cut_map (u x : ℝ≥0) (hx : x ≤ 1) :
    Measure.map (splitCounts (Iic (x:ℝ))) (cellLaw u) =
      (poissonMeasure (u*x)).prod (poissonMeasure (u*(1-x))) := by
  rw [split_map u measurableSet_Iic, uniform_Iic (NNReal.coe_nonneg _) (by exact_mod_cast hx),
    ENNReal.ofReal_coe_nnreal, ENNReal.toNNReal_coe]

theorem shared_cell_map (r : ℝ≥0) (i : Clock × ℕ) :
    Measure.map (fun ω : Sample => ω i) (law r) = cellLaw (rate r i.1) := by
  ext B hB
  rw [Measure.map_apply (measurable_pi_apply i) hB]
  have he : (fun ω : Sample => ω i) ⁻¹' B =
      Set.pi (↑({i} : Finset (Clock × ℕ)) : Set (Clock × ℕ)) (fun _ => B) := by
    ext ω
    simp [Set.mem_pi]
  rw [he, cell_cylinder _ _ _ (fun _ _ => hB)]
  simp

theorem shared_unit_cut_map (r x : ℝ≥0) (hx : x ≤ 1) (i : Clock × ℕ) :
    Measure.map (fun ω : Sample => splitCounts (Iic (x:ℝ)) (ω i)) (law r) =
      (poissonMeasure (rate r i.1*x)).prod (poissonMeasure (rate r i.1*(1-x))) := by
  change Measure.map (splitCounts (Iic (x:ℝ)) ∘ (fun ω : Sample => ω i)) (law r) = _
  rw [← Measure.map_map (measurable_splitCounts measurableSet_Iic) (measurable_pi_apply i),
    shared_cell_map]
  exact unit_cut_map (rate r i.1) x hx


/-- Positive left count is equivalent to a genuine mark in the shortened
unit window, not merely a count in an auxiliary product law. -/
theorem cut_nonempty_iff {ω : Sample}
    (hω : ∀ (i : Clock × ℕ) (k : ℕ), (ω i).2 k ∈ Ioo (0:ℝ) 1)
    (a : Clock) (j : ℕ) {x : ℝ} (hx : x ≤ 1) :
    (∃ i : ℕ, mark a i ω ∈ Ioc (j:ℝ) (j+x)) ↔
      0 < (splitCounts (Iic x) (ω (a,j))).1 := by
  change _ ↔ 0 < (hits (Iic x) (ω (a,j)).1 (ω (a,j)).2).card
  rw [Finset.card_pos]
  constructor
  · rintro ⟨i, hi⟩
    have hj : mark a i ω ∈ Ioc (j:ℝ) (j+1) :=
      ⟨hi.1, hi.2.trans (add_le_add_left hx _)⟩
    obtain ⟨he, hk⟩ := (mark_unit_iff hω a j i).1 hj
    have hval : mark a i ω = (j:ℝ) + (ω (a,j)).2 i.unpair.2 := by
      simp [mark,he,hk]
    refine ⟨i.unpair.2,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,?_⟩⟩
    exact le_of_add_le_add_left (hval ▸ hi.2)
  · rintro ⟨k,hk⟩
    obtain ⟨hk, hloc⟩ := Finset.mem_filter.mp hk
    have hact := Finset.mem_range.mp hk
    refine ⟨Nat.pair j k,?_⟩
    have hm : mark a (Nat.pair j k) ω = (j:ℝ) + (ω (a,j)).2 k := by
      simp [mark,Nat.unpair_pair,hact]
    rw [hm]
    exact ⟨lt_add_of_pos_right _ (hω (a,j) k).1, add_le_add_left hloc _⟩


theorem cut_no_mark (r x : ℝ≥0) (hx : x ≤ 1) (a : Clock) (j : ℕ) :
    law r {ω | ¬ ∃ i : ℕ, mark a i ω ∈ Ioc (j:ℝ) (j+x)} =
      ENNReal.ofReal (Real.exp (-((rate r a*x : ℝ≥0):ℝ))) := by
  let f : Sample → ℕ × ℕ := fun ω => splitCounts (Iic (x:ℝ)) (ω (a,j))
  have hm : Measurable f :=
    (measurable_splitCounts measurableSet_Iic).comp (measurable_pi_apply (a,j))
  have he : law r {ω | ¬ ∃ i : ℕ, mark a i ω ∈ Ioc (j:ℝ) (j+x)} =
      law r (f ⁻¹' (({0} : Set ℕ) ×ˢ (Set.univ : Set ℕ))) := by
    apply measure_congr
    filter_upwards [all_locations_inside r] with ω hω
    apply propext
    change (¬ ∃ i : ℕ, mark a i ω ∈ Ioc (j:ℝ) (j+x)) ↔ (f ω).1 = 0 ∧ (f ω).2 ∈ Set.univ
    rw [cut_nonempty_iff hω a j (show (x:ℝ) ≤ 1 by exact_mod_cast hx)]
    change (¬ 0 < (f ω).1) ↔ _
    simp
  rw [he, ← Measure.map_apply hm ((measurableSet_singleton _).prod MeasurableSet.univ)]
  have hmap : Measure.map f (law r) =
      (poissonMeasure (rate r a*x)).prod (poissonMeasure (rate r a*(1-x))) :=
    shared_unit_cut_map r x hx (a,j)
  rw [hmap, Measure.prod_prod, measure_univ, mul_one, poissonMeasure,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change ENNReal.ofReal (poissonPMFReal (rate r a*x) 0) = _
  simp [poissonPMFReal]

end
end PS.ClockSplitMeasure
