import PS.ClockSpace
import PS.InfiniteMeasure

/-! Integer-cell resets for the common Harris marks. -/
namespace PS.ClockReset
open Set Finset MeasurableSpace MeasureTheory ProbabilityTheory ClockSpace InfinitePath
open scoped ENNReal NNReal Classical
noncomputable section

def boxClocks (G : Graph) (hG : LocalFinite G) (n : ℕ) : Finset Clock :=
  (Finset.range n).biUnion fun x =>
    insert (.inl x) ((hG x).toFinset.image (fun y => Sum.inr (x,y)))

theorem box_recover (G : Graph) (hG : LocalFinite G) (n x : ℕ) :
    (Sum.inl x : Clock) ∈ boxClocks G hG n ↔ x < n := by
  simp [boxClocks]

theorem box_arrow (G : Graph) (hG : LocalFinite G) (n x y : ℕ) :
    (Sum.inr (x,y) : Clock) ∈ boxClocks G hG n ↔ x < n ∧ G.Adj x y := by
  simp [boxClocks, SimpleGraph.neighborSet]

def req : Clock → Set ℕ
  | .inl _ => {k | 0 < k}
  | .inr _ => {0}

def atCell (C : Finset Clock) (j : ℕ) :=
  C.image (fun c => (c,j))

def good (C : Finset Clock) (j : ℕ) : Set Sample :=
  {ω | ∀ i ∈ atCell C j, (ω i).1 ∈ req i.1}

theorem good_measure (r : ℝ≥0) (C : Finset Clock) (j : ℕ) :
    law r (good C j) = ∏ c ∈ C, poissonMeasure (rate r c) (req c) := by
  unfold good
  rw [count_cylinder]
  unfold atCell
  rw [Finset.prod_image]
  intro a _ b _ h
  exact congrArg Prod.fst h

theorem good_positive (r : ℝ≥0) (C : Finset Clock) (j : ℕ) :
    0 < law r (good C j) := by
  rw [good_measure]
  refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun c _ => ne_of_gt ?_)
  cases c with
  | inl x =>
    refine lt_of_lt_of_le ?_ (measure_mono (show ({1} : Set ℕ) ⊆ req (.inl x) by simp [req]))
    rw [rate, poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact ENNReal.ofReal_pos.mpr (poissonPMFReal_pos (by norm_num))
  | inr xy =>
    rw [req, poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    change 0 < ENNReal.ofReal (poissonPMFReal (rate r (.inr xy)) 0)
    simp [poissonPMFReal, ENNReal.ofReal_pos, Real.exp_pos]

theorem flush_ae (r : ℝ≥0) (G : Graph) (hG : LocalFinite G) (n j : ℕ) :
    good (boxClocks G hG n) j =ᵐ[law r]
      {ω | Flush G (InfiniteMeasurable.marks enumeration ω) n j (j+1 : ℕ)} := by
  filter_upwards [all_locations_inside r] with ω hω
  apply propext
  change (∀ i ∈ atCell (boxClocks G hG n) j, (ω i).1 ∈ req i.1) ↔ _
  simp only [atCell, Finset.forall_mem_image, Nat.cast_add, Nat.cast_one]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro x hx
      have hp := h ((box_recover G hG n x).2 hx)
      obtain ⟨k, hk⟩ := (unit_nonempty_iff hω (.inl x) j).2 hp
      exact ⟨_, ⟨k,rfl⟩, hk⟩
    · rintro x hx y hadj _ ⟨k,rfl⟩ hk
      have h0 := h ((box_arrow G hG n x y).2 ⟨hx,hadj⟩)
      have hp := (unit_nonempty_iff hω (.inr (x,y)) j).1 ⟨k,hk⟩
      change (ω (.inr (x,y),j)).1 = 0 at h0
      omega
  · intro h c hc
    cases c with
    | inl x =>
        obtain ⟨_,⟨k,rfl⟩,hk⟩ := h.1 x ((box_recover G hG n x).1 hc)
        exact (unit_nonempty_iff hω (.inl x) j).1 ⟨k,hk⟩
    | inr xy =>
        obtain ⟨hx,hy⟩ := (box_arrow G hG n xy.1 xy.2).1 hc
        change (ω (.inr xy,j)).1 = 0
        by_cases hn : (ω (.inr xy,j)).1 = 0
        · exact hn
        exfalso
        obtain ⟨k,hk⟩ := (unit_nonempty_iff hω (.inr xy) j).2 (by omega)
        exact h.2 xy.1 hx xy.2 hy _ ⟨k,rfl⟩ hk

theorem flush_positive (r : ℝ≥0) (G : Graph) (hG : LocalFinite G) (n j : ℕ) :
    0 < law r {ω | Flush G (InfiniteMeasurable.marks enumeration ω) n j (j+1 : ℕ)} := by
  rw [← measure_congr (flush_ae r G hG n j)]
  exact good_positive r _ j


theorem good_inter (r : ℝ≥0) (C : Finset Clock) (s : Finset ℕ) :
    law r (⋂ j ∈ s, good C j) = ∏ j ∈ s, law r (good C j) := by
  have he : (⋂ j ∈ s, good C j) =
      {ω : Sample | ∀ i ∈ s.biUnion (atCell C), (ω i).1 ∈ req i.1} := by
    ext ω
    simp only [Set.mem_iInter, good, Set.mem_setOf_eq, Finset.mem_biUnion]
    exact ⟨fun h i ⟨j,hj,hi⟩ => h j hj i hi,
      fun h j hj i hi => h i ⟨j,hj,hi⟩⟩
  rw [he, count_cylinder, Finset.prod_biUnion]
  · apply Finset.prod_congr rfl
    intro j _
    exact (count_cylinder r (atCell C j) (fun i => req i.1)).symm
  · intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    rintro i hi hj
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hi
    obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hj
    exact hab (congrArg Prod.snd (hc.trans hd.symm))

def flushSet (G : Graph) (n j : ℕ) : Set Sample :=
  {ω | Flush G (InfiniteMeasurable.marks enumeration ω) n j (j+1 : ℕ)}

theorem independent_flush (r : ℝ≥0) (G : Graph) (hG : LocalFinite G) (n : ℕ) :
    iIndepSet (flushSet G n) (law r) := by
  apply (iIndepSet_iff_meas_biInter (f := flushSet G n) (fun j => InfiniteMeasurable.measurable_flush enumeration G n j _)).2
  intro s
  have hAE : ∀ᵐ ω ∂law r, ∀ j, good (boxClocks G hG n) j ω = flushSet G n j ω :=
    ae_all_iff.2 (fun j => flush_ae r G hG n j)
  have hInter : (⋂ j ∈ s, good (boxClocks G hG n) j) =ᵐ[law r] (⋂ j ∈ s, flushSet G n j) := by
    filter_upwards [hAE] with ω hω
    apply propext
    change ω ∈ (⋂ j ∈ s, good (boxClocks G hG n) j) ↔ ω ∈ (⋂ j ∈ s, flushSet G n j)
    simp only [Set.mem_iInter]
    exact ⟨fun h j hj => Eq.mp (hω j) (h j hj), fun h j hj => Eq.mpr (hω j) (h j hj)⟩
  rw [← measure_congr hInter, good_inter]
  exact Finset.prod_congr rfl (fun j _ => measure_congr (flush_ae r G hG n j))

theorem independent_not_flush (r : ℝ≥0) (G : Graph) (hG : LocalFinite G) (n : ℕ) :
    iIndepSet (fun j => (flushSet G n j)ᶜ) (law r) := by
  apply (iIndepSet_iff _ _).2
  intro s f hf
  apply (iIndepSet_iff _ _).1 (independent_flush r G hG n) s
  intro i hi
  apply (generateFrom_le (fun a ha => ?_) : generateFrom {(flushSet G n i)ᶜ} ≤
    generateFrom {flushSet G n i}) _ (hf i hi)
  rw [Set.mem_singleton_iff] at ha
  rw [ha]
  exact (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)).compl


theorem confined_extinction (r : ℝ≥0) (G : Graph) (hG : LocalFinite G)
    (A : Set ℕ) (n : ℕ) :
    ∀ᵐ ω ∂law r, ω ∉ Survival.exits
      (InfiniteMeasure.process (G := G) (InfiniteMeasurable.marks enumeration) A) n →
      ∃ t : ℝ, 0 ≤ t ∧ InfiniteMeasure.process (G := G) (InfiniteMeasurable.marks enumeration) A ω t = ∅ := by
  let p := law r (good (boxClocks G hG n) 0)
  have hp : 0 < p := good_positive r _ 0
  apply InfiniteMeasure.ae_extinct_of_confined (law r) _ A n
    (ENNReal.sub_lt_self (a := 1) (b := p) ENNReal.one_ne_top one_ne_zero hp.ne')
    (independent_not_flush r G hG n)
  intro j
  change law r (flushSet G n j)ᶜ ≤ 1 - p
  have hm : MeasurableSet (flushSet G n j) :=
    InfiniteMeasurable.measurable_flush enumeration G n j ((j+1 : ℕ):ℝ)
  have he : law r (good (boxClocks G hG n) j) = law r (flushSet G n j) :=
    measure_congr (flush_ae r G hG n j)
  rw [measure_compl hm (measure_ne_top _ _), measure_univ, ← he, good_measure]
  exact le_of_eq (by unfold p; rw [good_measure])

end
end PS.ClockReset
