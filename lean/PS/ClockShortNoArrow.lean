import PS.ClockSplitMeasure

/-! Exact no-mark probability in one arbitrary deterministic interval, found
by clipping to unit cells and telescoping the lengths. No joint/window law is
asserted here. -/
namespace PS.ClockShortNoArrow
open ClockSpace ClockSplitMeasure Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
noncomputable section

def clip (x : ℝ) := min (max x 0) 1

theorem clip_nonneg (x : ℝ) : 0 ≤ clip x := by
  exact le_min (le_max_right _ _) zero_le_one

theorem clip_mono : Monotone clip := fun _ _ h =>
  min_le_min (max_le_max h le_rfl) le_rfl

theorem uniform_Iic_clip (x : ℝ) : uniform (Iic x) = ENNReal.ofReal (clip x) := by
  by_cases hx : x < 0
  · have he : Iic x ∩ Ioo (0:ℝ) 1 = ∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr
      rintro y ⟨hy,hy'⟩
      exact (not_lt_of_ge ((Set.mem_Iic.mp hy).trans hx.le)) hy'.1
    rw [uniform, Measure.restrict_apply measurableSet_Iic, he, measure_empty]
    simp [clip, max_eq_right hx.le]
  · have hx' := le_of_not_gt hx
    by_cases h : x ≤ 1
    · rw [uniform_Iic hx' h]
      simp [clip, max_eq_left hx', min_eq_left h]
    · have hx1 := le_of_not_ge h
      rw [uniform, Measure.restrict_apply measurableSet_Iic,
        inter_eq_right.mpr (fun y hy => hy.2.le.trans hx1)]
      simp [clip, max_eq_left hx', min_eq_right hx1, Real.volume_Ioo]

theorem uniform_Ioc_clip {s t : ℝ} (hst : s ≤ t) :
    uniform (Ioc s t) = ENNReal.ofReal (clip t - clip s) := by
  have he : Ioc s t = Iic t \ Iic s := by
    ext x
    simp only [Set.mem_Ioc,mem_diff,Set.mem_Iic,not_le]
    exact and_comm
  rw [he, measure_diff (Set.Iic_subset_Iic.mpr hst) measurableSet_Iic.nullMeasurableSet
    (measure_ne_top _ _), uniform_Iic_clip, uniform_Iic_clip, ENNReal.ofReal_sub _ (clip_nonneg _)]

def sectionSet (s t : ℝ) (j : ℕ) := Ioc (s - j) (t - j)

def sectionWidth (s t : ℝ) (j : ℕ) := clip (t-j) - clip (s-j)

theorem width_nonneg {s t : ℝ} (h : s ≤ t) (j : ℕ) :
    0 ≤ sectionWidth s t j := sub_nonneg.mpr (clip_mono (sub_le_sub_right h _))

theorem section_mass {s t : ℝ} (h : s ≤ t) (j : ℕ) :
    uniform (sectionSet s t j) = ENNReal.ofReal (sectionWidth s t j) :=
  uniform_Ioc_clip (sub_le_sub_right h _)

theorem clip_telescope (x : ℝ) (j : ℕ) :
    clip (x-j) = min x ((j:ℝ)+1) - min x j := by
  rcases le_total x (j:ℝ) with h | h
  · have hh : x ≤ (j:ℝ)+1 := by linarith
    simp [clip, max_eq_right (sub_nonpos.mpr h), min_eq_left h, min_eq_left hh]
  · rcases le_total x ((j:ℝ)+1) with hu | hu
    · have hh : x - j ≤ 1 := by linarith
      simp [clip, max_eq_left (sub_nonneg.mpr h), min_eq_left hh, min_eq_left hu, min_eq_right h]
    · have hh : 1 ≤ x - j := by linarith
      simp [clip, max_eq_left (sub_nonneg.mpr h), min_eq_right hh, min_eq_right hu, min_eq_right h]

theorem sum_clip (x : ℝ) (N : ℕ) :
    (∑ j ∈ range N, clip (x-j)) = min x N - min x 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, clip_telescope, Nat.cast_succ]
    ring

theorem sum_width {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {N : ℕ} (ht : t ≤ N) :
    (∑ j ∈ range N, sectionWidth s t j) = t-s := by
  simp only [sectionWidth, sum_sub_distrib, sum_clip]
  rw [min_eq_left ht, min_eq_left (hst.trans ht), min_eq_right hs, min_eq_right (hs.trans hst)]
  ring

def emptyIn (A : Set ℝ) : Set Cell :=
  {w | ∀ k < w.1, w.2 k ∉ A}

theorem emptyIn_eq (A : Set ℝ) :
    emptyIn A = (splitCounts A) ⁻¹' (({0} : Set ℕ) ×ˢ univ) := by
  ext w
  simp only [emptyIn, mem_setOf_eq, Set.mem_preimage, mem_prod, mem_singleton_iff, Set.mem_univ, and_true,
    splitCounts, card_eq_zero]
  constructor
  · intro h
    exact Finset.eq_empty_iff_forall_not_mem.mpr (by simpa [hits] using h)
  · intro h k hk hmem
    have h' : k ∈ hits A w.1 w.2 := by simp [hits,hk,hmem]
    simp [h] at h'

theorem emptyIn_measurable {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet (emptyIn A) := by
  rw [emptyIn_eq]
  exact (measurable_splitCounts hA) ((measurableSet_singleton _).prod MeasurableSet.univ)

theorem emptyIn_mass (u : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A) :
    cellLaw u (emptyIn A) = ENNReal.ofReal (Real.exp (-((u:ℝ) * (uniform A).toReal))) := by
  rw [emptyIn_eq, ← Measure.map_apply (measurable_splitCounts hA)
    ((measurableSet_singleton _).prod MeasurableSet.univ), split_map u hA, Measure.prod_prod,
    measure_univ, mul_one]
  let v := u * (uniform A).toNNReal
  have hv : (v : ℝ) = (u:ℝ) * (uniform A).toReal := by simp [v, ENNReal.toReal]
  rw [← hv]
  change poissonMeasure v {0} = _
  rw [poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change ENNReal.ofReal (Real.exp (-(v:ℝ)) * (v:ℝ) ^ (0:ℕ) / ((0:ℕ).factorial:ℝ)) = _
  simp

theorem clock_event_eq {ω : Sample}
    (hω : ∀ (i : Clock × ℕ) (k : ℕ), (ω i).2 k ∈ Ioo (0:ℝ) 1)
    (a : Clock) {s t : ℝ} (hs : 0 ≤ s) {N : ℕ} (ht : t ≤ N) :
    (¬ ∃ i, mark a i ω ∈ Ioc s t) ↔
      ∀ j ∈ range N, ω (a,j) ∈ emptyIn (sectionSet s t j) := by
  constructor
  · intro h j _ k hk hw
    apply h
    refine ⟨Nat.pair j k, ?_⟩
    have he : mark a (Nat.pair j k) ω = (j:ℝ)+(ω (a,j)).2 k := by
      simp [mark,Nat.unpair_pair,hk]
    rw [he]
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  · intro h
    rintro ⟨i,hi⟩
    have hactive : i.unpair.2 < (ω (a,i.unpair.1)).1 := by
      by_contra hn
      have hmark : mark a i ω = 0 := by simp [mark,hn]
      exact (not_lt_of_ge hs) (hmark ▸ hi.1)
    have he : mark a i ω = (i.unpair.1:ℝ)+(ω (a,i.unpair.1)).2 i.unpair.2 := by
      simp [mark,hactive]
    have hloc := (hω (a,i.unpair.1) i.unpair.2).1
    have hj : i.unpair.1 ∈ range N := by
      apply Finset.mem_range.mpr
      have hh : (i.unpair.1 : ℝ) < N := by linarith [hi.2]
      exact_mod_cast hh
    exact h _ hj _ hactive ⟨by linarith [hi.1],by linarith [hi.2]⟩

/-- Empty marked time window for a specified clock. -/
def noMark (a : Clock) (s t : ℝ) : Set Sample :=
  {ω | ¬ ∃ i, mark a i ω ∈ Ioc s t}

theorem noMark_measurable (a : Clock) (s t : ℝ) : MeasurableSet (noMark a s t) := by
  have he : noMark a s t = (⋃ i : ℕ, (mark a i) ⁻¹' Ioc s t)ᶜ := by ext ω; simp [noMark]
  rw [he]
  exact (MeasurableSet.iUnion fun i => measurable_mark a i measurableSet_Ioc).compl

theorem noMark_mass (r : ℝ≥0) (a : Clock) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    law r (noMark a s t) = ENNReal.ofReal (Real.exp (-((rate r a : ℝ)*(t-s)))) := by
  obtain ⟨N, hN⟩ := exists_nat_ge t
  let emb : ℕ ↪ Clock × ℕ := ⟨Prod.mk a, Prod.mk_right_injective a⟩
  let S := (range N).map emb
  let A (i : Clock × ℕ) := emptyIn (sectionSet s t i.2)
  have he : noMark a s t =ᵐ[law r] Set.pi (↑S : Set (Clock × ℕ)) A := by
    filter_upwards [all_locations_inside r] with ω hw
    apply propext
    change (¬ ∃ i, mark a i ω ∈ Ioc s t) ↔ ω ∈ Set.pi (↑S : Set (Clock × ℕ)) A
    rw [clock_event_eq hw a hs hN]
    simp [Set.mem_pi,S,emb,A]
  have hA (i : Clock × ℕ) : MeasurableSet (A i) := emptyIn_measurable measurableSet_Ioc
  rw [measure_congr he, cell_cylinder r S A (fun i _ => hA i)]
  simp only [S, prod_map, Function.Embedding.coeFn_mk, emb, A]
  have hm (j : ℕ) : cellLaw (rate r a) (emptyIn (sectionSet s t j)) =
      ENNReal.ofReal (Real.exp (-((rate r a : ℝ)*sectionWidth s t j))) := by
    rw [emptyIn_mass _ (show MeasurableSet (sectionSet s t j) from measurableSet_Ioc),
      section_mass hst, ENNReal.toReal_ofReal (width_nonneg hst j)]
  simp_rw [hm]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum,
    Finset.sum_neg_distrib, ← Finset.mul_sum, sum_width hs hst hN]

end
end PS.ClockShortNoArrow
