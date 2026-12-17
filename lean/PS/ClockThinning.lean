import PS.ClockSplitMeasure
import PS.ClockNoTies

/-! Auxiliary independent tags retain actual points without moving them.
A measurable reindexing of the untouched iid location sequence realizes
the lower-rate clock law on the same tagged sample space. -/
namespace PS.ClockThinning
open ClockSpace ClockSplitMeasure Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
noncomputable section

theorem locations_reindex (f : ℕ → ℕ) (hf : Function.Injective f) :
    Measure.map (fun q : ℕ → ℝ => q ∘ f) locations = locations := by
  unfold locations
  apply Measure.eq_infinitePi _
  intro S A hA
  let B (i : ℕ) : Set ℝ :=
    if h : ∃ j ∈ S, f j = i then A (Classical.choose h) else univ
  have hb (j : ℕ) (hj : j ∈ S) : B (f j) = A j := by
    let h : ∃ k ∈ S, f k = f j := ⟨j,hj,rfl⟩
    unfold B
    rw [dif_pos h]
    exact congrArg A (hf (Classical.choose_spec h).2)
  have he : (fun q : ℕ → ℝ => q ∘ f) ⁻¹' Set.pi (↑S : Set ℕ) A =
      Set.pi (↑(S.image f) : Set ℕ) B := by
    ext q
    simp only [Set.mem_preimage,Set.mem_pi,Function.comp_apply,Finset.mem_coe]
    constructor
    · intro h i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      rw [hb j hj]
      exact h j hj
    · intro h j hj
      rw [← hb j hj]
      exact h (f j) (Finset.mem_image_of_mem _ hj)
  change Measure.map (fun (q : ℕ → ℝ) i => q (f i)) _ _ = _
  rw [Measure.map_apply (measurable_pi_lambda _ (fun i => measurable_pi_apply (f i)))
    (MeasurableSet.pi (Finset.countable_toSet S) (fun i hi => hA i hi))]
  change locations ((fun q => q ∘ f) ⁻¹' Set.pi (↑S : Set ℕ) A) = _
  rw [he]
  unfold locations
  rw [Measure.infinitePi_pi (fun _ => uniform)]
  · rw [Finset.prod_image (fun _ _ _ _ h => hf h)]
    exact Finset.prod_congr rfl (fun i hi => congrArg uniform (hb i hi))
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    rw [hb j hj]
    exact hA j hj

abbrev TaggedCell := Cell × (ℕ → ℝ)

def taggedCellLaw (u : ℝ≥0) : Measure TaggedCell := (cellLaw u).prod locations

instance (u : ℝ≥0) : IsProbabilityMeasure (taggedCellLaw u) := by
  unfold taggedCellLaw
  infer_instance

/-- The first cell component holds the base count and independent tags.
The second component holds the untouched point locations. -/
def kept (p : ℝ) (v : Cell) : Finset ℕ := hits (Iio p) v.1 v.2

local instance : MeasurableSpace (Finset ℕ) := ⊤
local instance : MeasurableSingletonClass (Finset ℕ) := ⟨fun _ => trivial⟩

theorem measurable_kept (p : ℝ) : Measurable (kept p) := by
  apply measurable_to_countable'
  intro S
  have he : {v : Cell | kept p v = S} = ⋃ n : ℕ,
      ({n} : Set ℕ) ×ˢ {q | hits (Iio p) n q = S} := by
    ext v
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_prod,Set.mem_singleton_iff]
    exact ⟨fun h => ⟨v.1,rfl,h⟩,fun ⟨_,h,h'⟩ => by simpa only [kept,h] using h'⟩
  change MeasurableSet {v : Cell | kept p v = S}
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  apply (measurableSet_singleton _).prod
  by_cases hs : S ⊆ range n
  · have hEq : {q : ℕ → ℝ | hits (Iio p) n q = S} = pattern (Iio p) n S := by
      ext q
      exact (mem_pattern (Iio p) hs q).symm
    rw [hEq]
    exact measurable_pattern measurableSet_Iio n S
  · have hem : {q : ℕ → ℝ | hits (Iio p) n q = S} = ∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr
      intro q hq
      change hits (Iio p) n q = S at hq
      exact hs (hq ▸ Finset.filter_subset _ _)
    rw [hem]
    exact MeasurableSet.empty

/-- Read a finite set of chosen slots first, then fresh unused tail slots. -/
def readKept (S : Finset ℕ) (i : ℕ) : ℕ :=
  if hi : i < Fintype.card S then
    ((Fintype.equivFin S).symm ⟨i,hi⟩).val
  else S.sup id + 1 + i

theorem readKept_mem (S : Finset ℕ) (i : ℕ) (hi : i < S.card) :
    readKept S i ∈ S := by
  unfold readKept
  rw [dif_pos (by simpa using hi)]
  exact Subtype.property _

theorem readKept_injective (S : Finset ℕ) : Function.Injective (readKept S) := by
  intro i j h
  unfold readKept at h
  split_ifs at h with hi hj hj
  · exact congrArg Fin.val ((Fintype.equivFin S).symm.injective (Subtype.ext h))
  · have hm := ((Fintype.equivFin S).symm ⟨i,hi⟩).property
    have hle := Finset.le_sup (f := id) hm
    simp only [id_eq] at hle
    omega
  · have hm := ((Fintype.equivFin S).symm ⟨j,hj⟩).property
    have hle := Finset.le_sup (f := id) hm
    simp only [id_eq] at hle
    omega
  · omega

def thinCell (p : ℝ) (z : TaggedCell) : Cell :=
  ((kept p z.1).card, z.2 ∘ readKept (kept p z.1))

def upperCell (z : TaggedCell) : Cell := (z.1.1,z.2)

theorem measurable_thinCell (p : ℝ) : Measurable (thinCell p) := by
  unfold thinCell
  apply Measurable.prodMk
  · exact (measurable_of_countable Finset.card).comp ((measurable_kept p).comp measurable_fst)
  · apply measurable_pi_lambda
    intro j
    let K := fun z : TaggedCell => readKept (kept p z.1) j
    have hK : Measurable K := (measurable_of_countable
      (fun S : Finset ℕ => readKept S j)).comp ((measurable_kept p).comp measurable_fst)
    intro A hA
    have he : (fun z : TaggedCell => z.2 (K z)) ⁻¹' A =
        ⋃ k : ℕ, (K ⁻¹' {k}) ∩ (fun z : TaggedCell => z.2 k) ⁻¹' A := by
      ext z
      simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
      exact ⟨fun h => ⟨K z,rfl,h⟩,fun ⟨k,h,h'⟩ => h.symm ▸ h'⟩
    change MeasurableSet ((fun z : TaggedCell => z.2 (K z)) ⁻¹' A)
    rw [he]
    exact MeasurableSet.iUnion fun k => (hK (measurableSet_singleton _)).inter
      (((measurable_pi_apply k).comp measurable_snd) hA)


theorem uniform_Iio {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    uniform (Iio p) = ENNReal.ofReal p := by
  have he : Iic p = Iio p ∪ {p} := by
    ext y
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
    exact le_iff_lt_or_eq
  have hd : Disjoint (Iio p) {p} := Set.disjoint_left.mpr (fun _ h hy => h.ne hy)
  have h := uniform_Iic h0 h1
  rw [he, measure_union hd (measurableSet_singleton _), ClockNoTies.uniform_singleton, add_zero] at h
  exact h

theorem kept_count_map (u p : ℝ≥0) (hp : p ≤ 1) :
    Measure.map (fun v : Cell => (kept p v).card) (cellLaw u) = poissonMeasure (u*p) := by
  change Measure.map (Prod.fst ∘ splitCounts (Iio (p:ℝ))) (cellLaw u) = _
  rw [← Measure.map_map measurable_fst (measurable_splitCounts measurableSet_Iio),
    split_map u measurableSet_Iio, uniform_Iio (NNReal.coe_nonneg _) (by exact_mod_cast hp),
    ENNReal.ofReal_coe_nnreal, ENNReal.toNNReal_coe, Measure.map_fst_prod, measure_univ, one_smul]

theorem upper_cell_map (u : ℝ≥0) :
    Measure.map upperCell (taggedCellLaw u) = cellLaw u := by
  unfold taggedCellLaw
  have h := Measure.map_prod_map (cellLaw u) locations
    (f := Prod.fst) (g := id) measurable_fst measurable_id
  conv at h => lhs; unfold cellLaw; rw [Measure.map_fst_prod, measure_univ, one_smul, Measure.map_id]
  exact h.symm

theorem thin_cell_map (u p : ℝ≥0) (hp : p ≤ 1) :
    Measure.map (thinCell p) (taggedCellLaw u) = cellLaw (u*p) := by
  symm
  apply Measure.prod_eq
  intro A B hA hB
  rw [Measure.map_apply (measurable_thinCell p) (hA.prod hB),taggedCellLaw,
    Measure.prod_apply ((measurable_thinCell p) (hA.prod hB))]
  let E : Set Cell := {v | (kept p v).card ∈ A}
  have hE : MeasurableSet E := ((measurable_of_countable (fun S : Finset ℕ => S.card)).comp
    (measurable_kept p)) hA
  have hf (v : Cell) : locations (Prod.mk v ⁻¹' (thinCell p ⁻¹' (A ×ˢ B))) =
      E.indicator (fun _ => locations B) v := by
    by_cases hv : v ∈ E
    · have he : Prod.mk v ⁻¹' (thinCell p ⁻¹' (A ×ˢ B)) =
          (fun q : ℕ → ℝ => q ∘ readKept (kept p v)) ⁻¹' B := by
        ext q
        simp [thinCell, show (kept (p:ℝ) v).card ∈ A from hv]
      have hm : Measurable (fun q : ℕ → ℝ => q ∘ readKept (kept p v)) :=
        measurable_pi_lambda _ (fun i => measurable_pi_apply (readKept (kept p v) i))
      rw [he, ← Measure.map_apply hm hB,
        locations_reindex _ (readKept_injective _), Set.indicator_of_mem hv]
    · have he : Prod.mk v ⁻¹' (thinCell p ⁻¹' (A ×ˢ B)) = ∅ := by
        ext q
        simp [thinCell, show (kept (p:ℝ) v).card ∉ A from hv]
      rw [he, measure_empty, Set.indicator_of_not_mem hv]
  simp_rw [hf]
  rw [lintegral_indicator_const hE, mul_comm]
  have he : cellLaw u E = poissonMeasure (u*p) A := by
    have hm : Measurable (fun v : Cell => (kept p v).card) :=
      (measurable_of_countable (fun S : Finset ℕ => S.card)).comp (measurable_kept p)
    exact (Measure.map_apply hm hA).symm.trans (congrArg (fun μ : Measure ℕ => μ A)
      (kept_count_map u p hp))
  rw [he]


abbrev TaggedSample := (Clock × ℕ) → TaggedCell

def taggedLaw (r : ℝ≥0) : Measure TaggedSample :=
  Measure.infinitePi (fun i : Clock × ℕ => taggedCellLaw (rate r i.1))

instance (r : ℝ≥0) : IsProbabilityMeasure (taggedLaw r) := by
  unfold taggedLaw
  infer_instance

theorem map_tagged_cells (r q : ℝ≥0) (F : Clock → TaggedCell → Cell)
    (hm : ∀ a, Measurable (F a))
    (hl : ∀ a, Measure.map (F a) (taggedCellLaw (rate r a)) = cellLaw (rate q a)) :
    Measure.map (fun (ω : TaggedSample) (i : Clock × ℕ) => F i.1 (ω i)) (taggedLaw r) = law q := by
  unfold law
  apply Measure.eq_infinitePi _
  intro S A hA
  have hmeas : Measurable (fun (ω : TaggedSample) (i : Clock × ℕ) => F i.1 (ω i)) :=
    measurable_pi_lambda _ (fun i => (hm i.1).comp (measurable_pi_apply i))
  rw [Measure.map_apply hmeas (MeasurableSet.pi (Finset.countable_toSet S) (fun i hi => hA i hi))]
  have he : (fun (ω : TaggedSample) (i : Clock × ℕ) => F i.1 (ω i)) ⁻¹'
      Set.pi (↑S : Set (Clock × ℕ)) A = Set.pi (↑S : Set (Clock × ℕ)) (fun i => F i.1 ⁻¹' A i) := by
    ext ω
    simp [Set.mem_pi]
  rw [he, taggedLaw, Measure.infinitePi_pi _ (fun i hi => hm i.1 (hA i hi))]
  exact Finset.prod_congr rfl fun i hi => (Measure.map_apply (hm i.1) (hA i hi)).symm.trans
    (congrArg (fun μ : Measure Cell => μ (A i)) (hl i.1))

def upper (ω : TaggedSample) : Sample := fun i => upperCell (ω i)

theorem upper_map (r : ℝ≥0) : Measure.map upper (taggedLaw r) = law r :=
  map_tagged_cells r r (fun _ => upperCell) (fun _ => (measurable_fst.comp measurable_fst).prodMk
    measurable_snd) (fun a => upper_cell_map (rate r a))

def rateCell (r q : ℝ≥0) (a : Clock) : TaggedCell → Cell :=
  match a with
  | .inl _ => upperCell
  | .inr _ => thinCell ((q/r : ℝ≥0) : ℝ)

def atRate (r q : ℝ≥0) (ω : TaggedSample) : Sample :=
  fun i => rateCell r q i.1 (ω i)

theorem atRate_map {r q : ℝ≥0} (hr : 0 < r) (hq : q ≤ r) :
    Measure.map (atRate r q) (taggedLaw r) = law q := by
  refine map_tagged_cells r q (rateCell r q) ?_ ?_
  · rintro (_|_)
    · exact (measurable_fst.comp measurable_fst).prodMk measurable_snd
    · exact measurable_thinCell _
  · rintro (_|_)
    · exact upper_cell_map 1
    · change Measure.map (thinCell ((q/r : ℝ≥0):ℝ)) (taggedCellLaw r) = cellLaw q
      rw [thin_cell_map r (q/r) ((div_le_one₀ hr).2 hq), mul_comm, div_mul_cancel₀ _ hr.ne']


theorem readKept_surj {S : Finset ℕ} {k : ℕ} (hk : k ∈ S) :
    ∃ i < S.card, readKept S i = k := by
  let i := Fintype.equivFin S ⟨k,hk⟩
  refine ⟨i, by simpa using i.isLt, ?_⟩
  rw [readKept, dif_pos i.isLt]
  exact congrArg Subtype.val ((Fintype.equivFin S).symm_apply_apply ⟨k,hk⟩)

theorem kept_spec {p : ℝ} {v : Cell} {k : ℕ} :
    k ∈ kept p v ↔ k < v.1 ∧ v.2 k < p := by
  simp [kept,hits]

theorem arrow_mark_exists {ω : TaggedSample} {r q : ℝ≥0} {a b : ℕ} {x : ℝ}
    (hx : x ≠ 0) :
    x ∈ Set.range (fun i => mark (.inr (a,b)) i (atRate r q ω)) ↔
      ∃ j k : ℕ, k < (ω (.inr (a,b),j)).1.1 ∧
        (ω (.inr (a,b),j)).1.2 k < ((q/r : ℝ≥0):ℝ) ∧
        x = (j:ℝ) + (ω (.inr (a,b),j)).2 k := by
  let d : Clock := .inr (a,b)
  let p : ℝ := ((q/r : ℝ≥0):ℝ)
  constructor
  · rintro ⟨i, hi⟩
    change mark d i (atRate r q ω) = x at hi
    change (if i.unpair.2 < (kept p (ω (d,i.unpair.1)).1).card then
      (i.unpair.1:ℝ)+(ω (d,i.unpair.1)).2 (readKept (kept p (ω (d,i.unpair.1)).1) i.unpair.2)
      else 0) = x at hi
    split_ifs at hi with h
    · obtain ⟨hn,ht⟩ := kept_spec.mp (readKept_mem _ _ h)
      exact ⟨_,_,hn,ht,hi.symm⟩
    · exact (hx hi.symm).elim
  · rintro ⟨j,k,hn,ht,rfl⟩
    obtain ⟨i,hi,hk⟩ := readKept_surj (kept_spec.mpr ⟨hn,ht⟩ :
      k ∈ kept p (ω (d,j)).1)
    refine ⟨Nat.pair j i,?_⟩
    change (if (Nat.pair j i).unpair.2 < (kept p (ω (d,(Nat.pair j i).unpair.1)).1).card then
      ((Nat.pair j i).unpair.1:ℝ)+(ω (d,(Nat.pair j i).unpair.1)).2
        (readKept (kept p (ω (d,(Nat.pair j i).unpair.1)).1) (Nat.pair j i).unpair.2)
      else 0) = (j:ℝ)+(ω (d,j)).2 k
    simp [Nat.unpair_pair,hi,hk]

theorem arrow_mark_mono {ω : TaggedSample} {r q q' : ℝ≥0} (h : q ≤ q')
    {a b : ℕ} {x : ℝ} (hx : x ≠ 0)
    (hm : x ∈ Set.range (fun i => mark (.inr (a,b)) i (atRate r q ω))) :
    x ∈ Set.range (fun i => mark (.inr (a,b)) i (atRate r q' ω)) := by
  obtain ⟨j,k,hn,ht,he⟩ := (arrow_mark_exists hx).1 hm
  have hq : q/r ≤ q'/r := div_le_div_of_nonneg_right h bot_le
  exact (arrow_mark_exists hx).2 ⟨j,k,hn,ht.trans_le (by exact_mod_cast hq),he⟩

theorem recovery_mark_eq (ω : TaggedSample) (r q q' : ℝ≥0) (a i : ℕ) :
    mark (.inl a) i (atRate r q ω) = mark (.inl a) i (atRate r q' ω) := rfl


open InfinitePath Filter

def taggedMarks (r q : ℝ≥0) (ω : TaggedSample) : Marks :=
  InfiniteMeasurable.marks enumeration (atRate r q ω)

theorem clear_rate {r q q' : ℝ≥0} {ω : TaggedSample} {x : ℕ} {s t : ℝ}
    (h : Clear (taggedMarks r q ω) x s t) : Clear (taggedMarks r q' ω) x s t := h

theorem reach_mono_rate {r q q' : ℝ≥0} (hq : q ≤ q') {ω : TaggedSample}
    {G : Graph} {x y k : ℕ} {s t : ℝ} (hs : 0 ≤ s)
    (h : Reach G (taggedMarks r q ω) x s y t k) :
    Reach G (taggedMarks r q' ω) x s y t k := by
  induction h with
  | stay ht hc => exact .stay ht (clear_rate hc)
  | send ht hxy ha hc _ ih =>
      have hn := hs.trans_lt ht
      exact .send ht hxy (arrow_mark_mono hq hn.ne' ha) (clear_rate hc) (ih hn.le)

/-- Each point admitted by the strict target threshold is already admitted
at some approximating lower rate. This is pointwise on the shared sample. -/
theorem arrow_from_below {r q : ℝ≥0} (hr : 0 < r) (u : ℕ → ℝ≥0)
    (hnear : ∀ x : ℝ, x < q → ∃ n, x < u n)
    {ω : TaggedSample} {a b : ℕ} {t : ℝ} (ht : t ≠ 0)
    (hmark : t ∈ (taggedMarks r q ω).arrow a b) :
    ∃ n, t ∈ (taggedMarks r (u n) ω).arrow a b := by
  obtain ⟨j,k,hn,hk,he⟩ := (arrow_mark_exists ht).1 hmark
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [NNReal.coe_div, lt_div_iff₀ hr'] at hk
  obtain ⟨n,hn'⟩ := hnear _ hk
  rw [← lt_div_iff₀ hr', ← NNReal.coe_div] at hn'
  exact ⟨n,(arrow_mark_exists ht).2 ⟨j,k,hn,hn',he⟩⟩

theorem reach_from_below {r q : ℝ≥0} (hr : 0 < r) (u : ℕ → ℝ≥0) (hu : Monotone u)
    (hnear : ∀ x : ℝ, x < q → ∃ n, x < u n)
    {ω : TaggedSample} {G : Graph} {x y k : ℕ} {s t : ℝ} (hs : 0 ≤ s)
    (h : Reach G (taggedMarks r q ω) x s y t k) :
    ∃ n, Reach G (taggedMarks r (u n) ω) x s y t k := by
  induction h with
  | stay ht hc => exact ⟨0,.stay ht (clear_rate hc)⟩
  | send ht hxy ha hc _ ih =>
      have hn := hs.trans_lt ht
      obtain ⟨j,hj⟩ := arrow_from_below hr u hnear hn.ne' ha
      obtain ⟨l,hl⟩ := ih hn.le
      exact ⟨max j l, .send ht hxy (arrow_mark_mono (hu (le_max_left _ _)) hn.ne' hj)
        (clear_rate hc) (reach_mono_rate (hu (le_max_right _ _)) hn.le hl)⟩

def taggedExit (G : Graph) (A : Set ℕ) (n : ℕ) (t : ℝ) (r q : ℝ≥0) : Set TaggedSample :=
  {ω | exitsBy G (taggedMarks r q ω) A n t}

theorem taggedExit_mono (G : Graph) (A : Set ℕ) (n : ℕ) (t : ℝ) (r : ℝ≥0) :
    Monotone (taggedExit G A n t r) := by
  intro q q' h ω
  rintro ⟨s,hs,hst,y,⟨x,hx,k,hr⟩,hy⟩
  exact ⟨s,hs,hst,y,⟨x,hx,k,reach_mono_rate h le_rfl hr⟩,hy⟩

theorem taggedExit_from_below (G : Graph) (A : Set ℕ) (n : ℕ) (t : ℝ)
    {r q : ℝ≥0} (hr : 0 < r) (u : ℕ → ℝ≥0) (hu : Monotone u)
    (hnear : ∀ x : ℝ, x < q → ∃ n, x < u n) (hq : ∀ i, u i ≤ q) :
    taggedExit G A n t r q = ⋃ i, taggedExit G A n t r (u i) := by
  ext ω
  constructor
  · rintro ⟨s,hs,hst,y,⟨x,hx,k,hrch⟩,hy⟩
    obtain ⟨i,hi⟩ := reach_from_below hr u hu hnear le_rfl hrch
    exact Set.mem_iUnion.mpr ⟨i,s,hs,hst,y,⟨x,hx,k,hi⟩,hy⟩
  · intro h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact taggedExit_mono G A n t r (hq i) hi

theorem measurable_atRate (r q : ℝ≥0) : Measurable (atRate r q) := by
  apply measurable_pi_lambda
  rintro ⟨a,j⟩
  cases a with
  | inl _ =>
      exact ((measurable_fst.comp measurable_fst).prodMk measurable_snd).comp (measurable_pi_apply _)
  | inr _ => exact (measurable_thinCell _).comp (measurable_pi_apply _)

def baseExit (G : Graph) (A : Set ℕ) (n : ℕ) (t : ℝ) : Set Sample :=
  {ω | exitsBy G (InfiniteMeasurable.marks enumeration ω) A n t}

theorem measurable_baseExit (G : Graph) (A : Set ℕ) (n : ℕ) (t : ℝ) :
    MeasurableSet (baseExit G A n t) := by
  have he : baseExit G A n t = ⋃ y : ℕ, {ω | n ≤ y} ∩
      {ω | ∃ v, 0 ≤ v ∧ v ≤ t ∧ y ∈ state G (InfiniteMeasurable.marks enumeration ω) A v} := by
    ext ω
    constructor
    · rintro ⟨s,hs,ht,y,hy,hn⟩
      exact Set.mem_iUnion.mpr ⟨y,hn,s,hs,ht,hy⟩
    · intro h
      obtain ⟨y,hn,s,hs,ht,hy⟩ := Set.mem_iUnion.mp h
      exact ⟨s,hs,ht,y,hy,hn⟩
  rw [he]
  exact MeasurableSet.iUnion fun y => (MeasurableSet.const _).inter
    (InfiniteMeasurable.measurable_visited enumeration G A y t)

theorem taggedExit_mass (G : Graph) (A : Set ℕ) (n : ℕ) (t : ℝ)
    {r q : ℝ≥0} (hr : 0 < r) (hq : q ≤ r) :
    taggedLaw r (taggedExit G A n t r q) = law q (baseExit G A n t) := by
  change taggedLaw r ((atRate r q) ⁻¹' baseExit G A n t) = _
  rw [← Measure.map_apply (measurable_atRate r q) (measurable_baseExit G A n t), atRate_map hr hq]

theorem escape_monotone (G : Graph) (A : Set ℕ) (n : ℕ) (t : ℝ) :
    Monotone (fun q => law q (baseExit G A n t)) := by
  intro a b hab
  let R := max 1 b
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hb : b ≤ R := le_max_right _ _
  change law a (baseExit G A n t) ≤ law b (baseExit G A n t)
  rw [← taggedExit_mass G A n t hR (hab.trans hb), ← taggedExit_mass G A n t hR hb]
  exact measure_mono (taggedExit_mono G A n t R hab)

theorem escape_from_below (G : Graph) (A : Set ℕ) (n : ℕ) (t : ℝ)
    (q : ℝ≥0) (u : ℕ → ℝ≥0) (hu : Monotone u)
    (hnear : ∀ x : ℝ, x < q → ∃ n, x < u n) (hq : ∀ i, u i ≤ q) :
    law q (baseExit G A n t) = ⨆ i, law (u i) (baseExit G A n t) := by
  let R := max 1 q
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hqR : q ≤ R := le_max_right _ _
  rw [← taggedExit_mass G A n t hR hqR, taggedExit_from_below G A n t hR u hu hnear hq]
  calc
    _ = ⨆ i, taggedLaw R (taggedExit G A n t R (u i)) :=
      Monotone.measure_iUnion (μ := taggedLaw R) ((taggedExit_mono G A n t R).comp hu)
    _ = _ := congrArg iSup (funext fun i => taggedExit_mass G A n t hR ((hq i).trans hqR))

end
end PS.ClockThinning
