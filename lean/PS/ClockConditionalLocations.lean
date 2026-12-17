import PS.ClockSortLaw
import PS.ClockSpace

/-! A finite membership transcript is a measurable product rectangle.
Conditioning on the transcript restricts each coordinate to its recorded
bin and retains independence. Null transcripts have zero restricted law. -/

open MeasureTheory Set Finset
open scoped Classical ENNReal NNReal
noncomputable section
namespace PS.ClockConditionalLocations

variable {T I J : Type} [MeasurableSpace T]

/-- Normalized restriction, defined as the zero measure when the
conditioning event has probability zero. -/
def within (μ : Measure T) (S : Set T) : Measure T :=
  (μ S)⁻¹ • μ.restrict S

theorem within_apply (μ : Measure T) (S : Set T) {B : Set T}
    (hB : MeasurableSet B) : within μ S B = (μ S)⁻¹ * μ (B ∩ S) := by
  rw [within, Measure.smul_apply, Measure.restrict_apply hB, smul_eq_mul]

theorem within_zero (μ : Measure T) {S : Set T} (h : μ S = 0) :
    within μ S = 0 := by
  rw [within, Measure.restrict_eq_zero.mpr h, smul_zero]

theorem within_probability (μ : Measure T) [IsFiniteMeasure μ]
    {S : Set T} (h : μ S ≠ 0) : IsProbabilityMeasure (within μ S) := by
  constructor
  rw [within_apply _ _ MeasurableSet.univ, univ_inter]
  exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)

instance within_finite (μ : Measure T) [IsFiniteMeasure μ] (S : Set T) :
    IsFiniteMeasure (within μ S) := by
  by_cases h : μ S = 0
  · rw [within_zero _ h]
    infer_instance
  · letI := within_probability μ h
    infer_instance

instance within_noAtoms (μ : Measure T) [NoAtoms μ] (S : Set T) :
    NoAtoms (within μ S) := by
  constructor
  intro t
  rw [within, Measure.smul_apply, measure_singleton, smul_zero]

/-- In the finite-product law the product-bin transcript's mass is
the product of the individual bin masses. -/
theorem transcript_mass [Fintype I] (μ : I → Measure T) [∀ i, IsFiniteMeasure (μ i)]
    (S : I → Set T) :
    Measure.pi μ (Set.pi univ S) = ∏ i, μ i (S i) :=
  Measure.pi_pi μ S

theorem transcript_zero_iff [Fintype I] (μ : I → Measure T)
    [∀ i, IsFiniteMeasure (μ i)] (S : I → Set T) :
    Measure.pi μ (Set.pi univ S) = 0 ↔ ∃ i, μ i (S i) = 0 := by
  rw [transcript_mass, Finset.prod_eq_zero_iff]
  simp

/-- Exact product conditional law, including a null transcript on either side.
Measurability of the bins is not needed for this product identity. -/
theorem within_pi [Fintype I] (μ : I → Measure T) [∀ i, IsFiniteMeasure (μ i)]
    (S : I → Set T) :
    within (Measure.pi μ) (Set.pi univ S) = Measure.pi (fun i => within (μ i) (S i)) := by
  symm
  apply Measure.pi_eq
  intro U hU
  rw [within_apply _ _ (MeasurableSet.univ_pi hU), transcript_mass, ← Set.pi_inter_distrib,
    Measure.pi_pi]
  simp only [within_apply _ _ (hU _)]
  rw [Finset.prod_mul_distrib]
  rw [ENNReal.prod_inv_distrib]
  exact fun _ _ _ _ _ => Or.inr (measure_ne_top _ _)

/-- Remove the conditioning normalization in a joint probability identity.
This holds even for a null transcript. -/
theorem joint_apply [Fintype I] (μ : I → Measure T)
    [∀ i, IsFiniteMeasure (μ i)] (S : I → Set T) {A : Set (I → T)}
    (hA : MeasurableSet A) :
    Measure.pi μ (A ∩ Set.pi univ S) =
      (∏ i, μ i (S i)) * Measure.pi (fun i => within (μ i) (S i)) A := by
  rw [← within_pi, within_apply _ _ hA, ← transcript_mass]
  symm
  apply ENNReal.mul_inv_cancel_left'
  · exact fun h => measure_mono_null inter_subset_right h
  · exact fun h => (measure_ne_top _ _ h).elim

/-- Projection of a finite product of probability measures onto any
injective list of coordinates. -/
theorem map_select [Fintype I] [Fintype J] (f : J ↪ I)
    (μ : I → Measure T) [∀ i, IsProbabilityMeasure (μ i)] :
    Measure.map (fun x : I → T => fun j => x (f j)) (Measure.pi μ) =
      Measure.pi (fun j => μ (f j)) := by
  symm
  apply Measure.pi_eq
  intro A hA
  let B (i : I) := if hi : ∃ j, f j = i then A (Classical.choose hi) else univ
  have hb (j : J) : B (f j) = A j := by
    unfold B
    rw [dif_pos ⟨j,rfl⟩]
    exact congrArg A (f.injective (Classical.choose_spec (p := fun k => f k = f j) _))
  have he : (fun x : I → T => fun j => x (f j)) ⁻¹' Set.pi univ A = Set.pi univ B := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h i
      by_cases hi : ∃ j, f j = i
      · obtain ⟨j,rfl⟩ := hi
        simpa only [hb] using h j
      · simp [B,hi]
    · intro h j
      simpa only [hb] using h (f j)
  rw [Measure.map_apply (measurable_pi_lambda _ (fun j => measurable_pi_apply (f j)))
    (MeasurableSet.univ_pi hA), he, Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ ((univ : Finset J).map f))]
  · rw [Finset.prod_map]
    simp only [hb]
  · intro i _ hi
    have hni : ¬ ∃ j, f j = i := fun ⟨j,hj⟩ => hi (Finset.mem_map.mpr ⟨j,mem_univ _,hj⟩)
    simp [B,hni]

/-- Selected coordinates under a positive fixed transcript remain
independent with their prescribed within-bin distributions. -/
theorem map_select_within [Fintype I] [Fintype J] (f : J ↪ I)
    (μ : I → Measure T) [∀ i, IsFiniteMeasure (μ i)]
    (S : I → Set T) (hS : ∀ i, μ i (S i) ≠ 0) :
    Measure.map (fun x : I → T => fun j => x (f j))
        (within (Measure.pi μ) (Set.pi univ S)) =
      Measure.pi (fun j => within (μ (f j)) (S (f j))) := by
  rw [within_pi]
  letI : ∀ i, IsProbabilityMeasure (within (μ i) (S i)) := fun i => within_probability _ (hS i)
  exact map_select f _

/-- The common clock's unit-uniform distribution restricted to a bin S
is exactly its normalized restricted Lebesgue measure. -/
theorem within_unit_uniform (S : Set ℝ) (hS : MeasurableSet S) :
    within PS.ClockSpace.uniform S =
      (volume (S ∩ Ioo (0 : ℝ) 1))⁻¹ • volume.restrict (S ∩ Ioo (0 : ℝ) 1) := by
  rw [within,PS.ClockSpace.uniform,Measure.restrict_apply hS,Measure.restrict_restrict hS]

/-- Selected locations in a single bin are iid under the fixed transcript,
so they have the same uniform chronological permutation law as an
unconditioned iid vector. -/
theorem order_select_within [Fintype I] {n : ℕ} (f : Fin n ↪ I)
    (μ : Measure ℝ) [IsFiniteMeasure μ] [NoAtoms μ]
    (S : I → Set ℝ) (hS : ∀ i, μ (S i) ≠ 0)
    (B : Set ℝ) (hB : ∀ j, S (f j) = B) (hBp : μ B ≠ 0)
    (e : Equiv.Perm (Fin n)) :
    within (Measure.pi (fun _ : I => μ)) (Set.pi univ S)
      ((fun x : I → ℝ => fun j => x (f j)) ⁻¹' PS.ClockSortLaw.orderEvent e) =
      1 / (n.factorial : ℝ≥0∞) := by
  rw [← Measure.map_apply (measurable_pi_lambda _ (fun j => measurable_pi_apply (f j)))
    (PS.ClockSortLaw.measurable_orderEvent e), map_select_within f _ _ hS]
  simp only [hB]
  letI := within_probability μ hBp
  exact PS.ClockSortLaw.orderEvent_probability _ e

/-- Conditional restriction commutes with observation when the
conditioning event is a pullback of a measurable observed event. -/
theorem map_within {U : Type} [MeasurableSpace U]
    (μ : Measure T) {f : T → U} (hf : Measurable f)
    {S : Set U} (hS : MeasurableSet S) :
    Measure.map f (within μ (f ⁻¹' S)) = within (Measure.map f μ) S := by
  rw [within,within,Measure.map_smul,← Measure.restrict_map hf hS,
    Measure.map_apply hf hS]

/-- The actual countably many unit-uniform marks have the expected
finite-dimensional laws for every injectively selected finite list. -/
theorem locations_map_select [Fintype I] (f : I ↪ ℕ) :
    Measure.map (fun x : ℕ → ℝ => fun i => x (f i)) PS.ClockSpace.locations =
      Measure.pi (fun _ : I => PS.ClockSpace.uniform) := by
  symm
  apply Measure.pi_eq
  intro A hA
  let C := (univ : Finset I).map f
  let B (j : ℕ) := if hj : ∃ i, f i = j then A (Classical.choose hj) else Set.univ
  have hb (i : I) : B (f i) = A i := by
    unfold B
    rw [dif_pos ⟨i,rfl⟩]
    exact congrArg A (f.injective (Classical.choose_spec (p := fun k => f k = f i) _))
  have hm (j : ℕ) : MeasurableSet (B j) := by
    unfold B
    split
    · apply hA
    · exact MeasurableSet.univ
  have he : (fun x : ℕ → ℝ => fun i => x (f i)) ⁻¹' Set.pi univ A =
      Set.pi (C : Set ℕ) B := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h j hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
      simpa only [hb] using h i
    · intro h i
      simpa only [hb] using h (f i) (Finset.mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  rw [Measure.map_apply (measurable_pi_lambda _ (fun i => measurable_pi_apply (f i)))
    (MeasurableSet.univ_pi hA), he, PS.ClockSpace.location_cylinder C B (fun j _ => hm j)]
  rw [Finset.prod_map]
  simp only [hb]

/-- Exact conditional product law of the observed portion of the common
clock's unit-uniform sequence, including zero-probability transcripts. -/
theorem locations_map_within [Fintype I] (f : I ↪ ℕ) (S : I → Set ℝ)
    (hS : ∀ i, MeasurableSet (S i)) :
    Measure.map (fun x : ℕ → ℝ => fun i => x (f i))
      (within PS.ClockSpace.locations
        ((fun x : ℕ → ℝ => fun i => x (f i)) ⁻¹' Set.pi univ S)) =
      Measure.pi (fun i => within PS.ClockSpace.uniform (S i)) := by
  rw [map_within _ (measurable_pi_lambda _ (fun i => measurable_pi_apply (f i)))
    (MeasurableSet.univ_pi hS), locations_map_select, within_pi]

/-- Fixed transcript, one bin: the chronological word distribution of any
fixed labels on the selected coordinates. -/
theorem chronological_select_within [Fintype I] {n : ℕ} (f : Fin n ↪ I)
    (μ : Measure ℝ) [IsFiniteMeasure μ] [NoAtoms μ]
    (S : I → Set ℝ) (hS : ∀ i, μ (S i) ≠ 0)
    (B : Set ℝ) (hB : ∀ j, S (f j) = B) (hBp : μ B ≠ 0)
    {A : Type} [Fintype A] [DecidableEq A] (labels w : Fin n → A)
    (h : ∀ a, PS.ClockAssignment.count w a = PS.ClockAssignment.count labels a) :
    within (Measure.pi (fun _ : I => μ)) (Set.pi univ S)
      ((fun x : I → ℝ => fun j => x (f j)) ⁻¹'
        {x | labels ∘ PS.ClockSortLaw.sortIndex x = w}) =
      (∏ a, ((PS.ClockAssignment.count w a).factorial : ℝ≥0∞)) /
        (n.factorial : ℝ≥0∞) := by
  letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have hm : MeasurableSet {x | labels ∘ PS.ClockSortLaw.sortIndex x = w} :=
    PS.ClockSortLaw.measurable_sortIndex
      (show MeasurableSet {e : Equiv.Perm (Fin n) | labels ∘ e = w} from trivial)
  rw [← Measure.map_apply (measurable_pi_lambda _ (fun j => measurable_pi_apply (f j))) hm,
    map_select_within f _ _ hS]
  simp only [hB]
  letI := within_probability μ hBp
  exact PS.ClockSortLaw.chronological_pattern_probability _ _ _ h

/-- Joint chronological ordering and bin transcript, with no positivity
assumptions even on a bin of selected locations. -/
theorem joint_order_select [Fintype I] {n : ℕ} (f : Fin n ↪ I)
    (μ : Measure ℝ) [IsFiniteMeasure μ] [NoAtoms μ]
    (S : I → Set ℝ) (B : Set ℝ) (hB : ∀ j, S (f j) = B)
    (e : Equiv.Perm (Fin n)) :
    Measure.pi (fun _ : I => μ)
      (((fun x : I → ℝ => fun j => x (f j)) ⁻¹' PS.ClockSortLaw.orderEvent e) ∩
        Set.pi univ S) =
      (∏ i, μ (S i)) * (1 / (n.factorial : ℝ≥0∞)) := by
  by_cases hS : ∀ i, μ (S i) ≠ 0
  · by_cases hN : n = 0
    · subst n
      have he : PS.ClockSortLaw.orderEvent e = univ := by
        ext x
        simp only [PS.ClockSortLaw.orderEvent, Set.mem_setOf_eq, Set.mem_univ, iff_true]
        exact fun i => Fin.elim0 i
      simp [he,Measure.pi_pi]
    · let j : Fin n := ⟨0, Nat.pos_of_ne_zero hN⟩
      have hBp : μ B ≠ 0 := hB j ▸ hS (f j)
      rw [← order_select_within f μ S hS B hB hBp e, within_pi, joint_apply]
      exact (measurable_pi_lambda _ (fun j => measurable_pi_apply (f j)))
        (PS.ClockSortLaw.measurable_orderEvent e)
  · push_neg at hS
    obtain ⟨i,hi⟩ := hS
    rw [show (∏ i, μ (S i)) = 0 from Finset.prod_eq_zero (mem_univ i) hi, zero_mul]
    apply measure_mono_null inter_subset_right
    rw [Measure.pi_pi]
    exact Finset.prod_eq_zero (mem_univ i) hi

/-- Conditioning an independent product on two coordinate events and
then dropping the first coordinate keeps the second normalized law.
Only the dropped event must have positive mass. -/
theorem map_snd_within_prod {U : Type} [MeasurableSpace U] (μ : Measure T)
    (ν : Measure U) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A : Set T) (B : Set U) (hA : μ A ≠ 0) :
    Measure.map Prod.snd (within (μ.prod ν) (A ×ˢ B)) = within ν B := by
  rw [within,within,Measure.map_smul,← Measure.prod_restrict,Measure.map_snd_prod,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,Measure.prod_prod,smul_smul]
  congr 1
  rw [ENNReal.mul_inv (by simp [hA]) (by simp [measure_ne_top μ A]),mul_right_comm,
    ENNReal.inv_mul_cancel hA (measure_ne_top _ _),one_mul]

/-- Conditional location vector within a real cell with fixed total and
bin labels, with the null convention made explicit when the Poisson
count itself has zero probability. -/
theorem cell_locations_map_within [Fintype I] (u : ℝ≥0) (k : ℕ)
    (f : I ↪ ℕ) (S : I → Set ℝ) (hS : ∀ i, MeasurableSet (S i)) :
    Measure.map (fun x : PS.ClockSpace.Cell => fun i => x.2 (f i))
      (within (PS.ClockSpace.cellLaw u)
        (({k} : Set ℕ) ×ˢ ((fun x : ℕ → ℝ => fun i => x (f i)) ⁻¹' Set.pi univ S))) =
      if ProbabilityTheory.poissonMeasure u ({k} : Set ℕ) = 0 then 0 else
        Measure.pi (fun i => within PS.ClockSpace.uniform (S i)) := by
  by_cases hK : ProbabilityTheory.poissonMeasure u ({k} : Set ℕ) = 0
  · rw [if_pos hK,within_zero,Measure.map_zero]
    rw [PS.ClockSpace.cellLaw,Measure.prod_prod,hK,zero_mul]
  · rw [if_neg hK]
    change Measure.map ((fun x : ℕ → ℝ => fun i => x (f i)) ∘ Prod.snd) _ = _
    rw [← Measure.map_map (measurable_pi_lambda _ (fun i => measurable_pi_apply (f i))) measurable_snd,
      PS.ClockSpace.cellLaw,map_snd_within_prod _ _ _ _ hK,
      locations_map_within f S hS]

end PS.ClockConditionalLocations
