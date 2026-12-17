import PS.InfiniteMeasurable
import PS.Certificates
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! One probability space for countably many unit cells of all clocks.
The law picks a Poisson number of points per cell, then reads that many
independent uniform locations. Arbitrary-window splitting is separate. -/
namespace PS.ClockSpace
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

abbrev Clock := ℕ ⊕ (ℕ × ℕ)
abbrev Cell := ℕ × (ℕ → ℝ)
abbrev Sample := (Clock × ℕ) → Cell

def uniform : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform, Real.volume_Ioo]

def locations : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ => uniform)

instance : IsProbabilityMeasure locations := by
  unfold locations
  infer_instance

def rate (r : ℝ≥0) : Clock → ℝ≥0
  | .inl _ => 1
  | .inr _ => r

def cellLaw (u : ℝ≥0) : Measure Cell := (poissonMeasure u).prod locations

instance (u : ℝ≥0) : IsProbabilityMeasure (cellLaw u) := by
  unfold cellLaw
  infer_instance

def law (r : ℝ≥0) : Measure Sample :=
  Measure.infinitePi (fun j : Clock × ℕ => cellLaw (rate r j.1))

instance (r : ℝ≥0) : IsProbabilityMeasure (law r) := by
  unfold law
  infer_instance

set_option maxHeartbeats 1600000 in
theorem cell_cylinder (r : ℝ≥0) (s : Finset (Clock × ℕ))
    (A : (Clock × ℕ) → Set Cell) (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    law r (Set.pi (↑s : Set (Clock × ℕ)) A) =
      ∏ i ∈ s, cellLaw (rate r i.1) (A i) :=
  Measure.infinitePi_pi (X := fun _ : Clock × ℕ => Cell)
    (fun i => cellLaw (rate r i.1)) hA

theorem count_cylinder (r : ℝ≥0) (s : Finset (Clock × ℕ))
    (A : (Clock × ℕ) → Set ℕ) :
    law r {ω | ∀ i ∈ s, (ω i).1 ∈ A i} =
      ∏ i ∈ s, poissonMeasure (rate r i.1) (A i) := by
  let B (i : Clock × ℕ) := A i ×ˢ (univ : Set (ℕ → ℝ))
  have h : {ω : Sample | ∀ i ∈ s, (ω i).1 ∈ A i} = Set.pi (↑s : Set (Clock × ℕ)) B := by
    ext ω
    simp [Set.mem_pi, B]
  rw [h, cell_cylinder _ _ _ (fun i _ => (MeasurableSet.of_discrete : MeasurableSet (A i)).prod MeasurableSet.univ)]
  simp [B, cellLaw, Measure.prod_prod]

theorem count_map (r : ℝ≥0) (i : Clock × ℕ) :
    Measure.map (fun ω : Sample => (ω i).1) (law r) = poissonMeasure (rate r i.1) := by
  ext A hA
  have hm : Measurable (fun ω : Sample => (ω i).1) := measurable_fst.comp (measurable_pi_apply i)
  rw [Measure.map_apply hm hA]
  have hc := count_cylinder r {i} (fun _ => A)
  simpa using hc

theorem independent_counts (r : ℝ≥0) :
    iIndepFun (fun (i : Clock × ℕ) (ω : Sample) => (ω i).1) (law r) := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.2
  intro s A hA
  have he : (⋂ i ∈ s, (fun ω : Sample => (ω i).1) ⁻¹' A i) =
      {ω | ∀ i ∈ s, (ω i).1 ∈ A i} := by ext ω; simp
  rw [he,count_cylinder]
  apply Finset.prod_congr rfl
  intro i hi
  have hm : Measurable (fun ω : Sample => (ω i).1) := measurable_fst.comp (measurable_pi_apply i)
  rw [← count_map r i, Measure.map_apply hm (hA i hi)]

theorem location_cylinder (s : Finset ℕ) (A : ℕ → Set ℝ)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    locations (Set.pi (↑s : Set ℕ) A) = ∏ i ∈ s, uniform (A i) :=
  Measure.infinitePi_pi (fun _ => uniform) hA

theorem location_inside (k : ℕ) : ∀ᵐ q ∂locations, q k ∈ Ioo (0:ℝ) 1 := by
  have hm : MeasurableSet {q : ℕ → ℝ | q k ∈ Ioo (0:ℝ) 1} :=
    (measurable_pi_apply k) measurableSet_Ioo
  apply (ae_iff_measure_eq hm.nullMeasurableSet).2
  rw [measure_univ]
  have h := location_cylinder {k} (fun _ => Ioo (0:ℝ) 1) (fun _ _ => measurableSet_Ioo)
  have he : Set.pi (↑({k} : Finset ℕ) : Set ℕ) (fun _ => Ioo (0:ℝ) 1) =
      {q : ℕ → ℝ | q k ∈ Ioo (0:ℝ) 1} := by ext q; simp [Set.mem_pi]
  rw [he] at h
  simpa [uniform, Measure.restrict_apply, measurableSet_Ioo, Real.volume_Ioo] using h

theorem one_location_inside (r : ℝ≥0) (i : Clock × ℕ) (k : ℕ) :
    ∀ᵐ ω ∂law r, (ω i).2 k ∈ Ioo (0:ℝ) 1 := by
  let B : Set (ℕ → ℝ) := {q | q k ∈ Ioo (0:ℝ) 1}
  have hB : MeasurableSet B := (measurable_pi_apply k) measurableSet_Ioo
  have h := cell_cylinder r {i} (fun _ => (univ : Set ℕ) ×ˢ B)
    (fun _ _ => MeasurableSet.univ.prod hB)
  have he : Set.pi (↑({i} : Finset (Clock × ℕ)) : Set (Clock × ℕ))
      (fun _ => (univ : Set ℕ) ×ˢ B) = {ω : Sample | (ω i).2 k ∈ Ioo (0:ℝ) 1} := by
    ext ω; simp [B, Set.mem_pi]
  have hμ : locations B = 1 := by
    have hp := (ae_iff_measure_eq hB.nullMeasurableSet).1 (location_inside k)
    simpa using hp
  have hm : MeasurableSet {ω : Sample | (ω i).2 k ∈ Ioo (0:ℝ) 1} :=
    ((measurable_pi_apply k).comp (measurable_snd.comp (measurable_pi_apply i))) measurableSet_Ioo
  rw [he] at h
  apply (ae_iff_measure_eq hm.nullMeasurableSet).2
  simpa [cellLaw, Measure.prod_prod, hμ] using h

theorem all_locations_inside (r : ℝ≥0) :
    ∀ᵐ ω ∂law r, ∀ (i : Clock × ℕ) (k : ℕ), (ω i).2 k ∈ Ioo (0:ℝ) 1 := by
  simp only [ae_all_iff]
  exact one_location_inside r

def mark (a : Clock) (i : ℕ) (ω : Sample) : ℝ :=
  let j := i.unpair
  if j.2 < (ω (a,j.1)).1 then (j.1 : ℝ) + (ω (a,j.1)).2 j.2 else 0

theorem measurable_mark (a : Clock) (i : ℕ) : Measurable (mark a i) := by
  let j := i.unpair
  have hm : Measurable (fun ω : Sample => (ω (a,j.1)).1) :=
    measurable_fst.comp (measurable_pi_apply _)
  have hq : Measurable (fun ω : Sample => (ω (a,j.1)).2 j.2) :=
    (measurable_pi_apply _).comp (measurable_snd.comp (measurable_pi_apply _))
  change Measurable (fun ω : Sample =>
    if j.2 < (ω (a,j.1)).1 then (j.1 : ℝ) + (ω (a,j.1)).2 j.2 else 0)
  exact (measurable_const.add hq).ite (measurableSet_lt measurable_const hm) measurable_const

theorem mark_unit_iff {ω : Sample}
    (hω : ∀ (i : Clock × ℕ) (k : ℕ), (ω i).2 k ∈ Ioo (0:ℝ) 1)
    (a : Clock) (j i : ℕ) :
    mark a i ω ∈ Ioc (j : ℝ) ((j : ℝ)+1) ↔
      i.unpair.1 = j ∧ i.unpair.2 < (ω (a,j)).1 := by
  unfold mark
  dsimp only
  split_ifs with h
  · have hl := (hω (a,i.unpair.1) i.unpair.2).1
    have hu := (hω (a,i.unpair.1) i.unpair.2).2
    constructor
    · rintro ⟨ha,hb⟩
      have he : i.unpair.1 = j := by
        rcases lt_trichotomy i.unpair.1 j with hs | hs | hs
        · have hq : (i.unpair.1 : ℝ) + 1 ≤ j := by
            exact_mod_cast Nat.succ_le_iff.mpr hs
          linarith
        · exact hs
        · have hq : (j : ℝ) + 1 ≤ i.unpair.1 := by
            exact_mod_cast Nat.succ_le_iff.mpr hs
          linarith
      exact ⟨he, he ▸ h⟩
    · rintro ⟨he, _⟩
      subst j
      constructor <;> linarith
  · refine iff_of_false (fun hp => ?_) (fun ⟨he, hk⟩ => h (he.symm ▸ hk))
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
    exact (not_lt_of_ge hj) hp.1

theorem unit_nonempty_iff {ω : Sample}
    (hω : ∀ (i : Clock × ℕ) (k : ℕ), (ω i).2 k ∈ Ioo (0:ℝ) 1)
    (a : Clock) (j : ℕ) :
    (∃ i : ℕ, mark a i ω ∈ Ioc (j : ℝ) ((j : ℝ)+1)) ↔ 0 < (ω (a,j)).1 := by
  constructor
  · rintro ⟨i, hi⟩
    exact lt_of_le_of_lt (Nat.zero_le _) ((mark_unit_iff hω a j i).1 hi).2
  · intro h
    refine ⟨Nat.pair j 0, (mark_unit_iff hω a j _).2 ?_⟩
    rw [Nat.unpair_pair]
    exact ⟨rfl,h⟩

theorem unit_no_mark (r : ℝ≥0) (a : Clock) (j : ℕ) :
    law r {ω | ¬ ∃ i : ℕ, mark a i ω ∈ Ioc (j : ℝ) ((j : ℝ)+1)} =
      ENNReal.ofReal (Real.exp (-(rate r a : ℝ))) := by
  calc
    _ = law r {ω | (ω (a,j)).1 = 0} := by
      apply measure_congr
      filter_upwards [all_locations_inside r] with ω hω
      apply propext
      change (¬ ∃ i : ℕ, mark a i ω ∈ Ioc (j:ℝ) ((j:ℝ)+1)) ↔ (ω (a,j)).1 = 0
      rw [unit_nonempty_iff hω a j]
      omega
    _ = _ := Certificates.poisson_empty (measurable_fst.comp (measurable_pi_apply (a,j))) _
      (count_map r (a,j))

def enumeration : InfiniteMeasurable.Enumeration Sample where
  recover a := mark (.inl a)
  arrow a b := mark (.inr (a,b))
  measurable_recover a i := measurable_mark (.inl a) i
  measurable_arrow a b i := measurable_mark (.inr (a,b)) i

end
end PS.ClockSpace
