import PS.ClockRates
import PS.ClockCellVectors
import PS.CertificatesPaths

/-! Integer-time shift and independence for the actual common Harris
clock space. This supplies the probability ingredients for a finite seed
transmission to an independently sampled future. -/
namespace PS.ClockGlobalSeeds
open ClockSpace ClockRates InfinitePath InfiniteMeasure Set
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

abbrev CI := Clock × ℕ

def shiftIndex (N : ℕ) (i : CI) : CI := (i.1,N+i.2)

theorem shiftIndex_injective (N : ℕ) : Function.Injective (shiftIndex N) := by
  intro i j h
  have h1 := congrArg (fun p : CI => p.1) h
  change i.1 = j.1 at h1
  have h2 : N+i.2 = N+j.2 := congrArg (fun p : CI => p.2) h
  exact Prod.ext h1 (Nat.add_left_cancel h2)

def shift (N : ℕ) (ω : Sample) : Sample := fun i => ω (shiftIndex N i)

theorem shift_measurable (N : ℕ) : Measurable (shift N) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem shift_map (r : ℝ≥0) (N : ℕ) : Measure.map (shift N) (law r) = law r := by
  classical
  change Measure.map (shift N) (law r) = Measure.infinitePi (fun i : CI => cellLaw (rate r i.1))
  apply Measure.eq_infinitePi
  intro S A hA
  let f : CI ↪ CI := ⟨shiftIndex N,shiftIndex_injective N⟩
  have hf (i : CI) : Function.invFun (f : CI → CI) (f i) = i := Function.leftInverse_invFun f.injective i
  let B (i : CI) : Set Cell := A (Function.invFun f i)
  have hBi (i : CI) : B (f i) = A i := congrArg A (hf i)
  have hB (i : CI) (hi : i ∈ S.map f) : MeasurableSet (B i) := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    simpa only [hBi] using hA j hj
  have he : shift N ⁻¹' Set.pi (↑S : Set CI) A = Set.pi (↑(S.map f) : Set CI) B := by
    ext ω
    change (∀ i ∈ S, ω (f i) ∈ A i) ↔ (∀ i ∈ S.map f, ω i ∈ B i)
    constructor
    · intro h i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      simpa only [hBi] using h j hj
    · intro h i hi
      simpa only [hBi] using
        h (f i) (Finset.mem_map_of_mem f hi)
  rw [Measure.map_apply (shift_measurable N) (MeasurableSet.pi S.countable_toSet hA), he,
    cell_cylinder _ _ _ hB, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [hBi]
  rfl

def coordSpace (i : CI) : MeasurableSpace Sample :=
  MeasurableSpace.comap (fun ω => ω i) inferInstance

def sideSpace (S : Set CI) : MeasurableSpace Sample := ⨆ i ∈ S, coordSpace i

theorem sideSpace_indep (r : ℝ≥0) (S T : Set CI) (h : Disjoint S T) :
    Indep (sideSpace S) (sideSpace T) (law r) := by
  apply indep_iSup_of_disjoint (m := coordSpace) _ _ h
  · exact fun i => (measurable_pi_apply i).comap_le
  · exact (ClockCellVectors.independent_cells r).iIndep

theorem prefix_measurable (N : ℕ) (T : Finset CI) (A : CI → Set Cell)
    (hT : ∀ i ∈ T, i.2 < N) (hA : ∀ i ∈ T, MeasurableSet (A i)) :
    @MeasurableSet Sample (sideSpace {i | i.2 < N}) (Set.pi (↑T : Set CI) A) := by
  rw [show Set.pi (↑T : Set CI) A = ⋂ i : T, (fun ω : Sample => ω i.val) ⁻¹' A i.val by
    ext ω; simp [Set.mem_pi]]
  apply MeasurableSet.iInter
  intro i
  have hle : coordSpace i.val ≤ sideSpace {i | i.2 < N} :=
    le_iSup_of_le i.val (le_iSup_of_le (hT i.val i.property) le_rfl)
  exact hle _ ⟨A i.val,hA i.val i.property,rfl⟩

theorem shift_measurable_future (N : ℕ) :
    @Measurable Sample Sample (sideSpace {i | N ≤ i.2}) inferInstance (shift N) := by
  apply Measurable.of_comap_le
  change (⨆ i : CI, MeasurableSpace.comap (fun ω : Sample => ω i) inferInstance).comap (shift N) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun i => ?_
  rw [MeasurableSpace.comap_comp]
  change coordSpace (shiftIndex N i) ≤ sideSpace {i | N ≤ i.2}
  exact le_iSup_of_le (shiftIndex N i) (le_iSup_of_le (Nat.le_add_right _ _) le_rfl)

theorem prefix_future_factor (r : ℝ≥0) (N : ℕ) (T : Finset CI) (A : CI → Set Cell)
    (hT : ∀ i ∈ T, i.2 < N) (hA : ∀ i ∈ T, MeasurableSet (A i))
    (F : Set Sample) (hF : MeasurableSet F) :
    law r (Set.pi (↑T : Set CI) A ∩ shift N ⁻¹' F) =
      law r (Set.pi (↑T : Set CI) A) * law r F := by
  have h := sideSpace_indep r {i | i.2 < N} {i | N ≤ i.2}
    (Set.disjoint_left.mpr fun i hs ht => (not_lt_of_ge (show N ≤ i.2 from ht)) (show i.2 < N from hs))
  have hind := h.indepSet_of_measurableSet (prefix_measurable N T A hT hA)
    (shift_measurable_future N hF)
  have hshift : law r (shift N ⁻¹' F) = law r F := by
    rw [← Measure.map_apply (shift_measurable N) hF, shift_map]
  exact (IndepSet.measure_inter_eq_mul hind).trans (by rw [hshift])

end PS.ClockGlobalSeeds
