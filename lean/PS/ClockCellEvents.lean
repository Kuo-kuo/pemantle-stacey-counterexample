import PS.ClockCellVectors

/-! Events depending on disjoint finite groups of unit cells are independent.
The groups need not all have the same size, and may be empty. -/
namespace PS.ClockCellEvents
open Set Finset MeasureTheory ProbabilityTheory ClockSpace ClockCellVectors
open scoped NNReal ENNReal
noncomputable section

def cylinderEvent (s : Finset CI) (A : CI → Set Cell) : Set Sample :=
  Set.pi (↑s : Set CI) A

theorem cylinderEvent_measurable (s : Finset CI) {A : CI → Set Cell}
    (hA : ∀ i ∈ s, MeasurableSet (A i)) : MeasurableSet (cylinderEvent s A) :=
  MeasurableSet.pi (Finset.countable_toSet s) hA

theorem independent_cylinderEvents {I : Type} (r : ℝ≥0) (T : I → Finset CI)
    (A : I → CI → Set Cell) (hA : ∀ j i, i ∈ T j → MeasurableSet (A j i))
    (hd : Pairwise fun j k => Disjoint (T j) (T k)) :
    iIndepSet (fun j => cylinderEvent (T j) (A j)) (law r) := by
  classical
  apply (iIndepSet_iff_meas_biInter (fun j => cylinderEvent_measurable _ (hA j))).2
  intro s
  let B (i : CI) : Set Cell := if h : ∃ j ∈ s, i ∈ T j then A (Classical.choose h) i else univ
  have hB (j : I) (hj : j ∈ s) (i : CI) (hi : i ∈ T j) : B i = A j i := by
    have h : ∃ j ∈ s, i ∈ T j := ⟨j,hj,hi⟩
    unfold B
    rw [dif_pos h]
    have he : Classical.choose h = j := by
      by_contra hn
      exact Finset.disjoint_left.mp (hd hn) (Classical.choose_spec h).2 hi
    rw [he]
  have hm (i : CI) (hi : i ∈ s.biUnion T) : MeasurableSet (B i) := by
    obtain ⟨j,hj,hij⟩ := Finset.mem_biUnion.mp hi
    rw [hB j hj i hij]
    exact hA j i hij
  have he : (⋂ j ∈ s, cylinderEvent (T j) (A j)) =
      cylinderEvent (s.biUnion T) B := by
    ext ω
    simp only [Set.mem_iInter, cylinderEvent, Set.mem_pi, Finset.mem_coe]
    constructor
    · intro h i hi
      obtain ⟨j,hj,hij⟩ := Finset.mem_biUnion.mp hi
      rw [hB j hj i hij]
      exact h j hj i hij
    · intro h j hj i hij
      rw [← hB j hj i hij]
      exact h i (Finset.mem_biUnion.mpr ⟨j,hj,hij⟩)
  rw [he,cylinderEvent,cell_cylinder r (s.biUnion T) B hm,Finset.prod_biUnion
    (fun _ _ _ _ hjk => hd hjk)]
  apply Finset.prod_congr rfl
  intro j hj
  rw [cylinderEvent, cell_cylinder r (T j) (A j) (hA j)]
  exact Finset.prod_congr rfl (fun i hi => congrArg _ (hB j hj i hi))

theorem independent_ae_events {I : Type} (r : ℝ≥0) (T : I → Finset CI)
    (A : I → CI → Set Cell) (hA : ∀ j i, i ∈ T j → MeasurableSet (A j i))
    (hd : Pairwise fun j k => Disjoint (T j) (T k)) (E : I → Set Sample)
    (hE : ∀ j, MeasurableSet (E j))
    (he : ∀ j, cylinderEvent (T j) (A j) =ᵐ[law r] E j) :
    iIndepSet E (law r) := by
  classical
  apply (iIndepSet_iff_meas_biInter hE).2
  intro s
  have hfin : ∀ᵐ ω ∂law r, ∀ j : s,
      cylinderEvent (T j.1) (A j.1) ω = E j.1 ω := ae_all_iff.2 (fun j => he j.1)
  have hInt : (⋂ j ∈ s, cylinderEvent (T j) (A j)) =ᵐ[law r] (⋂ j ∈ s, E j) := by
    filter_upwards [hfin] with ω hω
    apply propext
    change (ω ∈ ⋂ j ∈ s, cylinderEvent (T j) (A j)) ↔ (ω ∈ ⋂ j ∈ s, E j)
    simp only [Set.mem_iInter]
    constructor
    · intro h j hj
      have hEq : (ω ∈ cylinderEvent (T j) (A j)) = (ω ∈ E j) := hω ⟨j,hj⟩
      exact Eq.mp hEq (h j hj)
    · intro h j hj
      have hEq : (ω ∈ cylinderEvent (T j) (A j)) = (ω ∈ E j) := hω ⟨j,hj⟩
      exact Eq.mpr hEq (h j hj)
  rw [← measure_congr hInt, (independent_cylinderEvents r T A hA hd).meas_biInter]
  exact Finset.prod_congr rfl (fun j _ => measure_congr (he j))

end
end PS.ClockCellEvents
