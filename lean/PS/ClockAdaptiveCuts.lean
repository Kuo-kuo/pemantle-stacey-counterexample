import PS.ClockConcreteCuts

/-! Choose a candidate scan using only the already observed finite rosters
and finite safety flags. The choice function never inspects a high-layer
gate or reservoir mark. -/
namespace PS.ClockAdaptiveCuts
open Set Finset ClockSpace ClockConcreteSafety ClockConcreteCuts ClockBridgeSchedule
open Recurrence Union Hierarchy
open scoped NNReal Classical
noncomputable section

structure PairWitness {j r : ℕ} (C : Hierarchy.Children j)
    (a b : Fin (B (j+1))) (safe : Finset ℕ) where
  front : Fin (Timeline.count (j+1)) → ℕ
  back : Fin (Timeline.count (j+1)) → ℕ
  cuts : Cuts (Timeline.count (j+1))
  front_mem : ∀ i, front i ∈ Packing.slice (anchors (C a))
    ((anchors (C a)).card - trim j) (trim j) ∧ front i ∈ safe
  back_mem : ∀ i, back i ∈ Packing.slice (anchors (C b)) 0 (trim j) ∧ back i ∈ safe
  center : cuts.center = (St j r a + L j : ℕ)
  width : ∀ h3 : 3 ≤ j, cuts.width = duration j h3
  buffer : (cuts.buffer : ℝ) = Real.exp (Count.level (j+1))
  anchors_eq : ∀ i, cuts.front i = front i ∧ cuts.back i = back i
  lengths : ∀ i, (before cuts i : ℝ) ≤ L (j+1) ∧ (after cuts i : ℝ) ≤ L (j+1)

def select {j r : ℕ} (C : Hierarchy.Children j)
    (a b : Fin (B (j+1))) (safe : Finset ℕ) : Option (@PairWitness j r C a b safe) :=
  if h : Nonempty (@PairWitness j r C a b safe) then some (Classical.choice h) else none

theorem select_some {j r : ℕ} (C : Hierarchy.Children j)
    (a b : Fin (B (j+1))) (safe : Finset ℕ) (h : Nonempty (@PairWitness j r C a b safe)) :
    ∃ P, @select j r C a b safe = some P := by
  unfold select
  rw [dif_pos h]
  exact ⟨Classical.choice h,rfl⟩

def actualSafe (Z j r : ℕ) (ω : Sample) : Finset ℕ :=
  (Hierarchy.interval (j+1) r).filter (fun k => r * L (j+1) < k ∧ Clean Z (j+1) ω k)

theorem select_actual_pair (Z : ℕ) {J j r : ℕ} (hJ : 14000 ≤ J) (hj : J ≤ j)
    (C : Hierarchy.Children j) (ω : Sample)
    (hsub : ∀ a, anchors (C a) ⊆ Hierarchy.interval j (Hierarchy.childId j r a))
    (hsize : ∀ a, C a ≠ none → floorCount J j ≤ (anchors (C a)).card)
    {a b : Fin (B (j+1))} (hab : a < b) (ha : C a ≠ none) (hb : C b ≠ none)
    (hua : ω ∉ HierarchyUniform.hazard (childUnsafe Z) j r a)
    (hub : ω ∉ HierarchyUniform.hazard (childUnsafe Z) j r b) :
    ∃ P, @select j r C a b (actualSafe Z j r ω) = some P := by
  apply select_some
  obtain ⟨f,g,S,hf,hg,hcenter,hwidth,hbuffer,hanchors,hlengths,hinside⟩ :=
    actual_pair_cuts Z hJ hj C ω hsub hsize hab ha hb hua hub
  refine ⟨⟨f,g,S,?_,?_,hcenter,(fun _ => hwidth),hbuffer,hanchors,hlengths⟩⟩
  · intro i
    obtain ⟨hfi,hclean⟩ := hf i
    refine ⟨hfi,Finset.mem_filter.mpr ⟨?_,(hinside i).1,hclean⟩⟩
    exact Hierarchy.child_subset j r a (hsub a (Packing.slice_subset _ _ _ hfi))
  · intro i
    obtain ⟨hgi,hclean⟩ := hg i
    refine ⟨hgi,Finset.mem_filter.mpr ⟨?_,(hinside i).2,hclean⟩⟩
    exact Hierarchy.child_subset j r b (hsub b (Packing.slice_subset _ _ _ hgi))

theorem selected_clear {Z j r : ℕ} (C : Hierarchy.Children j)
    {a b : Fin (B (j+1))} (ω : Sample)
    (P : @PairWitness j r C a b (actualSafe Z j r ω))
    (i : Fin (Timeline.count (j+1))) :
    ClockBridgePathSound.leftClear Z (j+1) (P.front i) ω ∧
      ClockBridgePathSound.rightClear Z (j+1) (P.back i) ω :=
  ⟨(clean_agrees Z j ω _ (Finset.mem_filter.mp (P.front_mem i).2).2.2).1,
   (clean_agrees Z j ω _ (Finset.mem_filter.mp (P.back_mem i).2).2.2).2⟩

end
end PS.ClockAdaptiveCuts
