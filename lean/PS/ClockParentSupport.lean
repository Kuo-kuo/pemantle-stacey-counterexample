import PS.ClockParentExperiment
import PS.ClockAtlasOwnership

namespace PS.ClockParentSupport
open Set Finset ClockSpace ClockParentExperiment ClockPacketAtlas ClockAtlasOwnership
  ClockAtlasScope ClockAtlasRoute ClockFreshSupport ClockArrowSupport ExpanderThreshold
open scoped Classical NNReal
noncomputable section

def lowSet (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) : Set (I Z δ j r) :=
  lowCoords Z (j+1) (support Z δ j r)

theorem eq_rawSupport {Z : ℕ} {δ : ℝ≥0} {j r : ℕ} (i : RawI Z δ j r) :
    rawSupport Z δ j r i = atomSupport i := by
  ext ⟨c,t⟩
  cases i with
  | inl w =>
    simp only [rawSupport, rawClocks, atomSupport, rawLeft, rawRight, rawCell, Set.mem_setOf_eq,
      Finset.mem_image,Finset.mem_univ,true_and]
  | inr v =>
    simp only [rawSupport, rawClocks, atomSupport, rawLeft, rawRight, rawCell, Set.mem_setOf_eq,
      Finset.mem_singleton,ClockCanonicalAtlas.laneClock]

theorem physical_mem_low {Z : ℕ} {δ : ℝ≥0} {j r : ℕ} (i : RawI Z δ j r) :
    physical i ∈ lowSet Z δ j r ↔ i ∈ lowAtoms (j+1) := by
  change (∃ z ∈ rawSupport Z δ j r i, z ∈ low Z (j+1)) ↔
    (∃ z ∈ atomSupport i, z ∈ low Z (j+1))
  rw [eq_rawSupport]

theorem current_atom_outside {Z : ℕ} {δ : ℝ≥0} {j r : ℕ} {a : ℕ}
    (h : start ≤ j+1) (rev : Bool) (v : ClockConcreteLane.Chan (j+1))
    (s : ActiveCell (G Z δ j r))
    (rr : Route Z (hQ j) (requested Z j) (ClockArrowSupport.laneClock Z (j+1) rev v))
    (hs : Ioc (cellLeft s) (cellRight s) ⊆ laneWindow a (j+1) h rev v) :
    physical (rr.atom s) ∉ lowSet Z δ j r :=
  fun hL => current_lane_outside_low h a rev v rr s hs ((physical_mem_low _).mp hL)

theorem parent_older_owner {Z : ℕ} {δ : ℝ≥0} {j r : ℕ}
    (w : ReservoirAtom (Q j) (G Z δ j r)) (h : w.1.val < j+1) :
    physical (.inl w) ∈ lowSet Z δ j r :=
  (physical_mem_low _).mpr (older_owner_in_low w h)

theorem parent_atlas_outside {Z : ℕ} {δ : ℝ≥0} {j r : ℕ}
    (hj : J ≤ j) (i : TimelineGrid.Cell (G Z δ j r)) :
    (atlas Z δ j r ⟨j+1,mem_Q hj le_rfl⟩).idx i ∉ lowSet Z δ j r :=
  atlas_index_outside_low Z δ j r ⟨j+1,mem_Q hj le_rfl⟩ i

end
end PS.ClockParentSupport
