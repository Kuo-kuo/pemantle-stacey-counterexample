import PS.ClockPacketAtlas
import PS.ClockFreshSupport

/-! Scope of a finite atlas coordinate. The low transcript may access a
whole packet only if some declared physical read of that packet is low.
A packet wholly inside one real high query can never be in this set. -/
namespace PS.ClockAtlasScope
open Set Finset ClockSpace ClockPacketAtlas ClockFreshSupport ClockArrowSupport
open ExpanderThreshold Certificates
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def requested (Z J j : ℕ) : Finset Clock :=
  (Finset.univ.image (ClockConcreteBase.clock Z)) ∪
    (insert (.inl 0) ((Finset.range (j+1)).image
      (fun k => .inl (Arms.rail (Concrete.originalPlan Z) k)))) ∪
    (Finset.Icc J j).biUnion (fun k =>
      (Finset.univ : Finset (Bool × ClockConcreteLane.Chan k)).image
        (fun p => laneClock Z k p.1 p.2))

theorem requested_star (Z J j : ℕ) (v : StarChannel Z) :
    ClockConcreteBase.clock Z v ∈ requested Z J j := by
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

theorem requested_hub (Z J j : ℕ) : Sum.inl 0 ∈ requested Z J j := by
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))

theorem requested_rail (Z J j : ℕ) {k : ℕ} (hk : k ≤ j) :
    Sum.inl (Arms.rail (Concrete.originalPlan Z) k) ∈ requested Z J j := by
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))))

theorem requested_lane (Z J j : ℕ) {k : ℕ} (hJ : J ≤ k) (hj : k ≤ j)
    (rev : Bool) (v : ClockConcreteLane.Chan k) :
    laneClock Z k rev v ∈ requested Z J j := by
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k,Finset.mem_Icc.mpr ⟨hJ,hj⟩,
    Finset.mem_image_of_mem (fun p => laneClock Z k p.1 p.2) (Finset.mem_univ (rev,v))⟩)

variable {I : Type}

def lowCoords (Z j : ℕ) (support : I → Set (Clock × ℝ)) : Set I :=
  {i | ∃ z ∈ support i, z ∈ low Z j}

theorem outside_low {Z j : ℕ} (hj : start ≤ j) {support : I → Set (Clock × ℝ)} {i : I}
    (h : support i ⊆ high Z j hj) : i ∉ lowCoords Z j support := by
  rintro ⟨z,hz,hL⟩
  exact Set.disjoint_left.mp (high_disjoint_low Z j hj) (h hz) hL

theorem in_low_of_owned {Z j : ℕ} {support : I → Set (Clock × ℝ)} {i : I}
    {c : Clock} {s t : ℝ} (hst : s < t)
    (hS : ∀ x ∈ Ioc s t, (c,x) ∈ support i) (hL : ∀ x ∈ Ioc s t, (c,x) ∈ low Z j) :
    i ∈ lowCoords Z j support :=
  ⟨(c,t),hS t ⟨hst,le_rfl⟩,hL t ⟨hst,le_rfl⟩⟩

theorem atom_high_of_lane {Z j : ℕ} (hj : start ≤ j) {support : I → Set (Clock × ℝ)}
    {i : I} (a : ℕ) (rev : Bool) (v : ClockConcreteLane.Chan j)
    (h : ∀ z ∈ support i, z.1 = laneClock Z j rev v ∧ z.2 ∈ laneWindow a j hj rev v) :
    i ∉ lowCoords Z j support := by
  apply outside_low hj
  intro z hz
  exact Or.inl ⟨a,rev,v,(h z hz).1,(h z hz).2⟩

theorem atom_high_of_reservoir {Z j : ℕ} (hj : start ≤ j) {support : I → Set (Clock × ℝ)}
    {i : I} (h : support i ⊆ reservoir Z j hj) : i ∉ lowCoords Z j support :=
  outside_low hj (fun _ hz => Or.inr (h hz))

end
end PS.ClockAtlasScope
