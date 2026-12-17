import PS.ClockHierarchyGrid
import PS.ClockLaneLocal
import PS.ClockPublicReads
import PS.ClockBaseBlocks

/-! Exact occupancies of the fine physical cells suffice for all
zero-versus-nonzero count decisions. No null-set hypotheses are used. -/
namespace PS.ClockOccupancyReads
open Set Finset TimelineGrid ClockHierarchyGrid ClockSpace ClockCountSum
open ClockLaneLocal Certificates
open scoped Classical NNReal
noncomputable section

def cellWindow (G : Finset ℝ) (i : Cell G) : Set ℝ :=
  Ioc (time G i) (atNat G (i.val+1))

theorem ioc_refine_cover {G : Finset ℝ} {s t x : ℝ}
    (hs : s ∈ G) (ht : t ∈ G) :
    x ∈ Ioc s t ↔ ∃ i ∈ refineCells hs ht, x ∈ cellWindow G i := by
  constructor
  · intro hx
    let S := G.filter (fun y => y < x)
    have hS : S.Nonempty := ⟨s,Finset.mem_filter.mpr ⟨hs,hx.1⟩⟩
    let y := S.max' hS
    have hy := Finset.mem_filter.mp (S.max'_mem hS)
    let i := rank hy.1
    have hsY : s ≤ y := S.le_max' s (Finset.mem_filter.mpr ⟨hs,hx.1⟩)
    have hyT : y < t := hy.2.trans_le hx.2
    have hi : i ∈ refineCells hs ht := mem_cells_time.mpr
      ⟨by simpa only [i,time_rank] using hsY, by simpa only [i,time_rank] using hyT⟩
    have hiT := (mem_cells.mp hi).2
    have hn : i.val+1 < G.card := (Nat.succ_le_of_lt hiT).trans_lt (rank ht).isLt
    refine ⟨i,hi,⟨by simpa only [i,time_rank] using hy.2,?_⟩⟩
    by_contra! h
    have hnext : atNat G (i.val+1) ∈ G := by
      rw [← next_time i hn]
      exact time_mem _ _
    have hh := S.le_max' (atNat G (i.val+1)) (Finset.mem_filter.mpr ⟨hnext,h⟩)
    exact (not_le_of_gt (next_strict i hn)) (by simpa only [i,time_rank,y] using hh)
  · rintro ⟨i,hi,hx⟩
    have h := refineCells_bounds hs ht hi
    exact ⟨h.1.trans_lt hx.1,hx.2.trans h.2⟩

def Sound {G : Finset ℝ} (obs : Sample → Clock → Cell G → Bool) : Prop :=
  ∀ ω c i, obs ω c i = true ↔ ∃ k, mark c k ω ∈ cellWindow G i

theorem hit_iff_cells {G : Finset ℝ} {obs : Sample → Clock → Cell G → Bool}
    (hobs : Sound obs) (ω : Sample) (c : Clock) {s t : ℝ} (hs : s ∈ G) (ht : t ∈ G) :
    (∃ k, mark c k ω ∈ Ioc s t) ↔ ∃ i ∈ refineCells hs ht, obs ω c i = true := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨i,hi,hm⟩ := (ioc_refine_cover hs ht).mp hk
    exact ⟨i,hi,(hobs ω c i).mpr ⟨k,hm⟩⟩
  · rintro ⟨i,hi,hb⟩
    obtain ⟨k,hk⟩ := (hobs ω c i).mp hb
    exact ⟨k,(ioc_refine_cover hs ht).mpr ⟨i,hi,hk⟩⟩

theorem hit_congr {G : Finset ℝ} {obs : Sample → Clock → Cell G → Bool}
    (hobs : Sound obs) {ω ω' : Sample} {c : Clock} {s t : ℝ} (hs : s ∈ G) (ht : t ∈ G)
    (h : ∀ i ∈ refineCells hs ht, obs ω c i = obs ω' c i) :
    (∃ k, mark c k ω ∈ Ioc s t) ↔ ∃ k, mark c k ω' ∈ Ioc s t := by
  rw [hit_iff_cells hobs ω c hs ht,hit_iff_cells hobs ω' c hs ht]
  exact ⟨fun ⟨i,hi,hb⟩ => ⟨i,hi,(h i hi).symm.trans hb⟩,
    fun ⟨i,hi,hb⟩ => ⟨i,hi,(h i hi).trans hb⟩⟩

def SameIn {G : Finset ℝ} (obs : Sample → Clock → Cell G → Bool)
    (ω ω' : Sample) (c : Clock) (s t : ℝ) : Prop :=
  ∀ i : Cell G, i.val+1 < G.card → s ≤ time G i → atNat G (i.val+1) ≤ t →
    obs ω c i = obs ω' c i

theorem hit_congr_of_sameIn {G : Finset ℝ} {obs : Sample → Clock → Cell G → Bool}
    (hobs : Sound obs) {ω ω' : Sample} {c : Clock} {s t : ℝ} (hs : s ∈ G) (ht : t ∈ G)
    (h : SameIn obs ω ω' c s t) :
    (∃ k, mark c k ω ∈ Ioc s t) ↔ ∃ k, mark c k ω' ∈ Ioc s t :=
  hit_congr hobs hs ht (fun i hi => h i
    ((Nat.succ_le_of_lt (mem_cells.mp hi).2).trans_lt (rank ht).isLt)
    (refineCells_bounds hs ht hi).1 (refineCells_bounds hs ht hi).2)

theorem localGate_congr_of_occupancy {G : Finset ℝ} {obs : Sample → Clock → Cell G → Bool}
    (hobs : Sound obs) {ω ω' : Sample} {I : Type}
    (c : I → Clock) (s t : I → ℝ) (e : I → Bool)
    (hs : ∀ i, s i ∈ G) (ht : ∀ i, t i ∈ G)
    (he : ∀ i, SameIn obs ω ω' (c i) (s i) (t i)) :
    ω ∈ localGate c (fun i => Ioc (s i) (t i)) e ↔
      ω' ∈ localGate c (fun i => Ioc (s i) (t i)) e := by
  change (∀ i, localBit (e i) (c i) _ ω = true) ↔ ∀ i, localBit (e i) (c i) _ ω' = true
  apply forall_congr'
  intro i
  have h := hit_congr_of_sameIn hobs (hs i) (ht i) (he i)
  have hh : emptyWindow (c i) (Ioc (s i) (t i)) ω ↔
      emptyWindow (c i) (Ioc (s i) (t i)) ω' := not_congr h
  unfold localBit
  by_cases hh' : emptyWindow (c i) (Ioc (s i) (t i)) ω
  · rw [decide_eq_true hh',decide_eq_true (hh.mp hh')]
  · rw [decide_eq_false hh',decide_eq_false (fun he' => hh' (hh.mpr he'))]

theorem bottom_sample_congr {G : Finset ℝ} {obs : Sample → Clock → Cell G → Bool}
    (hobs : Sound obs) {ω ω' : Sample} (Z : ℕ) (a : ℝ) (δ : ℝ≥0)
    (hs : ∀ v, ClockConcreteBase.lower Z a δ v ∈ G)
    (ht : ∀ v, ClockConcreteBase.upper Z a δ v ∈ G)
    (he : ∀ v : ClockConcreteBase.Slot Z, SameIn obs ω ω' (ClockConcreteBase.clock Z v.2)
      (ClockConcreteBase.lower Z a δ v) (ClockConcreteBase.upper Z a δ v)) :
    ClockBaseBlocks.sample Z a δ ω = ClockBaseBlocks.sample Z a δ ω' := by
  have hh (v : ClockConcreteBase.Slot Z) : ClockBaseBlocks.hit Z a δ v ω ↔
      ClockBaseBlocks.hit Z a δ v ω' :=
    hit_congr_of_sameIn hobs (hs v) (ht v) (he v)
  funext k
  unfold ClockBaseBlocks.sample
  congr 1
  funext c
  unfold ClockBaseBlocks.bitRead
  by_cases h : ClockBaseBlocks.hit Z a δ (k,c) ω
  · rw [if_pos h,if_pos ((hh (k,c)).mp h)]
  · rw [if_neg h,if_neg (fun hn => h ((hh (k,c)).mpr hn))]

theorem bottom_accepted_congr {G : Finset ℝ} {obs : Sample → Clock → Cell G → Bool}
    (hobs : Sound obs) {ω ω' : Sample} (Z : ℕ) (a : ℝ) (δ : ℝ≥0)
    (hs : ∀ v, ClockConcreteBase.lower Z a δ v ∈ G)
    (ht : ∀ v, ClockConcreteBase.upper Z a δ v ∈ G)
    (he : ∀ v : ClockConcreteBase.Slot Z, SameIn obs ω ω' (ClockConcreteBase.clock Z v.2)
      (ClockConcreteBase.lower Z a δ v) (ClockConcreteBase.upper Z a δ v)) :
    ClockBaseBlocks.accepted Z a δ ω = ClockBaseBlocks.accepted Z a δ ω' := by
  simp only [ClockBaseBlocks.accepted,bottom_sample_congr hobs Z a δ hs ht he]

theorem unsafeBit_congr {G : Finset ℝ} {obs : Sample → Clock → Cell G → Bool}
    (hobs : Sound obs) {ω ω' : Sample} (Z j l a : ℕ)
    (hs : ∀ k : Fin l, ClockConcreteSafety.lower j a k ∈ G)
    (ht : ∀ k : Fin l, ClockConcreteSafety.upper j a k ∈ G)
    (he : ∀ (k : Fin l) (v : Fin (j+2)), SameIn obs ω ω' (ClockConcreteSafety.label Z (k,v))
      (ClockConcreteSafety.lower j a k) (ClockConcreteSafety.upper j a k)) :
    ClockConcreteSafety.unsafeBit Z j l a ω = ClockConcreteSafety.unsafeBit Z j l a ω' := by
  funext k
  unfold ClockConcreteSafety.unsafeBit
  apply ClockBaseBlocks.bit_agree
  rw [ClockConcreteSafety.nzero_iff,ClockConcreteSafety.nzero_iff]
  apply forall_congr'
  intro i
  unfold ClockConcreteSafety.count
  rw [soundCount_zero,soundCount_zero]
  exact not_congr (hit_congr_of_sameIn hobs (hs k) (ht k) (he k i))

theorem actualSafe_congr {G : Finset ℝ} {obs : Sample → Clock → Cell G → Bool}
    (hobs : Sound obs) {ω ω' : Sample} (Z j r : ℕ)
    (hs : ∀ k : Fin (Recurrence.L (j+1)), ClockConcreteSafety.lower (j+1) (r*Recurrence.L (j+1)) k ∈ G)
    (ht : ∀ k : Fin (Recurrence.L (j+1)), ClockConcreteSafety.upper (j+1) (r*Recurrence.L (j+1)) k ∈ G)
    (he : ∀ (k : Fin (Recurrence.L (j+1))) (v : Fin (j+3)),
      SameIn obs ω ω' (ClockConcreteSafety.label Z (k,v))
        (ClockConcreteSafety.lower (j+1) (r*Recurrence.L (j+1)) k)
        (ClockConcreteSafety.upper (j+1) (r*Recurrence.L (j+1)) k)) :
    ClockAdaptiveCuts.actualSafe Z j r ω = ClockAdaptiveCuts.actualSafe Z j r ω' := by
  simp only [ClockPublicReads.actualSafe_fromBits,unsafeBit_congr hobs _ _ _ _ hs ht he]

theorem forward_gate_congr {G : Finset ℝ} {obs : Sample → Clock → Cell G → Bool}
    (hobs : Sound obs) {ω ω' : Sample} (Z j : ℕ) (a : ℝ) (w : ℝ≥0)
    (hs : ∀ v, ClockConcreteLane.lower j a w v ∈ G)
    (ht : ∀ v, ClockConcreteLane.upper j a w v ∈ G)
    (he : ∀ v, SameIn obs ω ω' (ClockConcreteLane.clock Z j v)
      (ClockConcreteLane.lower j a w v) (ClockConcreteLane.upper j a w v)) :
    ω ∈ ClockConcreteLane.gate Z j a w ↔ ω' ∈ ClockConcreteLane.gate Z j a w := by
  have h := localGate_congr_of_occupancy hobs _ _ _ laneEmpty hs ht he
  rw [localGate_eq_soundCount _ _ _ (ClockConcreteLane.horizon j a w)] at h
  exact h

theorem backward_gate_congr {G : Finset ℝ} {obs : Sample → Clock → Cell G → Bool}
    (hobs : Sound obs) {ω ω' : Sample} (Z j : ℕ) (a : ℝ) (w : ℝ≥0)
    (hs : ∀ v, ClockBackwardLane.lower j a w v ∈ G)
    (ht : ∀ v, ClockBackwardLane.upper j a w v ∈ G)
    (he : ∀ v, SameIn obs ω ω' (ClockBackwardLane.clock Z j v)
      (ClockBackwardLane.lower j a w v) (ClockBackwardLane.upper j a w v)) :
    ω ∈ ClockBackwardLane.gate Z j a w ↔ ω' ∈ ClockBackwardLane.gate Z j a w := by
  have h := localGate_congr_of_occupancy hobs _ _ _ laneEmpty hs ht he
  rw [localGate_eq_soundCount _ _ _ (ClockBackwardLane.horizon j a w)] at h
  exact h

theorem sameIn_of_support {G : Finset ℝ} {obs : Sample → Clock → Cell G → Bool}
    {ω ω' : Sample} {c : Clock} {s t : ℝ} {U : Set (Clock × ℝ)}
    (hU : ∀ x ∈ Ioc s t, (c,x) ∈ U)
    (he : ∀ (a : Clock) (i : Cell G), i.val+1 < G.card →
      (∀ x ∈ cellWindow G i, (a,x) ∈ U) → obs ω a i = obs ω' a i) :
    SameIn obs ω ω' c s t := by
  intro i hi hsi hit
  exact he c i hi (fun x hx => hU x ⟨hsi.trans_lt hx.1,hx.2.trans hit⟩)

end
end PS.ClockOccupancyReads
