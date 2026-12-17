import PS.ClockParentExperiment
import PS.ClockAtlasOwnership
import PS.ClockHighTable
import PS.ClockAtlasGateRead
import PS.ClockParentSupport

/-! Physical high tables in the shared parent-block atlas. -/
namespace PS.ClockParentTable
open Set Finset MeasureTheory ProbabilityTheory
open ClockSpace ClockParentExperiment ClockHierarchyGrid ClockAdaptiveCuts
  ClockBridgeSchedule ClockHighTable ClockPhysicalTable ClockAtlasScope
open ClockArrowSupport ClockAtlasGateRead ClockAtlasRoute ClockPacketAtlas
open scoped NNReal ENNReal Classical
noncomputable section

variable {Z : ℕ} {δ : ℝ≥0} {j r k b : ℕ}
variable {C : Hierarchy.Children k} {a d : Fin (Recurrence.B (k+1))} {safe : Finset ℕ}
variable (P : @PairWitness k b C a d safe)
variable (hJ : J ≤ k) (hk : k ≤ j)
variable (hb : Contained (k+1) b (j+1) r)
variable (hs : safe ⊆ Hierarchy.interval (k+1) b)
variable (hi : ∀ x ∈ safe, b * Recurrence.L (k+1) < x)

abbrev own : {l : ℕ // l ∈ Q j} := ⟨k+1,mem_Q hJ hk⟩
abbrev active : ExpanderThreshold.start ≤ k+1 := hQ j _ (mem_Q hJ hk)
abbrev A := atlas Z δ j r (own hJ hk)

def low (Z : ℕ) (δ : ℝ≥0) (j r l : ℕ) : Set (I Z δ j r) :=
  lowCoords Z l (ClockParentExperiment.support Z δ j r)

def tag (x : I Z δ j r) : ℝ := left x - P.cuts.center

theorem tag_reservoir (i : TimelineGrid.Cell (ClockParentExperiment.G Z δ j r)) :
    tag P ((A (Z := Z) (δ := δ) (r := r) hJ hk).idx i) =
      TimelineGrid.time _ i - P.cuts.center := by
  unfold tag
  rw [atlas_left]

def geometry : Boundaries (ClockParentExperiment.G Z δ j r) P.cuts :=
  witness_boundaries bottom_three bottom_active _ _ P hJ hk hb hs hi
    (Count.attempts_pos ((le_max_left _ _).trans (active hJ hk)))

def ignition : IgnitionEnds (B := ClockParentExperiment.G Z δ j r) P :=
  ⟨fun i => (witness_slot bottom_three bottom_active _ _ P hJ hk hb hs hi i).2.2.1,
   fun i => (witness_slot bottom_three bottom_active _ _ P hJ hk hb hs hi i).2.2.2.2.2⟩

theorem reservoir_not_low (i : TimelineGrid.Cell (ClockParentExperiment.G Z δ j r)) :
    (A (Z := Z) (δ := δ) (r := r) hJ hk).idx i ∉ low Z δ j r (k+1) :=
  atlas_index_outside_low Z δ j r (own hJ hk) i

abbrev Grid := ClockParentExperiment.G Z δ j r
abbrev Chan := ClockConcreteLane.Chan (k+1)
abbrev Scan := Fin (Timeline.count (k+1))

def anchor (rev : Bool) (i : Scan (k := k)) : ℕ :=
  if rev then P.back i else P.front i

def gateEvent (rev : Bool) (i : Scan (k := k)) : Set Sample :=
  if rev then ClockBackwardLane.backwardGate Z (k+1) (P.back i) (active hJ hk)
  else ClockConcreteLane.forwardGate Z (k+1) (P.front i) (active hJ hk)

def qlo (rev : Bool) (i : Scan (k := k)) (v : Chan (k := k)) : ℝ :=
  let w := ClockConcreteLane.laneWidth (k+1) (ClockConcreteLane.active_two (active hJ hk))
  if rev then ClockBackwardLane.lower _ (ClockCandidateGrid.bOrigin k (P.back i)) w v
  else ClockConcreteLane.lower _ (ClockCandidateGrid.fOrigin k (P.front i)) w v

def qhi (rev : Bool) (i : Scan (k := k)) (v : Chan (k := k)) : ℝ :=
  let w := ClockConcreteLane.laneWidth (k+1) (ClockConcreteLane.active_two (active hJ hk))
  if rev then ClockBackwardLane.upper _ (ClockCandidateGrid.bOrigin k (P.back i)) w v
  else ClockConcreteLane.upper _ (ClockCandidateGrid.fOrigin k (P.front i)) w v

include hb hs hi
theorem qlo_mem (rev : Bool) (i : Scan (k := k)) (v : Chan (k := k)) :
    qlo P hJ hk rev i v ∈ Grid (Z := Z) (δ := δ) (j := j) (r := r) := by
  have h := witness_lanes bottom_three bottom_active (baseCuts Z δ j r) (safetyCuts J j r)
    P hJ hk hb hs hi i v
  cases rev
  · exact h.1
  · exact h.2.2.1

theorem qhi_mem (rev : Bool) (i : Scan (k := k)) (v : Chan (k := k)) :
    qhi P hJ hk rev i v ∈ Grid (Z := Z) (δ := δ) (j := j) (r := r) := by
  have h := witness_lanes bottom_three bottom_active (baseCuts Z δ j r) (safetyCuts J j r)
    P hJ hk hb hs hi i v
  cases rev
  · exact h.2.1
  · exact h.2.2.2

def query (rev : Bool) (i : Scan (k := k)) (v : Chan (k := k)) :
    Query Z (hQ j) (requested Z j) (Grid (Z := Z) (δ := δ) (j := j) (r := r)) where
  clock := laneClock Z (k+1) rev v
  requested_mem := requested_lane Z _ _ (Nat.succ_le_succ hJ) (Nat.succ_le_succ hk) rev v
  start := TimelineGrid.rank (qlo_mem P hJ hk hb hs hi rev i v)
  stop := TimelineGrid.rank (qhi_mem P hJ hk hb hs hi rev i v)
  want := ! Certificates.laneEmpty v

def gate (rev : Bool) (i : Scan (k := k)) (x : Fresh.World (D Z δ j r)) : Bool :=
  decide (∀ v, (query P hJ hk hb hs hi rev i v).read x = true)

def gateScope (rev : Bool) (i : Scan (k := k)) : Set (I Z δ j r) :=
  ⋃ v, (query P hJ hk hb hs hi rev i v).scope

theorem gate_reads (rev : Bool) (i : Scan (k := k)) :
    Fresh.Reads (gateScope (Z := Z) (δ := δ) (r := r) P hJ hk hb hs hi rev i)
      (gate P hJ hk hb hs hi rev i) := by
  intro x y he
  unfold gate
  have h (v : Chan (k := k)) := (query (Z := Z) (δ := δ) (r := r) P hJ hk hb hs hi rev i v).read_reads
    x y (fun w hw => he w (mem_iUnion.mpr ⟨v,hw⟩))
  simp_rw [h]


omit hb hs hi in
theorem matches_bit (occupied empty : Bool) :
    ((occupied = true ↔ (!empty) = true) ↔ ((!occupied) == empty) = true) := by
  cases occupied <;> cases empty <;> decide

theorem gate_realizes (rev : Bool) (i : Scan (k := k)) (ω : Sample) :
    (∀ v, (query (Z := Z) (δ := δ) (r := r) P hJ hk hb hs hi rev i v).realizes ω) ↔
    ω ∈ gateEvent (Z := Z) P hJ hk rev i := by
  have hh (v : Chan (k := k)) :
      (query (Z := Z) (δ := δ) (r := r) P hJ hk hb hs hi rev i v).realizes ω ↔
      ((∃ t, mark (laneClock Z (k+1) rev v) t ω ∈ Ioc
        (qlo P hJ hk rev i v) (qhi P hJ hk rev i v)) ↔ (! Certificates.laneEmpty v) = true) := by
    simp only [Query.realizes, query, TimelineGrid.time_rank]
  simp_rw [hh]
  cases rev
  · change (∀ v, _) ↔ ∀ v, Certificates.bit (Certificates.laneEmpty v)
      (ClockConcreteLane.counts Z (k+1) (ClockCandidateGrid.fOrigin k (P.front i))
        (ClockConcreteLane.laneWidth (k+1) (ClockConcreteLane.active_two (active hJ hk))) v ω) = true
    apply forall_congr'
    intro v
    unfold Certificates.bit
    rw [show decide (ClockConcreteLane.counts Z (k+1) (ClockCandidateGrid.fOrigin k (P.front i))
      (ClockConcreteLane.laneWidth (k+1) (ClockConcreteLane.active_two (active hJ hk))) v ω = 0) =
      !(decide (∃ t, mark (laneClock Z (k+1) false v) t ω ∈
        Ioc (qlo P hJ hk false i v) (qhi P hJ hk false i v))) from by
      simp only [ClockConcreteLane.counts, ClockCountSum.soundCount_zero, decide_not]
      rfl]
    simpa only [decide_eq_true_eq] using matches_bit
      (decide (∃ t, mark (laneClock Z (k+1) false v) t ω ∈
        Ioc (qlo P hJ hk false i v) (qhi P hJ hk false i v))) (Certificates.laneEmpty v)
  · change (∀ v, _) ↔ ∀ v, Certificates.bit (Certificates.laneEmpty v)
      (ClockBackwardLane.counts Z (k+1) (ClockCandidateGrid.bOrigin k (P.back i))
        (ClockConcreteLane.laneWidth (k+1) (ClockConcreteLane.active_two (active hJ hk))) v ω) = true
    apply forall_congr'
    intro v
    unfold Certificates.bit
    rw [show decide (ClockBackwardLane.counts Z (k+1) (ClockCandidateGrid.bOrigin k (P.back i))
      (ClockConcreteLane.laneWidth (k+1) (ClockConcreteLane.active_two (active hJ hk))) v ω = 0) =
      !(decide (∃ t, mark (laneClock Z (k+1) true v) t ω ∈
        Ioc (qlo P hJ hk true i v) (qhi P hJ hk true i v))) from by
      simp only [ClockBackwardLane.counts, ClockCountSum.soundCount_zero, decide_not]
      rfl]
    simpa only [decide_eq_true_eq] using matches_bit
      (decide (∃ t, mark (laneClock Z (k+1) true v) t ω ∈
        Ioc (qlo P hJ hk true i v) (qhi P hJ hk true i v))) (Certificates.laneEmpty v)

theorem gate_actual (rev : Bool) (i : Scan (k := k)) :
    ∀ᵐ ω ∂law Certificates.positiveRate, gate P hJ hk hb hs hi rev i
      (sample Z δ j r ω) = true ↔ ω ∈ gateEvent (Z := Z) P hJ hk rev i := by
  have h := ae_all_iff.2 (fun v : Chan (k := k) =>
    (query (Z := Z) (δ := δ) (r := r) P hJ hk hb hs hi rev i v).read_actual
      Certificates.positiveRate (fun _ => nonnegative Z δ j r))
  filter_upwards [h] with ω hω
  unfold gate
  simp only [decide_eq_true_eq]
  exact (forall_congr' hω).trans (gate_realizes (Z := Z) (δ := δ) (r := r) P hJ hk hb hs hi rev i ω)


theorem scope_not_low (rev : Bool) (i : Scan (k := k)) {z : I Z δ j r}
    (hz : z ∈ gateScope P hJ hk hb hs hi rev i) : z ∉ low Z δ j r (k+1) := by
  obtain ⟨v, hv⟩ := mem_iUnion.mp hz
  obtain ⟨s, hm, rfl⟩ := hv
  have hh := TimelineGrid.mem_cells_time.mp hm
  have hR := ClockPacketRead.cell_end_le hm
  change cellLeft s ∈ Set.Ico _ _ at hh
  change cellRight s ≤ _ at hR
  simp only [query, TimelineGrid.time_rank] at hh hR
  have hw : Ioc (cellLeft s) (cellRight s) ⊆ laneWindow (anchor P rev i) (k+1) (active hJ hk) rev v := by
    intro t ht
    have ht' : t ∈ Ioc (qlo P hJ hk rev i v) (qhi P hJ hk rev i v) :=
      ⟨hh.1.trans_lt ht.1,ht.2.trans hR⟩
    cases rev <;> exact ht'
  intro hLow
  let rr := ClockAtlasRoute.route Z (hQ j) (requested Z j) (laneClock Z (k+1) rev v)
    (requested_lane Z _ _ (Nat.succ_le_succ hJ) (Nat.succ_le_succ hk) rev v)
  have hRaw := ClockParentSupport.eq_rawSupport (Z := Z) (δ := δ) (j := j) (r := r) (rr.atom s)
  apply ClockAtlasOwnership.current_lane_outside_low (active hJ hk) (anchor P rev i) rev v rr s hw
  change ∃ z ∈ ClockAtlasOwnership.atomSupport _, z ∈ ClockFreshSupport.low Z (k+1)
  rw [← hRaw]
  exact hLow

theorem scope_time (rev : Bool) (i : Scan (k := k)) {z : I Z δ j r}
    (hz : z ∈ gateScope P hJ hk hb hs hi rev i) :
    ∃ v : Chan (k := k), left z ∈ Set.Ico (qlo P hJ hk rev i v) (qhi P hJ hk rev i v) := by
  obtain ⟨v,hv⟩ := mem_iUnion.mp hz
  obtain ⟨s,hm,rfl⟩ := hv
  have hh := TimelineGrid.mem_cells_time.mp hm
  simp only [query, TimelineGrid.time_rank] at hh
  refine ⟨v,?_⟩
  generalize he : ClockAtlasRoute.route Z (hQ j) (requested Z j) _ _ = rr
  cases rr <;> exact hh

abbrev LSet := low Z δ j r (k+1)

def leftReadout (i : Scan (k := k)) :
    GateReadout (A (Z := Z) (δ := δ) (r := r) hJ hk) (leftRegion P.cuts (LSet (k := k)) (tag P) i)
      ((A (Z := Z) (δ := δ) (r := r) hJ hk).idx '' {z | z ∈ TimelineGrid.cells _
        (TimelineGrid.rank ((ignition P hJ hk hb hs hi).left i))
        (TimelineGrid.rank ((geometry P hJ hk hb hs hi).front i))})
      (ClockConcreteLane.forwardGate Z (k+1) (P.front i) (active hJ hk)) where
  data := gate P hJ hk hb hs hi false i
  support := gateScope P hJ hk hb hs hi false i
  localSupport := by
    intro z hz
    obtain ⟨v,hv⟩ := scope_time P hJ hk hb hs hi false i hz
    have h := ClockCandidateGrid.lane_ranges P (active hJ hk) i v
    have he : ClockBridgePathSound.laneExit (k+1) (P.front i) ≤ frontEnd P.cuts i :=
      (pathCuts P (bottom_three.trans hJ)).leftGateBefore i
    change P.cuts.front i ≤ qlo P hJ hk false i v ∧
      qhi P hJ hk false i v ≤ ClockBridgePathSound.laneExit (k+1) (P.front i) ∧ _ at h
    exact ⟨scope_not_low P hJ hk hb hs hi false i hz,
      by unfold tag; linarith [hv.1,h.1],
      by unfold tag; linarith [hv.2,h.2.1]⟩
  apart := by
    apply Set.disjoint_left.mpr
    rintro z hz ⟨w,hw,rfl⟩
    obtain ⟨v,hv⟩ := scope_time P hJ hk hb hs hi false i hz
    have h := ClockCandidateGrid.lane_ranges P (active hJ hk) i v
    have ht := TimelineGrid.mem_cells_time.mp hw
    rw [TimelineGrid.time_rank] at ht
    rw [atlas_left] at hv
    exact (not_lt_of_ge (h.2.1.trans ht.1)) hv.2
  reads := gate_reads P hJ hk hb hs hi false i
  actual := gate_actual P hJ hk hb hs hi false i

def rightReadout (i : Scan (k := k)) :
    GateReadout (A (Z := Z) (δ := δ) (r := r) hJ hk) (rightRegion P.cuts (LSet (k := k)) (tag P) i)
      ((A (Z := Z) (δ := δ) (r := r) hJ hk).idx '' {z | z ∈ TimelineGrid.cells _
        (TimelineGrid.rank ((geometry P hJ hk hb hs hi).back i))
        (TimelineGrid.rank ((ignition P hJ hk hb hs hi).right i))})
      (ClockBackwardLane.backwardGate Z (k+1) (P.back i) (active hJ hk)) where
  data := gate P hJ hk hb hs hi true i
  support := gateScope P hJ hk hb hs hi true i
  localSupport := by
    intro z hz
    obtain ⟨v,hv⟩ := scope_time P hJ hk hb hs hi true i hz
    have h := ClockCandidateGrid.lane_ranges P (active hJ hk) i v
    have he : backStart P.cuts i ≤ ClockBridgePathSound.laneEntry (k+1) (P.back i) :=
      (pathCuts P (bottom_three.trans hJ)).rightGateAfter i
    change _ ∧ _ ∧ ClockBridgePathSound.laneEntry (k+1) (P.back i) ≤ qlo P hJ hk true i v ∧
      qhi P hJ hk true i v ≤ P.cuts.back i at h
    exact ⟨scope_not_low P hJ hk hb hs hi true i hz,
      by unfold tag; linarith [hv.1,h.2.2.1],
      by unfold tag; linarith [hv.2,h.2.2.2]⟩
  apart := by
    apply Set.disjoint_left.mpr
    rintro z hz ⟨w,hw,rfl⟩
    obtain ⟨v,hv⟩ := scope_time P hJ hk hb hs hi true i hz
    have h := ClockCandidateGrid.lane_ranges P (active hJ hk) i v
    have ht := TimelineGrid.mem_cells_time.mp hw
    rw [TimelineGrid.time_rank, TimelineGrid.time_rank] at ht
    rw [atlas_left] at hv
    exact (not_lt_of_ge (h.2.2.1.trans hv.1)) ht.2
  reads := gate_reads P hJ hk hb hs hi true i
  actual := gate_actual P hJ hk hb hs hi true i

def table :
    Timeline.At (E Z δ j r).P (ClockConcreteReservoir.reservoirGraph Z (k+1) (active hJ hk))
      (cap (Z := Z) (active hJ hk)) (LSet (Z := Z) (δ := δ) (j := j) (r := r) (k := k)) (k+1) :=
  realizedTable P (A hJ hk) _ (tag P) (tag_reservoir P hJ hk) (reservoir_not_low hJ hk)
    (bottom_three.trans hJ) (atlas_independent Z δ j r (own hJ hk))
    (geometry P hJ hk hb hs hi) (ignition P hJ hk hb hs hi)
    (leftReadout P hJ hk hb hs hi) (rightReadout P hJ hk hb hs hi)

theorem table_fits : Timeline.fits (table (Z := Z) (δ := δ) (r := r) P hJ hk hb hs hi) :=
  realizedTable_fits P (A hJ hk) _ (tag P) (tag_reservoir P hJ hk) (reservoir_not_low hJ hk)
    (bottom_three.trans hJ) (atlas_independent Z δ j r (own hJ hk)) _ _ _ _

theorem table_agreement :
    ∀ᵐ ω ∂law Certificates.positiveRate,
      ClockBridgePathSound.Agreement (active hJ hk) (table (Z := Z) (δ := δ) (r := r) P hJ hk hb hs hi)
        (pathCuts P (bottom_three.trans hJ)) ω (sample Z δ j r ω) :=
  realizedTable_agreement P (A hJ hk) _ (tag P) (tag_reservoir P hJ hk) (reservoir_not_low hJ hk)
    (bottom_three.trans hJ) (atlas_independent Z δ j r (own hJ hk)) _ _ _ _

end
end PS.ClockParentTable
