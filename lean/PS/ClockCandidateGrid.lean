import PS.ClockAdaptiveCuts
import PS.ClockPhysicalTable

/-! One finite chronological grid independent of the adaptive low-scale
observation. Enumerate candidate endpoints over the parent interval and
child centers, not over the type of possible natural-labelled rosters. -/
namespace PS.ClockCandidateGrid
open Finset Recurrence ClockBridgeSchedule ClockConcreteCuts ClockAdaptiveCuts
open ClockBridgePathSound (laneExit laneEntry)
open scoped NNReal Classical
noncomputable section

variable {j r : ℕ}

def fOrigin (j x : ℕ) : ℝ := (x:ℝ) + Certificates.radius (j+1)
def bOrigin (j x : ℕ) : ℝ := (x:ℝ) - Certificates.radius (j+1)

def anchorEnds (j : ℕ) (h3 : 3 ≤ j) (x : ℕ) : Finset ℝ :=
  {(x:ℝ), (x:ℝ) + duration j h3, (x:ℝ) - duration j h3, laneExit (j+1) x, laneEntry (j+1) x}

def laneEnds (j : ℕ) (hj : ExpanderThreshold.start ≤ j+1) (x : ℕ) : Finset ℝ :=
  univ.biUnion fun v : ClockConcreteLane.Chan (j+1) =>
    let w := ClockConcreteLane.laneWidth (j+1) (ClockConcreteLane.active_two hj)
    { ClockConcreteLane.lower (j+1) (fOrigin j x) w v,
      ClockConcreteLane.upper (j+1) (fOrigin j x) w v,
      ClockBackwardLane.lower (j+1) (bOrigin j x) w v,
      ClockBackwardLane.upper (j+1) (bOrigin j x) w v }

def centerEnds (j r : ℕ) (a : Fin (B (j+1))) : Finset ℝ :=
  let c : ℝ := (St j r a + L j : ℕ)
  let u := Real.exp (Count.level (j+1))
  {c-u,c,c+u}

def raw (j r : ℕ) (h3 : 3 ≤ j) (hj : ExpanderThreshold.start ≤ j+1) : Finset ℝ :=
  insert 0 (((Hierarchy.interval (j+1) r).biUnion
    (fun x => anchorEnds j h3 x ∪ laneEnds j hj x)) ∪ univ.biUnion (centerEnds j r))

/-- Discard infeasible negative endpoints, for example the backward lane
of a candidate anchor whose time is too close to the origin. -/
def grid (j r : ℕ) (h3 : 3 ≤ j) (hj : ExpanderThreshold.start ≤ j+1) : Finset ℝ :=
  (raw j r h3 hj).filter (fun t => 0 ≤ t)

theorem nonnegative (h3 : 3 ≤ j) (hj : ExpanderThreshold.start ≤ j+1)
    {t : ℝ} (ht : t ∈ grid j r h3 hj) : 0 ≤ t := (mem_filter.mp ht).2

theorem zero_mem (h3 : 3 ≤ j) (hj : ExpanderThreshold.start ≤ j+1) :
    0 ∈ grid j r h3 hj := by simp [grid,raw]

theorem anchor_mem (h3 : 3 ≤ j) (hj : ExpanderThreshold.start ≤ j+1)
    {x : ℕ} (hx : x ∈ Hierarchy.interval (j+1) r)
    {t : ℝ} (ht : t ∈ anchorEnds j h3 x) (hn : 0 ≤ t) :
    t ∈ grid j r h3 hj :=
  mem_filter.mpr ⟨mem_insert_of_mem (mem_union_left _ (mem_biUnion.mpr
    ⟨x,hx,mem_union_left _ ht⟩)),hn⟩

theorem lane_mem (h3 : 3 ≤ j) (hj : ExpanderThreshold.start ≤ j+1)
    {x : ℕ} (hx : x ∈ Hierarchy.interval (j+1) r)
    {t : ℝ} (ht : t ∈ laneEnds j hj x) (hn : 0 ≤ t) :
    t ∈ grid j r h3 hj :=
  mem_filter.mpr ⟨mem_insert_of_mem (mem_union_left _ (mem_biUnion.mpr
    ⟨x,hx,mem_union_right _ ht⟩)),hn⟩

theorem center_mem (h3 : 3 ≤ j) (hj : ExpanderThreshold.start ≤ j+1)
    (a : Fin (B (j+1))) {t : ℝ} (ht : t ∈ centerEnds j r a) (hn : 0 ≤ t) :
    t ∈ grid j r h3 hj :=
  mem_filter.mpr ⟨mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
    ⟨a,mem_univ _,ht⟩)),hn⟩

section Witness
variable {C : Hierarchy.Children j} {a b : Fin (B (j+1))} {safe : Finset ℕ}
variable (P : @PairWitness j r C a b safe)

theorem front_nonnegative (i : Fin (Timeline.count (j+1))) : 0 ≤ P.cuts.front i := by
  rw [(P.anchors_eq i).1]
  positivity

theorem centerFirst_nonnegative (i : Fin (Timeline.count (j+1))) :
    0 ≤ P.cuts.center - P.cuts.buffer := by
  linarith [front_nonnegative P i,NNReal.coe_nonneg P.cuts.width,P.cuts.front_room i]

theorem backStart_nonnegative (i : Fin (Timeline.count (j+1))) :
    0 ≤ backStart P.cuts i := by
  unfold backStart
  linarith [centerFirst_nonnegative P i,NNReal.coe_nonneg P.cuts.buffer,P.cuts.back_room i]

theorem laneEntry_nonnegative (h3 : 3 ≤ j) (i : Fin (Timeline.count (j+1))) :
    0 ≤ laneEntry (j+1) (P.back i) :=
  (backStart_nonnegative P i).trans
    ((pathCuts h3 P.cuts (P.width h3) P.front P.back
      (fun i => (P.anchors_eq i).1) (fun i => (P.anchors_eq i).2)).rightGateAfter i)

theorem anchor_front_parent (hs : safe ⊆ Hierarchy.interval (j+1) r)
    (i : Fin (Timeline.count (j+1))) : P.front i ∈ Hierarchy.interval (j+1) r :=
  hs (P.front_mem i).2

theorem anchor_back_parent (hs : safe ⊆ Hierarchy.interval (j+1) r)
    (i : Fin (Timeline.count (j+1))) : P.back i ∈ Hierarchy.interval (j+1) r :=
  hs (P.back_mem i).2

theorem slotEnds (h3 : 3 ≤ j) (hj : ExpanderThreshold.start ≤ j+1)
    (hs : safe ⊆ Hierarchy.interval (j+1) r) (i : Fin (Timeline.count (j+1))) :
    let G := grid j r h3 hj
    P.cuts.front i ∈ G ∧ frontEnd P.cuts i ∈ G ∧ laneExit (j+1) (P.front i) ∈ G ∧
    P.cuts.back i ∈ G ∧ backStart P.cuts i ∈ G ∧ laneEntry (j+1) (P.back i) ∈ G := by
  dsimp only
  have hf := anchor_front_parent P hs i
  have hb := anchor_back_parent P hs i
  have h₀ := front_nonnegative P i
  have h₁ : 0 ≤ frontEnd P.cuts i := by
    unfold frontEnd
    positivity
  have h₂ : 0 ≤ laneExit (j+1) (P.front i) := by
    unfold laneExit
    exact add_nonneg (add_nonneg (Nat.cast_nonneg _) (Certificates.radius_nonneg _)) (Nat.cast_nonneg _)
  have h₃ := backStart_nonnegative P i
  have h₄ : 0 ≤ P.cuts.back i := by
    rw [(P.anchors_eq i).2]
    positivity
  refine ⟨anchor_mem h3 hj hf ?_ h₀,anchor_mem h3 hj hf ?_ h₁,anchor_mem h3 hj hf ?_ h₂,
    anchor_mem h3 hj hb ?_ h₄,anchor_mem h3 hj hb ?_ h₃,
    anchor_mem h3 hj hb ?_ (laneEntry_nonnegative P h3 i)⟩
  · simp [anchorEnds,(P.anchors_eq i).1]
  · simp [anchorEnds,frontEnd,(P.anchors_eq i).1,P.width h3]
  · simp [anchorEnds]
  · simp [anchorEnds,(P.anchors_eq i).2]
  · simp [anchorEnds,backStart,(P.anchors_eq i).2,P.width h3]
  · simp [anchorEnds]

theorem boundaries (h3 : 3 ≤ j) (hj : ExpanderThreshold.start ≤ j+1)
    (hm : 0 < Timeline.count (j+1)) (hs : safe ⊆ Hierarchy.interval (j+1) r) :
    ClockPhysicalTable.Boundaries (grid j r h3 hj) P.cuts := by
  have hn := centerFirst_nonnegative P ⟨0,hm⟩
  refine ⟨fun i => (slotEnds P h3 hj hs i).2.1,fun i => (slotEnds P h3 hj hs i).2.2.2.2.1,
    center_mem h3 hj a ?_ hn,center_mem h3 hj a ?_ (by linarith [NNReal.coe_nonneg P.cuts.buffer]),
    center_mem h3 hj a ?_ (by linarith [NNReal.coe_nonneg P.cuts.buffer])⟩ <;>
    simp [centerEnds,P.center,P.buffer]

theorem forwardEnds (h3 : 3 ≤ j) (hj : ExpanderThreshold.start ≤ j+1)
    (hs : safe ⊆ Hierarchy.interval (j+1) r) (i : Fin (Timeline.count (j+1)))
    (v : ClockConcreteLane.Chan (j+1)) :
    let w := ClockConcreteLane.laneWidth (j+1) (ClockConcreteLane.active_two hj)
    let G := grid j r h3 hj
    ClockConcreteLane.lower (j+1) (fOrigin j (P.front i)) w v ∈ G ∧
    ClockConcreteLane.upper (j+1) (fOrigin j (P.front i)) w v ∈ G := by
  dsimp only
  let w := ClockConcreteLane.laneWidth (j+1) (ClockConcreteLane.active_two hj)
  let o := fOrigin j (P.front i)
  have hn : 0 ≤ o := by exact add_nonneg (Nat.cast_nonneg _) (Certificates.radius_nonneg _)
  have h₀ := ClockConcreteLane.lower_nonneg (j+1) hn w v
  have h₁ := h₀.trans (ClockConcreteLane.window_order (j+1) o w v)
  apply And.intro (lane_mem h3 hj (anchor_front_parent P hs i) ?_ h₀)
    (lane_mem h3 hj (anchor_front_parent P hs i) ?_ h₁) <;>
    exact mem_biUnion.mpr ⟨v,mem_univ _,by simp [o,w]⟩

theorem backwardEnds (h3 : 3 ≤ j) (hj : ExpanderThreshold.start ≤ j+1)
    (hs : safe ⊆ Hierarchy.interval (j+1) r) (i : Fin (Timeline.count (j+1)))
    (v : ClockConcreteLane.Chan (j+1)) :
    let w := ClockConcreteLane.laneWidth (j+1) (ClockConcreteLane.active_two hj)
    let G := grid j r h3 hj
    ClockBackwardLane.lower (j+1) (bOrigin j (P.back i)) w v ∈ G ∧
    ClockBackwardLane.upper (j+1) (bOrigin j (P.back i)) w v ∈ G := by
  dsimp only
  let w := ClockConcreteLane.laneWidth (j+1) (ClockConcreteLane.active_two hj)
  let o := bOrigin j (P.back i)
  have hn := laneEntry_nonnegative P h3 i
  have he : ClockConcreteLane.armTime (j+1) 0 w (10*Count.level (j+1)) ≤ o := by
    unfold o bOrigin w
    unfold laneEntry at hn
    simp only [ClockConcreteLane.armTime,ClockConcreteLane.shortTime_end,zero_add,
      ClockConcreteLane.laneWidth_coe,ClockConcreteLane.width_annulus
        (ClockConcreteLane.active_two hj)] 
    linarith
  have h₀ := ClockBackwardLane.lower_nonneg (j+1) he v
  have h₁ := h₀.trans (ClockBackwardLane.window_order (j+1) o w v)
  apply And.intro (lane_mem h3 hj (anchor_back_parent P hs i) ?_ h₀)
    (lane_mem h3 hj (anchor_back_parent P hs i) ?_ h₁) <;>
    exact mem_biUnion.mpr ⟨v,mem_univ _,by simp [o,w]⟩

/-- Strict parent locality for every endpoint of a selected trial. The grid
may also contain unused candidates; those are never queried by the trial. -/
def Within (j r : ℕ) (t : ℝ) : Prop :=
  ((r * L (j+1):ℕ):ℝ) < t ∧ t < (((r+1) * L (j+1):ℕ):ℝ)

theorem Within.mono {x y t : ℝ} (hx : Within j r x) (hy : Within j r y)
    (hxt : x ≤ t) (hty : t ≤ y) : Within j r t :=
  ⟨hx.1.trans_le hxt,hty.trans_lt hy.2⟩

theorem within_anchors (hs : safe ⊆ Hierarchy.interval (j+1) r)
    (hi : ∀ i, r * L (j+1) < P.front i ∧ r * L (j+1) < P.back i)
    (i : Fin (Timeline.count (j+1))) :
    Within j r (P.cuts.front i) ∧ Within j r (P.cuts.back i) := by
  have hf := mem_Ico.mp (anchor_front_parent P hs i)
  have hb := mem_Ico.mp (anchor_back_parent P hs i)
  rw [(P.anchors_eq i).1,(P.anchors_eq i).2]
  exact ⟨⟨by exact_mod_cast (hi i).1,by exact_mod_cast hf.2⟩,
    ⟨by exact_mod_cast (hi i).2,by exact_mod_cast hb.2⟩⟩

theorem within_cuts (h3 : 3 ≤ j) (hs : safe ⊆ Hierarchy.interval (j+1) r)
    (hi : ∀ i, r * L (j+1) < P.front i ∧ r * L (j+1) < P.back i)
    (i : Fin (Timeline.count (j+1))) :
    Within j r (frontEnd P.cuts i) ∧ Within j r (laneExit (j+1) (P.front i)) ∧
    Within j r (P.cuts.center - P.cuts.buffer) ∧ Within j r P.cuts.center ∧
    Within j r (P.cuts.center + P.cuts.buffer) ∧
    Within j r (backStart P.cuts i) ∧ Within j r (laneEntry (j+1) (P.back i)) := by
  have hh := within_anchors P hs hi i
  let K := pathCuts h3 P.cuts (P.width h3) P.front P.back
    (fun i => (P.anchors_eq i).1) (fun i => (P.anchors_eq i).2)
  have hL : P.cuts.front i ≤ laneExit (j+1) (P.front i) := by
    rw [(P.anchors_eq i).1]
    unfold laneExit
    linarith [Certificates.radius_nonneg (j+1-1),
      Nat.cast_nonneg (α:=ℝ) (10*Count.level (j+1))]
  have hR : laneEntry (j+1) (P.back i) ≤ P.cuts.back i := by
    rw [(P.anchors_eq i).2]
    unfold laneEntry
    linarith [Certificates.radius_nonneg (j+1-1),
      Nat.cast_nonneg (α:=ℝ) (10*Count.level (j+1))]
  have hF : P.cuts.front i ≤ frontEnd P.cuts i := hL.trans (K.leftGateBefore i)
  have hB : backStart P.cuts i ≤ P.cuts.back i := (K.rightGateAfter i).trans hR
  have hFu : frontEnd P.cuts i ≤ P.cuts.center - P.cuts.buffer := K.leftMiddle i
  have hUo : P.cuts.center - P.cuts.buffer ≤ P.cuts.center := K.firstHalf
  have hOv : P.cuts.center ≤ P.cuts.center + P.cuts.buffer := K.secondHalf
  have hVb : P.cuts.center + P.cuts.buffer ≤ backStart P.cuts i := K.rightMiddle i
  have hFB := hFu.trans (hUo.trans (hOv.trans (hVb.trans hB)))
  have hLV := hF.trans (hFu.trans (hUo.trans hOv))
  refine ⟨hh.1.mono hh.2 hF hFB,
    hh.1.mono hh.2 hL ((K.leftGateBefore i).trans hFB),
    hh.1.mono hh.2 (hF.trans hFu) (hUo.trans (hOv.trans (hVb.trans hB))),
    hh.1.mono hh.2 (hF.trans (hFu.trans hUo)) (hOv.trans (hVb.trans hB)),
    hh.1.mono hh.2 hLV (hVb.trans hB),hh.1.mono hh.2 (hLV.trans hVb) hB,
    hh.1.mono hh.2 ((hLV.trans hVb).trans (K.rightGateAfter i)) hR⟩

theorem forward_upper_shift (k : ℕ) (a : ℝ) (w : ℝ≥0) (v : ClockConcreteLane.Chan k) :
    ClockConcreteLane.upper k a w v = a + ClockConcreteLane.upper k 0 w v := by
  rcases v with (u|i)|⟨i,c⟩ <;>
    simp [ClockConcreteLane.upper,ClockConcreteLane.armTime,ClockConcreteLane.shortTime] <;> ring

theorem forward_lower_shift (k : ℕ) (a : ℝ) (w : ℝ≥0) (v : ClockConcreteLane.Chan k) :
    ClockConcreteLane.lower k a w v = a + ClockConcreteLane.lower k 0 w v := by
  rcases v with (u|i)|⟨i,c⟩ <;>
    simp [ClockConcreteLane.lower,ClockConcreteLane.armTime,ClockConcreteLane.shortTime] <;> ring

/-- Every gate subdivision lies between its anchor and ignition endpoint. -/
theorem lane_ranges (hj : ExpanderThreshold.start ≤ j+1)
    (i : Fin (Timeline.count (j+1))) (v : ClockConcreteLane.Chan (j+1)) :
    let w := ClockConcreteLane.laneWidth (j+1) (ClockConcreteLane.active_two hj)
    P.cuts.front i ≤ ClockConcreteLane.lower (j+1) (fOrigin j (P.front i)) w v ∧
    ClockConcreteLane.upper (j+1) (fOrigin j (P.front i)) w v ≤ laneExit (j+1) (P.front i) ∧
    laneEntry (j+1) (P.back i) ≤ ClockBackwardLane.lower (j+1) (bOrigin j (P.back i)) w v ∧
    ClockBackwardLane.upper (j+1) (bOrigin j (P.back i)) w v ≤ P.cuts.back i := by
  dsimp only
  let w := ClockConcreteLane.laneWidth (j+1) (ClockConcreteLane.active_two hj)
  let f := fOrigin j (P.front i)
  let b := bOrigin j (P.back i)
  have he := ClockBackwardLane.upper_le_end (j+1) w v
  have hl := ClockConcreteLane.lower_nonneg (j+1) (a:=0) le_rfl w v
  have eF : f + ClockConcreteLane.armTime (j+1) 0 w (10*Count.level (j+1)) =
      laneExit (j+1) (P.front i) := by
    simp [f,fOrigin,w,laneExit,ClockConcreteLane.armTime,ClockConcreteLane.shortTime_end,
      ClockConcreteLane.laneWidth_coe,ClockConcreteLane.width_annulus
        (ClockConcreteLane.active_two hj)]
    ring
  have eB : b - ClockConcreteLane.armTime (j+1) 0 w (10*Count.level (j+1)) =
      laneEntry (j+1) (P.back i) := by
    simp [b,bOrigin,w,laneEntry,ClockConcreteLane.armTime,ClockConcreteLane.shortTime_end,
      ClockConcreteLane.laneWidth_coe,ClockConcreteLane.width_annulus
        (ClockConcreteLane.active_two hj)]
    ring
  have hfL : P.cuts.front i ≤ ClockConcreteLane.lower (j+1) f w v := by
    rw [(P.anchors_eq i).1,forward_lower_shift]
    dsimp [f,fOrigin]
    linarith [Certificates.radius_nonneg (j+1)]
  have hfU : ClockConcreteLane.upper (j+1) f w v ≤ laneExit (j+1) (P.front i) := by
    rw [forward_upper_shift,← eF]
    exact add_le_add_left he _
  have hbL : laneEntry (j+1) (P.back i) ≤ ClockBackwardLane.lower (j+1) b w v := by
    rw [← eB,ClockBackwardLane.lower]
    exact sub_le_sub_left he _
  have hbU : ClockBackwardLane.upper (j+1) b w v ≤ P.cuts.back i := by
    rw [(P.anchors_eq i).2,ClockBackwardLane.upper]
    dsimp [b,bOrigin]
    linarith [Certificates.radius_nonneg (j+1)]
  exact ⟨hfL,hfU,hbL,hbU⟩

theorem within_lanes (h3 : 3 ≤ j) (hj : ExpanderThreshold.start ≤ j+1)
    (hs : safe ⊆ Hierarchy.interval (j+1) r)
    (hi : ∀ i, r * L (j+1) < P.front i ∧ r * L (j+1) < P.back i)
    (i : Fin (Timeline.count (j+1))) (v : ClockConcreteLane.Chan (j+1)) :
    let w := ClockConcreteLane.laneWidth (j+1) (ClockConcreteLane.active_two hj)
    Within j r (ClockConcreteLane.lower (j+1) (fOrigin j (P.front i)) w v) ∧
    Within j r (ClockConcreteLane.upper (j+1) (fOrigin j (P.front i)) w v) ∧
    Within j r (ClockBackwardLane.lower (j+1) (bOrigin j (P.back i)) w v) ∧
    Within j r (ClockBackwardLane.upper (j+1) (bOrigin j (P.back i)) w v) := by
  dsimp only
  let w := ClockConcreteLane.laneWidth (j+1) (ClockConcreteLane.active_two hj)
  let f := fOrigin j (P.front i)
  let b := bOrigin j (P.back i)
  obtain ⟨hfL,hfU,hbL,hbU⟩ := lane_ranges P hj i v
  obtain ⟨hF,hB⟩ := within_anchors P hs hi i
  obtain ⟨_,hX,_,_,_,_,hY⟩ := within_cuts P h3 hs hi i
  have hf := ClockConcreteLane.window_order (j+1) f w v
  have hb := ClockBackwardLane.window_order (j+1) b w v
  exact ⟨hF.mono hX hfL (hf.trans hfU),hF.mono hX (hfL.trans hf) hfU,
    hY.mono hB hbL (hb.trans hbU),hY.mono hB (hbL.trans hb) hbU⟩

end Witness
end
end PS.ClockCandidateGrid
