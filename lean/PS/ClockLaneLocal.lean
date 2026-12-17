import PS.ClockReservoirLocal

/-! Lane gate locality holds on every sample, not just on the event
where the Poisson count cells are well formed. The test only uses the
zero/nonzero status of each exact physical clock window. -/
namespace PS.ClockLaneLocal
open Set MeasureTheory ClockSpace ClockCountSum ClockReservoirLocal ClockArrowSupport Certificates
open scoped Classical NNReal
noncomputable section

variable {I : Type}

def scope (c : I → Clock) (W : I → Set ℝ) : Set (Clock × ℝ) :=
  {p | ∃ i, p.1 = c i ∧ p.2 ∈ W i}

def emptyWindow (c : Clock) (W : Set ℝ) (ω : Sample) : Prop :=
  ¬ ∃ k, mark c k ω ∈ W

def localBit (empty : Bool) (c : Clock) (W : Set ℝ) (ω : Sample) : Bool :=
  decide (emptyWindow c W ω) == empty

def localGate (c : I → Clock) (W : I → Set ℝ) (empty : I → Bool) : Set Sample :=
  {ω | ∀ i, localBit (empty i) (c i) (W i) ω = true}

theorem emptyWindow_congr {c : Clock} {W : Set ℝ} {ω ω' : Sample}
    (h : AgreeOn {p | p.1 = c ∧ p.2 ∈ W} ω ω') :
    emptyWindow c W ω ↔ emptyWindow c W ω' := by
  unfold emptyWindow
  apply not_congr
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨l,hl⟩ := (h c (mark c k ω) ⟨rfl,hk⟩).mp ⟨k,rfl⟩
    exact ⟨l,by rw [show mark c l ω' = mark c k ω from hl]; exact hk⟩
  · rintro ⟨k,hk⟩
    obtain ⟨l,hl⟩ := (h c (mark c k ω') ⟨rfl,hk⟩).mpr ⟨k,rfl⟩
    exact ⟨l,by rw [show mark c l ω = mark c k ω' from hl]; exact hk⟩

theorem localGate_congr (c : I → Clock) (W : I → Set ℝ) (empty : I → Bool)
    {ω ω' : Sample} (h : AgreeOn (scope c W) ω ω') :
    ω ∈ localGate c W empty ↔ ω' ∈ localGate c W empty := by
  change (∀ i, localBit (empty i) (c i) (W i) ω = true) ↔
    ∀ i, localBit (empty i) (c i) (W i) ω' = true
  apply forall_congr'
  intro i
  have he : {p : Clock × ℝ | p.1 = c i ∧ p.2 ∈ W i} ⊆ scope c W :=
    fun _ hp => ⟨i,hp⟩
  have hh := emptyWindow_congr (agree_mono he h)
  unfold localBit
  by_cases hs : emptyWindow (c i) (W i) ω
  · rw [decide_eq_true hs, decide_eq_true (hh.mp hs)]
  · rw [decide_eq_false hs, decide_eq_false (fun h' => hs (hh.mpr h'))]

variable [Fintype I] [DecidableEq I]

theorem localBit_eq_soundCount (c : I → Clock) (s t : I → ℝ) (N : ℕ)
    (i : I) (empty : Bool) (ω : Sample) :
    localBit empty (c i) (Ioc (s i) (t i)) ω = bit empty (soundCount c s t N i ω) := by
  unfold localBit bit
  have he : emptyWindow (c i) (Ioc (s i) (t i)) ω ↔ soundCount c s t N i ω = 0 :=
    (soundCount_zero c s t N i ω).symm
  by_cases hs : emptyWindow (c i) (Ioc (s i) (t i)) ω
  · rw [decide_eq_true hs, decide_eq_true (he.mp hs)]
  · rw [decide_eq_false hs, decide_eq_false (fun h' => hs (he.mpr h'))]

theorem localGate_eq_soundCount (c : I → Clock) (s t : I → ℝ) (N : ℕ)
    (empty : I → Bool) :
    localGate c (fun i => Ioc (s i) (t i)) empty =
      {ω | ∀ i, bit (empty i) (soundCount c s t N i ω) = true} := by
  ext ω
  simp only [localGate,Set.mem_setOf_eq,localBit_eq_soundCount c s t N]

def anchorScope (Z m j : ℕ) (hj : ExpanderThreshold.start ≤ j) (back : Bool) :
    Set (Clock × ℝ) :=
  scope (laneClock Z j back) (laneWindow m j hj back)

def anchorGate (Z m j : ℕ) (hj : ExpanderThreshold.start ≤ j) (back : Bool) : Set Sample :=
  localGate (laneClock Z j back) (laneWindow m j hj back) laneEmpty

theorem anchorScope_subset_fresh (Z m j : ℕ) (hj : ExpanderThreshold.start ≤ j) (back : Bool) :
    anchorScope Z m j hj back ⊆ ClockFreshSupport.lanes Z j hj := by
  rintro p ⟨u,hu⟩
  exact ⟨m,back,u,hu⟩

theorem anchorScope_subset_high (Z m j : ℕ) (hj : ExpanderThreshold.start ≤ j) (back : Bool) :
    anchorScope Z m j hj back ⊆ ClockFreshSupport.high Z j hj :=
  fun _ hp => Or.inl (anchorScope_subset_fresh Z m j hj back hp)

theorem anchorGate_congr (Z m j : ℕ) (hj : ExpanderThreshold.start ≤ j) (back : Bool)
    {ω ω' : Sample} (h : AgreeOn (anchorScope Z m j hj back) ω ω') :
    ω ∈ anchorGate Z m j hj back ↔ ω' ∈ anchorGate Z m j hj back :=
  localGate_congr _ _ _ h

theorem anchorGate_forward (Z m j : ℕ) (hj : ExpanderThreshold.start ≤ j) :
    anchorGate Z m j hj false = ClockConcreteLane.forwardGate Z j m hj := by
  simp only [anchorGate,laneClock,laneWindow,Bool.false_eq_true,if_false,
    ClockConcreteLane.forwardGate,ClockConcreteLane.gate,ClockConcreteLane.counts]
  exact localGate_eq_soundCount _ _ _ _ _

theorem anchorGate_backward (Z m j : ℕ) (hj : ExpanderThreshold.start ≤ j) :
    anchorGate Z m j hj true = ClockBackwardLane.backwardGate Z j m hj := by
  simp only [anchorGate,laneClock,laneWindow,if_true,
    ClockBackwardLane.backwardGate,ClockBackwardLane.gate,ClockBackwardLane.counts]
  exact localGate_eq_soundCount _ _ _ _ _

theorem forwardGate_congr (Z m j : ℕ) (hj : ExpanderThreshold.start ≤ j)
    {ω ω' : Sample} (h : AgreeOn (anchorScope Z m j hj false) ω ω') :
    ω ∈ ClockConcreteLane.forwardGate Z j m hj ↔ ω' ∈ ClockConcreteLane.forwardGate Z j m hj := by
  rw [← anchorGate_forward]
  exact anchorGate_congr Z m j hj false h

theorem backwardGate_congr (Z m j : ℕ) (hj : ExpanderThreshold.start ≤ j)
    {ω ω' : Sample} (h : AgreeOn (anchorScope Z m j hj true) ω ω') :
    ω ∈ ClockBackwardLane.backwardGate Z j m hj ↔ ω' ∈ ClockBackwardLane.backwardGate Z j m hj := by
  rw [← anchorGate_backward]
  exact anchorGate_congr Z m j hj true h

theorem anchorGate_measurable (Z m j : ℕ) (hj : ExpanderThreshold.start ≤ j) (back : Bool) :
    MeasurableSet (anchorGate Z m j hj back) := by
  cases back
  · rw [anchorGate_forward]
    exact ClockConcreteLane.gate_measurable Z hj _ _
  · rw [anchorGate_backward]
    exact ClockBackwardLane.backwardGate_measurable Z hj m

/-- Pointwise locality before specializing to an integer anchor. -/
theorem gate_congr (Z j : ℕ) (a : ℝ) (w : ℝ≥0) {ω ω' : Sample}
    (h : AgreeOn (scope (ClockConcreteLane.clock Z j) (fun i =>
      Ioc (ClockConcreteLane.lower j a w i) (ClockConcreteLane.upper j a w i))) ω ω') :
    ω ∈ ClockConcreteLane.gate Z j a w ↔ ω' ∈ ClockConcreteLane.gate Z j a w := by
  have hl := localGate_congr _ _ laneEmpty h
  rw [localGate_eq_soundCount _ _ _ (ClockConcreteLane.horizon j a w)] at hl
  exact hl

theorem reverse_gate_congr (Z j : ℕ) (a : ℝ) (w : ℝ≥0) {ω ω' : Sample}
    (h : AgreeOn (scope (ClockBackwardLane.clock Z j) (fun i =>
      Ioc (ClockBackwardLane.lower j a w i) (ClockBackwardLane.upper j a w i))) ω ω') :
    ω ∈ ClockBackwardLane.gate Z j a w ↔ ω' ∈ ClockBackwardLane.gate Z j a w := by
  have hl := localGate_congr _ _ laneEmpty h
  rw [localGate_eq_soundCount _ _ _ (ClockBackwardLane.horizon j a w)] at hl
  exact hl

end
end PS.ClockLaneLocal
