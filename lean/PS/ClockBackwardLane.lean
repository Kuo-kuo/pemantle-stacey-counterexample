import PS.ClockConcreteLane

/-! A backward lane is read in the original clock sample, using reversed
arrow clocks and reflected time intervals. -/
open scoped Classical NNReal ENNReal
noncomputable section
namespace PS.ClockBackwardLane
open Set MeasureTheory ProbabilityTheory Count Certificates CertificatesPaths
  InfinitePath Concrete ConcreteBridgePaths ClockSpace ClockCountSum ExpanderThreshold
open ClockConcreteLane (Chan shortTime armTime shortTime_mono armTime_mono shortTime_start
  shortTime_end separated active_two laneWidth laneWidth_coe width_annulus)

def reverseClock : Clock → Clock
  | .inl v => .inl v
  | .inr (v,u) => .inr (u,v)

theorem reverseClock_injective : Function.Injective reverseClock := by
  have h (c : Clock) : reverseClock (reverseClock c) = c := by
    rcases c with v|⟨v,u⟩ <;> rfl
  exact Function.LeftInverse.injective h

def clock (Z j : ℕ) (v : Chan j) : Clock :=
  reverseClock (ClockConcreteLane.clock Z j v)

def lower (j : ℕ) (a : ℝ) (w : ℝ≥0) (v : Chan j) : ℝ :=
  a - ClockConcreteLane.upper j 0 w v

def upper (j : ℕ) (a : ℝ) (w : ℝ≥0) (v : Chan j) : ℝ :=
  a - ClockConcreteLane.lower j 0 w v

theorem same_clock_disjoint (Z : ℕ) {j : ℕ} (hj : start ≤ j) (a : ℝ) (w : ℝ≥0)
    (x y : Chan j) (hne : x ≠ y) (hc : clock Z j x = clock Z j y) :
    Disjoint (Ioc (lower j a w x) (upper j a w x)) (Ioc (lower j a w y) (upper j a w y)) := by
  have hf := ClockConcreteLane.same_clock_disjoint Z hj 0 w x y hne (reverseClock_injective hc)
  by_cases hx : ClockConcreteLane.lower j 0 w x < ClockConcreteLane.upper j 0 w x
  · by_cases hy : ClockConcreteLane.lower j 0 w y < ClockConcreteLane.upper j 0 w y
    · by_cases H : ClockConcreteLane.upper j 0 w x ≤ ClockConcreteLane.lower j 0 w y
      · exact (separated (sub_le_sub_left H a)).symm
      · have K : ClockConcreteLane.upper j 0 w y ≤ ClockConcreteLane.lower j 0 w x := by
          by_contra! hn
          apply (Set.disjoint_left.mp hf) (a := min (ClockConcreteLane.upper j 0 w x)
            (ClockConcreteLane.upper j 0 w y))
          · exact ⟨lt_min hx hn, min_le_left _ _⟩
          · exact ⟨lt_min (lt_of_not_ge H) hy, min_le_right _ _⟩
        exact separated (sub_le_sub_left K a)
    · rw [lower, upper, lower, upper, Ioc_eq_empty (not_lt_of_ge (sub_le_sub_left (le_of_not_gt hy) a))]
      exact disjoint_bot_right
  · rw [lower, upper, lower, upper, Ioc_eq_empty (not_lt_of_ge (sub_le_sub_left (le_of_not_gt hx) a))]
    exact disjoint_bot_left

theorem upper_le_end (j : ℕ) (w : ℝ≥0) (v : Chan j) :
    ClockConcreteLane.upper j 0 w v ≤ armTime j 0 w (10*level j) := by
  rcases v with (u|i)|⟨i,c⟩
  · simp [armTime,ClockConcreteLane.upper]
  · exact (shortTime_mono j 0 w (Nat.succ_le_of_lt i.isLt)).trans
      (by simp [armTime])
  · exact armTime_mono j 0 w (Nat.succ_le_of_lt i.isLt)

theorem lower_nonneg (j : ℕ) {a : ℝ} {w : ℝ≥0}
    (ha : armTime j 0 w (10*level j) ≤ a) (v : Chan j) :
    0 ≤ lower j a w v :=
  sub_nonneg.mpr ((upper_le_end j w v).trans ha)

theorem window_order (j : ℕ) (a : ℝ) (w : ℝ≥0) (v : Chan j) :
    lower j a w v ≤ upper j a w v :=
  sub_le_sub_left (ClockConcreteLane.window_order j 0 w v) a

def horizon (_ : ℕ) (a : ℝ) (_ : ℝ≥0) : ℕ := ⌈a⌉₊

theorem upper_le_horizon (j : ℕ) (a : ℝ) (w : ℝ≥0) (v : Chan j) :
    upper j a w v ≤ horizon j a w :=
  (sub_le_self _ (ClockConcreteLane.lower_nonneg j le_rfl w v)).trans (Nat.le_ceil a)

theorem mean_eq (Z j : ℕ) (a : ℝ) (w : ℝ≥0) (v : Chan j) :
    rate positiveRate (clock Z j v) * ⟨upper j a w v-lower j a w v,
      sub_nonneg.mpr (window_order j a w v)⟩ = laneMean w v := by
  have hr (c : Clock) : rate positiveRate (reverseClock c) = rate positiveRate c := by
    rcases c with x|⟨x,y⟩ <;> rfl
  have he : upper j a w v-lower j a w v =
      ClockConcreteLane.upper j 0 w v-ClockConcreteLane.lower j 0 w v := by
    unfold upper lower
    ring
  have hc : (⟨_,sub_nonneg.mpr (window_order j a w v)⟩ : ℝ≥0) =
      ⟨_, sub_nonneg.mpr (ClockConcreteLane.window_order j 0 w v)⟩ := NNReal.eq he
  rw [clock,hr,hc,ClockConcreteLane.mean_eq]
def counts (Z j : ℕ) (a : ℝ) (w : ℝ≥0) (v : Chan j) : Sample → ℕ :=
  soundCount (clock Z j) (lower j a w) (upper j a w) (horizon j a w) v

theorem counts_measurable (Z : ℕ) {j : ℕ} (hj : start ≤ j) (a : ℝ) (w : ℝ≥0)
    (v : Chan j) : Measurable (counts Z j a w v) :=
  measurable_soundCount (same_clock_disjoint Z hj a w) _ v

theorem counts_independent (Z : ℕ) {j : ℕ} (hj : start ≤ j) {a : ℝ} (w : ℝ≥0) (ha : armTime j 0 w (10*level j) ≤ a) : iIndepFun (counts Z j a w) (law positiveRate) :=
  independent_soundCounts (same_clock_disjoint Z hj a w) _ _
    (lower_nonneg j ha) (upper_le_horizon j a w)

theorem counts_map (Z : ℕ) {j : ℕ} (hj : start ≤ j) {a : ℝ} (w : ℝ≥0) (ha : armTime j 0 w (10*level j) ≤ a) (v : Chan j) :
    Measure.map (counts Z j a w v) (law positiveRate) = poissonMeasure (laneMean w v) := by
  rw [counts,soundCount_map (same_clock_disjoint Z hj a w),
    mean_eq]
  · exact lower_nonneg j ha v
  · exact window_order j a w v
  · exact upper_le_horizon j a w v

def gate (Z j : ℕ) (a : ℝ) (w : ℝ≥0) : Set Sample :=
  {ω | ∀ v, bit (laneEmpty v) (counts Z j a w v ω) = true}

theorem gate_mass (Z : ℕ) {j : ℕ} (hj : start ≤ j) {a : ℝ} (w : ℝ≥0) (ha : armTime j 0 w (10*level j) ≤ a) (hw : (w:ℝ) = Count.width j) :
    law positiveRate (gate Z j a w) = ENNReal.ofReal (Trials.lane (Count.shortcut j) (level j)) :=
  lane_mass w hw (counts Z j a w) (counts_measurable Z hj a w) (counts_independent Z hj w ha)
    (fun v => poisson_empty (counts_measurable Z hj a w v) _ (counts_map Z hj w ha v))

theorem gate_measurable (Z : ℕ) {j : ℕ} (hj : start ≤ j) (a : ℝ) (w : ℝ≥0) :
    MeasurableSet (gate Z j a w) := by
  have he : gate Z j a w = ⋂ v : Chan j, {ω | bit (laneEmpty v) (counts Z j a w v ω) = true} := by
    ext ω
    simp [gate]
  rw [he]
  apply MeasurableSet.iInter
  intro v
  have hB : Measurable (fun n : ℕ => bit (laneEmpty v) n) := Measurable.of_discrete
  exact (hB.comp (counts_measurable Z hj a w v)) (measurableSet_singleton true)



def backShort (j : ℕ) (a : ℝ) (w : ℝ≥0) (i : ℕ) : ℝ :=
  a - shortTime j 0 w (j+2-i)

def backArm (j : ℕ) (a : ℝ) (w : ℝ≥0) (i : ℕ) : ℝ :=
  a - armTime j 0 w (10*level j-i)

theorem backShort_zero (j : ℕ) (a : ℝ) (w : ℝ≥0) :
    backShort j a w 0 = a-w := by simp [backShort, shortTime_end]

theorem backShort_end (j : ℕ) (a : ℝ) (w : ℝ≥0) :
    backShort j a w (j+2) = a := by simp [backShort, shortTime_start]

theorem backArm_zero (j : ℕ) (a : ℝ) (w : ℝ≥0) :
    backArm j a w 0 = a-w-((10*level j:ℕ):ℝ) := by
  simp [backArm,armTime,shortTime_end]
  ring

theorem gate_path (Z : ℕ) {j : ℕ} (hj : start ≤ j) (a : ℝ) (w : ℝ≥0) (ω : Sample)
    (h : ω ∈ gate Z j a w)
    (hsafe : Clear (InfiniteMeasurable.marks enumeration ω) 0 (a-w) a ∧
      ∀ k ≤ j, Clear (InfiniteMeasurable.marks enumeration ω)
        (Arms.rail (originalPlan Z) k) (a-w) a) :
    Reach (augmented Z) (InfiniteMeasurable.marks enumeration ω)
      (Arms.base (originalPlan Z) j) (backArm j a w 0) 0 a ((j+2)+10*level j) := by
  let M := InfiniteMeasurable.marks enumeration ω
  have hs : Monotone (backShort j a w) := fun i k hik =>
    sub_le_sub_left (shortTime_mono j 0 w (Nat.sub_le_sub_left hik _)) _
  have hb : ∀ i ≤ j+2, a-w ≤ backShort j a w i ∧ backShort j a w i ≤ a := by
    intro i hi
    exact ⟨by simpa only [backShort_zero] using hs (Nat.zero_le i),
      by simpa only [backShort_end] using hs hi⟩
  have halign : backArm j a w (10*level j) = backShort j a w 0 := by
    simp [backArm,backShort,armTime]
  have hc (v : Chan j) := soundCount_zero (clock Z j) (lower j a w) (upper j a w) (horizon j a w) v ω
  have hr : ∀ v, bit (laneEmpty v) (counts Z j a w v ω) = true := h
  have recov (v : Chan j) (hv : laneEmpty v = true) (u : ℕ) (hu : clock Z j v = .inl u) :
      Clear M u (lower j a w v) (upper j a w v) := by
    have hn := hr v
    rw [hv] at hn
    have hz : counts Z j a w v ω = 0 := by simpa [bit] using hn
    have hh := (hc v).mp hz
    rw [hu] at hh
    exact (ClockConcreteBase.no_recovery_iff ω _ _ _).mp hh
  have arrow (v : Chan j) (hv : laneEmpty v = false) (u z : ℕ) (hu : clock Z j v = .inr (u,z)) :
      HasArrow M u z (lower j a w v) (upper j a w v) := by
    have hn := hr v
    rw [hv] at hn
    have hz : counts Z j a w v ω ≠ 0 := by simpa [bit] using hn
    have hh := (not_congr (hc v)).mp hz
    rw [hu] at hh
    exact (ClockConcreteBase.has_arrow_iff ω _ _ _ _).mp (not_not.mp hh)
  have hfirst : Clear M (shortRoute Z j (j+2)) (backShort j a w 0) (backShort j a w (j+2)) := by
    simpa [lower,upper,backShort,ClockConcreteLane.lower,ClockConcreteLane.upper] using
      recov (.inl (.inl ())) rfl _ rfl
  have hav (i : ℕ) (hi : i < j+2) :
      HasArrow M (shortRoute Z j (j+2-i)) (shortRoute Z j (j+2-(i+1)))
        (backShort j a w i) (backShort j a w (i+1)) := by
    let k : Fin (j+2) := ⟨j+2-(i+1), by omega⟩
    have he : k.val+1 = j+2-i := by dsimp [k]; omega
    simpa only [clock, ClockConcreteLane.clock, reverseClock, lower, upper,
      ClockConcreteLane.lower, ClockConcreteLane.upper, backShort, he, k] using
      arrow (.inl (.inr k)) rfl _ _ rfl
  have hap (i : ℕ) (hi : i < 10*level j) :
      HasArrow M (privateArm Z j (10*level j-i)) (privateArm Z j (10*level j-(i+1)))
        (backArm j a w i) (backArm j a w (i+1)) := by
    let k : Fin (10*level j) := ⟨10*level j-(i+1), by omega⟩
    have he : k.val+1 = 10*level j-i := by dsimp [k]; omega
    simpa only [lower, upper, ClockConcreteLane.lower, ClockConcreteLane.upper, backArm, he, k] using
      arrow (.inr (k,2)) rfl (privateArm Z j (k.val+1)) (privateArm Z j k) rfl
  have hcp (i : ℕ) (hi : i < 10*level j) :
      Clear M (privateArm Z j (10*level j-i)) (backArm j a w i) (backArm j a w (i+1)) ∧
      Clear M (privateArm Z j (10*level j-(i+1))) (backArm j a w i) (backArm j a w (i+1)) := by
    let k : Fin (10*level j) := ⟨10*level j-(i+1), by omega⟩
    have he : k.val+1 = 10*level j-i := by dsimp [k]; omega
    constructor
    · simpa only [lower, upper, ClockConcreteLane.lower, ClockConcreteLane.upper, backArm, he, k] using
        recov (.inr (k,1)) rfl (privateArm Z j (k.val+1)) rfl
    · simpa only [lower, upper, ClockConcreteLane.lower, ClockConcreteLane.upper, backArm, he, k] using
        recov (.inr (k,0)) rfl (privateArm Z j k) rfl
  simpa only [backShort_end] using concrete_backward_lane_sound Z hj _ _ hb hs halign hsafe
    hfirst hav hap hcp


def backwardGate (Z j m : ℕ) (hj : start ≤ j) : Set Sample :=
  gate Z j ((m:ℝ)-radius j) (laneWidth j (active_two hj))

theorem backwardGate_mass (Z : ℕ) {j : ℕ} (hj : start ≤ j) (m : ℕ)
    (hm : radius (j-1) + ((10*level j:ℕ):ℝ) ≤ (m:ℝ)) :
    law positiveRate (backwardGate Z j m hj) =
      ENNReal.ofReal (Trials.lane (Count.shortcut j) (level j)) := by
  apply gate_mass Z hj _ _ (laneWidth_coe j (active_two hj))
  simp only [armTime,shortTime_end,zero_add,laneWidth_coe,width_annulus (active_two hj)]
  linarith

theorem backwardGate_measurable (Z : ℕ) {j : ℕ} (hj : start ≤ j) (m : ℕ) :
    MeasurableSet (backwardGate Z j m hj) :=
  gate_measurable Z hj _ _

theorem backwardGate_path (Z : ℕ) {j : ℕ} (hj : start ≤ j) (m : ℕ) (ω : Sample)
    (h : ω ∈ backwardGate Z j m hj)
    (hsafe : Clear (InfiniteMeasurable.marks enumeration ω) 0 ((m:ℝ)-radius (j-1)) m ∧
      ∀ k ≤ j, Clear (InfiniteMeasurable.marks enumeration ω)
        (Arms.rail (originalPlan Z) k) ((m:ℝ)-radius (j-1)) m) :
    Reach (augmented Z) (InfiniteMeasurable.marks enumeration ω)
      (Arms.base (originalPlan Z) j)
      ((m:ℝ)-radius (j-1)-((10*level j:ℕ):ℝ)) 0 m ((j+2)+10*level j) := by
  let a : ℝ := (m:ℝ)-radius j
  let w : ℝ≥0 := laneWidth j (active_two hj)
  have he : a - (w:ℝ) = (m:ℝ)-radius (j-1) := by
    dsimp [a,w]
    rw [laneWidth_coe,width_annulus (active_two hj)]
    ring
  have ha : a ≤ (m:ℝ) := sub_le_self _ (radius_nonneg j)
  have hh := gate_path Z hj a w ω h (by
    rw [he]
    exact ⟨clear_sub hsafe.1 le_rfl ha, fun k hk => clear_sub (hsafe.2 k hk) le_rfl ha⟩)
  have hm : Reach (augmented Z) (InfiniteMeasurable.marks enumeration ω) 0 a 0 m 0 := by
    exact .stay ha (clear_sub hsafe.1 (by rw [← he]; exact sub_le_self _ w.property) le_rfl)
  have hp := reach_comp hh hm
  simpa only [backArm_zero, he, Nat.zero_add, Nat.add_zero] using hp

end PS.ClockBackwardLane
