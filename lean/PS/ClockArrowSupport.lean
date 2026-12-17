import PS.ClockConcreteLane
import PS.ClockBackwardLane

/-! Physical supports of shared shortcut and private arm arrow queries. -/
namespace PS.ClockArrowSupport
open Set Certificates ConcreteBridgePaths ClockSpace ExpanderThreshold
open ClockConcreteLane (Chan laneWidth active_two laneWidth_coe width_annulus)
open scoped NNReal Classical
noncomputable section

def annulusOC (m j : ℕ) (back : Bool) : Set ℝ :=
  if back then Ioc ((m:ℝ) - radius (j-1)) ((m:ℝ) - radius j)
  else Ioc ((m:ℝ) + radius j) ((m:ℝ) + radius (j-1))

theorem annulusOC_inside {m j : ℕ} (hj : 3 ≤ j) (back : Bool) :
    annulusOC m j back ⊆ Ioc ((m:ℝ)-1/2) ((m:ℝ)+1/2) := by
  have h := radius_half (show 2 ≤ j-1 by omega)
  have hz := radius_nonneg j
  cases back <;> intro t ht <;> simp [annulusOC] at ht <;>
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem annulusOC_disjoint {m m' j k : ℕ} {a b : Bool} (hj : 3 ≤ j) (hk : 3 ≤ k)
    (h : m ≠ m' ∨ a ≠ b ∨ j ≠ k) :
    Disjoint (annulusOC m j a) (annulusOC m' k b) := by
  apply Set.disjoint_left.mpr
  intro t ht hu
  by_cases hm : m = m'
  · subst m'
    cases a <;> cases b <;> simp [annulusOC] at ht hu h
    · rcases lt_or_gt_of_ne h with h|h
      · linarith [ht.1, hu.2, radius_antitone (by omega : 0 < j) (by omega : j ≤ k-1)]
      · linarith [ht.2, hu.1, radius_antitone (by omega : 0 < k) (by omega : k ≤ j-1)]
    · linarith [ht.1, hu.2, radius_nonneg j, radius_nonneg k]
    · linarith [ht.2, hu.1, radius_nonneg j, radius_nonneg k]
    · rcases lt_or_gt_of_ne h with h|h
      · linarith [ht.2, hu.1, radius_antitone (by omega : 0 < j) (by omega : j ≤ k-1)]
      · linarith [ht.1, hu.2, radius_antitone (by omega : 0 < k) (by omega : k ≤ j-1)]
  · have ht' := annulusOC_inside hj a ht
    have hu' := annulusOC_inside hk b hu
    rcases lt_or_gt_of_ne hm with hm|hm
    · have hm' : (m:ℝ) + 1 ≤ m' := by exact_mod_cast hm
      linarith [ht'.2,hu'.1]
    · have hm' : (m':ℝ) + 1 ≤ m := by exact_mod_cast hm
      linarith [ht'.1,hu'.2]

def laneClock (Z j : ℕ) (back : Bool) (v : Chan j) : Clock :=
  if back then ClockBackwardLane.clock Z j v else ClockConcreteLane.clock Z j v

def laneWindow (m j : ℕ) (hj : start ≤ j) (back : Bool) (v : Chan j) : Set ℝ :=
  let w := laneWidth j (active_two hj)
  if back then Ioc (ClockBackwardLane.lower j ((m:ℝ)-radius j) w v)
    (ClockBackwardLane.upper j ((m:ℝ)-radius j) w v)
  else Ioc (ClockConcreteLane.lower j ((m:ℝ)+radius j) w v)
    (ClockConcreteLane.upper j ((m:ℝ)+radius j) w v)

theorem short_window_subset (m : ℕ) {j : ℕ} (hj : start ≤ j) (back : Bool)
    (v : Unit ⊕ Fin (j+2)) :
    laneWindow m j hj back (.inl v) ⊆ annulusOC m j back := by
  let w := laneWidth j (active_two hj)
  have hw : (w:ℝ) = radius (j-1)-radius j := by
    dsimp [w]
    rw [laneWidth_coe,width_annulus (active_two hj)]
  have hbounds (a : ℝ) :
      a ≤ ClockConcreteLane.lower j a w (.inl v) ∧
        ClockConcreteLane.upper j a w (.inl v) ≤ a+w := by
    have h (i : ℕ) (hi : i ≤ j+2) :
        a ≤ ClockConcreteLane.shortTime j a w i ∧
          ClockConcreteLane.shortTime j a w i ≤ a+w := by
      constructor
      · simpa only [ClockConcreteLane.shortTime_start] using
          ClockConcreteLane.shortTime_mono j a w (Nat.zero_le i)
      · simpa only [ClockConcreteLane.shortTime_end] using
          ClockConcreteLane.shortTime_mono j a w hi
    rcases v with u|i
    · exact ⟨(h 0 (by omega)).1,(h (j+2) le_rfl).2⟩
    · exact ⟨(h i (Nat.le_of_lt i.isLt)).1,(h (i.val+1) (Nat.succ_le_of_lt i.isLt)).2⟩
  cases back
  · intro t ht
    change (m:ℝ)+radius j < t ∧ t ≤ (m:ℝ)+radius (j-1)
    change _ < t ∧ t ≤ _ at ht
    exact ⟨(hbounds _).1.trans_lt ht.1,
      ht.2.trans ((hbounds _).2.trans (by rw [hw]; linarith))⟩
  · intro t ht
    change (m:ℝ)-radius (j-1) < t ∧ t ≤ (m:ℝ)-radius j
    change ((m:ℝ)-radius j) - ClockConcreteLane.upper j 0 w (.inl v) < t ∧
      t ≤ ((m:ℝ)-radius j) - ClockConcreteLane.lower j 0 w (.inl v) at ht
    have hh := hbounds 0
    rw [zero_add,hw] at hh
    constructor <;> linarith [ht.1,ht.2,hh.1,hh.2]

/-- Even shared physical arrow labels at distinct trial coordinates cannot
reuse a point of the same clock. This also covers the short-tip recovery. -/
theorem short_windows_disjoint {m m' j k : ℕ} {a b : Bool}
    (hj : start ≤ j) (hk : start ≤ k) (h : m ≠ m' ∨ a ≠ b ∨ j ≠ k)
    (u : Unit ⊕ Fin (j+2)) (v : Unit ⊕ Fin (k+2)) :
    Disjoint (laneWindow m j hj a (.inl u)) (laneWindow m' k hk b (.inl v)) := by
  have hj3 := (start_specs hj).1
  have hk3 := (start_specs hk).1
  exact (annulusOC_disjoint (by omega) (by omega) h).mono
    (short_window_subset m hj a u) (short_window_subset m' hk b v)

theorem short_arrow_ne_private_arrow (Z : ℕ) {j k : ℕ}
    (hk : start ≤ k) (a b : Bool) (i : Fin (j+2)) (l : Fin (10*Count.level k)) :
    laneClock Z j a (.inl (.inr i)) ≠ laneClock Z k b (.inr (l,2)) := by
  have hne (n : ℕ) : shortRoute Z j i ≠ privateArm Z k n := by
    rcases short_safe_vertex (Z := Z) i.isLt with hh|⟨q,_,hh⟩
    · rw [hh]
      exact (private_ne_hub Z hk n).symm
    · rw [hh]
      exact (private_ne_rail Z hk n q).symm
  cases a <;> cases b <;>
    simp [laneClock,ClockBackwardLane.clock,ClockBackwardLane.reverseClock,ClockConcreteLane.clock,
      hne l.val,hne (l.val+1)]

theorem private_channel_clock_ne_of_level_ne (Z : ℕ) {j k : ℕ}
    (hj : start ≤ j) (hk : start ≤ k) (hjk : j ≠ k) (a b : Bool)
    (i : Fin (10*Count.level j) × Fin 3) (l : Fin (10*Count.level k) × Fin 3) :
    laneClock Z j a (.inr i) ≠ laneClock Z k b (.inr l) := by
  rcases i with ⟨i,c⟩
  rcases l with ⟨l,d⟩
  have hh (x y : ℕ) := private_disjoint Z hj hk hjk x y
  cases a <;> cases b <;> fin_cases c <;> fin_cases d <;>
    simp [laneClock,ClockBackwardLane.clock,ClockBackwardLane.reverseClock,ClockConcreteLane.clock,hh]

theorem short_private_clock_ne_of_level_ne (Z : ℕ) {j k : ℕ}
    (hj : start ≤ j) (hk : start ≤ k) (hjk : j ≠ k) (a b : Bool)
    (u : Unit ⊕ Fin (j+2)) (v : Fin (10*Count.level k) × Fin 3) :
    laneClock Z j a (.inl u) ≠ laneClock Z k b (.inr v) := by
  rcases v with ⟨v,c⟩
  rcases u with u|i
  · cases u
    have hn (n : ℕ) : shortRoute Z j (j+2) ≠ privateArm Z k n := by
      rw [short_private_aligned Z hj]
      exact private_disjoint Z hj hk hjk 0 n
    cases a <;> cases b <;> fin_cases c <;>
      simp [laneClock,ClockBackwardLane.clock,ClockBackwardLane.reverseClock,ClockConcreteLane.clock,hn]
  · fin_cases c
    · cases a <;> cases b <;>
        simp [laneClock,ClockBackwardLane.clock,ClockBackwardLane.reverseClock,ClockConcreteLane.clock]
    · cases a <;> cases b <;>
        simp [laneClock,ClockBackwardLane.clock,ClockBackwardLane.reverseClock,ClockConcreteLane.clock]
    · exact short_arrow_ne_private_arrow Z hk a b i v

/-- All physical lane-count coordinates across two distinct scales are
nonoverlapping whenever their underlying clock is the same. -/
theorem lane_windows_disjoint_of_level_ne (Z : ℕ) {m m' j k : ℕ}
    (hj : start ≤ j) (hk : start ≤ k) (hjk : j ≠ k) (a b : Bool)
    (u : Chan j) (v : Chan k) (he : laneClock Z j a u = laneClock Z k b v) :
    Disjoint (laneWindow m j hj a u) (laneWindow m' k hk b v) := by
  rcases u with u|u <;> rcases v with v|v
  · exact short_windows_disjoint hj hk (.inr (.inr hjk)) u v
  · exact (short_private_clock_ne_of_level_ne Z hj hk hjk a b u v he).elim
  · exact (short_private_clock_ne_of_level_ne Z hk hj hjk.symm b a v u he.symm).elim
  · exact (private_channel_clock_ne_of_level_ne Z hj hk hjk a b u v he).elim

def span (j : ℕ) : ℝ := radius (j-1) + ((10*Count.level j:ℕ):ℝ)

theorem lane_window_subset_span (m : ℕ) {j : ℕ} (hj : start ≤ j)
    (back : Bool) (v : Chan j) :
    laneWindow m j hj back v ⊆
      (if back then Ioc ((m:ℝ)-span j) ((m:ℝ)-radius j)
      else Ioc ((m:ℝ)+radius j) ((m:ℝ)+span j)) := by
  let w := laneWidth j (active_two hj)
  have hw : (w:ℝ) = radius (j-1)-radius j := by
    dsimp [w]
    rw [laneWidth_coe,width_annulus (active_two hj)]
  cases back
  · intro t ht
    change (m:ℝ)+radius j < t ∧ t ≤ (m:ℝ)+span j
    let a := (m:ℝ)+radius j
    change ClockConcreteLane.lower j a w v < t ∧ t ≤ ClockConcreteLane.upper j a w v at ht
    have hl : a ≤ ClockConcreteLane.lower j a w v := by
      rcases v with (u|i)|⟨i,c⟩
      · simp [ClockConcreteLane.lower, ClockConcreteLane.shortTime_start]
      · exact le_add_of_nonneg_right (by positivity)
      · rw [ClockConcreteLane.lower, ClockConcreteLane.armTime,ClockConcreteLane.shortTime_end]
        exact (le_add_of_nonneg_right w.property).trans
          (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have hu : ClockConcreteLane.upper j a w v ≤ ClockConcreteLane.armTime j a w (10*Count.level j) := by
      rcases v with (u|i)|⟨i,c⟩
      · simp [ClockConcreteLane.upper,ClockConcreteLane.armTime]
      · exact (ClockConcreteLane.shortTime_mono _ _ _ (Nat.succ_le_of_lt i.isLt)).trans
          (by simp [ClockConcreteLane.armTime])
      · exact ClockConcreteLane.armTime_mono _ _ _ (Nat.succ_le_of_lt i.isLt)
    refine ⟨hl.trans_lt ht.1,ht.2.trans (hu.trans ?_)⟩
    simp only [ClockConcreteLane.armTime,ClockConcreteLane.shortTime_end,span,hw,a]
    linarith
  · intro t ht
    change (m:ℝ)-span j < t ∧ t ≤ (m:ℝ)-radius j
    let a := (m:ℝ)-radius j
    change a - ClockConcreteLane.upper j 0 w v < t ∧ t ≤ a - ClockConcreteLane.lower j 0 w v at ht
    have hu := ClockBackwardLane.upper_le_end j w v
    simp only [ClockConcreteLane.armTime,ClockConcreteLane.shortTime_end,zero_add,hw] at hu
    have hl := ClockConcreteLane.lower_nonneg j (a := 0) le_rfl w v
    unfold span
    dsimp only [a] at ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem lane_windows_opposite_disjoint (m : ℕ) {j k : ℕ}
    (hj : start ≤ j) (hk : start ≤ k) (u : Chan j) (v : Chan k) :
    Disjoint (laneWindow m j hj true u) (laneWindow m k hk false v) := by
  have hc : (m:ℝ)-radius j ≤ (m:ℝ)+radius k := by
    linarith [radius_nonneg j,radius_nonneg k]
  exact (ClockConcreteLane.separated hc).mono
    (lane_window_subset_span m hj true u) (lane_window_subset_span m hk false v)

theorem lane_window_subset_centered_span (m : ℕ) {j : ℕ} (hj : start ≤ j)
    (back : Bool) (v : Chan j) :
    laneWindow m j hj back v ⊆ Ioc ((m:ℝ)-span j) ((m:ℝ)+span j) := by
  have h0 : 0 ≤ span j := add_nonneg (radius_nonneg _) (Nat.cast_nonneg _)
  have hr := radius_nonneg j
  intro t ht
  have hh := lane_window_subset_span m hj back v ht
  cases back
  · change (m:ℝ)+radius j < t ∧ t ≤ (m:ℝ)+span j at hh
    exact ⟨by linarith [hh.1],hh.2⟩
  · change (m:ℝ)-span j < t ∧ t ≤ (m:ℝ)-radius j at hh
    exact ⟨hh.1,by linarith [hh.2]⟩

theorem lane_windows_disjoint_of_anchor_gap {m m' j k : ℕ}
    (hj : start ≤ j) (hk : start ≤ k) (a b : Bool) (u : Chan j) (v : Chan k)
    (h : (m:ℝ)+span j ≤ (m':ℝ)-span k) :
    Disjoint (laneWindow m j hj a u) (laneWindow m' k hk b v) :=
  (ClockConcreteLane.separated h).mono
    (lane_window_subset_centered_span m hj a u) (lane_window_subset_centered_span m' hk b v)

end
end PS.ClockArrowSupport
