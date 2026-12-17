import PS.ClockCountSum
import PS.ClockConcreteBase

/-! One scheduled forward lane attempt, read from the same graph and
shared clock space as the bottom-star certificate. -/
open scoped Classical NNReal ENNReal
noncomputable section
namespace PS.ClockConcreteLane
open Set MeasureTheory ProbabilityTheory Count Certificates CertificatesPaths
  InfinitePath Concrete ConcreteBridgePaths ClockSpace ClockCountSum ExpanderThreshold

abbrev Chan (j : ℕ) := LaneChannel j (level j)

def shortTime (j : ℕ) (a : ℝ) (w : ℝ≥0) (k : ℕ) : ℝ :=
  a+(k:ℝ)*(w:ℝ)/((j:ℝ)+2)

def armTime (j : ℕ) (a : ℝ) (w : ℝ≥0) (k : ℕ) : ℝ :=
  shortTime j a w (j+2)+k

def clock (Z j : ℕ) : Chan j → Clock
  | .inl (.inl _) => .inl (shortRoute Z j (j+2))
  | .inl (.inr i) => .inr (shortRoute Z j i,shortRoute Z j (i.val+1))
  | .inr (i,c) =>
    if c = 0 then .inl (privateArm Z j i)
    else if c = 1 then .inl (privateArm Z j (i.val+1))
    else .inr (privateArm Z j i,privateArm Z j (i.val+1))

def lower (j : ℕ) (a : ℝ) (w : ℝ≥0) : Chan j → ℝ
  | .inl (.inl _) => shortTime j a w 0
  | .inl (.inr i) => shortTime j a w i
  | .inr (i,_) => armTime j a w i

def upper (j : ℕ) (a : ℝ) (w : ℝ≥0) : Chan j → ℝ
  | .inl (.inl _) => shortTime j a w (j+2)
  | .inl (.inr i) => shortTime j a w (i.val+1)
  | .inr (i,_) => armTime j a w (i.val+1)

theorem shortTime_mono (j : ℕ) (a : ℝ) (w : ℝ≥0) : Monotone (shortTime j a w) := by
  intro i k h
  unfold shortTime
  have hd : (0:ℝ) ≤ (j:ℝ)+2 := by positivity
  have hm := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ k by exact_mod_cast h) w.property
  exact add_le_add_left (div_le_div_of_nonneg_right hm hd) _

theorem armTime_mono (j : ℕ) (a : ℝ) (w : ℝ≥0) : Monotone (armTime j a w) := by
  intro i k h
  unfold armTime
  exact add_le_add_left (by exact_mod_cast h) _

theorem shortTime_start (j : ℕ) (a : ℝ) (w : ℝ≥0) :
    shortTime j a w 0 = a := by simp [shortTime]

theorem shortTime_end (j : ℕ) (a : ℝ) (w : ℝ≥0) :
    shortTime j a w (j+2) = a+w := by
  simp [shortTime]
  have hd : ((j:ℝ)+2) ≠ 0 := by positivity
  field_simp

theorem separated {s t S T : ℝ} (h : t ≤ S) : Disjoint (Ioc s t) (Ioc S T) :=
  Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge (hx.2.trans h)) hy.1

theorem same_clock_disjoint (Z : ℕ) {j : ℕ} (hj : start ≤ j) (a : ℝ) (w : ℝ≥0)
    (x y : Chan j) (hne : x ≠ y) (hc : clock Z j x = clock Z j y) :
    Disjoint (Ioc (lower j a w x) (upper j a w x)) (Ioc (lower j a w y) (upper j a w y)) := by
  rcases x with (u|i)|⟨i,c⟩ <;> rcases y with (v|k)|⟨k,d⟩
  · cases u; cases v; exact (hne rfl).elim
  · simp [clock] at hc
  · apply separated
    simp [lower,upper,armTime]
  · simp [clock] at hc
  · rcases lt_trichotomy i.val k.val with hh|hh|hh
    · exact separated (shortTime_mono j a w (show i.val+1 ≤ k.val by omega))
    · exact (hne (by rw [show i = k from Fin.ext hh])).elim
    · exact (separated (shortTime_mono j a w (show k.val+1 ≤ i.val by omega))).symm
  · apply separated
    have hh := shortTime_mono j a w (Nat.succ_le_of_lt i.isLt)
    have hnon : 0 ≤ (k.val:ℝ) := Nat.cast_nonneg _
    simp [lower,upper,armTime]
    linarith
  · apply Disjoint.symm
    apply separated
    simp [lower,upper,armTime]
  · apply Disjoint.symm
    apply separated
    have hh := shortTime_mono j a w (Nat.succ_le_of_lt k.isLt)
    have hnon : 0 ≤ (i.val:ℝ) := Nat.cast_nonneg _
    simp [lower,upper,armTime]
    linarith
  · rcases lt_trichotomy i.val k.val with hh|hh|hh
    · exact separated (armTime_mono j a w (show i.val+1 ≤ k.val by omega))
    · obtain rfl : i = k := Fin.ext hh
      have hd : c ≠ d := fun he => hne (by rw [he])
      have hp := (private_adj Z hj i.isLt).ne
      fin_cases c <;> fin_cases d <;> simp [clock,hp,Ne.symm hp] at hc hd
    · exact (separated (armTime_mono j a w (show k.val+1 ≤ i.val by omega))).symm

theorem lower_nonneg (j : ℕ) {a : ℝ} (ha : 0 ≤ a) (w : ℝ≥0) (v : Chan j) :
    0 ≤ lower j a w v := by
  rcases v with (u|i)|⟨i,c⟩ <;> simp only [lower,shortTime,armTime] <;> positivity

theorem window_order (j : ℕ) (a : ℝ) (w : ℝ≥0) (v : Chan j) :
    lower j a w v ≤ upper j a w v := by
  rcases v with (u|i)|⟨i,c⟩
  · exact shortTime_mono j a w (Nat.zero_le _)
  · exact shortTime_mono j a w (Nat.le_succ _)
  · exact armTime_mono j a w (Nat.le_succ _)

def horizon (j : ℕ) (a : ℝ) (w : ℝ≥0) : ℕ := ⌈armTime j a w (10*level j)⌉₊

theorem upper_le_horizon (j : ℕ) (a : ℝ) (w : ℝ≥0) (v : Chan j) :
    upper j a w v ≤ horizon j a w := by
  refine le_trans ?_ (Nat.le_ceil _)
  rcases v with (u|i)|⟨i,c⟩
  · simp [armTime,upper]
  · have hh := shortTime_mono j a w (Nat.succ_le_of_lt i.isLt)
    have hnon : 0 ≤ ((10*level j:ℕ):ℝ) := Nat.cast_nonneg _
    simp only [armTime,upper]
    linarith
  · exact armTime_mono j a w (Nat.succ_le_of_lt i.isLt)

theorem mean_eq (Z j : ℕ) (a : ℝ) (w : ℝ≥0) (v : Chan j) :
    rate positiveRate (clock Z j v) * ⟨upper j a w v-lower j a w v,
      sub_nonneg.mpr (window_order j a w v)⟩ = laneMean w v := by
  apply NNReal.eq
  rcases v with (u|i)|⟨i,c⟩
  · simp [clock,rate,lower,upper,laneMean,shortTime_start,shortTime_end]
  · simp [clock,rate,lower,upper,laneMean,shortTime]
    ring
  · fin_cases c <;> simp [clock,rate,lower,upper,laneMean,armTime]


def counts (Z j : ℕ) (a : ℝ) (w : ℝ≥0) (v : Chan j) : Sample → ℕ :=
  soundCount (clock Z j) (lower j a w) (upper j a w) (horizon j a w) v

theorem counts_measurable (Z : ℕ) {j : ℕ} (hj : start ≤ j) (a : ℝ) (w : ℝ≥0)
    (v : Chan j) : Measurable (counts Z j a w v) :=
  measurable_soundCount (same_clock_disjoint Z hj a w) _ v

theorem counts_independent (Z : ℕ) {j : ℕ} (hj : start ≤ j) {a : ℝ} (ha : 0 ≤ a)
    (w : ℝ≥0) : iIndepFun (counts Z j a w) (law positiveRate) :=
  independent_soundCounts (same_clock_disjoint Z hj a w) _ _
    (lower_nonneg j ha w) (upper_le_horizon j a w)

theorem counts_map (Z : ℕ) {j : ℕ} (hj : start ≤ j) {a : ℝ} (ha : 0 ≤ a)
    (w : ℝ≥0) (v : Chan j) :
    Measure.map (counts Z j a w v) (law positiveRate) = poissonMeasure (laneMean w v) := by
  rw [counts,soundCount_map (same_clock_disjoint Z hj a w),
    mean_eq]
  · exact lower_nonneg j ha w v
  · exact window_order j a w v
  · exact upper_le_horizon j a w v

def gate (Z j : ℕ) (a : ℝ) (w : ℝ≥0) : Set Sample :=
  {ω | ∀ v, bit (laneEmpty v) (counts Z j a w v ω) = true}

theorem gate_mass (Z : ℕ) {j : ℕ} (hj : start ≤ j) {a : ℝ} (ha : 0 ≤ a)
    (w : ℝ≥0) (hw : (w:ℝ) = Count.width j) :
    law positiveRate (gate Z j a w) = ENNReal.ofReal (Trials.lane (Count.shortcut j) (level j)) :=
  lane_mass w hw (counts Z j a w) (counts_measurable Z hj a w) (counts_independent Z hj ha w)
    (fun v => poisson_empty (counts_measurable Z hj a w v) _ (counts_map Z hj ha w v))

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

theorem lane_count_ok (Z j : ℕ) (a : ℝ) (w : ℝ≥0) (ω : Sample) :
    LaneCountOK (InfiniteMeasurable.marks enumeration ω) (shortRoute Z j) (privateArm Z j)
      (shortTime j a w) (armTime j a w) (fun v => counts Z j a w v ω) := by
  have hd (v : Chan j) := soundCount_zero (clock Z j) (lower j a w) (upper j a w) (horizon j a w) v ω
  refine ⟨?_,fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · exact (hd (.inl (.inl ()))).trans (ClockConcreteBase.no_recovery_iff ω _ _ _)
  · exact (not_congr (hd (.inl (.inr i)))).trans
      (not_not.trans (ClockConcreteBase.has_arrow_iff ω _ _ _ _))
  · exact (not_congr (hd (.inr (i,2)))).trans
      (not_not.trans (ClockConcreteBase.has_arrow_iff ω _ _ _ _))
  · exact (hd (.inr (i,0))).trans (ClockConcreteBase.no_recovery_iff ω _ _ _)
  · exact (hd (.inr (i,1))).trans (ClockConcreteBase.no_recovery_iff ω _ _ _)

theorem gate_path (Z : ℕ) {j : ℕ} (hj : start ≤ j) (a : ℝ) (w : ℝ≥0) (ω : Sample)
    (h : ω ∈ gate Z j a w)
    (hsafe : Clear (InfiniteMeasurable.marks enumeration ω) 0 a (a+w) ∧
      ∀ k ≤ j, Clear (InfiniteMeasurable.marks enumeration ω)
        (Arms.rail (originalPlan Z) k) a (a+w)) :
    Reach (augmented Z) (InfiniteMeasurable.marks enumeration ω)
      0 a (Arms.base (originalPlan Z) j) (armTime j a w (10*level j)) (10*level j+(j+2)) := by
  have hm := shortTime_mono j a w
  have ht : ∀ i ≤ j+2, a ≤ shortTime j a w i ∧ shortTime j a w i ≤ a+w := by
    intro i hi
    exact ⟨by simpa only [shortTime_start] using hm (Nat.zero_le i),
      by simpa only [shortTime_end] using hm hi⟩
  have hh := concrete_lane_count_sound Z hj (shortTime j a w) (armTime j a w)
    ht hm (by simp [armTime]) hsafe (fun v => counts Z j a w v ω)
    (lane_count_ok Z j a w ω) h
  rwa [shortTime_start] at hh

def laneWidth (j : ℕ) (hj : 2 ≤ j) : ℝ≥0 :=
  ⟨Count.width j, (by positivity : 0 ≤ 1 / (j:ℝ)^16).trans (width_bounds hj).1⟩

theorem laneWidth_coe (j : ℕ) (hj : 2 ≤ j) : (laneWidth j hj : ℝ) = Count.width j := rfl


theorem active_two {j : ℕ} (hj : start ≤ j) : 2 ≤ j := by
  have h := (start_specs hj).1
  omega

theorem width_annulus {j : ℕ} (hj : 2 ≤ j) :
    Count.width j = radius (j-1) - radius j := by
  unfold Count.width radius
  rw [Nat.cast_sub (show 1 ≤ j by omega)]
  simp

def forwardGate (Z j m : ℕ) (hj : start ≤ j) : Set Sample :=
  gate Z j ((m:ℝ)+radius j) (laneWidth j (active_two hj))

theorem forwardGate_mass (Z : ℕ) {j : ℕ} (hj : start ≤ j) (m : ℕ) :
    law positiveRate (forwardGate Z j m hj) =
      ENNReal.ofReal (Trials.lane (Count.shortcut j) (level j)) :=
  gate_mass Z hj (add_nonneg (Nat.cast_nonneg _) (radius_nonneg j)) _
    (laneWidth_coe j (active_two hj))

theorem forwardGate_path (Z : ℕ) {j : ℕ} (hj : start ≤ j) (m : ℕ) (ω : Sample)
    (h : ω ∈ forwardGate Z j m hj)
    (hsafe : Clear (InfiniteMeasurable.marks enumeration ω) 0 m ((m:ℝ)+radius (j-1)) ∧
      ∀ k ≤ j, Clear (InfiniteMeasurable.marks enumeration ω)
        (Arms.rail (originalPlan Z) k) m ((m:ℝ)+radius (j-1))) :
    Reach (augmented Z) (InfiniteMeasurable.marks enumeration ω) 0 m
      (Arms.base (originalPlan Z) j)
      ((m:ℝ)+radius (j-1)+((10*level j:ℕ):ℝ)) (10*level j+(j+2)) := by
  let a : ℝ := (m:ℝ)+radius j
  let w : ℝ≥0 := laneWidth j (active_two hj)
  have he : a + (w:ℝ) = (m:ℝ)+radius (j-1) := by
    dsimp [a,w]
    rw [laneWidth_coe,width_annulus (active_two hj)]
    ring
  have ha : (m:ℝ) ≤ a := le_add_of_nonneg_right (radius_nonneg j)
  have hh := gate_path Z hj a w ω h (by
    rw [he]
    exact ⟨clear_sub hsafe.1 ha le_rfl, fun k hk => clear_sub (hsafe.2 k hk) ha le_rfl⟩)
  have hm : Reach (augmented Z) (InfiniteMeasurable.marks enumeration ω) 0 m 0 a 0 := by
    exact .stay ha (clear_sub hsafe.1 le_rfl (by rw [← he]; exact le_add_of_nonneg_right w.property))
  have hp := reach_comp hm hh
  simpa only [armTime,shortTime_end,he,Nat.add_zero] using hp

end PS.ClockConcreteLane
