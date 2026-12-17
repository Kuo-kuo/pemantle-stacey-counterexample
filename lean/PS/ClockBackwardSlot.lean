import PS.ClockSlotFactor
import PS.ClockBackwardLane
import PS.ClockReverseReservoir
import PS.ClockEmbeddedPaths

/-! The reverse ignition and reflected lane gate are tested on disjoint
regions of the original clock configuration, not on a new sample. -/
namespace PS.ClockBackwardSlot
open MeasureTheory ProbabilityTheory Set Finset
open ClockSpace ClockCountSum ClockSlotFactor ClockShiftedWord
open ClockActualReservoir ClockReverseReservoir ClockBackwardLane HarrisWindow
open scoped ENNReal NNReal Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem backward_gate_word_factor
    (Z : ℕ) {j : ℕ} (hj : ExpanderThreshold.start ≤ j) (a : ℝ)
    (w : ℝ≥0) (e : V ↪ ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t)
    (hbefore : t ≤ backArm j a w 0)
    (B : Set (List (Label V))) :
    law Certificates.positiveRate (gate Z j a w ∩ {ω | reverseLabelsIn e s t ω ∈ B}) =
      law Certificates.positiveRate (gate Z j a w) *
        law Certificates.positiveRate {ω | reverseLabelsIn e s t ω ∈ B} := by
  have ha : ClockConcreteLane.armTime j 0 w (10*Count.level j) ≤ a := by
    have h := hs.trans (hst.le.trans hbefore)
    simp only [backArm,Nat.sub_zero] at h
    exact sub_nonneg.mp h
  have ht : t ≤ horizon j a w := by
    have h : 0 ≤ ClockConcreteLane.armTime j 0 w (10*Count.level j) := by
      simp [ClockConcreteLane.armTime,ClockConcreteLane.shortTime_end]; positivity
    exact hbefore.trans ((sub_le_self a h).trans (Nat.le_ceil a))
  let A (v : ClockConcreteLane.Chan j) : Set ℕ :=
    {n | Certificates.bit (Certificates.laneEmpty v) n = true}
  have hh (v : ClockConcreteLane.Chan j) : t ≤ lower j a w v :=
    hbefore.trans (sub_le_sub_left (upper_le_end j w v) a)
  have h := count_gate_word_factor Certificates.positiveRate (clock Z j) (lower j a w)
    (upper j a w) (clockLabels e) s t (horizon j a w) (lower_nonneg j ha)
    (upper_le_horizon j a w) hs hst ht (clockLabels_injective e)
    (same_clock_disjoint Z hj a w)
    (fun v _ _ => (ClockConcreteLane.separated (hh v)).symm) A (turn ⁻¹' B)
  exact h

theorem backward_gate_map_factor
    (Z : ℕ) {j : ℕ} (hj : ExpanderThreshold.start ≤ j) (a : ℝ)
    (w : ℝ≥0) (hwidth : (w:ℝ) = Count.width j)
    (G : SimpleGraph V) (e : V ↪ ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hbefore : t ≤ backArm j a w 0)
    (hc : 0 < Jump.capacity V (Certificates.positiveRate:ℝ)) (S K : Finset V) :
    law Certificates.positiveRate (gate Z j a w ∩ {ω | reverseActualMap G e s t ω S = K}) =
      ENNReal.ofReal (Trials.lane (Count.shortcut j) (Count.level j)) *
      ENNReal.ofReal (Middle.window G Certificates.positiveRate (capacityNN e Certificates.positiveRate)
        ⟨t-s,sub_nonneg.mpr hst.le⟩ (Dual.point K) S) := by
  have ha : ClockConcreteLane.armTime j 0 w (10*Count.level j) ≤ a := by
    have h := hs.trans (hst.le.trans hbefore)
    simp only [backArm,Nat.sub_zero] at h
    exact sub_nonneg.mp h
  have h := backward_gate_word_factor Z hj a w e hs hst hbefore {v | applyWord G v S = K}
  change law _ (gate Z j a w ∩ {ω | reverseActualMap G e s t ω S = K}) =
    law _ (gate Z j a w) * law _ {ω | reverseActualMap G e s t ω S = K} at h
  rw [gate_mass Z hj w ha hwidth, reverse_evaluated_mass G e _ hc hs hst] at h
  exact h

theorem backward_gate_sharedMap_factor
    (Z : ℕ) {j : ℕ} (hj : ExpanderThreshold.start ≤ j) (a : ℝ)
    (w : ℝ≥0) (hwidth : (w:ℝ) = Count.width j)
    (G : SimpleGraph V) (e : V ↪ ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hbefore : t ≤ backArm j a w 0)
    (hc : 0 < Jump.capacity V (Certificates.positiveRate:ℝ)) (Q : SharedMap V) :
    law Certificates.positiveRate (gate Z j a w ∩ {ω | reverseActualMap G e s t ω = Q}) =
      ENNReal.ofReal (Trials.lane (Count.shortcut j) (Count.level j)) *
      ENNReal.ofReal (mapMass G Certificates.positiveRate (capacityNN e Certificates.positiveRate)
        ⟨t-s,sub_nonneg.mpr hst.le⟩ Q) := by
  have ha : ClockConcreteLane.armTime j 0 w (10*Count.level j) ≤ a := by
    have h := hs.trans (hst.le.trans hbefore)
    simp only [backArm,Nat.sub_zero] at h
    exact sub_nonneg.mp h
  have h := backward_gate_word_factor Z hj a w e hs hst hbefore {v | applyWord G v = Q}
  change law _ (gate Z j a w ∩ {ω | reverseActualMap G e s t ω = Q}) =
    law _ (gate Z j a w) * law _ {ω | reverseActualMap G e s t ω = Q} at h
  rw [gate_mass Z hj w ha hwidth, reverse_map_mass G e _ hc hs hst] at h
  exact h

open InfinitePath ClockEmbeddedPaths Certificates

theorem reverse_actual_reach (r : ℝ≥0) (G : PS.Graph)
    (e : V ↪ ℕ) (H : SimpleGraph V) (hAdj : ∀ x y, G.Adj (e x) (e y) ↔ H.Adj x y)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ᵐ ω ∂law r, ∀ T : Finset V, ∀ x ∈ reverseActualMap H e s t ω T,
      ∃ y ∈ T, ∃ k, Reach G (InfiniteMeasurable.marks enumeration ω) (e x) s (e y) t k := by
  filter_upwards [actual_reservoir_reach r G e H hAdj hs hst] with ω hω
  intro T x hx
  obtain ⟨y,hy,hY⟩ := backwards_witness H (labelsIn e s t ω) T hx
  have hy' : y ∈ applyWord H ((windowWord (liftLabel e) s t ω).map Prod.snd) {x} := hY
  obtain ⟨v,hv,k,hk⟩ := hω {x} y hy'
  have he : v = x := Finset.mem_singleton.mp hv
  subst v
  exact ⟨y,hy,k,hk⟩

theorem backward_gate_ignition_reach
    (Z : ℕ) {j : ℕ} (hj : ExpanderThreshold.start ≤ j) (a : ℝ) (w : ℝ≥0)
    (e : V ↪ ℕ) (H : SimpleGraph V)
    (hAdj : ∀ x y, (Concrete.augmented Z).Adj (e x) (e y) ↔ H.Adj x y)
    (b : V) (hb : e b = Arms.base (Concrete.originalPlan Z) j)
    {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ backArm j a w 0) :
    ∀ᵐ ω ∂law Certificates.positiveRate, ω ∈ gate Z j a w →
      (Clear (InfiniteMeasurable.marks enumeration ω) 0 (a-w) a ∧
      ∀ k ≤ j, Clear (InfiniteMeasurable.marks enumeration ω)
        (Arms.rail (Concrete.originalPlan Z) k) (a-w) a) →
      ∀ x ∈ reverseActualMap H e s (backArm j a w 0) ω {b},
        ∃ k, Reach (Concrete.augmented Z) (InfiniteMeasurable.marks enumeration ω) (e x) s 0 a k := by
  filter_upwards [reverse_actual_reach Certificates.positiveRate _ e H hAdj hs hst] with ω hω
  intro hg hsafe x hx
  obtain ⟨y,hy,k,hk⟩ := hω {b} x hx
  have he : y = b := Finset.mem_singleton.mp hy
  subst y
  rw [hb] at hk
  exact ⟨_,reach_comp hk (gate_path Z hj a w ω hg hsafe)⟩

theorem backward_slot_reach
    (Z : ℕ) {j : ℕ} (hj : ExpanderThreshold.start ≤ j) (m : ℕ)
    (e : V ↪ ℕ) (H : SimpleGraph V)
    (hAdj : ∀ x y, (Concrete.augmented Z).Adj (e x) (e y) ↔ H.Adj x y)
    (b : V) (hb : e b = Arms.base (Concrete.originalPlan Z) j)
    {s : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ (m:ℝ)-radius (j-1)-((10*Count.level j:ℕ):ℝ)) :
    ∀ᵐ ω ∂law Certificates.positiveRate, ω ∈ backwardGate Z j m hj →
      (Clear (InfiniteMeasurable.marks enumeration ω) 0 ((m:ℝ)-radius (j-1)) m ∧
      ∀ k ≤ j, Clear (InfiniteMeasurable.marks enumeration ω)
        (Arms.rail (Concrete.originalPlan Z) k) ((m:ℝ)-radius (j-1)) m) →
      ∀ x ∈ reverseActualMap H e s ((m:ℝ)-radius (j-1)-((10*Count.level j:ℕ):ℝ)) ω {b},
        ∃ k, Reach (Concrete.augmented Z) (InfiniteMeasurable.marks enumeration ω) (e x) s 0 m k := by
  filter_upwards [reverse_actual_reach Certificates.positiveRate _ e H hAdj hs hst] with ω hω
  intro hg hsafe x hx
  obtain ⟨y,hy,k,hk⟩ := hω {b} x hx
  have he : y = b := Finset.mem_singleton.mp hy
  subst y
  rw [hb] at hk
  exact ⟨_,reach_comp hk (backwardGate_path Z hj m ω hg hsafe)⟩

end
end PS.ClockBackwardSlot
