import PS.ClockAdaptiveLowRead
import PS.ClockLocalizedRoster
import PS.ClockHierarchyGrid

/-! The actual localized roster inherits the low-support induction.
A second induction consumes only agreement of the finite primitive
observations: base flags, public safety lists, and bridge tests. -/
namespace PS.ClockRecursiveLowRead
open Set MeasureTheory ClockSpace ClockAdaptiveLowRead ClockReservoirLocal
open ClockSurvivalAssembly ClockFreshSupport ConcreteBaseChoice Hierarchy Recurrence
open ClockLocalizedRoster TimelineGrid
open scoped Classical NNReal
noncomputable section

theorem localized_reads (Z : ℕ) : BridgeReads Z (bridgeRoster Z) := by
  intro j hj r C ω ω' h
  have hB := bottomLevel_ge
  have h3 : 3 ≤ j := by omega
  have ha : ExpanderThreshold.start ≤ j+1 := by rw [← bottomLevel_succ]; omega
  apply bridgeRoster_local Z j r h3 ha C
  apply agree_mono _ h
  intro p hp
  exact ⟨hp.2,readScope_subset_low ha (by omega) hp⟩

theorem childRuns_localized_low (Z : ℕ) {δ : ℝ≥0} (hδ : (δ:ℝ) < 1/2)
    (d r : ℕ) {ω ω' : Sample}
    (h : AgreeOn (blockWindow (bottomLevel+d+1) r ∩ low Z (bottomLevel+d+1)) ω ω') :
    childRuns (data Z δ (bridgeRoster Z)) bottomLevel d r ω =
      childRuns (data Z δ (bridgeRoster Z)) bottomLevel d r ω' :=
  childRuns_low_read hδ (localized_reads Z) d r h

theorem localized_localMarks (Z j r : ℕ) (C : Children j) (ω ω' : Sample)
    (h : LocalMarks (j+1) r ω ω') : bridgeRoster Z j r C ω = bridgeRoster Z j r C ω' := by
  by_cases hj : 3 ≤ j ∧ ExpanderThreshold.start ≤ j+1
  · exact bridgeRoster_local Z j r hj.1 hj.2 C (fun a x hx => h a x hx.2)
  · simp only [bridgeRoster,dif_neg hj]

/-- A single fixed schedule is a deterministic finite filter of its trial
outcomes. This reduction uses no equality of the underlying mark times. -/
theorem roster_of_trial_agree {Z j : ℕ} (hj : ExpanderThreshold.start ≤ j)
    {m : ℕ} (K : ClockBridgePathSound.Cuts (j := j) m) {ω ω' : Sample}
    (h : ∀ i l : Fin m,
      ClockLocalizedRoster.Trial (Z := Z) hj (K.a i) (K.b l) (K.s i) K.u K.o K.v (K.t l) ω ↔
      ClockLocalizedRoster.Trial (Z := Z) hj (K.a i) (K.b l) (K.s i) K.u K.o K.v (K.t l) ω') :
    ClockLocalizedRoster.roster (Z := Z) hj K ω = ClockLocalizedRoster.roster (Z := Z) hj K ω' := by
  unfold ClockLocalizedRoster.roster
  congr 1
  ext q
  simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using h q.1 q.2

/-- Agreement of the public safety set makes every selected cut identical.
Agreement of its finite trial bits then makes the parent roster identical. -/
theorem bridges_of_primitive_agree {Z j b : ℕ}
    (h3 : 3 ≤ j) (ha : ExpanderThreshold.start ≤ j+1)
    (C : Children j) {ω ω' : Sample}
    (hs : ClockAdaptiveCuts.actualSafe Z j b ω = ClockAdaptiveCuts.actualSafe Z j b ω')
    (htrial : ∀ a c (W : @ClockAdaptiveCuts.PairWitness j b C a c
          (ClockAdaptiveCuts.actualSafe Z j b ω)),
      let K := ClockRestrictedBridge.witnessCuts h3 W
      ∀ i l : Fin (Timeline.count (j+1)),
        ClockLocalizedRoster.Trial (Z := Z) ha (K.a i) (K.b l) (K.s i) K.u K.o K.v (K.t l) ω ↔
          ClockLocalizedRoster.Trial (Z := Z) ha (K.a i) (K.b l) (K.s i) K.u K.o K.v (K.t l) ω') :
    bridgeRoster Z j b C ω = bridgeRoster Z j b C ω' := by
  unfold bridgeRoster
  rw [dif_pos ⟨h3,ha⟩,dif_pos ⟨h3,ha⟩,← hs]
  congr 1
  funext q
  unfold pairRoster
  split
  · rfl
  · rename_i W hW
    exact roster_of_trial_agree ha _ (htrial q.1 q.2 W)

/-- Primitive low transcript agreement throughout a fixed ancestor block.
The witness schedules range over all valid child lists rather than over
any conditional law for the realized list. -/
structure PrimitiveAgreement (Z : ℕ) (δ : ℝ≥0) (J r K : ℕ) (ω ω' : Sample) : Prop where
  base : ∀ b, ClockHierarchyGrid.Contained bottomLevel b J r →
    ClockBaseBlocks.base Z δ b ω = ClockBaseBlocks.base Z δ b ω'
  safety : ∀ k ≥ bottomLevel, k < K → ∀ b, ClockHierarchyGrid.Contained (k+1) b J r →
    ClockAdaptiveCuts.actualSafe Z k b ω = ClockAdaptiveCuts.actualSafe Z k b ω'
  trials : ∀ k ≥ bottomLevel, k < K → ∀ b, ClockHierarchyGrid.Contained (k+1) b J r →
    ∀ C : Children k, ∀ a c
      (W : @ClockAdaptiveCuts.PairWitness k b C a c (ClockAdaptiveCuts.actualSafe Z k b ω))
      (h3 : 3 ≤ k) (ha : ExpanderThreshold.start ≤ k+1),
      let K := ClockRestrictedBridge.witnessCuts h3 W
      ∀ i l : Fin (Timeline.count (k+1)),
        ClockLocalizedRoster.Trial (Z := Z) ha (K.a i) (K.b l) (K.s i) K.u K.o K.v (K.t l) ω ↔
          ClockLocalizedRoster.Trial (Z := Z) ha (K.a i) (K.b l) (K.s i) K.u K.o K.v (K.t l) ω'

theorem run_primitive_agree {Z : ℕ} {δ : ℝ≥0} {J r K : ℕ} {ω ω' : Sample}
    (h : PrimitiveAgreement Z δ J r K ω ω') :
    ∀ d b, bottomLevel+d ≤ K → ClockHierarchyGrid.Contained (bottomLevel+d) b J r →
      Hierarchy.run (data Z δ (bridgeRoster Z)) bottomLevel d b ω =
        Hierarchy.run (data Z δ (bridgeRoster Z)) bottomLevel d b ω' := by
  intro d
  induction d with
  | zero =>
    intro b _ hb
    have he := h.base b hb
    simp only [Hierarchy.run,data,he]
  | succ d ih =>
    intro b hK hb
    let j := bottomLevel+d
    let D := data Z δ (bridgeRoster Z)
    have h3 : 3 ≤ j := by have := bottomLevel_ge; dsimp [j]; omega
    have ha : ExpanderThreshold.start ≤ j+1 := by rw [← bottomLevel_succ]; dsimp [j]; omega
    have hbelow : j < K := by dsimp [j] at *; omega
    have hC : childRuns D bottomLevel d b ω = childRuns D bottomLevel d b ω' := by
      funext i
      apply ih _ (Nat.le_of_lt hbelow)
      exact ClockHierarchyGrid.contained_trans (ClockHierarchyGrid.contained_child j b i) hb
    change Hierarchy.run D bottomLevel (d+1) b ω = Hierarchy.run D bottomLevel (d+1) b ω'
    rw [run_next,run_next,hC]
    have hbottom : bottomLevel ≤ j := Nat.le_add_right _ _
    have hB := bridges_of_primitive_agree h3 ha (childRuns D bottomLevel d b ω')
      (h.safety j hbottom hbelow b hb)
      (fun a c W => h.trials j hbottom hbelow b hb _ a c W h3 ha)
    exact congrArg (assemble bottomLevel j b (childRuns D bottomLevel d b ω')) hB

theorem childRuns_primitive_agree {Z : ℕ} {δ : ℝ≥0} {d r : ℕ} {ω ω' : Sample}
    (h : PrimitiveAgreement Z δ (bottomLevel+d+1) r (bottomLevel+d) ω ω') :
    childRuns (data Z δ (bridgeRoster Z)) bottomLevel d r ω =
      childRuns (data Z δ (bridgeRoster Z)) bottomLevel d r ω' := by
  funext i
  exact run_primitive_agree h d _ le_rfl
    (ClockHierarchyGrid.contained_child _ r i)

end
end PS.ClockRecursiveLowRead
