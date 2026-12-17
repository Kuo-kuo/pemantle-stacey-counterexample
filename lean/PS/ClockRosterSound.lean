import PS.ClockLocalizedRoster
import PS.ClockAESurvival

/-! Countably many canonical physical cuts suffice for the almost-sure
path certificate under arbitrary adaptive choices of children and anchors. -/
namespace PS.ClockRosterSound
open Set MeasureTheory ClockSpace ClockBridgePathSound ClockConcreteCuts
open ClockBridgeSchedule ClockAdaptiveCuts ExpanderThreshold Recurrence Hierarchy
open scoped Classical NNReal ENNReal
noncomputable section

def enter (j a : ℕ) (h3 : 3 ≤ j) : ℝ := (a:ℝ) + duration j h3
def leave (j b : ℕ) (h3 : 3 ≤ j) : ℝ := (b:ℝ) - duration j h3
def buffer (j : ℕ) : ℝ := Real.exp (Count.level (j+1))

theorem canonical_sound (Z j : ℕ) (h3 : 3 ≤ j) (hj : start ≤ j+1) :
    ∀ᵐ ω ∂law Certificates.positiveRate, ∀ a b o : ℕ,
      laneExit (j+1) a ≤ enter j a h3 →
      enter j a h3 ≤ (o:ℝ) - buffer j →
      (o:ℝ) + buffer j ≤ leave j b h3 →
      leave j b h3 ≤ laneEntry (j+1) b →
      leftClear Z (j+1) a ω → rightClear Z (j+1) b ω →
      ClockRestrictedBridge.Trial (Z := Z) hj a b (enter j a h3) ((o:ℝ)-buffer j)
        o ((o:ℝ)+buffer j) (leave j b h3) ω →
      ClockBaseBlocks.hubRel Z ω a b := by
  apply ae_all_iff.2
  intro a
  apply ae_all_iff.2
  intro b
  apply ae_all_iff.2
  intro o
  by_cases h : laneExit (j+1) a ≤ enter j a h3 ∧
      enter j a h3 ≤ (o:ℝ)-buffer j ∧ (o:ℝ)+buffer j ≤ leave j b h3 ∧
      leave j b h3 ≤ laneEntry (j+1) b
  · have he : 0 ≤ buffer j := Real.exp_nonneg _
    filter_upwards [ClockRestrictedBridge.trial_sound (Z := Z) hj a b h.1 h.2.1
      (sub_le_self _ he) (le_add_of_nonneg_right he) h.2.2.1 h.2.2.2] with ω hω
    exact fun _ _ _ _ => hω
  · exact Filter.Eventually.of_forall fun _ ha hb hc hd => (h ⟨ha,hb,hc,hd⟩).elim

theorem witness_sound (Z j r : ℕ) (h3 : 3 ≤ j) (hj : start ≤ j+1) :
    ∀ᵐ ω ∂law Certificates.positiveRate, ∀ (C : Children j) (a b : Fin (B (j+1)))
      (P : @PairWitness j r C a b (actualSafe Z j r ω)),
      ∀ i l : Fin (Timeline.count (j+1)),
      let K := ClockRestrictedBridge.witnessCuts h3 P
      ClockRestrictedBridge.Trial (Z := Z) hj (K.a i) (K.b l)
        (K.s i) K.u K.o K.v (K.t l) ω →
        ClockBaseBlocks.hubRel Z ω (K.a i) (K.b l) := by
  filter_upwards [canonical_sound Z j h3 hj] with ω hω
  intro C a b P i l K htrial
  have hS : K.s i = enter j (K.a i) h3 := by
    change frontEnd P.cuts i = enter j (P.front i) h3
    simp only [frontEnd,enter,P.anchors_eq i |>.1,P.width h3]
  have hT : K.t l = leave j (K.b l) h3 := by
    change backStart P.cuts l = leave j (P.back l) h3
    simp only [backStart,leave,P.anchors_eq l |>.2,P.width h3]
  let o : ℕ := St j r a + L j
  have hO : K.o = o := P.center
  have hU : K.u = (o:ℝ) - buffer j := by
    change P.cuts.center - (P.cuts.buffer:ℝ) = _
    rw [P.center,P.buffer]
    rfl
  have hV : K.v = (o:ℝ) + buffer j := by
    change P.cuts.center + (P.cuts.buffer:ℝ) = _
    rw [P.center,P.buffer]
    rfl
  rw [hS,hT,hU,hO,hV] at htrial
  exact hω (K.a i) (K.b l) o
    (hS ▸ K.leftGateBefore i) (hS ▸ hU ▸ K.leftMiddle i)
    (hV ▸ hT ▸ K.rightMiddle l) (hT ▸ K.rightGateAfter l)
    (selected_clear C ω P i).1 (selected_clear C ω P l).2
    htrial

theorem rawBridgeRoster_sound_ae (Z j r : ℕ) :
    ∀ᵐ ω ∂law Certificates.positiveRate, ∀ C x y,
      (x,y) ∈ ClockRestrictedBridge.bridgeRoster Z j r C ω →
      ClockBaseBlocks.hubRel Z ω x y := by
  by_cases h : 3 ≤ j ∧ start ≤ j+1
  · filter_upwards [witness_sound Z j r h.1 h.2] with ω hω
    intro C x y he
    unfold ClockRestrictedBridge.bridgeRoster at he
    rw [dif_pos h] at he
    obtain ⟨⟨a,b⟩,_,hp⟩ := Finset.mem_biUnion.mp he
    unfold ClockRestrictedBridge.pairRoster at hp
    split at hp
    · simp at hp
    · rename_i P _
      obtain ⟨i,l,hi,hl,htrial⟩ :=
        (ClockRestrictedBridge.roster_mem_iff (Z := Z) h.2 _ ω).mp hp
      exact hi ▸ hl ▸ hω C a b P i l htrial
  · exact Filter.Eventually.of_forall fun ω C x y he => by
      simp [ClockRestrictedBridge.bridgeRoster,h] at he

theorem bridgeRoster_sound_ae (Z j r : ℕ) :
    ∀ᵐ ω ∂law Certificates.positiveRate, ∀ C x y,
      (x,y) ∈ ClockLocalizedRoster.bridgeRoster Z j r C ω →
      ClockBaseBlocks.hubRel Z ω x y := by
  filter_upwards [ClockLocalizedRoster.bridgeRoster_ae Z j r,rawBridgeRoster_sound_ae Z j r]
    with ω he hs
  intro C x y h
  exact hs C x y (he C ▸ h)

theorem bridgeRoster_sound_all (Z : ℕ) :
    ∀ᵐ ω ∂law Certificates.positiveRate, ∀ j r C x y,
      (x,y) ∈ ClockLocalizedRoster.bridgeRoster Z j r C ω →
      ClockBaseBlocks.hubRel Z ω x y :=
  ae_all_iff.2 fun j => ae_all_iff.2 fun r => bridgeRoster_sound_ae Z j r

theorem bridgeRoster_regularLocal (Z : ℕ) :
    ClockAESurvival.RegularLocal (ClockLocalizedRoster.bridgeRoster Z) := by
  intro j r C ω ω' _ _ h
  by_cases hp : 3 ≤ j ∧ start ≤ j+1
  · apply ClockLocalizedRoster.bridgeRoster_local Z j r hp.1 hp.2 C
    intro a x hx
    exact h a x hx.2
  · simp only [ClockLocalizedRoster.bridgeRoster,dif_neg hp]

/-- The numerical bad-link estimate is the only remaining hypothesis
at this assembly boundary. -/
theorem strict_gap_of_localized_bound
    (he : ∀ (δ : ℝ≥0) (Z : ℕ), 0 < δ → (δ:ℝ) < 1/2 → 0 < Z →
      ∀ d r i, law Certificates.positiveRate
        (HierarchyUniform.bridgeBad
          (ClockSurvivalAssembly.data Z δ (ClockLocalizedRoster.bridgeRoster Z))
          (ClockConcreteSafety.childUnsafe Z) ConcreteBaseChoice.bottomLevel d r i) ≤
        ENNReal.ofReal (Real.exp (-(Count.level (ConcreteBaseChoice.bottomLevel+d+1):ℝ)/5))) :
    ∃ Z, ConnectedG (Concrete.original Z) ∧ ConnectedG (Concrete.augmented Z) ∧
      (∃ D, Arms.Bounded (Concrete.original Z) D) ∧
      (∃ D, Arms.Bounded (Concrete.augmented Z) D) ∧
      Concrete.original Z < Concrete.augmented Z ∧
      ClockEscapeApprox.hubGlobalThreshold (Concrete.augmented Z) ≤ ENNReal.ofReal (Real.exp (-20)) ∧
      ENNReal.ofReal (Real.exp (-20)) < ENNReal.ofReal (1.02 * Real.exp (-20)) ∧
      ENNReal.ofReal (1.02 * Real.exp (-20)) ≤
        ClockEscapeApprox.hubGlobalThreshold (Concrete.original Z) := by
  apply ClockAESurvival.gap_ae_sound
  intro δ Z hδ hd hZ
  refine ⟨ClockLocalizedRoster.bridgeRoster Z,ClockLocalizedRoster.bridgeRoster_observable Z,
    bridgeRoster_regularLocal Z,?_,he δ Z hδ hd hZ⟩
  filter_upwards [bridgeRoster_sound_all Z] with ω hω
  intro d r x y _ h
  exact hω _ _ _ _ _ h

end
end PS.ClockRosterSound
