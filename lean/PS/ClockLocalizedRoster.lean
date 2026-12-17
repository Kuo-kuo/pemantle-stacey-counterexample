import PS.ClockRestrictedObservable
import PS.ClockLaneLocal
import PS.ClockCandidateGrid
import PS.ClockPublicReads

/-! The recursive roster tests fixed physical lanes and folds only
local reservoir words. Locality applies to arbitrary samples, while
agreement with the original roster holds on a single conull event. -/
namespace PS.ClockLocalizedRoster
open Set MeasureTheory ClockSpace ClockBridgePathSound ClockReservoirLocal
open ClockAdaptiveCuts ClockRestrictedMeet ClockRestrictedObservable
open ExpanderThreshold Recurrence Hierarchy
open scoped Classical
noncomputable section

def Trial {Z j : ℕ} (hj : start ≤ j) (a b : ℕ) (s u o v t : ℝ)
    (ω : Sample) : Prop :=
  ω ∈ ClockConcreteLane.forwardGate Z j a hj ∧
  ω ∈ ClockBackwardLane.backwardGate Z j b hj ∧
  ClockRestrictedMeet.Meets (Z := Z) hj a b s u o v t ω

def roster {Z j : ℕ} (hj : start ≤ j) {m : ℕ}
    (K : Cuts (j := j) m) (ω : Sample) : Finset (ℕ × ℕ) :=
  ((Finset.univ : Finset (Fin m × Fin m)).filter
    (fun q => Trial (Z := Z) hj (K.a q.1) (K.b q.2)
      (K.s q.1) K.u K.o K.v (K.t q.2) ω)).image (fun q => (K.a q.1,K.b q.2))

def pairRoster (Z : ℕ) {j r : ℕ} (h3 : 3 ≤ j) (hj : start ≤ j+1)
    (C : Children j) (a b : Fin (B (j+1))) (safe : Finset ℕ) (ω : Sample) : Finset (ℕ × ℕ) :=
  match @select j r C a b safe with
  | none => ∅
  | some W => roster (Z := Z) hj (ClockRestrictedBridge.witnessCuts h3 W) ω

def bridgeRoster (Z : ℕ) (j r : ℕ) (C : Children j) (ω : Sample) : Finset (ℕ × ℕ) :=
  if hj : 3 ≤ j ∧ start ≤ j+1 then
    ((Finset.univ : Finset (Fin (B (j+1)) × Fin (B (j+1)))).filter
      (fun q => q.1 < q.2)).biUnion
      (fun q => pairRoster Z (r := r) hj.1 hj.2 C q.1 q.2 (actualSafe Z j r ω) ω)
  else ∅

theorem roster_meeting_ae {Z j : ℕ} (hj : start ≤ j) :
    ∀ᵐ ω ∂law Certificates.positiveRate, ∀ (m : ℕ) (K : Cuts (j := j) m),
      roster (Z := Z) hj K ω = ClockRestrictedBridge.roster (Z := Z) hj K ω := by
  let G := ClockConcreteReservoir.reservoirGraph Z j hj
  let e := ClockConcreteReservoir.embed Z j hj
  filter_upwards [localMap_ae_all Certificates.positiveRate G e] with ω hω
  intro m K
  unfold roster ClockRestrictedBridge.roster
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold Trial ClockRestrictedBridge.Trial
  have hz : 0 ≤ laneExit j (K.a p.1) := by
    unfold laneExit
    exact add_nonneg (add_nonneg (Nat.cast_nonneg _) (Certificates.radius_nonneg _))
      (Nat.cast_nonneg _)
  have h₁ := hz.trans (K.leftGateBefore p.1)
  have h₂ := h₁.trans (K.leftMiddle p.1)
  have h₃ := h₂.trans K.firstHalf
  have h₄ := h₃.trans K.secondHalf
  have h₅ := h₄.trans (K.rightMiddle p.2)
  have hh (rev : Bool) (s t : ℝ) (hs : 0 ≤ s) :=
    hω rev s t hs
  have e₀ := hh false _ (K.s p.1) hz
  have e₁ := hh false _ K.u h₁
  have e₂ := hh false _ K.o h₂
  have e₃ := hh false _ K.v h₃
  have e₄ := hh false _ (K.t p.2) h₄
  have e₅ := hh true _ (laneEntry j (K.b p.2)) h₅
  change ClockRestrictedMeet.map (Z := Z) hj false _ _ ω = _ at e₀ e₁ e₂ e₃ e₄
  change ClockRestrictedMeet.map (Z := Z) hj true _ _ ω = _ at e₅
  simp only [Meets,left,right,e₀,e₁,e₂,e₃,e₄,e₅]
  rfl

theorem pairRoster_ae (Z j r : ℕ) (h3 : 3 ≤ j) (hj : start ≤ j+1) :
    ∀ᵐ ω ∂law Certificates.positiveRate, ∀ (C : Children j) (a b : Fin (B (j+1))),
      pairRoster Z (r := r) h3 hj C a b (actualSafe Z j r ω) ω =
        ClockRestrictedBridge.pairRoster Z (r := r) h3 hj C a b ω := by
  filter_upwards [roster_meeting_ae (Z := Z) hj] with ω hω
  intro C a b
  unfold pairRoster ClockRestrictedBridge.pairRoster
  cases he : @select j r C a b (actualSafe Z j r ω) with
  | none => rfl
  | some W => exact hω _ _

theorem bridgeRoster_ae (Z j r : ℕ) :
    ∀ᵐ ω ∂law Certificates.positiveRate, ∀ C,
      bridgeRoster Z j r C ω = ClockRestrictedBridge.bridgeRoster Z j r C ω := by
  by_cases hj : 3 ≤ j ∧ start ≤ j+1
  · filter_upwards [roster_meeting_ae (Z := Z) hj.2] with ω hω
    intro C
    unfold bridgeRoster ClockRestrictedBridge.bridgeRoster
    rw [dif_pos hj,dif_pos hj]
    congr 1
    funext q
    unfold pairRoster ClockRestrictedBridge.pairRoster
    cases he : @select j r C q.1 q.2 (actualSafe Z j r ω) with
    | none => rfl
    | some W => exact hω _ _
  · exact Filter.Eventually.of_forall (fun ω C => by
      simp only [bridgeRoster,ClockRestrictedBridge.bridgeRoster,dif_neg hj])

def timeWindow (j r : ℕ) : Set ℝ :=
  Ioc ((r*L j:ℕ):ℝ) (((r+1)*L j:ℕ):ℝ)

/-- Public recoveries and this layer's private bridge observations,
trimmed to the exact parent block time band. -/
def readScope (Z j r : ℕ) (hj : start ≤ j+1) : Set (Clock × ℝ) :=
  {p | (ClockFreshSupport.public Z p.1 ∨ p ∈ ClockFreshSupport.high Z (j+1) hj) ∧
    p.2 ∈ timeWindow (j+1) r}

theorem readScope_subset_low {Z j j' r : ℕ} (hj : start ≤ j+1) (h : j+1 < j') :
    readScope Z j r hj ⊆ ClockFreshSupport.low Z j' := by
  rintro p ⟨hp|hp,_⟩
  · exact Or.inl hp
  · exact Or.inr (Or.inr ⟨j+1,h,hj,hp⟩)

theorem safe_local (Z j r : ℕ) (h3 : 3 ≤ j) (hj : start ≤ j+1)
    {ω ω' : Sample} (h : AgreeOn (readScope Z j r hj) ω ω') :
    actualSafe Z j r ω = actualSafe Z j r ω' := by
  apply ClockPublicReads.actualSafe_upstream_local Z j r (by omega : 3 ≤ j+1)
  intro x hx t ht
  have hp : ClockFreshSupport.public Z (.inl x) := by
    rcases hx with he | ⟨i,_,he⟩
    · exact Or.inl (by rw [he])
    · exact Or.inr ⟨i,by rw [he]⟩
  exact h (.inl x) t ⟨Or.inl hp,ht⟩

theorem actualSafe_subset (Z j r : ℕ) (ω : Sample) :
    actualSafe Z j r ω ⊆ Hierarchy.interval (j+1) r :=
  Finset.filter_subset _ _

theorem roster_local {Z j r : ℕ} (h3 : 3 ≤ j) (hj : start ≤ j+1)
    {C : Children j} {a b : Fin (B (j+1))} {safe : Finset ℕ}
    (P : @PairWitness j r C a b safe) (hS : safe ⊆ Hierarchy.interval (j+1) r)
    (hi : ∀ x ∈ safe, r * L (j+1) < x)
    {ω ω' : Sample} (h : AgreeOn (readScope Z j r hj) ω ω') :
    roster (Z := Z) hj (ClockRestrictedBridge.witnessCuts h3 P) ω =
      roster (Z := Z) hj (ClockRestrictedBridge.witnessCuts h3 P) ω' := by
  let K := ClockRestrictedBridge.witnessCuts h3 P
  have hi' (i : Fin (Timeline.count (j+1))) :
      r * L (j+1) < P.front i ∧ r * L (j+1) < P.back i :=
    ⟨hi _ (P.front_mem i).2,hi _ (P.back_mem i).2⟩
  have fS (i : Fin (Timeline.count (j+1))) :
      ClockLaneLocal.anchorScope Z (K.a i) (j+1) hj false ⊆ readScope Z j r hj := by
    intro p hp
    refine ⟨Or.inr (ClockLaneLocal.anchorScope_subset_high Z _ _ hj false hp),?_⟩
    obtain ⟨u,_,ht⟩ := hp
    have hW := ClockCandidateGrid.within_lanes P h3 hj hS hi' i u
    exact ⟨hW.1.1.trans ht.1,ht.2.trans hW.2.1.2.le⟩
  have bS (i : Fin (Timeline.count (j+1))) :
      ClockLaneLocal.anchorScope Z (K.b i) (j+1) hj true ⊆ readScope Z j r hj := by
    intro p hp
    refine ⟨Or.inr (ClockLaneLocal.anchorScope_subset_high Z _ _ hj true hp),?_⟩
    obtain ⟨u,_,ht⟩ := hp
    have hW := ClockCandidateGrid.within_lanes P h3 hj hS hi' i u
    exact ⟨hW.2.2.1.1.trans ht.1,ht.2.trans hW.2.2.2.2.le⟩
  unfold roster
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Trial]
  have hM : scope (ClockActualReservoir.clockLabels (ClockConcreteReservoir.embed Z (j+1) hj))
      (laneExit (j+1) (K.a p.1)) (laneEntry (j+1) (K.b p.2)) ⊆ readScope Z j r hj := by
    intro x hx
    refine ⟨Or.inr (Or.inr (concrete_scope_subset Z hj _ _ hx)),?_⟩
    have h₁ := (ClockCandidateGrid.within_cuts P h3 hS hi' p.1).2.1.1
    have h₂ := (ClockCandidateGrid.within_cuts P h3 hS hi' p.2).2.2.2.2.2.2.2
    exact ⟨h₁.trans hx.2.1,hx.2.2.trans h₂.le⟩
  exact and_congr (ClockLaneLocal.forwardGate_congr Z _ _ hj (agree_mono (fS p.1) h))
    (and_congr (ClockLaneLocal.backwardGate_congr Z _ _ hj (agree_mono (bS p.2) h))
      (meets_congr (Z := Z) hj _ _ (K.leftGateBefore p.1) (K.leftMiddle p.1)
        K.firstHalf K.secondHalf (K.rightMiddle p.2) (K.rightGateAfter p.2) (agree_mono hM h)))

theorem bridgeRoster_local (Z j r : ℕ) (h3 : 3 ≤ j) (hj : start ≤ j+1)
    (C : Children j) {ω ω' : Sample}
    (h : AgreeOn (readScope Z j r hj) ω ω') :
    bridgeRoster Z j r C ω = bridgeRoster Z j r C ω' := by
  unfold bridgeRoster
  rw [dif_pos ⟨h3,hj⟩,dif_pos ⟨h3,hj⟩]
  congr 1
  funext q
  have he := safe_local Z j r h3 hj h
  rw [← he]
  unfold pairRoster
  split
  · rfl
  · apply roster_local h3 hj _ (actualSafe_subset Z j r ω) _ h
    intro x hx
    exact (Finset.mem_filter.mp hx).2.1

theorem roster_observable {Z j : ℕ} (hj : start ≤ j) {m : ℕ}
    (K : Cuts (j := j) m) : Observable (roster (Z := Z) hj K) := by
  have hg (q : Fin m × Fin m) :
      MeasurableSet {ω | Trial (Z := Z) hj (K.a q.1) (K.b q.2)
        (K.s q.1) K.u K.o K.v (K.t q.2) ω} := by
    exact (ClockConcreteLane.gate_measurable Z hj _ _).inter
      ((ClockBackwardLane.backwardGate_measurable Z hj _).inter (meets_measurable hj _ _ _ _ _ _ _))
  have ho := observed_filter_image (fun q : Fin m × Fin m => (K.a q.1,K.b q.2)) _ hg
  convert ho using 1
  funext ω
  ext p
  simp only [roster,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]

theorem bridgeRoster_observable (Z j r : ℕ) (C : Children j) :
    Observable (bridgeRoster Z j r C) := by
  by_cases hj : 3 ≤ j ∧ start ≤ j+1
  · have hO := ClockPublicReads.actualSafe_observable Z j r hj.2 (by omega : 3 ≤ j+1)
    have hP (q : Fin (B (j+1)) × Fin (B (j+1))) (safe : Finset ℕ) :
        Observable (pairRoster Z (r := r) hj.1 hj.2 C q.1 q.2 safe) := by
      unfold pairRoster
      split
      · exact observed_const ∅
      · exact roster_observable _ _
    have hQ q := observed_map (observed_adapt hO (hP q)) Prod.snd
    have hR := observed_map (observed_family hQ) (fun f =>
      ((Finset.univ : Finset (Fin (B (j+1)) × Fin (B (j+1)))).filter
        (fun q => q.1 < q.2)).biUnion f)
    convert hR using 1
    funext ω
    simp only [bridgeRoster,dif_pos hj,Function.comp_apply]
  · convert (observed_const (Ω := Sample) (∅ : Finset (ℕ × ℕ))) using 1
    funext ω
    simp only [bridgeRoster,dif_neg hj]

end
end PS.ClockLocalizedRoster
