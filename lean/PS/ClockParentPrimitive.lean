import PS.ClockPrimitiveTranscript
import PS.ClockLocalizedLink
import PS.ClockAtlasOccupancy
import PS.ClockAtlasOwnership
import PS.ClockHierarchyReservoir

/-! A common canonical atlas on the parent refinement realizes all
recursive primitive queries. Actual reservoir maps are read from
their unique owner packets, which are low exactly for older levels. -/
namespace PS.ClockParentPrimitive
open Set MeasureTheory ClockSpace ClockParentExperiment ClockAtlasOccupancy
open ClockPacketAtlas ClockAtlasScope ClockHierarchyGrid ClockHierarchyReservoir
open ClockRecursiveLowRead ClockConcreteReservoir ClockReservoirLocal
open ClockRestrictedMeet ClockBridgePathSound ClockAdaptiveCuts
open Recurrence Hierarchy TimelineGrid ConcreteBaseChoice
open scoped Classical NNReal
noncomputable section

variable (Z : ℕ) (δ : ℝ≥0) (j r : ℕ)

abbrev Own := {k // k ∈ Q j}
abbrev Grid := G Z δ j r

def Good (ω : Sample) : Prop :=
  (parentRoute Z δ j r).Realizes (sample Z δ j r ω) ω ∧
  (∀ g : Own (j := j), ClockHierarchyReservoir.Good Z g.val (hQ j _ g.property) (Grid Z δ j r) ω) ∧
  (∀ g : Own (j := j), ∀ rev s t, 0 ≤ s →
    ClockRestrictedMeet.map (Z := Z) (hQ j _ g.property) rev s t ω =
      ClockHierarchyReservoir.actual Z g.val (hQ j _ g.property) rev s t ω) ∧
  (∀ w : ReservoirAtom (Q j) (Grid Z δ j r),
    (sample Z δ j r ω (.inl (.inl w))).2 =
      (forwardMap Z w.1.val (hQ j _ w.1.property) (cellLeft w.2) (cellRight w.2) ω,
       backwardMap Z w.1.val (hQ j _ w.1.property) (cellLeft w.2) (cellRight w.2) ω))

theorem good_ae (rate : ℝ≥0) : ∀ᵐ ω ∂law rate, Good Z δ j r ω := by
  have p := parentRoute_realizes_ae Z δ j r rate
  have f := ae_all_iff.mpr (fun g : Own (j := j) =>
    ClockHierarchyReservoir.good_ae Z g.val (hQ j _ g.property) rate
      (fun _ => nonnegative Z δ j r))
  have m := ae_all_iff.mpr (fun g : Own (j := j) =>
    localMap_ae_all rate (reservoirGraph Z g.val (hQ j _ g.property))
      (embed Z g.val (hQ j _ g.property)))
  have o := ae_all_iff.mpr (fun w : ReservoirAtom (Q j) (Grid Z δ j r) =>
    ClockCanonicalAtlas.observe_owner_maps Z (hQ j) (ClockParentExperiment.requested Z j) w rate
      (fun _ => nonnegative Z δ j r))
  filter_upwards [p,f,m,o] with ω hp hf hm ho
  exact ⟨hp,hf,(fun g rev s t hs => by cases rev <;> exact hm g _ _ _ hs),ho⟩

abbrev Low := lowCoords Z (j+1) (support Z δ j r)

abbrev SameLow (ω ω' : Sample) :=
  ∀ i ∈ Low Z δ j r, sample Z δ j r ω i = sample Z δ j r ω' i

theorem older_owner_in_low (w : ReservoirAtom (Q j) (Grid Z δ j r)) (h : w.1.val < j+1) :
    (.inl (.inl w) : I Z δ j r) ∈ Low Z δ j r := by
  obtain ⟨p,hp,hL⟩ := ClockAtlasOwnership.older_owner_in_low
    (Z := Z) (hQ := hQ j) (K := ClockParentExperiment.requested Z j) w h
  obtain ⟨⟨a,ha⟩,ht⟩ := hp
  refine ⟨p,?_,hL⟩
  change p.1 ∈ Finset.univ.image (atlasLabels Z (hQ j) w) ∧
    p.2 ∈ Ioc (cellLeft w.2) (cellRight w.2)
  rw [← ha]
  exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),ht⟩

theorem cellMap_agree {ω ω' : Sample} (hω : Good Z δ j r ω) (hω' : Good Z δ j r ω')
    (he : SameLow Z δ j r ω ω') (g : Own (j := j)) (hg : g.val < j+1)
    (rev : Bool) (i : Cell (Grid Z δ j r)) (hi : i.val+1 < (Grid Z δ j r).card) :
    ClockActualGridPiece.cellMap Z g.val (hQ j _ g.property) rev i ω =
      ClockActualGridPiece.cellMap Z g.val (hQ j _ g.property) rev i ω' := by
  let w : ReservoirAtom (Q j) (Grid Z δ j r) := (g,⟨i,hi⟩)
  have h := congrArg Prod.snd (he (.inl (.inl w)) (older_owner_in_low Z δ j r w hg))
  rw [hω.2.2.2 w,hω'.2.2.2 w] at h
  cases rev
  · exact (if_pos hi).trans ((congrArg Prod.fst h).trans (if_pos hi).symm)
  · exact (if_pos hi).trans ((congrArg Prod.snd h).trans (if_pos hi).symm)

theorem map_agree {ω ω' : Sample} (hω : Good Z δ j r ω) (hω' : Good Z δ j r ω')
    (he : SameLow Z δ j r ω ω') (g : Own (j := j)) (hg : g.val < j+1)
    (rev : Bool) {s t : ℝ} (hs : s ∈ Grid Z δ j r) (ht : t ∈ Grid Z δ j r) (hst : s ≤ t) :
    ClockRestrictedMeet.map (Z := Z) (hQ j _ g.property) rev s t ω =
      ClockRestrictedMeet.map (Z := Z) (hQ j _ g.property) rev s t ω' := by
  rw [hω.2.2.1 g rev s t (nonnegative Z δ j r hs),
    hω'.2.2.1 g rev s t (nonnegative Z δ j r hs)]
  exact coarse_congr Z g.val (hQ j _ g.property) (hω.2.1 g) (hω'.2.1 g) hs ht hst
    (fun rev i hi => cellMap_agree Z δ j r hω hω' he g hg rev i (queried_cell_nonterminal hi)) rev

theorem base_agree {ω ω' : Sample} (hω : Good Z δ j r ω) (hω' : Good Z δ j r ω')
    (he : SameLow Z δ j r ω ω') (b : ℕ) (hb : Contained bottomLevel b (j+1) r)
    (hδ : (δ:ℝ) < 1/2) :
    ClockBaseBlocks.base Z δ b ω = ClockBaseBlocks.base Z δ b ω' := by
  apply (parentRoute Z δ j r).bottom_accepted_agree hω.1 hω'.1 he
    ((b*L bottomLevel:ℕ):ℝ) δ
  · exact ClockAtlasScope.requested_star Z _ _
  · exact baseCuts_endpoints (j:=j) (r:=r) bottom_three bottom_active _ Z δ hδ hb

theorem safety_agree {ω ω' : Sample} (hω : Good Z δ j r ω) (hω' : Good Z δ j r ω')
    (he : SameLow Z δ j r ω ω') {k b : ℕ} (hk : bottomLevel ≤ k) (hkj : k ≤ j)
    (hb : Contained (k+1) b (j+1) r) :
    actualSafe Z k b ω = actualSafe Z k b ω' := by
  apply (parentRoute Z δ j r).actualSafe_agree hω.1 hω'.1 he k b
  · intro v
    rcases ConcreteBridgePaths.short_safe_vertex (Z := Z) v.2.isLt with hh|⟨q,hq,hh⟩
    · simpa [ClockConcreteSafety.label,hh] using ClockAtlasScope.requested_hub Z (J+1) (j+1)
    · have hql : q ≤ j+1 := hq.trans (Nat.succ_le_succ hkj)
      simpa [ClockConcreteSafety.label,hh] using ClockAtlasScope.requested_rail Z (J+1) (j+1) hql
  · intro i
    exact parentSafetyCuts_endpoints (k := k+1) bottom_three bottom_active _
      (hk.trans (Nat.le_succ _)) (Nat.succ_le_succ hkj) hb i

set_option maxHeartbeats 1600000 in
theorem trial_agree {ω ω' : Sample} (hω : Good Z δ j r ω) (hω' : Good Z δ j r ω')
    (he : SameLow Z δ j r ω ω') {k b : ℕ} (hk : bottomLevel ≤ k) (hkj : k < j)
    (hb : Contained (k+1) b (j+1) r)
    (C : Children k) (a c : Fin (B (k+1)))
    (W : @PairWitness k b C a c (actualSafe Z k b ω))
    (h3 : 3 ≤ k) (ha : ExpanderThreshold.start ≤ k+1) :
    let K := ClockRestrictedBridge.witnessCuts h3 W
    ∀ i l : Fin (Timeline.count (k+1)),
      ClockLocalizedRoster.Trial (Z := Z) ha (K.a i) (K.b l) (K.s i) K.u K.o K.v (K.t l) ω ↔
        ClockLocalizedRoster.Trial (Z := Z) ha (K.a i) (K.b l) (K.s i) K.u K.o K.v (K.t l) ω' := by
  intro K i l
  have hsub : actualSafe Z k b ω ⊆ interval (k+1) b := Finset.filter_subset _ _
  have hinter : ∀ x ∈ actualSafe Z k b ω, b * L (k+1) < x :=
    fun x hx => (Finset.mem_filter.mp hx).2.1
  have hm : 0 < Timeline.count (k+1) := Nat.zero_lt_of_lt i.isLt
  have hd := witness_boundaries bottom_three bottom_active (baseCuts Z δ j r) (safetyCuts bottomLevel j r) W hk hkj.le hb hsub hinter hm
  have hsI := witness_slot bottom_three bottom_active (baseCuts Z δ j r) (safetyCuts bottomLevel j r) W hk hkj.le hb hsub hinter i
  have hsL := witness_slot bottom_three bottom_active (baseCuts Z δ j r) (safetyCuts bottomLevel j r) W hk hkj.le hb hsub hinter l
  have hlan (i' : Fin (Timeline.count (k+1))) (v : ClockConcreteLane.Chan (k+1)) :=
    witness_lanes bottom_three bottom_active (baseCuts Z δ j r) (safetyCuts bottomLevel j r) W hk hkj.le hb hsub hinter i' v
  have hfa : ω ∈ ClockConcreteLane.forwardGate Z (k+1) (K.a i) ha ↔
      ω' ∈ ClockConcreteLane.forwardGate Z (k+1) (K.a i) ha := by
    rw [← ClockLaneLocal.anchorGate_forward]
    exact (parentRoute Z δ j r).anchorGate_agree hω.1 hω'.1 he _ ha (Nat.succ_lt_succ hkj) false
      (ClockAtlasScope.requested_lane Z _ _ (Nat.succ_le_succ hk) (Nat.succ_le_succ hkj.le) false)
      (fun v => ⟨(hlan i v).1,(hlan i v).2.1⟩)
  have hba : ω ∈ ClockBackwardLane.backwardGate Z (k+1) (K.b l) ha ↔
      ω' ∈ ClockBackwardLane.backwardGate Z (k+1) (K.b l) ha := by
    rw [← ClockLaneLocal.anchorGate_backward]
    exact (parentRoute Z δ j r).anchorGate_agree hω.1 hω'.1 he _ ha (Nat.succ_lt_succ hkj) true
      (ClockAtlasScope.requested_lane Z _ _ (Nat.succ_le_succ hk) (Nat.succ_le_succ hkj.le) true)
      (fun v => ⟨(hlan l v).2.2.1,(hlan l v).2.2.2⟩)
  let g : Own (j := j) := ⟨k+1,mem_Q hk hkj.le⟩
  have eq (rev : Bool) {s t : ℝ} (hs : s ∈ Grid Z δ j r) (ht : t ∈ Grid Z δ j r) (hst : s ≤ t) :
      ClockRestrictedMeet.map (Z := Z) ha rev s t ω = ClockRestrictedMeet.map (Z := Z) ha rev s t ω' :=
    map_agree Z δ j r hω hω' he g (Nat.succ_lt_succ hkj) rev hs ht hst
  have hmeet : Meets (Z := Z) ha (K.a i) (K.b l) (K.s i) K.u K.o K.v (K.t l) ω ↔
      Meets (Z := Z) ha (K.a i) (K.b l) (K.s i) K.u K.o K.v (K.t l) ω' := by
    have f₁ := eq false hsI.2.2.1 hsI.2.1 (K.leftGateBefore i)
    have f₂ := eq false hsI.2.1 hd.first (K.leftMiddle i)
    have f₃ := eq false hd.first hd.center K.firstHalf
    have f₄ := eq false hd.center hd.last K.secondHalf
    have f₅ := eq false hd.last hsL.2.2.2.2.1 (K.rightMiddle l)
    have f₆ := eq true hsL.2.2.2.2.1 hsL.2.2.2.2.2 (K.rightGateAfter l)
    simp only [Meets,ClockRestrictedMeet.left,ClockRestrictedMeet.right,K,ClockRestrictedBridge.witnessCuts,ClockConcreteCuts.pathCuts,f₁,f₂,f₃,f₄,f₅,f₆]
  exact and_congr hfa (and_congr hba hmeet)

theorem primitive_agree (hδ : (δ:ℝ) < 1/2) {ω ω' : Sample}
    (hω : Good Z δ j r ω) (hω' : Good Z δ j r ω') (he : SameLow Z δ j r ω ω') :
    PrimitiveAgreement Z δ (j+1) r j ω ω' :=
  ⟨fun b hb => base_agree Z δ j r hω hω' he b hb hδ,
   fun _ hk hkj _ hb => safety_agree Z δ j r hω hω' he hk hkj.le hb,
   fun _ hk hkj _ hb => trial_agree Z δ j r hω hω' he hk hkj hb⟩

abbrev reader (Z : ℕ) (δ : ℝ≥0) (d r : ℕ) :=
  ClockPrimitiveTranscript.reader Z δ d r
    (Low Z δ (bottomLevel+d) r) {ω | Good Z δ (bottomLevel+d) r ω}
    (sample Z δ (bottomLevel+d) r)

theorem reader_reads (Z : ℕ) (δ : ℝ≥0) (d r : ℕ) :
    Fresh.Reads (Low Z δ (bottomLevel+d) r) (reader Z δ d r) :=
  ClockPrimitiveTranscript.reader_reads _ _ _ _ _ _ _

theorem reader_exact (Z : ℕ) (δ : ℝ≥0) (d r : ℕ) (hδ : (δ:ℝ) < 1/2) :
    ∀ᵐ ω ∂law Certificates.positiveRate,
      reader Z δ d r (sample Z δ (bottomLevel+d) r ω) =
        ClockLocalizedLink.transcript Z δ d r ω := by
  let j := bottomLevel+d
  apply ClockTranscriptLift.selectRead_ae _ _ _ _ (good_ae Z δ j r Certificates.positiveRate)
  intro ω hω ω' hω' he
  exact ClockPrimitiveTranscript.transcript_primitive_agree (primitive_agree Z δ j r hδ hω hω' he)
    (safety_agree Z δ j r hω hω' he (Nat.le_add_right _ _) le_rfl (contained_refl _ _))

end
end PS.ClockParentPrimitive
