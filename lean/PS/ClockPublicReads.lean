import PS.ClockAdaptiveCuts

/-! The deterministic roster of safe anchors is a finite read of public
recovery data in the actual parent block. -/
namespace PS.ClockPublicReads
open MeasureTheory Set Finset ClockSpace Recurrence Hierarchy
open ClockAdaptiveCuts ClockConcreteSafety ConcreteBridgePaths InfinitePath
open scoped Classical
noncomputable section

def fromBits (j r : ℕ) (b : Fin (L (j+1)) → Bool) : Finset ℕ :=
  (Hierarchy.interval (j+1) r).filter
    (fun k => r * L (j+1) < k ∧ k ∉ HierarchyHazard.unsafeAnchors (r * L (j+1)) b)

theorem clean_iff_safe_bit (Z : ℕ) {j l a k : ℕ} (ω : Sample)
    (hk : a < k) (hK : k < a+l) :
    Clean Z j ω k ↔ k ∉ HierarchyHazard.unsafeAnchors a (unsafeBit Z j l a ω) := by
  constructor
  · intro hc hu
    unfold HierarchyHazard.unsafeAnchors at hu
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hu
    have ht := (Finset.mem_filter.mp hi).2
    have hi0 : i.val ≠ 0 := by omega
    have hclear (v : Fin (j+2)) :
        Clear (InfiniteMeasurable.marks enumeration ω) (shortRoute Z j v)
          (lower j a i) (upper j a i) := by
      rcases short_safe_vertex (Z := Z) v.isLt with hx|⟨n,hn,hx⟩
      · simpa [hx,lower,upper,padding,hi0,anchor,he] using hc.1
      · simpa [hx,lower,upper,padding,hi0,anchor,he] using hc.2 n hn
    have hf := (safe_iff Z j l a ω i).mpr hclear
    rw [ht] at hf
    contradiction
  · exact safety_at Z j l a ω hk hK

theorem actualSafe_fromBits (Z j r : ℕ) (ω : Sample) :
    actualSafe Z j r ω =
      fromBits j r (unsafeBit Z (j+1) (L (j+1)) (r * L (j+1)) ω) := by
  ext k
  simp only [actualSafe,fromBits,Finset.mem_filter]
  by_cases hm : k ∈ Hierarchy.interval (j+1) r
  · simp only [hm,true_and]
    by_cases hk : r * L (j+1) < k
    · have hK := (Finset.mem_Ico.mp hm).2
      rw [Nat.add_mul,Nat.one_mul] at hK
      simp only [hk,true_and]
      exact clean_iff_safe_bit Z ω hk hK
    · simp [hk]
  · simp [hm]

theorem actualSafe_public_local (Z j r : ℕ) (h3 : 3 ≤ j+1) {ω ω' : Sample}
    (he : ∀ i : Fin (j+3), ∀ t ∈ Ioc ((r * L (j+1):ℕ):ℝ) (((r+1)*L (j+1):ℕ):ℝ),
      (t ∈ (InfiniteMeasurable.marks enumeration ω).recover (shortRoute Z (j+1) i) ↔
        t ∈ (InfiniteMeasurable.marks enumeration ω').recover (shortRoute Z (j+1) i))) :
    actualSafe Z j r ω = actualSafe Z j r ω' := by
  simp only [actualSafe_fromBits]
  congr 1
  apply local_observation Z h3
  intro i t ht
  exact he i t (by simpa only [Nat.add_mul,Nat.one_mul] using ht)

theorem actualSafe_upstream_local (Z j r : ℕ) (h3 : 3 ≤ j+1) {ω ω' : Sample}
    (he : ∀ x : ℕ, (x = 0 ∨ ∃ i ≤ j+1, x = Arms.rail (Concrete.originalPlan Z) i) →
      ∀ t ∈ Ioc ((r * L (j+1):ℕ):ℝ) (((r+1)*L (j+1):ℕ):ℝ),
      (t ∈ (InfiniteMeasurable.marks enumeration ω).recover x ↔
        t ∈ (InfiniteMeasurable.marks enumeration ω').recover x)) :
    actualSafe Z j r ω = actualSafe Z j r ω' := by
  apply actualSafe_public_local Z j r h3
  intro i t ht
  exact he _ (short_safe_vertex i.isLt) t ht

theorem actualSafe_observable (Z j r : ℕ)
    (hj : ExpanderThreshold.start ≤ j+1) (h3 : 3 ≤ j+1) :
    Hierarchy.Observable (actualSafe Z j r) := by
  have h : Hierarchy.Observable (unsafeBit Z (j+1) (L (j+1)) (r * L (j+1))) :=
    fun b => unsafe_measurable Z hj h3 _ (measurableSet_singleton b)
  have hh := observed_map h (fromBits j r)
  have he : actualSafe Z j r =
      fromBits j r ∘ unsafeBit Z (j+1) (L (j+1)) (r * L (j+1)) := by
    funext ω
    exact actualSafe_fromBits Z j r ω
  rwa [he]

theorem actualSafe_range_finite (Z j r : ℕ) :
    (Set.range (actualSafe Z j r)).Finite := by
  refine (Set.finite_range (fromBits j r)).subset ?_
  rintro _ ⟨ω,rfl⟩
  exact ⟨_, (actualSafe_fromBits Z j r ω).symm⟩

/-- Once child rosters are fixed, forget the proof fields of the selected
witness. The resulting cut schedule is itself a finite public read. -/
def selectedCuts {j r : ℕ} (C : Children j) (a b : Fin (B (j+1))) (safe : Finset ℕ) :
    Option (ClockBridgeSchedule.Cuts (Timeline.count (j+1))) :=
  (@select j r C a b safe).map PairWitness.cuts

theorem actual_selectedCuts_observable (Z : ℕ) {j r : ℕ}
    (hj : ExpanderThreshold.start ≤ j+1) (h3 : 3 ≤ j+1)
    (C : Children j) (a b : Fin (B (j+1))) :
    Hierarchy.Observable (fun ω => @selectedCuts j r C a b (actualSafe Z j r ω)) :=
  observed_map (actualSafe_observable Z j r hj h3) (@selectedCuts j r C a b)

theorem actual_selectedCuts_range_finite (Z : ℕ) {j r : ℕ}
    (C : Children j) (a b : Fin (B (j+1))) :
    (Set.range (fun ω => @selectedCuts j r C a b (actualSafe Z j r ω))).Finite := by
  change (Set.range (@selectedCuts j r C a b ∘ actualSafe Z j r)).Finite
  simpa only [Set.range_comp] using
    (actualSafe_range_finite Z j r).image (@selectedCuts j r C a b)

theorem actual_selectedCuts_public_local (Z : ℕ) {j r : ℕ} (h3 : 3 ≤ j+1)
    (C : Children j) (a b : Fin (B (j+1))) {ω ω' : Sample}
    (he : ∀ i : Fin (j+3), ∀ t ∈ Ioc ((r * L (j+1):ℕ):ℝ) (((r+1)*L (j+1):ℕ):ℝ),
      (t ∈ (InfiniteMeasurable.marks enumeration ω).recover (shortRoute Z (j+1) i) ↔
        t ∈ (InfiniteMeasurable.marks enumeration ω').recover (shortRoute Z (j+1) i))) :
    @selectedCuts j r C a b (actualSafe Z j r ω) =
      @selectedCuts j r C a b (actualSafe Z j r ω') :=
  congrArg (@selectedCuts j r C a b) (actualSafe_public_local Z j r h3 he)

end
end PS.ClockPublicReads
