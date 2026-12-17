import PS.ClockLocalizedRoster
import PS.ClockTranscriptLift
import PS.ClockAESurvival

namespace PS.ClockLocalizedLink
open Set MeasureTheory
open ClockSpace Recurrence Hierarchy HierarchyUniform ConcreteBaseChoice ExpanderThreshold
open ClockConcreteReservoir ClockSurvivalAssembly ClockLinkRequest ClockAdaptiveCuts
  ClockTranscriptLift ClockLinkTransfer
open scoped Classical ENNReal NNReal
noncomputable section

abbrev Dlocal (Z : ℕ) (δ : ℝ≥0) :=
  data Z δ (ClockLocalizedRoster.bridgeRoster Z)

def transcript (Z : ℕ) (δ : ℝ≥0) (d r : ℕ) (ω : Sample) : Code (bottomLevel+d) r :=
  encode (bottomLevel+d) r (childRuns (Dlocal Z δ) bottomLevel d r ω)
    (actualSafe Z (bottomLevel+d) r ω)

theorem transcript_children (Z : ℕ) (δ : ℝ≥0) (d r : ℕ) (ω : Sample) :
    children (transcript Z δ d r ω) = childRuns (Dlocal Z δ) bottomLevel d r ω :=
  children_roundtrip _ _ (fun i => run_subset (Dlocal Z δ) bottomLevel d _ ω)

theorem transcript_safety (Z : ℕ) (δ : ℝ≥0) (d r : ℕ) (ω : Sample) :
    safe (transcript Z δ d r ω) = actualSafe Z (bottomLevel+d) r ω :=
  actualSafe_code ω _

theorem local_bad_bound {I : Type} [Fintype I] {D : I → Type} [∀ i, Fintype (D i)]
    {Z : ℕ} {δ : ℝ≥0} (d r : ℕ)
    (h3 : 3 ≤ (bottomLevel+d)) (hj : start ≤ (bottomLevel+d)+1) (a : Fin (B ((bottomLevel+d)+1)))
    (E : ClockPhysicalSlot.Experiment D Certificates.positiveRate) {S : Set I} {c : ℝ≥0}
    (hc : (c:ℝ) = Jump.capacity (Reservoir ((bottomLevel+d)+1)) Scale.lam)
    (Y : Fresh.World D → Code (bottomLevel+d) r) (hY : Fresh.Reads S Y)
    (hYactual : ∀ᵐ ω ∂law Certificates.positiveRate, Y (E.sample ω) = transcript Z δ d r ω)
    (t : ∀ x : Code (bottomLevel+d) r,
      (Σ R : Request (children x) a, @PairWitness (bottomLevel+d) r (children x) a R.b (safe x)) →
      Table (Z := Z) hj E (S := S) (c := c))
    (hf : ∀ x W, Timeline.fits (t x W))
    (hAgree : ∀ᵐ ω ∂law Certificates.positiveRate,
      ∀ x W, @ClockLinkRequest.select (bottomLevel+d) r (children x) a (safe x) = some W →
      ClockBridgePathSound.Agreement hj (t x W) (ClockRestrictedBridge.witnessCuts h3 W.2)
        ω (E.sample ω)) :
    law Certificates.positiveRate
      (bridgeBad (Dlocal Z δ) (ClockConcreteSafety.childUnsafe Z) bottomLevel d r a) ≤
      ENNReal.ofReal (Real.exp (-(Count.level ((bottomLevel+d)+1):ℝ)/5)) := by
  refine bridge_bound h3 hj E a children safe bottomLevel_ge (by omega) hc hY t hf _ ?_ hAgree
  filter_upwards [hYactual,ClockLocalizedRoster.bridgeRoster_ae Z (bottomLevel+d) r]
    with ω hYω hbridge
  rintro ⟨hSafe,hBad⟩
  dsimp only
  rw [hYω,transcript_children,transcript_safety]
  refine ⟨rfl,fun i => run_subset (Dlocal Z δ) bottomLevel d _ ω,?_,hSafe,?_⟩
  · intro i hi
    exact run_count (Dlocal Z δ) bottomLevel d _ ω hi
  · unfold Dlocal data at hBad
    change BadLink (childRuns (Dlocal Z δ) bottomLevel d r ω)
      (ClockLocalizedRoster.bridgeRoster Z (bottomLevel+d) r
        (childRuns (Dlocal Z δ) bottomLevel d r ω) ω) a at hBad
    rwa [hbridge] at hBad

end
end PS.ClockLocalizedLink
