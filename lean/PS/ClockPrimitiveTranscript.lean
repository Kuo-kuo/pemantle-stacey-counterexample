import PS.ClockRecursiveLowRead
import PS.ClockTranscriptLift

/-! Reify the actual recursive child roster and current safety set as
a finite, support-reading transcript. Inputs are only agreement of the
finite primitive queries, not equality of actual mark times. -/
namespace PS.ClockPrimitiveTranscript
open Set MeasureTheory ClockSpace ClockLocalizedRoster ClockRecursiveLowRead
open ClockSurvivalAssembly ClockTranscriptLift ConcreteBaseChoice Recurrence Hierarchy
open scoped Classical NNReal
noncomputable section

def transcript (Z : ℕ) (δ : ℝ≥0) (d r : ℕ) (ω : Sample) : Code (bottomLevel+d) r :=
  encode (bottomLevel+d) r
    (childRuns (data Z δ (bridgeRoster Z)) bottomLevel d r ω)
    (ClockAdaptiveCuts.actualSafe Z (bottomLevel+d) r ω)

theorem children_actual (Z : ℕ) (δ : ℝ≥0) (d r : ℕ) (ω : Sample) :
    children (transcript Z δ d r ω) =
      childRuns (data Z δ (bridgeRoster Z)) bottomLevel d r ω := by
  apply children_roundtrip
  intro i
  exact run_subset (data Z δ (bridgeRoster Z)) bottomLevel d _ ω

theorem safety_actual (Z : ℕ) (δ : ℝ≥0) (d r : ℕ) (ω : Sample) :
    safe (transcript Z δ d r ω) = ClockAdaptiveCuts.actualSafe Z (bottomLevel+d) r ω :=
  actualSafe_code _ _

theorem transcript_primitive_agree {Z : ℕ} {δ : ℝ≥0} {d r : ℕ} {ω ω' : Sample}
    (h : PrimitiveAgreement Z δ (bottomLevel+d+1) r (bottomLevel+d) ω ω')
    (hs : ClockAdaptiveCuts.actualSafe Z (bottomLevel+d) r ω =
      ClockAdaptiveCuts.actualSafe Z (bottomLevel+d) r ω') :
    transcript Z δ d r ω = transcript Z δ d r ω' := by
  unfold transcript
  rw [childRuns_primitive_agree h, hs]

variable {I : Type} {D : I → Type}

/-- Every coordinate world receives a total low-code selector. Unrealized
low fibers get the fixed default code; realized fibers decode exactly. -/
def reader (Z : ℕ) (δ : ℝ≥0) (d r : ℕ) (S : Set I) (Q : Set Sample)
    (world : Sample → Fresh.World D) : Fresh.World D → Code (bottomLevel+d) r :=
  selectRead S Q world (transcript Z δ d r)

theorem reader_reads (Z : ℕ) (δ : ℝ≥0) (d r : ℕ) (S : Set I) (Q : Set Sample)
    (world : Sample → Fresh.World D) :
    Fresh.Reads S (reader Z δ d r S Q world) :=
  selectRead_reads _ _ _ _

theorem reader_actual (Z : ℕ) (δ : ℝ≥0) (d r : ℕ) (S : Set I) (Q : Set Sample)
    (world : Sample → Fresh.World D)
    (hQ : ∀ᵐ ω ∂law Certificates.positiveRate, ω ∈ Q)
    (h : ∀ ω ∈ Q, ∀ ω' ∈ Q, (∀ i ∈ S, world ω i = world ω' i) →
      PrimitiveAgreement Z δ (bottomLevel+d+1) r (bottomLevel+d) ω ω' ∧
        ClockAdaptiveCuts.actualSafe Z (bottomLevel+d) r ω =
          ClockAdaptiveCuts.actualSafe Z (bottomLevel+d) r ω') :
    ∀ᵐ ω ∂law Certificates.positiveRate,
      children (reader Z δ d r S Q world (world ω)) =
        childRuns (data Z δ (bridgeRoster Z)) bottomLevel d r ω ∧
      safe (reader Z δ d r S Q world (world ω)) =
        ClockAdaptiveCuts.actualSafe Z (bottomLevel+d) r ω := by
  have he := selectRead_ae S Q world (transcript Z δ d r) hQ (fun ω ho ω' ho' he =>
    let H := h ω ho ω' ho' he
    transcript_primitive_agree H.1 H.2)
  filter_upwards [he] with ω hω
  change reader Z δ d r S Q world (world ω) = transcript Z δ d r ω at hω
  rw [hω]
  exact ⟨children_actual Z δ d r ω,safety_actual Z δ d r ω⟩

end
end PS.ClockPrimitiveTranscript
