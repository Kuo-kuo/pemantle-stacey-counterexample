import PS.ClockParentPrimitive
import PS.ClockCounterexampleStatement
import PS.ClockParentSupport

namespace PS.ClockMainAssembly
open Set MeasureTheory
open ClockSpace ClockParentExperiment ClockParentSupport ClockTranscriptLift
open ClockCounterexampleStatement ClockLocalizedLink
open Recurrence ConcreteBaseChoice ExpanderThreshold
open scoped Classical NNReal ENNReal
noncomputable section

abbrev levelWitness (d : ℕ) : start ≤ bottomLevel+d+1 :=
  hQ (bottomLevel+d) _ (mem_Q (Nat.le_add_right _ _) le_rfl)

abbrev heightWitness (d : ℕ) : 3 ≤ bottomLevel+d :=
  bottom_three.trans (Nat.le_add_right _ _)

abbrev capacitance (Z d : ℕ) :=
  ClockHighTable.cap (Z := Z) (levelWitness d)

abbrev Schedule (d r : ℕ) (a : Fin (B (bottomLevel+d+1))) (x : Code (bottomLevel+d) r) :=
  Σ R : ClockLinkRequest.Request (children x) a,
    @ClockAdaptiveCuts.PairWitness (bottomLevel+d) r (children x) a R.b (safe x)

theorem numeric {Z : ℕ} {δ : ℝ≥0} (hδ : (δ:ℝ) < 1/2) (d r : ℕ)
    (a : Fin (B (bottomLevel+d+1)))
    (tables : ∀ x, Schedule d r a x →
      ClockLinkTransfer.Table (levelWitness d) (E Z δ (bottomLevel+d) r)
        (Z := Z) (S := lowSet Z δ (bottomLevel+d) r) (c := capacitance Z d))
    (fits : ∀ x W, Timeline.fits (tables x W))
    (agree : ∀ᵐ ω ∂law Certificates.positiveRate, ∀ x W,
      @ClockLinkRequest.select (bottomLevel+d) r (children x) a (safe x) = some W →
      ClockBridgePathSound.Agreement (levelWitness d) (tables x W)
        (ClockRestrictedBridge.witnessCuts (heightWitness d) W.2) ω
        (sample Z δ (bottomLevel+d) r ω)) :
    law Certificates.positiveRate
      (HierarchyUniform.bridgeBad (Dlocal Z δ) (ClockConcreteSafety.childUnsafe Z)
        bottomLevel d r a) ≤ ENNReal.ofReal (Real.exp (-(Count.level (bottomLevel+d+1):ℝ)/5)) := by
  refine local_bad_bound d r (heightWitness d) (levelWitness d) a (E Z δ (bottomLevel+d) r) ?_
    (ClockParentPrimitive.reader Z δ d r) (ClockParentPrimitive.reader_reads Z δ d r)
    (ClockParentPrimitive.reader_exact Z δ d r hδ) tables fits agree
  exact ClockActualReservoir.capacityNN_real _ _

theorem conull_tables {Z : ℕ} {δ : ℝ≥0} {d r : ℕ} {a : Fin (B (bottomLevel+d+1))}
    (tables : ∀ x, Schedule d r a x →
      ClockLinkTransfer.Table (levelWitness d) (E Z δ (bottomLevel+d) r)
        (Z := Z) (S := lowSet Z δ (bottomLevel+d) r) (c := capacitance Z d))
    (agree : ∀ x W, @ClockLinkRequest.select (bottomLevel+d) r (children x) a (safe x) = some W →
      ∀ᵐ ω ∂law Certificates.positiveRate,
        ClockBridgePathSound.Agreement (levelWitness d) (tables x W)
          (ClockRestrictedBridge.witnessCuts (heightWitness d) W.2) ω
          (sample Z δ (bottomLevel+d) r ω)) :
    ∀ᵐ ω ∂law Certificates.positiveRate, ∀ x W,
      @ClockLinkRequest.select (bottomLevel+d) r (children x) a (safe x) = some W →
      ClockBridgePathSound.Agreement (levelWitness d) (tables x W)
        (ClockRestrictedBridge.witnessCuts (heightWitness d) W.2) ω
        (sample Z δ (bottomLevel+d) r ω) := by
  have he : ∀ x : Code (bottomLevel+d) r,
      ∀ᵐ ω ∂law Certificates.positiveRate, ∀ W,
        @ClockLinkRequest.select (bottomLevel+d) r (children x) a (safe x) = some W →
        ClockBridgePathSound.Agreement (levelWitness d) (tables x W)
          (ClockRestrictedBridge.witnessCuts (heightWitness d) W.2) ω
          (sample Z δ (bottomLevel+d) r ω) := by
    intro x
    cases e : @ClockLinkRequest.select (bottomLevel+d) r (children x) a (safe x) with
    | none => exact Filter.Eventually.of_forall (fun _ _ h => by simp_all)
    | some W =>
      filter_upwards [agree x W e] with _ h
      intro T hT
      have : W = T := Option.some.inj hT
      subst T
      exact h
  exact ae_all_iff.2 he

end
end PS.ClockMainAssembly
