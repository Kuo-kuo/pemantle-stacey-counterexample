import PS.ClockMainAssembly
import PS.ClockParentTable

/-! Unconditional one-edge counterexample on the genuine Harris clock law. -/
namespace PS.ClockCounterexample
open Set MeasureTheory
open ClockSpace ClockMainAssembly ClockCounterexampleStatement ClockTranscriptLift
open ClockParentExperiment ClockParentSupport ClockLocalizedLink
open Recurrence ConcreteBaseChoice
open scoped Classical NNReal ENNReal
noncomputable section

variable {Z : ℕ} {δ : ℝ≥0}

theorem numeric_localized (hδ : (δ:ℝ) < 1/2) (d r : ℕ)
    (a : Fin (B (bottomLevel+d+1))) :
    law Certificates.positiveRate
      (HierarchyUniform.bridgeBad (Dlocal Z δ) (ClockConcreteSafety.childUnsafe Z)
        bottomLevel d r a) ≤ ENNReal.ofReal (Real.exp (-(Count.level (bottomLevel+d+1):ℝ)/5)) := by
  let j := bottomLevel+d
  have hJ : J ≤ j := Nat.le_add_right _ _
  have hb := ClockHierarchyGrid.contained_refl (j+1) r
  let T (x : Code j r) (W : Schedule d r a x) :=
    ClockParentTable.table (Z := Z) (δ := δ) (j := j) (r := r)
      W.2 hJ le_rfl hb (fun _ h => (safe_interior x h).1) (fun _ h => (safe_interior x h).2)
  have hFits (x : Code j r) (W : Schedule d r a x) : Timeline.fits (T x W) :=
    ClockParentTable.table_fits (Z := Z) (δ := δ) (j := j) (r := r)
      W.2 hJ le_rfl hb (fun _ h => (safe_interior x h).1) (fun _ h => (safe_interior x h).2)
  refine numeric hδ d r a T hFits (conull_tables T ?_)
  intro x W _
  exact ClockParentTable.table_agreement (Z := Z) (δ := δ) (j := j) (r := r)
    W.2 hJ le_rfl hb (fun _ h => (safe_interior x h).1) (fun _ h => (safe_interior x h).2)

theorem pemantle_stacey_conjecture_5_3_counterexample :
    Counterexample := by
  apply of_localized_bound
  intro δ Z _ hδ _ d r a
  exact numeric_localized (Z := Z) hδ d r a

theorem pemantle_stacey_conjecture_5_3_counterexample_finite_seed :
    CounterexampleFor ClockSeedTransport.finiteSeedThreshold :=
  finite_seed_of_hub pemantle_stacey_conjecture_5_3_counterexample

end
end PS.ClockCounterexample
