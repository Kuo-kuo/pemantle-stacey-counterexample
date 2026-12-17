import PS.ClockRosterSound
import PS.ClockSeedTransport

/-! Explicit statement of the one-edge counterexample. The threshold is
the infimum of genuine Harris-process survival rates from the hub. -/
namespace PS.ClockCounterexampleStatement
open MeasureTheory Set
open Concrete ClockEscapeApprox
open scoped ENNReal NNReal
noncomputable section

def CounterexampleFor (threshold : Graph → ℝ≥0∞) : Prop :=
  ∃ (G H : Graph) (h o : ℕ),
    h = 0 ∧
    ConnectedG G ∧ ConnectedG H ∧
    (∃ D, Arms.Bounded G D) ∧ (∃ D, Arms.Bounded H D) ∧
    h ≠ o ∧ ¬ G.Adj h o ∧
    (∀ x y, H.Adj x y ↔ G.Adj x y ∨ (x = h ∧ y = o) ∨ (x = o ∧ y = h)) ∧
    threshold H ≤ ENNReal.ofReal (Real.exp (-20)) ∧
    ENNReal.ofReal (Real.exp (-20)) < ENNReal.ofReal (1.02 * Real.exp (-20)) ∧
    ENNReal.ofReal (1.02 * Real.exp (-20)) ≤ threshold G

abbrev Counterexample := CounterexampleFor hubGlobalThreshold

theorem finite_seed_of_hub (he : Counterexample) :
    CounterexampleFor ClockSeedTransport.finiteSeedThreshold := by
  obtain ⟨G,H,h,o,hzero,hG,hH,⟨DG,hDG⟩,⟨DH,hDH⟩,hne,hn,ha,h₁,h₂,h₃⟩ := he
  refine ⟨G,H,h,o,hzero,hG,hH,⟨DG,hDG⟩,⟨DH,hDH⟩,hne,hn,ha,?_,h₂,?_⟩
  · rwa [ClockSeedTransport.finiteSeedThreshold_eq_hub hH (ClockProcess.locallyFinite_of_bounded hDH)]
  · rwa [ClockSeedTransport.finiteSeedThreshold_eq_hub hG (ClockProcess.locallyFinite_of_bounded hDG)]

theorem augmented_adj_iff (Z x y : ℕ) :
    (augmented Z).Adj x y ↔
      (original Z).Adj x y ∨ (x = 0 ∧ y = port Z) ∨ (x = port Z ∧ y = 0) := Iff.rfl

theorem of_localized_bound
    (he : ∀ (δ : ℝ≥0) (Z : ℕ), 0 < δ → (δ:ℝ) < 1/2 → 0 < Z →
      ∀ d r i, ClockSpace.law Certificates.positiveRate
        (HierarchyUniform.bridgeBad
          (ClockSurvivalAssembly.data Z δ (ClockLocalizedRoster.bridgeRoster Z))
          (ClockConcreteSafety.childUnsafe Z) ConcreteBaseChoice.bottomLevel d r i) ≤
        ENNReal.ofReal (Real.exp (-(Count.level (ConcreteBaseChoice.bottomLevel+d+1):ℝ)/5))) :
    Counterexample := by
  have hb := ClockRosterSound.strict_gap_of_localized_bound
  obtain ⟨Z,hG,hH,hDG,hDH,_,hle,hlt,hge⟩ := hb he
  exact ⟨original Z,augmented Z,0,port Z,rfl,hG,hH,hDG,hDH,port_ne Z,port_nonadj Z,
    augmented_adj_iff Z,hle,hlt,hge⟩

end
end PS.ClockCounterexampleStatement
