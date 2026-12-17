import PS.ClockLinkRequest

/-! A grouped low transcript can choose physical tables without exposing
any trial coordinates. The quantitative transfer targets the restricted
recursive bridge roster, not unrestricted ambient reachability. -/
namespace PS.ClockLinkTransfer
open Set Finset MeasureTheory
open Hierarchy Recurrence ClockSpace ClockLinkRequest ClockRestrictedBridge ClockAdaptiveCuts
  ClockConcreteReservoir ClockConcreteSafety ExpanderThreshold
open scoped Classical NNReal ENNReal
noncomputable section

variable {I α : Type} [Fintype I] [Fintype α]
variable {D : I → Type} [∀ i, Fintype (D i)]

variable {Z j r : ℕ} (h3 : 3 ≤ j) (hj : start ≤ j+1)
variable (E : ClockPhysicalSlot.Experiment D Certificates.positiveRate)
variable {S : Set I} {c : ℝ≥0}
variable (a : Fin (B (j+1))) (C : α → Children j) (F : α → Finset ℕ)

abbrev Table :=
  Timeline.At E.P (reservoirGraph Z (j+1) hj) c S (j+1)

def choose (t : ∀ x : α, (Σ R : Request (C x) a, @PairWitness j r (C x) a R.b (F x)) →
    Table (Z := Z) hj E (S := S) (c := c)) (x : α) :
    Option (Table (Z := Z) hj E (S := S) (c := c)) :=
  (@ClockLinkRequest.select j r (C x) a (F x)).map (t x)

theorem bridge_bound {J : ℕ} (hJ : 1000000000000 ≤ J) (hJj : J ≤ j)
    (hc : (c:ℝ) = Jump.capacity (Reservoir (j+1)) Scale.lam)
    {Y : Fresh.World D → α} (hY : Fresh.Reads S Y)
    (t : ∀ x : α, (Σ R : Request (C x) a, @PairWitness j r (C x) a R.b (F x)) →
      Table (Z := Z) hj E (S := S) (c := c))
    (hf : ∀ x W, Timeline.fits (t x W))
    (Bad : Set Sample)
    (hBad : ∀ᵐ ω ∂law Certificates.positiveRate, ω ∈ Bad →
      let x := Y (E.sample ω)
      F x = actualSafe Z j r ω ∧
      (∀ b, anchors (C x b) ⊆ interval j (childId j r b)) ∧
      (∀ b, C x b ≠ none → Union.floorCount J j ≤ (anchors (C x b)).card) ∧
      (∀ b, ω ∉ HierarchyUniform.hazard (childUnsafe Z) j r b) ∧
      BadLink (C x) (bridgeRoster Z j r (C x) ω) a)
    (hAgree : ∀ᵐ ω ∂law Certificates.positiveRate,
      ∀ x W, @ClockLinkRequest.select j r (C x) a (F x) = some W →
      ClockBridgePathSound.Agreement hj (t x W) (witnessCuts h3 W.2) ω (E.sample ω)) :
    law Certificates.positiveRate Bad ≤ ENNReal.ofReal (Real.exp (-(Count.level (j+1):ℝ)/5)) := by
  refine ClockPhysicalTable.adaptive_failure_bound E
    (by omega : 1000000000000 ≤ j+1) (reservoir_card _) (reservoir_expansion Z (j+1) hj)
    ExpanderExist.degreeParameter_ge_exp hc (entry (j+1) hj) hY
    (choose (r := r) hj E a C F t) ?_ Bad ?_
  · intro x T he
    unfold choose at he
    cases h : @ClockLinkRequest.select j r (C x) a (F x) with
    | none => simp [h] at he
    | some W =>
      rw [h] at he
      have ht : t x W = T := Option.some.inj he
      rw [← ht]
      exact hf x W
  · filter_upwards [hBad,hAgree] with ω hω hA
    intro hb
    let x := Y (E.sample ω)
    obtain ⟨hF,hsub,hsize,hSafe,hLink⟩ := hω hb
    have hp := actual_bad_selection Z (show 14000 ≤ J by omega) hJj h3 hj (C x) ω a
      hsub hsize hSafe hLink
    rw [← hF] at hp
    obtain ⟨R,W,hW,hEmpty⟩ := hp
    have e : choose (r := r) hj E a C F t x = some (t x ⟨R,W⟩) := by
      unfold choose
      rw [show @ClockLinkRequest.select j r (C x) a (F x) = some ⟨R,W⟩ from hW]
      rfl
    rw [show Y (E.sample ω) = x from rfl,e]
    exact scan_failure_of_empty hj _ _ ω (E.sample ω) (hA x ⟨R,W⟩ hW) hEmpty

end
end PS.ClockLinkTransfer
