import PS.ClockChronologicalLaw
import PS.ClockTotalLength

/-! The exact atom law for the actual chronological word. -/
namespace PS.ClockWordLaw
open Finset Set Filter MeasureTheory ProbabilityTheory ClockSpace ClockSimpleBins ClockChronologicalLaw
open ClockGridLaw ClockGridDecode ClockDyadicCounts
open scoped NNReal ENNReal Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

theorem exact_chronological_word (r : ℝ≥0) (labels : I → Clock) (hinj : Function.Injective labels)
    (t : ℝ≥0) (ht : 0 < (t:ℝ))
    (hρ : 0 < total (fun i => rate r (labels i))) {k : ℕ} (w : Fin k → I) :
    law r {ω | (timedWord labels t ω).map Prod.snd = List.ofFn w} =
      poissonPMF ((total (fun i => rate r (labels i)))*t) k *
        ∏ i, labelWeight (fun a => rate r (labels a)) (w i) := by
  obtain ⟨N,hN⟩ := exists_nat_ge (t:ℝ)
  rw [chronological_word_factor r labels hinj t ht N hN hρ w]
  rw [ClockTotalLength.length_probability r labels hinj t N hN _ (ae_timedWord r labels hinj t)]
  rw [mul_comm]
  rfl

theorem nullMeasurable_wordFiber (r : ℝ≥0) (labels : I → Clock) (hinj : Function.Injective labels)
    (t : ℝ) (ht : 0 < t) (w : List I) :
    NullMeasurableSet {ω | (timedWord labels t ω).map Prod.snd = w} (law r) := by
  obtain ⟨N,hN⟩ := exists_nat_ge t
  let E := approxWordEvent labels t N w.get
  have hEm (n : ℕ) : MeasurableSet (E n) :=
    (measurable_gridRead labels (left t : Fin (2^n) → ℝ) (right t) N
      (fun _ _ h => bin_disjoint t ht h) hinj)
      ((ClockGridLimit.wordSet w.get (gridOrder (J := Fin (2^n)))).to_countable.measurableSet)
  have ha : ∀ᵐ ω ∂law r, ∀ n : ℕ, ∀ v : List (ℝ × I),
      v.Pairwise (fun p q => p.1 < q.1) →
      (∀ x i, x ∈ Ioc (0:ℝ) t → ((x,i) ∈ v ↔ x ∈ Set.range (fun p => mark (labels i) p ω))) →
      gridRead labels (left t : Fin (2^n) → ℝ) (right t) N ω = ClockWordApprox.listCounts
        (ClockWordApprox.binStamps t (2^n) v) :=
    ae_all_iff.2 (fun n => grid_card r labels hinj t ht N hN (2^n))
  refine ⟨stabilized E,stabilized_measurable E hEm,?_⟩
  filter_upwards [ha,ae_timedWord r labels hinj t] with ω hω hw
  apply propext
  have hev : ∀ᶠ n : ℕ in atTop, ω ∈ E n ↔ (timedWord labels t ω).map Prod.snd = w := by
    filter_upwards [eventual_dyadic_memberships t ht _ hw.1 hw.2.1 w.get] with n hn
    have hg := hω n _ hw.1 hw.2.2
    simpa only [E,approxWordEvent,Set.mem_preimage,hg,List.ofFn_get] using hn.2
  exact (stabilized_iff hev).symm

end
end PS.ClockWordLaw
