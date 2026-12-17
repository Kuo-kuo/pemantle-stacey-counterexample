import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Sum local event probabilities over a countable transcript without
dividing by the mass of an individual transcript. -/
namespace PS.ClockEventMix
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology
noncomputable section

variable {Ω I : Type} [MeasurableSpace Ω] [Countable I]

theorem transcript_mix (μ : Measure Ω) (Y : Ω → I)
    (hY : ∀ a, MeasurableSet {ω | Y ω = a}) (E K : Set Ω)
    (hE : MeasurableSet E) (hK : MeasurableSet K) (q : ℝ≥0∞)
    (h : ∀ a, μ (E ∩ {ω | Y ω = a}) = q * μ (K ∩ {ω | Y ω = a})) :
    μ E = q * μ K := by
  have hdisj (A : Set Ω) : Pairwise (fun a b => Disjoint (A ∩ {ω | Y ω = a}) (A ∩ {ω | Y ω = b})) := by
    intro a b hab
    exact Set.disjoint_left.mpr fun _ ha hb => hab (ha.2.symm.trans hb.2)
  have hUnion (A : Set Ω) : (⋃ a, A ∩ {ω | Y ω = a}) = A := by
    ext ω
    simp
  rw [← hUnion E, ← hUnion K,
    measure_iUnion (hdisj E) (fun a => hE.inter (hY a)),
    measure_iUnion (hdisj K) (fun a => hK.inter (hY a))]
  simp_rw [h]
  exact ENNReal.tsum_mul_left

/-- A variant in which an incompatible observation contributes zero. -/
theorem transcript_coarsen (μ : Measure Ω) (Y : Ω → I)
    (hY : ∀ a, MeasurableSet {ω | Y ω = a}) (E : Set Ω)
    (hE : MeasurableSet E) (B : Set I) (q : ℝ≥0∞)
    (h : ∀ a, μ (E ∩ {ω | Y ω = a}) = if a ∈ B then q * μ {ω | Y ω = a} else 0) :
    μ E = q * μ (Y ⁻¹' B) := by
  classical
  have hK : MeasurableSet (Y ⁻¹' B) := by
    have he : Y ⁻¹' B = ⋃ a : B, {ω | Y ω = a} := by ext ω; simp
    rw [he]
    exact MeasurableSet.iUnion fun a => hY a
  apply transcript_mix μ Y hY E _ hE hK q
  intro a
  rw [h a]
  by_cases ha : a ∈ B
  · have he : Y ⁻¹' B ∩ {ω | Y ω = a} = {ω | Y ω = a} := by
      ext ω
      constructor
      · exact And.right
      · intro hw
        exact ⟨by change Y ω ∈ B; have hy : Y ω = a := hw; exact hy.symm ▸ ha, hw⟩
    rw [if_pos ha,he]
  · have he : Y ⁻¹' B ∩ {ω | Y ω = a} = ∅ := by
      ext ω
      refine iff_of_false (fun hω => ?_) (by simp)
      have hy : Y ω = a := hω.2
      exact ha (hy ▸ hω.1)
    simp [ha,he]

/-- If the simple-bin approximations stabilize almost surely, a factor
that is exact at every finite refinement remains exact in the limit. -/
theorem stabilized_factor (μ : Measure Ω) [IsFiniteMeasure μ]
    (E K : Set Ω) (En Kn : ℕ → Set Ω)
    (hE : MeasurableSet E) (hK : MeasurableSet K)
    (hEn : ∀ n, MeasurableSet (En n)) (hKn : ∀ n, MeasurableSet (Kn n))
    (hElim : ∀ᵐ ω ∂μ, ∀ᶠ n in Filter.atTop, ω ∈ En n ↔ ω ∈ E)
    (hKlim : ∀ᵐ ω ∂μ, ∀ᶠ n in Filter.atTop, ω ∈ Kn n ↔ ω ∈ K)
    (q : ℝ≥0∞) (hq : q ≠ ∞) (h : ∀ n, μ (En n) = q * μ (Kn n)) :
    μ E = q * μ K := by
  have he := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hE hEn hElim
  have hk := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hK hKn hKlim
  have hf := (ENNReal.continuous_const_mul hq).continuousAt.tendsto.comp hk
  exact tendsto_nhds_unique he (hf.congr' (Eventually.of_forall fun n => (h n).symm))

end
end PS.ClockEventMix
