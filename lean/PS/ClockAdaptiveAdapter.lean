import PS.Transfer
import Mathlib.Probability.Independence.Basic

/-! A finite family of actual independent observations supplies the exact
finite product law consumed by the adaptive window bound. Each observation
is retained as one coordinate and may be read by several tests. -/
namespace PS.ClockAdaptiveAdapter
open Finset Set ProbabilityTheory MeasureTheory Fresh Timeline
open scoped Classical NNReal ENNReal
noncomputable section

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
variable {D : I → Type} [∀ i, Fintype (D i)] [∀ i, MeasurableSpace (D i)]
variable [∀ i, MeasurableSingletonClass (D i)]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

def observationLaw (X : ∀ i, Ω → D i) (hX : ∀ i, Measurable (X i)) : Fresh.Law D where
  p i x := (μ ((X i) ⁻¹' {x})).toReal
  pos _ _ := ENNReal.toReal_nonneg
  norm i := by
    rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top μ (X i ⁻¹' {a}))]
    simp_rw [← Measure.map_apply (hX i) (measurableSet_singleton _)]
    rw [sum_measure_singleton, Finset.coe_univ, Measure.map_apply (hX i) MeasurableSet.univ]
    simp

theorem observation_fiber (X : ∀ i, Ω → D i) (hX : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (x : World D) :
    μ {ω | (fun i => X i ω) = x} = ENNReal.ofReal (wt (observationLaw (μ := μ) X hX) x) := by
  have he : {ω | (fun i => X i ω) = x} =
      ⋂ i ∈ (univ : Finset I), X i ⁻¹' {x i} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_univ, forall_const, funext_iff]
  rw [he, hi.measure_inter_preimage_eq_mul Finset.univ (fun i _ => measurableSet_singleton (x i))]
  rw [wt, ENNReal.ofReal_prod_of_nonneg (fun i _ => (observationLaw (μ := μ) X hX).pos i (x i))]
  exact Finset.prod_congr rfl (fun i _ => (ENNReal.ofReal_toReal (measure_ne_top μ (X i ⁻¹' {x i}))).symm)

theorem adaptive_link_of_independent_observations
    {V α : Type} [Fintype V] [DecidableEq V] [Fintype α]
    {G : SimpleGraph V} {c : ℝ≥0} {d : ℝ} {S : Set I} {j : ℕ}
    (hm : Fintype.card V = Scale.mass (Count.level j)) (hex : Jump.Expansion G d)
    (hd : Real.exp 1000 ≤ d) (hc : (c:ℝ) = Jump.capacity V Scale.lam)
    (X : ∀ i, Ω → D i) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (v : V) {Y : World D → α} (hy : Reads S Y)
    (choose : α → Option (At (observationLaw (μ := μ) X hX) G c S j))
    (fit : ∀ a U, choose a = some U → fits U)
    {E : Set Ω}
    (sound : ∀ ω ∈ E, outcome v (choose (Y (fun i => X i ω))) (fun i => X i ω) = 1) :
    Transfer.Link μ j E :=
  .ofWindows hm hex hd hc v hy choose fit (fun ω i => X i ω)
    (observation_fiber X hX hi) sound

/-- Null-measurable fibers suffice for a finite distribution on the
completed probability space. No measurable modification of the observer
is made, so the pathwise readings still refer to its original values. -/
def nullObservationLaw (X : ∀ i, Ω → D i)
    (hX : ∀ i a, NullMeasurableSet (X i ⁻¹' {a}) μ) : Fresh.Law D where
  p i x := (μ ((X i) ⁻¹' {x})).toReal
  pos _ _ := ENNReal.toReal_nonneg
  norm i := by
    rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top μ (X i ⁻¹' {a}))]
    have hd : Pairwise (fun a b : D i => AEDisjoint μ (X i ⁻¹' {a}) (X i ⁻¹' {b})) := by
      intro a b hab
      apply Disjoint.aedisjoint
      exact (Set.disjoint_singleton.mpr hab).preimage _
    have he : (⋃ a : D i, X i ⁻¹' ({a} : Set (D i))) = Set.univ := by
      ext ω
      simp
    rw [← tsum_fintype, ← measure_iUnion₀ hd (hX i), he, measure_univ, ENNReal.toReal_one]

theorem null_observation_fiber (X : ∀ i, Ω → D i)
    (hX : ∀ i a, NullMeasurableSet (X i ⁻¹' {a}) μ)
    (hi : iIndepFun X μ) (x : World D) :
    μ {ω | (fun i => X i ω) = x} = ENNReal.ofReal (wt (nullObservationLaw (μ := μ) X hX) x) := by
  have he : {ω | (fun i => X i ω) = x} =
      ⋂ i ∈ (univ : Finset I), X i ⁻¹' {x i} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      Finset.mem_univ, forall_const, funext_iff]
  rw [he, hi.measure_inter_preimage_eq_mul Finset.univ (fun i _ => measurableSet_singleton (x i))]
  rw [wt, ENNReal.ofReal_prod_of_nonneg (fun i _ => (nullObservationLaw (μ := μ) X hX).pos i (x i))]
  exact Finset.prod_congr rfl (fun i _ => (ENNReal.ofReal_toReal (measure_ne_top μ (X i ⁻¹' {x i}))).symm)

/-- An almost-sure soundness statement can be used directly. Any exceptional
samples are removed from the estimated failure event, which does not alter
its probability. -/
theorem adaptive_bound_of_null_observations
    {V α : Type} [Fintype V] [DecidableEq V] [Fintype α]
    {G : SimpleGraph V} {c : ℝ≥0} {d : ℝ} {S : Set I} {j : ℕ}
    (hj : 1000000000000 ≤ j)
    (hm : Fintype.card V = Scale.mass (Count.level j)) (hex : Jump.Expansion G d)
    (hd : Real.exp 1000 ≤ d) (hc : (c:ℝ) = Jump.capacity V Scale.lam)
    (X : ∀ i, Ω → D i) (hX : ∀ i a, NullMeasurableSet (X i ⁻¹' {a}) μ) (hi : iIndepFun X μ)
    (v : V) {Y : World D → α} (hy : Reads S Y)
    (choose : α → Option (At (nullObservationLaw (μ := μ) X hX) G c S j))
    (fit : ∀ a U, choose a = some U → fits U) {E : Set Ω}
    (sound : ∀ᵐ ω ∂μ, ω ∈ E →
      outcome v (choose (Y (fun i => X i ω))) (fun i => X i ω) = 1) :
    μ E ≤ ENNReal.ofReal (Real.exp (-(Count.level j:ℝ)/5)) := by
  let E' := E ∩ {ω | outcome v (choose (Y (fun i => X i ω))) (fun i => X i ω) = 1}
  have hEq : E =ᵐ[μ] E' := sound.mono (fun ω hω => propext ⟨fun h => ⟨h,hω h⟩, And.left⟩)
  rw [measure_congr hEq]
  exact Transfer.link_bound hj (.ofWindows hm hex hd hc v hy choose fit (fun ω i => X i ω)
    (null_observation_fiber X hX hi) (fun _ h => h.2))

end
end PS.ClockAdaptiveAdapter
