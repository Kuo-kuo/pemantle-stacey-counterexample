import PS.ClockSimpleBins
import PS.ClockCountSum

/-! The finite simple-grid word law on the actual shared Harris space,
using physical window counts. This proof includes empty windows and
zero-rate labels; only total intensity is positive. -/
namespace PS.ClockGridLaw
open Finset Set MeasureTheory ProbabilityTheory ClockSpace ClockCountSum ClockSimpleBins
open scoped NNReal ENNReal Classical
noncomputable section

variable {Ω J I : Type} [MeasurableSpace Ω] [Fintype J] [Fintype I]

theorem nested_map (μ : Measure Ω) (X : J × I → Ω → ℕ) (hX : ∀ ij, Measurable (X ij))
    (h : iIndepFun X μ) (q : J × I → ℝ≥0)
    (hq : ∀ ij, Measure.map (X ij) μ = poissonMeasure (q ij)) :
    Measure.map (fun ω j i => X (j,i) ω) μ =
      Measure.pi (fun j => Measure.pi (fun i => poissonMeasure (q (j,i)))) := by
  classical
  have hm : Measurable (fun ω j i => X (j,i) ω) :=
    measurable_pi_lambda _ (fun j => measurable_pi_lambda _ (fun i => hX (j,i)))
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply hm (measurableSet_singleton b)]
  have he : (fun ω j i => X (j,i) ω) ⁻¹' ({b} : Set (J → I → ℕ)) =
      ⋂ ij ∈ (Finset.univ : Finset (J × I)), X ij ⁻¹' ({b ij.1 ij.2} : Set ℕ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_iInter,
      Finset.mem_univ, forall_const]
    exact ⟨fun h p => h p.1 p.2, fun h j i => h (j,i)⟩
  rw [he,h.measure_inter_preimage_eq_mul _ (fun _ _ => measurableSet_singleton _)]
  have ha (ij : J × I) : μ (X ij ⁻¹' ({b ij.1 ij.2} : Set ℕ)) =
      poissonMeasure (q ij) {b ij.1 ij.2} := by
    rw [← Measure.map_apply (hX ij) (measurableSet_singleton _), hq]
  simp_rw [ha]
  rw [Fintype.prod_prod_type]
  have he' : ({b} : Set (J → I → ℕ)) = Set.pi Set.univ (fun j => {b j}) := by
    ext w
    simp [funext_iff]
  rw [he',Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro j _
  exact (product_singleton (fun i => poissonMeasure (q (j,i))) (b j)).symm

theorem actual_grid_map (r : ℝ≥0) (labels : I → Clock)
    (s t : J → ℝ) (N : ℕ)
    (hdis : ∀ j k, j ≠ k → Disjoint (Ioc (s j) (t j)) (Ioc (s k) (t k)))
    (hinj : Function.Injective labels) (hs : ∀ j, 0 ≤ s j)
    (hst : ∀ j, s j ≤ t j) (hN : ∀ j, t j ≤ N) :
    Measure.map (fun ω j i =>
      soundCount (fun ij : J × I => labels ij.2) (s ∘ Prod.fst) (t ∘ Prod.fst) N (j,i) ω)
      (law r) =
      Measure.pi (fun j =>
        Measure.pi (fun i => poissonMeasure (rate r (labels i) * ⟨t j-s j,sub_nonneg.mpr (hst j)⟩))) := by
  classical
  have hd : ∀ (j k : J × I), j ≠ k → labels j.2 = labels k.2 →
      Disjoint (Ioc (s j.1) (t j.1)) (Ioc (s k.1) (t k.1)) := by
    intro j k hne he
    exact hdis _ _ (fun h => hne (Prod.ext h (hinj he)))
  apply nested_map (q := fun ij => rate r (labels ij.2) * ⟨t ij.1-s ij.1,sub_nonneg.mpr (hst ij.1)⟩)
  · intro ij
    exact measurable_soundCount hd N ij
  · exact independent_soundCounts hd r N (fun ij => hs ij.1) (fun ij => hN ij.1)
  · intro ij
    exact soundCount_map hd r N ij (hs ij.1) (hst ij.1) (hN ij.1)

def gridRead (labels : I → Clock) (s t : J → ℝ) (N : ℕ) (ω : Sample) : J → I → ℕ :=
  fun j i => soundCount (fun ij : J × I => labels ij.2) (s ∘ Prod.fst) (t ∘ Prod.fst) N (j,i) ω

theorem measurable_gridRead (labels : I → Clock) (s t : J → ℝ) (N : ℕ)
    (hdis : ∀ j k, j ≠ k → Disjoint (Ioc (s j) (t j)) (Ioc (s k) (t k)))
    (hinj : Function.Injective labels) : Measurable (gridRead labels s t N) := by
  classical
  have hd : ∀ (j k : J × I), j ≠ k → labels j.2 = labels k.2 →
      Disjoint (Ioc (s j.1) (t j.1)) (Ioc (s k.1) (t k.1)) := by
    intro j k hne he
    exact hdis _ _ (fun h => hne (Prod.ext h (hinj he)))
  exact measurable_pi_lambda _ (fun j => measurable_pi_lambda _
    (fun i => measurable_soundCount hd N (j,i)))

theorem actual_word_factor (r : ℝ≥0) (labels : I → Clock)
    (s t : J → ℝ) (N : ℕ)
    (hdis : ∀ j k, j ≠ k → Disjoint (Ioc (s j) (t j)) (Ioc (s k) (t k)))
    (hinj : Function.Injective labels) (hs : ∀ j, 0 ≤ s j)
    (hst : ∀ j, s j ≤ t j) (hN : ∀ j, t j ≤ N)
    (hρ : 0 < total (fun i => rate r (labels i))) {k : ℕ} (w : Fin k → I)
    (e : ∀ B : Shapes J k, (B.1 : Type) ≃ Fin k) :
    law r (gridRead labels s t N ⁻¹'
      (⋃ B : Shapes J k, {fun j => oneCount (onShape B.1 (labelOn w B (e B)) j)})) =
      (∏ i, labelWeight (fun a => rate r (labels a)) (w i)) *
        law r (gridRead labels s t N ⁻¹' (⋃ B : Shapes J k, shapeEvent (I := I) B.1)) := by
  classical
  let E : Set (J → I → ℕ) := ⋃ B : Shapes J k,
    {fun j => oneCount (onShape B.1 (labelOn w B (e B)) j)}
  let K : Set (J → I → ℕ) := ⋃ B : Shapes J k, shapeEvent (I := I) B.1
  have hEm : MeasurableSet E := E.to_countable.measurableSet
  have hKm : MeasurableSet K := K.to_countable.measurableSet
  have h := measurable_gridRead labels s t N hdis hinj
  change law r (gridRead labels s t N ⁻¹' E) = _ * law r (gridRead labels s t N ⁻¹' K)
  rw [← Measure.map_apply h hEm, ← Measure.map_apply h hKm]
  have hm : Measure.map (gridRead labels s t N) (law r) = _ :=
    actual_grid_map r labels s t N hdis hinj hs hst hN
  rw [hm]
  exact word_on_simple_grid (fun i => rate r (labels i))
    (fun j => ⟨t j-s j,sub_nonneg.mpr (hst j)⟩) hρ w e

end
end PS.ClockGridLaw
