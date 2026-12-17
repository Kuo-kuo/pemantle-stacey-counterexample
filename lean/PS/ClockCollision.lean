import PS.ClockSplitMeasure
import PS.Clock

/-! Quantitative control of two points in a refinement cell. -/
namespace PS.ClockCollision
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal Classical
noncomputable section

theorem pmf_shift_two (u : ℝ≥0) (n : ℕ) :
    poissonPMFReal u (n+2) ≤ ((u:ℝ)^2/2)*poissonPMFReal u n := by
  have h1 := Clock.pmf_step u n
  have h2 := Clock.pmf_step u (n+1)
  push_cast at h2
  have hh : (((n:ℝ)+1)*((n:ℝ)+2))*poissonPMFReal u (n+2) =
      (u:ℝ)^2*poissonPMFReal u n := by
    linear_combination ((n:ℝ)+1)*h2 + (u:ℝ)*h1
  have hh' : 2 ≤ (((n:ℝ)+1)*((n:ℝ)+2)) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hp := mul_le_mul_of_nonneg_right hh' (poissonPMFReal_nonneg (r := u) (n := n+2))
  linarith

theorem poisson_collision (u : ℝ≥0) :
    poissonMeasure u {n : ℕ | 2 ≤ n} ≤ ENNReal.ofReal ((u:ℝ)^2/2) := by
  have hset : {n : ℕ | 2 ≤ n} = ⋃ n : ℕ, ({n+2} : Set ℕ) := by
    ext n
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_singleton_iff]
    exact ⟨fun h => ⟨n-2,by omega⟩, fun ⟨_,h⟩ => by omega⟩
  rw [hset]
  refine (measure_iUnion_le _).trans ?_
  simp_rw [poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal ((u:ℝ)^2/2) * poissonPMF u n := by
      refine ENNReal.tsum_le_tsum fun n => ?_
      rw [show poissonPMF u n = ENNReal.ofReal (poissonPMFReal u n) from rfl,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (u:ℝ)^2/2)]
      exact ENNReal.ofReal_le_ofReal (pmf_shift_two u n)
    _ = _ := by rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

theorem product_atom_marginal {ι : Type} [Fintype ι] (u : ι → ℝ≥0) (i : ι) (A : Set ℕ) :
    Measure.pi (fun j => poissonMeasure (u j)) {x : ι → ℕ | x i ∈ A} =
      poissonMeasure (u i) A := by
  let B (j : ι) : Set ℕ := if i = j then A else Set.univ
  have he : {x : ι → ℕ | x i ∈ A} = Set.pi Set.univ B := by
    ext x
    simp only [Set.mem_pi,Set.mem_univ, true_implies, Set.mem_setOf_eq]
    constructor
    · intro h j
      by_cases h' : i = j
      · subst j
        simpa [B] using h
      · simp [B,h']
    · intro h
      simpa [B] using h i
  rw [he, Measure.pi_pi, prod_eq_single i]
  · simp [B]
  · intro j _ hj
    simp [B, Ne.symm hj]
  · simp

theorem product_collision {ι : Type} [Fintype ι] (u : ι → ℝ≥0) :
    Measure.pi (fun j => poissonMeasure (u j)) {x : ι → ℕ | ∃ i, 2 ≤ x i} ≤
      ∑ i, ENNReal.ofReal ((u i:ℝ)^2/2) := by
  rw [show {x : ι → ℕ | ∃ i, 2 ≤ x i} = ⋃ i, {x : ι → ℕ | 2 ≤ x i} by
    ext x
    simp]
  refine (measure_iUnion_fintype_le _ _).trans (sum_le_sum fun i _ => ?_)
  change Measure.pi (fun j => poissonMeasure (u j)) {x : ι → ℕ | x i ∈ {n : ℕ | 2 ≤ n}} ≤ _
  rw [product_atom_marginal]
  exact poisson_collision (u i)

theorem regular_collision {K : ℕ} (hK : 0 < K) (C : ℝ≥0) :
    Measure.pi (fun _ : Fin K => poissonMeasure (C / K))
      {x : Fin K → ℕ | ∃ i, 2 ≤ x i} ≤ ENNReal.ofReal ((C:ℝ)^2/(2*K)) := by
  refine (product_collision (fun _ : Fin K => C/K)).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    NNReal.coe_div, NNReal.coe_natCast]
  rw [← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  have hk : (K:ℝ) ≠ 0 := by positivity
  field_simp
  ring


open ClockSpace ClockSplitMeasure

/-- Product laws for count-vector observations of different cells of the
common mark space. The bin classification can depend on the cell. -/
theorem simultaneous_count_cylinders {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : ℝ≥0) (S : Finset (Clock × ℕ)) (f : (Clock × ℕ) → ℝ → ι)
    (hf : ∀ i c, MeasurableSet {x | f i x = c})
    (B : (Clock × ℕ) → Set (ι → ℕ)) :
    law r {ω | ∀ i ∈ S, allCounts (f i) (ω i) ∈ B i} =
      ∏ i ∈ S, Measure.pi (fun a => poissonMeasure (rate r i.1 * proportion (f i) a)) (B i) := by
  let A (i : Clock × ℕ) : Set Cell := allCounts (f i) ⁻¹' B i
  have hA (i : Clock × ℕ) : MeasurableSet (A i) :=
    (measurable_allCounts (f i) (hf i)) MeasurableSet.of_discrete
  have he : {ω : Sample | ∀ i ∈ S, allCounts (f i) (ω i) ∈ B i} =
      Set.pi (↑S : Set (Clock × ℕ)) A := by
    ext ω
    simp [Set.mem_pi, A]
  rw [he, cell_cylinder _ _ _ (fun i _ => hA i)]
  apply Finset.prod_congr rfl
  intro i _
  change cellLaw _ (allCounts (f i) ⁻¹' B i) = _
  rw [← Measure.map_apply (measurable_allCounts (f i) (hf i)) MeasurableSet.of_discrete,
    allCounts_map _ _ (hf i)]

theorem actual_regular_collision {K : ℕ} (hK : 0 < K) (r : ℝ≥0) (i : Clock × ℕ)
    (f : ℝ → Fin K) (hf : ∀ c, MeasurableSet {x | f x = c})
    (hregular : ∀ c, proportion f c = 1/K) :
    law r {ω | ∃ c, 2 ≤ allCounts f (ω i) c} ≤ ENNReal.ofReal ((rate r i.1:ℝ)^2/(2*K)) := by
  let B : Set (Fin K → ℕ) := {x | ∃ c, 2 ≤ x c}
  have he : {ω : Sample | ∃ c, 2 ≤ allCounts f (ω i) c} =
      {ω : Sample | ∀ a ∈ ({i} : Finset (Clock × ℕ)), allCounts f (ω a) ∈ B} := by
    ext ω
    simp [B]
  rw [he, simultaneous_count_cylinders r {i} (fun _ => f) (fun _ => hf) (fun _ => B)]
  rw [Finset.prod_singleton]
  simp only [hregular, mul_one_div]
  exact regular_collision hK (rate r i.1)

end
end PS.ClockCollision
