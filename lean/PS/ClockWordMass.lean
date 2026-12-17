import PS.PoissonPartition
import PS.ClockAssignment

/-! Factorization of the mass of a chronological label word into its total
Poisson count and its iid label weights. The probabilistic input is the
Poisson count vector and uniform order conditional on the counts. The
lemmas here verify the exact mass identity used to identify those two
descriptions, without introducing a stochastic-process assumption. -/
namespace PS.ClockWordMass
open Finset ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section

theorem compatible_word_mass {I : Type} (s : Finset I) (ρ : I → ℝ≥0) (k : I → ℕ)
    (t : ℝ≥0) :
    (∏ i ∈ s, poissonPMFReal (ρ i*t) (k i)) *
      ((∏ i ∈ s, ((k i).factorial : ℝ)) / ((∑ i ∈ s, k i).factorial : ℝ)) =
    Real.exp (-((∑ i ∈ s, (ρ i : ℝ)) * (t:ℝ))) *
      (∏ i ∈ s, ((ρ i : ℝ) * (t:ℝ)) ^ k i) /
      ((∑ i ∈ s, k i).factorial : ℝ) := by
  have he : (∏ i ∈ s, Real.exp (-((ρ i : ℝ)*(t:ℝ)))) =
      Real.exp (-((∑ i ∈ s, (ρ i : ℝ))*(t:ℝ))) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← sum_mul]
  have hprod : (∏ i ∈ s, ((k i).factorial : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun i _ => by positivity)
  have hf : (((∑ i ∈ s, k i).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [poissonPMFReal, NNReal.coe_mul, prod_mul_distrib, prod_div_distrib]
  rw [he]
  field_simp [hf,hprod]

/-- For positive total rate, a compatible chronological word has the
Poisson mass of its length times the product of normalized label weights. -/
theorem normalized_word_mass {I : Type} (s : Finset I) (ρ : I → ℝ≥0) (k : I → ℕ)
    (t : ℝ≥0) (hρ : 0 < ∑ i ∈ s, ρ i) :
    (∏ i ∈ s, poissonPMFReal (ρ i*t) (k i)) *
      ((∏ i ∈ s, ((k i).factorial : ℝ)) / ((∑ i ∈ s, k i).factorial : ℝ)) =
    poissonPMFReal ((∑ i ∈ s, ρ i)*t) (∑ i ∈ s, k i) *
      (∏ i ∈ s, ((ρ i : ℝ) / (∑ j ∈ s, (ρ j : ℝ))) ^ k i) := by
  have hR : (∑ j ∈ s, (ρ j : ℝ)) ≠ 0 := by
    have h : (0:ℝ) < ∑ j ∈ s, (ρ j : ℝ) := by exact_mod_cast hρ
    exact h.ne'
  have hh : ((∑ j ∈ s, ρ j : ℝ≥0) : ℝ) = ∑ j ∈ s, (ρ j : ℝ) := by
    exact_mod_cast rfl
  rw [compatible_word_mass]
  simp only [poissonPMFReal, NNReal.coe_mul, hh, mul_pow, div_pow, prod_div_distrib,
    prod_mul_distrib, PoissonPartition.base_pow_sum]
  have hRp : (∑ j ∈ s, (ρ j : ℝ)) ^ (∑ i ∈ s, k i) ≠ 0 :=
    pow_ne_zero _ hR
  have hf : (((∑ i ∈ s, k i).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hf,hRp]
  ring

/-- An empty intensity vector gives the empty word with certainty. -/
theorem zero_rates_word_mass {I : Type} (s : Finset I) (ρ : I → ℝ≥0) (k : I → ℕ)
    (t : ℝ≥0) (hρ : ∑ i ∈ s, ρ i = 0) :
    (∏ i ∈ s, poissonPMFReal (ρ i*t) (k i)) *
      ((∏ i ∈ s, ((k i).factorial : ℝ)) / ((∑ i ∈ s, k i).factorial : ℝ)) =
      if ∑ i ∈ s, k i = 0 then 1 else 0 := by
  classical
  rw [compatible_word_mass]
  have hr : ∀ i ∈ s, ρ i = 0 := fun i hi => (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => (zero_le (ρ i)))).mp hρ i hi
  have hR : (∑ i ∈ s, (ρ i : ℝ)) = 0 := by exact_mod_cast hρ
  simp only [hR, zero_mul, neg_zero, Real.exp_zero, one_mul]
  have hP : (∏ i ∈ s, ((ρ i : ℝ)*(t:ℝ)) ^ k i) = ∏ i ∈ s, (0:ℝ)^k i := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [hr i hi]
  rw [hP, PoissonPartition.base_pow_sum]
  split_ifs with h <;> simp [h, zero_pow]

end
end PS.ClockWordMass
