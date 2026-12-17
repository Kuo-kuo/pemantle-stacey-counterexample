import Mathlib.Probability.Distributions.Poisson
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact probability mass identity for a Poisson number of samples assigned
to finitely many bins. This identity includes bins of zero mass; no division
by the bin width or by the parent rate occurs. -/
namespace PS.PoissonPartition
open Finset ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section

theorem base_pow_sum {I : Type} (s : Finset I) (x : ℝ) (k : I → ℕ) :
    (∏ i ∈ s, x ^ k i) = x ^ (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih, pow_add]

theorem multinomial_real_spec {I : Type} (s : Finset I) (k : I → ℕ) :
    (∏ i ∈ s, ((k i).factorial : ℝ)) * (Nat.multinomial s k : ℝ) =
      ((∑ i ∈ s, k i).factorial : ℝ) := by
  exact_mod_cast Nat.multinomial_spec s k

/-- A multinomial allocation of a Poisson total has product Poisson mass. -/
theorem product_mass {I : Type} (s : Finset I) (r : ℝ≥0) (p : I → ℝ≥0)
    (hp : ∑ i ∈ s, p i = 1) (k : I → ℕ) :
    poissonPMFReal r (∑ i ∈ s, k i) * (Nat.multinomial s k : ℝ) *
      (∏ i ∈ s, (p i : ℝ) ^ k i) =
        ∏ i ∈ s, poissonPMFReal (r * p i) (k i) := by
  have hp' : ∑ i ∈ s, (p i : ℝ) = 1 := by exact_mod_cast hp
  have hex : (∏ i ∈ s, Real.exp (-((r:ℝ) * (p i : ℝ)))) = Real.exp (-(r:ℝ)) := by
    simp_rw [← neg_mul]
    rw [← Real.exp_sum, ← mul_sum, hp', mul_one]
  have hprod : (∏ i ∈ s, ((k i).factorial : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun i _ => by positivity)
  have hc : (Nat.multinomial s k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.multinomial_pos s k).ne'
  simp only [poissonPMFReal, NNReal.coe_mul, neg_mul, mul_pow, prod_div_distrib, prod_mul_distrib]
  rw [hex, base_pow_sum, ← multinomial_real_spec]
  field_simp [hprod, hc]
  ring

theorem product_massENNReal {I : Type} (s : Finset I) (r : ℝ≥0) (p : I → ℝ≥0)
    (hp : ∑ i ∈ s, p i = 1) (k : I → ℕ) :
    ENNReal.ofReal (poissonPMFReal r (∑ i ∈ s, k i) * (Nat.multinomial s k : ℝ) *
      (∏ i ∈ s, (p i : ℝ) ^ k i)) =
        ∏ i ∈ s, ENNReal.ofReal (poissonPMFReal (r * p i) (k i)) := by
  rw [product_mass s r p hp k]
  exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => poissonPMFReal_nonneg)

theorem binary_mass (r p : ℝ≥0) (hp : p ≤ 1) (a b : ℕ) :
    poissonPMFReal r (a+b) * ((a+b).choose a : ℝ) *
      ((p:ℝ)^a * (1-(p:ℝ))^b) =
        poissonPMFReal (r*p) a * poissonPMFReal (r*(1-p)) b := by
  have hc : ((a+b).choose a : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ) =
      ((a+b).factorial : ℝ) := by
    have hn : (a+b).choose a * a.factorial * b.factorial = (a+b).factorial := by
      simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    exact_mod_cast hn
  have hca : ((a+b).choose a : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right a b)).ne'
  have ha : (a.factorial : ℝ) ≠ 0 := by positivity
  have hb : (b.factorial : ℝ) ≠ 0 := by positivity
  have he : Real.exp (-((r:ℝ) * (p:ℝ))) * Real.exp (-((r:ℝ) * (1-(p:ℝ)))) =
      Real.exp (-(r:ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  simp only [poissonPMFReal, NNReal.coe_mul, NNReal.coe_sub hp, NNReal.coe_one,
    neg_mul, mul_pow, pow_add]
  rw [← hc, ← he]
  field_simp [hca,ha,hb]
  ring

theorem binary_massENNReal (r p : ℝ≥0) (hp : p ≤ 1) (a b : ℕ) :
    poissonPMF r (a+b) * ((a+b).choose a : ℝ≥0∞) *
      ((p:ℝ≥0∞)^a * ((1-p : ℝ≥0):ℝ≥0∞)^b) =
        poissonPMF (r*p) a * poissonPMF (r*(1-p)) b := by
  have hh (u : ℝ≥0) (n : ℕ) : poissonPMF u n = ENNReal.ofReal (poissonPMFReal u n) := rfl
  have ha : 0 ≤ (1 : ℝ) - p := sub_nonneg.mpr (by exact_mod_cast hp)
  rw [hh, hh, hh, ← ENNReal.ofReal_natCast ((a+b).choose a),
    ← (show ENNReal.ofReal (p:ℝ) = (p:ℝ≥0∞) from ENNReal.ofReal_coe_nnreal),
    ← (show ENNReal.ofReal ((1-p : ℝ≥0):ℝ) = ((1-p : ℝ≥0):ℝ≥0∞) from ENNReal.ofReal_coe_nnreal)]
  simp only [NNReal.coe_sub hp, NNReal.coe_one]
  have hchoose : 0 ≤ (((a+b).choose a : ℕ) : ℝ) := Nat.cast_nonneg _
  have hprod : 0 ≤ poissonPMFReal r (a+b) * ((a+b).choose a : ℝ) :=
    mul_nonneg poissonPMFReal_nonneg hchoose
  simpa only [ENNReal.ofReal_mul hprod,
    ENNReal.ofReal_mul (poissonPMFReal_nonneg (r := r) (n := a+b)),
    ENNReal.ofReal_mul (poissonPMFReal_nonneg (r := r*p) (n := a)),
    ENNReal.ofReal_mul (pow_nonneg (NNReal.coe_nonneg p) a),
    ENNReal.ofReal_pow (NNReal.coe_nonneg p), ENNReal.ofReal_pow ha]
    using congrArg ENNReal.ofReal (binary_mass r p hp a b)

end
end PS.PoissonPartition
