import PS.Star

/-! ONE_ARM §5 (7). The independent unsafe bits may have different
probabilities. In particular a discarded endpoint can be set to zero. -/
open Finset Real PS.Star
noncomputable section
namespace PS.Safety

def val (b : Bool) : ℝ := if b then 1 else 0

def count {L : ℕ} (x : Fin L → Bool) := ∑ i, val (x i)

def weight {L : ℕ} (p : Fin L → ℝ) (x : Fin L → Bool) := ∏ i, bitMass (p i) (x i)

theorem four : exp 1 ≤ 4 := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-1/2)) (exp_pos (1/2)).le
  rw [← exp_add,show (-1:ℝ)/2+1/2 = 0 by norm_num,exp_zero] at h
  rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
  nlinarith [exp_pos (1/2)]

theorem small {j : ℝ} (hj : 10 ≤ j) :
    3 * (2*(j+2)/(j-1)^8) ≤ 1/(2*j^2) := by
  have hj' : 0 < j := by linarith
  have hj'' : 0 < j-1 := by linarith
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ j/2)
    (show j/2 ≤ j-1 by linarith) 8
  have h' := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) hj 5)
    (show 0 ≤ j^3 by positivity)
  have h'' := mul_le_mul_of_nonneg_right (show j+2 ≤ 2*j by linarith)
    (show 0 ≤ j^2 by positivity)
  linarith [show 0 ≤ j^3 by positivity]

theorem moment {p : ℝ} (hp : 0 ≤ p) :
    (∑ b, bitMass p b * exp (val b)) ≤ exp (3*p) := by
  simp [Fintype.sum_bool,bitMass,val]
  linarith [mul_le_mul_of_nonneg_right four hp, add_one_le_exp (3*p)]

theorem weight_sum {L : ℕ} (p : Fin L → ℝ) : ∑ x, weight p x = 1 := by
  simpa only [weight,bit_sum,prod_const_one] using
    (Fintype.prod_sum (fun i b => bitMass (p i) b)).symm

theorem mgf {L : ℕ} {p : Fin L → ℝ} {c : ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hc : ∀ i, 3*p i ≤ c) :
    (∑ x, weight p x * exp (count x)) ≤ exp (L*c) := by
  unfold weight count
  simp only [Real.exp_sum,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => bitMass (p i) b * exp (val b)),exp_nat_mul]
  have h := prod_le_prod (s := (univ : Finset (Fin L)))
    (f := fun i => ∑ b, bitMass (p i) b * exp (val b)) (g := fun _ => exp c)
    (fun i _ => sum_nonneg fun b _ => mul_nonneg (bit_nonneg (hp i).1 (hp i).2 b) (exp_pos _).le)
    (fun i _ => (moment (hp i).1).trans (exp_le_exp.mpr (hc i)))
  simpa using h

theorem unsafe_tail {j L : ℕ} (hj : 10 ≤ j) (p : Fin L → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hu : ∀ i, p i ≤ 2*((j:ℝ)+2)/((j:ℝ)-1)^8) :
    (∑ x, if (L:ℝ)/(j:ℝ)^2 < count x then weight p x else 0) ≤
      exp (-(L:ℝ)/(2*(j:ℝ)^2)) := by
  have hj' : (10:ℝ) ≤ j := by exact_mod_cast hj
  have h := mgf hp (fun i => (mul_le_mul_of_nonneg_left (hu i)
    (by norm_num : (0:ℝ) ≤ 3)).trans (small hj'))
  apply le_of_mul_le_mul_right _ (exp_pos ((L:ℝ)/(j:ℝ)^2))
  rw [sum_mul,← exp_add,show -(L:ℝ)/(2*(j:ℝ)^2)+(L:ℝ)/(j:ℝ)^2 =
    L*(1/(2*(j:ℝ)^2)) by ring]
  refine le_trans (sum_le_sum fun x _ => ?_) h
  have hw : 0 ≤ weight p x := prod_nonneg fun i _ => bit_nonneg (hp i).1 (hp i).2 _
  split
  · next hx => exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx.le) hw
  · rw [zero_mul]
    exact mul_nonneg hw (exp_pos _).le


/-- The union of j+2 independent recovery clocks on the symmetric window
has Poisson mean 2*(j+2)/(j-1)^8. Here the bit is one for a nonzero count. -/
def risky (j : ℕ) := 1 - exp (-(2*((j:ℝ)+2)/((j:ℝ)-1)^8))

theorem poisson_tail {j : ℕ} (hj : 10 ≤ j) (L : ℕ) :
    (∑ x : Fin L → Bool, if (L:ℝ)/(j:ℝ)^2 < count x then weight (fun _ => risky j) x
      else 0) ≤ exp (-(L:ℝ)/(2*(j:ℝ)^2)) := by
  let u := 2*((j:ℝ)+2)/((j:ℝ)-1)^8
  have hu : 0 ≤ u := div_nonneg (by positivity) (by positivity)
  refine unsafe_tail hj _ (fun _ => ⟨sub_nonneg.mpr (exp_le_one_iff.mpr
    (neg_nonpos.mpr hu)),sub_le_self _ (exp_pos _).le⟩) (fun _ => ?_)
  change 1 - exp (-u) ≤ u
  linarith [add_one_le_exp (-u)]

end PS.Safety
