import PS.ExpanderRelabel
import PS.Count

open Real
noncomputable section
namespace PS.ExpanderThreshold

open PS.ExpanderExist PS.Count PS.Scale PS.Recurrence

theorem mass_level_gt (k j : ℕ) (hj : 450 ≤ j) (hk : 4*k+1 ≤ j) :
    k < mass (level j) := by
  have hl := level_ge hj
  unfold mass
  omega

/-- One explicit start index satisfies the manuscript trial-count threshold,
the extinction scale constraints and the reservoir size requirement. -/
def start : ℕ := max 1000000000000 (16*degreeParameter.choose 3 + 1)

theorem start_pos : 0 < start := by
  have h : 1000000000000 ≤ start := le_max_left _ _
  omega

theorem start_specs {j : ℕ} (h : start ≤ j) :
    1000000000000 ≤ j ∧ j ≤ level j ∧ 10000 ≤ level j ∧
      4*degreeParameter.choose 3 < mass (level j) := by
  have h0 : 1000000000000 ≤ j := (le_max_left _ _).trans h
  have h1 : 16*degreeParameter.choose 3+1 ≤ j := (le_max_right _ _).trans h
  have hj : 450 ≤ j := by omega
  have hl := level_ge hj
  exact ⟨h0,hl,by omega,mass_level_gt _ _ hj (by omega)⟩

theorem level_monotone : Monotone level := by
  have hB (j : ℕ) : 1 ≤ B j := by
    have e : (1 : ℝ) ≤ exp (j : ℝ) := one_le_exp_iff.mpr (by positivity)
    have z := e.trans (Nat.le_ceil (exp (j : ℝ)))
    exact_mod_cast z
  have hL : Monotone L := monotone_nat_of_le_succ (fun j => by
    rw [L]
    exact Nat.le_mul_of_pos_left _ (by have := hB (j+1); omega))
  intro a b hab
  apply Nat.find_min'
  exact (show (L a : ℝ) ≤ L b by exact_mod_cast hL hab).trans (level_upper b)

end PS.ExpanderThreshold
