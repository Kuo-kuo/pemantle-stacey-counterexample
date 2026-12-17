import PS.Scale
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Numerical induction for the aligned blocks in ONE_ARM §7.
The input inequality for f must still be supplied by a block construction.
The only scale condition used is the upper bound on block length from §2. -/
open Finset Real
noncomputable section
namespace PS.Recurrence

def B (j : ℕ) : ℕ := ⌈exp j⌉₊
def L : ℕ → ℕ
  | 0 => 1
  | j+1 => B (j+1) * L j

def budget (j : ℕ) := exp (-4*(j:ℝ))
def loss (j : ℕ) := 1/(B j:ℝ) + 10/(j:ℝ)^2

theorem branching (j : ℕ) : exp j ≤ B j ∧ (B j:ℝ) ≤ 2 * exp j := by
  unfold B
  refine ⟨Nat.le_ceil _, ?_⟩
  have h := Nat.ceil_lt_add_one (exp_pos (j:ℝ)).le
  linarith [add_one_le_exp (j:ℝ),Nat.cast_nonneg (α:=ℝ) j]

theorem length_lower (j : ℕ) : exp ((j:ℝ)^2 / 2) ≤ L j := by
  induction j with
  | zero => simp [L]
  | succ j ih =>
    rw [L,Nat.cast_mul]
    refine le_trans ?_ (mul_le_mul (branching (j+1)).1 ih (exp_pos _).le (Nat.cast_nonneg _))
    rw [← exp_add,exp_le_exp]
    push_cast
    nlinarith

theorem margins {j n : ℕ} (hj : 14000 ≤ j)
    (hs : (L (j+1):ℝ) ≤ exp (225*n)) :
    6*((j:ℝ)+1) ≤ (L j:ℝ)/(2*((j:ℝ)+1)^2) ∧ 6*((j:ℝ)+1) ≤ (n:ℝ)/5 := by
  have h : (14000:ℝ) ≤ j := by exact_mod_cast hj
  constructor
  · apply (le_div_iff₀ (by positivity : (0:ℝ) < 2*((j:ℝ)+1)^2)).mpr
    have hp := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 3*((j:ℝ)+1))
      (show 3*((j:ℝ)+1) ≤ exp (3*((j:ℝ)+1)) by linarith [add_one_le_exp (3*((j:ℝ)+1))]) 3
    rw [← exp_nat_mul] at hp
    refine le_trans ?_ (hp.trans (le_trans (exp_le_exp.mpr ?_) (length_lower j)))
    · linarith [show (0:ℝ) ≤ ((j:ℝ)+1)^3 by positivity]
    · push_cast
      nlinarith
  · have H := exp_le_exp.mp ((length_lower (j+1)).trans hs)
    push_cast at H
    nlinarith

theorem small_term {x y : ℝ} (hx : 14000 ≤ x) (hy : y ≤ -5*x) :
    4*exp y ≤ exp (-4*x)/3 := by
  have h : (12:ℝ) ≤ exp x := by linarith [add_one_le_exp x]
  have e := mul_le_mul_of_nonneg_right h (exp_pos y).le
  rw [← exp_add] at e
  linarith [exp_le_exp.mpr (show x+y ≤ -4*x by linarith)]

def rhs (j n : ℕ) (p : ℝ) :=
  (B (j+1):ℝ)^2*p^2 +
  B (j+1)*exp (-(L j:ℝ)/(2*((j:ℝ)+1)^2)) +
  B (j+1)*exp (-(n:ℝ)/5)

theorem step {j n : ℕ} (hj : 14000 ≤ j)
    (hs : (L (j+1):ℝ) ≤ exp (225*n)) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ budget j) :
    rhs j n p ≤ budget (j+1) := by
  obtain ⟨ha,hb⟩ := margins hj hs
  have h : (14000:ℝ) ≤ j := by exact_mod_cast hj
  have hx : (14000:ℝ) ≤ (j:ℝ)+1 := by linarith
  have hB := (branching (j+1)).2
  rw [Nat.cast_succ] at hB
  have hfst : (B (j+1):ℝ)^2*p^2 ≤ budget (j+1)/3 := by
    refine le_trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hB 2)
      (pow_le_pow_left₀ hp hu 2) (sq_nonneg _) (sq_nonneg _)) ?_
    unfold budget
    rw [Nat.cast_succ,mul_pow,mul_assoc,← exp_nat_mul,← exp_nat_mul,← exp_add]
    rw [show (2:ℝ)^2=4 by norm_num]
    apply small_term hx
    push_cast
    linarith only [h]
  have htail (y : ℝ) (hy : y ≤ -6*((j:ℝ)+1)) :
      B (j+1)*exp y ≤ budget (j+1)/3 := by
    refine le_trans (mul_le_mul_of_nonneg_right hB (exp_pos y).le) ?_
    rw [mul_assoc,← exp_add,budget,Nat.cast_succ]
    exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) (exp_pos _).le).trans
      (small_term hx (by linarith))
  unfold rhs
  linarith [htail (-(L j:ℝ)/(2*((j:ℝ)+1)^2)) (by rw [neg_div]; linarith),
    htail (-(n:ℝ)/5) (by rw [neg_div]; linarith)]

theorem failure {J : ℕ} {n : ℕ → ℕ} {f : ℕ → ℝ} (hJ : 14000 ≤ J)
    (hs : ∀ j ≥ J, (L (j+1):ℝ) ≤ exp (225*n (j+1)))
    (hb : f J ≤ budget J)
    (hq : ∀ j ≥ J, 0 ≤ f j ∧ f (j+1) ≤ rhs j (n (j+1)) (f j))
    (j : ℕ) (hj : J ≤ j) : f j ≤ budget j := by
  induction j, hj using Nat.le_induction with
  | base => exact hb
  | succ j hj ih => exact (hq j hj).2.trans (step (hJ.trans hj) (hs j hj) (hq j hj).1 ih)

theorem halve (j : ℕ) : 2 * budget (j+1) ≤ budget j := by
  have h : (2:ℝ) ≤ exp 4 := by linarith [add_one_le_exp 4]
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
  unfold budget
  rw [← exp_add,exp_le_exp,Nat.cast_succ]
  linarith

theorem partial_budget (J k : ℕ) :
    (∑ i ∈ range k, budget (J+i)) + 2 * budget (J+k) ≤ 2 * budget J := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← Nat.add_assoc]
    linarith [halve (J+k)]

theorem tail {J : ℕ} (hJ : 14000 ≤ J) :
    Summable (fun k : ℕ => budget (J+k)) ∧ ∑' k : ℕ, budget (J+k) ≤ 1/2 := by
  have hp : ∀ k : ℕ, 0 ≤ budget (J+k) := fun k => (exp_pos _).le
  have h : (14000:ℝ) ≤ J := by exact_mod_cast hJ
  have h' : 2 * budget J ≤ 1/2 := by
    rw [budget,neg_mul,exp_neg,← div_eq_mul_inv]
    exact (div_le_iff₀ (exp_pos _)).mpr (by linarith [add_one_le_exp (4*(J:ℝ))])
  have hf : ∀ k : ℕ, (∑ i ∈ range k, budget (J+i)) ≤ 1/2 :=
    fun k => by linarith [partial_budget J k,hp k]
  exact ⟨summable_of_sum_range_le hp hf, Real.tsum_le_of_sum_range_le hp hf⟩


def trim (j : ℕ) := ⌈4*(L j:ℝ)/((j:ℝ)+1)^2⌉₊

theorem trim_cost {j : ℕ} (hj : 14000 ≤ j) :
    2*(trim j:ℝ)/(L j:ℝ) ≤ 10/((j:ℝ)+1)^2 := by
  have h : (14000:ℝ) ≤ j := by exact_mod_cast hj
  have hL : (0:ℝ) < L j := (exp_pos _).trans_le (length_lower j)
  have hq : (0:ℝ) < ((j:ℝ)+1)^2 := by positivity
  have hL' : ((j:ℝ)+1)^2 ≤ L j := by
    have hh := pow_le_pow_left₀ (show (0:ℝ) ≤ (j:ℝ)+1 by positivity) (add_one_le_exp (j:ℝ)) 2
    rw [← exp_nat_mul] at hh
    refine hh.trans ((exp_le_exp.mpr ?_).trans (length_lower j))
    push_cast
    nlinarith
  have hu : (trim j:ℝ) < 4*(L j:ℝ)/((j:ℝ)+1)^2+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hu' := (lt_div_iff₀ hq).mp (show (trim j:ℝ) - 1 < 4*(L j:ℝ)/((j:ℝ)+1)^2 by linarith)
  apply (div_le_div_iff₀ hL hq).mpr
  linarith

theorem loss_step {j : ℕ} (hj : 14000 ≤ j) :
    loss (j+1) ≤ 14/(j:ℝ) - 14/((j:ℝ)+1) := by
  have h : (14000:ℝ) ≤ j := by exact_mod_cast hj
  have hp : (0:ℝ) < j := by linarith
  have hB := (branching (j+1)).1
  rw [Nat.cast_succ] at hB
  have hs := pow_le_pow_left₀ (show (0:ℝ) ≤ ((j:ℝ)+1)/2+1 by positivity)
    (add_one_le_exp (((j:ℝ)+1)/2)) 2
  rw [← exp_nat_mul,show ((2:ℕ):ℝ)*(((j:ℝ)+1)/2) = (j:ℝ)+1 by push_cast; ring] at hs
  have hb : (0:ℝ) < B (j+1) := (exp_pos _).trans_le hB
  have he : 1/(B (j+1):ℝ) ≤ 4/((j:ℝ)+1)^2 := by
    apply (div_le_div_iff₀ hb (by positivity)).mpr
    nlinarith
  rw [loss,Nat.cast_succ]
  refine (add_le_add he le_rfl).trans ?_
  field_simp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

theorem partial_loss {J : ℕ} (hJ : 14000 ≤ J) (k : ℕ) :
    (∑ i ∈ range k, loss (J+i+1)) + 14/((J+k:ℕ):ℝ) ≤ 14/(J:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,← Nat.add_assoc,Nat.cast_succ]
    linarith [loss_step (j:=J+k) (by omega)]

theorem loss_tail {J : ℕ} (hJ : 14000 ≤ J) :
    Summable (fun k : ℕ => loss (J+k+1)) ∧ ∑' k : ℕ, loss (J+k+1) ≤ 1/1000 := by
  have h : (14000:ℝ) ≤ J := by exact_mod_cast hJ
  have hp : ∀ k : ℕ, 0 ≤ loss (J+k+1) := fun k => by unfold loss; positivity
  have hu : 14/(J:ℝ) ≤ 1/1000 := (div_le_iff₀ (by linarith : (0:ℝ) < J)).mpr (by linarith)
  have hf : ∀ k : ℕ, (∑ i ∈ range k, loss (J+i+1)) ≤ 1/1000 := by
    intro k
    have : 0 ≤ 14/((J+k:ℕ):ℝ) := by positivity
    linarith [partial_loss hJ k]
  exact ⟨summable_of_sum_range_le hp hf, Real.tsum_le_of_sum_range_le hp hf⟩

theorem density {J : ℕ} (hJ : 14000 ≤ J) {r : ℕ → ℝ} (hb : 1 ≤ r J)
    (hstep : ∀ j ≥ J, r j - (1/(B (j+1):ℝ) + 2*(trim j:ℝ)/(L j:ℝ)) ≤ r (j+1))
    (j : ℕ) (hj : J ≤ j) : 999/1000 ≤ r j := by
  have h : (14000:ℝ) ≤ J := by exact_mod_cast hJ
  have hu : 14/(J:ℝ) ≤ 1/1000 := (div_le_iff₀ (by linarith : (0:ℝ) < J)).mpr (by linarith)
  have hi : 1 - 14/(J:ℝ) + 14/(j:ℝ) ≤ r j := by
    induction j, hj using Nat.le_induction with
    | base => linarith
    | succ j hj ih =>
      have hs := loss_step (hJ.trans hj)
      rw [loss,Nat.cast_succ] at hs
      rw [Nat.cast_succ]
      linarith [hstep j hj,trim_cost (hJ.trans hj)]
  linarith [show 0 ≤ 14/(j:ℝ) by positivity]


/-- The count of retained anchors is truncated at zero before
multiplication, so this also holds for very small input rosters. -/
theorem normalize {b c x y s : ℕ} (hb : 1 ≤ b) (hc : 0 < c) (hx : x ≤ c)
    (hy : (b-1)*(x-2*s) ≤ y) :
    (x:ℝ)/c - (1/(b:ℝ) + 2*(s:ℝ)/c) ≤ (y:ℝ)/((b:ℝ)*c) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have hx' : (x:ℝ) ≤ c := by exact_mod_cast hx
  have hh : (x:ℝ) - 2*s ≤ ((x-2*s:ℕ):ℝ) := by
    have h : x ≤ x-2*s+2*s := by omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast h)
  have h := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hb')
  have h' : ((b:ℝ)-1)*((x-2*s:ℕ):ℝ) ≤ y := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub hb]
    exact_mod_cast hy
  have hb0 : (0:ℝ) < b := by linarith
  apply (le_div_iff₀ (by positivity)).mpr
  rw [sub_mul,add_mul,mul_comm (b:ℝ),← mul_assoc,div_mul_cancel₀ _ hc'.ne',
    mul_comm (c:ℝ),← mul_assoc,div_mul_cancel₀ _ hb0.ne',mul_comm (b:ℝ),← mul_assoc,
    div_mul_cancel₀ _ hc'.ne']
  linarith [Nat.cast_nonneg (α:=ℝ) s]

theorem roster_bound {J : ℕ} (hJ : 14000 ≤ J) {R : ℕ → ℕ} (hb : L J ≤ R J)
    (hu : ∀ j ≥ J, R j ≤ L j)
    (hstep : ∀ j ≥ J, (B (j+1)-1)*(R j-2*trim j) ≤ R (j+1))
    (j : ℕ) (hj : J ≤ j) : L j ≤ 2*R j := by
  have hL (i : ℕ) : (0:ℝ) < L i := (exp_pos _).trans_le (length_lower i)
  have hB (i : ℕ) : 1 ≤ B i := Nat.one_le_ceil_iff.mpr (exp_pos _)
  have h := density (r:=fun i => (R i:ℝ)/(L i:ℝ)) hJ
    ((one_le_div (hL J)).mpr (by exact_mod_cast hb))
    (fun i hi => by
      dsimp only
      rw [L,Nat.cast_mul]
      exact normalize (hB _) (Nat.cast_pos.mp (hL _)) (hu i hi) (hstep i hi)) j hj
  have h' := (le_div_iff₀ (hL j)).mp h
  exact_mod_cast (show (L j:ℝ) ≤ 2 * R j by linarith [hL j])

end PS.Recurrence
