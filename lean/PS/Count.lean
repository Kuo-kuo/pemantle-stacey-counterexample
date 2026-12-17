import PS.Trials
import PS.Recurrence

/-! Explicit trial counts for the one-arm model, avoiding asymptotic notation.
The large starting level here concerns the trial count only. -/
open Real
open scoped NNReal
noncomputable section
namespace PS.Count
open Scale Trials Jump

def width (j : ℕ) : ℝ := 1 / ((j:ℝ)-1)^8 - 1 / (j:ℝ)^8
def shortcut (j : ℕ) : ℝ :=
  exp (-width j) * (1 - exp (-(lam * width j / ((j:ℝ)+2))))^(j+2)
def gap (n : ℕ) := 20*n + 16*mass n + 10
def attempts (j n L : ℕ) := L / (j^2 * gap n)

variable {j n L : ℕ}

theorem width_bounds (hj : 2 ≤ j) :
    1 / (j:ℝ)^16 ≤ width j ∧ width j ≤ 1 := by
  have h : (2:ℝ) ≤ j := by exact_mod_cast hj
  have h1 : (1:ℝ) ≤ (j:ℝ)-1 := by linarith
  have ht : (1:ℝ) ≤ ((j:ℝ)-1)^8 := one_le_pow₀ h1
  have h0 : 0 < (j:ℝ) := by linarith
  have he : ((j:ℝ)-1)^8 + 1 ≤ (j:ℝ)^8 := by
    rw [← Nat.cast_one (R:=ℝ), ← Nat.cast_sub (by omega : 1 ≤ j)]
    exact_mod_cast (show (j-1)^8 + 1 ≤ j^8 from
      Nat.succ_le_of_lt (Nat.pow_lt_pow_left (by omega) (by decide)))
  unfold width
  refine ⟨?_, (sub_le_self _ (by positivity)).trans (one_div_le_one_div_of_le
    (by norm_num : (0:ℝ) < 1) ht |>.trans (by norm_num))⟩
  have hm : ((j:ℝ)-1)^8 * (j:ℝ)^8 ≤ (j:ℝ)^16 := by
    rw [show 16 = 8 + 8 by rfl, pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hp : 0 < ((j:ℝ)-1)^8 := by linarith
  rw [div_sub_div _ _ hp.ne' (by positivity : (j:ℝ)^8 ≠ 0)]
  exact (one_div_le_one_div_of_le (by positivity) hm).trans
    (div_le_div_of_nonneg_right (by linarith) (by positivity))

theorem exp_large {x : ℝ} (hx : 1000000000000 ≤ x) :
    x+2 ≤ exp (x/100000) := by
  have h := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ x/200000+1)
    (add_one_le_exp (x/200000)) 2
  rw [← exp_nat_mul,show ((2:ℕ):ℝ)*(x/200000) = x/100000 by push_cast; ring] at h
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ x)]) h

theorem lam_bound : lam ≤ 1/100 := by
  unfold lam
  rw [exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    ((by norm_num : (100:ℝ) ≤ 4000).trans (exp_ten.trans (exp_le_exp.mpr (by norm_num))))

theorem shortcut_bounds (hj : 1000000000000 ≤ j) (hn : j^2 ≤ 450*n) :
    exp (-(n:ℝ)/4) ≤ shortcut j ∧ shortcut j ≤ 1 := by
  have hj' : (1000000000000:ℝ) ≤ j := by exact_mod_cast hj
  have hn' : (j:ℝ)^2 ≤ 450*n := by exact_mod_cast hn
  have hj0 : 0 < (j:ℝ) := by linarith
  obtain ⟨hw,hw'⟩ := width_bounds (j:=j) (by omega)
  have hwe : exp (-16*((j:ℝ)/100000)) ≤ width j := by
    refine le_trans ?_ hw
    rw [neg_mul,exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [show (16:ℝ) = ((16:ℕ):ℝ) by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ hj0.le ((le_add_of_nonneg_right (by norm_num)).trans
      (exp_large hj')) _
  have hl : 0 < lam := exp_pos _
  let x := lam * width j / ((j:ℝ)+2)
  have hx : exp (-20-17*((j:ℝ)/100000)) ≤ x := by
    have hden : (j:ℝ)+2 ≤ exp ((j:ℝ)/100000) := exp_large hj'
    refine le_trans (b:=exp (-20)*exp (-16*((j:ℝ)/100000))/exp ((j:ℝ)/100000)) ?_
      (div_le_div₀ (mul_nonneg hl.le ((exp_pos _).le.trans hwe))
        (mul_le_mul_of_nonneg_left hwe hl.le) (by positivity) hden)
    rw [← exp_add,← exp_sub,exp_le_exp]
    linarith
  have hx' : x ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < j+2)).mpr
    linarith [mul_le_of_le_one_right hl.le hw', lam_bound]
  have hprob : exp (-21-17*((j:ℝ)/100000)) ≤ 1 - exp (-x) := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp x) (exp_pos (-x)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at h
    refine le_trans (b:=exp (-20-17*((j:ℝ)/100000))*exp (-1)) ?_
      ((mul_le_mul hx (exp_le_exp.mpr (by linarith : (-1:ℝ) ≤ -x))
        (exp_pos _).le ((exp_pos _).le.trans hx)).trans (by linarith))
    rw [← exp_add,exp_le_exp]
    linarith
  unfold shortcut
  refine ⟨?_,?_⟩
  · refine le_trans ?_ (mul_le_mul (exp_le_exp.mpr (by linarith : (-1:ℝ) ≤ -width j))
      (pow_le_pow_left₀ (exp_pos _).le hprob (j+2)) (by positivity) (exp_pos _).le)
    rw [← exp_nat_mul,← exp_add,exp_le_exp]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hj' hj0.le]
  · have hw0 := (exp_pos _).le.trans hwe
    exact mul_le_one₀ (exp_le_one_iff.mpr (neg_nonpos.mpr hw0))
      (pow_nonneg ((exp_pos _).le.trans hprob) _)
      (pow_le_one₀ ((exp_pos _).le.trans hprob) (sub_le_self 1 (exp_pos _).le))

theorem attempts_lower (hj : 1000000000000 ≤ j) (hn : j^2 ≤ 450*n)
    (hL : exp (225*n - 226 - (j:ℝ)) ≤ L) :
    exp (225*n - (n:ℝ)/4) ≤ attempts j n L := by
  have hj' : (1000000000000:ℝ) ≤ j := by exact_mod_cast hj
  have hn' : (j:ℝ)^2 ≤ 450*n := by exact_mod_cast hn
  have hj0 : 0 < (j:ℝ) := by linarith
  have hlarge : 1000000000000 + (j:ℝ) ≤ (n:ℝ)/8 := by
    nlinarith [mul_le_mul_of_nonneg_right hj' hj0.le]
  have hn0 : (1000000000000:ℝ) ≤ n := by linarith
  have hg : (gap n:ℝ) ≤ 50*n := by
    have hn1 : (1:ℝ) ≤ n := by linarith
    have hn2 : 1 ≤ n := by exact_mod_cast hn1
    exact_mod_cast (show gap n ≤ 50*n by unfold gap mass; omega)
  let D := j^2 * gap n
  have hD0 : 0 < D := by unfold D gap; have : 0 < j := (by omega); positivity
  have hd : (2:ℝ)*D ≤ exp ((n:ℝ)/8) := by
    have hb := exp_large hn0
    have h1 : (45000:ℝ) ≤ exp ((n:ℝ)/100000) := by linarith
    have h2 : (n:ℝ) ≤ exp ((n:ℝ)/100000) := by linarith
    calc
      _ ≤ 2 * (450*n * (50*(n:ℝ))) := by
        unfold D
        push_cast
        exact mul_le_mul_of_nonneg_left (mul_le_mul hn' hg (by positivity)
          (by positivity)) (by norm_num)
      _ = 45000*(n:ℝ)*n := by ring
      _ ≤ exp ((n:ℝ)/100000) * exp ((n:ℝ)/100000) * exp ((n:ℝ)/100000) :=
        mul_le_mul (mul_le_mul h1 h2 (by positivity) (exp_pos _).le) h2
          (by positivity) (by positivity)
      _ ≤ _ := by rw [← exp_add,← exp_add,exp_le_exp]; linarith
  let X := exp (225*n - (n:ℝ)/4)
  have hx : 1 ≤ X := one_le_exp_iff.mpr (by linarith)
  have hxD : (X + 1)*D ≤ (L:ℝ) := by
    calc
      _ ≤ X * (2 * (D:ℝ)) := by nlinarith [Nat.cast_nonneg (α:=ℝ) D]
      _ ≤ X * exp ((n:ℝ)/8) := mul_le_mul_of_nonneg_left hd (exp_pos _).le
      _ ≤ _ := by refine le_trans ?_ hL; unfold X; rw [← exp_add,exp_le_exp]; linarith
  have hfloor : (L:ℝ) < ((L / D : ℕ) + 1 : ℝ) * D := by
    exact_mod_cast (show L < (L / D + 1) * D by
      rw [add_mul,one_mul,Nat.mul_comm (L / D)]; have := Nat.mod_lt L hD0; have := Nat.mod_add_div L D; omega)
  have h := lt_of_le_of_lt hxD hfloor
  have h' := lt_of_mul_lt_mul_right h (Nat.cast_nonneg (α:=ℝ) D)
  change X ≤ ((L / D : ℕ):ℝ)
  linarith

theorem hcount (hj : 1000000000000 ≤ j) (hn : j^2 ≤ 450*n)
    (hL : exp (225*n - 226 - (j:ℝ)) ≤ L) :
    exp (4*n) ≤ (attempts j n L:ℝ) * (shortcut j * exp (-(220+10*lam)*n) / 2) := by
  have hj' : (1000000000000:ℝ) ≤ j := by exact_mod_cast hj
  have hn' : (j:ℝ)^2 ≤ 450*n := by exact_mod_cast hn
  have hn0 : (10:ℝ) ≤ n := by nlinarith [sq_nonneg ((j:ℝ)-1)]
  have ha := (shortcut_bounds hj hn).1
  have hm := attempts_lower hj hn hL
  rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine le_trans (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp ((n:ℝ)/10)] :
    (2:ℝ) ≤ exp ((n:ℝ)/10)) (exp_pos _).le) ?_
  refine le_trans ?_ (mul_le_mul hm (mul_le_mul_of_nonneg_right ha (exp_pos _).le)
    (by positivity) (by positivity))
  rw [← exp_add,← exp_add,← exp_add, exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right lam_bound (Nat.cast_nonneg (α:=ℝ) n)]

open Recurrence (length_lower)

theorem length_ratio (j : ℕ) :
    (Recurrence.L j : ℝ) ≤ exp ((j:ℝ)+1)*Recurrence.L (j-1) := by
  cases j with
  | zero => simp [Recurrence.L,one_le_exp_iff]
  | succ k =>
    rw [Recurrence.L,Recurrence.B,Nat.cast_mul,Nat.succ_sub_one,Nat.cast_add,Nat.cast_one]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [exp_add ((k:ℝ)+1)]
    have he := Nat.ceil_lt_add_one (exp_pos ((k:ℝ)+1)).le
    have ht : 1 ≤ exp ((k:ℝ)+1) := one_le_exp_iff.mpr (by positivity)
    nlinarith [add_one_le_exp 1]

theorem level_exists (j : ℕ) : ∃ k : ℕ, (Recurrence.L j:ℝ) ≤ exp (225*k) := by
  refine ⟨Recurrence.L j, ?_⟩
  linarith [add_one_le_exp (225*(Recurrence.L j:ℝ)),Nat.cast_nonneg (α:=ℝ) (Recurrence.L j)]

/-- Least nonnegative integer whose exponential covers the block,
equivalently the ceiling of log(Recurrence.L j)/225. -/
def level (j : ℕ) := Nat.find (level_exists j)

theorem level_upper (j : ℕ) : (Recurrence.L j:ℝ) ≤ exp (225*level j) :=
  Nat.find_spec (level_exists j)

theorem level_lower (j : ℕ) : j^2 ≤ 450*level j := by
  have h := exp_le_exp.mp ((length_lower j).trans (level_upper j))
  exact_mod_cast (show (j:ℝ)^2 ≤ 450*level j by linarith)

theorem previous_length (j : ℕ) :
    exp (225*level j - 226 - (j:ℝ)) ≤ Recurrence.L (j-1) := by
  by_cases hj : level j = 0
  · refine le_trans ?_ (length_lower (j-1))
    rw [hj,Nat.cast_zero,exp_le_exp]
    linarith [sq_nonneg (((j-1:ℕ):ℝ)),Nat.cast_nonneg (α:=ℝ) j]
  have hm : exp (225*((level j-1:ℕ):ℝ)) < Recurrence.L j :=
    lt_of_not_ge (Nat.find_min (level_exists j)
      (show level j-1 < level j by omega))
  rw [Nat.cast_sub (by omega : 1 ≤ level j), Nat.cast_one] at hm
  apply le_of_mul_le_mul_left _ (exp_pos ((j:ℝ)+1))
  rw [← exp_add]
  exact le_trans (exp_le_exp.mpr (by linarith)) (hm.le.trans (length_ratio j))

theorem concrete_count (hj : 1000000000000 ≤ j) :
    exp (4*level j) ≤ (attempts j (level j) (Recurrence.L (j-1)):ℝ) *
      (shortcut j * exp (-(220+10*lam)*level j) / 2) :=
  hcount hj (level_lower j) (previous_length j)

theorem level_ge (hj : 450 ≤ j) : j ≤ level j := by
  have h := level_lower j
  nlinarith

theorem level_strict (hj : 225 ≤ j) : level j < level (j+1) := by
  have he := level_upper (j+1)
  rw [Recurrence.L,Recurrence.B,Nat.cast_mul,Nat.cast_succ] at he
  have h := (mul_le_mul_of_nonneg_right (Nat.le_ceil (exp ((j:ℝ)+1)))
    (Nat.cast_nonneg (α:=ℝ) (Recurrence.L j))).trans he
  have hj' : (225:ℝ) ≤ j := by exact_mod_cast hj
  have h' : exp 225 * (Recurrence.L j:ℝ) < exp (225*level (j+1)) := by
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right (exp_lt_exp.mpr (by linarith))
      (lt_of_lt_of_le (exp_pos _) (length_lower j))) h
  have hpos : 1 ≤ level (j+1) := by
    by_contra hc
    rw [show level (j+1) = 0 by omega,Nat.cast_zero,mul_zero,exp_zero] at h'
    have hm : 1 ≤ (Recurrence.L j:ℝ) := (one_le_exp_iff.mpr (by positivity)).trans (length_lower j)
    exact (not_lt_of_ge (one_le_mul_of_one_le_of_one_le
      (one_le_exp_iff.mpr (by norm_num)) hm)) h'
  have hk : level j ≤ level (j+1)-1 := by
    apply Nat.find_min'
    apply le_of_mul_le_mul_left _ (exp_pos 225)
    rw [← exp_add,Nat.cast_sub hpos,Nat.cast_one]
    exact h'.le.trans (exp_le_exp.mpr (by linarith))
  omega

theorem concrete_bridge {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : ℝ≥0} {d : ℝ}
    (hj : 1000000000000 ≤ j) (hm : Fintype.card V = mass (level j))
    (hex : Expansion G d) (hd : exp 1000 ≤ d) (hc : (c:ℝ) = capacity V lam)
    (x : V) {t s : ℕ → ℝ≥0} {u : ℝ≥0}
    (ht : ∀ i < attempts j (level j) (Recurrence.L (j-1)), (t i:ℝ) ≤ Recurrence.L j)
    (hs : ∀ i < attempts j (level j) (Recurrence.L (j-1)), (s i:ℝ) ≤ Recurrence.L j)
    (hu : (u:ℝ) = exp (level j)) :
    twoSides G c x (attempts j (level j) (Recurrence.L (j-1))) (lane (shortcut j) (level j))
      t s u ≤ exp (-(level j:ℝ)/5) := by
  have hn : 10000 ≤ level j := (show 10000 ≤ j by omega).trans (level_ge (by omega))
  obtain ⟨ha,ha'⟩ := shortcut_bounds hj (level_lower j)
  exact (trial_bridge hn hm hex hd hc ((exp_pos _).le.trans ha) ha' x
    (fun i hi => (ht i hi).trans (level_upper j))
    (fun i hi => (hs i hi).trans (level_upper j)) hu (concrete_count hj)).trans
    (bridge_decay hn)

theorem attempts_pos (hj : 1000000000000 ≤ j) :
    0 < attempts j (level j) (Recurrence.L (j-1)) :=
  Nat.cast_pos (α:=ℝ) |>.mp ((exp_pos _).trans_le
    (attempts_lower hj (level_lower j) (previous_length j)))

/-- Allow one unit for the short windows, ten n units for traversal and
eight M units for growth. Each selected interval has this much room at
both sides, even if adjacent trials use opposite orientations. -/
theorem gap_separates (n x y : ℕ) (h : x + gap n ≤ y) :
    x + (1 + 10*n + 8*mass n) < y - (1 + 10*n + 8*mass n) := by
  unfold gap at h
  omega

end PS.Count
