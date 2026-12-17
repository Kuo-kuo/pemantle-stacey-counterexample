import PS.Dual

/-! Concrete constants for the one-arm construction. The expander condition
remains a genuine graph hypothesis. The inequalities include rounding losses. -/
open Finset Real
open scoped NNReal
noncomputable section
namespace PS.Scale
open Jump Middle Dual Clock

def mass (n : ℕ) := (n+3)/4
def topLevel (M : ℕ) := 99*M/100
def high (M : ℕ) := 98*M/100
def low (M : ℕ) := M/100
def half (M : ℕ) := M/2
def lam := exp (-20)
def q0 := exp (-970)

theorem exp_ten : (4000:ℝ) ≤ exp 10 := by
  have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 10/32+1 by norm_num)
    (add_one_le_exp (10/32)) 32
  rw [← exp_nat_mul, show ((32:ℕ):ℝ)*(10/32) = 10 by norm_num] at h
  exact le_trans (by norm_num) h

theorem constants {d : ℝ} (hd : exp 1000 ≤ d) :
    0 ≤ d ∧ 0 ≤ lam ∧ 0 < q0 ∧ q0 ≤ 1/4 ∧ 4000 ≤ d*lam*q0 := by
  have hq : 0 < q0 := exp_pos _
  have hl : 0 ≤ lam := (exp_pos _).le
  refine ⟨(exp_pos _).le.trans hd,hl,hq,?_,?_⟩
  · unfold q0
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 970])
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hl) hq.le)
    unfold lam q0
    rw [← exp_add,← exp_add,show (1000:ℝ) + -20 + -970 = 10 by norm_num]
    exact exp_ten

theorem levels {n M : ℕ} (hn : 10000 ≤ n) (hm : M = mass n) :
    1 < high M ∧ high M ≤ M ∧ 100*high M ≤ 99*M ∧ low M < high M ∧
    half M < high M ∧ M ≤ 2*half M+1 := by
  unfold mass at hm
  unfold high low half
  omega

theorem margin {n M : ℕ} (hn : 10000 ≤ n) (hm : M = mass n) :
    (M:ℝ) ≤ exp ((n:ℝ)/2) ∧
    226*(n:ℝ) ≤ 970*((high M - 1 - low M : ℕ):ℝ) ∧
    2*(n:ℝ) ≤ 970*((high M - 1 - half M : ℕ):ℝ) ∧
    (n:ℝ) ≤ 970*(low M:ℝ) := by
  unfold mass at hm
  unfold high low half
  refine ⟨?_,?_,?_,?_⟩
  · have hm' : (M:ℝ) ≤ n := by exact_mod_cast (show M ≤ n by omega)
    have hh := pow_le_pow_left₀ (show (0:ℝ) ≤ n/4+1 by positivity)
      (add_one_le_exp ((n:ℝ)/4)) 2
    rw [← exp_nat_mul, show ((2:ℕ):ℝ)*((n:ℝ)/4) = n/2 by push_cast; ring] at hh
    exact hm'.trans (le_trans (by nlinarith [sq_nonneg ((n:ℝ)/4-1)]) hh)
  · exact_mod_cast (show 226*n ≤ 970*(98*M/100-1-M/100) by omega)
  · exact_mod_cast (show 2*n ≤ 970*(98*M/100-1-M/2) by omega)
  · exact_mod_cast (show n ≤ 970*(M/100) by omega)

theorem err_small {n M : ℕ} (hn : 10000 ≤ n) (hm : M = mass n)
    {t u : ℝ≥0} (ht : (t:ℝ) ≤ exp (225*n)) (hu : (u:ℝ) = exp n) :
    err M (high M) (low M) (half M) q0 t u ≤ 5 * exp (-(n:ℝ)/2) := by
  obtain ⟨hm',hl,hh,hj⟩ := margin hn hm
  have h1 : (t:ℝ) * M * q0^(high M-1-low M) ≤ exp (-(n:ℝ)/2) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul ht hm' (Nat.cast_nonneg _) (exp_pos _).le)
      (pow_nonneg (exp_pos _).le _)) ?_
    rw [q0,← exp_add,← exp_nat_mul,← exp_add,exp_le_exp]
    linarith
  have h2 : 2 * (M:ℝ) / (u:ℝ) ≤ 2 * exp (-(n:ℝ)/2) := by
    rw [hu,mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine le_trans (div_le_div_of_nonneg_right hm' (exp_pos _).le) ?_
    rw [← exp_sub,exp_le_exp]; linarith
  have h3 : q0^low M ≤ exp (-(n:ℝ)/2) := by
    rw [q0,← exp_nat_mul,exp_le_exp]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h4 : (u:ℝ)*M*q0^(high M-1-half M) ≤ exp (-(n:ℝ)/2) := by
    rw [hu]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm' (exp_pos _).le) (pow_nonneg (exp_pos _).le _)) ?_
    rw [q0,← exp_add,← exp_nat_mul,← exp_add,exp_le_exp]
    linarith
  unfold err
  linarith

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {n : ℕ} {c : ℝ≥0} {d : ℝ}

theorem scale_ignite (hn : 10000 ≤ n) (hm : Fintype.card V = mass n)
    (hex : Expansion G d) (hd : exp 1000 ≤ d) (hc : (c:ℝ) = capacity V lam) (x : V) :
    1/2 ≤ mix (c*(8*Fintype.card V))
      (fun j => upper G lam c (high (Fintype.card V)) j {x}) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := constants hd
  obtain ⟨hK,hk,h99,_⟩ := levels hn hm
  have hp : 0 < (c:ℝ) := by
    rw [hc,capacity]
    have : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  exact single_ignition h2 hp hc.ge h3 h4 (bias_of_expansion hex h99 h1 h2 h3.le h5) hk hK x

theorem scale_bridge (hn : 10000 ≤ n) (hm : Fintype.card V = mass n)
    (hex : Expansion G d) (hd : exp 1000 ≤ d) (hc : (c:ℝ) = capacity V lam)
    {t s u : ℝ≥0} (ht : (t:ℝ) ≤ exp (225*n)) (hs : (s:ℝ) ≤ exp (225*n))
    (hu : (u:ℝ) = exp n) (A B : Finset V)
    (ha : high (Fintype.card V) ≤ A.card) (hb : high (Fintype.card V) ≤ B.card) :
    window G lam c t (window G lam c u (window G lam c u
      (window G lam c s (fun X => miss X B)))) A ≤ exp (-(n:ℝ)/4) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := constants hd
  obtain ⟨hK,hk,h99,hj,hH,hM⟩ := levels hn hm
  have hp : 0 < (c:ℝ) := by
    rw [hc,capacity]
    have : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hU : 0 < (u:ℝ) := hu.symm ▸ exp_pos _
  refine (bridge_expander hex h99 h1 h2 hp hc h3 (by linarith) h5 hj hH hM t s hU hU A B ha hb).trans ?_
  have hn' : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have h10 : (10:ℝ) ≤ exp ((n:ℝ)/4) := by linarith [add_one_le_exp ((n:ℝ)/4)]
  have h := mul_le_mul_of_nonneg_right h10 (exp_pos (-(n:ℝ)/2)).le
  rw [← exp_add,show (n:ℝ)/4 + -(n:ℝ)/2 = -(n:ℝ)/4 by ring] at h
  exact (add_le_add (err_small hn hm ht hu) (err_small hn hm hs hu)).trans (by linarith)

theorem holding_margin {M : ℕ} (hn : 10000 ≤ n) (hm : M = mass n) :
    (8:ℝ)*M*M*q0^(topLevel M-1-(high M-1)) ≤ 1/8 := by
  have h1 := (margin hn hm).1
  have h2 : 2*(n:ℝ) ≤ 970*((topLevel M-1-(high M-1) : ℕ):ℝ) := by
    unfold mass at hm
    unfold topLevel high
    exact_mod_cast (show 2*n ≤ 970*(99*M/100-1-(98*M/100-1)) by omega)
  have hh : (M:ℝ)*M*q0^(topLevel M-1-(high M-1)) ≤ exp (-(n:ℝ)) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h1 (Nat.cast_nonneg _) (exp_pos _).le) (pow_nonneg (exp_pos _).le _)) ?_
    rw [q0,← exp_add,← exp_nat_mul,← exp_add,exp_le_exp]
    linarith
  rw [mul_assoc 8,mul_assoc 8]
  have hn' : (10000:ℝ) ≤ n := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  rw [exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (exp_pos _)).mpr (by linarith [add_one_le_exp n])

/-- Deterministic endpoint version. There is no random time in this event.
Here high = floor(0.98 M), topLevel = floor(0.99 M). -/
theorem fixed_ignition (hn : 10000 ≤ n) (hm : Fintype.card V = mass n)
    (hex : Expansion G d) (hd : exp 1000 ≤ d) (hc : (c:ℝ) = capacity V lam) (x : V) :
    window G lam c (8*Fintype.card V) (small V (high (Fintype.card V)-1)) {x} ≤ 1/2 := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := constants hd
  obtain ⟨hK,hk,_⟩ := levels hn hm
  have hM : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < (c:ℝ) := by rw [hc,capacity]; positivity
  have hu : 0 < ((8 * Fintype.card V : ℝ≥0):ℝ) := by
    simp only [NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast]; positivity
  have h99 : 100*topLevel (Fintype.card V) ≤ 99*Fintype.card V := by unfold topLevel; omega
  have htop : high (Fintype.card V)-1 < topLevel (Fintype.card V) := by
    unfold high topLevel at *
    omega
  have hb := bias_of_expansion hex h99 h1 h2 h3.le h5
  have ht := late_window h2 hp hc.ge h3 (by linarith) htop hb (by omega) hu {x}
    (show 1 ≤ ({x}:Finset V).card by simp)
  rw [pow_one,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast] at ht
  have he : 2 * (Fintype.card V:ℝ) / (8 * Fintype.card V) = 1/4 := by field_simp; ring
  have hq : q0 ≤ 1/8 := by
    rw [q0,exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 970])
  linarith [holding_margin hn hm]

end PS.Scale
