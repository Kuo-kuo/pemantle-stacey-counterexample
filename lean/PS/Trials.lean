import PS.Scale

/-! The finite product experiment for two fixed lists, scanned from the
two ends. This computes the law given a fresh family of trials. Realizing
these conditional laws inside a shared infinite diagram is separate. -/
open Real Finset ProbabilityTheory
open scoped NNReal Classical
noncomputable section
namespace PS.Trials
open Jump Middle Dual Scale

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {c : ℝ≥0}
variable {n m : ℕ} {d a : ℝ}

def lane (a : ℝ) (n : ℕ) := a * (exp (-2) * (1-exp (-lam)))^(10*n)

theorem lane_valid (ha : 0 ≤ a) (ha' : a ≤ 1) (n : ℕ) :
    0 ≤ lane a n ∧ lane a n ≤ 1 := by
  have h : 0 ≤ lam := (exp_pos _).le
  have hh := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr h))
  have he : exp (-2) * (1-exp (-lam)) ≤ 1 :=
    (mul_le_of_le_one_right (exp_pos _).le (sub_le_self 1 (exp_pos _).le)).trans
      (exp_le_one_iff.mpr (by norm_num))
  have hp := mul_nonneg (exp_pos (-2)).le hh
  exact ⟨mul_nonneg ha (pow_nonneg hp _),
    (mul_le_of_le_one_right ha (pow_le_one₀ hp he)).trans ha'⟩

theorem lane_lower (ha : 0 ≤ a) (n : ℕ) :
    a * exp (-(220+10*lam)*n) ≤ lane a n := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp lam) (exp_pos (-lam)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at h
  have hl : lam * exp (-lam) ≤ 1-exp (-lam) := by linarith
  have hb : exp (-22-lam) ≤ exp (-2) * (1-exp (-lam)) := by
    rw [show (-22-lam : ℝ) = -2 + (-20 + -lam) by ring,exp_add,exp_add]
    exact mul_le_mul_of_nonneg_left hl (exp_pos _).le
  have hc := pow_le_pow_left₀ (exp_pos _).le hb (10*n)
  rw [← exp_nat_mul,show ((10*n:ℕ):ℝ) * (-22-lam) = -(220+10*lam)*n by push_cast; ring] at hc
  exact mul_le_mul_of_nonneg_left hc ha

def hit (G : SimpleGraph V) (c : ℝ≥0) (x : V) (p : ℝ) (A : Finset V) :=
  if high (Fintype.card V) ≤ A.card then
    p * window G lam c (8*Fintype.card V) (point A) {x}
  else 0

theorem hit_mass (hn : 10000 ≤ n) (hm : Fintype.card V = mass n)
    (hex : Expansion G d) (hd : exp 1000 ≤ d) (hc : (c:ℝ) = capacity V lam)
    (x : V) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (∀ A, 0 ≤ hit G c x p A) ∧ p/2 ≤ ∑ A, hit G c x p A ∧ ∑ A, hit G c x p A ≤ 1 := by
  have hr := (constants hd).2.1
  have hk := levels hn hm
  have hpos : 0 < (c:ℝ) := by
    rw [hc,capacity]
    have : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  let T : ℝ≥0 := 8*Fintype.card V
  let f := small V (high (Fintype.card V)-1)
  have he : (∑ A, hit G c x p A) = p * (1-window G lam c T f {x}) := by
    have h1 := window_one G lam hpos T {x}
    rw [window_kernel hr hpos hc.ge] at h1
    simp only [mul_one] at h1
    rw [← h1,window_kernel hr hpos hc.ge G T f,← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro A _
    dsimp only [f,T]
    unfold hit small
    split_ifs <;> first | omega | ring
  refine ⟨?_,?_⟩
  · intro A
    unfold hit
    split
    · exact mul_nonneg hp (window_unit (G:=G) hr hpos hc.ge (point_unit A) T {x}).1
    · exact le_rfl
  rw [he]
  have h1 : window G lam c T f {x} ≤ 1/2 := fixed_ignition hn hm hex hd hc x
  have h0 := (window_unit (G:=G) hr hpos hc.ge (small_unit V (high (Fintype.card V)-1)) T {x}).1
  refine ⟨?_,(mul_le_of_le_one_right hp (sub_le_self 1 h0)).trans hp'⟩
  linarith [mul_le_mul_of_nonneg_left h1 hp]

def reject (w : Finset V → ℝ) := 1 - ∑ A, w A

/-- Ignore trials after the first success. The argument F is a failure
probability contingent on its index and output set. -/
def scan (w : Finset V → ℝ) (m : ℕ) (F : ℕ → Finset V → ℝ) :=
  reject w ^ m + ∑ i ∈ range m, reject w ^ i * ∑ A, w A * F i A

omit [DecidableEq V] in
theorem scan_bound {w : Finset V → ℝ} (hw : ∀ A, 0 ≤ w A) (h1 : ∑ A, w A ≤ 1)
    {F : ℕ → Finset V → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i < m, ∀ A, 0 < w A → F i A ≤ b) :
    scan w m F ≤ reject w ^ m + b := by
  have hr : 0 ≤ reject w := sub_nonneg.mpr h1
  unfold scan
  refine add_le_add le_rfl (le_trans (b := ∑ i ∈ range m, reject w ^ i * ∑ A, w A * b) ?_ ?_)
  · apply sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr i)
    apply sum_le_sum
    intro A _
    rcases (hw A).eq_or_lt with he|hp
    · rw [← he,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (h i (mem_range.mp hi) A hp) hp.le
  · rw [← sum_mul,← sum_mul,← mul_assoc,show (∑ A, w A) = 1 - reject w by unfold reject; ring,
        geom_sum_mul_neg]
    exact mul_le_of_le_one_left hb (sub_le_self 1 (pow_nonneg hr m))

def twoSides (G : SimpleGraph V) (c : ℝ≥0) (x : V) (m : ℕ) (p : ℝ)
    (t s : ℕ → ℝ≥0) (u : ℝ≥0) :=
  scan (hit G c x p) m (fun i A =>
    scan (hit G c x p) m (fun j B =>
      window G lam c (t i) (window G lam c u (window G lam c u
        (window G lam c (s j) (fun X => miss X B)))) A))

theorem hit_size (x : V) {p : ℝ} (A : Finset V) (h : 0 < hit G c x p A) :
    high (Fintype.card V) ≤ A.card := by
  by_contra hn
  simp [hit,hn] at h

theorem trial_bridge (hn : 10000 ≤ n) (hm : Fintype.card V = mass n)
    (hex : Expansion G d) (hd : exp 1000 ≤ d) (hc : (c:ℝ) = capacity V lam)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (x : V) {t s : ℕ → ℝ≥0} {u : ℝ≥0}
    (ht : ∀ i < m, (t i:ℝ) ≤ exp (225*n)) (hs : ∀ j < m, (s j:ℝ) ≤ exp (225*n))
    (hu : (u:ℝ) = exp n)
    (hcount : exp (4*n) ≤ (m:ℝ) * (a * exp (-(220+10*lam)*n) / 2)) :
    twoSides G c x m (lane a n) t s u ≤ 2*exp (-exp (4*n)) + exp (-(n:ℝ)/4) := by
  let w := hit G c x (lane a n)
  obtain ⟨hp,hp'⟩ := lane_valid ha ha' n
  obtain ⟨hw,hl,h1⟩ := hit_mass hn hm hex hd hc x hp hp'
  have hr : 0 ≤ reject w := sub_nonneg.mpr h1
  have hpow : reject w ^ m ≤ exp (-exp (4*n)) := by
    have hb : reject w ≤ exp (-(∑ A, w A)) := by
      unfold reject
      linarith [add_one_le_exp (-(∑ A, w A))]
    refine (pow_le_pow_left₀ hr hb m).trans ?_
    rw [← exp_nat_mul,exp_le_exp,mul_neg,neg_le_neg_iff]
    refine hcount.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact (div_le_div_of_nonneg_right (lane_lower ha n) (by norm_num : (0:ℝ) ≤ 2)).trans hl
  unfold twoSides
  refine le_trans (scan_bound hw h1
    (b:=reject w ^ m + exp (-(n:ℝ)/4))
    (add_nonneg (pow_nonneg hr _) (exp_pos _).le) ?_) ?_
  · intro i hi A hA
    refine scan_bound hw h1 (exp_pos _).le ?_
    intro j hj B hB
    exact scale_bridge hn hm hex hd hc (ht i hi) (hs j hj) hu A B
      (hit_size x A hA) (hit_size x B hB)
  · change reject w ^ m + (reject w ^ m + exp (-(n:ℝ)/4)) ≤ _
    linarith

theorem bridge_decay (hn : 10000 ≤ n) :
    2 * exp (-exp (4*n)) + exp (-(n:ℝ)/4) ≤ exp (-(n:ℝ)/5) := by
  have hn' : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have h : exp (-exp (4*n)) ≤ exp (-(n:ℝ)/4) :=
    exp_le_exp.mpr (by linarith [add_one_le_exp (4*n)])
  have h3 : (3:ℝ) ≤ exp ((n:ℝ)/20) := by linarith [add_one_le_exp ((n:ℝ)/20)]
  have hh := mul_le_mul_of_nonneg_right h3 (exp_pos (-(n:ℝ)/4)).le
  rw [← exp_add,show (n:ℝ)/20 + -(n:ℝ)/4 = -(n:ℝ)/5 by ring] at hh
  linarith

end PS.Trials
