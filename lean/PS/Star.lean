import PS.Scale

/-! A finite witness for the base star in ONE_ARM §5. The bits record absence
of a recovery or presence of an arrow. The hub needs both end windows clear.
A leaf needs no recovery in the unit interval and one arrow in each direction
in the appropriate end window. This computes a sufficient event, not every
possible return. Identifying the bits with a common diagram is separate. -/
open Real Finset
open scoped Classical
noncomputable section
namespace PS.Star

def bitMass (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

def arrow (r δ : ℝ) := 1 - exp (-(r*δ))

abbrev Leaf := Bool × Bool × Bool
abbrev Hub := Bool × Bool
abbrev Outcome (Z : ℕ) := Hub × (Fin Z → Leaf)

def hubMass (δ : ℝ) (b : Hub) :=
  bitMass (exp (-δ)) b.1 * bitMass (exp (-δ)) b.2

def leafMass (r δ : ℝ) (b : Leaf) :=
  bitMass (exp (-1)) b.1 * bitMass (arrow r δ) b.2.1 * bitMass (arrow r δ) b.2.2

def weight (r δ : ℝ) {Z : ℕ} (b : Outcome Z) :=
  hubMass δ b.1 * ∏ i, leafMass r δ (b.2 i)

def Good {Z : ℕ} (b : Outcome Z) : Prop :=
  b.1 = (true,true) ∧ ∃ i, b.2 i = (true,true,true)

def leaf (r δ : ℝ) := exp (-1) * (arrow r δ)^2

def witness (r δ : ℝ) (Z : ℕ) :=
  exp (-2*δ) * (1 - (1 - leaf r δ)^Z)

theorem bit_sum (p : ℝ) : ∑ b, bitMass p b = 1 := by
  simp [Fintype.sum_bool,bitMass]

theorem hub_sum (δ : ℝ) : ∑ b, hubMass δ b = 1 := by
  simp only [Fintype.sum_prod_type,hubMass,← mul_sum,bit_sum,mul_one]

theorem leaf_sum (r δ : ℝ) : ∑ b, leafMass r δ b = 1 := by
  simp only [Fintype.sum_prod_type,leafMass,← mul_sum,bit_sum,mul_one]

theorem family_sum (Z : ℕ) (w : Leaf → ℝ) :
    (∑ x : Fin Z → Leaf, ∏ i, w (x i)) = (∑ a, w a)^Z := by
  simpa using (Fintype.prod_sum (fun (_ : Fin Z) (a : Leaf) => w a)).symm

theorem weight_sum (r δ : ℝ) (Z : ℕ) :
    ∑ b : Outcome Z, weight r δ b = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [weight,← mul_sum,family_sum,leaf_sum,one_pow,mul_one,hub_sum]

theorem leaf_miss (r δ : ℝ) (Z : ℕ) :
    (∑ x : Fin Z → Leaf, if ∃ i, x i = (true,true,true) then 0
      else ∏ i, leafMass r δ (x i)) = (1 - leaf r δ)^Z := by
  let w : Leaf → ℝ := fun a => if a = (true,true,true) then 0 else leafMass r δ a
  have hw : ∑ a, w a = 1 - leaf r δ := by
    have h : w = fun a => leafMass r δ a -
        (if a = (true,true,true) then leafMass r δ a else 0) := by
      funext a
      by_cases ha : a = (true,true,true) <;> simp [w,ha]
    rw [h,sum_sub_distrib,leaf_sum]
    simp [leafMass,bitMass,leaf,pow_two,mul_assoc]
  rw [← hw,← family_sum]
  apply sum_congr rfl
  intro x _
  split
  · next h =>
      obtain ⟨i,hi⟩ := h
      exact (prod_eq_zero (mem_univ i) (by simp [w,hi])).symm
  · next h =>
      apply prod_congr rfl
      intro i _
      simp [w,show x i ≠ (true,true,true) from fun e => h ⟨i,e⟩]

theorem good_mass (r δ : ℝ) (Z : ℕ) :
    (∑ b : Outcome Z, if Good b then weight r δ b else 0) = witness r δ Z := by
  rw [Fintype.sum_prod_type,sum_eq_single (true,true)]
  · have hh : hubMass δ (true,true) = exp (-2*δ) := by
      simp [hubMass,bitMass,← exp_add,show -δ + -δ = -2 * δ by ring]
    unfold witness
    rw [← hh,← leaf_miss, mul_sub,mul_one,mul_sum]
    have hv := family_sum Z (leafMass r δ)
    rw [leaf_sum,one_pow] at hv
    conv_rhs => lhs; rw [← mul_one (hubMass δ (true,true)),← hv,mul_sum]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : ∃ i, x i = (true,true,true) <;> simp [Good,weight,h]
  · intro b _ hb
    simp [Good,hb]
  · simp

variable {r δ ε : ℝ}

theorem arrow_bounds (hr : 0 < r) (hδ : 0 < δ) :
    0 < arrow r δ ∧ arrow r δ < 1 := by
  exact ⟨sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hr hδ))),
    sub_lt_self _ (exp_pos _)⟩

theorem bit_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (b : Bool) :
    0 ≤ bitMass p b := by
  unfold bitMass
  split
  · exact hp
  · exact sub_nonneg.mpr hp'

theorem weight_nonneg (hr : 0 < r) (hδ : 0 < δ) {Z : ℕ} (b : Outcome Z) :
    0 ≤ weight r δ b := by
  have hh := bit_nonneg (exp_pos (-δ)).le (exp_le_one_iff.mpr (neg_nonpos.mpr hδ.le))
  have hl := bit_nonneg (exp_pos (-1)).le (exp_le_one_iff.mpr (by norm_num))
  obtain ⟨ha,ha'⟩ := arrow_bounds hr hδ
  have he := bit_nonneg ha.le ha'.le
  exact mul_nonneg (mul_nonneg (hh _) (hh _)) (prod_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (hl _) (he _)) (he _))

theorem leaf_bounds (hr : 0 < r) (hδ : 0 < δ) :
    0 < leaf r δ ∧ leaf r δ < 1 := by
  obtain ⟨ha,ha'⟩ := arrow_bounds hr hδ
  exact ⟨mul_pos (exp_pos _) (pow_pos ha _),
    lt_of_le_of_lt (mul_le_of_le_one_right (exp_pos _).le (pow_le_one₀ ha.le ha'.le))
      (exp_lt_one_iff.mpr (by norm_num))⟩

theorem witness_bounds (hr : 0 < r) (hδ : 0 < δ) (Z : ℕ) :
    0 ≤ witness r δ Z ∧ witness r δ Z ≤ 1 := by
  obtain ⟨ha,ha'⟩ := leaf_bounds hr hδ
  have hp := sub_nonneg.mpr ha'.le
  refine ⟨mul_nonneg (exp_pos _).le
    (sub_nonneg.mpr (pow_le_one₀ hp (sub_le_self _ ha.le))),?_⟩
  exact (mul_le_of_le_one_right (exp_pos _).le (sub_le_self _ (pow_nonneg hp Z))).trans
    (exp_le_one_iff.mpr (by linarith))

theorem witness_error (hr : 0 < r) (hδ : 0 < δ) (Z : ℕ) :
    1 - witness r δ Z ≤ 2*δ + (1 - leaf r δ)^Z := by
  have hp := pow_nonneg (sub_nonneg.mpr (leaf_bounds hr hδ).2.le) Z
  have he : exp (-2*δ) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  unfold witness
  linarith [add_one_le_exp (-2*δ),mul_le_of_le_one_left hp he]

/-- First choose a common window width, then any sufficiently large finite star. -/
theorem near_one (hr : 0 < r) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ ∃ N : ℕ, ∀ Z ≥ N, 1 - witness r δ Z < ε := by
  let δ := min (ε/4) (1/4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ' : δ ≤ ε/4 := min_le_left _ _
  have hδ'' : δ ≤ 1/4 := min_le_right _ _
  obtain ⟨hl,hu⟩ := leaf_bounds hr hδ
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε/2 by positivity)
    (sub_lt_self (1:ℝ) hl)
  refine ⟨δ,hδ,by linarith,N,?_⟩
  intro Z hZ
  have h := pow_le_pow_of_le_one (sub_nonneg.mpr hu.le) (sub_le_self _ hl.le) hZ
  exact (witness_error hr hδ Z).trans_lt (by linarith)

/-- At the bottom scale L consecutive anchors require L-1 unit returns.
The first bound uses only a union bound. The second applies to a product
of independent copies of the witness event. -/
theorem base_star (j L : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ ∃ N : ℕ, ∀ Z ≥ N,
      ((L-1:ℕ):ℝ) * (1 - witness Scale.lam δ Z) ≤ exp (-4*(j:ℝ)) ∧
      1 - witness Scale.lam δ Z ^ (L-1) ≤ exp (-4*(j:ℝ)) := by
  let m : ℝ := ((L-1:ℕ):ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hr : 0 < Scale.lam := exp_pos _
  have hm' : 0 < m + 1 := by linarith
  obtain ⟨δ,hδ,hδ',N,hN⟩ := near_one hr (div_pos (exp_pos (-4*(j:ℝ))) hm')
  refine ⟨δ,hδ,hδ',N,?_⟩
  intro Z hZ
  have he := (lt_div_iff₀ hm').mp (hN Z hZ)
  obtain ⟨hp,hp'⟩ := witness_bounds hr hδ Z
  have hb : m * (1 - witness Scale.lam δ Z) ≤ exp (-4*(j:ℝ)) := by linarith
  refine ⟨hb,?_⟩
  have h := one_add_mul_le_pow (show -2 ≤ witness Scale.lam δ Z - 1 by linarith) (L-1)
  rw [add_sub_cancel] at h
  change 1 + m * (witness Scale.lam δ Z - 1) ≤ _ at h
  linarith


open ProbabilityTheory
open scoped NNReal

/-- Reading no recovery is the empty-count bit of a Poisson clock. -/
theorem zero_bit (u : ℝ≥0) (b : Bool) :
    HasSum (fun n : ℕ => if decide (n = 0) = b then poissonPMFReal u n else 0)
      (bitMass (exp (-(u:ℝ))) b) := by
  have h0 : HasSum (fun n : ℕ => if n = 0 then poissonPMFReal u n else 0)
      (exp (-(u:ℝ))) := by
    convert hasSum_ite_eq (0:ℕ) (exp (-(u:ℝ))) using 1
    funext n
    by_cases hn : n = 0 <;> simp [hn,poissonPMFReal]
  cases b with
  | true => simpa [bitMass] using h0
  | false =>
    convert (poissonPMFRealSum u).sub h0 using 1
    · funext n
      by_cases hn : n = 0 <;> simp [hn]

/-- An arrow in the interval is the opposite bit. Its Poisson mean is r*δ. -/
theorem arrow_bit (r δ : ℝ≥0) (b : Bool) :
    HasSum (fun n : ℕ => if decide (n ≠ 0) = b then poissonPMFReal (r*δ) n else 0)
      (bitMass (arrow r δ) b) := by
  cases b
  · simpa [bitMass,arrow] using zero_bit (r*δ) true
  · simpa [bitMass,arrow] using zero_bit (r*δ) false

/-- Product law for all unit intervals, including a block with one anchor. -/
theorem block_mass (r δ : ℝ) (Z L : ℕ) :
    (∑ x : Fin (L-1) → Outcome Z,
      if ∀ i, Good (x i) then ∏ i, weight r δ (x i) else 0) =
      witness r δ Z ^ (L-1) := by
  let f : Outcome Z → ℝ := fun b => if Good b then weight r δ b else 0
  have hf : ∑ b, f b = witness r δ Z := good_mass r δ Z
  have h : (∑ x : Fin (L-1) → Outcome Z, ∏ i, f (x i)) = witness r δ Z ^ (L-1) := by
    simpa only [hf,prod_const,card_univ,Fintype.card_fin] using
      (Fintype.prod_sum (fun (_ : Fin (L-1)) (a : Outcome Z) => f a)).symm
  rw [← h]
  apply sum_congr rfl
  intro x _
  split
  · next hall => exact prod_congr rfl fun i _ => (if_pos (hall i)).symm
  · next hn =>
      obtain ⟨i,hi⟩ := not_forall.mp hn
      exact (prod_eq_zero (mem_univ i) (by simp [f,hi])).symm

/-- Numerical base of the recursion on the explicit product space. -/
theorem base_failure (j L : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ ∃ N : ℕ, ∀ Z ≥ N,
      (∑ x : Fin (L-1) → Outcome Z,
        if ∀ i, Good (x i) then 0 else ∏ i, weight Scale.lam δ (x i)) ≤ exp (-4*(j:ℝ)) := by
  obtain ⟨δ,hδ,hδ',N,hN⟩ := base_star j L
  refine ⟨δ,hδ,hδ',N,?_⟩
  intro Z hZ
  have ht : (∑ x : Fin (L-1) → Outcome Z, ∏ i, weight Scale.lam δ (x i)) = 1 := by
    simpa only [weight_sum,prod_const_one] using
      (Fintype.prod_sum (fun (_ : Fin (L-1)) (a : Outcome Z) => weight Scale.lam δ a)).symm
  have h := (hN Z hZ).2
  rw [← block_mass,← ht,← sum_sub_distrib] at h
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro x _
  split <;> simp

end PS.Star
