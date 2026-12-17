import PS.Arms
import PS.Scale

/-! Exponential weights in the product criterion, ONE_ARM §3.
The component index z is the exit. Other indices are traps numbered
in increasing rail order, starting at zero for the star. -/
open Real Finset
open scoped Classical
noncomputable section
namespace PS.Drift
open Product

def mu := (1.02 : ℝ) * Scale.lam

theorem mu_pos : 0 < mu := by unfold mu Scale.lam; positivity

theorem attenuation : mu * (3 * exp 18) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right
    (add_one_le_exp 1) (exp_pos (-1)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h
  have he : exp (-1) ≤ 1/2 := by linarith
  have hh := pow_le_pow_left₀ (exp_pos (-1)).le he 2
  rw [← exp_nat_mul] at hh
  unfold mu Scale.lam
  rw [show (1.02:ℝ) * exp (-20) * (3 * exp 18) = 3.06 * (exp (-20) * exp 18) by ring,
    ← exp_add]
  norm_num at hh ⊢
  linarith

theorem mu_le : mu ≤ 1 :=
  (le_mul_of_one_le_right mu_pos.le (by linarith [add_one_le_exp 18] :
    (1:ℝ) ≤ 3 * exp 18)).trans attenuation

theorem tail_product {p : ℕ → ℝ} (hp : Valid p) (S : Finset ℕ) :
    1 - ∑ x ∈ S, p x ≤ ∏ x ∈ S, (1-p x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.prod_insert hx, sum_insert hx]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hp x).2.le))
    nlinarith [mul_nonneg (hp x).1 (sum_nonneg (s:=S) fun y _ => (hp y).1)]

variable {n m d : ℕ} {G : Graph} {p : ℕ → ℝ}

/-- The trap may be a star. q is the logarithm of its Q parameter. -/
theorem floor_bound {C : Finset ℕ} {q t : ℝ} (hp : Valid p) (hc : C ⊆ range m)
    (hv : ∀ y ∈ C, p y = 1 - exp (-q))
    (ht : ∑ y ∈ range m \ C, p y ≤ 1/2)
    (hq : q * C.card + 1 ≤ 250 * t) :
    exp (-250*t) ≤ floorP m p := by
  unfold floorP
  rw [← prod_sdiff hc]
  have hC : ∏ x ∈ C, (1-p x) = exp ((C.card:ℝ) * -q) := by
    rw [exp_nat_mul, ← prod_const]
    exact prod_congr rfl fun y hy => by rw [hv y hy]; ring
  rw [hC]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos (-1)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h
  refine le_trans (b:=exp (-1) * exp ((C.card:ℝ) * -q)) ?_
    (mul_le_mul_of_nonneg_right (le_trans ?_ (tail_product hp _)) (exp_pos _).le)
  · rw [← exp_add,exp_le_exp]; linarith
  · linarith

theorem regular_size {N : ℕ} (hN : 10000 ≤ N) :
    982 * (Scale.mass N:ℝ) + 1 ≤ 250 * N := by
  exact_mod_cast (show 982 * Scale.mass N + 1 ≤ 250 * N by unfold Scale.mass; omega)

def incoming (G : Graph) (m : ℕ) (p : ℕ → ℝ) (x : ℕ) :=
  ∑ y : Fin m, gain G p x y

theorem floor_unit (hp : Valid p) (m : ℕ) :
    0 ≤ floorP m p ∧ floorP m p ≤ 1 := by
  obtain ⟨h,h',hu⟩ := prod_bounds hp m ∅
  exact ⟨h,h'.trans hu⟩

theorem loss_lower (hp : Valid p) (x : ℕ) : p x ≤ loss p x := by
  rw [loss, le_div_iff₀ (sub_pos.mpr (hp x).2)]
  exact mul_le_of_le_one_right (hp x).1 (sub_le_self _ (hp x).1)

theorem quiet {x : ℕ} (hp : Valid p)
    (h : incoming G m p x ≤ 3 * exp 18 * p x) :
    envelope (floorP m p) (vertex G m mu p x) ≤ 0 := by
  have hd : vertex G m mu p x ≤ 0 := by
    apply sub_nonpos.mpr
    refine (mul_le_mul_of_nonneg_left h mu_pos.le).trans ?_
    rw [← mul_assoc]
    exact (mul_le_of_le_one_left (hp x).1 attenuation).trans (loss_lower hp x)
  exact max_le hd (mul_nonpos_of_nonneg_of_nonpos (floor_unit hp m).1 hd)

theorem other {x : ℕ} {b : ℝ} (hp : Valid p) (h : incoming G m p x ≤ exp b) :
    envelope (floorP m p) (vertex G m mu p x) ≤ mu * exp b := by
  have hd : vertex G m mu p x ≤ mu * exp b :=
    (sub_le_self _ ((hp x).1.trans (loss_lower hp x))).trans
      (mul_le_mul_of_nonneg_left h mu_pos.le)
  exact max_le hd ((mul_le_mul_of_nonneg_left hd (floor_unit hp m).1).trans
    (mul_le_of_le_one_left (mul_nonneg mu_pos.le (exp_pos _).le) (floor_unit hp m).2))

theorem own {x : ℕ} {q t : ℝ} (hp : Valid p)
    (hx : p x = 1-exp (-q)) (hd : mu * incoming G m p x + 2 ≤ exp q)
    (hl : exp (-250*t) ≤ floorP m p) :
    exp (130*t) * envelope (floorP m p) (vertex G m mu p x) ≤ -exp (-120*t) := by
  have he : loss p x = exp q - 1 := by
    rw [loss,hx,sub_sub_cancel,div_eq_mul_inv,exp_neg,inv_inv]
    have := (exp_pos q).ne'
    field_simp
  have hv : vertex G m mu p x ≤ -1 := by
    change mu * incoming G m p x - loss p x ≤ -1
    linarith
  have henv : envelope (floorP m p) (vertex G m mu p x) ≤ -exp (-250*t) := by
    apply max_le
    · linarith [(floor_unit hp m).2]
    · exact (mul_le_mul_of_nonneg_left hv (floor_unit hp m).1).trans (by linarith)
  refine (mul_le_mul_of_nonneg_left henv (exp_pos _).le).trans ?_
  rw [mul_neg, ← exp_add,show 130*t + -250*t = -120*t by ring]

theorem geom_budget (d : ℕ) : ∑ k : Fin d, exp (-(k.val:ℝ)) ≤ 2 := by
  let f (k : ℕ) := exp (-(k:ℝ))
  change ∑ k : Fin d, f k.val ≤ 2
  rw [Fin.sum_univ_eq_sum_range f d]
  have h : f = fun k : ℕ => exp (-1) ^ k := by
    ext k
    unfold f
    rw [← exp_nat_mul,mul_neg,mul_one]
  rw [h]
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos (-1)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at he
  have hh := geom_sum_mul_neg (exp (-1)) d
  have hn : 0 ≤ ∑ i ∈ range d, exp (-1) ^ i :=
    sum_nonneg fun _ _ => (pow_nonneg (exp_pos _).le _)
  nlinarith [pow_nonneg (exp_pos (-1)).le d]

variable {N : Fin d → ℝ} {z : Fin d} {s : ℝ} {f : Fin d → ℕ → ℝ}

def weight (N : Fin d → ℝ) (z : Fin d) (s : ℝ) (k : Fin d) :=
  if k = z then exp s else exp (130 * N k)

theorem weight_pos (N : Fin d → ℝ) (z : Fin d) (s : ℝ) (k : Fin d) :
    0 ≤ weight N z s k := by unfold weight; split <;> exact (exp_pos _).le

/-- At the port of trap i, all components other than i may gain.
The exit bound retains the distance along the rail. -/
def leakage (N : Fin d → ℝ) (z : Fin d) (s t r : ℝ) (k : Fin d) :=
  if k = z then exp (-162*t - 18*(s-r)) else exp (18 - 162*t - 162*N k)

theorem leakage_bound {x : ℕ} {r t : ℝ}
    (ht : 1 ≤ t) (hr : r ≤ t) (hrs : r ≤ s) (hz : (z.val:ℝ) ≤ s+1)
    (hN : ∀ k : Fin d, k ≠ z → (k.val:ℝ) ≤ N k)
    (k : Fin d) (hp : Valid p) (hk : incoming G m p x ≤ leakage N z s t r k) :
    weight N z s k * envelope (floorP m p) (vertex G m mu p x)
      ≤ exp (-150*t) * exp (-(k.val:ℝ)) := by
  unfold weight
  unfold leakage at hk
  by_cases h : k = z
  · subst k
    rw [if_pos rfl] at hk ⊢
    refine (mul_le_mul_of_nonneg_left (other hp hk) (exp_pos _).le).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (exp_pos _).le mu_le) (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith
  · rw [if_neg h] at hk ⊢
    refine (mul_le_mul_of_nonneg_left (other hp hk) (exp_pos _).le).trans ?_
    rw [show 18 - 162*t - 162*N k = 18 + (-162*t - 162*N k) by ring,exp_add,← mul_assoc mu]
    have hmu : mu * exp 18 ≤ 1 := by nlinarith [attenuation,mu_pos,exp_pos 18]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (exp_pos _).le hmu) (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith [hN k h, Nat.cast_nonneg (α:=ℝ) k.val]

theorem combine {A : Fin d → ℝ} {i : Fin d} {t : ℝ} (ht : 1 ≤ t)
    (hi : A i ≤ -exp (-120*t))
    (hk : ∀ k, k ≠ i → A k ≤ exp (-150*t) * exp (-(k.val:ℝ))) :
    ∑ k, A k ≤ 0 := by
  have hh : exp (-150*t) * 2 ≤ exp (-120*t) := by
    refine (mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ exp (30*t) by
      linarith [add_one_le_exp (30*t)]) (exp_pos _).le).trans ?_
    rw [← exp_add,show -150*t+30*t = -120*t by ring]
  rw [← add_sum_erase _ A (mem_univ i)]
  have he : ∑ k ∈ univ.erase i, A k ≤ exp (-150*t) * 2 := by
    refine (sum_le_sum (s:=univ.erase i) fun k hk' => hk k (mem_erase.mp hk').1).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (geom_budget d)) (exp_pos _).le
    exact sum_le_sum_of_subset_of_nonneg (erase_subset i univ) fun _ _ _ => (exp_pos _).le
  linarith

/-- Local geometric obligations. The expression incoming is evaluated only
at real edges with target below m. The central set C includes the entrance. -/
def Site (G : Graph) (m : ℕ) (N : Fin d → ℝ) (z : Fin d) (s : ℝ)
    (f : Fin d → ℕ → ℝ) (x : ℕ) : Prop :=
  (∀ k, incoming G m (f k) x ≤ 3 * exp 18 * f k x) ∨
  ∃ (i : Fin d) (C : Finset ℕ) (q r : ℝ),
    i ≠ z ∧ 1 ≤ N i ∧ r ≤ N i ∧ r ≤ s ∧ x ∈ C ∧ C ⊆ range m ∧
    (∀ y ∈ C, f i y = 1-exp (-q)) ∧
    (∑ y ∈ range m \ C, f i y) ≤ 1/2 ∧
    q * C.card + 1 ≤ 250 * N i ∧
    mu * incoming G m (f i) x + 2 ≤ exp q ∧
    ∀ k, k ≠ i → incoming G m (f k) x ≤ leakage N z s (N i) r k

theorem exponential_test (hz : (z.val:ℝ) ≤ s+1)
    (hN : ∀ k : Fin d, k ≠ z → (k.val:ℝ) ≤ N k)
    (hf : ∀ k, Valid (f k))
    (hs : ∀ x : Fin n, Site G m N z s f x) :
    Test G n m mu (weight N z s) f := by
  intro x
  rcases hs x with h|⟨i,C,q,r,hi,ht,hr,hrs,hx,hc,hv,htail,hq,hd,hl⟩
  · exact sum_nonpos fun k _ =>
      mul_nonpos_of_nonneg_of_nonpos (weight_pos N z s k) (quiet (hf k) (h k))
  · refine combine (i:=i) ht ?_ (fun k hk =>
      leakage_bound ht hr hrs hz hN k (hf k) (hl k hk))
    rw [weight,if_neg hi]
    exact own (hf i) (hv x hx) hd (floor_bound (hf i) hc hv htail hq)

open Arms

/-- Work uniformly in all label truncations m. Only the initial value at
the star and the exit value are needed, even if the exit lies beyond m. -/
theorem critical_of_sites (P : Plan) (t : ℝ)
    (boxes : ∀ s : ℕ, t ≤ s → ∀ m : ℕ, base P (s+1) ≤ m →
      ∃ (d : ℕ) (z a : Fin d) (N : Fin d → ℝ) (f : Fin d → ℕ → ℝ),
        a ≠ z ∧ N a = t ∧ (z.val:ℝ) ≤ (s:ℝ)+1 ∧
        (∀ k : Fin d, k ≠ z → (k.val:ℝ) ≤ N k) ∧
        (∀ k, Valid (f k)) ∧ (∀ k, k ≠ a → f k 0 = 0) ∧
        f z (rail P (s+1)) = 1/2 ∧
        ∀ x : Fin (base P (s+1)), Site (graph P) m N z s f x) :
    mu ∈ critical (graph P) := by
  apply arm_criterion
  intro c hc
  obtain ⟨s,hs⟩ := exists_nat_gt (max t (2 * c * exp (130*t)))
  obtain ⟨ht,hu⟩ := max_lt_iff.mp hs
  refine ⟨s,?_⟩
  intro m hm
  obtain ⟨d,z,a,N,f,ha,hat,hz,hN,hf,h0,he,hsite⟩ := boxes s ht.le m hm
  refine ⟨d,weight N z s,f,z,weight_pos _ _ _,hf,?_,exponential_test hz hN hf hsite⟩
  rw [sum_eq_single a,he,weight,if_neg ha,hat,weight,if_pos rfl]
  · have hh := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (exp_pos (130*t)).le ((hf a 0).2.le)) (Nat.cast_nonneg c)
    linarith [add_one_le_exp (s:ℝ)]
  · intro b _ hb
    rw [h0 b hb,mul_zero]
  · simp



/-- Sparse support suffices. This bound is uniform in the label cutoff. -/
theorem sparse {x : ℕ} {S : Finset ℕ} {B : ℝ} (m : ℕ) (hB : 0 ≤ B)
    (hs : ∀ y, G.Adj x y → p y ≠ 0 → y ∈ S ∧ p y ≤ B) :
    incoming G m p x ≤ S.card * B := by
  unfold incoming
  rw [Fin.sum_univ_eq_sum_range]
  have he : ∑ y ∈ range m ∩ S, gain G p x y = ∑ y ∈ range m, gain G p x y := by
    apply sum_subset (inter_subset_left)
    intro y hy h
    unfold gain
    split
    · rename_i hd
      exact by_contra fun hn => h (mem_inter.mpr ⟨hy,(hs y hd hn).1⟩)
    · rfl
  rw [← he]
  have h := sum_le_card_nsmul (range m ∩ S) (gain G p x) B (by
    intro y _
    unfold gain
    split
    · rename_i hd
      by_cases h : p y = 0
      · exact h.trans_le hB
      · exact (hs y hd h).2
    · exact hB)
  rw [nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card inter_subset_right)) hB)

theorem regular_degree {x : ℕ} {S : Finset ℕ} (m : ℕ)
    (hp : Valid p) (hs : ∀ y, G.Adj x y → y ∈ S)
    (hd : S.card ≤ 2 * ⌈exp 1000⌉₊ + 1) :
    mu * incoming G m p x + 2 ≤ exp 982 := by
  have hu := sparse (G:=G) (p:=p) (x:=x) (S:=S) m zero_le_one
    (fun y hy _ => ⟨hs y hy,(hp y).2.le⟩)
  rw [mul_one] at hu
  have hd' : (S.card:ℝ) ≤ 2 * (⌈exp 1000⌉₊:ℝ) + 1 := by exact_mod_cast hd
  have hc : incoming G m p x ≤ 2 * exp 1000 + 3 := by
    linarith [Nat.ceil_lt_add_one (exp_pos 1000).le]
  have hmu : mu * exp 1000 = 1.02 * exp 980 := by
    unfold mu Scale.lam
    rw [mul_assoc,← exp_add,show (-20:ℝ)+1000 = 980 by norm_num]
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp 2) (exp_pos 980).le
  rw [← exp_add,show (2:ℝ)+980 = 982 by norm_num] at he
  linarith [mu_le,add_one_le_exp 980,mul_le_mul_of_nonneg_left hc mu_pos.le]

/-- Taking q = 1 + μ(Z+1) needs no logarithm. Increasing the star's
arm length later absorbs the larger value of q in the floor condition. -/
theorem star_degree {x : ℕ} {S : Finset ℕ} (m : ℕ)
    (hp : Valid p) (hs : ∀ y, G.Adj x y → y ∈ S) (Z : ℕ) (hd : S.card ≤ Z+1) :
    mu * incoming G m p x + 2 ≤ exp (1 + mu*((Z:ℝ)+1)) := by
  have hu := sparse (G:=G) (p:=p) (x:=x) (S:=S) m zero_le_one
    (fun y hy _ => ⟨hs y hy,(hp y).2.le⟩)
  rw [mul_one] at hu
  have hd' : (S.card:ℝ) ≤ Z+1 := by exact_mod_cast hd
  linarith [mul_le_mul_of_nonneg_left (hu.trans hd') mu_pos.le,
    add_one_le_exp (1 + mu*((Z:ℝ)+1))]

theorem shell_budget (k : ℕ) :
    (3:ℝ)^(k+1) * exp (-18*((k:ℝ)+1)) ≤ (1/4)*exp (-(k:ℝ)) := by
  have hb : 3 * exp (-18) ≤ 1/4 := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp 18) (exp_pos (-18)).le
    rw [← exp_add, add_neg_cancel, exp_zero] at h
    linarith
  have hc : 3 * exp (-18) ≤ exp (-1) := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp 17) (exp_pos (-18)).le
    rw [← exp_add,show (17:ℝ)+ -18 = -1 by norm_num] at h
    linarith [exp_pos (-18)]
  have hh := mul_le_mul hb (pow_le_pow_left₀
    (show 0 ≤ 3 * exp (-18) by positivity) hc k) (by positivity) (by norm_num)
  rw [← pow_succ',mul_pow,← exp_nat_mul,← exp_nat_mul] at hh
  push_cast at hh
  rwa [mul_comm _ (-18),mul_neg _ (1:ℝ),mul_one] at hh

/-- Use distance minus one to index the occupied shells outside C.
Zero-valued labels need not be counted. -/
theorem shell_tail {S : Finset ℕ} (level : ℕ → ℕ) (D : ℕ)
    (hd : ∀ y ∈ S, p y ≠ 0 → level y < D)
    (hv : ∀ y ∈ S, p y ≠ 0 → p y ≤ exp (-18*((level y:ℝ)+1)))
    (hcard : ∀ k < D, ((S.filter fun y => p y ≠ 0).filter
      fun y => level y = k).card ≤ 3^(k+1)) :
    ∑ y ∈ S, p y ≤ 1/2 := by
  let T := S.filter fun y => p y ≠ 0
  have he : ∑ y ∈ T, p y = ∑ y ∈ S, p y := by
    apply sum_subset (filter_subset _ _)
    intro y hy hn
    exact by_contra fun hp => hn (mem_filter.mpr ⟨hy,hp⟩)
  have hm : ∀ y ∈ T, level y ∈ range D := by
    intro y hy
    obtain ⟨hs,hp⟩ := mem_filter.mp hy
    exact mem_range.mpr (hd y hs hp)
  rw [← he,← sum_fiberwise_of_maps_to hm]
  refine le_trans (b:=∑ k ∈ range D, (1/4) * exp (-(k:ℝ))) (sum_le_sum ?_) ?_
  · intro k hk
    have h := sum_le_card_nsmul (T.filter fun y => level y = k) p (exp (-18*((k:ℝ)+1))) (by
      intro y hy
      obtain ⟨ht,rfl⟩ := mem_filter.mp hy
      obtain ⟨hs,hp⟩ := mem_filter.mp ht
      exact hv y hs hp)
    rw [nsmul_eq_mul] at h
    refine h.trans ((mul_le_mul_of_nonneg_right ?_ (exp_pos _).le).trans (shell_budget k))
    exact_mod_cast hcard k (mem_range.mp hk)
  · rw [← mul_sum,← Fin.sum_univ_eq_sum_range (fun k => exp (-(k:ℝ))) D]
    linarith [geom_budget D]


/-- A component is supported on its central trap (or exit) C and the
ordinary skeleton vertices R. level is distance minus one on R. -/
def profile (C : Finset ℕ) (a : ℝ) (R : Set ℕ) (level : ℕ → ℕ) (x : ℕ) :=
  if x ∈ C then a else if x ∈ R then exp (-18*((level x:ℝ)+1)) else 0

theorem profile_valid {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (C : Finset ℕ)
    (R : Set ℕ) (level : ℕ → ℕ) : Valid (profile C a R level) := by
  intro x
  unfold profile
  split_ifs
  · exact ⟨ha,ha'⟩
  · exact ⟨(exp_pos _).le,exp_lt_one_iff.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) (level x)])⟩
  · exact ⟨le_rfl,zero_lt_one⟩

theorem profile_tail (C : Finset ℕ) (a : ℝ) (R : Set ℕ) (level : ℕ → ℕ) (m : ℕ)
    (hcard : ∀ k : ℕ, (((range m).filter fun y => y ∈ R).filter
      fun y => level y = k).card ≤ 3^(k+1)) :
    ∑ y ∈ range m \ C, profile C a R level y ≤ 1/2 := by
  apply shell_tail level ((range m).sup level + 1)
  · intro y hy _
    exact Nat.lt_succ_of_le (le_sup (f:=level) (mem_sdiff.mp hy).1)
  · intro y hy hn
    rw [profile,if_neg (mem_sdiff.mp hy).2]
    split
    · exact le_rfl
    · exact (exp_pos _).le
  · intro k _
    refine (card_le_card ?_).trans (hcard k)
    intro y hy
    obtain ⟨hy,hk⟩ := mem_filter.mp hy
    obtain ⟨hy,hn⟩ := mem_filter.mp hy
    obtain ⟨hm,hc⟩ := mem_sdiff.mp hy
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm,?_⟩,hk⟩
    by_contra h
    exact hn (by simp [profile,hc,h])

theorem skeleton_incoming {x : ℕ} {C S : Finset ℕ} {a : ℝ} {R : Set ℕ}
    {level : ℕ → ℕ} (m : ℕ) (ha : a ≤ 1) (hx : x ∈ R) (hc : x ∉ C)
    (hd : S.card ≤ 3) (hs : ∀ y, G.Adj x y → y ∈ S)
    (hport : ∀ y, G.Adj x y → y ∈ C → level x = 0)
    (hlip : ∀ y, G.Adj x y → y ∈ R → level x ≤ level y + 1) :
    incoming G m (profile C a R level) x ≤ 3 * exp 18 * profile C a R level x := by
  rw [mul_assoc, profile,if_neg hc,if_pos hx,← exp_add]
  refine le_trans (b:=S.card * exp (18 + -18*((level x:ℝ)+1))) ?_
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (exp_pos _).le)
  apply sparse m (exp_pos _).le
  intro y hy hn
  refine ⟨hs y hy,?_⟩
  unfold profile
  split_ifs with h h'
  · rw [hport y hy h]
    norm_num
    exact ha
  · have hu : (level x:ℝ) ≤ level y + 1 := by exact_mod_cast hlip y hy h'
    rw [exp_le_exp]
    linarith
  · exact (exp_pos _).le

/-- For a foreign component, at most a single neighboring ordinary
vertex can contribute. The premise uses its distance to that component. -/
theorem port_incoming {x y : ℕ} {C : Finset ℕ} {a : ℝ} {R : Set ℕ}
    {level : ℕ → ℕ} {b : ℝ} (m : ℕ) (hc : ∀ v, G.Adj x v → v ∉ C)
    (hs : ∀ v, G.Adj x v → v ∈ R → v = y)
    (hd : G.Adj x y → y ∈ R → -18*((level y:ℝ)+1) ≤ b) :
    incoming G m (profile C a R level) x ≤ exp b := by
  refine le_trans (b:= (({y}:Finset ℕ).card:ℝ) * exp b) ?_ (by simp)
  apply sparse m (exp_pos _).le
  intro v hv hn
  have hr : v ∈ R := by
    by_contra h
    exact hn (by simp [profile,hc v hv,h])
  obtain rfl := hs v hv hr
  exact ⟨mem_singleton_self _,by rw [profile, if_neg (hc _ hv),if_pos hr,exp_le_exp]; exact hd hv hr⟩


def center (z : Fin d) (q : Fin d → ℝ) (k : Fin d) :=
  if k = z then (1:ℝ)/2 else 1-exp (-q k)

def fields (C : Fin d → Finset ℕ) (R : Set ℕ) (L : Fin d → ℕ → ℕ)
    (z : Fin d) (q : Fin d → ℝ) (k : Fin d) :=
  profile (C k) (center z q k) R (L k)

/-- A finite geometric input, with no probabilities, potentials or weighted
neighbor sums among its fields. L is indexed from zero at distance one. -/
structure Geometry (G : Graph) (n m : ℕ) (N : Fin d → ℝ) (z : Fin d) (s : ℝ)
    (C : Fin d → Finset ℕ) (R : Set ℕ) (L : Fin d → ℕ → ℕ) (q : Fin d → ℝ) : Prop where
  log_pos : ∀ k, 0 ≤ q k
  shells : ∀ i k, (((range m).filter fun y => y ∈ R).filter
    fun y => L i y = k).card ≤ 3^(k+1)
  classify : ∀ x : Fin n,
    (x.val ∈ R ∧ (∀ k, x.val ∉ C k) ∧
      (∃ S : Finset ℕ, S.card ≤ 3 ∧ ∀ y, G.Adj x y → y ∈ S) ∧
      (∀ k y, G.Adj x y → y ∈ C k → L k x = 0) ∧
      (∀ k y, G.Adj x y → y ∈ R → L k x ≤ L k y + 1)) ∨
    ∃ (i : Fin d) (r : ℝ) (S : Finset ℕ) (y : ℕ),
      i ≠ z ∧ 1 ≤ N i ∧ r ≤ N i ∧ r ≤ s ∧ x.val ∈ C i ∧ C i ⊆ range m ∧
      q i * (C i).card + 1 ≤ 250 * N i ∧
      (∀ v, G.Adj x v → v ∈ S) ∧ mu * S.card + 2 ≤ exp (q i) ∧
      (∀ v, G.Adj x v → v ∈ R → v = y) ∧
      (∀ k, k ≠ i → ∀ v, G.Adj x v → v ∉ C k) ∧
      (∀ k, k ≠ i → G.Adj x y → y ∈ R →
        if k = z then 9*N i + (s-r) ≤ (L k y:ℝ)+1
        else 9*(N i + N k) - 1 ≤ (L k y:ℝ)+1)

variable {C : Fin d → Finset ℕ} {R : Set ℕ} {L : Fin d → ℕ → ℕ} {q : Fin d → ℝ}

theorem center_valid (hq : ∀ k, 0 ≤ q k) (z k : Fin d) :
    0 ≤ center z q k ∧ center z q k < 1 := by
  unfold center
  split
  · norm_num
  · exact ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (hq k))),
      sub_lt_self _ (exp_pos _)⟩

theorem geometry_site (h : Geometry G n m N z s C R L q) (x : Fin n) :
    Site G m N z s (fields C R L z q) x := by
  rcases h.classify x with ⟨hx,hc,⟨S,hd,hs⟩,hp,hl⟩|
    ⟨i,r,S,y,hi,ht,hr,hrs,hx,hc,hsize,hS,hd,hy,hv,hl⟩
  · exact Or.inl fun k => skeleton_incoming m (center_valid h.log_pos z k).2.le hx
      (hc k) hd hs (hp k) (hl k)
  · refine Or.inr ⟨i,C i,q i,r,hi,ht,hr,hrs,hx,hc,?_,
      profile_tail _ _ _ _ _ (h.shells i),hsize,?_,?_⟩
    · intro v hmem
      simp [fields,profile,hmem,center,hi]
    · obtain ⟨ha,hb⟩ := center_valid h.log_pos z i
      have hu := sparse (G:=G) (p:=fields C R L z q i) (x:=x) (S:=S) m zero_le_one
        (fun v hadj _ => ⟨hS v hadj,(profile_valid ha hb (C i) R (L i) v).2.le⟩)
      rw [mul_one] at hu
      linarith [mul_le_mul_of_nonneg_left hu mu_pos.le]
    · intro k hk
      unfold leakage
      split <;> apply port_incoming m (hv k hk) hy <;> intro hadj hmem <;>
        have hh := hl k hk hadj hmem <;> split_ifs at hh <;> linarith

end PS.Drift
