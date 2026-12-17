import PS.Middle

/-! Graphical self-duality and two-sided meeting, at the level of the
finite-state transition law. No symmetry assumption on the initial states. -/
open Finset ProbabilityTheory
open scoped NNReal Classical
noncomputable section
namespace PS.Dual
open Jump Clock Middle
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {r C : ℝ} {K J H : ℕ} {q : ℝ}

def miss (S T : Finset V) : ℝ := if Disjoint S T then 1 else 0

omit [Fintype V] in
theorem miss_symm (S T : Finset V) : miss S T = miss T S := by
  unfold miss
  simp only [disjoint_comm]

omit [Fintype V] in
theorem miss_recover (S T : Finset V) (x : V) : miss (S.erase x) T = miss S (T.erase x) := by
  have h : Disjoint (S.erase x) T ↔ Disjoint S (T.erase x) := by
    simp only [disjoint_left, mem_erase]
    exact ⟨fun d _ ha hb => d ⟨hb.1,ha⟩ hb.2, fun d _ ha hb => d ha.2 ⟨ha.1,hb⟩⟩
  simp only [miss,h]

omit [Fintype V] in
theorem miss_arrow (G : SimpleGraph V) (S T : Finset V) (x y : V) :
    miss (arrow G S (x,y)) T = miss S (arrow G T (y,x)) := by
  have h : Disjoint (arrow G S (x,y)) T ↔ Disjoint S (arrow G T (y,x)) := by
    by_cases hxy : G.Adj x y
    · have hyx := G.symm hxy
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ T <;>
        simp [arrow, hxy, hyx, hx, hy, disjoint_insert_left, disjoint_insert_right]
    · have hyx : ¬G.Adj y x := fun h => hxy (G.symm h)
      simp [arrow,hxy,hyx]
  simp only [miss,h]

theorem tick_dual (G : SimpleGraph V) (r : ℝ) (S T : Finset V) :
    tick G r (capacity V r) (fun X => miss X T) S =
      tick G r (capacity V r) (miss S) T := by
  rw [tick_full,tick_full]
  simp only [miss_recover]
  have h : (∑ e : V × V, miss (arrow G S e) T) =
      ∑ e : V × V, miss S (arrow G T e) := by
    apply Fintype.sum_equiv (Equiv.prodComm V V)
    rintro ⟨x,y⟩
    exact miss_arrow G S T x y
  rw [h]

def point (X Y : Finset V) : ℝ := if X = Y then 1 else 0

omit [Fintype V] in
theorem point_unit (X : Finset V) : UnitVal (point X) := by
  intro Y
  unfold point
  split <;> simp

theorem tick_sum_all (G : SimpleGraph V) (r C : ℝ) (f : Finset V → Finset V → ℝ) (S : Finset V) :
    tick G r C (fun A => ∑ X, f X A) S = ∑ X, tick G r C (f X) S := by
  unfold tick
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  rw [← mul_sum, ← mul_sum]
  rw [sum_comm (s:=S),sum_comm (s:= cut G S)]

theorem evolve_kernel (G : SimpleGraph V) (r : ℝ) (hC : 0 < C)
    (n : ℕ) (f : Finset V → ℝ) (S : Finset V) :
    evolve G r C f n S = ∑ X, evolve G r C (point X) n S * f X := by
  induction n generalizing S with
  | zero => simp [evolve,point,ite_mul]
  | succ n ih =>
    rw [evolve]
    have hh : evolve G r C f n = fun A => ∑ X, evolve G r C (point X) n A * f X := funext ih
    rw [hh, tick_sum_all G r C (fun X A => evolve G r C (point X) n A * f X)]
    refine sum_congr rfl fun X _ => ?_
    simpa only [add_zero,evolve] using tick_affine (G:=G) (r:=r) hC (f X) 0
      (evolve G r C (point X) n) S

theorem evolve_last (G : SimpleGraph V) (r C : ℝ) (n : ℕ) (f : Finset V → ℝ) (S : Finset V) :
    evolve G r C (tick G r C f) n S = evolve G r C f (n+1) S := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    rw [evolve,funext ih]; rfl

theorem evolve_dual (G : SimpleGraph V) (r : ℝ) (hc : 0 < capacity V r)
    (n : ℕ) (S T : Finset V) :
    evolve G r (capacity V r) (fun X => miss X T) n S =
      evolve G r (capacity V r) (miss S) n T := by
  induction n generalizing S T with
  | zero => rfl
  | succ n ih =>
    let c := capacity V r
    have h : evolve G r c (fun X => miss X T) n =
        fun A => ∑ B, evolve G r c (point B) n T * miss A B := by
      funext A
      rw [ih, evolve_kernel G r hc n (miss A)]
    rw [evolve, h, tick_sum_all G r c (fun B A => evolve G r c (point B) n T * miss A B)]
    rw [← evolve_last, evolve_kernel G r hc n (tick G r _ (miss S))]
    refine sum_congr rfl fun B _ => ?_
    have he := tick_affine (G:=G) (r:=r) hc (evolve G r c (point B) n T) 0
      (fun X => miss X B) S
    simp only [add_zero, tick_dual] at he
    simpa only [mul_comm] using he

variable {c : ℝ≥0}

theorem window_dual (G : SimpleGraph V) (r : ℝ) (hc : (c:ℝ) = capacity V r)
    (hp : 0 < (c:ℝ)) (t : ℝ≥0) (S T : Finset V) :
    window G r c t (fun X => miss X T) S = window G r c t (miss S) T := by
  unfold window mix
  apply tsum_congr
  intro n
  dsimp only
  rw [hc, evolve_dual G r (hc ▸ hp) n S T]

theorem window_kernel (hr : 0 ≤ r) (hp : 0 < (c:ℝ)) (hc : capacity V r ≤ c)
    (G : SimpleGraph V) (t : ℝ≥0) (f : Finset V → ℝ) (S : Finset V) :
    window G r c t f S = ∑ X, window G r c t (point X) S * f X := by
  let F (X : Finset V) (n : ℕ) :=
    poissonPMFReal (c*t) n * evolve G r c (point X) n S * f X
  have hs : ∀ X ∈ (univ : Finset (Finset V)), Summable (F X) :=
    fun X _ => (mix_summable (c*t) (fun n =>
      evolve_unit (G:=G) hr hp hc (point_unit X) n S)).mul_right (f X)
  refine Eq.trans ?_ ((Summable.tsum_finsetSum hs).trans ?_)
  · unfold window mix
    apply tsum_congr
    intro n
    dsimp only
    rw [evolve_kernel G r hp, mul_sum]
    exact sum_congr rfl fun X _ => (mul_assoc _ _ _).symm
  · refine sum_congr rfl fun X _ => ?_
    unfold F
    rw [tsum_mul_right]; rfl

theorem window_one (G : SimpleGraph V) (r : ℝ) (hp : 0 < (c:ℝ)) (t : ℝ≥0)
    (S : Finset V) : window G r c t (fun _ => 1) S = 1 := by
  have h : ∀ n, evolve G r c (fun _ => 1) n = fun _ => 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => funext A; rw [evolve,ih,tick_const hp]
  unfold window mix
  simp only [h,mul_one,(poissonPMFRealSum (c*t)).tsum_eq]

theorem window_compare (hr : 0 ≤ r) (hp : 0 < (c:ℝ)) (hc : capacity V r ≤ c)
    (t : ℝ≥0) {f g : Finset V → ℝ} {a : ℝ} (h : ∀ A, f A ≤ g A + a) (S : Finset V) :
    window G r c t f S ≤ window G r c t g S + a := by
  have hs := window_one G r hp t S
  rw [window_kernel hr hp hc] at hs
  simp only [mul_one] at hs
  rw [window_kernel hr hp hc,window_kernel hr hp hc G t g]
  have h1 : (∑ X, window G r c t (point X) S * a) = a := by rw [← sum_mul,hs,one_mul]
  conv_rhs => rhs; rw [← h1]
  rw [← sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h X) (window_unit (G:=G) hr hp hc (point_unit X) t S).1

theorem pair_dual (hr : 0 ≤ r) (hp : 0 < (c:ℝ)) (hc : (c:ℝ) = capacity V r)
    (G : SimpleGraph V) (u t : ℝ≥0) (S T : Finset V) :
    window G r c u (window G r c t (fun X => miss X T)) S =
      window G r c t (window G r c u (miss S)) T := by
  have hcap := hc.ge
  rw [window_kernel hr hp hcap G u,window_kernel hr hp hcap G t _ T]
  have hl (X : Finset V) : window G r c t (fun B => miss B T) X =
      ∑ Y, window G r c t (point Y) T * miss X Y := by
    rw [window_dual G r hc hp t X T,window_kernel hr hp hcap]
  have hu (Y : Finset V) : window G r c u (miss S) Y =
      ∑ X, window G r c u (point X) S * miss X Y := by
    rw [← window_dual G r hc hp u S Y,window_kernel hr hp hcap]
  simp only [hl,hu,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun Y _ => sum_congr rfl fun X _ => mul_left_comm _ _ _

theorem pair_compare (hr : 0 ≤ r) (hp : 0 < (c:ℝ)) (hc : capacity V r ≤ c)
    (t u : ℝ≥0) {f g : Finset V → ℝ} {a : ℝ} (h : ∀ A, f A ≤ g A + a) (S : Finset V) :
    window G r c t (window G r c u f) S ≤ window G r c t (window G r c u g) S + a :=
  window_compare hr hp hc t (fun X => window_compare hr hp hc u h X) S

theorem large_intersect (hH : Fintype.card V ≤ 2*H+1) (S T : Finset V)
    (hs : H < S.card) : miss S T ≤ small V H T + 0 := by
  unfold miss small
  by_cases ht : T.card ≤ H
  · rw [if_pos ht]; split <;> simp
  have hd : ¬Disjoint S T := by
    intro h
    have hu := card_le_univ (S ∪ T)
    rw [card_union_of_disjoint h] at hu
    omega
  simp [ht,hd]

/-- Probability of missing the target T after four successive intervals
of lengths t, u, v, s. Right to left in the latter two intervals, the
same quantity is evaluated via the dual transition probabilities. -/
theorem bridge_union (hr : 0 ≤ r) (hp : 0 < (c:ℝ)) (hc : (c:ℝ) = capacity V r)
    (hH : Fintype.card V ≤ 2*H+1) (t u v s : ℝ≥0) (S T : Finset V) :
    window G r c t (window G r c u (window G r c v
      (window G r c s (fun X => miss X T)))) S ≤
      window G r c t (window G r c u (small V H)) S +
      window G r c s (window G r c v (small V H)) T := by
  apply pair_compare hr hp hc.ge
  intro A
  rw [pair_dual hr hp hc G v s A T]
  by_cases h : A.card ≤ H
  · rw [small,if_pos h]
    have hm : UnitVal (miss A) := by intro X; unfold miss; split <;> simp
    have hu := window_unit (G:=G) hr hp hc.ge (window_unit (G:=G) hr hp hc.ge hm v) s T
    have hl := window_unit (G:=G) hr hp hc.ge
      (window_unit (G:=G) hr hp hc.ge (small_unit V H) v) s T
    exact hu.2.trans (le_add_of_nonneg_right hl.1)
  · rw [small,if_neg h,zero_add]
    simpa only [add_zero] using pair_compare (G:=G) hr hp hc.ge s v
      (fun X => large_intersect hH A X (not_le.mp h)) T

def err (M K J H : ℕ) (q : ℝ) (t u : ℝ≥0) : ℝ :=
  (t:ℝ)*M*q^(K-1-J) + (2*M/(u:ℝ) + q^J + (u:ℝ)*M*q^(K-1-H))

theorem bridge_expander {d : ℝ} (hex : Expansion G d)
    (hK : 100*K ≤ 99*Fintype.card V) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hp : 0 < (c:ℝ)) (hc : (c:ℝ) = capacity V r)
    (hq : 0 < q) (hq' : q ≤ 1/3) (hbias : 4000 ≤ d*r*q)
    (hj : J < K) (hH : H < K) (hm : Fintype.card V ≤ 2*H+1)
    (t s : ℝ≥0) {u v : ℝ≥0} (hu : 0 < (u:ℝ)) (hv : 0 < (v:ℝ))
    (S T : Finset V) (hs : K ≤ S.card) (ht : K ≤ T.card) :
    window G r c t (window G r c u (window G r c v
      (window G r c s (fun X => miss X T)))) S ≤
      err (Fintype.card V) K J H q t u + err (Fintype.card V) K J H q s v := by
  have hb := bias_of_expansion hex hK hd hr hq.le hbias
  have hk : K ≤ Fintype.card V := by omega
  exact (bridge_union hr hp hc hm t u v s S T).trans (add_le_add
    (middle_bound hr hp hc.ge hq hq' hj hH hb hk t hu S hs)
    (middle_bound hr hp hc.ge hq hq' hj hH hb hk s hv T ht))

end PS.Dual
