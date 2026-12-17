import PS.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Finite contact process on an undirected graph, at the times of a common
uniformizing clock. All effective arrows and all effective recoveries are
counted with their actual multiplicities. Null ticks are allowed.

The truncated exponential potential is zero above the upper threshold.
This bounds repeated downcrossings without any appeal to independent
excursions, stopping times or a Markov property of the infection count.
-/
open Finset
open scoped Classical
noncomputable section
namespace PS.Jump

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {r C q : ℝ} {K l : ℕ}

/-- Each undirected edge crossing the infected set occurs exactly once,
oriented from infected to susceptible. -/
def cut (G : SimpleGraph V) (S : Finset V) :=
  univ.filter (fun e : V × V => e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2)

def birth (G : SimpleGraph V) (r : ℝ) (S : Finset V) : ℝ :=
  r * (cut G S).card

def tick (G : SimpleGraph V) (r C : ℝ) (f : Finset V → ℝ) (S : Finset V) :=
  ((C - (S.card : ℝ) - birth G r S) * f S +
    (∑ x ∈ S, f (S.erase x)) +
    r * (∑ e ∈ cut G S, f (insert e.2 S))) / C

/-- A common upper bound on the total effective rate. -/
def capacity (V : Type) [Fintype V] (r : ℝ) :=
  (Fintype.card V : ℝ) + r * (Fintype.card V : ℝ)^2

theorem holding_nonneg (hr : 0 ≤ r) (hcap : capacity V r ≤ C) (S : Finset V) :
    0 ≤ C - (S.card : ℝ) - birth G r S := by
  have hc := card_le_univ (cut G S)
  rw [Fintype.card_prod, ← pow_two] at hc
  have hc' : ((cut G S).card : ℝ) ≤ (Fintype.card V : ℝ)^2 := by exact_mod_cast hc
  have hs : (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
  unfold capacity at hcap
  unfold birth
  linarith [mul_le_mul_of_nonneg_left hc' hr]

theorem tick_mono (hr : 0 ≤ r) (hC : 0 < C) (hcap : capacity V r ≤ C)
    {f g : Finset V → ℝ} (h : ∀ S, f S ≤ g S) (S : Finset V) :
    tick G r C f S ≤ tick G r C g S := by
  unfold tick
  exact div_le_div_of_nonneg_right (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (h S) (holding_nonneg hr hcap _))
    (sum_le_sum fun _ _ => h _))
    (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => h _) hr)) hC.le

theorem tick_affine (hC : 0 < C) (u v : ℝ) (f : Finset V → ℝ) (S : Finset V) :
    tick G r C (fun A => f A * u + v) S = tick G r C f S * u + v := by
  unfold tick birth
  simp only [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
  field_simp
  ring

theorem tick_card (hC : 0 < C) (f : ℕ → ℝ) (S : Finset V) :
    tick G r C (fun A => f A.card) S =
      f S.card + ((S.card : ℝ) * (f (S.card-1) - f S.card) +
        birth G r S * (f (S.card+1) - f S.card)) / C := by
  have ha : (∑ x ∈ S, f (S.erase x).card) = (S.card : ℝ) * f (S.card-1) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => by rw [card_erase_of_mem hx]
  have hb : (∑ e ∈ cut G S, f (insert e.2 S).card) =
      ((cut G S).card : ℝ) * f (S.card+1) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro e he
    rw [card_insert_of_not_mem (mem_filter.mp he).2.2.1]
  unfold tick
  rw [ha,hb]
  unfold birth
  field_simp
  ring

theorem tick_const (hC : 0 < C) (c : ℝ) (S : Finset V) :
    tick G r C (fun _ => c) S = c := by
  simpa using tick_card (G := G) (r := r) hC (fun _ => c) S

/-- Same expansion inequality as the paper. -/
def Expansion (G : SimpleGraph V) (d : ℝ) :=
  ∀ S : Finset V, d / 40 * min (S.card : ℝ) ((Fintype.card V : ℝ) - S.card) ≤
    ((cut G S).card : ℝ)

def Bias (G : SimpleGraph V) (r q : ℝ) (K : ℕ) : Prop :=
  ∀ S : Finset V, S.card < K → (S.card : ℝ) ≤ birth G r S * q

theorem bias_of_expansion {d : ℝ} (hex : Expansion G d)
    (hK : 100*K ≤ 99*Fintype.card V)
    (hd : 0 ≤ d) (hr : 0 ≤ r) (hq : 0 ≤ q) (hp : 4000 ≤ d*r*q) :
    Bias G r q K := by
  intro S hs
  have h : 100*(S.card : ℝ) ≤ 99*Fintype.card V := by
    exact_mod_cast (show 100*S.card ≤ 99*Fintype.card V by omega)
  have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hm : (S.card : ℝ) / 100 ≤ min (S.card : ℝ) ((Fintype.card V : ℝ) - S.card) :=
    le_min (by linarith) (by linarith)
  have hc := (mul_le_mul_of_nonneg_left hm (show 0 ≤ d/40 by positivity)).trans (hex S)
  unfold birth
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hr) hq)
  linarith [mul_le_mul_of_nonneg_right hp hn]

def g (q : ℝ) (K k : ℕ) : ℝ := if k < K then q^k else 0

theorem g_nonneg (hq : 0 ≤ q) (K k : ℕ) : 0 ≤ g q K k := by
  unfold g
  split <;> positivity

theorem exp_drift {k : ℕ} {b : ℝ} (h : 0 < k) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hb : (k:ℝ) ≤ b*q) :
    (k:ℝ) * (q^(k-1)-q^k) + b * (q^(k+1)-q^k) ≤ 0 := by
  have he : q^k = q^(k-1)*q := by
    rw [← pow_succ, Nat.sub_add_cancel h]
  rw [pow_succ, he]
  have hm := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb)
    (mul_nonneg (pow_nonneg hq (k-1)) (sub_nonneg.mpr hq1))
  linarith

theorem g_drift (hr : 0 ≤ r) (hC : 0 < C) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hb : Bias G r q K) (S : Finset V) (hs : 0 < S.card) (hk : S.card < K) :
    tick G r C (fun A => g q K A.card) S ≤ g q K S.card := by
  rw [tick_card hC, add_le_iff_nonpos_right]
  apply div_nonpos_of_nonpos_of_nonneg _ hC.le
  have hu : g q K (S.card+1) ≤ q^(S.card+1) := by unfold g; split <;> simp [pow_nonneg hq]
  have he : g q K S.card = q^S.card := if_pos hk
  have hd : g q K (S.card-1) = q^(S.card-1) := if_pos (by omega)
  rw [he, hd]
  have hbr : 0 ≤ birth G r S := mul_nonneg hr (Nat.cast_nonneg _)
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub hu le_rfl) hbr)) (exp_drift hs hq hq1 (hb S hk))

/-- This bound also applies at K and above. Only recoveries at K can
make the zero potential positive again. -/
theorem g_drift_global (hr : 0 ≤ r) (hC : 0 < C) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hb : Bias G r q K) (S : Finset V) (hs : 0 < S.card) :
    tick G r C (fun A => g q K A.card) S ≤ g q K S.card +
      (Fintype.card V : ℝ)*q^(K-1)/C := by
  rcases lt_or_ge S.card K with hk|hk
  · exact (g_drift hr hC hq hq1 hb S hs hk).trans (le_add_of_nonneg_right (by positivity))
  rw [tick_card hC]
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ hC.le
  have hd : g q K (S.card-1) ≤ q^(K-1) := by
    unfold g
    split
    · exact pow_le_pow_of_le_one hq hq1 (by omega)
    · positivity
  have he : g q K S.card = 0 := if_neg (by omega)
  have hu : g q K (S.card+1) = 0 := if_neg (by omega)
  rw [he, hu, sub_zero, sub_zero, mul_zero, add_zero]
  exact mul_le_mul (by exact_mod_cast card_le_univ S) hd
    (g_nonneg hq _ _) (Nat.cast_nonneg _)

/-- Lower hit by tick n before an upper hit, with both boundaries absorbing.
Set B to the vertex count plus one to remove the upper boundary. -/
def lower (G : SimpleGraph V) (r C : ℝ) (l B : ℕ) : ℕ → Finset V → ℝ
  | 0, S => if S.card ≤ l then 1 else 0
  | n+1, S => if S.card ≤ l then 1 else
      if B ≤ S.card then 0 else tick G r C (lower G r C l B n) S

theorem lower_range (hr : 0 ≤ r) (hC : 0 < C) (hcap : capacity V r ≤ C)
    (l B n : ℕ) (S : Finset V) : 0 ≤ lower G r C l B n S ∧ lower G r C l B n S ≤ 1 := by
  induction n generalizing S with
  | zero => unfold lower; split <;> simp
  | succ n ih =>
    rw [lower]
    split
    · simp
    split
    · simp
    exact ⟨(tick_const (G := G) (r := r) hC 0 S).ge.trans
      (tick_mono hr hC hcap (fun A => (ih A).1) S),
      (tick_mono hr hC hcap (fun A => (ih A).2) S).trans (tick_const hC 1 S).le⟩

theorem lower_estimate {B : ℕ} {e : ℝ} (hr : 0 ≤ r) (hC : 0 < C)
    (hcap : capacity V r ≤ C) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hl : l < K) (he : 0 ≤ e)
    (hd : ∀ S : Finset V, l < S.card → S.card < B →
      tick G r C (fun A => g q K A.card) S ≤ g q K S.card + e)
    (n : ℕ) (S : Finset V) :
    lower G r C l B n S * q^l ≤ g q K S.card + (n:ℝ)*e := by
  have hbound (A : Finset V) (ha : A.card ≤ l) : q^l ≤ g q K A.card := by
    rw [g, if_pos (lt_of_le_of_lt ha hl)]
    exact pow_le_pow_of_le_one hq hq1 ha
  induction n generalizing S with
  | zero =>
    rw [lower, Nat.cast_zero, zero_mul, add_zero]
    split
    · rw [one_mul]; exact hbound S (by assumption)
    · rw [zero_mul]; exact g_nonneg hq _ _
  | succ n ih =>
    rw [lower]
    split
    · rw [one_mul]
      exact (hbound S (by assumption)).trans (le_add_of_nonneg_right (by positivity))
    rename_i h1
    split
    · rw [zero_mul]
      exact add_nonneg (g_nonneg hq _ _) (by positivity)
    rename_i h2
    have hm := tick_mono (G := G) hr hC hcap
      (f := fun A => lower G r C l B n A * q^l + 0)
      (g := fun A => g q K A.card * 1 + (n:ℝ)*e)
      (fun A => by simpa using ih A) S
    rw [tick_affine hC, tick_affine hC, add_zero, mul_one] at hm
    rw [Nat.cast_succ]
    linarith [hd S (lt_of_not_ge h1) (lt_of_not_ge h2)]

theorem first_passage (hr : 0 ≤ r) (hC : 0 < C)
    (hcap : capacity V r ≤ C) (hq : 0 < q) (hq1 : q ≤ 1) (hl : l < K)
    (hb : Bias G r q K) (n : ℕ) (S : Finset V) (hs : l ≤ S.card) (hk : S.card < K) :
    lower G r C l K n S ≤ q^(S.card-l) := by
  have hd := lower_estimate (G := G) (B := K) hr hC hcap hq.le hq1 hl (le_refl (0:ℝ))
    (fun A h1 h2 => by
      rw [add_zero]
      exact g_drift hr hC hq.le hq1 hb A (by omega) h2) n S
  rw [g, if_pos hk, mul_zero, add_zero] at hd
  apply le_of_mul_le_mul_right _ (pow_pos hq l)
  rwa [← pow_add, Nat.sub_add_cancel hs]

theorem repeated_downcrossing (hr : 0 ≤ r) (hC : 0 < C)
    (hcap : capacity V r ≤ C) (hq : 0 < q) (hq1 : q ≤ 1) (hl : l < K)
    (hb : Bias G r q K) (n : ℕ) (S : Finset V) (hk : K ≤ S.card) :
    lower G r C l (Fintype.card V+1) n S ≤
      (n:ℝ) * Fintype.card V / C * q^(K-1-l) := by
  have hd := lower_estimate (G := G) (B := Fintype.card V+1) hr hC hcap hq.le hq1 hl
    (e := (Fintype.card V:ℝ)*q^(K-1)/C) (by positivity)
    (fun A h1 _ => g_drift_global hr hC hq.le hq1 hb A (by omega)) n S
  rw [g, if_neg (not_lt.mpr hk), zero_add] at hd
  apply le_of_mul_le_mul_right _ (pow_pos hq l)
  rw [mul_assoc _ (q^_), ← pow_add, Nat.sub_add_cancel (by omega : l ≤ K-1)]
  exact hd.trans (le_of_eq (by ring))

/-- The probability of still being strictly between the absorbing
boundaries 0 and K after n ticks. -/
def delay (G : SimpleGraph V) (r C : ℝ) (K : ℕ) : ℕ → Finset V → ℝ
  | 0, S => if 0 < S.card ∧ S.card < K then 1 else 0
  | n+1, S => if 0 < S.card ∧ S.card < K then tick G r C (delay G r C K n) S else 0

theorem delay_range (hr : 0 ≤ r) (hC : 0 < C) (hcap : capacity V r ≤ C)
    (K n : ℕ) (S : Finset V) : 0 ≤ delay G r C K n S ∧ delay G r C K n S ≤ 1 := by
  induction n generalizing S with
  | zero => unfold delay; split <;> simp
  | succ n ih =>
    rw [delay]
    split
    · exact ⟨(tick_const (G := G) (r := r) hC 0 S).ge.trans
        (tick_mono hr hC hcap (fun A => (ih A).1) S),
        (tick_mono hr hC hcap (fun A => (ih A).2) S).trans (tick_const hC 1 S).le⟩
    · simp

theorem delay_anti (hr : 0 ≤ r) (hC : 0 < C) (hcap : capacity V r ≤ C)
    (K : ℕ) (S : Finset V) : Antitone (fun n => delay G r C K n S) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing S with
  | zero =>
    by_cases hh : 0 < S.card ∧ S.card < K
    · rw [show delay G r C K 0 S = 1 by rw [delay, if_pos hh]]
      exact (delay_range hr hC hcap K 1 S).2
    · simp only [delay, if_neg hh, le_refl]
  | succ n ih =>
    rw [delay]
    conv_rhs => rw [delay]
    split
    · exact tick_mono hr hC hcap ih S
    · exact le_rfl

/-- The expected number of ticks before either boundary, capped at n. -/
def ticks (G : SimpleGraph V) (r C : ℝ) (K : ℕ) (n : ℕ) (S : Finset V) :=
  ∑ i ∈ range n, delay G r C K i S

theorem tick_sum (G : SimpleGraph V) (r C : ℝ) (n : ℕ)
    (f : ℕ → Finset V → ℝ) (S : Finset V) :
    tick G r C (fun A => ∑ i ∈ range n, f i A) S =
      ∑ i ∈ range n, tick G r C (f i) S := by
  unfold tick
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  rw [← mul_sum, ← mul_sum]
  rw [sum_comm (s := S), sum_comm (s := cut G S)]

theorem ticks_succ (G : SimpleGraph V) (r C : ℝ) (K n : ℕ) (S : Finset V) :
    ticks G r C K (n+1) S =
      if 0 < S.card ∧ S.card < K then 1 + tick G r C (ticks G r C K n) S else 0 := by
  unfold ticks
  rw [sum_range_succ']
  by_cases hh : 0 < S.card ∧ S.card < K
  · rw [if_pos hh,tick_sum]
    simp only [delay,if_pos hh, add_comm]
  · simp only [delay,if_neg hh,sum_const_zero,zero_add]

def budget (C : ℝ) (K k : ℕ) : ℝ := 2 * ((K-k : ℕ) : ℝ) * C

theorem budget_drift (hr : 0 ≤ r) (hC : 0 < C) (hq : q ≤ 1/3)
    (hb : Bias G r q K) (S : Finset V) (hs : 0 < S.card) (hk : S.card < K) :
    1 + tick G r C (fun A => budget C K A.card) S ≤ budget C K S.card := by
  have hb0 : 0 ≤ birth G r S := mul_nonneg hr (Nat.cast_nonneg _)
  have hb3 : 3*(S.card:ℝ) ≤ birth G r S := by
    linarith [hb S hk, mul_le_mul_of_nonneg_left hq hb0]
  have hs1 : 1 ≤ (S.card:ℝ) := by exact_mod_cast hs
  have hm : budget C K (S.card-1) = budget C K S.card + 2*C := by
    unfold budget
    rw [show K-(S.card-1) = K-S.card+1 by omega,Nat.cast_add,Nat.cast_one]
    ring
  have hp : budget C K (S.card+1) = budget C K S.card - 2*C := by
    unfold budget
    rw [show K-S.card = K-(S.card+1)+1 by omega,Nat.cast_add,Nat.cast_one]
    ring
  rw [tick_card hC,hm,hp]
  have haux : (S.card:ℝ) * (budget C K S.card + 2*C - budget C K S.card) +
      birth G r S * (budget C K S.card - 2*C - budget C K S.card) ≤ (-1)*C := by
    linarith [mul_le_mul_of_nonneg_right hb3 hC.le, mul_le_mul_of_nonneg_right hs1 hC.le]
  linarith [(div_le_iff₀ hC).mpr haux]

theorem mean_ticks (hr : 0 ≤ r) (hC : 0 < C) (hcap : capacity V r ≤ C)
    (hq : q ≤ 1/3) (hb : Bias G r q K) (n : ℕ) (S : Finset V) :
    ticks G r C K n S ≤ budget C K S.card := by
  induction n generalizing S with
  | zero =>
    simp only [ticks,range_zero,sum_empty,budget]
    positivity
  | succ n ih =>
    rw [ticks_succ]
    split
    · rename_i hs
      exact le_trans (add_le_add le_rfl (tick_mono hr hC hcap
        (g := fun A => budget C K A.card) ih S)) (budget_drift hr hC hq hb S hs.1 hs.2)
    · unfold budget
      positivity

theorem delay_estimate (hr : 0 ≤ r) (hC : 0 < C) (hcap : capacity V r ≤ C)
    (hq : q ≤ 1/3) (hb : Bias G r q K) (hk : K ≤ Fintype.card V) (n : ℕ) (S : Finset V) :
    ((n:ℝ)+1) * delay G r C K n S ≤ 2 * Fintype.card V * C := by
  calc
    _ = ∑ _ ∈ range (n+1), delay G r C K n S := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
    _ ≤ ticks G r C K (n+1) S :=
      sum_le_sum fun i hi => delay_anti hr hC hcap K S (Nat.le_of_lt_succ (mem_range.mp hi))
    _ ≤ budget C K S.card := mean_ticks hr hC hcap hq hb _ S
    _ ≤ _ := by
      unfold budget
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr ((Nat.sub_le K S.card).trans hk)) (by norm_num)) hC.le


/-- Started at zero, this chain cannot increase. The upper-boundary
indicator is absorbed on reaching either 0 or a set of size at least K. -/
def upper (G : SimpleGraph V) (r C : ℝ) (K : ℕ) : ℕ → Finset V → ℝ
  | 0, S => if K ≤ S.card then 1 else 0
  | n+1, S => if K ≤ S.card then 1 else
      if S.card ≤ 0 then 0 else tick G r C (upper G r C K n) S

theorem tick_add (G : SimpleGraph V) (r C : ℝ) (f h : Finset V → ℝ) (S : Finset V) :
    tick G r C (fun A => f A + h A) S = tick G r C f S + tick G r C h S := by
  unfold tick
  simp only [sum_add_distrib]
  ring

theorem upper_partition (hC : 0 < C) (hK : 0 < K) (n : ℕ) (S : Finset V) :
    upper G r C K n S + lower G r C 0 K n S + delay G r C K n S = 1 := by
  induction n generalizing S with
  | zero =>
    rw [upper,lower,delay]
    split_ifs <;> try omega
    all_goals norm_num
  | succ n ih =>
    rw [upper, lower, delay]
    rcases lt_or_ge S.card K with hu|hu
    · rw [if_neg (not_le.mpr hu), if_neg (not_le.mpr hu)]
      rcases le_or_gt S.card 0 with hl|hl
      · rw [if_pos hl, if_pos hl, if_neg (fun h => (not_lt_of_ge hl) h.1)]
        ring
      · rw [if_neg (not_le.mpr hl), if_neg (not_le.mpr hl), if_pos ⟨hl,hu⟩]
        rw [← tick_add, ← tick_add]
        simp only [ih]
        exact tick_const hC 1 S
    · rw [if_pos hu, if_neg (by omega : ¬ S.card ≤ 0), if_pos hu,
          if_neg (fun h => (not_lt_of_ge hu) h.2)]
      ring

theorem upper_range (hr : 0 ≤ r) (hC : 0 < C) (hcap : capacity V r ≤ C)
    (K n : ℕ) (S : Finset V) : 0 ≤ upper G r C K n S ∧ upper G r C K n S ≤ 1 := by
  induction n generalizing S with
  | zero => unfold upper; split <;> simp
  | succ n ih =>
    rw [upper]
    split
    · simp
    split
    · simp
    exact ⟨(tick_const (G := G) (r := r) hC 0 S).ge.trans
      (tick_mono hr hC hcap (fun A => (ih A).1) S),
      (tick_mono hr hC hcap (fun A => (ih A).2) S).trans (tick_const hC 1 S).le⟩

theorem upper_bound_from_below (hr : 0 ≤ r) (hC : 0 < C)
    (hcap : capacity V r ≤ C) (hq : 0 < q) (hq1 : q ≤ 1/3)
    (hb : Bias G r q K) (hk : K ≤ Fintype.card V) (n : ℕ) (S : Finset V) (hs : S.card < K) :
    1 - q^S.card - 2 * Fintype.card V * C / ((n:ℝ)+1) ≤ upper G r C K n S := by
  have hK : 0 < K := by omega
  have h1 := first_passage hr hC hcap hq (by linarith) hK hb n S (Nat.zero_le _) hs
  rw [Nat.sub_zero] at h1
  have h2 := delay_estimate hr hC hcap hq1 hb hk n S
  rw [mul_comm] at h2
  have h3 := (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr h2
  linarith [upper_partition (r := r) (G := G) hC hK n S]


/-- Including even fictitious arrows between non-neighbours is harmless:
their entire contribution is a self-loop. -/
def arrow (G : SimpleGraph V) (S : Finset V) (e : V × V) :=
  if e.1 ∈ S ∧ G.Adj e.1 e.2 then insert e.2 S else S

theorem null_terms {W : Type} [Fintype W] [DecidableEq W] (D : Finset W)
    (f : W → ℝ) (c : ℝ) (hc : ∀ x, x ∉ D → f x = c) :
    (∑ x, f x) = (∑ x ∈ D, f x) + ((Fintype.card W : ℝ) - D.card)*c := by
  have hd : (∑ x, (f x - c)) = ∑ x ∈ D, (f x - c) := by
    symm
    apply sum_subset (subset_univ _)
    intro x _ hx
    rw [hc x hx, sub_self]
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hd
  linarith

/-- At capacity M+rM², one tick is exactly a draw over the M recovery
labels of weight 1 and the M² ordered transmission labels of weight r. -/
theorem tick_full (G : SimpleGraph V) (r : ℝ) (f : Finset V → ℝ) (S : Finset V) :
    tick G r (capacity V r) f S =
      ((∑ x : V, f (S.erase x)) + r * ∑ e : V × V, f (arrow G S e)) / capacity V r := by
  have h1 := null_terms S (fun x => f (S.erase x)) (f S)
    (fun x hx => by simp only [erase_eq_of_not_mem hx])
  have h2 := null_terms (cut G S) (fun e => f (arrow G S e)) (f S) (by
    intro e he
    change f (arrow G S e) = f S
    unfold arrow
    split
    · rename_i hx
      have hh : e.2 ∈ S := by
        by_contra hy
        exact he (mem_filter.mpr ⟨mem_univ _,hx.1,hy,hx.2⟩)
      rw [insert_eq_of_mem hh]
    · rfl)
  have h3 : (∑ e ∈ cut G S, f (arrow G S e)) = ∑ e ∈ cut G S, f (insert e.2 S) := by
    apply sum_congr rfl
    intro e he
    have hx := (mem_filter.mp he).2
    rw [arrow, if_pos ⟨hx.1,hx.2.2⟩]
  dsimp only at h1 h2
  rw [h1,h2,h3,Fintype.card_prod,Nat.cast_mul]
  unfold tick birth capacity
  ring

end PS.Jump
