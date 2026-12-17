import PS.Clock
import PS.Jump

/-! A fixed-time majority estimate without independence of excursions.
For each of two successive time intervals we use a Poisson number of ticks.
A proof by backward recursion avoids a random restart time within a tick list. -/
open Finset ProbabilityTheory
open scoped NNReal Classical
noncomputable section
namespace PS.Middle
open Jump Clock
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {r C q : ℝ} {K J H : ℕ}

def evolve (G : SimpleGraph V) (r C : ℝ) (f : Finset V → ℝ) : ℕ → Finset V → ℝ
  | 0, S => f S
  | n+1, S => tick G r C (evolve G r C f n) S

def UnitVal (f : Finset V → ℝ) := ∀ S, 0 ≤ f S ∧ f S ≤ 1

theorem evolve_unit (hr : 0 ≤ r) (hC : 0 < C) (hcap : capacity V r ≤ C)
    {f : Finset V → ℝ} (hf : UnitVal f) (n : ℕ) : UnitVal (evolve G r C f n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro S
    rw [evolve]
    exact ⟨(tick_const (G := G) (r := r) hC 0 S).ge.trans
      (tick_mono hr hC hcap (fun A => (ih A).1) S),
      (tick_mono hr hC hcap (fun A => (ih A).2) S).trans (tick_const hC 1 S).le⟩

theorem tick_add (G : SimpleGraph V) (r C : ℝ) (f g : Finset V → ℝ) (S : Finset V) :
    tick G r C (fun A => f A + g A) S = tick G r C f S + tick G r C g S := by
  unfold tick
  simp only [sum_add_distrib]
  ring

theorem early (hr : 0 ≤ r) (hC : 0 < C) (hcap : capacity V r ≤ C)
    {f : Finset V → ℝ} (hf : UnitVal f) {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ S : Finset V, J < S.card → f S ≤ B) (n : ℕ) (S : Finset V) :
    evolve G r C f n S ≤ lower G r C J (Fintype.card V+1) n S + B := by
  induction n generalizing S with
  | zero =>
    rw [evolve,lower]
    split
    · exact (hf S).2.trans (le_add_of_nonneg_right hB)
    · rw [zero_add]
      exact hs S (by omega)
  | succ n ih =>
    by_cases h : S.card ≤ J
    · rw [lower,if_pos h]
      exact (evolve_unit (G := G) hr hC hcap hf (n+1) S).2.trans (le_add_of_nonneg_right hB)
    have hu := card_le_univ S
    rw [evolve,lower,if_neg h,if_neg (by omega : ¬ Fintype.card V+1 ≤ S.card)]
    have ht := tick_mono (G:=G) hr hC hcap ih S
    rw [tick_add,tick_const hC] at ht
    exact ht

def small (V : Type) (H : ℕ) (S : Finset V) : ℝ := if S.card ≤ H then 1 else 0

theorem small_unit (V : Type) (H : ℕ) : UnitVal (small V H) := by
  intro S
  unfold small
  split <;> simp

theorem end_below_hit (hr : 0 ≤ r) (hC : 0 < C) (hcap : capacity V r ≤ C)
    (H n : ℕ) (S : Finset V) :
    evolve G r C (small V H) n S ≤ lower G r C H (Fintype.card V+1) n S := by
  simpa using (early (G:=G) (J:=H) hr hC hcap (small_unit V H) (le_refl (0:ℝ))
    (fun A h => by simp [small,not_le.mpr h]) n S)

theorem mix_add_linear (u : ℝ≥0) {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1)
    (hg : ∀ n, 0 ≤ g n ∧ g n ≤ 1) {a b : ℝ}
    (h : ∀ n, f n ≤ g n + a + (n:ℝ) * b) :
    mix u f ≤ mix u g + a + (u:ℝ) * b := by
  have hs := (((mix_summable u hg).hasSum.add ((poissonPMFRealSum u).mul_right a)).add
    ((mean_identity u).mul_right b))
  rw [one_mul] at hs
  unfold mix
  rw [← hs.tsum_eq]
  refine (mix_summable u hf).tsum_le_tsum (fun n => ?_) hs.summable
  simpa only [mul_add, mul_assoc] using
    mul_le_mul_of_nonneg_left (h n) (poissonPMFReal_nonneg (r:=u) (n:=n))

def window (G : SimpleGraph V) (r : ℝ) (C t : ℝ≥0) (f : Finset V → ℝ) (S : Finset V) :=
  mix (C*t) (fun n => evolve G r C f n S)

theorem window_unit (hr : 0 ≤ r) {C : ℝ≥0} (hC : 0 < (C:ℝ)) (hcap : capacity V r ≤ C)
    {f : Finset V → ℝ} (hf : UnitVal f) (t : ℝ≥0) : UnitVal (window G r C t f) := by
  intro S
  constructor
  · exact tsum_nonneg (fun n => mul_nonneg poissonPMFReal_nonneg
      (evolve_unit (G := G) hr hC hcap hf n S).1)
  · exact mix_le (C*t) (fun n => evolve_unit (G:=G) hr hC hcap hf n S)
      (fun n => (evolve_unit (G:=G) hr hC hcap hf n S).2)

theorem crossing_time (hr : 0 ≤ r) {C : ℝ≥0} (hC : 0 < (C:ℝ))
    (hcap : capacity V r ≤ C) (hq : 0 < q) (hq1 : q ≤ 1) (hj : J < K)
    (hb : Bias G r q K) (t : ℝ≥0) (S : Finset V) (hk : K ≤ S.card) :
    mix (C*t) (fun n => lower G r C J (Fintype.card V+1) n S) ≤
      (t:ℝ) * Fintype.card V * q^(K-1-J) := by
  have he := (mix_linear (C*t) (fun n =>
    lower_range (G:=G) hr hC hcap J (Fintype.card V+1) n S)
    (v := (Fintype.card V:ℝ)/C*q^(K-1-J)) (fun n =>
      (repeated_downcrossing hr hC hcap hq hq1 hj hb n S hk).trans (le_of_eq (by ring))))
  apply he.trans
  rw [NNReal.coe_mul]
  exact le_of_eq (by field_simp; ring)

theorem delay_time (hr : 0 ≤ r) {C : ℝ≥0} (hC : 0 < (C:ℝ))
    (hcap : capacity V r ≤ C) (hq : q ≤ 1/3) (hb : Bias G r q K)
    (hk : K ≤ Fintype.card V) {u : ℝ≥0} (hu : 0 < (u:ℝ)) (S : Finset V) :
    mix (C*u) (fun n => delay G r C K n S) ≤ 2 * Fintype.card V / (u:ℝ) := by
  have h := mix_delay (C*u) (fun n => delay_range (G:=G) hr hC hcap K n S)
    (v := 2 * Fintype.card V * (C:ℝ)) (by positivity)
    (fun n => delay_estimate hr hC hcap hq hb hk n S)
  rw [NNReal.coe_mul] at h
  apply (le_div_iff₀ hu).mpr
  apply le_of_mul_le_mul_right _ hC
  rwa [mul_comm _ (C:ℝ), mul_comm _ (u:ℝ), ← mul_assoc]

theorem late (hr : 0 ≤ r) (hC : 0 < C) (hcap : capacity V r ≤ C)
    (hq : 0 < q) (hq1 : q ≤ 1) (hH : H < K) (hb : Bias G r q K)
    (n : ℕ) (S : Finset V) :
    evolve G r C (small V H) n S ≤
      delay G r C K n S + g q K S.card +
        (n:ℝ) * ((Fintype.card V:ℝ)/C * q^(K-1-H)) := by
  induction n generalizing S with
  | zero =>
    rw [evolve, delay, Nat.cast_zero, zero_mul, add_zero]
    by_cases h : S.card ≤ H
    · rw [small,if_pos h]
      by_cases hx : 0 < S.card
      · rw [if_pos ⟨hx,lt_of_le_of_lt h hH⟩]
        exact le_add_of_nonneg_right (g_nonneg hq.le K S.card)
      · have he : S.card = 0 := by omega
        rw [if_neg (fun hn => hx hn.1),zero_add,g,if_pos (lt_of_le_of_lt h hH),he,pow_zero]
    · rw [small,if_neg h]
      exact add_nonneg (by split <;> simp) (g_nonneg hq.le K S.card)
  | succ n ih =>
    by_cases hk : K ≤ S.card
    · have h := (end_below_hit (G:=G) hr hC hcap H (n+1) S).trans
        (repeated_downcrossing hr hC hcap hq hq1 hH hb (n+1) S hk)
      refine h.trans (le_trans (le_of_eq ?_) (le_add_of_nonneg_left
        (add_nonneg (delay_range (G:=G) hr hC hcap K (n+1) S).1 (g_nonneg hq.le K S.card))))
      ring
    by_cases hs : 0 < S.card
    · have hm := tick_mono (G:=G) hr hC hcap ih S
      rw [tick_add,tick_add,tick_const hC] at hm
      rw [evolve,delay,if_pos ⟨hs,not_le.mp hk⟩]
      refine hm.trans (add_le_add (add_le_add le_rfl (g_drift hr hC hq.le hq1 hb S hs (not_le.mp hk))) ?_)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ n)) (by positivity)
    · have hs0 : S.card = 0 := by omega
      have h1 : g q K S.card = 1 := by simp [g,hs0,show 0 < K by omega]
      rw [h1]
      exact (evolve_unit (G:=G) hr hC hcap (small_unit V H) (n+1) S).2.trans
        ((le_add_of_nonneg_left (delay_range (G:=G) hr hC hcap K (n+1) S).1).trans
          (le_add_of_nonneg_right (by positivity)))

theorem late_window (hr : 0 ≤ r) {C : ℝ≥0} (hC : 0 < (C:ℝ))
    (hcap : capacity V r ≤ C) (hq : 0 < q) (hq' : q ≤ 1/3) (hH : H < K)
    (hb : Bias G r q K) (hk : K ≤ Fintype.card V) {u : ℝ≥0} (hu : 0 < (u:ℝ))
    (S : Finset V) (hs : J ≤ S.card) :
    window G r C u (small V H) S ≤ 2 * Fintype.card V / (u:ℝ) + q^J +
      (u:ℝ) * Fintype.card V * q^(K-1-H) := by
  have hq1 : q ≤ 1 := by linarith
  have hg : g q K S.card ≤ q^J := by
    unfold g
    split
    · exact pow_le_pow_of_le_one hq.le hq1 hs
    · positivity
  refine (mix_add_linear (C*u) (fun n => evolve_unit (G:=G) hr hC hcap (small_unit V H) n S)
    (fun n => delay_range (G:=G) hr hC hcap K n S)
    (fun n => late hr hC hcap hq hq1 hH hb n S)).trans ?_
  refine add_le_add (add_le_add (delay_time hr hC hcap hq' hb hk hu S) hg) (le_of_eq ?_)
  rw [NNReal.coe_mul]
  field_simp
  ring

/-- Failure to be strictly above H at the end of two successive windows.
The intermediate threshold J is used only in the estimate, not in the event. -/
theorem middle_bound (hr : 0 ≤ r) {C : ℝ≥0} (hC : 0 < (C:ℝ))
    (hcap : capacity V r ≤ C) (hq : 0 < q) (hq' : q ≤ 1/3) (hj : J < K) (hH : H < K)
    (hb : Bias G r q K) (hk : K ≤ Fintype.card V) (t : ℝ≥0) {u : ℝ≥0} (hu : 0 < (u:ℝ))
    (S : Finset V) (hs : K ≤ S.card) :
    window G r C t (window G r C u (small V H)) S ≤
      (t:ℝ) * Fintype.card V * q^(K-1-J) +
      (2 * Fintype.card V / (u:ℝ) + q^J + (u:ℝ) * Fintype.card V * q^(K-1-H)) := by
  have hf := window_unit (G:=G) hr hC hcap (small_unit V H) u
  have ht := early (G:=G) hr hC hcap hf (J:=J)
    (B := 2 * Fintype.card V / (u:ℝ) + q^J + (u:ℝ) * Fintype.card V * q^(K-1-H))
    (by positivity) (fun A ha => late_window hr hC hcap hq hq' hH hb hk hu A ha.le)
  have h := mix_add_linear (C*t) (fun n => evolve_unit (G:=G) hr hC hcap hf n S)
    (fun n => lower_range (G:=G) hr hC hcap J (Fintype.card V+1) n S)
    (a := 2 * Fintype.card V / (u:ℝ) + q^J + (u:ℝ) * Fintype.card V * q^(K-1-H))
    (b:=0) (fun n => by simpa using ht n S)
  rw [mul_zero,add_zero] at h
  exact h.trans (add_le_add (crossing_time hr hC hcap hq (by linarith) hj hb t S hs) le_rfl)

theorem ignition (hr : 0 ≤ r) {C : ℝ≥0} (hC : 0 < (C:ℝ))
    (hcap : capacity V r ≤ C) (hq : 0 < q) (hq' : q ≤ 1/3)
    (hb : Bias G r q K) (hk : K ≤ Fintype.card V) {u : ℝ≥0} (hu : 0 < (u:ℝ))
    (S : Finset V) (hs : S.card < K) :
    1 - q^S.card - 2 * Fintype.card V / (u:ℝ) ≤
      mix (C*u) (fun n => upper G r C K n S) := by
  have hK : 0 < K := by omega
  have hs1 := mix_summable (C*u) (fun n => upper_range (G:=G) hr hC hcap K n S)
  have hs2 := mix_summable (C*u) (fun n => lower_range (G:=G) hr hC hcap 0 K n S)
  have hs3 := mix_summable (C*u) (fun n => delay_range (G:=G) hr hC hcap K n S)
  have ht : mix (C*u) (fun n => upper G r C K n S) +
      mix (C*u) (fun n => lower G r C 0 K n S) +
      mix (C*u) (fun n => delay G r C K n S) = 1 := by
    unfold mix
    rw [← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add hs3]
    simpa only [← mul_add, upper_partition hC hK, mul_one] using
      (show (∑' n, poissonPMFReal (C*u) n *
        (upper G r C K n S + lower G r C 0 K n S + delay G r C K n S)) = 1 by
          simp only [upper_partition hC hK, mul_one, (poissonPMFRealSum (C*u)).tsum_eq])
  have hl := mix_le (C*u) (fun n => lower_range (G:=G) hr hC hcap 0 K n S)
    (v := q^S.card) (fun n => by simpa using (first_passage hr hC hcap hq (by linarith) hK hb n S (Nat.zero_le _) hs))
  linarith [delay_time hr hC hcap hq' hb hk hu S]

theorem single_ignition (hr : 0 ≤ r) {C : ℝ≥0} (hC : 0 < (C:ℝ))
    (hcap : capacity V r ≤ C) (hq : 0 < q) (hq' : q ≤ 1/4)
    (hb : Bias G r q K) (hk : K ≤ Fintype.card V) (hK : 1 < K) (x : V) :
    1/2 ≤ mix (C*(8*Fintype.card V)) (fun n => upper G r C K n {x}) := by
  have hM : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have ht : 0 < ((8 * Fintype.card V : ℝ≥0):ℝ) := by
    simp only [NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast]
    positivity
  apply le_trans _ (ignition hr hC hcap hq (by linarith) hb hk ht {x} (by simpa))
  rw [card_singleton,pow_one,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast]
  have h : 2 * (Fintype.card V:ℝ) / (8 * Fintype.card V) = 1/4 := by field_simp; ring
  linarith

end PS.Middle
