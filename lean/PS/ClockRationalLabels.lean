import PS.Clock
import PS.HarrisWordPath
import PS.ClockSpace
import Mathlib.Probability.Distributions.Uniform

/-! Exact aggregation of the replicated rational-clock alphabet, without any
assumption about the law of chronological sorting. -/
namespace PS.ClockRationalLabels
open Finset HarrisWordPath Barrier
open scoped NNReal ENNReal Classical
noncomputable section

/-- A physical clock label (including all candidate arrow targets). -/
abbrev Physical (n m : ℕ) := Fin n × (Unit ⊕ Fin m)
abbrev PhysicalWord (n m k : ℕ) := Fin k → Physical n m

def replica {n m : ℕ} (a b : ℕ) (l : Physical n m) : Type :=
  match l.2 with
  | .inl _ => Fin (b+1)
  | .inr _ => Fin a

instance {n m : ℕ} (a b : ℕ) (l : Physical n m) : Fintype (replica a b l) := by
  rcases l with ⟨_, _ | _⟩ <;> unfold replica <;> infer_instance

def aggregate {n m a b : ℕ} (e : Letter n m a b) : Physical n m :=
  (e.1, match e.2 with
  | .inl _ => .inl ()
  | .inr p => .inr p.1)

def label {n m : ℕ} (l : Physical n m) : Label :=
  match l.2 with
  | .inl _ => .inl l.1.val
  | .inr j => .inr (l.1.val,j.val)

theorem decode_aggregate {n m a b : ℕ} (e : Letter n m a b) :
    label (aggregate e) = decode e := by
  rcases e with ⟨_, _ | ⟨_,_⟩⟩ <;> rfl

def letterEquiv (n m a b : ℕ) : Letter n m a b ≃ (Σ l : Physical n m, replica a b l) where
  toFun e := match e with
    | (x, .inl j) => ⟨(x,.inl ()),j⟩
    | (x, .inr (y,j)) => ⟨(x,.inr y), j⟩
  invFun e := match e with
    | ⟨(x,.inl ()), j⟩ => (x,.inl j)
    | ⟨(x,.inr y), j⟩ => (x,.inr (y,j))
  left_inv := by rintro ⟨x,j | ⟨y,j⟩⟩ <;> rfl
  right_inv := by rintro ⟨⟨x,⟨⟩ | y⟩,j⟩ <;> rfl

theorem letterEquiv_fst {n m a b : ℕ} (e : Letter n m a b) :
    (letterEquiv n m a b e).1 = aggregate e := by
  rcases e with ⟨_, _ | ⟨_,_⟩⟩ <;> rfl

/-- A uniform replicated word factors into a physical word and its
coordinatewise choices of replicas. -/
def wordEquiv (n m a b k : ℕ) :
    Word n m a b k ≃ (Σ w : PhysicalWord n m k, ∀ i, replica a b (w i)) where
  toFun w := ⟨fun i => (letterEquiv n m a b (w i)).1,
    fun i => (letterEquiv n m a b (w i)).2⟩
  invFun w i := (letterEquiv n m a b).symm ⟨w.1 i,w.2 i⟩
  left_inv w := by funext i; exact (letterEquiv n m a b).symm_apply_apply (w i)
  right_inv := by
    rintro ⟨w,u⟩
    dsimp
    have h (i : Fin k) := (letterEquiv n m a b).apply_symm_apply ⟨w i,u i⟩
    let h' : (fun i => letterEquiv n m a b ((letterEquiv n m a b).symm ⟨w i,u i⟩))
        = fun i => (⟨w i,u i⟩ : Σ l : Physical n m, replica a b l) := funext h
    exact congrArg (fun f : Fin k → (Σ l : Physical n m, replica a b l) =>
      (⟨fun i => (f i).1, fun i => (f i).2⟩ :
        Σ w : PhysicalWord n m k, ∀ i, replica a b (w i))) h'

theorem wordEquiv_fst {n m a b k : ℕ} (w : Word n m a b k) :
    (wordEquiv n m a b k w).1 = fun i => aggregate (w i) := by
  funext i
  exact letterEquiv_fst (w i)

/-- The physical intensity uses one recovery clock per source and the same
rational infection rate for each candidate target. -/
def rate {n m : ℕ} (a b : ℕ) (l : Physical n m) : ℝ≥0 :=
  match l.2 with
  | .inl _ => 1
  | .inr _ => (a:ℝ≥0)/(b+1)

theorem rate_agrees {n m : ℕ} (a b : ℕ) (l : Physical n m) :
    ClockSpace.rate ((a:ℝ≥0)/(b+1)) (label l) = rate a b l := by
  rcases l with ⟨_, _ | _⟩ <;> rfl

theorem replica_rate {n m : ℕ} (a b : ℕ) (l : Physical n m) :
    (Fintype.card (replica a b l) : ℝ≥0) / (b+1) = rate a b l := by
  rcases l with ⟨_, u | _⟩
  · cases u
    simp [replica, rate, div_self (show (b:ℝ≥0)+1 ≠ 0 by positivity)]
  · simp [replica, rate]

theorem rate_sum (n m a b : ℕ) : ∑ l : Physical n m, rate a b l = Clock.total n m a b := by
  unfold Clock.total
  simp_rw [← replica_rate a b, ← Finset.sum_div]
  rw [Fintype.card_congr (letterEquiv n m a b), Fintype.card_sigma, Nat.cast_sum]

/-- A single physical label receives its intensity divided by the total. -/
def prob {n m : ℕ} (a b : ℕ) (l : Physical n m) : ℝ :=
  (rate a b l : ℝ)/(Clock.total n m a b : ℝ)

theorem prob_card {n m : ℕ} (hn : 0 < n) (a b : ℕ) (l : Physical n m) :
    prob a b l = (Fintype.card (replica a b l) : ℝ) / Fintype.card (Letter n m a b) := by
  have ht : 0 < Fintype.card (Letter n m a b) := by
    have hi : Nonempty (Letter n m a b) := ⟨(⟨0,hn⟩,.inl ⟨0,Nat.zero_lt_succ b⟩)⟩
    exact Fintype.card_pos
  rw [prob, ← replica_rate a b l, Clock.total]
  push_cast
  field_simp

/-- Exact pushforward expectation for every test of a physical word. The
right side is the product law, including the zero-arrow-rate case a = 0. -/
theorem word_expectation {n m : ℕ} (hn : 0 < n) (a b k : ℕ) (f : PhysicalWord n m k → ℝ) :
    (∑ w : Word n m a b k, f (fun i => aggregate (w i))) /
      Fintype.card (Word n m a b k) =
    ∑ w : PhysicalWord n m k, f w * ∏ i : Fin k, prob a b (w i) := by
  have hsum : (∑ w : Word n m a b k, f (fun i => aggregate (w i))) =
      ∑ p : (Σ w : PhysicalWord n m k, ∀ i, replica a b (w i)), f p.1 := by
    exact Fintype.sum_equiv (wordEquiv n m a b k) _ _ fun w =>
      congrArg f (wordEquiv_fst w).symm
  rw [hsum, Fintype.sum_sigma, sum_div]
  apply Finset.sum_congr rfl
  intro w _
  simp only [sum_const, card_univ, nsmul_eq_mul]
  simp_rw [prob_card hn, prod_div_distrib, prod_const, card_univ, Fintype.card_pi,
    Nat.cast_prod]
  rw [prod_const, card_univ]
  ring


/-- The actual PMF pushforward of a uniform replicated word. -/
def uniformPush {n m a b k : ℕ} (hn : 0 < n) : PMF (PhysicalWord n m k) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact (PMF.uniformOfFintype (Word n m a b k)).map (fun w i => aggregate (w i))

theorem uniformPush_mass {n m a b k : ℕ} (hn : 0 < n) (w : PhysicalWord n m k) :
    uniformPush (a := a) (b := b) hn w =
      ENNReal.ofReal (∏ i : Fin k, prob a b (w i)) := by
  classical
  let f : PhysicalWord n m k → ℝ := fun v => if w = v then 1 else 0
  have h := word_expectation (m := m) hn a b k f
  have hr : (∑ v : PhysicalWord n m k, f v * ∏ i : Fin k, prob a b (v i)) =
      ∏ i : Fin k, prob a b (w i) := by
    rw [Finset.sum_eq_single w]
    · simp [f]
    · intro v _ hv
      simp [f, Ne.symm hv]
    · simp
  rw [hr] at h
  rw [← congrArg ENNReal.ofReal h, ENNReal.ofReal_div_of_pos (Clock.words_pos hn m a b k),
    ENNReal.ofReal_sum_of_nonneg (fun v _ => by simp [f]; split <;> norm_num),
    ENNReal.ofReal_natCast, div_eq_mul_inv, Finset.sum_mul]
  simp [uniformPush, PMF.map_apply, tsum_fintype, f, div_eq_mul_inv, apply_ite]

def runPhysical (G : Graph) (A : Set ℕ) {n m k : ℕ} (w : PhysicalWord n m k) :
    Set ℕ := (List.ofFn (fun i => label (w i))).foldl (fun S e => applyLabel G e S) A

theorem run_aggregate (G : Graph) (A : Set ℕ) {n m a b k : ℕ} (w : Word n m a b k) :
    runPhysical G A (fun i => aggregate (w i)) = run G A k w := by
  simpa only [runPhysical, decode_aggregate] using run_decode G A w


/-- Physical words determine escape directly, even if their candidate labels
have no replica (the zero-rate case). -/
theorem physical_escape_iff (G : Graph) (M : InfinitePath.Marks)
    {n m k : ℕ} (w : PhysicalWord n m k) (stamps : List Stamp) {t : ℝ} (ht : 0 ≤ t)
    (hcover : ∀ x < n, ∀ y, G.Adj x y → y < m)
    (h : exactWord (crop M n m) 0 t stamps)
    (he : stamps.map Prod.snd = List.ofFn (fun i => label (w i))) :
    InfinitePath.exitsBy G M {0} n t ↔ ∃ z, n ≤ z ∧ z ∈ runPhysical G {0} w := by
  rw [exits_crop G M {0} t hcover]
  have hrun : evol G (crop M n m) 0 t {0} = runPhysical G {0} w := by
    rw [chronological_word G (crop M n m) stamps {0} ht h, runPhysical, ← he, List.foldl_map]
  constructor
  · rintro ⟨s, _, hst, z, hz, hnz⟩
    obtain ⟨x, hx, j, hr⟩ := hz
    have hc : InfinitePath.Clear (crop M n m) z s t := by
      intro a ha
      simp [crop, onlySources, not_lt_of_ge hnz] at ha
    exact ⟨z, hnz, hrun ▸ ⟨x, hx, 0+j, InfinitePath.reach_comp hr (.stay hst hc)⟩⟩
  · rintro ⟨z, hnz, hz⟩
    refine ⟨t, ht, le_rfl, z, ?_, hnz⟩
    change z ∈ evol G (crop M n m) 0 t {0}
    rwa [hrun]

def weightedEscape (G : Graph) (n m a b k : ℕ) : ℝ :=
  ∑ w : PhysicalWord n m k, bit (∃ z, n ≤ z ∧ z ∈ runPhysical G {0} w) *
    ∏ i : Fin k, prob a b (w i)

theorem ratio_weighted (G : Graph) {n : ℕ} (hn : 0 < n) (m a b k : ℕ) :
    Clock.ratio G n m a b k = weightedEscape G n m a b k := by
  have h := word_expectation (m := m) hn a b k
    (fun w => bit (∃ z, n ≤ z ∧ z ∈ runPhysical G {0} w))
  simpa only [weightedEscape, run_aggregate, Clock.ratio, Esc] using h

theorem escapeTime_weighted (G : Graph) {n : ℕ} (hn : 0 < n) (m a b : ℕ) (t : ℝ≥0) :
    Clock.escapeTime G n m a b t =
      Clock.mix (Clock.total n m a b * t) (weightedEscape G n m a b) := by
  unfold Clock.escapeTime Clock.mix
  simp_rw [ratio_weighted G hn]

end
end PS.ClockRationalLabels
