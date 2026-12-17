import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Finite words with prescribed label counts, for Poisson splitting. -/

open Finset
open scoped Classical Nat
noncomputable section
namespace PS.ClockAssignment

variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

def count (w : Fin n → A) (a : A) : ℕ :=
  (univ.filter (fun i => w i = a)).card

abbrev WordsWith (n : ℕ) (k : A → ℕ) :=
  {w : Fin n → A // ∀ a, count w a = k a}

omit [Fintype A] in
theorem count_eq_fiber (w : Fin n → A) (a : A) :
    count w a = Fintype.card {i // w i = a} := by
  symm
  exact Fintype.card_of_subtype _ (by simp [count])

theorem sum_count (w : Fin n → A) : ∑ a, count w a = n := by
  classical
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (f := w)
    (t := (univ : Finset A)) (fun _ _ => mem_univ _)
  simpa only [count, card_univ, Fintype.card_fin] using h.symm

/-- The positions marked true in a binary word form an arbitrary subset
of the right size. -/
def binaryPositions (n k : ℕ) :
    WordsWith n (fun b : Bool => if b then k else n-k) ≃
      ↥((univ : Finset (Fin n)).powersetCard k) where
  toFun w := ⟨univ.filter (fun i => w.val i = true),
    mem_powersetCard.mpr ⟨subset_univ _, w.property true⟩⟩
  invFun s := ⟨fun i => decide (i ∈ s.val), by
    have hs := (mem_powersetCard.mp s.property).2
    have ht : univ.filter (fun i => decide (i ∈ s.val) = true) = s.val := by
      ext i
      simp
    have hf : univ.filter (fun i => decide (i ∈ s.val) = false) = s.valᶜ := by
      ext i
      simp
    intro b
    cases b
    · change (univ.filter (fun i => decide (i ∈ s.val) = false)).card = n-k
      rw [hf, card_compl, Fintype.card_fin, hs]
    · change (univ.filter (fun i => decide (i ∈ s.val) = true)).card = k
      rw [ht,hs]⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    change decide (i ∈ univ.filter (fun j => w.val j = true)) = w.val i
    cases h : w.val i <;> simp [h]
  right_inv s := by
    apply Subtype.ext
    ext i
    simp

theorem card_binary_words (n k : ℕ) :
    Fintype.card (WordsWith n (fun b : Bool => if b then k else n-k)) = n.choose k := by
  rw [Fintype.card_congr (binaryPositions n k), Fintype.card_coe, card_powersetCard,
    card_univ, Fintype.card_fin]

/-- The family of all positions carrying a given label is the fiber of
that label projection. -/
abbrev Numberings (w : WordsWith n (k : A → ℕ)) :=
  ∀ a, Fin (k a) ≃ {i // w.val i = a}

def fromNumbering {k : A → ℕ} (w : WordsWith n k) (e : Numberings w) :
    (Σ a, Fin (k a)) ≃ Fin n :=
  (Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv w.val)

omit [Fintype A] in
theorem fromNumbering_apply {k : A → ℕ} (w : WordsWith n k) (e : Numberings w)
    (a : A) (i : Fin (k a)) : fromNumbering w e ⟨a,i⟩ = (e a i).val := rfl

omit [Fintype A] in
theorem fromNumbering_label {k : A → ℕ} (w : WordsWith n k) (e : Numberings w)
    (x : Fin n) : w.val x = ((fromNumbering w e).symm x).1 := by
  rw [← (fromNumbering w e).apply_symm_apply x]
  conv_rhs => rw [(fromNumbering w e).symm_apply_apply]
  cases (fromNumbering w e).symm x with
  | mk a i => exact (e a i).property

def fiberOfEquiv {k : A → ℕ} (e : (Σ a, Fin (k a)) ≃ Fin n) (a : A) :
    Fin (k a) ≃ {i // (e.symm i).1 = a} :=
  Equiv.ofBijective
    (fun j => ⟨e ⟨a,j⟩, by rw [e.symm_apply_apply]⟩)
    ⟨fun _ _ h => by simpa using e.injective (congrArg Subtype.val h),
      fun i => by
        obtain ⟨⟨b,j⟩, hb⟩ := e.surjective i.val
        have hh := i.property
        rw [← hb, e.symm_apply_apply] at hh
        change b = a at hh
        subst b
        exact ⟨j, Subtype.ext hb⟩⟩

def assignmentOfEquiv {k : A → ℕ} (e : (Σ a, Fin (k a)) ≃ Fin n) : WordsWith n k :=
  ⟨fun i => (e.symm i).1, fun a => by
    rw [count_eq_fiber, ← Fintype.card_congr (fiberOfEquiv e a), Fintype.card_fin]⟩

def numberingsEquiv {k : A → ℕ} :
    (Σ w : WordsWith n k, Numberings w) ≃ ((Σ a, Fin (k a)) ≃ Fin n) :=
  Equiv.ofBijective (fun p => fromNumbering p.1 p.2) ⟨by
    rintro ⟨w,e⟩ ⟨w',e'⟩ h
    have hh : fromNumbering w e = fromNumbering w' e' := h
    have hw : w = w' := by
      apply Subtype.ext
      funext x
      rw [fromNumbering_label w e, fromNumbering_label w' e', hh]
    subst w'
    have he : e = e' := by
      funext a
      apply Equiv.ext
      intro j
      apply Subtype.ext
      exact congrArg (fun f : (Σ a, Fin (k a)) ≃ Fin n => f ⟨a,j⟩) hh
    subst e'
    rfl, by
    intro e
    refine ⟨⟨assignmentOfEquiv e, fiberOfEquiv e⟩, ?_⟩
    ext ⟨a,i⟩
    rfl⟩

/-- Fundamental factorial identity for the number of words with
prescribed label multiplicities. No probabilistic assumptions. -/
theorem card_words_mul_factorials (k : A → ℕ) (h : ∑ a, k a = n) :
    Fintype.card (WordsWith n k) * (∏ a, (k a)!) = n.factorial := by
  classical
  have he : (Σ a, Fin (k a)) ≃ Fin n := Classical.choice (Fintype.card_eq.mp (by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simpa only [Fintype.card_fin] using h))
  have hcard : ∀ (w : WordsWith n k), Fintype.card (Numberings w) = ∏ a, (k a)! := by
    intro w
    rw [Fintype.card_pi]
    apply prod_congr rfl
    intro a _
    have hEq : Fin (k a) ≃ {i // w.val i = a} := Classical.choice (Fintype.card_eq.mp (by
      rw [Fintype.card_fin, ← count_eq_fiber, w.property]))
    rw [Fintype.card_equiv hEq, Fintype.card_fin]
  have hh := Fintype.card_congr (numberingsEquiv (n := n) (k := k))
  rw [Fintype.card_sigma, Fintype.card_equiv he, Fintype.card_sigma] at hh
  simpa only [hcard, sum_const, card_univ, Nat.nsmul_eq_mul, Fintype.card_fin, h] using hh

theorem word_weight_by_counts {R : Type*} [CommMonoid R] (w : Fin n → A) (p : A → R) :
    (∏ i, p (w i)) = ∏ a, (p a)^(count w a) := by
  symm
  rw [← prod_fiberwise' (s := (univ : Finset (Fin n))) w p]
  apply prod_congr rfl
  intro a _
  simp [count]

/-- The exact natural-number coefficient, ready for use in any
commutative semiring. -/
theorem card_words_multinomial (k : A → ℕ) (h : ∑ a, k a = n) :
    Fintype.card (WordsWith n k) = Nat.multinomial univ k := by
  have hp : 0 < ∏ a, (k a)! := Nat.prod_factorial_pos _ _
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [Nat.multinomial_spec, h, mul_comm]
  exact card_words_mul_factorials k h

/-- Sum iid-like pattern weights by multiplicity. This applies to
arbitrary ENNReal weights, including zero and infinity. -/
theorem sum_weight_multinomial {R : Type*} [CommSemiring R] (k : A → ℕ)
    (h : ∑ a, k a = n) (p : A → R) :
    (∑ w : WordsWith n k, ∏ i, p (w.val i)) =
      (Nat.multinomial univ k : R) * ∏ a, (p a)^k a := by
  have hw (w : WordsWith n k) : (∏ i, p (w.val i)) = ∏ a, (p a)^k a := by
    rw [word_weight_by_counts]
    exact prod_congr rfl fun a _ => by rw [w.property]
  simp only [hw, sum_const, card_univ, nsmul_eq_mul, card_words_multinomial k h]

/-- Summing iid weights over words with the same counts reduces to the
usual multinomial weight, expressed without any division by label weights. -/
theorem sum_weight_mul_factorials (k : A → ℕ) (h : ∑ a, k a = n) (p : A → ℝ) :
    (∑ w : WordsWith n k, ∏ i, p (w.val i)) * (∏ a, ((k a)! : ℝ)) =
      (n.factorial : ℝ) * ∏ a, (p a)^k a := by
  have hw (w : WordsWith n k) : (∏ i, p (w.val i)) = ∏ a, (p a)^k a := by
    rw [word_weight_by_counts]
    exact prod_congr rfl fun a _ => by rw [w.property]
  simp only [hw, sum_const, card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (WordsWith n k) : ℝ) * (∏ a, ((k a)! : ℝ)) = n.factorial := by
    exact_mod_cast card_words_mul_factorials k h
  rw [mul_right_comm, hc]

end PS.ClockAssignment
