import PS.Critical
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniformized, finite-volume contact process. No independence assumptions:
all averages here are sums over the actual words defined in PS.Words. -/
open Finset
open scoped Classical
noncomputable section
namespace PS.Barrier
variable {G : Graph} {n m a b k c : ℕ} {V : Set ℕ → ℝ}

def Drift (G : Graph) (n m a b : ℕ) (V : Set ℕ → ℝ) : Prop :=
  ∀ A : Set ℕ, ∑ e : Letter n m a b, (V (step G A e) - V A) ≤ 0

theorem snoc_run (G : Graph) (A : Set ℕ) (w : Word n m a b k) (e : Letter n m a b) :
    run G A (k+1) (Fin.snoc w e) = step G (run G A k w) e := by
  simp only [run, Fin.snoc_castSucc, Fin.snoc_last]

theorem sum_words (F : Word n m a b (k+1) → ℝ) :
    (∑ w, F w) = ∑ w : Word n m a b k, ∑ e : Letter n m a b, F (Fin.snoc w e) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k+1) => Letter n m a b)) F,
      Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem drift_iterate (h : Drift G n m a b V) (A : Set ℕ) (k : ℕ) :
    ∑ w : Word n m a b k, (V (run G A k w) - V A) ≤ 0 := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [sum_words]
    calc
      _ ≤ ∑ w : Word n m a b k, ∑ _e : Letter n m a b,
          (V (run G A k w) - V A) := by
        refine sum_le_sum fun w _ => ?_
        rw [← sub_nonpos, ← Finset.sum_sub_distrib]
        simp only [snoc_run, sub_sub_sub_cancel_right]
        exact h _
      _ ≤ 0 := by
        rw [Finset.sum_comm]
        exact sum_nonpos fun _ _ => ih

def bit (P : Prop) : ℝ := if P then 1 else 0

theorem sum_bit {α : Type} [Fintype α] (P : α → Prop) :
    (∑ x, bit (P x)) = (count P : ℝ) := by
  unfold bit count
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [Subsingleton.elim (Fintype.ofFinite {x // P x}) (Subtype.fintype P)]
  exact (Fintype.card_subtype P).symm

theorem fraction_check (hf : Fraction G n m a b k c) :
    (∑ _w : Word n m a b k, (1:ℝ)) ≤
      (c:ℝ) * ∑ w : Word n m a b k, bit (Esc G w) := by
  have ht := sum_bit (fun _ : Word n m a b k => True)
  simp only [bit, if_true] at ht
  rw [ht, sum_bit]
  unfold Fraction at hf
  exact_mod_cast hf

theorem count_obstruction (hn : 0 < n) (hf : Fraction G n m a b k c)
    (hd : Drift G n m a b V) {B : ℝ} (hp : 0 ≤ B)
    (he : ∀ w : Word n m a b k, B * bit (Esc G w) ≤ V (run G {0} k w)) :
    B ≤ (c:ℝ) * V {0} := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hj : 0 < (Fintype.card (Word n m a b k) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hd' := drift_iterate hd {0} k
  rw [sum_sub_distrib, sub_nonpos] at hd'
  have h1 := mul_le_mul_of_nonneg_left (fraction_check hf) hp
  rw [mul_left_comm B (c:ℝ), mul_sum (a := B) (f := fun w : Word n m a b k => bit (Esc G w))] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum (fun w _ => he w)).trans hd') (Nat.cast_nonneg c))
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h2
  rw [mul_comm B, mul_left_comm (c:ℝ)] at h2
  exact le_of_mul_le_mul_left h2 hj

/-- A sequence of finite certificates rules out membership in the word rate set.
A different box may be used for every proposed survival lower bound. -/
theorem critical_barrier {r : ℝ}
    (cert : ∀ c : ℕ, 0 < c → ∃ n : ℕ, 0 < n ∧
      ∀ m : ℕ, n ≤ m → ∀ a b : ℕ, (a:ℝ)/((b:ℝ)+1) ≤ r →
        ∃ (V : Set ℕ → ℝ) (B : ℝ), 0 ≤ B ∧ (c:ℝ) * V {0} < B ∧
          Drift G n m a b V ∧ ∀ k (w : Word n m a b k),
            B * bit (Esc G w) ≤ V (run G {0} k w)) :
    r ∈ critical G := by
  apply not_rate_lower
  rintro ⟨_,c,hc,boxes⟩
  obtain ⟨n,hn,H⟩ := cert c hc
  obtain ⟨m,hm,hm'⟩ := boxes n hn
  obtain ⟨a,b,k,hq,hf⟩ := hm' m le_rfl
  obtain ⟨V,B,hB,hsmall,hd,he⟩ := H m hm a b hq
  exact (not_le_of_gt hsmall) (count_obstruction hn hf hd hB (he k))

end PS.Barrier
