import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Counting restrictions of a uniform random permutation without replacement.
The argument works with finite cardinalities, so no distributional
assumption is needed about the images of distinct positions.
-/

open Finset
open scoped Classical Nat
noncomputable section
namespace PS.ExpanderCount

variable {V : Type} [Fintype V] [DecidableEq V]

/-- View a permutation as an embedding of the selected positions and an
embedding of the remaining positions into the unused images. -/
def splitPerm (T : Finset V) :
    Equiv.Perm V ≃ Σ f : (↥T ↪ V), {x : V // x ∉ T} ↪ ↥(Set.range f)ᶜ :=
  (Equiv.embeddingEquivOfFinite V).symm.trans
    ((Equiv.embeddingCongr (Equiv.sumCompl (· ∈ T)).symm (Equiv.refl V)).trans
      Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted)

theorem splitPerm_left (T : Finset V) (p : Equiv.Perm V) (a : T) :
    (splitPerm T p).1 a = p a := rfl

/-- Require the selected positions to land inside the specified set. -/
abbrev PermHits (T S : Finset V) :=
  {p : Equiv.Perm V // ∀ a : T, p a ∈ S}

def splitHits (T S : Finset V) :
    PermHits T S ≃
      Σ f : {f : (↥T ↪ V) // ∀ a : T, f a ∈ S}, {x : V // x ∉ T} ↪ ↥(Set.range f.val)ᶜ :=
  ((splitPerm T).subtypeEquiv (by
    intro p
    simp [splitPerm_left])).trans
    (Equiv.subtypeSigmaEquiv _ _)

/-- A ratio bound for descending factorials: conditional on prior distinct
hits, removing one success from the smaller and larger pools cannot increase
the relative size of the smaller pool. -/
theorem descFactorial_ratio (s m k : ℕ) (h : s ≤ m) :
    (s.descFactorial k : ℝ) * (m : ℝ)^k ≤ (m.descFactorial k : ℝ) * (s : ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
      simp only [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
      have hc : ((s-k : ℕ) : ℝ) * (m : ℝ) ≤ ((m-k : ℕ) : ℝ) * (s : ℝ) := by
        by_cases hks : k ≤ s
        · rw [Nat.cast_sub hks, Nat.cast_sub (hks.trans h)]
          have hk := mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ (m : ℝ) by exact_mod_cast h)
            (show (0 : ℝ) ≤ k by positivity)
          nlinarith
        · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hks), Nat.cast_zero, zero_mul]
          positivity
      calc
        _ = ((s.descFactorial k : ℝ) * (m : ℝ)^k) *
            (((s-k : ℕ) : ℝ) * (m : ℝ)) := by ring
        _ ≤ ((m.descFactorial k : ℝ) * (s : ℝ)^k) *
            (((m-k : ℕ) : ℝ) * (s : ℝ)) := mul_le_mul ih hc (by positivity) (by positivity)
        _ = _ := by ring

/-- Exact number of permutations whose restriction maps T into S. -/
theorem card_permHits (T S : Finset V) :
    Fintype.card (PermHits T S) =
      S.card.descFactorial T.card * (Fintype.card V - T.card)! := by
  classical
  rw [Fintype.card_congr (splitHits T S), Fintype.card_sigma]
  have hleft :
      Fintype.card {f : (↥T ↪ V) // ∀ a : T, f a ∈ S} =
        S.card.descFactorial T.card := by
    let e : {f : (↥T ↪ V) // ∀ a : T, f a ∈ S} ≃ (↥T ↪ ↥S) :=
      Equiv.codRestrict _ (S : Set V)
    rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe]
  have hright (f : {f : (↥T ↪ V) // ∀ a : T, f a ∈ S}) :
      Fintype.card ({x : V // x ∉ T} ↪ ↥(Set.range f.val)ᶜ) =
        (Fintype.card V - T.card)! := by
    have hT : Fintype.card {x : V // x ∉ T} = Fintype.card V - T.card := by
      change Fintype.card (↥((T : Set V)ᶜ)) = _
      rw [Fintype.card_compl_set]
      change Fintype.card V - Fintype.card (↥T) = _
      rw [Fintype.card_coe]
    have hf : Fintype.card (↥((Set.range f.val)ᶜ)) = Fintype.card V - T.card := by
      rw [Fintype.card_compl_set, Fintype.card_range, Fintype.card_coe]
    rw [Fintype.card_embedding_eq, hT, hf, Nat.descFactorial_self]
  simp only [hright, sum_const, card_univ, Nat.nsmul_eq_mul, hleft]

/-- Uniform sampling of a permutation obeys the independent-trial upper
bound for hitting a fixed target set at all specified positions. Repeated
targets are not assumed independent: the exact count above removes them. -/
theorem normalized_permHits_le (T S : Finset V) (hM : 0 < Fintype.card V) :
    (Fintype.card (PermHits T S) : ℝ) / (Fintype.card (Equiv.Perm V) : ℝ) ≤
      ((S.card : ℝ) / (Fintype.card V : ℝ)) ^ T.card := by
  have hT : T.card ≤ Fintype.card V := card_le_univ T
  have hm : (0 : ℝ) < Fintype.card V := by exact_mod_cast hM
  have hh := descFactorial_ratio S.card (Fintype.card V) T.card (card_le_univ S)
  have hfac :
      (Fintype.card V).descFactorial T.card * (Fintype.card V - T.card)! =
        (Fintype.card V)! := by
    rw [mul_comm]
    exact Nat.factorial_mul_descFactorial hT
  rw [card_permHits, Fintype.card_perm, div_pow]
  apply (div_le_div_iff₀ (by exact_mod_cast Nat.factorial_pos (Fintype.card V))
    (pow_pos hm _)).2
  rw [Nat.cast_mul, ← hfac, Nat.cast_mul]
  convert mul_le_mul_of_nonneg_right hh
    (show (0 : ℝ) ≤ ((Fintype.card V - T.card)! : ℝ) by positivity) using 1 <;> ring

/-- Product version of the without-replacement bound. Each permutation
label has its own list of restricted positions. -/
theorem normalized_familyHits_le {d : ℕ} (T : Fin d → Finset V)
    (S : Finset V) (hM : 0 < Fintype.card V) :
    (Fintype.card {p : Fin d → Equiv.Perm V // ∀ i, ∀ a : T i, p i a ∈ S} : ℝ) /
      (Fintype.card (Fin d → Equiv.Perm V) : ℝ) ≤
      ((S.card : ℝ) / (Fintype.card V : ℝ)) ^ (∑ i, (T i).card) := by
  classical
  let e : {p : Fin d → Equiv.Perm V // ∀ i, ∀ a : T i, p i a ∈ S} ≃
      (∀ i, PermHits (T i) S) := Equiv.subtypePiEquivPi (p := fun i (p : Equiv.Perm V) => ∀ a : T i, p a ∈ S)
  rw [Fintype.card_congr e, Fintype.card_pi, Fintype.card_pi,
    Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib, ← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => by positivity)
    (fun i _ => normalized_permHits_le (T i) S hM)

end PS.ExpanderCount
