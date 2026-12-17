import PS.Jump
import Mathlib.Combinatorics.SimpleGraph.Path

/-!
A finite permutation multigraph produces a simple graph by forgetting
orientations and suppressing loops and repetitions. Only outward arcs
matter when comparing its multiplicity to a cut in the simple graph.
-/

open Finset
open scoped Classical
noncomputable section

namespace PS.Expander

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The simple graph underlying the list of permutations. -/
def graph (p : Fin d → Equiv.Perm V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (∃ i, p i x = y ∨ p i y = x)
  symm := by
    intro x y h
    obtain ⟨hne, i, hi⟩ := h
    exact ⟨Ne.symm hne, i, hi.symm⟩
  loopless := by
    intro x h
    exact h.1 rfl

/-- The multiset of incident vertices, before repetitions are removed and
before suppressing loops, is represented by the two choices of direction. -/
def endpoint (p : Fin d → Equiv.Perm V) (x : V) (i : Bool × Fin d) : V :=
  if i.1 then p i.2 x else (p i.2).symm x

theorem degree_bound (p : Fin d → Equiv.Perm V) (x : V) :
    (univ.filter ((graph p).Adj x)).card ≤ 2 * d := by
  have hsub : univ.filter ((graph p).Adj x) ⊆ univ.image (endpoint p x) := by
    intro y hy
    obtain ⟨_, i, hi⟩ := (mem_filter.mp hy).2
    rcases hi with hi | hi
    · exact mem_image.mpr ⟨(true, i), mem_univ _, by simpa [endpoint] using hi⟩
    · exact mem_image.mpr ⟨(false, i), mem_univ _, by
        change (p i).symm x = y
        rw [← hi]
        exact (p i).symm_apply_apply y⟩
  calc
    _ ≤ (univ.image (endpoint p x)).card := card_le_card hsub
    _ ≤ (univ : Finset (Bool × Fin d)).card := card_image_le
    _ = 2 * d := by simp

/-- An element consists of a permutation label and its source vertex. -/
def outgoing (p : Fin d → Equiv.Perm V) (S : Finset V) : Finset (Fin d × V) :=
  univ.filter (fun a => a.2 ∈ S ∧ p a.1 a.2 ∉ S)

def arc (p : Fin d → Equiv.Perm V) (a : Fin d × V) : V × V :=
  (a.2, p a.1 a.2)

theorem arc_mem_cut (p : Fin d → Equiv.Perm V) (S : Finset V)
    {a : Fin d × V} (h : a ∈ outgoing p S) : arc p a ∈ PS.Jump.cut (graph p) S := by
  obtain ⟨hx, hy⟩ := (mem_filter.mp h).2
  have hne : a.2 ≠ p a.1 a.2 := fun he => hy (he ▸ hx)
  exact mem_filter.mpr ⟨mem_univ _, hx, hy, hne, a.1, Or.inl rfl⟩

theorem cut_compl_card (G : SimpleGraph V) (S : Finset V) :
    (PS.Jump.cut G Sᶜ).card = (PS.Jump.cut G S).card := by
  classical
  have h (T : Finset V) :
      (PS.Jump.cut G T).card ≤ (PS.Jump.cut G Tᶜ).card := by
    apply card_le_card_of_injOn Prod.swap
    · intro a ha
      obtain ⟨hx, hy, hxy⟩ := (mem_filter.mp ha).2
      exact mem_filter.mpr ⟨mem_univ _, by simpa using hy, by simpa using hx, G.symm hxy⟩
    · intro a _ b _ hab
      simpa only [Prod.swap_swap] using congrArg Prod.swap hab
  exact le_antisymm (by simpa using h Sᶜ) (h S)

/-- At most two of the permutations send any particular source to the
same target. This counts ordered pairs, not undirected edges. -/
def MultiplicityTwo (p : Fin d → Equiv.Perm V) : Prop :=
  ∀ x y, (univ.filter (fun i => p i x = y)).card ≤ 2

theorem outgoing_le_two_cut (p : Fin d → Equiv.Perm V)
    (hp : MultiplicityTwo p) (S : Finset V) :
    (outgoing p S).card ≤ 2 * (PS.Jump.cut (graph p) S).card := by
  have hf (e : V × V) :
      ((outgoing p S).filter (fun a => arc p a = e)).card ≤ 2 := by
    calc
      _ ≤ (univ.filter (fun i => p i e.1 = e.2)).card := by
        apply card_le_card_of_injOn Prod.fst
        · intro a ha
          have he := (mem_filter.mp ha).2
          have hx : a.2 = e.1 := congrArg Prod.fst he
          have hy : p a.1 a.2 = e.2 := congrArg Prod.snd he
          exact mem_filter.mpr ⟨mem_univ _, by rw [← hx]; exact hy⟩
        · intro a ha b hb hi
          apply Prod.ext hi
          exact (congrArg Prod.fst (mem_filter.mp ha).2).trans
            (congrArg Prod.fst (mem_filter.mp hb).2).symm
      _ ≤ 2 := hp e.1 e.2
  calc
    _ = ∑ e ∈ PS.Jump.cut (graph p) S,
          ((outgoing p S).filter (fun a => arc p a = e)).card :=
      card_eq_sum_card_fiberwise (fun _ ha => arc_mem_cut p S ha)
    _ ≤ ∑ _e ∈ PS.Jump.cut (graph p) S, 2 :=
      sum_le_sum (fun e _ => hf e)
    _ = 2 * (PS.Jump.cut (graph p) S).card := by simp [Nat.mul_comm]

/-- Since each simple edge appears with multiplicity at most two in the
outward cut, a $d/20$ multiset expansion gives $d/40$ simple expansion. -/
theorem expansion_of_outgoing (p : Fin d → Equiv.Perm V)
    (hp : MultiplicityTwo p)
    (hex : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      d * S.card ≤ 20 * (outgoing p S).card) :
    PS.Jump.Expansion (graph p) (d : ℝ) := by
  intro S
  have half (T : Finset V) (hT : 2 * T.card ≤ Fintype.card V) :
      (d : ℝ) / 40 * (T.card : ℝ) ≤ ((PS.Jump.cut (graph p) T).card : ℝ) := by
    have hNat := (hex T hT).trans
      (Nat.mul_le_mul_left 20 (outgoing_le_two_cut p hp T))
    have hReal : (d : ℝ) * (T.card : ℝ) ≤
        20 * (2 * ((PS.Jump.cut (graph p) T).card : ℝ)) := by exact_mod_cast hNat
    linarith
  by_cases hs : 2 * S.card ≤ Fintype.card V
  · exact le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
      (half S hs)
  · have hsc := card_le_univ S
    have hcc : Sᶜ.card = Fintype.card V - S.card := card_compl S
    have hs' : 2 * Sᶜ.card ≤ Fintype.card V := by omega
    have hcr : (Sᶜ.card : ℝ) = (Fintype.card V : ℝ) - S.card := by
      rw [hcc, Nat.cast_sub hsc]
    have h := half Sᶜ hs'
    rw [cut_compl_card, hcr] at h
    exact le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) h

/-- A strict positive expansion rate rules out a proper connected component. -/
theorem connected_of_expansion [Nonempty V] (G : SimpleGraph V)
    (d : ℝ) (hd : 0 < d) (hex : PS.Jump.Expansion G d) : G.Connected := by
  refine ⟨?_⟩
  intro x y
  by_contra hxy
  let T := (univ : Finset V).filter (G.Reachable x)
  have hx : x ∈ T := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.rfl⟩
  have hy : y ∉ T := fun h => hxy (mem_filter.mp h).2
  have h1 : 0 < T.card := card_pos.mpr ⟨x, hx⟩
  have h2 : T.card < Fintype.card V := (card_lt_iff_ne_univ T).mpr (fun h => hy (h ▸ mem_univ y))
  have he : PS.Jump.cut G T = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro a ha
    obtain ⟨ha1, ha2, hadj⟩ := (mem_filter.mp ha).2
    exact ha2 (mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp ha1).2).trans hadj.reachable⟩)
  have hp : 0 < d / 40 * min (T.card : ℝ) ((Fintype.card V : ℝ) - T.card) := by
    apply mul_pos (by positivity)
    rw [lt_min_iff]
    exact ⟨by exact_mod_cast h1, sub_pos.mpr (by exact_mod_cast h2)⟩
  have hh := hex T
  rw [he] at hh
  exact (not_lt_of_ge (by simpa using hh)) hp

end PS.Expander
