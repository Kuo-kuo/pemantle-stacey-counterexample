import PS.ConcretePlan
import PS.ConcreteEmbed

open Finset
open scoped Classical
noncomputable section
namespace PS.Concrete
open Arms Drift

/-- Layout before transporting the finite graphs. -/
def blankPlan (n : ℕ → ℕ) (j₀ Z t : ℕ) : Plan := plan n j₀ Z t ⊥

/-- Attach each finite graph to its reserved labels. -/
def filledPlan (n : ℕ → ℕ) (j₀ Z t : ℕ)
    (F : ∀ i, SimpleGraph (Fin ((blankPlan n j₀ Z t).extra i+1))) : Plan :=
  setInside (blankPlan n j₀ Z t) (insideGraph (blankPlan n j₀ Z t) F)

def insideCap (Z i : ℕ) : ℕ := if i = 0 then Z else 2*⌈Real.exp 1000⌉₊

theorem filled_critical (n : ℕ → ℕ) (j₀ Z t : ℕ)
    (F : ∀ i, SimpleGraph (Fin ((blankPlan n j₀ Z t).extra i+1)))
    (ht : 1 ≤ t) (hsize : concreteLog Z 0 * ((Z:ℝ)+1) + 1 ≤ 250*t)
    (hn : ∀ j, j₀ ≤ j → j ≤ n j ∧ 10000 ≤ n j)
    (hD : ∀ i a, ∃ S : Finset (Fin ((blankPlan n j₀ Z t).extra i+1)),
      S.card ≤ insideCap Z i ∧ ∀ b, (F i).Adj a b → b ∈ S) :
    mu ∈ critical (graph (filledPlan n j₀ Z t F)) := by
  let P := blankPlan n j₀ Z t
  change mu ∈ critical (graph (plan n j₀ Z t (insideGraph P F)))
  apply critical_planned n j₀ Z t _ ht hsize hn
  intro i x _ hx
  change trap (setInside P (insideGraph P F)) i x at hx
  obtain ⟨S,hs,hcov⟩ := insideGraph_degree P F (insideCap Z) hD
    ((trap_setInside P _ _ _).mp hx)
  exact ⟨S,hs,fun y _ hy => hcov y hy⟩

theorem filled_connected (n : ℕ → ℕ) (j₀ Z t : ℕ)
    (F : ∀ i, SimpleGraph (Fin ((blankPlan n j₀ Z t).extra i+1)))
    (hf : ∀ i (a : Fin ((blankPlan n j₀ Z t).extra i+1)),
      0 < a.val → ∃ b < a, (F i).Adj b a) :
    ConnectedG (graph (filledPlan n j₀ Z t F)) :=
  connected _ (parent_of_lower_labels _ F hf)

theorem filled_bounded (n : ℕ → ℕ) (j₀ Z t : ℕ)
    (F : ∀ i, SimpleGraph (Fin ((blankPlan n j₀ Z t).extra i+1)))
    (hD : ∀ i a, ∃ S : Finset (Fin ((blankPlan n j₀ Z t).extra i+1)),
      S.card ≤ insideCap Z i ∧ ∀ b, (F i).Adj a b → b ∈ S) :
    Bounded (graph (filledPlan n j₀ Z t F)) (max Z (2*⌈Real.exp 1000⌉₊)+4) := by
  apply bounded
  apply insideGraph_bounded
  intro i a
  obtain ⟨S,hS,hcov⟩ := hD i a
  refine ⟨S,hS.trans ?_,hcov⟩
  unfold insideCap
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem filled_shortcut (n : ℕ → ℕ) (j₀ Z t : ℕ)
    (F : ∀ i, SimpleGraph (Fin ((blankPlan n j₀ Z t).extra i+1)))
    (ht : 1 ≤ t) :
    0 ≠ rail (filledPlan n j₀ Z t F) 0 ∧
      ¬ (graph (filledPlan n j₀ Z t F)).Adj 0 (rail (filledPlan n j₀ Z t F) 0) := by
  let P := filledPlan n j₀ Z t F
  have hlen : 2 ≤ P.len 0 := by
    change 2 ≤ plannedLength n j₀ t 0
    simp [plannedLength]
    omega
  exact ⟨shortcut_ne P hlen,no_shortcut P hlen⟩

end PS.Concrete
