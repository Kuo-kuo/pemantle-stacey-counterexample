import PS.ConcreteAssembly
import PS.ExpanderThreshold

open Finset
open scoped Classical
noncomputable section
namespace PS.Concrete
open Arms Drift ExpanderThreshold ExpanderExist Count

/-- Internal graph properties on the very labels used for the finite traps. -/
def trapSpec (Z i : ℕ) {M : ℕ} (G : SimpleGraph (Fin M)) : Prop :=
  (∀ a, ∃ S : Finset (Fin M), S.card ≤ insideCap Z i ∧ ∀ b, G.Adj a b → b ∈ S) ∧
  (∀ a : Fin M, 0 < a.val → ∃ b < a, G.Adj b a) ∧
  (start ≤ i → Jump.Expansion G (degreeParameter:ℝ)) ∧
  (i = 0 → ∀ a b, G.Adj a b ↔ a ≠ b ∧ (a.val = 0 ∨ b.val = 0))

theorem trapSpec_exists (Z i M : ℕ) (hz : i = 0 → M = Z+1)
    (hdormant : i ≠ 0 → ¬ start ≤ i → M = 1)
    (hactive : start ≤ i → 4*degreeParameter.choose 3 < M) :
    ∃ F : SimpleGraph (Fin M), trapSpec Z i F := by
  by_cases h0 : i = 0
  · subst i
    obtain rfl := hz rfl
    refine ⟨standardStar Z,?_,standardStar_lower Z,?_,fun _ _ _ => Iff.rfl⟩
    · simpa [insideCap] using standardStar_degree Z
    · intro hh
      have := start_pos
      omega
  · by_cases ha : start ≤ i
    · obtain ⟨F,_,hex,hd,hp⟩ := ExpanderRelabel.exists_numbered_expander M (hactive ha)
      refine ⟨F,?_,hp,fun _ => hex,fun h => (h0 h).elim⟩
      intro a
      refine ⟨univ.filter (F.Adj a),?_,fun b hb => mem_filter.mpr ⟨mem_univ _,hb⟩⟩
      simpa [insideCap,h0,degreeParameter] using hd a
    · obtain rfl := hdormant h0 ha
      refine ⟨⊥,?_,?_,fun hi => (ha hi).elim,fun hi => (h0 hi).elim⟩
      · exact fun a => ⟨∅,by simp,by simp⟩
      · intro a hh
        have := a.isLt
        omega

theorem planned_trap_exists (Z t i : ℕ) :
    ∃ F : SimpleGraph (Fin ((blankPlan level start Z t).extra i+1)), trapSpec Z i F := by
  apply trapSpec_exists
  · intro hi
    simp [blankPlan,plan,plannedExtra,hi]
  · intro hi hj
    simp [blankPlan,plan,plannedExtra,hi,hj]
  · intro hi
    have hs := (start_specs hi).2.2.2
    have h0 : i ≠ 0 := by have := start_pos; omega
    change _ < plannedExtra level start Z i+1
    simp only [plannedExtra,if_neg h0,if_pos hi]
    omega

def chosenTraps (Z t i : ℕ) : SimpleGraph (Fin ((blankPlan level start Z t).extra i+1)) :=
  Classical.choose (planned_trap_exists Z t i)

theorem chosenTraps_spec (Z t i : ℕ) : trapSpec Z i (chosenTraps Z t i) :=
  Classical.choose_spec (planned_trap_exists Z t i)

def prototypeTime (Z : ℕ) : ℕ := Classical.choose (star_scale_exists Z)

theorem prototypeTime_pos (Z : ℕ) : 1 ≤ prototypeTime Z :=
  (Classical.choose_spec (star_scale_exists Z)).1

theorem prototypeTime_size (Z : ℕ) :
    concreteLog Z 0 * ((Z:ℝ)+1) + 1 ≤ 250*prototypeTime Z :=
  (Classical.choose_spec (star_scale_exists Z)).2

/-- Exact ONE_ARM graph with only the finite bottom-star size left free;
the extent of that star will be chosen by the survival side. -/
def originalPlan (Z : ℕ) : Plan :=
  filledPlan level start Z (prototypeTime Z) (chosenTraps Z (prototypeTime Z))

def original (Z : ℕ) : Graph := graph (originalPlan Z)
def port (Z : ℕ) : ℕ := rail (originalPlan Z) 0

theorem original_connected (Z : ℕ) : ConnectedG (original Z) :=
  filled_connected _ _ _ _ _ (fun i => (chosenTraps_spec _ _ i).2.1)

theorem original_bounded (Z : ℕ) :
    Bounded (original Z) (max Z (2*degreeParameter)+4) :=
  filled_bounded _ _ _ _ _ (fun i => (chosenTraps_spec _ _ i).1)

theorem port_ne (Z : ℕ) : 0 ≠ port Z :=
  (filled_shortcut _ _ _ _ _ (prototypeTime_pos Z)).1

theorem port_nonadj (Z : ℕ) : ¬ (original Z).Adj 0 (port Z) :=
  (filled_shortcut _ _ _ _ _ (prototypeTime_pos Z)).2

def augmented (Z : ℕ) : Graph :=
  insertEdge (original Z) 0 (port Z) (port_ne Z)

theorem augmented_connected (Z : ℕ) : ConnectedG (augmented Z) :=
  connected_insert (port_ne Z) (original_connected Z)

theorem augmented_bounded (Z : ℕ) :
    Bounded (augmented Z) (max Z (2*degreeParameter)+6) := by
  intro x
  obtain ⟨S,hS,hcov⟩ := original_bounded Z x
  refine ⟨insert 0 (insert (port Z) S),?_,?_⟩
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ hS)))
  · intro y hy
    rcases hy with he|⟨_,rfl⟩|⟨_,rfl⟩
    · exact mem_insert_of_mem (mem_insert_of_mem (hcov y he))
    · exact mem_insert_of_mem (mem_insert_self _ _)
    · exact mem_insert_self _ _

theorem augmented_genuine (Z : ℕ) : original Z < augmented Z :=
  genuine (port_ne Z) (port_nonadj Z)

theorem original_word_critical (Z : ℕ) : mu ∈ critical (original Z) :=
  filled_critical _ _ _ _ _ (prototypeTime_pos Z) (prototypeTime_size Z)
    (fun _ hj => ⟨(start_specs hj).2.1,(start_specs hj).2.2.1⟩)
    (fun i => (chosenTraps_spec _ _ i).1)

theorem original_word_lower (Z : ℕ) (h : (rates (original Z)).Nonempty) :
    mu ≤ sInf (rates (original Z)) :=
  (cut_real h _).mp (original_word_critical Z)


theorem original_word_not_rate (Z : ℕ) : Scale.lam ∉ rates (original Z) := by
  intro h
  have hle : mu ≤ Scale.lam := original_word_critical Z h
  have hp : 0 < Scale.lam := Real.exp_pos _
  unfold mu at hle
  linarith

/-- No arm edge can have both ends in one trap; the entry is the only
skeleton point belonging to its trap. -/
theorem graph_trap_induced (P : Plan) {i x y : ℕ} (hx : trap P i x)
    (hy : trap P i y) (h : (graph P).Adj x y) : P.inside.Adj x y := by
  have f : ∀ u v, trap P i u → trap P i v → edge P u v → P.inside.Adj u v := by
    intro u v hu hv he
    rcases he with ⟨_,_,_,h⟩|⟨j,hl,hr,rfl⟩|⟨j,rfl,rfl⟩
    · exact h
    · obtain ⟨hu',hv'⟩ := arm_skeleton P hl hr
      have hh := (trap_skeleton_iff P hu).mp hu'
      have hh' := (trap_skeleton_iff P hv).mp hv'
      omega
    · have hi := block_unique P (rail_block P j) (trap_block P hu)
      have hk := block_unique P (rail_block P (j+1)) (trap_block P hv)
      omega
  exact h.elim (f x y hx hy) (fun h => P.inside.symm (f y x hy hx h))

theorem original_trap_induced (Z i : ℕ)
    (a b : Fin ((blankPlan level start Z (prototypeTime Z)).extra i+1)) :
    (original Z).Adj (trapLabel (blankPlan level start Z (prototypeTime Z)) i a)
        (trapLabel (blankPlan level start Z (prototypeTime Z)) i b) ↔
      (chosenTraps Z (prototypeTime Z) i).Adj a b := by
  let P := blankPlan level start Z (prototypeTime Z)
  let H := insideGraph P (chosenTraps Z (prototypeTime Z))
  have ha : trap (setInside P H) i (trapLabel P i a) :=
    (trap_setInside P _ _ _).mpr (trapLabel_mem P _ _)
  have hb : trap (setInside P H) i (trapLabel P i b) :=
    (trap_setInside P _ _ _).mpr (trapLabel_mem P _ _)
  constructor
  · exact fun he => (insideGraph_exact P _ i a b).mp (graph_trap_induced _ ha hb he)
  · exact fun he => Or.inl (Or.inl ⟨i,ha,hb,(insideGraph_exact P _ i a b).mpr he⟩)

end PS.Concrete
