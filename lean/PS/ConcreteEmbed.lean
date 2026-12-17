import PS.ConcreteGeo

open Finset
open scoped Classical
noncomputable section
namespace PS.Concrete
open Arms

variable (P : Plan)

/-- Label the entry first, then place the rest of the finite trap after
the rail label. This leaves the arm and rail labels available. -/
def trapLabel (i : ℕ) (a : Fin (P.extra i+1)) : ℕ :=
  if a.val = 0 then base P i else rail P i + a.val

theorem trapLabel_mem (i : ℕ) (a : Fin (P.extra i+1)) : trap P i (trapLabel P i a) := by
  unfold trapLabel
  split_ifs with ha
  · exact .inl rfl
  · refine .inr ⟨by omega,?_⟩
    rw [base,rail]
    have := a.isLt
    omega

theorem trapLabel_strict (i : ℕ) : StrictMono (trapLabel P i) := by
  intro a b hab
  have h : a.val < b.val := hab
  simp only [trapLabel]
  split_ifs <;> (try unfold rail) <;> omega

theorem trapLabel_surj {i x : ℕ} (hx : trap P i x) :
    ∃ a, trapLabel P i a = x := by
  rcases hx with rfl|⟨hx,hb⟩
  · exact ⟨⟨0,by omega⟩,by simp [trapLabel]⟩
  · have ht : x - rail P i < P.extra i+1 := by
      rw [base] at hb
      unfold rail at *
      omega
    refine ⟨⟨x-rail P i,ht⟩,?_⟩
    simp only [trapLabel]
    rw [if_neg (by omega : x-rail P i ≠ 0)]
    omega

theorem trapLabel_index {i j : ℕ} {a : Fin (P.extra i+1)}
    {b : Fin (P.extra j+1)} (h : trapLabel P i a = trapLabel P j b) : i = j :=
  block_unique P (trap_block P (trapLabel_mem P _ _))
    (h.symm ▸ trap_block P (trapLabel_mem P _ _))

/-- Disjoint union of the prescribed finite graphs on the actual labels. -/
def insideGraph (F : ∀ i, SimpleGraph (Fin (P.extra i+1))) : Graph where
  Adj x y := ∃ i a b, (F i).Adj a b ∧ trapLabel P i a = x ∧ trapLabel P i b = y
  symm := by
    intro x y h
    obtain ⟨i,a,b,h,ha,hb⟩ := h
    exact ⟨i,b,a,(F i).symm h,hb,ha⟩
  loopless := by
    intro x h
    obtain ⟨i,a,b,h,ha,hb⟩ := h
    exact h.ne ((trapLabel_strict P i).injective (ha.trans hb.symm))

theorem insideGraph_exact (F : ∀ i, SimpleGraph (Fin (P.extra i+1))) (i : ℕ)
    (a b : Fin (P.extra i+1)) :
    (insideGraph P F).Adj (trapLabel P i a) (trapLabel P i b) ↔ (F i).Adj a b := by
  constructor
  · rintro ⟨j,c,d,h,hca,hdb⟩
    have hh : j = i := trapLabel_index P hca
    subst j
    obtain rfl := (trapLabel_strict P i).injective hca
    obtain rfl := (trapLabel_strict P i).injective hdb
    exact h
  · exact fun h => ⟨i,a,b,h,rfl,rfl⟩

theorem insideGraph_degree (F : ∀ i, SimpleGraph (Fin (P.extra i+1)))
    (D : ℕ → ℕ) (hD : ∀ i a, ∃ S : Finset (Fin (P.extra i+1)),
      S.card ≤ D i ∧ ∀ b, (F i).Adj a b → b ∈ S)
    {i x : ℕ} (hx : trap P i x) :
    ∃ S : Finset ℕ, S.card ≤ D i ∧ ∀ y, (insideGraph P F).Adj x y → y ∈ S := by
  obtain ⟨a,rfl⟩ := trapLabel_surj P hx
  obtain ⟨S,hS,hcov⟩ := hD i a
  refine ⟨S.image (trapLabel P i),card_image_le.trans hS,?_⟩
  intro y hy
  obtain ⟨j,b,c,he,hb,hc⟩ := hy
  have hh : j = i := trapLabel_index P hb
  subst j
  obtain rfl : b = a := (trapLabel_strict P i).injective hb
  exact mem_image.mpr ⟨c,hcov c he,hc⟩

def setInside (G : Graph) : Plan := ⟨P.len,P.extra,G⟩

theorem base_setInside (G : Graph) (i : ℕ) : base (setInside P G) i = base P i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [base,ih]; rfl

theorem rail_setInside (G : Graph) (i : ℕ) : rail (setInside P G) i = rail P i := by
  unfold rail
  rw [base_setInside]
  rfl

theorem trap_setInside (G : Graph) (i x : ℕ) : trap (setInside P G) i x ↔ trap P i x := by
  simp [trap,base_setInside,rail_setInside]

theorem trapLabel_setInside (G : Graph) (i : ℕ) (a : Fin (P.extra i+1)) :
    trapLabel (setInside P G) i a = trapLabel P i a := by
  simp [trapLabel,base_setInside,rail_setInside]

theorem parent_of_lower_labels (F : ∀ i, SimpleGraph (Fin (P.extra i+1)))
    (hf : ∀ i (a : Fin (P.extra i+1)), 0 < a.val → ∃ b < a, (F i).Adj b a) :
    Parent (setInside P (insideGraph P F)) := by
  intro i x hl hu
  rw [rail_setInside] at hl
  rw [base_setInside] at hu
  obtain ⟨a,rfl⟩ := trapLabel_surj P (Or.inr ⟨hl,hu⟩)
  have ha : 0 < a.val := by
    by_contra! ha
    have hz : a.val = 0 := by omega
    rw [trapLabel,if_pos hz,rail] at hl
    omega
  obtain ⟨b,hb,he⟩ := hf i a ha
  refine ⟨trapLabel P i b,(trap_setInside P _ _ _).mpr (trapLabel_mem P _ _),
    trapLabel_strict P _ hb,?_⟩
  exact (insideGraph_exact P F i b a).mpr he


theorem insideGraph_bounded (F : ∀ i, SimpleGraph (Fin (P.extra i+1)))
    (D : ℕ) (hD : ∀ i a, ∃ S : Finset (Fin (P.extra i+1)),
      S.card ≤ D ∧ ∀ b, (F i).Adj a b → b ∈ S) :
    Bounded (insideGraph P F) D := by
  intro x
  by_cases hx : ∃ i, trap P i x
  · obtain ⟨i,hi⟩ := hx
    exact insideGraph_degree P F (fun _ => D) hD hi
  · refine ⟨∅,by simp,?_⟩
    intro y hy
    obtain ⟨i,a,b,_,ha,_⟩ := hy
    exact (hx ⟨i,ha ▸ trapLabel_mem P i a⟩).elim

/-- Base finite star, with source and port exactly label zero. -/
def standardStar (Z : ℕ) : SimpleGraph (Fin (Z+1)) where
  Adj a b := a ≠ b ∧ (a.val = 0 ∨ b.val = 0)
  symm := fun _ _ h => ⟨h.1.symm,h.2.symm⟩
  loopless := fun _ h => h.1 rfl

theorem standardStar_lower (Z : ℕ) (a : Fin (Z+1)) (ha : 0 < a.val) :
    ∃ b < a, (standardStar Z).Adj b a := by
  let b : Fin (Z+1) := ⟨0,by omega⟩
  have hb : b < a := ha
  exact ⟨b,hb,ne_of_lt hb,Or.inl rfl⟩

theorem standardStar_degree (Z : ℕ) (a : Fin (Z+1)) :
    ∃ S : Finset (Fin (Z+1)), S.card ≤ Z ∧ ∀ b, (standardStar Z).Adj a b → b ∈ S := by
  refine ⟨univ.erase a,?_,?_⟩
  · simp [card_erase_of_mem (mem_univ a)]
  · exact fun _ h => mem_erase.mpr ⟨h.1.symm,mem_univ _⟩

end PS.Concrete
