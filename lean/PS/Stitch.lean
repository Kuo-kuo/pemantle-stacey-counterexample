import PS.Packing

open Finset
namespace PS.Stitch
open Packing

/-! Deterministic concatenation in ONE_ARM §7. Good blocks, after
omitting any failed block, are numbered in chronological order.
The first entry and last exit are dummy values used only to bound
the number trimmed. The two outermost ends are never cut. -/

def Chain (R : ℕ → ℕ → Prop) (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x < y → R x y

structure Links (R : ℕ → ℕ → Prop) (S : ℕ → Finset ℕ) (lo hi : ℕ → ℕ)
    (k s : ℕ) : Prop where
  size : ∀ i < k, 2*s ≤ (S i).card
  early : ∀ i < k, lo i ∈ slice (S i) 0 s
  late : ∀ i < k, hi i ∈ slice (S i) ((S i).card-s) s
  ordered : ∀ i j, i < j → j < k → ∀ x ∈ S i, ∀ y ∈ S j, x < y
  internal : ∀ i < k, Chain R (S i)
  bridge : ∀ i, i+1 < k → R (hi i) (lo (i+1))

def piece (S : ℕ → Finset ℕ) (lo hi : ℕ → ℕ) (k i : ℕ) :=
  (S i).filter fun x => (i = 0 ∨ lo i ≤ x) ∧ (i+1 = k ∨ x ≤ hi i)

def roster (S : ℕ → Finset ℕ) (lo hi : ℕ → ℕ) (k : ℕ) :=
  (range k).biUnion (piece S lo hi k)

variable {R : ℕ → ℕ → Prop} {S : ℕ → Finset ℕ} {lo hi : ℕ → ℕ}
  {k s i j x y : ℕ}

theorem ends (h : Links R S lo hi k s) (hi' : i < k) :
    lo i ∈ S i ∧ hi i ∈ S i ∧ lo i < hi i :=
  ⟨slice_subset _ _ _ (h.early i hi'), slice_subset _ _ _ (h.late i hi'),
    (retain (h.size i hi') (h.early i hi') (h.late i hi')).1⟩

theorem piece_bound (h : Links R S lo hi k s) (hi' : i < k) :
    (S i).card - 2*s ≤ (piece S lo hi k i).card := by
  refine (retain (h.size i hi') (h.early i hi') (h.late i hi')).2.trans (card_le_card ?_)
  intro z hz
  obtain ⟨hz,h₁,h₂⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz, Or.inr h₁, Or.inr h₂⟩

/-- Entry at any later block is reachable from the departure anchor,
by chaining only the given consecutive links. -/
theorem across (h : Links R S lo hi k s) (ht : Transitive R)
    (hij : i < j) (hj : j < k) : R (hi i) (lo j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j
    · subst j
      exact h.bridge i hj
    have hj' : j < k := by omega
    obtain ⟨hm,hn,hl⟩ := ends h hj'
    exact ht (ih (by omega) hj') (ht (h.internal j hj' _ hm _ hn hl) (h.bridge j hj))

theorem join (h : Links R S lo hi k s) (ht : Transitive R)
    (hij : i < j) (hj : j < k)
    (hx : x ∈ piece S lo hi k i) (hy : y ∈ piece S lo hi k j) : R x y := by
  obtain ⟨hx,_,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy',_⟩ := mem_filter.mp hy
  have hi' : i < k := by omega
  have h₀ := across h ht hij hj
  have h₁ : R x (lo j) := by
    rcases (show x ≤ hi i by omega).eq_or_lt with he | hl
    · rw [he]; exact h₀
    exact ht (h.internal i hi' _ hx _ (ends h hi').2.1 hl) h₀
  rcases (show lo j ≤ y by omega).eq_or_lt with he | hl
  · rw [← he]; exact h₁
  exact ht h₁ (h.internal j hj _ (ends h hj).1 _ hy hl)

theorem chain (h : Links R S lo hi k s) (ht : Transitive R) :
    Chain R (roster S lo hi k) := by
  intro x hx y hy hxy
  obtain ⟨i,hi',hx⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
  rw [mem_range] at hi' hj
  rcases lt_trichotomy i j with hl|he|hl
  · exact join h ht hl hj hx hy
  · subst j
    exact h.internal i hi' _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 hxy
  · exact False.elim (lt_asymm hxy (h.ordered j i hl hi' y (mem_filter.mp hy).1 x
      (mem_filter.mp hx).1))

theorem cardinality (h : Links R S lo hi k s) {b m : ℕ} (hk : b-1 ≤ k)
    (hm : ∀ i < k, m ≤ (S i).card) :
    (b-1) * (m-2*s) ≤ (roster S lo hi k).card := by
  have hd : (↑(range k) : Set ℕ).PairwiseDisjoint (piece S lo hi k) := by
    intro i hi' j hj hne
    have hi' := mem_range.mp hi'
    have hj := mem_range.mp hj
    apply disjoint_left.mpr
    intro x hx hy
    have hx : x ∈ S i := (mem_filter.mp hx).1
    have hy : x ∈ S j := (mem_filter.mp hy).1
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact lt_irrefl _ (h.ordered i j hl hj x hx x hy)
    exact lt_irrefl _ (h.ordered j i hl hi' x hy x hx)
  unfold roster
  rw [card_biUnion hd]
  calc
    _ ≤ k * (m-2*s) := Nat.mul_le_mul_right _ hk
    _ = ∑ _i ∈ range k, (m-2*s) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi'
      rw [mem_range] at hi'
      exact (Nat.sub_le_sub_right (hm i hi') _).trans (piece_bound h hi')

theorem keep_first (h : Links R S lo hi k s) (hk : 0 < k) (hx : x ∈ S 0)
    (hmin : ∀ y ∈ S 0, x ≤ y) : x ∈ roster S lo hi k :=
  mem_biUnion.mpr ⟨0, mem_range.mpr hk, mem_filter.mpr
    ⟨hx, Or.inl rfl, Or.inr (hmin _ (ends h hk).2.1)⟩⟩

theorem keep_last (h : Links R S lo hi k s) (hk : i+1 = k) (hx : x ∈ S i)
    (hmax : ∀ y ∈ S i, y ≤ x) : x ∈ roster S lo hi k := by
  have hi' : i < k := by omega
  exact mem_biUnion.mpr ⟨i, mem_range.mpr hi', mem_filter.mpr
    ⟨hx, Or.inr (hmax _ (ends h hi').1), Or.inl hk⟩⟩

/-- Only adjacent pairs need witnesses. Select both ends of each bridge
jointly. Dummy anchors at the outer ends are supplied by nonempty slices. -/
theorem pick (hs : 0 < s) (hsize : ∀ i < k, 2*s ≤ (S i).card)
    (ho : ∀ i j, i < j → j < k → ∀ x ∈ S i, ∀ y ∈ S j, x < y)
    (hc : ∀ i < k, Chain R (S i))
    (hb : ∀ i, i+1 < k → ∃ x ∈ slice (S i) ((S i).card-s) s,
      ∃ y ∈ slice (S (i+1)) 0 s, R x y) :
    ∃ lo hi, Links R S lo hi k s := by
  have pickPair : ∀ i, ∃ x y : ℕ,
      (i < k → x ∈ slice (S i) ((S i).card-s) s) ∧
      (i+1 < k → y ∈ slice (S (i+1)) 0 s ∧ R x y) := by
    intro i
    by_cases hi' : i+1 < k
    · obtain ⟨x,hx,y,hy,hr⟩ := hb i hi'
      exact ⟨x,y,fun _ => hx,fun _ => ⟨hy,hr⟩⟩
    by_cases hi : i < k
    · have hn := hsize i hi
      have hd := slice_card (S:=S i) (t:=(S i).card-s) (s:=s) (by omega)
      obtain ⟨x,hx⟩ := card_pos.mp (hs.trans_eq hd.symm)
      exact ⟨x,0,fun _ => hx,fun h => (hi' h).elim⟩
    exact ⟨0,0,fun h => (hi h).elim,fun h => (hi' h).elim⟩
  choose hi next h using pickPair
  have first : ∃ x, 0 < k → x ∈ slice (S 0) 0 s := by
    by_cases hk : 0 < k
    · have hn := hsize 0 hk
      have hd := slice_card (S:=S 0) (t:=0) (s:=s) (by omega)
      obtain ⟨x,hx⟩ := card_pos.mp (hs.trans_eq hd.symm)
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun h => (hk h).elim⟩
  obtain ⟨x,hx⟩ := first
  let lo : ℕ → ℕ := fun i => Nat.casesOn i x next
  refine ⟨lo, hi, hsize, ?_, fun i => (h i).1, ho, hc, fun i hi' => ((h i).2 hi').2⟩
  rintro (_|i) hi'
  · exact hx hi'
  exact ((h i).2 hi').1

/-- Concatenation, the exact input bound of Recurrence.roster_bound,
and preservation of the initial time, in a single parent block. -/
theorem stitch {b m : ℕ} (ht : Transitive R)
    (hk : b-1 ≤ k) (hk' : 0 < k) (hs : 0 < s) (hm : 2*s ≤ m)
    (hsize : ∀ i < k, m ≤ (S i).card)
    (ho : ∀ i j, i < j → j < k → ∀ x ∈ S i, ∀ y ∈ S j, x < y)
    (hc : ∀ i < k, Chain R (S i))
    (hb : ∀ i, i+1 < k → ∃ x ∈ slice (S i) ((S i).card-s) s,
      ∃ y ∈ slice (S (i+1)) 0 s, R x y) :
    ∃ T ⊆ (range k).biUnion S, Chain R T ∧ (b-1)*(m-2*s) ≤ T.card ∧
      (0 ∈ S 0 → 0 ∈ T) := by
  obtain ⟨lo,hi,h⟩ := pick hs (fun i hi' => hm.trans (hsize i hi')) ho hc hb
  refine ⟨roster S lo hi k, ?_, chain h ht, cardinality h hk hsize,
    fun hx => keep_first h hk' hx (fun _ _ => Nat.zero_le _)⟩
  intro x hx
  obtain ⟨i,hi',hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i,hi',(mem_filter.mp hx).1⟩

end PS.Stitch
