import PS.Product

/-! Ray with one finite arm per level. The tag 0 is the star level, the
entrance of each trap comes first in its interval, then the path up to the
ray, then the remaining trap vertices. Zero lengths/widths are permitted. -/
open Finset Relation
namespace PS.Arms
structure Plan where
  len : ℕ → ℕ
  extra : ℕ → ℕ
  inside : Graph

variable (P : Plan)
def base : ℕ → ℕ
  | 0 => 0
  | j+1 => base j + P.len j + 1 + P.extra j

def rail (j : ℕ) := base P j + P.len j
def block (j x : ℕ) := base P j ≤ x ∧ x < base P (j+1)
def trap (j x : ℕ) := x = base P j ∨ (rail P j < x ∧ x < base P (j+1))
def edge (x y : ℕ) :=
  (∃ j, trap P j x ∧ trap P j y ∧ P.inside.Adj x y) ∨
  (∃ j, base P j ≤ x ∧ x < rail P j ∧ y = x+1) ∨
  (∃ j, x = rail P j ∧ y = rail P (j+1))

theorem base_strict : StrictMono (base P) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [base]
  omega

theorem rail_block (j : ℕ) : block P j (rail P j) := by
  unfold block rail
  rw [base]
  omega

theorem entry_block (j : ℕ) : block P j (base P j) :=
  ⟨le_rfl, base_strict P (Nat.lt_succ_self _)⟩

theorem block_unique {i j x : ℕ} (hi : block P i x) (hj : block P j x) : i = j := by
  unfold block at *
  rcases lt_trichotomy i j with h|h|h
  · have := (base_strict P).monotone (show i+1 ≤ j from h)
    omega
  · exact h
  · have := (base_strict P).monotone (show j+1 ≤ i from h)
    omega

theorem has_block (x : ℕ) : ∃ j, block P j x := by
  have hex : ∃ j, x < base P (j+1) :=
    ⟨x, lt_of_lt_of_le (Nat.lt_succ_self _) ((base_strict P).id_le _)⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  generalize h : Nat.find hex = j
  cases j with
  | zero => simp [base]
  | succ j =>
    by_contra! hlt
    have := Nat.find_min' hex (m := j) hlt
    omega

theorem trap_block {j x : ℕ} (h : trap P j x) : block P j x := by
  rcases h with rfl|⟨h,h'⟩
  · exact entry_block P j
  · exact ⟨(rail_block P j).1.trans h.le,h'⟩

theorem rail_inj : Function.Injective (rail P) := by
  intro i j h
  exact block_unique P (rail_block P i) (h.symm ▸ rail_block P j : block P j (rail P i))

theorem edge_ne {x y : ℕ} (h : edge P x y) : x ≠ y := by
  rcases h with ⟨_,_,_,h⟩|⟨_,_,_,rfl⟩|⟨j,rfl,rfl⟩
  · exact h.ne
  · omega
  · exact fun he => Nat.ne_of_lt (Nat.lt_succ_self _) (rail_inj P he)

def graph : Graph where
  Adj x y := edge P x y ∨ edge P y x
  symm := fun _ _ h => h.symm
  loopless := by
    intro x h
    exact edge_ne P (or_self_iff.mp h) rfl

def Parent : Prop := ∀ j x, rail P j < x → x < base P (j+1) →
    ∃ y, trap P j y ∧ y < x ∧ P.inside.Adj y x

theorem arm_reach {j x : ℕ} (ha : base P j ≤ x) (hb : x ≤ rail P j) :
    ReflTransGen (graph P).Adj (base P j) x := by
  induction x, ha using Nat.le_induction with
  | base => exact .refl
  | succ x hx ih =>
    exact (ih (by omega)).tail (Or.inl (Or.inr (Or.inl ⟨j,hx,hb,rfl⟩)))

theorem local_reach (hp : Parent P) {j x : ℕ} (h : block P j x) :
    ReflTransGen (graph P).Adj (base P j) x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases le_or_gt x (rail P j) with hl|hl
    · exact arm_reach P h.1 hl
    obtain ⟨y,hy,hyx,he⟩ := hp j x hl h.2
    exact (ih y hyx (trap_block P hy)).tail
      (Or.inl (Or.inl ⟨j,hy,Or.inr ⟨hl,h.2⟩,he⟩))

theorem rail_reach (j : ℕ) : ReflTransGen (graph P).Adj (rail P 0) (rail P j) := by
  induction j with
  | zero => exact .refl
  | succ j ih => exact ih.tail (Or.inl (Or.inr (Or.inr ⟨j,rfl,rfl⟩)))

theorem connected (hp : Parent P) : ConnectedG (graph P) := by
  have rev := ReflTransGen.symmetric (show Symmetric (graph P).Adj from (graph P).symm)
  have reach (x : ℕ) : ReflTransGen (graph P).Adj (rail P 0) x := by
    obtain ⟨j,h⟩ := has_block P x
    exact (rail_reach P j).trans ((rev (local_reach P hp (rail_block P j))).trans (local_reach P hp h))
  exact fun x y => (rev (reach x)).trans (reach y)

theorem shortcut_ne (h : 2 ≤ P.len 0) : 0 ≠ rail P 0 := by
  simp only [rail,base]; omega

theorem no_shortcut (h : 2 ≤ P.len 0) : ¬ (graph P).Adj 0 (rail P 0) := by
  have hz : block P 0 0 := entry_block P 0
  have hn : ¬ trap P 0 (rail P 0) := by unfold trap rail; omega
  have hstep : rail P 0 ≠ 1 := by unfold rail; omega
  intro he
  rcases he with (⟨j,_,hr,_⟩|⟨_,_,_,he⟩|⟨j,_,he⟩)|(⟨j,hr,_,_⟩|⟨_,_,_,he⟩|⟨j,_,he⟩)
  · obtain rfl := block_unique P (trap_block P hr) (rail_block P 0)
    exact hn hr
  · exact hstep he
  · have := rail_inj P he
    omega
  · obtain rfl := block_unique P (trap_block P hr) (rail_block P 0)
    exact hn hr
  · omega
  · have hi := rail_block P (j+1)
    rw [← he] at hi
    have := block_unique P hz hi
    omega

def Bounded (G : Graph) (D : ℕ) : Prop :=
  ∀ x, ∃ S : Finset ℕ, S.card ≤ D ∧ ∀ y, G.Adj x y → y ∈ S

theorem bounded {D : ℕ} (h : Bounded P.inside D) : Bounded (graph P) (D+4) := by
  intro x
  obtain ⟨S,hS,hc⟩ := h x
  obtain ⟨i,hi⟩ := has_block P x
  refine ⟨insert (x+1) (insert (x-1) (insert (rail P (i+1)) (insert (rail P (i-1)) S))), ?_, ?_⟩
  · apply le_trans (card_insert_le _ _); apply Nat.succ_le_succ
    apply le_trans (card_insert_le _ _); apply Nat.succ_le_succ
    apply le_trans (card_insert_le _ _); apply Nat.succ_le_succ
    apply le_trans (card_insert_le _ _); apply Nat.succ_le_succ
    exact hS
  intro y he
  simp only [mem_insert]
  rcases he with (⟨_,_,_,he⟩|⟨_,_,_,he⟩|⟨j,hx,hy⟩)|(⟨_,_,_,he⟩|⟨_,_,_,he⟩|⟨j,hy,hx⟩)
  · exact .inr (.inr (.inr (.inr (hc y he))))
  · exact .inl he
  · rw [hx] at hi
    obtain rfl := block_unique P hi (rail_block P j)
    exact .inr (.inr (.inl hy))
  · exact .inr (.inr (.inr (.inr (hc y (P.inside.symm he)))))
  · exact .inr (.inl (by omega))
  · rw [hx] at hi
    rw [block_unique P hi (rail_block P (j+1))]
    exact .inr (.inr (.inr (.inl (by simpa using hy))))

theorem locallyFinite {G : Graph} {D : ℕ} (h : Bounded G D) : LocalFinite G := by
  intro x
  obtain ⟨S,_,hs⟩ := h x
  exact S.finite_toSet.subset fun y hy => hs y hy

theorem block_cut {x s j : ℕ} (h : block P j x) :
    x < base P (s+1) ↔ j ≤ s := by
  constructor
  · intro hx
    exact Nat.le_of_lt_succ ((base_strict P).lt_iff_lt.mp (lt_of_le_of_lt h.1 hx))
  · exact fun hj => lt_of_lt_of_le h.2 ((base_strict P).monotone (Nat.succ_le_succ hj))

theorem arm_block {x j : ℕ} (hl : base P j ≤ x) (hu : x < rail P j) :
    block P j x ∧ block P j (x+1) := by
  have := (rail_block P j).2
  unfold block
  omega

theorem edge_class {x y : ℕ} (h : edge P x y) :
    (∃ j, block P j x ∧ block P j y) ∨ ∃ j, x = rail P j ∧ y = rail P (j+1) := by
  rcases h with ⟨j,hx,hy,_⟩|⟨j,hl,hu,rfl⟩|h
  · exact .inl ⟨j,trap_block P hx,trap_block P hy⟩
  · exact .inl ⟨j,arm_block P hl hu⟩
  · exact .inr h

theorem unique_exit {s x y : ℕ} (hx : x < base P (s+1)) (hy : base P (s+1) ≤ y)
    (he : (graph P).Adj x y) : x = rail P s ∧ y = rail P (s+1) := by
  have hh : ∀ j, block P j x → block P j y → False := by
    intro j h1 h2
    exact (not_lt_of_ge hy) ((block_cut P h2).mpr ((block_cut P h1).mp hx))
  cases he with
  | inl h =>
    rcases edge_class P h with ⟨j,h1,h2⟩|⟨j,rfl,rfl⟩
    · exact (hh j h1 h2).elim
    have hu := (block_cut P (rail_block P j)).mp hx
    have hl : ¬ j+1 ≤ s := fun h => (not_lt_of_ge hy) ((block_cut P (rail_block P (j+1))).mpr h)
    obtain rfl : j = s := by omega
    exact ⟨rfl,rfl⟩
  | inr h =>
    rcases edge_class P h with ⟨j,h1,h2⟩|⟨j,rfl,rfl⟩
    · exact (hh j h2 h1).elim
    have hu := (block_cut P (rail_block P (j+1))).mp hx
    exact ((not_lt_of_ge hy) ((block_cut P (rail_block P j)).mpr (by omega))).elim

theorem augmented_exit {s x y : ℕ} (h : 2 ≤ P.len 0)
    (hx : x < base P (s+1)) (hy : base P (s+1) ≤ y)
    (he : (insertEdge (graph P) 0 (rail P 0) (shortcut_ne P h)).Adj x y) :
    x = rail P s ∧ y = rail P (s+1) := by
  rcases he with hg|⟨_,rfl⟩|⟨_,rfl⟩
  · exact unique_exit P hx hy hg
  · exact ((not_lt_of_ge hy) ((block_cut P (rail_block P 0)).mpr (Nat.zero_le s))).elim
  · have hv := (base_strict P).id_le (s+1)
    omega

theorem bounded_added {D : ℕ} (h : Bounded P.inside D) (hl : 2 ≤ P.len 0) :
    Bounded (insertEdge (graph P) 0 (rail P 0) (shortcut_ne P hl)) (D+6) := by
  intro x
  obtain ⟨S,hS,hcov⟩ := bounded P h x
  refine ⟨insert 0 (insert (rail P 0) S), ?_, ?_⟩
  · apply le_trans (card_insert_le _ _); apply Nat.succ_le_succ
    apply le_trans (card_insert_le _ _); apply Nat.succ_le_succ
    exact hS
  intro y he
  simp only [mem_insert]
  rcases he with he|⟨_,rfl⟩|⟨_,rfl⟩
  · exact .inr (.inr (hcov y he))
  · exact .inr (.inl rfl)
  · exact .inl rfl

open Product
theorem arm_criterion {r : ℝ}
    (cert : ∀ c : ℕ, 0 < c → ∃ s : ℕ, ∀ m : ℕ, base P (s+1) ≤ m →
      ∃ (d : ℕ) (w : Fin d → ℝ) (f : Fin d → ℕ → ℝ) (i : Fin d),
        (∀ j, 0 ≤ w j) ∧ (∀ j, Valid (f j)) ∧
        (c:ℝ) * (∑ j, w j * f j 0) < w i * f i (rail P (s+1)) ∧
        Test (graph P) (base P (s+1)) m r w f) :
    r ∈ critical (graph P) := by
  apply vertex_criterion
  intro c hc
  obtain ⟨s,hs⟩ := cert c hc
  refine ⟨base P (s+1), lt_of_lt_of_le (Nat.succ_pos s) ((base_strict P).id_le _), ?_⟩
  intro m hm
  obtain ⟨d,w,f,i,hw,hf,hl,ht⟩ := hs m hm
  refine ⟨d,w,f,_,hw,hf,mul_nonneg (hw i) ((hf i) _).1,hl,ht,?_⟩
  intro x y hy _ he
  rw [(unique_exit P x.isLt hy he).2]
  exact ⟨i,le_rfl⟩

end PS.Arms
