import PS.ConcreteFilled
import PS.CertificatesPaths

/-! Actual label sequences for the star and the forward / backward
reservoir routes in the chosen augmented contact graph. -/
open scoped Classical
noncomputable section
namespace PS.ConcreteBridgePaths

open Arms Concrete ExpanderThreshold Count

def shortRoute (Z j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if i ≤ j then rail (originalPlan Z) i else rail (originalPlan Z) j - 1

def privateArm (Z j i : ℕ) : ℕ := base (originalPlan Z) j + (10 * level j - i)

theorem active_length (Z : ℕ) {j : ℕ} (hj : start ≤ j) :
    (originalPlan Z).len j = 10 * level j+1 := by
  have hn : j ≠ 0 := by have := start_pos; omega
  change plannedLength level start (prototypeTime Z) j = _
  simp [plannedLength,hn,hj]

theorem short_start (Z j : ℕ) : shortRoute Z j 0 = 0 := rfl

theorem short_end (Z j : ℕ) : shortRoute Z j (j+2) = rail (originalPlan Z) j - 1 := by
  simp [shortRoute,show ¬ j+1 ≤ j by omega]

theorem short_safe_vertex {Z j i : ℕ} (hi : i < j+2) :
    shortRoute Z j i = 0 ∨ ∃ k ≤ j, shortRoute Z j i = rail (originalPlan Z) k := by
  cases i with
  | zero => exact .inl rfl
  | succ k =>
    have hk : k ≤ j := by omega
    exact .inr ⟨k,hk,by simp [shortRoute,hk]⟩

theorem short_private_aligned (Z : ℕ) {j : ℕ} (hj : start ≤ j) :
    shortRoute Z j (j+2) = privateArm Z j 0 := by
  rw [short_end,rail,active_length Z hj,privateArm,Nat.sub_zero]
  omega

theorem private_end (Z j : ℕ) :
    privateArm Z j (10*level j) = base (originalPlan Z) j := by
  simp [privateArm]

theorem short_adj (Z : ℕ) {j i : ℕ} (hj : start ≤ j) (hi : i < j+2) :
    (augmented Z).Adj (shortRoute Z j i) (shortRoute Z j (i+1)) := by
  cases i with
  | zero =>
    change (augmented Z).Adj 0 (if 0 ≤ j then rail (originalPlan Z) 0 else _)
    rw [if_pos (Nat.zero_le j)]
    exact .inr (.inl ⟨rfl,rfl⟩)
  | succ k =>
    have hk : k ≤ j := by omega
    simp only [shortRoute,if_pos hk]
    by_cases hn : k+1 ≤ j
    · rw [if_pos hn]
      exact .inl (.inl (.inr (.inr ⟨k,rfl,rfl⟩)))
    · rw [if_neg hn]
      have hEq : k = j := by omega
      subst k
      have hLen := active_length Z hj
      have hPos : 0 < (originalPlan Z).len j := by omega
      have hbase : base (originalPlan Z) j ≤ rail (originalPlan Z) j - 1 := by rw [rail]; omega
      have hlt : rail (originalPlan Z) j - 1 < rail (originalPlan Z) j := by
        unfold rail
        omega
      exact .inl (.inr (.inr (.inl ⟨j,hbase,hlt,by omega⟩)))

theorem private_adj (Z : ℕ) {j i : ℕ} (hj : start ≤ j) (hi : i < 10*level j) :
    (augmented Z).Adj (privateArm Z j i) (privateArm Z j (i+1)) := by
  have hLen := active_length Z hj
  refine .inl (.inr (.inr (.inl ⟨j,?_,?_,?_⟩)))
  · unfold privateArm
    omega
  · unfold privateArm rail
    omega
  · unfold privateArm
    omega

/-- Reversal of a finite sequence of adjacent vertices. -/
theorem reverse_adj {G : Graph} {v : ℕ → ℕ} {n : ℕ}
    (h : ∀ i < n, G.Adj (v i) (v (i+1))) {i : ℕ} (hi : i < n) :
    G.Adj (v (n-i)) (v (n-(i+1))) := by
  have hh := G.symm (h (n-(i+1)) (by omega))
  rwa [show n-(i+1)+1 = n-i by omega] at hh

theorem short_reverse_adj (Z : ℕ) {j i : ℕ} (hj : start ≤ j) (hi : i < j+2) :
    (augmented Z).Adj (shortRoute Z j (j+2-i)) (shortRoute Z j (j+2-(i+1))) :=
  reverse_adj (v:=shortRoute Z j) (n:=j+2) (fun _ hk => short_adj Z hj hk) hi

theorem private_reverse_adj (Z : ℕ) {j i : ℕ} (hj : start ≤ j) (hi : i < 10*level j) :
    (augmented Z).Adj (privateArm Z j (10*level j-i))
      (privateArm Z j (10*level j-(i+1))) :=
  reverse_adj (v:=privateArm Z j) (n:=10*level j) (fun _ hk => private_adj Z hj hk) hi

open InfinitePath CertificatesPaths

/-- Count certificates at the intended sites imply a path all the way
from the star's center to the finite reservoir's entry. -/
theorem concrete_lane_count_sound {M : Marks} (Z : ℕ) {j : ℕ} (hj : start ≤ j)
    (t s : ℕ → ℝ) {a b : ℝ}
    (ht : ∀ i ≤ j+2, a ≤ t i ∧ t i ≤ b) (hmono : Monotone t)
    (halignT : t (j+2) = s 0)
    (hsafe : Clear M 0 a b ∧ ∀ k ≤ j, Clear M (rail (originalPlan Z) k) a b)
    (N : Certificates.LaneChannel j (level j) → ℕ)
    (hcount : LaneCountOK M (shortRoute Z j) (privateArm Z j) t s N)
    (h : ∀ i, Certificates.bit (Certificates.laneEmpty i) (N i) = true) :
    Reach (augmented Z) M 0 (t 0) (base (originalPlan Z) j) (s (10*level j))
      (10*level j + (j+2)) := by
  have hs : ∀ i < j+2, Clear M (shortRoute Z j i) a b := by
    intro i hi
    rcases short_safe_vertex hi with hh|⟨k,hk,hh⟩
    · rw [hh]
      exact hsafe.1
    · rw [hh]
      exact hsafe.2 k hk
  simpa only [short_start, private_end] using
    lane_count_sound (shortRoute Z j) (privateArm Z j) t s ht hmono
      (fun _ hi => short_adj Z hj hi) (fun _ hi => private_adj Z hj hi)
      (short_private_aligned Z hj) halignT hs N hcount h


def starRoot (Z : ℕ) : Fin ((blankPlan level start Z (prototypeTime Z)).extra 0+1) :=
  ⟨0,by omega⟩

def starLeafIndex {Z : ℕ} (i : Fin Z) :
    Fin ((blankPlan level start Z (prototypeTime Z)).extra 0+1) :=
  ⟨i.val+1,by simp [blankPlan,plan,plannedExtra,i.isLt]⟩

def starLeaf (Z : ℕ) (i : Fin Z) : ℕ :=
  trapLabel (blankPlan level start Z (prototypeTime Z)) 0 (starLeafIndex i)

theorem star_root_label (Z : ℕ) :
    trapLabel (blankPlan level start Z (prototypeTime Z)) 0 (starRoot Z) = 0 := by
  simp [trapLabel,starRoot,base]

theorem star_leaf_injective (Z : ℕ) : Function.Injective (starLeaf Z) := by
  intro i j hij
  have hi := (trapLabel_strict (blankPlan level start Z (prototypeTime Z)) 0).injective hij
  apply Fin.ext
  have hh := congrArg Fin.val hi
  change i.val+1 = j.val+1 at hh
  omega

theorem star_leaf_edge (Z : ℕ) (i : Fin Z) : (augmented Z).Adj 0 (starLeaf Z i) := by
  apply Or.inl
  rw [← star_root_label Z,starLeaf,original_trap_induced]
  apply ((chosenTraps_spec Z (prototypeTime Z) 0).2.2.2 rfl _ _).mpr
  refine ⟨?_,Or.inl rfl⟩
  intro he
  have hh := congrArg Fin.val he
  change 0 = i.val+1 at hh
  omega


/-- Reverse lane from the reservoir to the hub, with fresh private cuts
first and the already-cleared upstream vertices on the final short leg. -/
theorem concrete_backward_lane_sound {M : Marks} (Z : ℕ) {j : ℕ} (hj : start ≤ j)
    (s t : ℕ → ℝ) {a b : ℝ}
    (ht : ∀ i ≤ j+2, a ≤ t i ∧ t i ≤ b) (hmono : Monotone t)
    (halignT : s (10*level j) = t 0)
    (hsafe : Clear M 0 a b ∧ ∀ k ≤ j, Clear M (rail (originalPlan Z) k) a b)
    (hfirst : Clear M (shortRoute Z j (j+2)) (t 0) (t (j+2)))
    (hav : ∀ i < j+2, HasArrow M (shortRoute Z j (j+2-i))
      (shortRoute Z j (j+2-(i+1))) (t i) (t (i+1)))
    (hap : ∀ i < 10*level j, HasArrow M (privateArm Z j (10*level j-i))
      (privateArm Z j (10*level j-(i+1))) (s i) (s (i+1)))
    (hcp : ∀ i < 10*level j, Clear M (privateArm Z j (10*level j-i)) (s i) (s (i+1)) ∧
      Clear M (privateArm Z j (10*level j-(i+1))) (s i) (s (i+1))) :
    Reach (augmented Z) M (base (originalPlan Z) j) (s 0) 0 (t (j+2))
      ((j+2) + 10*level j) := by
  have hs (i : ℕ) (hi : i < j+2) : Clear M (shortRoute Z j i) a b := by
    rcases short_safe_vertex hi with hh|⟨k,hk,hh⟩
    · rw [hh]
      exact hsafe.1
    · rw [hh]
      exact hsafe.2 k hk
  have hprivate := scheduled_sound (fun i => privateArm Z j (10*level j-i)) s
    (10*level j) (fun _ hi => private_reverse_adj Z hj hi) hap hcp
  have hshort := scheduled_sound (fun i => shortRoute Z j (j+2-i)) t (j+2)
    (fun _ hi => short_reverse_adj Z hj hi) hav (by
      intro i hi
      refine ⟨?_,clear_sub (hs _ (by omega)) (ht i hi.le).1 (ht (i+1) (by omega)).2⟩
      by_cases he : i = 0
      · subst i
        exact clear_sub hfirst le_rfl (hmono (by omega))
      · exact clear_sub (hs _ (by omega)) (ht i hi.le).1 (ht (i+1) (by omega)).2)
  simp only [Nat.sub_zero,Nat.sub_self,private_end,short_start,
    short_private_aligned Z hj] at hshort hprivate
  rw [halignT] at hprivate
  exact reach_comp hprivate hshort


theorem private_lt_rail (Z : ℕ) {j : ℕ} (hj : start ≤ j) (i : ℕ) :
    privateArm Z j i < rail (originalPlan Z) j := by
  unfold privateArm rail
  rw [active_length Z hj]
  omega

theorem private_block (Z : ℕ) {j : ℕ} (hj : start ≤ j) (i : ℕ) :
    block (originalPlan Z) j (privateArm Z j i) := by
  refine ⟨by unfold privateArm; omega,?_⟩
  exact (private_lt_rail Z hj i).trans (rail_block (originalPlan Z) j).2

theorem private_ne_rail (Z : ℕ) {j : ℕ} (hj : start ≤ j) (i k : ℕ) :
    privateArm Z j i ≠ rail (originalPlan Z) k := by
  intro he
  have hk := block_unique (originalPlan Z) (private_block Z hj i)
    (he.symm ▸ rail_block (originalPlan Z) k :
      block (originalPlan Z) k (privateArm Z j i))
  subst k
  exact (private_lt_rail Z hj i).ne he

theorem private_ne_hub (Z : ℕ) {j : ℕ} (hj : start ≤ j) (i : ℕ) :
    privateArm Z j i ≠ 0 := by
  intro he
  have hk := block_unique (originalPlan Z) (private_block Z hj i)
    (he.symm ▸ entry_block (originalPlan Z) 0 :
      block (originalPlan Z) 0 (privateArm Z j i))
  have := start_pos
  omega

theorem private_disjoint (Z : ℕ) {j k : ℕ} (hj : start ≤ j) (hk : start ≤ k)
    (hjk : j ≠ k) (i l : ℕ) : privateArm Z j i ≠ privateArm Z k l := by
  intro he
  exact hjk (block_unique _ (private_block Z hj i)
    (he.symm ▸ private_block Z hk l))

end PS.ConcreteBridgePaths
