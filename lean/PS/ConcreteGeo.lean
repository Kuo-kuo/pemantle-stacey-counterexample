import PS.Arms

/-! Geometry of the concrete ray and its pendant arms. Distances are only
used on the skeleton (arm vertices and rail vertices, not the interiors
of the finite traps). -/
open Finset
open scoped Classical
noncomputable section
namespace PS.Concrete
open Arms

variable (P : Plan)

/-- The unique interval to which a vertex belongs. -/
def blockIndex (x : ℕ) : ℕ := Classical.choose (has_block P x)

theorem blockIndex_spec (x : ℕ) : block P (blockIndex P x) x :=
  Classical.choose_spec (has_block P x)

theorem blockIndex_eq {i x : ℕ} (h : block P i x) : blockIndex P x = i :=
  block_unique P (blockIndex_spec P x) h

/-- Horizontal coordinate along an arm counted up from the rail. -/
def height (x : ℕ) : ℕ := rail P (blockIndex P x) - x

def skeleton (x : ℕ) : Prop := x ≤ rail P (blockIndex P x)

def gap (a b : ℕ) : ℕ := (a-b)+(b-a)

/-- Explicit tree distance between a fixed skeleton coordinate and a label. -/
def distance (j h x : ℕ) : ℕ :=
  if j = blockIndex P x then gap h (height P x)
  else h + gap j (blockIndex P x) + height P x

theorem gap_comm (a b : ℕ) : gap a b = gap b a := by
  unfold gap
  omega

theorem gap_succ_le (a b : ℕ) : gap a b ≤ gap a (b+1) + 1 := by
  unfold gap
  omega

theorem gap_succ_le' (a b : ℕ) : gap a (b+1) ≤ gap a b + 1 := by
  unfold gap
  omega

theorem rail_height (j : ℕ) : height P (rail P j) = 0 := by
  simp [height,blockIndex_eq P (rail_block P j)]

theorem entry_height (j : ℕ) : height P (base P j) = P.len j := by
  rw [height,blockIndex_eq P (entry_block P j),rail]
  omega

theorem arm_distance {i x : ℕ} (hx : base P i ≤ x) (hy : x < rail P i)
    (j h : ℕ) : distance P j h x ≤ distance P j h (x+1) + 1 ∧
    distance P j h (x+1) ≤ distance P j h x + 1 := by
  obtain ⟨h₁,h₂⟩ := arm_block P hx hy
  simp only [distance,height,blockIndex_eq P h₁,blockIndex_eq P h₂]
  split <;> unfold gap <;> omega

theorem rail_distance (i j h : ℕ) :
    distance P j h (rail P i) ≤ distance P j h (rail P (i+1)) + 1 ∧
    distance P j h (rail P (i+1)) ≤ distance P j h (rail P i) + 1 := by
  simp only [distance,rail_height,blockIndex_eq P (rail_block P _)]
  split <;> split <;> unfold gap <;> omega

/-- Every skeleton vertex at height zero is the rail vertex of its block. -/
theorem height_eq_zero_iff {x : ℕ} (hx : skeleton P x) :
    height P x = 0 ↔ x = rail P (blockIndex P x) := by
  unfold skeleton at hx
  unfold height
  omega

/-- Any skeleton edge changes each fixed-center distance by at most one.
A trap edge cannot have both endpoints on the skeleton. -/
theorem distance_lipschitz {x y : ℕ} (hx : skeleton P x) (hy : skeleton P y)
    (he : (graph P).Adj x y) (j h : ℕ) :
    distance P j h x ≤ distance P j h y + 1 ∧
    distance P j h y ≤ distance P j h x + 1 := by
  have entry : ∀ z i, skeleton P z → trap P i z → z = base P i := by
    intro z i hs ht
    have hi := blockIndex_eq P (trap_block P ht)
    unfold skeleton at hs
    rw [hi] at hs
    rcases ht with h|h
    · exact h
    · omega
  rcases he with (⟨i,htx,hty,ha⟩|⟨i,hl,hu,rfl⟩|⟨i,rfl,rfl⟩) |
    (⟨i,hty,htx,ha⟩|⟨i,hl,hu,rfl⟩|⟨i,rfl,rfl⟩)
  · exact (ha.ne ((entry x i hx htx).trans (entry y i hy hty).symm)).elim
  · exact arm_distance P hl hu j h
  · exact rail_distance P i j h
  · exact (ha.ne ((entry y i hy hty).trans (entry x i hx htx).symm)).elim
  · exact (arm_distance P hl hu j h).symm
  · exact (rail_distance P i j h).symm

theorem entry_distance {i j : ℕ} (h : j ≠ i) :
    distance P j (P.len j) (base P i) =
      P.len j + gap j i + P.len i := by
  simp [distance, blockIndex_eq P (entry_block P i), entry_height, h]

theorem entry_rail_distance {i s : ℕ} (h : i ≠ s) :
    distance P s 0 (base P i) = gap s i + P.len i := by
  have h' : s ≠ i := Ne.symm h
  simp [distance, blockIndex_eq P (entry_block P i), entry_height, h']

theorem entry_separation {i j : ℕ} {t u : ℕ} (h : i ≠ j)
    (hi : 9*t ≤ P.len i) (hj : 9*u ≤ P.len j) :
    9*(t+u) ≤ distance P j (P.len j) (base P i) := by
  rw [entry_distance P h.symm]
  omega

theorem exit_separation {i s t : ℕ} (hi : i ≤ s) (ht : 9*t ≤ P.len i) :
    9*t + (s+1-i) ≤ distance P (s+1) 0 (base P i) := by
  rw [entry_rail_distance P (by omega : i ≠ s+1)]
  unfold gap
  omega


/-- The central block contributes up to two shell vertices. Each other
block contributes at most one. The code 2*r is also used on the inward
side of the central arm; it cannot then be needed by a foreign block. -/
def shellCode (j h r x : ℕ) : ℕ :=
  let i := blockIndex P x
  if i < j then 2*(j-i)-1
  else if j < i then 2*(i-j)
  else if h ≤ height P x then 0 else 2*r

theorem shellCode_le {j h r x : ℕ} (hx : distance P j h x = r) :
    shellCode P j h r x ≤ 2*r := by
  unfold shellCode
  dsimp only
  unfold distance gap at hx
  split_ifs at hx with hi
  · split_ifs <;> omega
  · split_ifs <;> omega

theorem shellCode_inj {j h r x y : ℕ} (hx : distance P j h x = r)
    (hy : distance P j h y = r) (hsx : skeleton P x) (hsy : skeleton P y)
    (hc : shellCode P j h r x = shellCode P j h r y) : x = y := by
  suffices same : blockIndex P x = blockIndex P y ∧ height P x = height P y by
    unfold skeleton at hsx hsy
    have hr : rail P (blockIndex P x) = rail P (blockIndex P y) := congrArg _ same.1
    have hh := same.2
    unfold height at hh
    omega
  unfold distance gap at hx hy
  unfold shellCode at hc
  dsimp only at hc
  split_ifs at hx with hxj <;> split_ifs at hy with hyj <;>
    split_ifs at hc <;> omega

theorem odd_linear_le_pow (k : ℕ) : 2*(k+1)+1 ≤ 3^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

theorem distance_shell_card (j h k : ℕ) (S : Finset ℕ)
    (hS : ∀ x ∈ S, skeleton P x ∧ distance P j h x = k+1) :
    S.card ≤ 3^(k+1) := by
  calc
    S.card ≤ (range (2*(k+1)+1)).card := by
      apply Finset.card_le_card_of_injOn (shellCode P j h (k+1))
      · intro x hx
        exact mem_range.mpr (Nat.lt_succ_of_le (shellCode_le P (hS x hx).2))
      · intro x hx y hy heq
        exact shellCode_inj P (hS x hx).2 (hS y hy).2 (hS x hx).1 (hS y hy).1 heq
    _ = 2*(k+1)+1 := card_range _
    _ ≤ _ := odd_linear_le_pow k


theorem arm_skeleton {i x : ℕ} (hx : base P i ≤ x) (hy : x < rail P i) :
    skeleton P x ∧ skeleton P (x+1) := by
  obtain ⟨h₁,h₂⟩ := arm_block P hx hy
  unfold skeleton
  rw [blockIndex_eq P h₁,blockIndex_eq P h₂]
  omega

theorem rail_skeleton (j : ℕ) : skeleton P (rail P j) := by
  simp [skeleton,blockIndex_eq P (rail_block P j)]

theorem entry_skeleton (j : ℕ) : skeleton P (base P j) := by
  simp [skeleton,blockIndex_eq P (entry_block P j),rail]

theorem trap_skeleton_iff {i x : ℕ} (ht : trap P i x) :
    skeleton P x ↔ x = base P i := by
  unfold skeleton
  rw [blockIndex_eq P (trap_block P ht)]
  rcases ht with hh|⟨hh,_⟩
  · simp [hh,rail]
  · exact iff_of_false (by omega) (by unfold rail at hh; omega)

/-- In a length-zero, width-zero block the trap has no internal edges. -/
theorem empty_trap {i x : ℕ} (hi : P.extra i = 0) (hx : trap P i x) :
    x = base P i := by
  rcases hx with hx|⟨hl,hu⟩
  · exact hx
  · rw [base,hi] at hu
    unfold rail at hl
    omega

/-- From an active trap the only possible skeleton neighbor is the first
arm vertex; all other neighbors belong to this same trap. -/
theorem trap_adj_cases {i x y : ℕ} (hx : trap P i x) (hl : 0 < P.len i)
    (he : (graph P).Adj x y) :
    (trap P i y ∧ P.inside.Adj x y) ∨
      (x = base P i ∧ y = base P i + 1) := by
  have hb := trap_block P hx
  have hn : x ≠ rail P i := by
    rcases hx with hx|⟨hx,_⟩
    · unfold rail; omega
    · omega
  rcases he with (⟨j,hx',hy,hxy⟩|⟨j,hb',hr,rfl⟩|⟨j,hx',_⟩) |
    (⟨j,hy,hx',hxy⟩|⟨j,hb',hr,hxy⟩|⟨j,_,hx'⟩)
  · obtain rfl := block_unique P hb (trap_block P hx')
    exact Or.inl ⟨hy,hxy⟩
  · obtain rfl := block_unique P hb (arm_block P hb' hr).1
    exact Or.inr ⟨(trap_skeleton_iff P hx).mp (arm_skeleton P hb' hr).1,by
      have hh := (trap_skeleton_iff P hx).mp (arm_skeleton P hb' hr).1
      omega⟩
  · have hi := block_unique P hb (hx'.symm ▸ rail_block P j : block P j x)
    subst j
    exact (hn hx').elim
  · obtain rfl := block_unique P hb (trap_block P hx')
    exact Or.inl ⟨hy,P.inside.symm hxy⟩
  · have hb'' := (arm_block P hb' hr).2
    have hs := (arm_skeleton P hb' hr).2
    rw [← hxy] at hb'' hs
    obtain rfl := block_unique P hb hb''
    have h := (trap_skeleton_iff P hx).mp hs
    omega
  · have hi := block_unique P hb (hx'.symm ▸ rail_block P (j+1) : block P (j+1) x)
    exact (hn (hi ▸ hx')).elim

/-- Ordinary neighbors outside the traps. The degree at a rail vertex is
at most three, and at a non-rail vertex it is at most two. -/
theorem ordinary_adj {x : ℕ} (_hR : skeleton P x)
    (hX : ∀ i, trap P i x → P.extra i = 0) :
    ∃ S : Finset ℕ, S.card ≤ 3 ∧ ∀ y, (graph P).Adj x y → y ∈ S := by
  let i := blockIndex P x
  have hi : block P i x := blockIndex_spec P x
  let S : Finset ℕ := if x = rail P i then
    {x-1,rail P (i-1),rail P (i+1)} else {x-1,x+1}
  refine ⟨S,?_,?_⟩
  · unfold S
    split
    · exact (card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (by simp)))
    · exact (card_insert_le _ _).trans (by simp)
  have ntrap : ∀ j u, trap P j x → trap P j u → ¬ P.inside.Adj x u := by
    intro j u hx hu hu'
    exact hu'.ne ((empty_trap P (hX j hx) hx).trans (empty_trap P (hX j hx) hu).symm)
  intro y he
  unfold S
  rcases he with (⟨j,hx,hy,ha⟩|⟨j,hl,hu,rfl⟩|⟨j,hx,hy⟩) |
    (⟨j,hy,hx,ha⟩|⟨j,hl,hu,hxy⟩|⟨j,hy,hx⟩)
  · exact (ntrap j y hx hy ha).elim
  · have hj := block_unique P hi (arm_block P hl hu).1
    have hne : x ≠ rail P i := by rw [hj]; omega
    simp [hne]
  · have hj := block_unique P hi (hx.symm ▸ rail_block P j : block P j x)
    simp [hj,hx,hy]
  · exact (ntrap j y hx hy (P.inside.symm ha)).elim
  · have hy : y = x-1 := by omega
    rw [hy]; split <;> simp
  · have hj := block_unique P hi (hx.symm ▸ rail_block P (j+1) : block P (j+1) x)
    simp [hj,hx,hy]

theorem distance_eq_zero_iff {x y : ℕ} (hx : skeleton P x) (hy : skeleton P y) :
    distance P (blockIndex P x) (height P x) y = 0 ↔ x = y := by
  constructor
  · intro h
    unfold distance gap at h
    unfold skeleton at hx hy
    split_ifs at h with hi
    · rw [← hi] at hy
      have hH : height P x = height P y := by omega
      unfold height at hH
      rw [← hi] at hH
      omega
    · omega
  · rintro rfl
    simp [distance,gap]

theorem ordinary_adj_is_skeleton {x y : ℕ}
    (hX : ∀ i, trap P i x → P.extra i = 0)
    (he : (graph P).Adj x y) : skeleton P y := by
  have ntrap : ∀ j, trap P j x → trap P j y → ¬ P.inside.Adj x y := by
    intro j hx hy hu
    exact hu.ne ((empty_trap P (hX j hx) hx).trans (empty_trap P (hX j hx) hy).symm)
  rcases he with (⟨j,hx,hy,ha⟩|⟨j,hl,hu,rfl⟩|⟨j,_,rfl⟩) |
    (⟨j,hy,hx,ha⟩|⟨j,hl,hu,rfl⟩|⟨j,rfl,_⟩)
  · exact (ntrap j hx hy ha).elim
  · exact (arm_skeleton P hl hu).2
  · exact rail_skeleton P (j+1)
  · exact (ntrap j hx hy (P.inside.symm ha)).elim
  · exact (arm_skeleton P hl hu).1
  · exact rail_skeleton P j

def trapSet (i : ℕ) : Finset ℕ :=
  (range (base P (i+1))).filter (trap P i)

theorem mem_trapSet {i x : ℕ} : x ∈ trapSet P i ↔ trap P i x := by
  simp only [trapSet, mem_filter,mem_range]
  exact ⟨And.right,fun hx => ⟨(trap_block P hx).2,hx⟩⟩

theorem trapSet_subset {i s m : ℕ} (hi : i ≤ s) (hm : base P (s+1) ≤ m) :
    trapSet P i ⊆ range m := by
  intro x hx
  exact mem_range.mpr (((trap_block P ((mem_trapSet P).mp hx)).2.trans_le
    ((base_strict P).monotone (by omega))).trans_le hm)

/-- Uniform box-domain coordinates, even when m does not include the exit. -/
def distFrom (u x : ℕ) : ℕ := distance P (blockIndex P u) (height P u) x
def shellIndex (u x : ℕ) : ℕ := distFrom P u x - 1

theorem shellIndex_card (u : ℕ) (R : Set ℕ) (m k : ℕ)
    (hu : skeleton P u) (hR : ∀ x ∈ R, skeleton P x ∧ x ≠ u) :
    (((range m).filter fun y => y ∈ R).filter fun y => shellIndex P u y = k).card ≤ 3^(k+1) := by
  apply distance_shell_card P (blockIndex P u) (height P u) k
  intro x hx
  obtain ⟨hx,hk⟩ := mem_filter.mp hx
  obtain ⟨hs,hn⟩ := hR x (mem_filter.mp hx).2
  have hpos : distFrom P u x ≠ 0 := fun h =>
    hn (((distance_eq_zero_iff P hu hs).mp h).symm)
  unfold shellIndex at hk
  exact ⟨hs,by change distFrom P u x = k+1; omega⟩

theorem shellIndex_lipschitz {u x y : ℕ} (hx : skeleton P x) (hy : skeleton P y)
    (he : (graph P).Adj x y) : shellIndex P u x ≤ shellIndex P u y + 1 := by
  have hh := (distance_lipschitz P hx hy he (blockIndex P u) (height P u)).1
  unfold shellIndex distFrom
  omega

theorem shellIndex_adj_center {u x : ℕ} (hu : skeleton P u) (hx : skeleton P x)
    (he : (graph P).Adj x u) : shellIndex P u x = 0 := by
  have hh := (distance_lipschitz P hx hu he (blockIndex P u) (height P u)).1
  have hz := (distance_eq_zero_iff P hu hu).mpr rfl
  unfold shellIndex distFrom
  omega

end PS.Concrete
