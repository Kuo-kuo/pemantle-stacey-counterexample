import PS.Stitch
import PS.Transfer

/-! The deterministic block algorithm uses only child rosters, unsafe flags,
and finite bridge results read from one outcome. A bridge failure is indexed
by its left good child, not by all pairs of children. -/
open Finset
open scoped Classical
noncomputable section
namespace PS.Hierarchy
open Recurrence

def interval (j r : ℕ) : Finset ℕ := Ico (r * L j) ((r + 1) * L j)

def childId (j r : ℕ) (i : Fin (B (j+1))) : ℕ := r * B (j+1) + i

theorem interval_size (j r : ℕ) : (interval j r).card = L j := by
  rw [interval, Nat.card_Ico, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]

theorem child_order {j r : ℕ} {i k : Fin (B (j+1))} (h : i < k)
    {x y : ℕ} (hx : x ∈ interval j (childId j r i))
    (hy : y ∈ interval j (childId j r k)) : x < y := by
  rw [interval, mem_Ico] at hx hy
  have h' : childId j r i + 1 ≤ childId j r k := by
    have : i.val < k.val := h
    unfold childId
    omega
  exact hx.2.trans_le ((Nat.mul_le_mul_right _ h').trans hy.1)

theorem child_subset (j r : ℕ) (i : Fin (B (j+1))) :
    interval j (childId j r i) ⊆ interval (j+1) r := by
  intro x hx
  rw [interval, mem_Ico] at hx ⊢
  simp only [L, ← Nat.mul_assoc]
  have hlo : r * B (j+1) ≤ childId j r i := by unfold childId; omega
  have hhi : childId j r i + 1 ≤ (r+1)*B (j+1) := by
    rw [childId, Nat.add_mul, Nat.one_mul]
    have := i.isLt
    omega
  exact ⟨(Nat.mul_le_mul_right _ hlo).trans hx.1,
    hx.2.trans_le (Nat.mul_le_mul_right _ hhi)⟩

theorem branching_two (j : ℕ) : 2 ≤ B (j+1) := by
  have h : (2:ℝ) ≤ B (j+1) := by
    have := (branching (j+1)).1
    have he := Real.add_one_le_exp ((j+1:ℕ):ℝ)
    push_cast at he this
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  exact_mod_cast h

def firstChild (j : ℕ) : Fin (B (j+1)) := ⟨0, by have := branching_two j; omega⟩

abbrev Children (j : ℕ) := Fin (B (j+1)) → Option (Finset ℕ)

def goodChildren {j : ℕ} (C : Children j) : Finset (Fin (B (j+1))) :=
  univ.filter fun i => C i ≠ none

def anchors (x : Option (Finset ℕ)) : Finset ℕ := x.getD ∅

def rankChild {j : ℕ} (C : Children j) (i : Fin (goodChildren C).card) :
    Fin (B (j+1)) :=
  (goodChildren C).orderEmbOfFin rfl i

def subRoster {j : ℕ} (C : Children j) (i : ℕ) : Finset ℕ :=
  if hi : i < (goodChildren C).card then anchors (C (rankChild C ⟨i, hi⟩)) else ∅

theorem rank_good {j : ℕ} (C : Children j) (i : Fin (goodChildren C).card) :
    C (rankChild C i) ≠ none := by
  have hm : rankChild C i ∈ goodChildren C := orderEmbOfFin_mem _ _ _
  exact (mem_filter.mp hm).2

theorem enough_children {j : ℕ} (C : Children j)
    (h : ¬∃ i k, i ≠ k ∧ C i = none ∧ C k = none) :
    B (j+1)-1 ≤ (goodChildren C).card := by
  by_cases he : ∃ i, C i = none
  · obtain ⟨i, hi⟩ := he
    have hsub : (univ.erase i) ⊆ goodChildren C := by
      intro k hk
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      exact fun hk' => h ⟨k, i, (mem_erase.mp hk).1, hk', hi⟩
    simpa using card_le_card hsub
  · have hu : goodChildren C = univ := by
      ext i
      simp only [mem_univ, iff_true]
      exact mem_filter.mpr ⟨mem_univ _, fun hi => he ⟨i, hi⟩⟩
    rw [hu, card_univ, Fintype.card_fin]
    omega

theorem first_rank {j : ℕ} (C : Children j) (hc : C (firstChild j) ≠ none)
    (hpos : 0 < (goodChildren C).card) :
    rankChild C ⟨0, hpos⟩ = firstChild j := by
  have hz : firstChild j ∈ goodChildren C := mem_filter.mpr ⟨mem_univ _, hc⟩
  rw [rankChild, orderEmbOfFin_zero rfl hpos]
  apply le_antisymm (min'_le _ _ hz)
  change 0 ≤ _
  omega

/-- The successful links are finite data. The transitive closure permits
joining the selected paths, without querying the ambient path relation. -/
def stitchRel {j : ℕ} (C : Children j) (bridges : Finset (ℕ × ℕ)) : ℕ → ℕ → Prop :=
  Relation.TransGen fun x y =>
    x < y ∧ ((∃ i, x ∈ anchors (C i) ∧ y ∈ anchors (C i)) ∨ (x, y) ∈ bridges)

theorem lift_chain {j : ℕ} (C : Children j) (bridges : Finset (ℕ × ℕ))
    (i : Fin (B (j+1))) : Stitch.Chain (stitchRel C bridges) (anchors (C i)) := by
  intro x hx y hy hxy
  exact Relation.TransGen.single ⟨hxy, Or.inl ⟨i, hx, hy⟩⟩

theorem sound_chain {j : ℕ} {C : Children j} {bridges : Finset (ℕ × ℕ)}
    {T : Finset ℕ} {R : ℕ → ℕ → Prop} (ht : Transitive R)
    (hC : ∀ i, Stitch.Chain R (anchors (C i)))
    (hb : ∀ x y, x < y → (x,y) ∈ bridges → R x y)
    (hT : Stitch.Chain (stitchRel C bridges) T) : Stitch.Chain R T := by
  have hs : ∀ x y, (x < y ∧ ((∃ i, x ∈ anchors (C i) ∧ y ∈ anchors (C i)) ∨
      (x,y) ∈ bridges)) → R x y := by
    rintro x y ⟨hxy, ⟨i,hx,hy⟩ | hb'⟩
    · exact hC i x hx y hy hxy
    · exact hb x y hxy hb'
  intro x hx y hy hxy
  have hpath := hT x hx y hy hxy
  unfold stitchRel at hpath
  clear hx hy hxy hT
  induction hpath with
  | single he => exact hs _ _ he
  | tail _ he ih => exact ht ih (hs _ _ he)

/-- Required connections are determined by the sorted list of good children,
and never connect to a child that is missing. -/
def LinkAt {j : ℕ} (C : Children j) (bridges : Finset (ℕ × ℕ)) (i : ℕ) : Prop :=
  ∃ x ∈ Packing.slice (subRoster C i) ((subRoster C i).card - trim j) (trim j),
    ∃ y ∈ Packing.slice (subRoster C (i+1)) 0 (trim j), (x,y) ∈ bridges

def BadLink {j : ℕ} (C : Children j) (bridges : Finset (ℕ × ℕ))
    (a : Fin (B (j+1))) : Prop :=
  ∃ i : Fin (goodChildren C).card, rankChild C i = a ∧
    i.val + 1 < (goodChildren C).card ∧ ¬LinkAt C bridges i.val

def ParentOK (J j r : ℕ) (C : Children j) (bridges : Finset (ℕ × ℕ))
    (T : Finset ℕ) : Prop :=
  T ⊆ interval (j+1) r ∧
  Stitch.Chain (stitchRel C bridges) T ∧
  Union.floorCount J (j+1) ≤ T.card ∧
  (0 ∈ anchors (C (firstChild j)) → 0 ∈ T)

def assemble (J j r : ℕ) (C : Children j) (bridges : Finset (ℕ × ℕ)) :
    Option (Finset ℕ) :=
  if h : ∃ T, ParentOK J j r C bridges T then some h.choose else none

theorem assemble_spec {J j r : ℕ} {C : Children j} {bridges : Finset (ℕ × ℕ)}
    {T : Finset ℕ} (h : assemble J j r C bridges = some T) :
    ParentOK J j r C bridges T := by
  unfold assemble at h
  split at h
  · rename_i he
    cases h
    exact he.choose_spec
  · cases h

theorem quota_eq (j : ℕ) : Packing.quota (L j) (j+1) = trim j := by
  simp only [Packing.quota, trim, Nat.cast_add, Nat.cast_one]

theorem trim_pos (j : ℕ) : 0 < trim j := by
  unfold trim
  apply Nat.ceil_pos.mpr
  have h : (0:ℝ) < L j := (Real.exp_pos _).trans_le (length_lower j)
  positivity

theorem parent_exists {J j r : ℕ} (hJ : 14000 ≤ J) (hJj : J ≤ j)
    (C : Children j) (bridges : Finset (ℕ × ℕ))
    (hsub : ∀ i, anchors (C i) ⊆ interval j (childId j r i))
    (hsize : ∀ i, C i ≠ none → Union.floorCount J j ≤ (anchors (C i)).card)
    (hmissing : ¬∃ i k, i ≠ k ∧ C i = none ∧ C k = none)
    (hbridge : ∀ a, ¬ BadLink C bridges a) :
    ∃ T, ParentOK J j r C bridges T := by
  let k := (goodChildren C).card
  let S := subRoster C
  have hk : B (j+1)-1 ≤ k := enough_children _ hmissing
  have hk' : 0 < k := by have := branching_two j; omega
  have hs : ∀ i < k, Union.floorCount J j ≤ (S i).card := by
    intro i hi
    dsimp [S]
    rw [subRoster, dif_pos hi]
    exact hsize _ (rank_good C ⟨i, hi⟩)
  have hm : 2*trim j ≤ Union.floorCount J j := by
    let A := Ico 0 (Union.floorCount J j)
    have hc : A.card = Union.floorCount J j := by simp [A, Nat.card_Ico]
    have hD := Union.floor_dense hJ hJj
    have hd : L j ≤ 2*A.card := by rwa [hc]
    have hlen : Real.exp (225*Count.level (j+1) - 226 - ((j+1:ℕ):ℝ)) ≤ L j := by
      simpa using Count.previous_length (j+1)
    have hL := (Packing.margin_bounds (j:=j+1) (n:=Count.level (j+1))
      (by omega) (Count.level_lower _) hlen).1
    have ht := (Packing.quota_bounds (S:=A) (j:=j+1) (by omega) hL hd).2.1
    rwa [quota_eq, hc] at ht
  have ho : ∀ i m, i < m → m < k → ∀ x ∈ S i, ∀ y ∈ S m, x < y := by
    intro i m him hm' x hx y hy
    have hi : i < k := him.trans hm'
    dsimp [S] at hx hy
    rw [subRoster, dif_pos hi] at hx
    rw [subRoster, dif_pos hm'] at hy
    exact child_order (j:=j) (r:=r)
      (((goodChildren C).orderEmbOfFin rfl).strictMono (show (⟨i, hi⟩ : Fin k) < ⟨m, hm'⟩ from him))
      (hsub _ hx) (hsub _ hy)
  have hc : ∀ i < k, Stitch.Chain (stitchRel C bridges) (S i) := by
    intro i hi
    dsimp [S]
    rw [subRoster, dif_pos hi]
    exact lift_chain C bridges _
  have hb : ∀ i, i+1 < k → ∃ x ∈ Packing.slice (S i) ((S i).card-trim j) (trim j),
      ∃ y ∈ Packing.slice (S (i+1)) 0 (trim j), stitchRel C bridges x y := by
    intro i hi
    let a := rankChild C ⟨i, by omega⟩
    have he : LinkAt C bridges i := by
      by_contra hn
      exact hbridge a ⟨⟨i, by omega⟩, rfl, hi, hn⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := he
    exact ⟨x, hx, y, hy, Relation.TransGen.single
      ⟨ho i (i+1) (by omega) hi x (Packing.slice_subset _ _ _ hx) y
        (Packing.slice_subset _ _ _ hy), Or.inr hxy⟩⟩
  obtain ⟨T,hT,hchain,hcard,hkeep⟩ := Stitch.stitch
    Relation.transitive_transGen hk hk' (trim_pos _) hm hs ho hc hb
  refine ⟨T, ?_, hchain, ?_, ?_⟩
  · intro t ht
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp (hT ht)
    have hi' := mem_range.mp hi
    dsimp [S] at hit
    rw [subRoster, dif_pos hi'] at hit
    exact child_subset j r _ (hsub _ hit)
  · rwa [Union.floor_step hJj]
  · intro hz
    apply hkeep
    dsimp [S]
    rw [subRoster, dif_pos hk']
    have hne : C (firstChild j) ≠ none := by intro he; simp [anchors, he] at hz
    rwa [first_rank C hne hk']

theorem parent_cover {J j r : ℕ} (hJ : 14000 ≤ J) (hJj : J ≤ j)
    (C : Children j) (bridges : Finset (ℕ × ℕ))
    (hsub : ∀ i, anchors (C i) ⊆ interval j (childId j r i))
    (hsize : ∀ i, C i ≠ none → Union.floorCount J j ≤ (anchors (C i)).card)
    (h : assemble J j r C bridges = none) :
    (∃ i k, i ≠ k ∧ C i = none ∧ C k = none) ∨ ∃ i, BadLink C bridges i := by
  by_contra hn
  push_neg at hn
  have hh : ¬∃ i k, i ≠ k ∧ C i = none ∧ C k = none := by
    rintro ⟨i,k,hn',hi,hk⟩
    exact hn.1 i k hn' hi hk
  have he := parent_exists hJ hJj C bridges hsub hsize hh hn.2
  simp [assemble, he] at h


/-- A lower observation is used to choose a scan, not to make any
probabilistic independence claim. The scan is a total deterministic
function of the finite input once it exists. -/
def selectScan {α : Type*} (spec : α → Prop) : Option α :=
  if h : ∃ a, spec a then some h.choose else none

theorem selectScan_spec {α : Type*} (spec : α → Prop) {a : α}
    (h : selectScan spec = some a) : spec a := by
  unfold selectScan at h
  split at h
  · rename_i h'
    cases h
    exact h'.choose_spec
  · cases h

theorem guarded_scan {J j r : ℕ} (hJ : 14000 ≤ J) (hj : J ≤ j)
    (C : Children j) (bad : Fin (B (j+1)) → Finset ℕ)
    (hsub : ∀ a, anchors (C a) ⊆ interval j (childId j r a))
    (hsize : ∀ a, C a ≠ none → Union.floorCount J j ≤ (anchors (C a)).card)
    {a b : Fin (B (j+1))} (hab : a < b) (ha : C a ≠ none) (hb : C b ≠ none)
    (hua : (bad a).card ≤ L j / (j+1)^2) (hub : (bad b).card ≤ L j / (j+1)^2) :
    let n := Count.level (j+1)
    let w := Packing.marginSlots n
    let S := anchors (C a)
    let T := anchors (C b)
    let U := childId j r a * L j
    let V := childId j r b * L j
    ∃ f g : Fin (Count.attempts (j+1) n (L j)) → ℕ,
      (∀ i, f i ∈ Packing.slice S (S.card-trim j) (trim j) ∧ f i ∉ bad a ∧
        U+w ≤ f i ∧ f i+w < U+L j) ∧
      (∀ i, g i ∈ Packing.slice T 0 (trim j) ∧ g i ∉ bad b ∧
        V+w ≤ g i ∧ g i+w < V+L j) ∧
      (∀ i k, i < k → f i + Count.gap n ≤ f k) ∧
      (∀ i k, i < k → g k + Count.gap n ≤ g i) ∧
      ∀ i k, f i + 2*w < g k := by
  dsimp only
  have hina := hsub a
  have hinb := hsub b
  simp only [interval, Nat.add_mul, Nat.one_mul] at hina hinb
  have hrs : (childId j r a + 1) * L j ≤ childId j r b * L j := by
    apply Nat.mul_le_mul_right
    have : a.val < b.val := hab
    unfold childId
    omega
  rw [Nat.add_mul, Nat.one_mul] at hrs
  have hL : Real.exp (225*Count.level (j+1) - 226 - ((j+1:ℕ):ℝ)) ≤ L j := by
    simpa using Count.previous_length (j+1)
  have hD := Union.floor_dense hJ hj
  have hsa := hD.trans (Nat.mul_le_mul_left _ (hsize a ha))
  have hsb := hD.trans (Nat.mul_le_mul_left _ (hsize b hb))
  simpa only [quota_eq, Count.attempts, Count.gap] using
    (Packing.scheduled (j:=j+1) (n:=Count.level (j+1)) (by omega)
      (Count.level_lower _) hL hina hinb hrs hsa hsb hua hub)

structure Data (Ω : Type*) where
  base : ℕ → Ω → Bool
  bridges : (j : ℕ) → ℕ → Children j → Ω → Finset (ℕ × ℕ)

/-- Depth zero is level J. All positive depths use the same assembler. -/
def run {Ω : Type*} (D : Data Ω) (J : ℕ) : ℕ → ℕ → Ω → Option (Finset ℕ)
  | 0, r, ω => if D.base r ω then some (interval J r) else none
  | d+1, r, ω =>
    let j := J+d
    let C : Children j := fun i => run D J d (childId j r i) ω
    assemble J j r C (D.bridges j r C ω)

def childRuns {Ω : Type*} (D : Data Ω) (J d r : ℕ) (ω : Ω) : Children (J+d) :=
  fun i => run D J d (childId (J+d) r i) ω

theorem run_next {Ω : Type*} (D : Data Ω) (J d r : ℕ) (ω : Ω) :
    run D J (d+1) r ω =
      assemble J (J+d) r (childRuns D J d r ω) (D.bridges (J+d) r (childRuns D J d r ω) ω) := rfl

theorem run_subset {Ω : Type*} (D : Data Ω) (J d r : ℕ) (ω : Ω) :
    anchors (run D J d r ω) ⊆ interval (J+d) r := by
  cases d with
  | zero => by_cases h : D.base r ω = true <;> simp [run, h, anchors]
  | succ d =>
    cases he : run D J (d+1) r ω with
    | none => simp [anchors]
    | some T =>
      rw [run_next] at he
      simpa [anchors, Nat.add_assoc] using (assemble_spec he).1

theorem run_count {Ω : Type*} (D : Data Ω) (J d r : ℕ) (ω : Ω)
    (h : run D J d r ω ≠ none) :
    Union.floorCount J (J+d) ≤ (anchors (run D J d r ω)).card := by
  cases d with
  | zero =>
    have hb : D.base r ω = true := by
      by_contra hn
      exact h (by simp [run, hn])
    simp [run, hb, anchors, interval_size, Union.floor_base]
  | succ d =>
    cases he : run D J (d+1) r ω with
    | none => exact (h he).elim
    | some T =>
      rw [run_next] at he
      simpa [anchors, Nat.add_assoc] using (assemble_spec he).2.2.1

theorem run_keep {Ω : Type*} (D : Data Ω) (J d : ℕ) (ω : Ω)
    (h : run D J (d+1) 0 ω ≠ none)
    (hz : 0 ∈ anchors (run D J d 0 ω)) :
    0 ∈ anchors (run D J (d+1) 0 ω) := by
  cases he : run D J (d+1) 0 ω with
  | none => exact (h he).elim
  | some T =>
    rw [run_next] at he
    exact (assemble_spec he).2.2.2 (by simpa [childRuns, childId, firstChild] using hz)

theorem run_zero {Ω : Type*} (D : Data Ω) (J : ℕ) (ω : Ω)
    (h : run D J 0 0 ω ≠ none) : 0 ∈ anchors (run D J 0 0 ω) := by
  have hb : D.base 0 ω = true := by
    by_contra hn
    exact h (by simp [run, hn])
  have hp : (0:ℝ) < L J := (Real.exp_pos _).trans_le (length_lower J)
  simp [run, hb, anchors, interval, Nat.cast_pos.mp hp]

theorem run_cover {Ω : Type*} (D : Data Ω) (J d r : ℕ) (ω : Ω) (hJ : 14000 ≤ J)
    (h : run D J (d+1) r ω = none) :
    let C := childRuns D J d r ω
    (∃ i k, i ≠ k ∧ C i = none ∧ C k = none) ∨
      ∃ i, BadLink C (D.bridges (J+d) r C ω) i := by
  dsimp only
  rw [run_next] at h
  exact parent_cover hJ (Nat.le_add_right _ _) _ _
    (fun i => run_subset D J d _ ω) (fun i => run_count D J d _ ω) h

theorem run_chain {Ω : Type*} (D : Data Ω) (J : ℕ) (ω : Ω)
    {R : ℕ → ℕ → Prop} (ht : Transitive R)
    (hb : ∀ r, D.base r ω = true → Stitch.Chain R (interval J r))
    (hl : ∀ d r x y, x < y →
      (x,y) ∈ D.bridges (J+d) r (childRuns D J d r ω) ω → R x y) :
    ∀ d r, Stitch.Chain R (anchors (run D J d r ω)) := by
  intro d
  induction d with
  | zero =>
    intro r
    by_cases hm : D.base r ω = true
    · simpa [run, hm, anchors] using hb r hm
    · simp [run, hm, anchors, Stitch.Chain]
  | succ d ih =>
    intro r
    cases he : run D J (d+1) r ω with
    | none => simp [anchors, Stitch.Chain]
    | some T =>
      rw [run_next] at he
      exact sound_chain ht (fun i => ih (childId (J+d) r i))
        (hl d r) (assemble_spec he).2.1

/-- Measurability is asserted only of named discrete clock observations and
their deterministic descendants, not of the unrelated ambient relation. -/
def Observable {Ω α : Type*} [MeasurableSpace Ω] (f : Ω → α) : Prop :=
  ∀ a, MeasurableSet {ω | f ω = a}

theorem observed_map {Ω α β : Type*} [MeasurableSpace Ω] [Countable α]
    {f : Ω → α} (hf : Observable f) (g : α → β) : Observable (g ∘ f) := by
  intro b
  have he : {ω | (g ∘ f) ω = b} = ⋃ a : {a // g a = b}, {ω | f ω = a.val} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Function.comp_apply]
    exact ⟨fun h => ⟨⟨f ω, h⟩, rfl⟩, fun ⟨a, h⟩ => h.symm ▸ a.property⟩
  rw [he]
  exact MeasurableSet.iUnion (fun a => hf a.val)

theorem observed_family {Ω α ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {f : ι → Ω → α} (hf : ∀ i, Observable (f i)) :
    Observable (fun ω i => f i ω) := by
  intro a
  have he : {ω | (fun i => f i ω) = a} = ⋂ i, {ω | f i ω = a i} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, funext_iff]
  rw [he]
  exact MeasurableSet.iInter (fun i => hf i (a i))

theorem observed_adapt {Ω α β : Type*} [MeasurableSpace Ω] [Countable α]
    {f : Ω → α} {g : α → Ω → β} (hf : Observable f) (hg : ∀ a, Observable (g a)) :
    Observable (fun ω => (f ω, g (f ω) ω)) := by
  rintro ⟨a,b⟩
  have he : {ω | (f ω, g (f ω) ω) = (a,b)} = {ω | f ω = a} ∩ {ω | g a ω = b} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Prod.mk.injEq]
    exact ⟨fun ⟨he,h⟩ => ⟨he, he ▸ h⟩, fun ⟨he,h⟩ => ⟨he, he.symm ▸ h⟩⟩
  rw [he]
  exact (hf a).inter (hg a b)

theorem observed_run {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω) (J : ℕ)
    (hb : ∀ r, Observable (D.base r))
    (hl : ∀ j r C, Observable (D.bridges j r C)) :
    ∀ d r, Observable (run D J d r) := by
  intro d
  induction d with
  | zero =>
    intro r
    exact observed_map (hb r) (fun b => if b then some (interval J r) else none)
  | succ d ih =>
    intro r
    let C := childRuns D J d r
    have hC : Observable C := observed_family (fun i => ih (childId (J+d) r i))
    exact observed_map (observed_adapt hC (hl (J+d) r)) (fun p =>
      assemble J (J+d) r p.1 p.2)


/-- Events and rosters are indexed here by the absolute level, so that
they can be passed directly to the existing numerical/probability theorem. -/
def good {Ω : Type*} (D : Data Ω) (J j r : ℕ) : Set Ω :=
  {ω | run D J (j-J) r ω ≠ none}

def roster {Ω : Type*} (D : Data Ω) (J j r : ℕ) (ω : Ω) : Finset ℕ :=
  anchors (run D J (j-J) r ω)

def badChild {Ω : Type*} (D : Data Ω) (J j : ℕ) (i : Fin (B (j+1))) : Set Ω :=
  (good D J j (childId j 0 i))ᶜ

abbrev Unsafe (Ω : Type*) :=
  (j : ℕ) → Fin (B (j+1)) → Ω → Finset ℕ

def hazard {Ω : Type*} (U : Unsafe Ω) (j : ℕ) (i : Fin (B (j+1))) : Set Ω :=
  {ω | L j / (j+1)^2 < (U j i ω).card}

def badBridge {Ω : Type*} (D : Data Ω) (J : ℕ) (U : Unsafe Ω) (j : ℕ)
    (i : Fin (B (j+1))) : Set Ω :=
  {ω | (∀ a, ω ∉ hazard U j a) ∧
    BadLink (fun a => run D J (j-J) (childId j 0 a) ω)
      (D.bridges j 0 (fun a => run D J (j-J) (childId j 0 a) ω) ω) i}

theorem good_measurable {Ω : Type*} [MeasurableSpace Ω] {D : Data Ω} {J : ℕ}
    (hb : ∀ r, Observable (D.base r))
    (hl : ∀ j r C, Observable (D.bridges j r C)) (j r : ℕ) :
    MeasurableSet (good D J j r) := by
  exact (observed_run D J hb hl _ r none).compl

theorem cover {Ω : Type*} (D : Data Ω) (U : Unsafe Ω) {J j : ℕ}
    (hJ : 14000 ≤ J) (hj : J ≤ j) {ω : Ω} (h : ω ∈ (good D J (j+1) 0)ᶜ) :
    (∃ i k, i ≠ k ∧ ω ∈ badChild D J j i ∧ ω ∈ badChild D J j k) ∨
    (∃ i, ω ∈ hazard U j i) ∨ (∃ i, ω ∈ badBridge D J U j i) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = J + d := ⟨j-J, by omega⟩
  have hd : (J+d)-J = d := by omega
  have he : (J+d+1)-J = d+1 := by omega
  have h' : run D J (d+1) 0 ω = none := by
    change ¬ run D J ((J+d+1)-J) 0 ω ≠ none at h
    rw [he] at h
    exact not_not.mp h
  by_cases hsafe : ∃ i, ω ∈ hazard U (J+d) i
  · exact Or.inr (Or.inl hsafe)
  rcases run_cover D J d 0 ω hJ h' with ⟨i,k,hn,hi,hk⟩ | ⟨i, hi⟩
  · refine Or.inl ⟨i,k,hn,?_,?_⟩
    · change ¬ run D J ((J+d)-J) (childId (J+d) 0 i) ω ≠ none
      rw [hd]
      exact fun hn => hn hi
    · change ¬ run D J ((J+d)-J) (childId (J+d) 0 k) ω ≠ none
      rw [hd]
      exact fun hn => hn hk
  · refine Or.inr (Or.inr ⟨i, fun a ha => hsafe ⟨a, ha⟩, ?_⟩)
    dsimp only [childRuns] at hi ⊢
    simpa only [hd] using hi

open MeasureTheory
open scoped ENNReal

/-- This adapter consumes concrete clock laws and path soundness. It does
not assume that rosters, initial-anchor retention, or parent-error coverage
have already been supplied. -/
theorem constructed_survival {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (D : Data Ω) (U : Unsafe Ω)
    (X : Survival.Path Ω) (v : ℕ) (ha : ∀ᵐ ω ∂μ, Survival.absorbing X ω)
    {J : ℕ} (hJ : 1000000000000 ≤ J)
    (hmBase : ∀ r, Observable (D.base r))
    (hmLink : ∀ j r C, Observable (D.bridges j r C))
    (hbase : (μ (good D J J 0)ᶜ).toReal ≤ budget J)
    (hbad : ∀ j ≥ J, ∀ i, μ (badChild D J j i) ≤ μ (good D J j 0)ᶜ)
    (hind : ∀ j ≥ J, ∀ i k, i ≠ k →
      μ (badChild D J j i ∩ badChild D J j k) = μ (badChild D J j i) * μ (badChild D J j k))
    (hhazard : ∀ j ≥ J, ∀ i, Transfer.Hazard μ (j+1) (L j) (hazard U j i))
    (hbridge : ∀ j ≥ J, ∀ i, Transfer.Link μ (j+1) (badBridge D J U j i))
    (R : Ω → ℕ → ℕ → Prop) (htrans : ∀ ω, Transitive (R ω))
    (hbaseSound : ∀ ω r, D.base r ω = true → Stitch.Chain (R ω) (interval J r))
    (hbridgeSound : ∀ ω d r x y, x < y →
      (x,y) ∈ D.bridges (J+d) r (childRuns D J d r ω) ω → R ω x y)
    (hreach : ∀ ω t, 0 < t → R ω 0 t → v ∈ X ω t) :
    ENNReal.ofReal (3/4) ≤ μ (Survival.recurrent (fun ω j => v ∈ X ω j)) ∧
    ENNReal.ofReal (3/4) ≤ μ (Survival.returns X v) ∧ ENNReal.ofReal (3/4) ≤ μ (Survival.alive X) := by
  refine Transfer.survival X v ha hJ (fun j => good D J j 0)
    (fun j _ => good_measurable hmBase hmLink j 0) hbase (badChild D J)
    (hazard U) (badBridge D J U) hbad hind hhazard hbridge
    (fun j hj ω h => cover D U (by omega) hj h) (fun j => roster D J j 0) ?_ ?_ ?_ ?_
  · intro ω h
    have hb := run_zero D J ω (by simpa only [good, Set.mem_setOf_eq, Nat.sub_self] using h)
    simpa only [roster, Nat.sub_self] using hb
  · intro j hj ω _ ht hz
    have hd : j+1-J = (j-J)+1 := by omega
    have hs : run D J ((j-J)+1) 0 ω ≠ none := by
      simpa only [good, Set.mem_setOf_eq, hd] using ht
    simpa only [roster, hd] using run_keep D J (j-J) ω hs hz
  · intro j hj ω ht
    have h := run_count D J (j-J) 0 ω ht
    have hd : J+(j-J) = j := by omega
    simpa only [hd] using h
  · intro j _ ω _ hz t ht htp
    have h := run_chain D J ω (htrans ω) (hbaseSound ω) (hbridgeSound ω) (j-J) 0
    exact hreach ω t htp (h 0 hz t ht htp)


open Fresh in
theorem run_reads {I : Type} {W : I → Type} (D : Data (World W)) (J : ℕ)
    (T : ℕ → ℕ → Set I)
    (hsub : ∀ j r i, T j (childId j r i) ⊆ T (j+1) r)
    (hb : ∀ r, Reads (T J r) (D.base r))
    (hl : ∀ j r C, Reads (T (j+1) r) (D.bridges j r C)) :
    ∀ d r, Reads (T (J+d) r) (run D J d r) := by
  intro d
  induction d with
  | zero =>
    intro r x y he
    rw [show J+0 = J from rfl] at he
    simp only [run, hb r x y he]
  | succ d ih =>
    intro r x y he
    have hc : childRuns D J d r x = childRuns D J d r y := by
      funext i
      exact ih (childId (J+d) r i) x y (fun a ha => he a (hsub (J+d) r i ha))
    rw [run_next, run_next, hc, hl (J+d) r _ x y he]

/-- Coordinates assigned to adjacent half-open blocks cannot overlap.
This is the times-only part of the disjointness required for independent
child errors; the observation still needs the single shared product law. -/
def timeSupport {I : Type*} (clock : I → ℝ) (j r : ℕ) : Set I :=
  {i | ((r * L j : ℕ) : ℝ) ≤ clock i ∧ clock i < (((r+1) * L j : ℕ) : ℝ)}

theorem child_support_subset {I : Type*} (clock : I → ℝ) (j r : ℕ)
    (i : Fin (B (j+1))) : timeSupport clock j (childId j r i) ⊆ timeSupport clock (j+1) r := by
  intro k hk
  have hlo : r * B (j+1) ≤ childId j r i := by unfold childId; omega
  have hhi : childId j r i + 1 ≤ (r+1)*B (j+1) := by
    rw [childId, Nat.add_mul, Nat.one_mul]
    have := i.isLt
    omega
  have h₁ : ((r * L (j+1) : ℕ) : ℝ) ≤ ((childId j r i * L j : ℕ) : ℝ) := by
    exact_mod_cast (show r * L (j+1) ≤ childId j r i * L j by
      rw [L, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hlo)
  have h₂ : (((childId j r i + 1) * L j : ℕ) : ℝ) ≤ (((r+1) * L (j+1) : ℕ) : ℝ) := by
    exact_mod_cast (show (childId j r i+1) * L j ≤ (r+1)*L (j+1) by
      rw [L, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hhi)
  exact ⟨h₁.trans hk.1, hk.2.trans_le h₂⟩

theorem child_support_disjoint {I : Type*} (clock : I → ℝ) (j r : ℕ)
    {i k : Fin (B (j+1))} (h : i ≠ k) :
    Disjoint (timeSupport clock j (childId j r i)) (timeSupport clock j (childId j r k)) := by
  have hsep : ∀ {a b : Fin (B (j+1))}, a < b →
      (((childId j r a + 1) * L j : ℕ) : ℝ) ≤ ((childId j r b * L j : ℕ) : ℝ) := by
    intro a b ha
    have h' : childId j r a + 1 ≤ childId j r b := by
      have : a.val < b.val := ha
      unfold childId
      omega
    exact_mod_cast Nat.mul_le_mul_right (L j) h'
  refine Set.disjoint_left.mpr ?_
  intro a ha hb
  rcases lt_or_gt_of_ne h with hi | hi
  · exact (not_lt_of_ge ((hsep hi).trans hb.1)) ha.2
  · exact (not_lt_of_ge ((hsep hi).trans ha.1)) hb.2

end PS.Hierarchy
