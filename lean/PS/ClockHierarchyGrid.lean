import PS.ClockCandidateGrid

/-! An all-depth finite time refinement. Candidate endpoints are enumerated
before the low-scale observation, and the actual windows are assembled
from elementary cells of this one grid. -/
namespace PS.ClockHierarchyGrid
open Finset Recurrence TimelineGrid
open scoped Classical NNReal
noncomputable section

def start (k b : ℕ) := b * L k
def stop (k b : ℕ) := (b+1) * L k
def Contained (k b j r : ℕ) : Prop :=
  start j r ≤ start k b ∧ stop k b ≤ stop j r

theorem contained_refl (k b : ℕ) : Contained k b k b := ⟨le_rfl,le_rfl⟩

theorem contained_trans {i b k c j r : ℕ}
    (h₁ : Contained i b k c) (h₂ : Contained k c j r) :
    Contained i b j r := ⟨h₂.1.trans h₁.1,h₁.2.trans h₂.2⟩

theorem length_pos (k : ℕ) : 0 < L k := by
  induction k with
  | zero => simp [L]
  | succ k ih =>
    rw [L]
    exact Nat.mul_pos (Nat.ceil_pos.mpr (Real.exp_pos _)) ih

theorem contained_child (k b : ℕ) (i : Fin (B (k+1))) :
    Contained k (Hierarchy.childId k b i) (k+1) b :=
  ⟨ClockConcreteCuts.starts_lower k b i,by
    simpa [start,stop,ClockConcreteCuts.St,Nat.add_mul] using ClockConcreteCuts.ends_upper k b i⟩

def blockIndices (k j r : ℕ) : Finset ℕ :=
  (range (stop j r+1)).filter (fun b => Contained k b j r)

theorem mem_blockIndices {k j r b : ℕ} :
    b ∈ blockIndices k j r ↔ Contained k b j r := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    refine mem_filter.mpr ⟨mem_range.mpr ?_,h⟩
    have h₁ := Nat.mul_le_mul_left (b+1) (length_pos k)
    have h₂ : b+1 ≤ stop k b := by simpa [stop] using h₁
    exact (Nat.lt_succ_self b).trans_le (h₂.trans (Nat.le_succ_of_le h.2))

/-- The outer grid is clipped to the parent block, even when an unused
backward candidate or another proposed boundary crosses the parent edge. -/
def clip (j r : ℕ) (S : Finset ℝ) : Finset ℝ :=
  S.filter (fun x => (start j r:ℝ) ≤ x ∧ x ≤ (stop j r:ℝ))

theorem mem_clip {j r : ℕ} {S : Finset ℝ} {t : ℝ} :
    t ∈ clip j r S ↔ t ∈ S ∧ (start j r:ℝ) ≤ t ∧ t ≤ (stop j r:ℝ) :=
  mem_filter

def levelCandidates (bottom j r : ℕ) (h3 : 3 ≤ bottom)
    (ha : ExpanderThreshold.start ≤ bottom+1) (k : ℕ) : Finset ℝ :=
  if hk : bottom ≤ k then
    (blockIndices (k+1) (j+1) r).biUnion
      (fun b => ClockCandidateGrid.grid k b (by omega) (by omega))
  else ∅

def raw (bottom j r : ℕ) (h3 : 3 ≤ bottom)
    (ha : ExpanderThreshold.start ≤ bottom+1) (base safety : Finset ℝ) : Finset ℝ :=
  { (start (j+1) r:ℝ), (stop (j+1) r:ℝ) } ∪
    ((base ∪ safety) ∪ (Icc bottom j).biUnion (levelCandidates bottom j r h3 ha))

def grid (bottom j r : ℕ) (h3 : 3 ≤ bottom)
    (ha : ExpanderThreshold.start ≤ bottom+1) (base safety : Finset ℝ) : Finset ℝ :=
  clip (j+1) r (raw bottom j r h3 ha base safety)

variable {bottom j r : ℕ} (h3 : 3 ≤ bottom) (ha : ExpanderThreshold.start ≤ bottom+1)
  (base safety : Finset ℝ)

theorem support {t : ℝ} (ht : t ∈ grid bottom j r h3 ha base safety) :
    (start (j+1) r:ℝ) ≤ t ∧ t ≤ (stop (j+1) r:ℝ) := (mem_clip.mp ht).2

theorem nonnegative {t : ℝ} (ht : t ∈ grid bottom j r h3 ha base safety) : 0 ≤ t :=
  (Nat.cast_nonneg _).trans (support h3 ha base safety ht).1

theorem endpoint_order (k b : ℕ) : start k b ≤ stop k b :=
  Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem parent_mem :
    (start (j+1) r:ℝ) ∈ grid bottom j r h3 ha base safety ∧
    (stop (j+1) r:ℝ) ∈ grid bottom j r h3 ha base safety := by
  have h : (start (j+1) r:ℝ) ≤ (stop (j+1) r:ℝ) := by exact_mod_cast endpoint_order (j+1) r
  exact ⟨mem_clip.mpr ⟨mem_union_left _ (by simp),le_rfl,h⟩,
    mem_clip.mpr ⟨mem_union_left _ (by simp),h,le_rfl⟩⟩

theorem base_mem {t : ℝ} (ht : t ∈ base)
    (hl : (start (j+1) r:ℝ) ≤ t) (hr : t ≤ (stop (j+1) r:ℝ)) :
    t ∈ grid bottom j r h3 ha base safety :=
  mem_clip.mpr ⟨mem_union_right _ (mem_union_left _ (mem_union_left _ ht)),hl,hr⟩

theorem safety_mem {t : ℝ} (ht : t ∈ safety)
    (hl : (start (j+1) r:ℝ) ≤ t) (hr : t ≤ (stop (j+1) r:ℝ)) :
    t ∈ grid bottom j r h3 ha base safety :=
  mem_clip.mpr ⟨mem_union_right _ (mem_union_left _ (mem_union_right _ ht)),hl,hr⟩

theorem candidate_mem {k b : ℕ}
    (hk : bottom ≤ k) (hkj : k ≤ j) (hb : Contained (k+1) b (j+1) r)
    {t : ℝ} (ht : t ∈ ClockCandidateGrid.grid k b (by omega) (by omega))
    (hl : (start (j+1) r:ℝ) ≤ t) (hr : t ≤ (stop (j+1) r:ℝ)) :
    t ∈ grid bottom j r h3 ha base safety := by
  apply mem_clip.mpr
  refine ⟨mem_union_right _ (mem_union_right _ (mem_biUnion.mpr
      ⟨k,mem_Icc.mpr ⟨hk,hkj⟩,?_⟩)),hl,hr⟩
  unfold levelCandidates
  rw [dif_pos hk]
  exact mem_biUnion.mpr ⟨b,mem_blockIndices.mpr hb,ht⟩

theorem candidate_clipped_subset {k b : ℕ}
    (hk : bottom ≤ k) (hkj : k ≤ j) (hb : Contained (k+1) b (j+1) r) :
    clip (j+1) r (ClockCandidateGrid.grid k b (by omega) (by omega)) ⊆
      grid bottom j r h3 ha base safety := by
  intro t ht
  obtain ⟨ht,hl,hr⟩ := mem_clip.mp ht
  exact candidate_mem h3 ha base safety hk hkj hb ht hl hr

/-! Generic cell refinement: a queried cell is not identified with a
single fine cell when other layers insert extra endpoints into it. -/
def next {A : Finset ℝ} (i : Cell A) (hi : i.val+1 < A.card) : Cell A :=
  ⟨i.val+1,hi⟩

theorem next_time {A : Finset ℝ} (i : Cell A) (hi : i.val+1 < A.card) :
    time A (next i hi) = atNat A (i.val+1) := (atNat_cell A (next i hi)).symm

theorem next_strict {A : Finset ℝ} (i : Cell A) (hi : i.val+1 < A.card) :
    time A i < atNat A (i.val+1) := by
  rw [← next_time i hi]
  exact time_strict A (Nat.lt_succ_self i.val)

def refineCells {G : Finset ℝ} {s t : ℝ} (hs : s ∈ G) (ht : t ∈ G) :
    List (Cell G) := cells G (rank hs) (rank ht)

theorem refineCells_nonempty {G : Finset ℝ} {s t : ℝ}
    (hs : s ∈ G) (ht : t ∈ G) (hst : s < t) :
    rank hs ∈ refineCells hs ht :=
  mem_cells_time.mpr ⟨le_rfl,by simpa only [time_rank] using hst⟩

theorem refineCells_bounds {G : Finset ℝ} {s t : ℝ}
    (hs : s ∈ G) (ht : t ∈ G) {i : Cell G} (hi : i ∈ refineCells hs ht) :
    s ≤ time G i ∧ atNat G (i.val+1) ≤ t := by
  have hh := mem_cells.mp hi
  have hh' : i.val < (rank ht).val := hh.2
  have hnext : i.val+1 < G.card := (Nat.succ_le_of_lt hh').trans_lt (rank ht).isLt
  refine ⟨by simpa only [time_rank] using (mem_cells_time.mp hi).1,?_⟩
  rw [← next_time i hnext,← time_rank ht]
  exact (time_strict G).monotone (Nat.succ_le_of_lt hh')

theorem refineCells_marks {G : Finset ℝ} {s t : ℝ}
    (hs : s ∈ G) (ht : t ∈ G) (hst : s ≤ t)
    {M : Type*} (τ : M → ℝ) {w : List M} (hw : w.Pairwise fun x y => τ x ≤ τ y) :
    TimelineGrid.between τ s t w =
      (refineCells hs ht).flatMap
        (fun i => TimelineGrid.between τ (time G i) (atNat G (i.val+1)) w) := by
  have hr : rank hs ≤ rank ht := (time_strict G).le_iff_le.mp
    (by simpa only [time_rank] using hst)
  simpa only [time_rank,refineCells] using marks_refine τ hw hr

theorem candidate_cell_refines {k b : ℕ} (hk : bottom ≤ k) (hkj : k ≤ j)
    (hb : Contained (k+1) b (j+1) r)
    (i : Cell (ClockCandidateGrid.grid k b (by omega) (by omega)))
    (hi : i.val+1 < (ClockCandidateGrid.grid k b (by omega) (by omega)).card)
    (hlo : (start (j+1) r:ℝ) ≤ time _ i)
    (hhi : atNat (ClockCandidateGrid.grid k b (by omega) (by omega)) (i.val+1) ≤ (stop (j+1) r:ℝ)) :
    let A := ClockCandidateGrid.grid k b (by omega) (by omega)
    let G := grid bottom j r h3 ha base safety
    ∃ (hl : time A i ∈ G) (hr : atNat A (i.val+1) ∈ G),
      rank hl ∈ refineCells hl hr ∧
      ∀ (M : Type*) (τ : M → ℝ) (w : List M), (w.Pairwise fun x y => τ x ≤ τ y) →
        between τ (time A i) (atNat A (i.val+1)) w =
          (refineCells hl hr).flatMap (fun l => between τ (time G l) (atNat G (l.val+1)) w) := by
  dsimp only
  have hst := next_strict i hi
  have hl := candidate_mem h3 ha base safety hk hkj hb (time_mem _ i) hlo (hst.le.trans hhi)
  have hr := candidate_mem h3 ha base safety hk hkj hb
    (next_time i hi ▸ time_mem _ (next i hi)) (hlo.trans hst.le) hhi
  exact ⟨hl,hr,refineCells_nonempty hl hr hst,
    fun _ τ _ hw => refineCells_marks hl hr hst.le τ hw⟩

/-- All genuine bottom-star query endpoints for aligned leaves of a parent. -/
def baseCuts (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) : Finset ℝ :=
  (blockIndices ConcreteBaseChoice.bottomLevel (j+1) r).biUnion fun b =>
    univ.biUnion fun v : ClockConcreteBase.Slot Z =>
      { ClockConcreteBase.lower Z (start ConcreteBaseChoice.bottomLevel b) δ v,
        ClockConcreteBase.upper Z (start ConcreteBaseChoice.bottomLevel b) δ v }

/-- The recovery queries indexed by anchors in aligned blocks. Radius level
`k+1` matches the safety observations on children of the next bridge. -/
def hazardCuts (bottom j r : ℕ) : Finset ℝ :=
  (Icc bottom (j+1)).biUnion fun k =>
    (blockIndices k (j+1) r).biUnion fun b =>
      univ.biUnion fun i : Fin (L k) =>
        { ClockConcreteSafety.lower (k+1) (start k b) i,
          ClockConcreteSafety.upper (k+1) (start k b) i }

/-- Parent safety scanning uses the radius of the whole observed
block. Its interior includes the starts of children, where the separate
child hazard probes deliberately have zero padding. -/
def parentSafetyCuts (bottom j r : ℕ) : Finset ℝ :=
  (Icc bottom (j+1)).biUnion fun k =>
    (blockIndices k (j+1) r).biUnion fun b =>
      univ.biUnion fun i : Fin (L k) =>
        { ClockConcreteSafety.lower k (start k b) i,
          ClockConcreteSafety.upper k (start k b) i }

def safetyCuts (bottom j r : ℕ) : Finset ℝ :=
  hazardCuts bottom j r ∪ parentSafetyCuts bottom j r

theorem baseCuts_endpoints (Z : ℕ) (δ : ℝ≥0) (hδ : (δ:ℝ) < 1/2)
    {b : ℕ} (hb : Contained ConcreteBaseChoice.bottomLevel b (j+1) r)
    (v : ClockConcreteBase.Slot Z) :
    let Q := grid bottom j r h3 ha (baseCuts Z δ j r) safety
    ClockConcreteBase.lower Z (start ConcreteBaseChoice.bottomLevel b) δ v ∈ Q ∧
    ClockConcreteBase.upper Z (start ConcreteBaseChoice.bottomLevel b) δ v ∈ Q := by
  let k := ConcreteBaseChoice.bottomLevel
  let l := ClockConcreteBase.lower Z (start k b) δ v
  let u := ClockConcreteBase.upper Z (start k b) δ v
  have hQ (x : ℝ) (hx : x = l ∨ x = u) : x ∈ baseCuts Z δ j r :=
    mem_biUnion.mpr ⟨b,mem_blockIndices.mpr hb,mem_biUnion.mpr
      ⟨v,mem_univ _,by simpa only [mem_insert,mem_singleton] using hx⟩⟩
  have hh := ClockConcreteBase.within_unit Z (start k b) hδ v
  have hlo : (start (j+1) r:ℝ) ≤ l := by
    have he : (start (j+1) r:ℝ) ≤ start k b := by exact_mod_cast hb.1
    linarith [hh.1,Nat.cast_nonneg (α:=ℝ) v.1.val]
  have hhi : u ≤ (stop (j+1) r:ℝ) := by
    have he : (stop k b:ℝ) ≤ stop (j+1) r := by exact_mod_cast hb.2
    have hv : (v.1.val:ℝ) + 1 ≤ L k := by
      have hv := v.1.isLt
      change v.1.val < L k - 1 at hv
      exact_mod_cast (show v.1.val + 1 ≤ L k by omega)
    have he' : (start k b:ℝ) + L k ≤ stop (j+1) r := by
      simpa [stop,start,Nat.add_mul,Nat.cast_add] using he
    calc
      u ≤ (start k b:ℝ) + v.1.val + 1 := hh.2.2
      _ ≤ _ := by linarith
  exact ⟨base_mem h3 ha _ safety (hQ _ (.inl rfl)) hlo (hh.2.1.trans hhi),
    base_mem h3 ha _ safety (hQ _ (.inr rfl)) (hlo.trans hh.2.1) hhi⟩

theorem safetyCuts_endpoints {k b : ℕ} (hk : bottom ≤ k) (hkj : k ≤ j+1)
    (hb : Contained k b (j+1) r) (i : Fin (L k)) :
    let Q := grid bottom j r h3 ha base (safetyCuts bottom j r)
    ClockConcreteSafety.lower (k+1) (start k b) i ∈ Q ∧
    ClockConcreteSafety.upper (k+1) (start k b) i ∈ Q := by
  let l := ClockConcreteSafety.lower (k+1) (start k b) i
  let u := ClockConcreteSafety.upper (k+1) (start k b) i
  have hQ (x : ℝ) (hx : x = l ∨ x = u) : x ∈ safetyCuts bottom j r :=
    mem_union_left _ (mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨hk,hkj⟩,mem_biUnion.mpr
      ⟨b,mem_blockIndices.mpr hb,mem_biUnion.mpr
      ⟨i,mem_univ _,by simpa only [mem_insert,mem_singleton] using hx⟩⟩⟩)
  have hh := ClockConcreteSafety.endpoints (j:=k+1) (by omega) (start k b) i
  have hlo : (start (j+1) r:ℝ) ≤ start k b := by exact_mod_cast hb.1
  have hhi : ((start k b + L k:ℕ):ℝ) ≤ stop (j+1) r := by
    exact_mod_cast (show start k b + L k ≤ stop (j+1) r by
      simpa [start,stop,Nat.add_mul] using hb.2)
  exact ⟨safety_mem h3 ha base _ (hQ _ (.inl rfl)) (hlo.trans hh.1)
      (hh.2.1.trans (hh.2.2.trans hhi)),
    safety_mem h3 ha base _ (hQ _ (.inr rfl)) (hlo.trans (hh.1.trans hh.2.1))
      (hh.2.2.trans hhi)⟩

theorem parentSafetyCuts_endpoints {k b : ℕ} (hk : bottom ≤ k) (hkj : k ≤ j+1)
    (hb : Contained k b (j+1) r) (i : Fin (L k)) :
    let Q := grid bottom j r h3 ha base (safetyCuts bottom j r)
    ClockConcreteSafety.lower k (start k b) i ∈ Q ∧
    ClockConcreteSafety.upper k (start k b) i ∈ Q := by
  let l := ClockConcreteSafety.lower k (start k b) i
  let u := ClockConcreteSafety.upper k (start k b) i
  have hQ (x : ℝ) (hx : x = l ∨ x = u) : x ∈ safetyCuts bottom j r :=
    mem_union_right _ (mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨hk,hkj⟩,mem_biUnion.mpr
      ⟨b,mem_blockIndices.mpr hb,mem_biUnion.mpr
      ⟨i,mem_univ _,by simpa only [mem_insert,mem_singleton] using hx⟩⟩⟩)
  have hh := ClockConcreteSafety.endpoints (j:=k) (by omega) (start k b) i
  have hlo : (start (j+1) r:ℝ) ≤ start k b := by exact_mod_cast hb.1
  have hhi : ((start k b + L k:ℕ):ℝ) ≤ stop (j+1) r := by
    exact_mod_cast (show start k b + L k ≤ stop (j+1) r by
      simpa [start,stop,Nat.add_mul] using hb.2)
  exact ⟨safety_mem h3 ha base _ (hQ _ (.inl rfl)) (hlo.trans hh.1)
      (hh.2.1.trans (hh.2.2.trans hhi)),
    safety_mem h3 ha base _ (hQ _ (.inr rfl)) (hlo.trans (hh.1.trans hh.2.1))
      (hh.2.2.trans hhi)⟩

/-- A selected local cut survives clipping by every ancestor block. -/
theorem selected_cut_mem {k b : ℕ} (hk : bottom ≤ k) (hkj : k ≤ j)
    (hb : Contained (k+1) b (j+1) r) {t : ℝ}
    (ht : t ∈ ClockCandidateGrid.grid k b (by omega) (by omega))
    (hin : ClockCandidateGrid.Within k b t) :
    t ∈ grid bottom j r h3 ha base safety := by
  have hlo : (start (j+1) r:ℝ) ≤ start (k+1) b := by exact_mod_cast hb.1
  have hhi : (stop (k+1) b:ℝ) ≤ stop (j+1) r := by exact_mod_cast hb.2
  exact candidate_mem h3 ha base safety hk hkj hb ht (hlo.trans hin.1.le)
    (hin.2.le.trans hhi)

section Witness
open ClockAdaptiveCuts ClockSpace ClockBridgeSchedule
variable {k b Z : ℕ} {C : Hierarchy.Children k} {a d : Fin (B (k+1))}
  {ω : Sample}
  (P : @PairWitness k b C a d (actualSafe Z k b ω))

theorem selected_safe_parent : actualSafe Z k b ω ⊆ Hierarchy.interval (k+1) b :=
  filter_subset _ _

theorem selected_interior (i : Fin (Timeline.count (k+1))) :
    b * L (k+1) < P.front i ∧ b * L (k+1) < P.back i :=
  ⟨(mem_filter.mp (P.front_mem i).2).2.1,(mem_filter.mp (P.back_mem i).2).2.1⟩

end Witness

section GenericWitness
open ClockAdaptiveCuts ClockBridgeSchedule
variable {k b : ℕ} {C : Hierarchy.Children k} {a d : Fin (B (k+1))}
  {safe : Finset ℕ} (P : @PairWitness k b C a d safe)

theorem witness_interior (hi : ∀ x ∈ safe, b * L (k+1) < x)
    (i : Fin (Timeline.count (k+1))) :
    b * L (k+1) < P.front i ∧ b * L (k+1) < P.back i :=
  ⟨hi _ (P.front_mem i).2,hi _ (P.back_mem i).2⟩

theorem witness_boundaries (hk : bottom ≤ k) (hkj : k ≤ j)
    (hb : Contained (k+1) b (j+1) r)
    (hs : safe ⊆ Hierarchy.interval (k+1) b)
    (hi : ∀ x ∈ safe, b * L (k+1) < x) (hm : 0 < Timeline.count (k+1)) :
    ClockPhysicalTable.Boundaries (grid bottom j r h3 ha base safety) P.cuts := by
  have h3k : 3 ≤ k := by omega
  have hka : ExpanderThreshold.start ≤ k+1 := by omega
  have hS := ClockCandidateGrid.boundaries P h3k hka hm hs
  have hI := ClockCandidateGrid.within_cuts P h3k hs (witness_interior P hi)
  let i₀ : Fin (Timeline.count (k+1)) := ⟨0,hm⟩
  refine ⟨fun i => selected_cut_mem h3 ha base safety hk hkj hb (hS.front i) (hI i).1,
    fun i => selected_cut_mem h3 ha base safety hk hkj hb (hS.back i) (hI i).2.2.2.2.2.1,
    selected_cut_mem h3 ha base safety hk hkj hb hS.first (hI i₀).2.2.1,
    selected_cut_mem h3 ha base safety hk hkj hb hS.center (hI i₀).2.2.2.1,
    selected_cut_mem h3 ha base safety hk hkj hb hS.last (hI i₀).2.2.2.2.1⟩

theorem witness_slot (hk : bottom ≤ k) (hkj : k ≤ j)
    (hb : Contained (k+1) b (j+1) r)
    (hs : safe ⊆ Hierarchy.interval (k+1) b)
    (hi : ∀ x ∈ safe, b * L (k+1) < x) (i : Fin (Timeline.count (k+1))) :
    let G := grid bottom j r h3 ha base safety
    P.cuts.front i ∈ G ∧ frontEnd P.cuts i ∈ G ∧
      ClockBridgePathSound.laneExit (k+1) (P.front i) ∈ G ∧
    P.cuts.back i ∈ G ∧ backStart P.cuts i ∈ G ∧
      ClockBridgePathSound.laneEntry (k+1) (P.back i) ∈ G := by
  have hL := ClockCandidateGrid.slotEnds P (by omega) (by omega) hs i
  have hA := ClockCandidateGrid.within_anchors P hs (witness_interior P hi) i
  have hI := ClockCandidateGrid.within_cuts P (by omega) hs (witness_interior P hi) i
  exact ⟨selected_cut_mem h3 ha base safety hk hkj hb hL.1 hA.1,
    selected_cut_mem h3 ha base safety hk hkj hb hL.2.1 hI.1,
    selected_cut_mem h3 ha base safety hk hkj hb hL.2.2.1 hI.2.1,
    selected_cut_mem h3 ha base safety hk hkj hb hL.2.2.2.1 hA.2,
    selected_cut_mem h3 ha base safety hk hkj hb hL.2.2.2.2.1 hI.2.2.2.2.2.1,
    selected_cut_mem h3 ha base safety hk hkj hb hL.2.2.2.2.2 hI.2.2.2.2.2.2⟩

theorem witness_lanes (hk : bottom ≤ k) (hkj : k ≤ j)
    (hb : Contained (k+1) b (j+1) r)
    (hs : safe ⊆ Hierarchy.interval (k+1) b)
    (hi : ∀ x ∈ safe, b * L (k+1) < x) (i : Fin (Timeline.count (k+1)))
    (v : ClockConcreteLane.Chan (k+1)) :
    let w := ClockConcreteLane.laneWidth (k+1)
      (ClockConcreteLane.active_two (by omega))
    let G := grid bottom j r h3 ha base safety
    ClockConcreteLane.lower (k+1) (ClockCandidateGrid.fOrigin k (P.front i)) w v ∈ G ∧
    ClockConcreteLane.upper (k+1) (ClockCandidateGrid.fOrigin k (P.front i)) w v ∈ G ∧
    ClockBackwardLane.lower (k+1) (ClockCandidateGrid.bOrigin k (P.back i)) w v ∈ G ∧
    ClockBackwardLane.upper (k+1) (ClockCandidateGrid.bOrigin k (P.back i)) w v ∈ G := by
  have hI := ClockCandidateGrid.within_lanes P (by omega) (by omega) hs
    (witness_interior P hi) i v
  have hF := ClockCandidateGrid.forwardEnds P (by omega) (by omega) hs i v
  have hB := ClockCandidateGrid.backwardEnds P (by omega) (by omega) hs i v
  exact ⟨selected_cut_mem h3 ha base safety hk hkj hb hF.1 hI.1,
    selected_cut_mem h3 ha base safety hk hkj hb hF.2 hI.2.1,
    selected_cut_mem h3 ha base safety hk hkj hb hB.1 hI.2.2.1,
    selected_cut_mem h3 ha base safety hk hkj hb hB.2 hI.2.2.2⟩

end GenericWitness

end
end PS.ClockHierarchyGrid
