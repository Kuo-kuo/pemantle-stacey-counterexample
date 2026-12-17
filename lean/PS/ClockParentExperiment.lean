import PS.ClockHierarchyGrid
import PS.ClockCanonicalAtlas
import PS.ClockAtlasScope
import PS.ClockAtlasTerminal

/-! Concrete finite experiment for one aligned parent block. It includes
all its lower-depth bridge, hazard, and base queries without introducing
an independent copy of any physical clock-time region. -/
namespace PS.ClockParentExperiment
open Set Finset MeasureTheory ProbabilityTheory
open ClockSpace ClockCanonicalAtlas ClockPacketAtlas ClockConcreteReservoir
open scoped NNReal ENNReal Classical
noncomputable section

abbrev J := ConcreteBaseChoice.bottomLevel

theorem bottom_three : 3 ≤ J := ConcreteBaseChoice.bottomLevel_ge.trans' (by norm_num)
theorem bottom_active : ExpanderThreshold.start ≤ J+1 := ConcreteBaseChoice.bottomLevel_succ.ge

def G (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) : Finset ℝ :=
  ClockHierarchyGrid.grid J j r bottom_three bottom_active
    (ClockHierarchyGrid.baseCuts Z δ j r) (ClockHierarchyGrid.safetyCuts J j r)

theorem nonnegative (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) {x : ℝ} (hx : x ∈ G Z δ j r) :
    0 ≤ x :=
  ClockHierarchyGrid.nonnegative bottom_three bottom_active _ _ hx

def Q (j : ℕ) : Finset ℕ := Icc (J+1) (j+1)

theorem hQ (j : ℕ) : ∀ k ∈ Q j, ExpanderThreshold.start ≤ k :=
  fun _ hk => bottom_active.trans (mem_Icc.mp hk).1

theorem mem_Q {j k : ℕ} (hJ : J ≤ k) (hk : k ≤ j) : k+1 ∈ Q j :=
  mem_Icc.mpr ⟨Nat.succ_le_succ hJ,Nat.succ_le_succ hk⟩

def requested (Z j : ℕ) : Finset Clock := ClockAtlasScope.requested Z (J+1) (j+1)

abbrev RawI (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) :=
  Atom Z (hQ j) (requested Z j) (G Z δ j r)

abbrev RawD (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) : RawI Z δ j r → Type := Output

def rawSample (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) (ω : Sample) : Fresh.World (RawD Z δ j r) :=
  fun i => observe Z (hQ j) (requested Z j) (G Z δ j r) i ω

theorem independent (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) (rate : ℝ≥0) :
    iIndepFun (fun i ω => rawSample Z δ j r ω i) (law rate) :=
  observe_independent Z (hQ j) _ _ rate (fun _ => nonnegative Z δ j r)

theorem null_coordinate (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) (rate : ℝ≥0)
    (i : RawI Z δ j r) (x : RawD Z δ j r i) :
    NullMeasurableSet {ω | rawSample Z δ j r ω i = x} (law rate) :=
  observe_null Z (hQ j) _ _ rate (fun _ => nonnegative Z δ j r) i x

def rawAtRate (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) (rate : ℝ≥0) :
    ClockPhysicalSlot.Experiment (RawD Z δ j r) rate where
  P := atlasLaw Z (hQ j) _ _ rate (fun _ => nonnegative Z δ j r)
  sample := rawSample Z δ j r
  null_atom := by
    intro x
    have he : {ω | rawSample Z δ j r ω = x} = ⋂ i, {ω | rawSample Z δ j r ω i = x i} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iInter, funext_iff]
    rw [he]
    exact NullMeasurableSet.iInter (fun i => null_coordinate Z δ j r rate i (x i))
  atom := observe_fiber Z (hQ j) _ _ rate (fun _ => nonnegative Z δ j r)

abbrev rawE (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) :
    ClockPhysicalSlot.Experiment (RawD Z δ j r) Certificates.positiveRate :=
  rawAtRate Z δ j r Certificates.positiveRate

def rawCell {Z : ℕ} {δ : ℝ≥0} {j r : ℕ} :
    RawI Z δ j r → ActiveCell (G Z δ j r)
  | .inl w => w.2
  | .inr l => l.2

def rawLeft {Z : ℕ} {δ : ℝ≥0} {j r : ℕ} (i : RawI Z δ j r) : ℝ := cellLeft (rawCell i)
def rawRight {Z : ℕ} {δ : ℝ≥0} {j r : ℕ} (i : RawI Z δ j r) : ℝ := cellRight (rawCell i)

theorem left_lt_right {Z : ℕ} {δ : ℝ≥0} {j r : ℕ} (i : RawI Z δ j r) :
    rawLeft i < rawRight i := cellLeft_lt_right (rawCell i)

def rawClocks {Z : ℕ} {δ : ℝ≥0} {j r : ℕ} : RawI Z δ j r → Finset Clock
  | .inl w => univ.image (atlasLabels Z (hQ j) w)
  | .inr l => {laneClock l}

def rawSupport (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) (i : RawI Z δ j r) : Set (Clock × ℝ) :=
  {z | z.1 ∈ rawClocks i ∧ z.2 ∈ Ioc (rawLeft i) (rawRight i)}

theorem support_owner {Z : ℕ} {δ : ℝ≥0} {j r : ℕ}
    (w : ReservoirAtom (Q j) (G Z δ j r)) (a : HarrisWindow.Label (Reservoir w.1.val))
    {t : ℝ} (ht : t ∈ Ioc (cellLeft w.2) (cellRight w.2)) :
    (atlasLabels Z (hQ j) w a,t) ∈ rawSupport Z δ j r (.inl w) :=
  ⟨mem_image_of_mem _ (mem_univ _),ht⟩

theorem support_lane {Z : ℕ} {δ : ℝ≥0} {j r : ℕ}
    (i : LaneAtom Z (hQ j) (requested Z j) (G Z δ j r))
    {t : ℝ} (ht : t ∈ Ioc (cellLeft i.2) (cellRight i.2)) :
    (laneClock i,t) ∈ rawSupport Z δ j r (.inr i) :=
  ⟨mem_singleton_self _,ht⟩

/-- The unique terminal rank is mapped to a dummy with no physical support.
The extra probability factor is exactly one. -/
abbrev I (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) := RawI Z δ j r ⊕ Unit

abbrev D (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) : I Z δ j r → Type :=
  ClockAtlasTerminal.Extended (RawD Z δ j r)

def physical {Z : ℕ} {δ : ℝ≥0} {j r : ℕ} : RawI Z δ j r ↪ I Z δ j r :=
  Function.Embedding.inl

abbrev dummy {Z : ℕ} {δ : ℝ≥0} {j r : ℕ} : I Z δ j r := .inr ()

def sample (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) (ω : Sample) : Fresh.World (D Z δ j r) :=
  fun i => ClockAtlasTerminal.extend (fun k o => rawSample Z δ j r o k) i ω

def rawWorld {Z : ℕ} {δ : ℝ≥0} {j r : ℕ} (x : Fresh.World (D Z δ j r)) :
    Fresh.World (RawD Z δ j r) := fun i => x (physical i)

theorem sample_fiber_eq {Z : ℕ} {δ : ℝ≥0} {j r : ℕ} (x : Fresh.World (D Z δ j r)) :
    {ω | sample Z δ j r ω = x} = {ω | rawSample Z δ j r ω = rawWorld x} := by
  ext ω
  simp only [Set.mem_setOf_eq]
  constructor
  · intro h
    funext i
    exact congrFun h (physical i)
  · intro h
    funext i
    cases i with
    | inl k => exact congrFun h k
    | inr k => exact Subsingleton.elim (α:=Unit) _ _

theorem sample_independent (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) (rate : ℝ≥0) :
    iIndepFun (fun i ω => sample Z δ j r ω i) (law rate) :=
  ClockAtlasTerminal.extend_independent _ (independent Z δ j r rate)

theorem sample_null (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) (rate : ℝ≥0)
    (i : I Z δ j r) (x : D Z δ j r i) :
    NullMeasurableSet ((fun ω => sample Z δ j r ω i) ⁻¹' {x}) (law rate) :=
  ClockAtlasTerminal.extend_null _ (fun p v => null_coordinate Z δ j r rate p v) i x

def parentLaw (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) (rate : ℝ≥0) :
    Fresh.Law (D Z δ j r) :=
  ClockAdaptiveAdapter.nullObservationLaw (fun i ω => sample Z δ j r ω i)
    (sample_null Z δ j r rate)

def atRate (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) (rate : ℝ≥0) :
    ClockPhysicalSlot.Experiment (D Z δ j r) rate where
  P := parentLaw Z δ j r rate
  sample := sample Z δ j r
  null_atom := by
    intro x
    rw [sample_fiber_eq x]
    exact (rawAtRate Z δ j r rate).null_atom (rawWorld x)
  atom := ClockAdaptiveAdapter.null_observation_fiber (fun i ω => sample Z δ j r ω i)
    (sample_null Z δ j r rate) (sample_independent Z δ j r rate)

abbrev E (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) :
    ClockPhysicalSlot.Experiment (D Z δ j r) Certificates.positiveRate :=
  atRate Z δ j r Certificates.positiveRate

def atlas (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) (k : {k : ℕ // k ∈ Q j}) :
    ClockHighTable.Atlas (D := D Z δ j r) (B := G Z δ j r) (Z := Z) (hQ j _ k.property) :=
  ClockAtlasTerminal.highAtlas (Z := Z) (hQ := hQ j) (requested := requested Z j)
    k (fun _ => nonnegative Z δ j r)

theorem atlas_sample (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) (k : {k : ℕ // k ∈ Q j}) (ω : Sample) :
    (atlas Z δ j r k).world ω = (E Z δ j r).sample ω := rfl

theorem atlas_law (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) (k : {k : ℕ // k ∈ Q j}) :
    (atlas Z δ j r k).P = (E Z δ j r).P := rfl

theorem atlas_independent (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) (k : {k : ℕ // k ∈ Q j}) :
    iIndepFun (atlas Z δ j r k).X (law Certificates.positiveRate) :=
  sample_independent Z δ j r Certificates.positiveRate

def left {Z : ℕ} {δ : ℝ≥0} {j r : ℕ} : I Z δ j r → ℝ
  | .inl i => rawLeft i
  | .inr _ => ClockHierarchyGrid.stop (j+1) r

def right {Z : ℕ} {δ : ℝ≥0} {j r : ℕ} : I Z δ j r → ℝ
  | .inl i => rawRight i
  | .inr _ => ClockHierarchyGrid.stop (j+1) r

theorem terminal_time {Z : ℕ} {δ : ℝ≥0} {j r : ℕ}
    (i : TimelineGrid.Cell (G Z δ j r)) (hi : ¬ i.val+1 < (G Z δ j r).card) :
    TimelineGrid.time (G Z δ j r) i = ClockHierarchyGrid.stop (j+1) r := by
  have ht : (ClockHierarchyGrid.stop (j+1) r : ℝ) ∈ G Z δ j r :=
    (ClockHierarchyGrid.parent_mem bottom_three bottom_active
      (ClockHierarchyGrid.baseCuts Z δ j r) (ClockHierarchyGrid.safetyCuts J j r)).2
  have hle : TimelineGrid.rank ht ≤ i := by
    change (TimelineGrid.rank ht).val ≤ i.val
    have := (TimelineGrid.rank ht).isLt
    omega
  have hge := (TimelineGrid.time_strict _).monotone hle
  rw [TimelineGrid.time_rank] at hge
  exact le_antisymm
    (ClockHierarchyGrid.support bottom_three bottom_active _ _
      (TimelineGrid.time_mem _ i)).2 hge

theorem atlas_left (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) (k : {k : ℕ // k ∈ Q j})
    (i : TimelineGrid.Cell (G Z δ j r)) :
    left ((atlas Z δ j r k).idx i) = TimelineGrid.time (G Z δ j r) i := by
  change left (ClockAtlasTerminal.fullIndex k i :
    I Z δ j r) = TimelineGrid.time _ i
  simp only [ClockAtlasTerminal.fullIndex, Function.Embedding.coeFn_mk, ClockAtlasTerminal.indexOf]
  split
  · rfl
  · exact (terminal_time i ‹_›).symm

def support (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) : I Z δ j r → Set (Clock × ℝ)
  | .inl i => rawSupport Z δ j r i
  | .inr _ => ∅

theorem support_dummy {Z : ℕ} {δ : ℝ≥0} {j r : ℕ} :
    support Z δ j r dummy = ∅ := rfl

theorem support_physical {Z : ℕ} {δ : ℝ≥0} {j r : ℕ} (i : RawI Z δ j r) :
    support Z δ j r (physical i) = rawSupport Z δ j r i := rfl

theorem support_time {Z : ℕ} {δ : ℝ≥0} {j r : ℕ} {i : I Z δ j r} {z : Clock × ℝ}
    (hz : z ∈ support Z δ j r i) : z.2 ∈ Ioc (left i) (right i) := by
  cases i with
  | inl i => exact hz.2
  | inr i => exact hz.elim

theorem support_physical_owner {Z : ℕ} {δ : ℝ≥0} {j r : ℕ}
    (w : ReservoirAtom (Q j) (G Z δ j r)) (a : HarrisWindow.Label (Reservoir w.1.val))
    {t : ℝ} (ht : t ∈ Ioc (cellLeft w.2) (cellRight w.2)) :
    (atlasLabels Z (hQ j) w a,t) ∈ support Z δ j r (physical (.inl w)) :=
  support_owner w a ht

theorem support_physical_lane {Z : ℕ} {δ : ℝ≥0} {j r : ℕ}
    (i : LaneAtom Z (hQ j) (requested Z j) (G Z δ j r))
    {t : ℝ} (ht : t ∈ Ioc (cellLeft i.2) (cellRight i.2)) :
    (laneClock i,t) ∈ support Z δ j r (physical (.inr i)) :=
  support_lane i ht

theorem atlas_index_high (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) (k : {k : ℕ // k ∈ Q j})
    (i : TimelineGrid.Cell (G Z δ j r)) :
    support Z δ j r ((atlas Z δ j r k).idx i) ⊆
      ClockFreshSupport.reservoir Z k.val (hQ j _ k.property) := by
  change support Z δ j r (ClockAtlasTerminal.fullIndex k i) ⊆ _
  simp only [ClockAtlasTerminal.fullIndex, Function.Embedding.coeFn_mk, ClockAtlasTerminal.indexOf]
  split
  · intro z hz
    change z.1 ∈ (Finset.univ.image (atlasLabels Z (hQ j) (k,⟨i,‹_›⟩))) ∧ _ at hz
    obtain ⟨a,_,he⟩ := mem_image.mp hz.1
    exact ⟨a,he.symm⟩
  · exact Set.empty_subset _

theorem atlas_index_outside_low (Z : ℕ) (δ : ℝ≥0) (j r : ℕ)
    (k : {k : ℕ // k ∈ Q j}) (i : TimelineGrid.Cell (G Z δ j r)) :
    (atlas Z δ j r k).idx i ∉ ClockAtlasScope.lowCoords Z k.val (support Z δ j r) :=
  ClockAtlasScope.atom_high_of_reservoir (hQ j _ k.property) (atlas_index_high Z δ j r k i)

end
end PS.ClockParentExperiment
