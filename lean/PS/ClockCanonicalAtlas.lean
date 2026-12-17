import PS.ClockPacketAtlas

/-! Each physical clock-time region is owned exactly once. Reservoir words
supply two oriented maps and every internal gate bit; any requested clock
outside all selected reservoirs has its own one-bit coordinate per cell. -/
namespace PS.ClockCanonicalAtlas
open Set Finset MeasureTheory ProbabilityTheory
open ClockSpace ClockShiftedWord ClockProductPacket ClockPacketAtlas
open ClockConcreteReservoir ClockActualReservoir ClockReverseReservoir HarrisWindow
open scoped Classical NNReal ENNReal
noncomputable section

def reservoirClocks (Z : ℕ) {Q : Finset ℕ} (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j) :
    Finset Clock :=
  Finset.univ.biUnion (fun j : {j : ℕ // j ∈ Q} =>
    Finset.univ.image (clockLabels (embed Z j.val (hQ _ j.property))))

theorem reservoirClock_mem (Z : ℕ) {Q : Finset ℕ} (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j)
    (j : {j : ℕ // j ∈ Q}) (a : Label (Reservoir j.val)) :
    clockLabels (embed Z j.val (hQ _ j.property)) a ∈ reservoirClocks Z hQ :=
  Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩

theorem reservoirClock_mem_iff (Z : ℕ) {Q : Finset ℕ}
    (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j) (c : Clock) :
    c ∈ reservoirClocks Z hQ ↔ ∃ j : {j : ℕ // j ∈ Q},
      ∃ a : Label (Reservoir j.val), clockLabels (embed Z j.val (hQ _ j.property)) a = c := by
  simp [reservoirClocks]

def externalClocks (Z : ℕ) {Q : Finset ℕ} (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j)
    (requested : Finset Clock) : Finset Clock :=
  requested \ reservoirClocks Z hQ

abbrev LaneAtom (Z : ℕ) {Q : Finset ℕ} (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j)
    (requested : Finset Clock) (B : Finset ℝ) :=
  {c : Clock // c ∈ externalClocks Z hQ requested} × ActiveCell B

abbrev LabelPack (C V : Type) := Finset C × (SharedMap V × SharedMap V)

abbrev Atom (Z : ℕ) {Q : Finset ℕ} (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j)
    (requested : Finset Clock) (B : Finset ℝ) :=
  ReservoirAtom Q B ⊕ LaneAtom Z hQ requested B

abbrev laneClock {Z : ℕ} {Q : Finset ℕ} {hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j}
    {requested : Finset Clock} {B : Finset ℝ} (i : LaneAtom Z hQ requested B) : Clock := i.1.val

abbrev laneCell {Z : ℕ} {Q : Finset ℕ} {hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j}
    {requested : Finset Clock} {B : Finset ℝ} (i : LaneAtom Z hQ requested B) : ActiveCell B := i.2

abbrev LocalPack {Q : Finset ℕ} {B : Finset ℝ} (w : ReservoirAtom Q B) :=
  LabelPack (Label (Reservoir w.1.val)) (Reservoir w.1.val)

abbrev Output {Z : ℕ} {Q : Finset ℕ} {hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j}
    {requested : Finset Clock} {B : Finset ℝ} (p : Atom Z hQ requested B) : Type :=
  Mixed LocalPack p

noncomputable instance outputFintype {Z : ℕ} {Q : Finset ℕ}
    {hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j} {requested : Finset Clock} {B : Finset ℝ}
    (p : Atom Z hQ requested B) : Fintype (Output p) := by
  cases p with
  | inl w => exact inferInstanceAs (Fintype (LocalPack w))
  | inr i => exact inferInstanceAs (Fintype Bool)

instance outputMeasurable {Z : ℕ} {Q : Finset ℕ}
    {hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j} {requested : Finset Clock} {B : Finset ℝ}
    (p : Atom Z hQ requested B) : MeasurableSpace (Output p) := ⊤

instance outputDiscrete {Z : ℕ} {Q : Finset ℕ}
    {hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j} {requested : Finset Clock} {B : Finset ℝ}
    (p : Atom Z hQ requested B) : DiscreteMeasurableSpace (Output p) := ⟨fun _ => trivial⟩

/-- The finite set records every label that occurred, not times or
multiplicity; the two maps retain exactly what their chronology requires. -/
def pack {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (l : List (Label V)) :
    LabelPack (Label V) V :=
  (l.toFinset, applyWord G l, applyWord G (turn l))

def packWord (Z : ℕ) {Q : Finset ℕ} {B : Finset ℝ}
    (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j)
    (w : ReservoirAtom Q B) : List (Label (Reservoir w.1.val)) → LocalPack w :=
  pack (reservoirGraph Z w.1.val (hQ _ w.1.property))

def observe (Z : ℕ) {Q : Finset ℕ} (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j)
    (requested : Finset Clock) (B : Finset ℝ) :
    (p : Atom Z hQ requested B) → Sample → Output p :=
  physicalAtlas (fun w : ReservoirAtom Q B => Label (Reservoir w.1.val)) (atlasLabels Z hQ)
    laneClock (leftEnd laneCell) (rightEnd laneCell) LocalPack (packWord Z hQ)

theorem observe_owner_word (Z : ℕ) {Q : Finset ℕ} (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j)
    (requested : Finset Clock) {B : Finset ℝ} (w : ReservoirAtom Q B)
    (r : ℝ≥0) (hB : ∀ a ∈ B, 0 ≤ a) :
    ∀ᵐ ω ∂law r, observe Z hQ requested B (.inl w) ω =
      packWord Z hQ w (labelsIn (embed Z w.1.val (hQ _ w.1.property))
        (cellLeft w.2) (cellRight w.2) ω) :=
  physicalAtlas_owner _ _ r laneClock _ _ _ _ w (leftEnd_nonneg laneCell hB (.inl w))

theorem observe_owner_maps (Z : ℕ) {Q : Finset ℕ} (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j)
    (requested : Finset Clock) {B : Finset ℝ} (w : ReservoirAtom Q B)
    (r : ℝ≥0) (hB : ∀ a ∈ B, 0 ≤ a) :
    ∀ᵐ ω ∂law r, (observe Z hQ requested B (.inl w) ω).2 =
      (forwardMap Z w.1.val (hQ _ w.1.property) (cellLeft w.2) (cellRight w.2) ω,
       backwardMap Z w.1.val (hQ _ w.1.property) (cellLeft w.2) (cellRight w.2) ω) :=
  (observe_owner_word Z hQ requested w r hB).mono (fun _ h => congrArg Prod.snd h)

theorem observe_owner_has (Z : ℕ) {Q : Finset ℕ} (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j)
    (requested : Finset Clock) {B : Finset ℝ} (w : ReservoirAtom Q B)
    (r : ℝ≥0) (hB : ∀ a ∈ B, 0 ≤ a) :
    ∀ᵐ ω ∂law r, ∀ a : Label (Reservoir w.1.val),
      a ∈ (observe Z hQ requested B (.inl w) ω).1 ↔
        ∃ k, mark (atlasLabels Z hQ w a) k ω ∈ Ioc (cellLeft w.2) (cellRight w.2) := by
  filter_upwards [observe_owner_word Z hQ requested w r hB,
    ClockPacketRead.packetHas_iff r (atlasLabels Z hQ w) (atlasLabels Z hQ w).injective
      (t := cellRight w.2) (hB _ (TimelineGrid.time_mem _ w.2.val))] with ω h₁ h₂
  intro a
  rw [h₁]
  simpa [ClockPacketRead.packetHas,packWord,pack,atlasLabels,labelsIn,cellLeft] using h₂ a

theorem observe_lane_has (Z : ℕ) {Q : Finset ℕ} (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j)
    (requested : Finset Clock) {B : Finset ℝ} (i : LaneAtom Z hQ requested B)
    (r : ℝ≥0) (hB : ∀ a ∈ B, 0 ≤ a) :
    ∀ᵐ ω ∂law r, observe Z hQ requested B (.inr i) ω = true ↔
      ∃ k, mark (laneClock i) k ω ∈ Ioc (cellLeft (laneCell i)) (cellRight (laneCell i)) :=
  physicalAtlas_lane _ _ r laneClock _ _ _ _ i (leftEnd_nonneg laneCell hB (.inr i))

theorem lane_cell_distinct {Z : ℕ} {Q : Finset ℕ}
    {hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j} {requested : Finset Clock} {B : Finset ℝ}
    {i j : LaneAtom Z hQ requested B} (hne : i ≠ j) (h : laneClock i = laneClock j) :
    laneCell i ≠ laneCell j :=
  fun he => hne (Prod.ext (Subtype.ext h) he)

theorem lane_not_reservoir (Z : ℕ) {Q : Finset ℕ} (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j)
    (requested : Finset Clock) {B : Finset ℝ} (w : ReservoirAtom Q B)
    (i : LaneAtom Z hQ requested B) (a : Label (Reservoir w.1.val)) :
    atlasLabels Z hQ w a ≠ laneClock i := by
  intro he
  have hm := (Finset.mem_sdiff.mp i.1.property).2
  apply hm
  change laneClock i ∈ _
  rw [← he]
  exact reservoirClock_mem Z hQ w.1 a


theorem observe_independent (Z : ℕ) {Q : Finset ℕ} (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j)
    (requested : Finset Clock) (B : Finset ℝ) (r : ℝ≥0) (hB : ∀ a ∈ B, 0 ≤ a) :
    iIndepFun (observe Z hQ requested B) (law r) := by
  apply physicalAtlas_independent _ _ _ _ _ _ _ (leftEnd_nonneg laneCell hB) (leftEnd_lt_rightEnd laneCell)
  · intro w v hn a b he
    exact concrete_reservoir_regions_disjoint Z (hQ _ w.1.property) (hQ _ v.1.property)
      (fun hh => hn (Prod.ext (Subtype.ext (congrArg Prod.fst hh))
        (congrArg (fun p : ℕ × ActiveCell B => p.2) hh))) a b he
  · intro i j h he
    exact activeCells_disjoint (lane_cell_distinct h he)
  · intro w i a he
    exact (lane_not_reservoir Z hQ requested w i a he).elim

theorem observe_null (Z : ℕ) {Q : Finset ℕ} (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j)
    (requested : Finset Clock) (B : Finset ℝ) (r : ℝ≥0) (hB : ∀ a ∈ B, 0 ≤ a)
    (p : Atom Z hQ requested B) (v : Output p) :
    NullMeasurableSet (observe Z hQ requested B p ⁻¹' {v}) (law r) :=
  physicalAtlas_null _ _ r laneClock _ _ _ (leftEnd_nonneg laneCell hB) (leftEnd_lt_rightEnd laneCell)
    (packWord Z hQ) p v

def atlasLaw (Z : ℕ) {Q : Finset ℕ} (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j)
    (requested : Finset Clock) (B : Finset ℝ) (r : ℝ≥0) (hB : ∀ a ∈ B, 0 ≤ a) :
    Fresh.Law (Output (Z := Z) (hQ := hQ) (requested := requested) (B := B)) :=
  ClockAdaptiveAdapter.nullObservationLaw (observe Z hQ requested B)
    (observe_null Z hQ requested B r hB)

theorem observe_fiber (Z : ℕ) {Q : Finset ℕ} (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j)
    (requested : Finset Clock) (B : Finset ℝ) (r : ℝ≥0) (hB : ∀ a ∈ B, 0 ≤ a)
    (x : Fresh.World (Output (Z := Z) (hQ := hQ) (requested := requested) (B := B))) :
    law r {ω | (fun p => observe Z hQ requested B p ω) = x} =
      ENNReal.ofReal (Fresh.wt (atlasLaw Z hQ requested B r hB) x) :=
  ClockAdaptiveAdapter.null_observation_fiber (observe Z hQ requested B)
    (observe_null Z hQ requested B r hB) (observe_independent Z hQ requested B r hB) x

end
end PS.ClockCanonicalAtlas
