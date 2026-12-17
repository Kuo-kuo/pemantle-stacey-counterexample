import PS.ClockAtlasRoute
import PS.ClockAtlasTerminal
import PS.ClockPacketRead

/-! Coarse physical queries are unions of routed elementary reads.
Their support excludes the terminal dummy by construction. -/
namespace PS.ClockAtlasGateRead
open Set Finset MeasureTheory ProbabilityTheory
open ClockSpace ClockCanonicalAtlas ClockPacketAtlas ClockAtlasRoute ClockAtlasTerminal
open scoped Classical NNReal ENNReal
noncomputable section

variable {Z : ℕ} {Q : Finset ℕ} {hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j}
variable {requested : Finset Clock} {B : Finset ℝ}
variable {c : Clock}

def support (rr : Route Z hQ requested c) (p q : TimelineGrid.Cell B) :
    Set (FullAtom Z hQ requested B) :=
  {a | ∃ i : ActiveCell B, i.val ∈ TimelineGrid.cells B p q ∧ a = .inl (rr.atom i)}

def hasOn (rr : Route Z hQ requested c) (p q : TimelineGrid.Cell B)
    (x : Fresh.World (FullOutput (Z := Z) (hQ := hQ) (requested := requested) (B := B))) : Bool :=
  decide (∃ i : ActiveCell B, i.val ∈ TimelineGrid.cells B p q ∧
    rr.bit i (fun p => x (.inl p)) = true)

theorem hasOn_reads (rr : Route Z hQ requested c) (p q : TimelineGrid.Cell B) :
    Fresh.Reads (support rr p q) (hasOn rr p q) := by
  intro x y h
  unfold hasOn
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  have he := rr.bit_reads i (fun p => x (.inl p)) (fun p => y (.inl p)) (fun a ha => by
    have hh : a = rr.atom i := ha
    exact h (.inl a) ⟨i,hi,congrArg Sum.inl hh⟩)
  rw [he]

theorem hasOn_actual (rr : Route Z hQ requested c) (r : ℝ≥0) (hB : ∀ a ∈ B, 0 ≤ a) :
    ∀ᵐ ω ∂law r, ∀ p q : TimelineGrid.Cell B,
      hasOn rr p q (fun i => extend (observe Z hQ requested B) i ω) = true ↔
        ∃ k, mark c k ω ∈ Ioc (TimelineGrid.time B p) (TimelineGrid.time B q) := by
  have ha := ae_all_iff.2 (fun i : ActiveCell B => rr.bit_exact i r hB)
  filter_upwards [ha] with ω hω
  intro p q
  simp only [hasOn,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,h⟩
    obtain ⟨k,hk⟩ := (hω i).mp h
    exact ⟨k,((TimelineGrid.mem_cells_time.mp hi).1.trans_lt hk.1),
      hk.2.trans (ClockPacketRead.cell_end_le hi)⟩
  · rintro ⟨k,hk⟩
    obtain ⟨i,hi,_⟩ := ClockPacketRead.covers_time_right hk.1 hk.2
    let ii : ActiveCell B := ⟨i,ClockPacketRead.succ_bounded hi.1⟩
    exact ⟨ii,hi.1,(hω ii).mpr ⟨k,hi.2⟩⟩

theorem support_without_dummy (rr : Route Z hQ requested c) (p q : TimelineGrid.Cell B) :
    (Sum.inr () : FullAtom Z hQ requested B) ∉ support rr p q := by
  rintro ⟨_,_,h⟩
  exact Sum.noConfusion h

/-- The tag of a routed atom is its elementary left endpoint. -/
def timeTag (p : FullAtom Z hQ requested B) : ℝ :=
  match p with
  | .inl (.inl w) => cellLeft w.2
  | .inl (.inr i) => cellLeft i.2
  | .inr _ => 0

theorem timeTag_route (rr : Route Z hQ requested c) (i : ActiveCell B) :
    timeTag (Sum.inl (rr.atom i)) = cellLeft i := by cases rr <;> rfl

theorem support_time (rr : Route Z hQ requested c) (p q : TimelineGrid.Cell B) :
    ∀ a ∈ support rr p q, timeTag a ∈ Ico (TimelineGrid.time B p) (TimelineGrid.time B q) := by
  rintro a ⟨i,hi,rfl⟩
  rw [timeTag_route]
  exact TimelineGrid.mem_cells_time.mp hi

def ownedClocks (p : FullAtom Z hQ requested B) : Finset Clock :=
  match p with
  | .inl (.inl w) => Finset.univ.image (atlasLabels Z hQ w)
  | .inl (.inr i) => {laneClock i}
  | .inr _ => ∅

def region (p : FullAtom Z hQ requested B) : Set (Clock × ℝ) :=
  match p with
  | .inl (.inl w) => {z | z.1 ∈ ownedClocks p ∧ z.2 ∈ Ioc (cellLeft w.2) (cellRight w.2)}
  | .inl (.inr i) => {z | z.1 ∈ ownedClocks p ∧ z.2 ∈ Ioc (cellLeft i.2) (cellRight i.2)}
  | .inr _ => ∅

theorem route_owns (rr : Route Z hQ requested c) (i : ActiveCell B) :
    c ∈ ownedClocks (.inl (rr.atom i)) := by
  cases rr with
  | internal j a h =>
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,h⟩
  | external _ =>
    exact Finset.mem_singleton_self _

theorem support_clock (rr : Route Z hQ requested c) (p q : TimelineGrid.Cell B) :
    ∀ a ∈ support rr p q, c ∈ ownedClocks a := by
  rintro _ ⟨i,_,rfl⟩
  exact route_owns rr i

theorem route_region (rr : Route Z hQ requested c) (i : ActiveCell B) {x : ℝ}
    (hx : x ∈ Ioc (cellLeft i) (cellRight i)) :
    (c,x) ∈ region (.inl (rr.atom i)) := by
  have ho := route_owns rr i
  cases rr <;> exact ⟨ho,hx⟩

theorem support_has_region (rr : Route Z hQ requested c) (p q : TimelineGrid.Cell B)
    (a : FullAtom Z hQ requested B) (ha : a ∈ support rr p q) :
    ∃ t, (c,t) ∈ region a ∧ t ∈ Ioc (TimelineGrid.time B p) (TimelineGrid.time B q) := by
  obtain ⟨i,hi,rfl⟩ := ha
  have he : cellRight i ∈ Ioc (cellLeft i) (cellRight i) := ⟨cellLeft_lt_right i,le_rfl⟩
  exact ⟨cellRight i,route_region rr i he,
    ((TimelineGrid.mem_cells_time.mp hi).1.trans_lt he.1),ClockPacketRead.cell_end_le hi⟩

/-- A finite conjunction of occupied or clear queries, with each query
carrying its own window and routed clock. -/
structure Query (Z : ℕ) {Q : Finset ℕ} (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j)
    (requested : Finset Clock) (B : Finset ℝ) where
  clock : Clock
  requested_mem : clock ∈ requested
  start : TimelineGrid.Cell B
  stop : TimelineGrid.Cell B
  want : Bool

def Query.read (q : Query Z hQ requested B)
    (x : Fresh.World (FullOutput (Z := Z) (hQ := hQ) (requested := requested) (B := B))) : Bool :=
  decide (hasOn (route Z hQ requested q.clock q.requested_mem) q.start q.stop x = q.want)

def Query.scope (q : Query Z hQ requested B) : Set (FullAtom Z hQ requested B) :=
  support (route Z hQ requested q.clock q.requested_mem) q.start q.stop

theorem Query.read_reads (q : Query Z hQ requested B) :
    Fresh.Reads q.scope q.read := by
  intro x y he
  unfold Query.read
  rw [hasOn_reads _ _ _ x y he]

def Query.realizes (q : Query Z hQ requested B) (ω : Sample) : Prop :=
  ((∃ k, mark q.clock k ω ∈
    Ioc (TimelineGrid.time B q.start) (TimelineGrid.time B q.stop)) ↔ q.want = true)

theorem Query.read_actual (q : Query Z hQ requested B) (r : ℝ≥0) (hB : ∀ a ∈ B, 0 ≤ a) :
    ∀ᵐ ω ∂law r, q.read (fun i => extend (observe Z hQ requested B) i ω) = true ↔ q.realizes ω := by
  filter_upwards [hasOn_actual (route Z hQ requested q.clock q.requested_mem) r hB] with ω hω
  have he := hω q.start q.stop
  simp only [Query.read, Query.realizes, decide_eq_true_eq, ← he]
  cases q.want <;>
    cases hasOn (route Z hQ requested q.clock q.requested_mem) q.start q.stop
      (fun i => extend (observe Z hQ requested B) i ω) <;> simp

end
end PS.ClockAtlasGateRead
