import PS.ClockHierarchyGrid
import PS.ClockGateRouting
import PS.ClockActualGridPiece

/-! The common finite clock atlas supplies a physical high-level table.
Candidate schedules are realized by reading the same reservoir packets. -/
namespace PS.ClockHighTable
open Set Finset MeasureTheory ProbabilityTheory
open ClockSpace ClockAdaptiveCuts ClockActualGridPiece ClockActualReservoir
  ClockConcreteReservoir ClockBridgeSchedule ClockPhysicalTable Fresh TimelineGrid
open scoped NNReal ENNReal Classical
noncomputable section

variable {I : Type} [Fintype I] {D : I → Type} [∀ i, Fintype (D i)]
  [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSingletonClass (D i)]
variable {Z j : ℕ} (hj : ExpanderThreshold.start ≤ j) {B : Finset ℝ}

structure Atlas where
  X : ∀ i, Sample → D i
  null : ∀ i x, NullMeasurableSet (X i ⁻¹' {x}) (law baseRate)
  idx : Cell B ↪ I
  forward : ∀ i, D (idx i) → HarrisWindow.SharedMap (Reservoir j)
  backward : ∀ i, D (idx i) → HarrisWindow.SharedMap (Reservoir j)
  nonneg : ∀ x ∈ B, 0 ≤ x
  forward_actual : ∀ᵐ ω ∂law baseRate, ∀ i,
    forward i (X (idx i) ω) = cellMap Z j hj false i ω
  backward_actual : ∀ᵐ ω ∂law baseRate, ∀ i,
    backward i (X (idx i) ω) = cellMap Z j hj true i ω

variable {hj}
variable (M : Atlas (D := D) (B := B) (Z := Z) hj)

def Atlas.P := ClockAdaptiveAdapter.nullObservationLaw M.X M.null
def Atlas.world (ω : Sample) : World D := fun i => M.X i ω

def Atlas.reservoir :=
  reservoirOfPhysicalRead hj M.idx M.forward M.X M.null
    (fun i => M.nonneg _ (time_mem B i)) M.forward_actual

def Atlas.play (rev : Bool) (p q : Cell B) : MapAt D (Reservoir j) :=
  fun A x => HarrisWindow.readCells
    (if rev then (cells B p q).reverse else cells B p q) A
    (fun i => if rev then M.backward i (x (M.idx i)) else M.forward i (x (M.idx i)))

omit [Fintype I] [∀ i, Fintype (D i)] [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSingletonClass (D i)] in
theorem play_reads (rev : Bool) (p q : Cell B) (A : Finset (Reservoir j)) :
    Reads (M.idx '' {i | i ∈ cells B p q}) (M.play rev p q A) := by
  intro x y h
  unfold Atlas.play
  apply HarrisWindow.readCells_local (R := {i | i ∈ if rev then (cells B p q).reverse else cells B p q})
    (fun _ hi => hi) A
  intro i hi
  have hmem : i ∈ cells B p q := by
    cases rev <;> simpa only [Bool.false_eq_true, if_false, if_true, List.mem_reverse] using hi
  rw [h (M.idx i) ⟨i,hmem,rfl⟩]

omit [Fintype I] [∀ i, Fintype (D i)] [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSingletonClass (D i)] in
theorem play_actual :
    ∀ᵐ ω ∂law baseRate, ∀ (rev : Bool) (p q : Cell B), p ≤ q → ∀ A,
      M.play rev p q A (M.world ω) =
        chosenMap rev Z j hj (time B p) (time B q) ω A := by
  have hn (i : Cell B) : 0 ≤ time B i := M.nonneg _ (time_mem B i)
  filter_upwards [M.forward_actual, M.backward_actual, forward_play (B := B) Z j hj baseRate hn,
    backward_play (B := B) Z j hj baseRate hn] with ω hf hb hp hpb
  intro rev p q h A
  cases rev
  · simp only [Atlas.play, Atlas.world, Bool.false_eq_true, if_false, hf]
    exact hp p q h A
  · simp only [Atlas.play, Atlas.world, if_true, hb]
    exact hpb p q h A


abbrev cap (hj : ExpanderThreshold.start ≤ j) := capacityNN (embed Z j hj) baseRate
theorem cap_pos : 0 < (cap (Z := Z) hj : ℝ) := by
  unfold cap
  rw [capacityNN_real]
  exact reservoir_capacity_pos j hj baseRate

omit [Fintype I] [∀ i, Fintype (D i)] [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSingletonClass (D i)] in
theorem play_ranks_actual :
    ∀ᵐ ω ∂law baseRate, ∀ (rev : Bool) {s t : ℝ} (hs : s ∈ B) (ht : t ∈ B),
      s ≤ t → ∀ A, M.play rev (rank hs) (rank ht) A (M.world ω) = chosenMap rev Z j hj s t ω A := by
  filter_upwards [play_actual M] with ω hω
  intro rev s t hs ht hst A
  have h : rank hs ≤ rank ht := (time_strict B).le_iff_le.mp (by rwa [time_rank,time_rank])
  simpa only [time_rank] using hω rev (rank hs) (rank ht) h A

/-- A coarse ignition map is computed by packet composition; the only
external gate inputs are its actual clock event, certified mass, and
support (supplied by the routed gate adapter). -/
def physicalSlot (hInd : iIndepFun M.X (law baseRate))
    (rev : Bool) {l u : ℝ} (hl : l ∈ B) (hu : u ∈ B) (hlt : l < u)
    (hlen : ⟨u-l,sub_nonneg.mpr hlt.le⟩ = (8 * Fintype.card (Reservoir j) : ℝ≥0))
    {p : ℝ} (hp : 0 ≤ p) (gate : Set Sample) (hprob : law baseRate gate = ENNReal.ofReal p)
    {R U : Set I} (hU : U ⊆ R)
    (hW : M.idx '' {i | i ∈ cells B (rank hl) (rank hu)} ⊆ R)
    (hApart : Disjoint U (M.idx '' {i | i ∈ cells B (rank hl) (rank hu)}))
    (g : World D → Bool) (hg : Reads U g)
    (gate_actual : ∀ᵐ ω ∂law baseRate, g (M.world ω) = true ↔ ω ∈ gate) :
    Timeline.Slot M.P (reservoirGraph Z j hj) (cap (Z := Z) hj) p R :=
  localizedOrientedSlot (ClockPhysicalTable.ofObservations M.X M.null hInd)
    (reservoirGraph Z j hj) (embed Z j hj) rev (M.nonneg _ hl) hlt hlen
    (reservoir_capacity_pos j hj baseRate) hp gate hprob hU hW hApart g
    (M.play rev (rank hl) (rank hu)) hg (fun W => play_reads M rev (rank hl) (rank hu) W)
    gate_actual (fun W => (play_ranks_actual M).mono (fun _ h => h rev hl hu hlt.le W))

variable {k r : ℕ} {C : Hierarchy.Children k}
  {a b : Fin (Recurrence.B (k+1))} {safe : Finset ℕ}
  (P : @PairWitness k r C a b safe)

def pathCuts (h3 : 3 ≤ k) := ClockConcreteCuts.pathCuts h3 P.cuts (P.width h3)
  P.front P.back (fun i => (P.anchors_eq i).1) (fun i => (P.anchors_eq i).2)

def centered (idx : Cell B ↪ I) (o : ℝ) (z : I) : ℝ :=
  if h : ∃ i, idx i = z then time B (Classical.choose h) - o else 0

omit [Fintype I] in
theorem centered_idx (idx : Cell B ↪ I) (o : ℝ) (i : Cell B) :
    centered idx o (idx i) = time B i - o := by
  have h : ∃ t, idx t = idx i := ⟨i,rfl⟩
  unfold centered
  rw [dif_pos h, idx.injective (Classical.choose_spec h)]

omit [Fintype I] [∀ i, Fintype (D i)] [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSingletonClass (D i)] in
theorem physicalSlot_play_local (o l u : ℝ) {d f : ℝ} (hl : l ∈ B) (hu : u ∈ B)
    (hlo : d ≤ l) (hup : u ≤ f) (S : Set I) (τ : I → ℝ)
    (hτ : ∀ i, τ (M.idx i) = time B i - o) (hS : ∀ i, M.idx i ∉ S) :
    M.idx '' {i | i ∈ cells B (rank hl) (rank hu)} ⊆
      {z | z ∉ S ∧ d ≤ o + τ z ∧ o + τ z < f} := by
  rintro z ⟨i,hi,rfl⟩
  obtain ⟨h₁,h₂⟩ := mem_cells_time.mp hi
  rw [time_rank] at h₁ h₂
  simp only [Set.mem_setOf_eq, hτ]
  exact ⟨hS _,by linarith,by linarith⟩

abbrev LeftSlot {hk : ExpanderThreshold.start ≤ k+1}
    (A : Atlas (D := D) (B := B) (Z := Z) hk) (S : Set I) (τ : I → ℝ) (i : Fin (Timeline.count (k+1))) :=
  Timeline.Slot A.P (reservoirGraph Z (k+1) hk) (cap (Z := Z) hk)
    (Trials.lane (Count.shortcut (k+1)) (Count.level (k+1)))
    (leftRegion P.cuts S τ i)

abbrev RightSlot {hk : ExpanderThreshold.start ≤ k+1}
    (A : Atlas (D := D) (B := B) (Z := Z) hk) (S : Set I) (τ : I → ℝ) (i : Fin (Timeline.count (k+1))) :=
  Timeline.Slot A.P (reservoirGraph Z (k+1) hk) (cap (Z := Z) hk)
    (Trials.lane (Count.shortcut (k+1)) (Count.level (k+1)))
    (rightRegion P.cuts S τ i)

def table {hk : ExpanderThreshold.start ≤ k+1}
    (A : Atlas (D := D) (B := B) (Z := Z) hk)
    (hm : 0 < Timeline.count (k+1)) (bounds : ClockPhysicalTable.Boundaries B P.cuts)
    (S : Set I) (τ : I → ℝ) (hτ : ∀ i, τ (A.idx i) = time B i - P.cuts.center)
    (hS : ∀ i, A.idx i ∉ S)
    (X : ∀ i, LeftSlot P A S τ i) (Y : ∀ i, RightSlot P A S τ i) :
    Timeline.At A.P (reservoirGraph Z (k+1) hk) (cap (Z := Z) hk) S (k+1) :=
  ClockPhysicalTable.table hm P.cuts bounds A.reservoir (capacityNN_real _ _) (cap_pos (hj := hk)) S τ hτ hS X Y


theorem piece_actual (S : Set I) (hS : ∀ i, M.idx i ∉ S)
    (o l u : ℝ) (t : ℝ≥0) (hl : o+l ∈ B) (hu : o+u ∈ B) (ht : (t:ℝ) = u-l) :
    let T := bandPiece M.reservoir (capacityNN_real _ _) (cap_pos (hj := hj))
      S (centered M.idx o) o l u t hl hu ht (centered_idx M.idx o) hS
    ∀ᵐ ω ∂law baseRate, ∀ A, T.map A (M.world ω) = forwardMap Z j hj (o+l) (o+u) ω A :=
  physical_band_piece hj M.idx M.forward M.X M.null
    (fun i => M.nonneg _ (time_mem B i)) M.forward_actual S (centered M.idx o)
    o l u t hl hu ht (centered_idx M.idx o) hS

section Pair
variable {hk : ExpanderThreshold.start ≤ k+1}
    (A : Atlas (D := D) (B := B) (Z := Z) hk)
    (hm : 0 < Timeline.count (k+1)) (bounds : ClockPhysicalTable.Boundaries B P.cuts)
    (S : Set I) (τ : I → ℝ) (hτ : ∀ i, τ (A.idx i) = time B i - P.cuts.center)
    (hS : ∀ i, A.idx i ∉ S)
    (X : ∀ i, LeftSlot P A S τ i) (Y : ∀ i, RightSlot P A S τ i)

theorem fits : Timeline.fits (table P A hm bounds S τ hτ hS X Y) :=
  ClockPhysicalTable.table_fits hm P.cuts bounds A.reservoir (capacityNN_real _ _)
    (cap_pos (hj := hk)) S τ hτ hS X Y P.lengths P.buffer

theorem reuse_fin (i : Fin (Timeline.count (k+1))) :
    reuse hm i = i := Fin.ext (reuse_in_range hm i.isLt)

theorem table_middle (h3 : 3 ≤ k) :
    let T := table P A hm bounds S τ hτ hS X Y
    let K := pathCuts P h3
    ∀ᵐ ω ∂law baseRate,
      (∀ (i : Fin (Timeline.count (k+1))) U, (T.A i).map U (A.world ω) =
        forwardMap Z (k+1) hk (K.s i) K.u ω U) ∧
      (∀ U, T.B.map U (A.world ω) = forwardMap Z (k+1) hk K.u K.o ω U) ∧
      (∀ U, T.C.map U (A.world ω) = forwardMap Z (k+1) hk K.o K.v ω U) ∧
      (∀ (i : Fin (Timeline.count (k+1))) U, (T.E i).map U (A.world ω) =
        forwardMap Z (k+1) hk K.v (K.t i) ω U) := by
  dsimp only
  filter_upwards [play_ranks_actual A] with ω hω
  let K := pathCuts P h3
  refine ⟨?_,?_,?_,?_⟩
  · intro i U
    let l := reuse hm i
    have hA : P.cuts.center + (-(P.cuts.buffer:ℝ) - (before P.cuts l:ℝ)) = K.s i := by
      dsimp [K,pathCuts,ClockConcreteCuts.pathCuts]
      have he := front_end_eq P.cuts l
      rw [show l = i from reuse_fin hm i] at he
      have hl : before P.cuts l = before P.cuts i := congrArg (before P.cuts) (reuse_fin hm i)
      rw [hl]
      linarith
    have hB : P.cuts.center + (-(P.cuts.buffer:ℝ)) = K.u := by
      dsimp [K,pathCuts,ClockConcreteCuts.pathCuts]; ring
    have hla : P.cuts.center + (-↑P.cuts.buffer - ↑(before P.cuts l)) ∈ B :=
      hA.symm ▸ bounds.front i
    have hbu : P.cuts.center + -↑P.cuts.buffer ∈ B := hB.symm ▸ bounds.first
    have hh : P.cuts.center + (-↑P.cuts.buffer - ↑(before P.cuts l)) ≤
        P.cuts.center + -↑P.cuts.buffer := by rw [hA,hB]; exact K.leftMiddle i
    change A.play false (rank hla) (rank hbu) U (A.world ω) = _
    simpa only [hA,hB] using hω false hla hbu hh U
  · intro U
    have hl : P.cuts.center + -↑P.cuts.buffer ∈ B := by simpa [sub_eq_add_neg] using bounds.first
    have hu : P.cuts.center + 0 ∈ B := by simpa using bounds.center
    have hle : P.cuts.center + -↑P.cuts.buffer ≤ P.cuts.center + 0 := by
      linarith! [P.cuts.buffer.property]
    change A.play false (rank hl) (rank hu) U (A.world ω) = _
    simpa [K,pathCuts,ClockConcreteCuts.pathCuts,sub_eq_add_neg] using hω false hl hu hle U
  · intro U
    have hl : P.cuts.center + 0 ∈ B := by simpa using bounds.center
    have hle : P.cuts.center + 0 ≤ P.cuts.center + ↑P.cuts.buffer := by
      linarith! [P.cuts.buffer.property]
    change A.play false (rank hl) (rank bounds.last) U (A.world ω) = _
    simpa [K,pathCuts,ClockConcreteCuts.pathCuts] using hω false hl bounds.last hle U
  · intro i U
    let l := reuse hm i
    have hB : P.cuts.center + ((P.cuts.buffer:ℝ) + (after P.cuts l:ℝ)) = K.t i := by
      dsimp [K,pathCuts,ClockConcreteCuts.pathCuts]
      have he := back_start_eq P.cuts i
      rw [show l = i from reuse_fin hm i]
      linarith
    have hu : P.cuts.center + (↑P.cuts.buffer + ↑(after P.cuts l)) ∈ B := hB.symm ▸ bounds.back i
    have hle : P.cuts.center + ↑P.cuts.buffer ≤
        P.cuts.center + (↑P.cuts.buffer + ↑(after P.cuts l)) := by
      linarith! [(after P.cuts l).property]
    change A.play false (rank bounds.last) (rank hu) U (A.world ω) = _
    simpa only [hB] using hω false bounds.last hu hle U

omit [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSingletonClass (D i)] in
theorem slot_gate_cast {V : Type} [Fintype V] [DecidableEq V]
    {P₀ : Law D} {G : SimpleGraph V} {c : ℝ≥0} {p : ℝ} {U W : Set I}
    (h : U = W) (T : Timeline.Slot P₀ G c p U) :
    (h ▸ T : Timeline.Slot P₀ G c p W).gate = T.gate := by cases h; rfl

omit [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSingletonClass (D i)] in
theorem slot_map_cast {V : Type} [Fintype V] [DecidableEq V]
    {P₀ : Law D} {G : SimpleGraph V} {c : ℝ≥0} {p : ℝ} {U W : Set I}
    (h : U = W) (T : Timeline.Slot P₀ G c p U) :
    (h ▸ T : Timeline.Slot P₀ G c p W).map = T.map := by cases h; rfl

theorem table_agreement (h3 : 3 ≤ k)
    (slots : ∀ᵐ ω ∂law baseRate, ∀ i : Fin (Timeline.count (k+1)),
      ((X i).gate (A.world ω) = true → ω ∈ ClockConcreteLane.forwardGate Z (k+1) (P.front i) hk) ∧
      ((Y i).gate (A.world ω) = true → ω ∈ ClockBackwardLane.backwardGate Z (k+1) (P.back i) hk) ∧
      (∀ U, (X i).map U (A.world ω) =
        forwardMap Z (k+1) hk (ClockBridgePathSound.laneExit (k+1) (P.front i)) (frontEnd P.cuts i) ω U) ∧
      (∀ U, (Y i).map U (A.world ω) =
        backwardMap Z (k+1) hk (backStart P.cuts i) (ClockBridgePathSound.laneEntry (k+1) (P.back i)) ω U)) :
    ∀ᵐ ω ∂law baseRate,
      ClockBridgePathSound.Agreement hk (table P A hm bounds S τ hτ hS X Y) (pathCuts P h3) ω (A.world ω) := by
  filter_upwards [slots, table_middle P A hm bounds S τ hτ hS X Y h3] with ω hω hmid
  refine ⟨?_,?_,?_,?_,hmid.1,hmid.2.1,hmid.2.2.1,hmid.2.2.2⟩
  · intro i hi
    apply (hω i).1
    have he : (X (reuse hm i)).gate (A.world ω) = true := by
      simpa only [table, ClockPhysicalTable.table, TimelineGrid.table, slot_gate_cast] using hi
    rw [reuse_fin hm i] at he
    exact he
  · intro i hi
    apply (hω i).2.1
    have he : (Y (reuse hm i)).gate (A.world ω) = true := by
      simpa only [table, ClockPhysicalTable.table, TimelineGrid.table, slot_gate_cast] using hi
    rw [reuse_fin hm i] at he
    exact he
  · intro i
    have he : ∀ U, (X (reuse hm i)).map U (A.world ω) =
        forwardMap Z (k+1) hk (ClockBridgePathSound.laneExit (k+1) (P.front i)) (frontEnd P.cuts i) ω U := by
      rw [reuse_fin hm i]
      exact (hω i).2.2.1
    simpa only [table, ClockPhysicalTable.table, TimelineGrid.table, slot_map_cast] using
      he (ClockBridgePathSound.entrySet hk)
  · intro i
    have he : ∀ U, (Y (reuse hm i)).map U (A.world ω) =
        backwardMap Z (k+1) hk (backStart P.cuts i) (ClockBridgePathSound.laneEntry (k+1) (P.back i)) ω U := by
      rw [reuse_fin hm i]
      exact (hω i).2.2.2
    simpa only [table, ClockPhysicalTable.table, TimelineGrid.table, slot_map_cast] using
      he (ClockBridgePathSound.entrySet hk)

end Pair

section Realized
variable {hk : ExpanderThreshold.start ≤ k+1}
    (A : Atlas (D := D) (B := B) (Z := Z) hk)
    (S : Set I) (τ : I → ℝ) (hτ : ∀ i, τ (A.idx i) = time B i - P.cuts.center)
    (hS : ∀ i, A.idx i ∉ S)

structure GateReadout (R W : Set I) (event : Set Sample) where
  data : World D → Bool
  support : Set I
  localSupport : support ⊆ R
  apart : Disjoint support W
  reads : Reads support data
  actual : ∀ᵐ ω ∂law baseRate, data (A.world ω) = true ↔ ω ∈ event

/-- Build the only gate interface consumed by the realized table from
routed elementary atom soundness. No pre-proved gate probability or
independence of its constituent raw channel queries is required. -/
def routedGateReadout {Label Lane Chan : Type} [DecidableEq Label]
    [Fintype Chan] [DecidableEq Chan]
    (lane : Lane → Cell B → I) (cross : ∀ l i z, lane l i ≠ A.idx z)
    (support : ∀ i, D (A.idx i) → Finset Label) (bit : ∀ l i, D (lane l i) → Bool)
    (p q : Chan → Cell B) (source : Chan → Label ⊕ Lane) (empty : Chan → Bool)
    (clock : Label ⊕ Lane → Clock) (N : ℕ)
    (atom : ∀ᵐ ω ∂law baseRate, ∀ c i, i ∈ cells B (p c) (q c) →
      (ClockGateRouting.routedBit A.idx lane support bit (source c) i (A.world ω) = true ↔
        ∃ h, mark (clock (source c)) h ω ∈ Ioc (time B i) (atNat B (i.val+1))))
    {R : Set I} (hR : ClockGateRouting.gateSupport A.idx lane p q source ⊆ R)
    (u v : Cell B)
    (sep : (∀ c, time B (q c) ≤ time B u) ∨ (∀ c, time B v ≤ time B (p c)))
    (event : Set Sample)
    (event_eq : ∀ ω, (∀ c, Certificates.bit (empty c)
      (ClockCountSum.soundCount (clock ∘ source) (time B ∘ p) (time B ∘ q) N c ω) = true) ↔ ω ∈ event) :
    GateReadout A R (A.idx '' {z | z ∈ cells B u v}) event where
  data := ClockGateRouting.readGate A.idx lane support bit p q source empty
  support := ClockGateRouting.gateSupport A.idx lane p q source
  localSupport := hR
  apart := ClockGateRouting.gateSupport_apart A.idx lane cross p q source u v sep
  reads := ClockGateRouting.readGate_reads A.idx lane support bit p q source empty Set.Subset.rfl
  actual := (ClockGateRouting.readGate_actual A.idx lane support bit p q source empty clock atom N).mono
    (fun ω h => h.trans (event_eq ω))

def leftRealized (hInd : iIndepFun A.X (law baseRate))
    (h3 : 3 ≤ k) (i : Fin (Timeline.count (k+1)))
    (hl : ClockBridgePathSound.laneExit (k+1) (P.front i) ∈ B)
    (hu : frontEnd P.cuts i ∈ B)
    (gate : GateReadout A (leftRegion P.cuts S τ i)
      (A.idx '' {z | z ∈ cells B (rank hl) (rank hu)})
      (ClockConcreteLane.forwardGate Z (k+1) (P.front i) hk)) : LeftSlot P A S τ i := by
  have hlen₀ := (ClockConcreteCuts.ignition_lengths h3 P.cuts (P.width h3) P.front P.back
    (fun n => (P.anchors_eq n).1) (fun n => (P.anchors_eq n).2) i).1
  have hlen : frontEnd P.cuts i - ClockBridgePathSound.laneExit (k+1) (P.front i) =
      8 * (Fintype.card (Reservoir (k+1)):ℝ) := by
    simpa only [reservoir_card] using hlen₀
  have hpos : 0 < (Fintype.card (Reservoir (k+1)):ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨entry (k+1) hk⟩)
  have hlt : ClockBridgePathSound.laneExit (k+1) (P.front i) < frontEnd P.cuts i := by linarith
  have hbounds := Count.shortcut_bounds ((le_max_left _ _).trans hk) (Count.level_lower (k+1))
  exact physicalSlot A hInd false hl hu hlt (by apply NNReal.eq; simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hlen)
    (Trials.lane_valid ((Real.exp_pos _).le.trans hbounds.1) hbounds.2 _).1 _
    (ClockConcreteLane.forwardGate_mass Z hk (P.front i)) gate.localSupport
    (physicalSlot_play_local A _ _ _ hl hu
      (by unfold ClockBridgePathSound.laneExit; rw [(P.anchors_eq i).1];
          linarith [Certificates.radius_nonneg (k+1-1), Nat.cast_nonneg (α := ℝ) (10*Count.level (k+1))]) le_rfl S τ hτ hS)
    gate.apart gate.data gate.reads gate.actual

def rightRealized (hInd : iIndepFun A.X (law baseRate))
    (h3 : 3 ≤ k) (i : Fin (Timeline.count (k+1)))
    (hl : backStart P.cuts i ∈ B)
    (hu : ClockBridgePathSound.laneEntry (k+1) (P.back i) ∈ B)
    (gate : GateReadout A (rightRegion P.cuts S τ i)
      (A.idx '' {z | z ∈ cells B (rank hl) (rank hu)})
      (ClockBackwardLane.backwardGate Z (k+1) (P.back i) hk)) : RightSlot P A S τ i := by
  have hlen₀ := (ClockConcreteCuts.ignition_lengths h3 P.cuts (P.width h3) P.front P.back
    (fun n => (P.anchors_eq n).1) (fun n => (P.anchors_eq n).2) i).2
  have hlen : ClockBridgePathSound.laneEntry (k+1) (P.back i) - backStart P.cuts i =
      8 * (Fintype.card (Reservoir (k+1)):ℝ) := by
    simpa only [reservoir_card] using hlen₀
  have hpos : 0 < (Fintype.card (Reservoir (k+1)):ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨entry (k+1) hk⟩)
  have hlt : backStart P.cuts i < ClockBridgePathSound.laneEntry (k+1) (P.back i) := by linarith
  have hbounds := Count.shortcut_bounds ((le_max_left _ _).trans hk) (Count.level_lower (k+1))
  have hentry := A.nonneg _ hu
  unfold ClockBridgePathSound.laneEntry at hentry
  exact physicalSlot A hInd true hl hu hlt (by apply NNReal.eq; simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hlen)
    (Trials.lane_valid ((Real.exp_pos _).le.trans hbounds.1) hbounds.2 _).1 _
    (ClockBackwardLane.backwardGate_mass Z hk (P.back i) (by linarith)) gate.localSupport
    (physicalSlot_play_local A _ _ _ hl hu le_rfl
      (by unfold ClockBridgePathSound.laneEntry; rw [(P.anchors_eq i).2];
          linarith [Certificates.radius_nonneg (k+1-1), Nat.cast_nonneg (α := ℝ) (10*Count.level (k+1))]) S τ hτ hS)
    gate.apart gate.data gate.reads gate.actual

structure IgnitionEnds where
  left : ∀ i, ClockBridgePathSound.laneExit (k+1) (P.front i) ∈ B
  right : ∀ i, ClockBridgePathSound.laneEntry (k+1) (P.back i) ∈ B

variable (h3 : 3 ≤ k) (hInd : iIndepFun A.X (law baseRate))
    (bounds : ClockPhysicalTable.Boundaries B P.cuts) (ends : IgnitionEnds (B := B) P)
    (gL : ∀ i, GateReadout A (leftRegion P.cuts S τ i)
      (A.idx '' {z | z ∈ cells B (rank (ends.left i)) (rank (bounds.front i))})
      (ClockConcreteLane.forwardGate Z (k+1) (P.front i) hk))
    (gR : ∀ i, GateReadout A (rightRegion P.cuts S τ i)
      (A.idx '' {z | z ∈ cells B (rank (bounds.back i)) (rank (ends.right i))})
      (ClockBackwardLane.backwardGate Z (k+1) (P.back i) hk))

def realizedTable : Timeline.At A.P (reservoirGraph Z (k+1) hk) (cap (Z := Z) hk) S (k+1) :=
  table P A (Count.attempts_pos ((le_max_left _ _).trans hk)) bounds S τ hτ hS
    (fun i => leftRealized P A S τ hτ hS hInd h3 i (ends.left i) (bounds.front i) (gL i))
    (fun i => rightRealized P A S τ hτ hS hInd h3 i (bounds.back i) (ends.right i) (gR i))

theorem realizedTable_fits :
    Timeline.fits (realizedTable P A S τ hτ hS h3 hInd bounds ends gL gR) :=
  fits P A _ bounds S τ hτ hS _ _

theorem realizedTable_agreement :
    ∀ᵐ ω ∂law baseRate, ClockBridgePathSound.Agreement hk
      (realizedTable P A S τ hτ hS h3 hInd bounds ends gL gR) (pathCuts P h3) ω (A.world ω) := by
  apply table_agreement P A _ bounds S τ hτ hS _ _ h3
  have hL := ae_all_iff.2 (fun i => (gL i).actual)
  have hR := ae_all_iff.2 (fun i => (gR i).actual)
  filter_upwards [hL,hR,play_ranks_actual A] with ω hl hr hmap
  intro i
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [leftRealized, physicalSlot, localizedOrientedSlot, orientedSlot] using (hl i).mp
  · simpa only [rightRealized, physicalSlot, localizedOrientedSlot, orientedSlot] using (hr i).mp
  · intro W
    simpa only [leftRealized, physicalSlot, localizedOrientedSlot, orientedSlot] using
      hmap false (ends.left i) (bounds.front i) ((pathCuts P h3).leftGateBefore i) W
  · intro W
    simpa only [rightRealized, physicalSlot, localizedOrientedSlot, orientedSlot] using
      hmap true (bounds.back i) (ends.right i) ((pathCuts P h3).rightGateAfter i) W

end Realized


end
end PS.ClockHighTable
