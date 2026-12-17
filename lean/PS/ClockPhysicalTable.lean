import PS.ClockPhysicalSlot
import PS.ClockConcreteCuts
import PS.TimelineGrid
import PS.ClockReverseReservoir
import PS.ClockPacketGate
import PS.ClockBackwardLane

namespace PS.ClockPhysicalTable
open Set Finset MeasureTheory ProbabilityTheory
open ClockSpace ClockBridgeSchedule ClockActualReservoir ClockReverseReservoir Fresh
open scoped NNReal ENNReal Classical
noncomputable section

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
variable {D : I → Type} [∀ i, Fintype (D i)]

/-- Package any independently read finite coordinate family (for example
the mixed lane/multi-label physical observations) as one experiment. -/
def ofObservations {r : ℝ≥0} [∀ i, MeasurableSpace (D i)]
    [∀ i, MeasurableSingletonClass (D i)]
    (X : ∀ i, Sample → D i)
    (hX : ∀ i x, NullMeasurableSet (X i ⁻¹' {x}) (law r))
    (hi : iIndepFun X (law r)) : ClockPhysicalSlot.Experiment D r where
  P := ClockAdaptiveAdapter.nullObservationLaw X hX
  sample ω i := X i ω
  null_atom x := by
    have he : {ω | (fun i => X i ω) = x} = ⋂ i, X i ⁻¹' {x i} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
        funext_iff]
    rw [he]
    exact NullMeasurableSet.iInter fun i => hX i (x i)
  atom := ClockAdaptiveAdapter.null_observation_fiber X hX hi

structure Boundaries {m : ℕ} (B : Finset ℝ) (K : ClockBridgeSchedule.Cuts m) : Prop where
  front : ∀ i, frontEnd K i ∈ B
  back : ∀ i, backStart K i ∈ B
  first : K.center - K.buffer ∈ B
  center : K.center ∈ B
  last : K.center + K.buffer ∈ B

def leftRegion {m : ℕ} (K : ClockBridgeSchedule.Cuts m) (S : Set I)
    (τ : I → ℝ) (i : Fin m) : Set I :=
  {x | x ∉ S ∧ K.front i ≤ K.center + τ x ∧ K.center + τ x < frontEnd K i}

def rightRegion {m : ℕ} (K : ClockBridgeSchedule.Cuts m) (S : Set I)
    (τ : I → ℝ) (i : Fin m) : Set I :=
  {x | x ∉ S ∧ backStart K i ≤ K.center + τ x ∧ K.center + τ x < K.back i}

omit [Fintype I] in
theorem leftRegion_eq {m : ℕ} (K : ClockBridgeSchedule.Cuts m) (S : Set I)
    (τ : I → ℝ) (i : Fin m) :
    leftRegion K S τ i = Timeline.left S τ K.buffer (before K i) K.width := by
  ext x
  have h₁ := exact_left_region K i
  have h₂ := front_end_eq K i
  simp only [leftRegion, Timeline.left, Timeline.band, Set.mem_setOf_eq]
  constructor <;> rintro ⟨hs,hlo,hhi⟩ <;> exact ⟨hs,by linarith! only [h₁,h₂,hlo,hhi],by linarith! only [h₁,h₂,hlo,hhi]⟩

omit [Fintype I] in
theorem rightRegion_eq {m : ℕ} (K : ClockBridgeSchedule.Cuts m) (S : Set I)
    (τ : I → ℝ) (i : Fin m) :
    rightRegion K S τ i = Timeline.right S τ K.buffer (after K i) K.width := by
  ext x
  have h₁ := exact_right_region K i
  have h₂ := back_start_eq K i
  simp only [rightRegion, Timeline.right, Timeline.band, Set.mem_setOf_eq]
  constructor <;> rintro ⟨hs,hlo,hhi⟩ <;> exact ⟨hs,by linarith! only [h₁,h₂,hlo,hhi],by linarith! only [h₁,h₂,hlo,hhi]⟩

/-- The same physical grid supplies all middle pieces; indices outside the
finite scan reuse an actual slot and require no additional observations. -/
def table {m : ℕ} (hm : 0 < m) (K : ClockBridgeSchedule.Cuts m)
    {B : Finset ℝ} (bounds : Boundaries B K)
    {P : Law D} {G : SimpleGraph V} {c : ℝ≥0} {p : ℝ}
    (M : TimelineGrid.Reservoir P G c B)
    (hc : (c:ℝ) = Jump.capacity V Scale.lam) (hp : 0 < (c:ℝ))
    (S : Set I) (τ : I → ℝ)
    (hτ : ∀ i, τ (M.index i) = TimelineGrid.time B i - K.center)
    (hS : ∀ i, M.index i ∉ S)
    (X : ∀ i, Timeline.Slot P G c p (leftRegion K S τ i))
    (Y : ∀ i, Timeline.Slot P G c p (rightRegion K S τ i)) :
    Timeline.Table P G c p S m := by
  let t (i : ℕ) := before K (TimelineGrid.reuse hm i)
  let s (i : ℕ) := after K (TimelineGrid.reuse hm i)
  have horder {i k : ℕ} (h : i < k) (hk : k < m) :
      TimelineGrid.reuse hm i < TimelineGrid.reuse hm k := by
    change (TimelineGrid.reuse hm i).val < (TimelineGrid.reuse hm k).val
    rw [TimelineGrid.reuse_in_range hm (h.trans hk), TimelineGrid.reuse_in_range hm hk]
    exact h
  refine TimelineGrid.table M hc hp S τ K.center hτ hS K.buffer K.width K.width.property t s
    (fun _ _ h hk => before_order K (horder h hk))
    (fun _ _ h hk => after_order K (horder h hk)) ?_ ?_ ?_
  · intro i
    exact leftRegion_eq K S τ (TimelineGrid.reuse hm i) ▸ X (TimelineGrid.reuse hm i)
  · intro i
    exact rightRegion_eq K S τ (TimelineGrid.reuse hm i) ▸ Y (TimelineGrid.reuse hm i)
  · constructor
    · intro i
      have he := front_end_eq K (TimelineGrid.reuse hm i)
      rw [show K.center + (-↑K.buffer - ↑(t i)) = frontEnd K (TimelineGrid.reuse hm i) from by
        dsimp [t]; linarith]
      exact bounds.front _
    · simpa only [sub_eq_add_neg] using bounds.first
    · simpa only [add_zero] using bounds.center
    · exact bounds.last
    · intro i
      have he := back_start_eq K (TimelineGrid.reuse hm i)
      rw [show K.center + (↑K.buffer + ↑(s i)) = backStart K (TimelineGrid.reuse hm i) from by
        dsimp [s]; linarith]
      exact bounds.back _


/-- Any verified physical gate, forward or reverse, pairs with the matching
orientation of a physical ignition map on the same observation space. -/
def orientedSlot (E : ClockPhysicalSlot.Experiment D Certificates.positiveRate)
    (G : SimpleGraph V) (e : V ↪ ℕ) (rev : Bool) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t)
    (hlen : ⟨t-s,sub_nonneg.mpr hst.le⟩ = (8 * Fintype.card V : ℝ≥0))
    (hc : 0 < Jump.capacity V (Certificates.positiveRate:ℝ))
    {p : ℝ} (hp : 0 ≤ p) (gateEvent : Set Sample)
    (gate_mass : law Certificates.positiveRate gateEvent = ENNReal.ofReal p)
    {R mask : Set I} (g : World D → Bool) (T : MapAt D V)
    (hg : Reads mask g) (hT : ∀ A, Reads maskᶜ (T A))
    (hRg : Reads R g) (hRT : ∀ A, Reads R (T A))
    (gate_actual : ∀ᵐ ω ∂law Certificates.positiveRate, g (E.sample ω) = true ↔ ω ∈ gateEvent)
    (map_actual : ∀ A, ∀ᵐ ω ∂law Certificates.positiveRate,
      T A (E.sample ω) = orientedMap rev G e s t ω A) :
    Timeline.Slot E.P G (capacityNN e Certificates.positiveRate) p R where
  gate := g
  map := T
  mask := mask
  early := hg
  late := hT
  localGate := hRg
  localMap := hRT
  prob := by
    have hEq : {ω | g (E.sample ω) = true} =ᵐ[law Certificates.positiveRate] gateEvent :=
      gate_actual.mono fun _ h => propext h
    have hh := ClockPhysicalSlot.mass_flag E.P E.sample E.null_atom E.atom g true
    rw [measure_congr hEq, gate_mass] at hh
    exact ((ENNReal.ofReal_eq_ofReal_iff hp (ClockPhysicalSlot.avg_flag_nonneg E.P g true)).mp hh).symm
  law A Z := by
    have hEq : {ω | T A (E.sample ω) = Z} =ᵐ[law Certificates.positiveRate]
      {ω | orientedMap rev G e s t ω A = Z} := (map_actual A).mono
        fun _ h => congrArg (fun y => y = Z) h
    have hm : law Certificates.positiveRate {ω | orientedMap rev G e s t ω A = Z} =
        ENNReal.ofReal (Middle.window G Certificates.positiveRate
          (capacityNN e Certificates.positiveRate) ⟨t-s,sub_nonneg.mpr hst.le⟩ (Dual.point Z) A) := by
      cases rev
      · exact actual_evaluated_mass G e _ hc hs hst A Z
      · exact reverse_evaluated_mass G e _ hc hs hst A Z
    have hh := ClockPhysicalSlot.mass_flag E.P E.sample E.null_atom E.atom (T A) Z
    rw [measure_congr hEq, hm, hlen] at hh
    have hcap := capacityNN_real e Certificates.positiveRate
    exact ((ENNReal.ofReal_eq_ofReal_iff
      ((Middle.window_unit Certificates.positiveRate.coe_nonneg (hcap.symm ▸ hc)
        hcap.ge (Dual.point_unit Z) _ A).1)
      (ClockPhysicalSlot.avg_flag_nonneg E.P (T A) Z)).mp hh).symm


theorem table_fits {j : ℕ} (hm : 0 < Timeline.count j)
    (K : ClockBridgeSchedule.Cuts (Timeline.count j))
    {B : Finset ℝ} (bounds : Boundaries B K)
    {P : Law D} {G : SimpleGraph V} {c : ℝ≥0}
    (M : TimelineGrid.Reservoir P G c B)
    (hc : (c:ℝ) = Jump.capacity V Scale.lam) (hp : 0 < (c:ℝ))
    (S : Set I) (τ : I → ℝ)
    (hτ : ∀ i, τ (M.index i) = TimelineGrid.time B i - K.center)
    (hS : ∀ i, M.index i ∉ S)
    (X : ∀ i, Timeline.Slot P G c (Trials.lane (Count.shortcut j) (Count.level j))
      (leftRegion K S τ i))
    (Y : ∀ i, Timeline.Slot P G c (Trials.lane (Count.shortcut j) (Count.level j))
      (rightRegion K S τ i))
    (hlen : ∀ i, (before K i:ℝ) ≤ Recurrence.L j ∧ (after K i:ℝ) ≤ Recurrence.L j)
    (hu : (K.buffer:ℝ) = Real.exp (Count.level j)) :
    Timeline.fits (table hm K bounds M hc hp S τ hτ hS X Y) :=
  ⟨fun i _ => (hlen (TimelineGrid.reuse hm i)).1,
   fun i _ => (hlen (TimelineGrid.reuse hm i)).2, hu⟩


omit [Fintype I] in
/-- Cells from an actual subwindow have the required chronological support
in any containing slot. The lower-level coordinates remain excluded. -/
theorem cells_local {B : Finset ℝ} {p q i : TimelineGrid.Cell B}
    (hi : i ∈ TimelineGrid.cells B p q) {S : Set I} {τ : I → ℝ} {a b o : ℝ}
    (e : TimelineGrid.Cell B → I) (he : e i ∉ S)
    (hτ : τ (e i) = TimelineGrid.time B i - o)
    (ha : o+a ≤ TimelineGrid.time B p) (hb : TimelineGrid.time B q ≤ o+b) :
    e i ∈ Timeline.band S τ a b := by
  obtain ⟨hl,hr⟩ := TimelineGrid.mem_cells_time.mp hi
  exact ⟨he, by linarith, by linarith⟩

/-- The finite low-level observation chooses a table on the same experiment.
The clock-level implication need only hold almost surely, for example on
the no-tie set. No conditional-measure division is required. -/
theorem adaptive_failure_bound {α : Type} [Fintype α] {r : ℝ≥0}
    (E : ClockPhysicalSlot.Experiment D r) {j : ℕ} (hj : 1000000000000 ≤ j)
    {d : ℝ} {G : SimpleGraph V} {c : ℝ≥0} {S : Set I}
    (hm : Fintype.card V = Scale.mass (Count.level j))
    (hex : Jump.Expansion G d) (hd : Real.exp 1000 ≤ d)
    (hc : (c:ℝ) = Jump.capacity V Scale.lam)
    (v : V) {Y : World D → α} (hy : Reads S Y)
    (choose : α → Option (Timeline.At E.P G c S j))
    (fits : ∀ a T, choose a = some T → Timeline.fits T)
    (Bad : Set Sample)
    (sound : ∀ᵐ ω ∂law r, ω ∈ Bad →
      Timeline.outcome v (choose (Y (E.sample ω))) (E.sample ω) = 1) :
    law r Bad ≤ ENNReal.ofReal (Real.exp (-(Count.level j:ℝ)/5)) := by
  let Q := Bad ∩ {ω | Timeline.outcome v (choose (Y (E.sample ω))) (E.sample ω) = 1}
  have hEq : Bad =ᵐ[law r] Q :=
    sound.mono (fun _ h => propext ⟨fun hb => ⟨hb,h hb⟩, And.left⟩)
  rw [measure_congr hEq]
  exact Transfer.link_bound hj
    (.ofWindows hm hex hd hc v hy choose fits E.sample E.atom (fun _ h => h.2))


/-- Disjoint gate and map support sets, both inside a physical outer
slot, are enough to instantiate its mask and both localization fields. -/
def localizedOrientedSlot (E : ClockPhysicalSlot.Experiment D Certificates.positiveRate)
    (G : SimpleGraph V) (e : V ↪ ℕ) (rev : Bool) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t)
    (hlen : ⟨t-s,sub_nonneg.mpr hst.le⟩ = (8 * Fintype.card V : ℝ≥0))
    (hc : 0 < Jump.capacity V (Certificates.positiveRate:ℝ))
    {p : ℝ} (hp : 0 ≤ p) (gateEvent : Set Sample)
    (gate_mass : law Certificates.positiveRate gateEvent = ENNReal.ofReal p)
    {R U W : Set I} (hU : U ⊆ R) (hW : W ⊆ R) (hUW : Disjoint U W)
    (g : World D → Bool) (T : MapAt D V)
    (hg : Reads U g) (hT : ∀ A, Reads W (T A))
    (gate_actual : ∀ᵐ ω ∂law Certificates.positiveRate, g (E.sample ω) = true ↔ ω ∈ gateEvent)
    (map_actual : ∀ A, ∀ᵐ ω ∂law Certificates.positiveRate,
      T A (E.sample ω) = orientedMap rev G e s t ω A) :
    Timeline.Slot E.P G (capacityNN e Certificates.positiveRate) p R :=
  orientedSlot E G e rev hs hst hlen hc hp gateEvent gate_mass g T hg
    (fun A => Timeline.skip (hT A) hUW)
    (fun x y h => hg x y (fun i hi => h i (hU hi)))
    (fun A x y h => hT A x y (fun i hi => h i (hW hi))) gate_actual map_actual


section PacketGate
open ClockPacketGate TimelineGrid
variable {L C : Type} [Fintype L] [DecidableEq L] [Fintype C] [DecidableEq C]
variable {B : Finset ℝ}

def gateRead (idx : Cell B → I) (support : ∀ i, D (idx i) → Finset L)
    (p q : C → Cell B) (a : C → L) (empty : C → Bool) (x : World D) : Bool :=
  readGate support p q a empty (fun i => x (idx i))

omit [Fintype I] [DecidableEq C] [∀ i, Fintype (D i)] in
theorem gateRead_local (idx : Cell B → I) (support : ∀ i, D (idx i) → Finset L)
    (p q : C → Cell B) (a : C → L) (empty : C → Bool) {U : Set I}
    (hU : ∀ k i, i ∈ cells B (p k) (q k) → idx i ∈ U) :
    Reads U (gateRead idx support p q a empty) := by
  intro x y h
  apply gate_reads support p q a empty (R := idx ⁻¹' U) hU
  exact fun i hi => h (idx i) hi

/-- Pull a physical gate into a larger clock experiment by a cell
embedding; low-level readings need not use those packet coordinates. -/
theorem gateRead_actual (r : ℝ≥0) (E : ClockPhysicalSlot.Experiment D r)
    (labels : L → Clock) (hinj : Function.Injective labels)
    (hB : ∀ x ∈ B, 0 ≤ x)
    (idx : Cell B → I) (support : ∀ i, D (idx i) → Finset L)
    (hSupport : ∀ᵐ ω ∂law r, ∀ i, support i (E.sample ω (idx i)) = packetSupport labels B i ω)
    (p q : C → Cell B) (a : C → L) (empty : C → Bool)
    (clock : C → Clock) (lo up : C → ℝ) (N : ℕ)
    (ha : labels ∘ a = clock) (hlo : time B ∘ p = lo) (hup : time B ∘ q = up) :
    ∀ᵐ ω ∂law r, gateRead idx support p q a empty (E.sample ω) = true ↔
      ∀ k, Certificates.bit (empty k) (ClockCountSum.soundCount clock lo up N k ω) = true := by
  filter_upwards [hSupport, actual_gate r labels hinj B hB p q a empty N] with ω hω hgate
  rw [ha,hlo,hup] at hgate
  unfold gateRead
  have he : readGate support p q a empty (fun i => E.sample ω (idx i)) =
      readGate (fun _ => id) p q a empty (fun i => packetSupport labels B i ω) := by
    unfold readGate hasOn
    simp_rw [hω]
    rfl
  rw [he]
  exact hgate

omit [Fintype C] [DecidableEq C] in
theorem forward_gateRead_actual
    (E : ClockPhysicalSlot.Experiment D Certificates.positiveRate)
    (labels : L → Clock) (hinj : Function.Injective labels) (hB : ∀ x ∈ B, 0 ≤ x)
    (idx : Cell B → I) (support : ∀ i, D (idx i) → Finset L)
    (hSupport : ∀ᵐ ω ∂law Certificates.positiveRate, ∀ i,
      support i (E.sample ω (idx i)) = packetSupport labels B i ω)
    (Z j : ℕ) (start : ℝ) (w : ℝ≥0)
    (p q : ClockConcreteLane.Chan j → Cell B) (a : ClockConcreteLane.Chan j → L)
    (ha : labels ∘ a = ClockConcreteLane.clock Z j)
    (hlo : time B ∘ p = ClockConcreteLane.lower j start w)
    (hup : time B ∘ q = ClockConcreteLane.upper j start w) :
    ∀ᵐ ω ∂law Certificates.positiveRate,
      gateRead idx support p q a Certificates.laneEmpty (E.sample ω) = true ↔
        ω ∈ ClockConcreteLane.gate Z j start w :=
  gateRead_actual Certificates.positiveRate E labels hinj hB idx support hSupport p q a
    Certificates.laneEmpty _ _ _ (ClockConcreteLane.horizon j start w) ha hlo hup

omit [Fintype C] [DecidableEq C] in
theorem backward_gateRead_actual
    (E : ClockPhysicalSlot.Experiment D Certificates.positiveRate)
    (labels : L → Clock) (hinj : Function.Injective labels) (hB : ∀ x ∈ B, 0 ≤ x)
    (idx : Cell B → I) (support : ∀ i, D (idx i) → Finset L)
    (hSupport : ∀ᵐ ω ∂law Certificates.positiveRate, ∀ i,
      support i (E.sample ω (idx i)) = packetSupport labels B i ω)
    (Z j : ℕ) (start : ℝ) (w : ℝ≥0)
    (p q : ClockConcreteLane.Chan j → Cell B) (a : ClockConcreteLane.Chan j → L)
    (ha : labels ∘ a = ClockBackwardLane.clock Z j)
    (hlo : time B ∘ p = ClockBackwardLane.lower j start w)
    (hup : time B ∘ q = ClockBackwardLane.upper j start w) :
    ∀ᵐ ω ∂law Certificates.positiveRate,
      gateRead idx support p q a Certificates.laneEmpty (E.sample ω) = true ↔
        ω ∈ ClockBackwardLane.gate Z j start w :=
  gateRead_actual Certificates.positiveRate E labels hinj hB idx support hSupport p q a
    Certificates.laneEmpty _ _ _ (ClockBackwardLane.horizon j start w) ha hlo hup

/-- Exactly the cells consulted by a gate. -/
def gateCells (p q : C → Cell B) : Set (Cell B) :=
  {i | ∃ k, i ∈ cells B (p k) (q k)}

omit [Fintype I] [Fintype C] [DecidableEq C] in
/-- Physical gate and ignition support separate provided all gate
windows lie on the appropriate side of the ignition interval. -/
theorem gateCells_disjoint_ignition (p q : C → Cell B) (u v : Cell B)
    (h : (∀ k, time B (q k) ≤ time B u) ∨ (∀ k, time B v ≤ time B (p k))) :
    Disjoint (gateCells p q) {i | i ∈ cells B u v} := by
  apply Set.disjoint_left.mpr
  rintro i ⟨k,hk⟩ hi
  have hk' := mem_cells_time.mp hk
  have hi' := mem_cells_time.mp hi
  rcases h with h|h
  · exact (not_lt_of_ge (hi'.1.trans' (h k))) hk'.2
  · exact (not_lt_of_ge (hk'.1.trans' (h k))) hi'.2

omit [Fintype I] [Fintype C] [DecidableEq C] in
theorem embedded_gateCells_disjoint_ignition (idx : Cell B ↪ I)
    (p q : C → Cell B) (u v : Cell B)
    (h : (∀ k, time B (q k) ≤ time B u) ∨ (∀ k, time B v ≤ time B (p k))) :
    Disjoint (idx '' gateCells p q) (idx '' {i | i ∈ cells B u v}) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨i,hi,rfl⟩ ⟨k,hk,hki⟩
  have hki' := idx.injective hki
  exact Set.disjoint_left.mp (gateCells_disjoint_ignition p q u v h) hi (hki' ▸ hk)

/-- Single physical packet slot: clock-label and endpoint identities,
containment in the outer slot, and chronological separation imply all
gate reads and mask conditions. Only the reservoir read agreement remains
an input from the chronological packet composition. -/
def slotOfPacketGate (E : ClockPhysicalSlot.Experiment D Certificates.positiveRate)
    (labels : L → Clock) (hinj : Function.Injective labels) (hB : ∀ x ∈ B, 0 ≤ x)
    (idx : Cell B ↪ I) (support : ∀ i, D (idx i) → Finset L)
    (hSupport : ∀ᵐ ω ∂law Certificates.positiveRate, ∀ i,
      support i (E.sample ω (idx i)) = packetSupport labels B i ω)
    (p q : C → Cell B) (a : C → L) (empty : C → Bool)
    (clock : C → Clock) (lo up : C → ℝ) (N : ℕ)
    (ha : labels ∘ a = clock) (hlo : time B ∘ p = lo) (hup : time B ∘ q = up)
    {prob : ℝ} (hp : 0 ≤ prob)
    (gate_mass : law Certificates.positiveRate {ω | ∀ k, Certificates.bit (empty k)
      (ClockCountSum.soundCount clock lo up N k ω) = true} = ENNReal.ofReal prob)
    (G : SimpleGraph V) (e : V ↪ ℕ) (rev : Bool) (u v : Cell B)
    (hs : 0 ≤ time B u) (hst : time B u < time B v)
    (hlen : ⟨time B v-time B u,sub_nonneg.mpr hst.le⟩ = (8 * Fintype.card V : ℝ≥0))
    (hc : 0 < Jump.capacity V (Certificates.positiveRate:ℝ))
    (hsep : (∀ k, time B (q k) ≤ time B u) ∨ (∀ k, time B v ≤ time B (p k)))
    {R : Set I} (hU : idx '' gateCells p q ⊆ R)
    (hW : idx '' {i | i ∈ cells B u v} ⊆ R)
    (T : MapAt D V) (hT : ∀ A, Reads (idx '' {i | i ∈ cells B u v}) (T A))
    (map_actual : ∀ A, ∀ᵐ ω ∂law Certificates.positiveRate,
      T A (E.sample ω) = orientedMap rev G e (time B u) (time B v) ω A) :
    Timeline.Slot E.P G (capacityNN e Certificates.positiveRate) prob R :=
  localizedOrientedSlot E G e rev hs hst hlen hc hp _ gate_mass hU hW
    (embedded_gateCells_disjoint_ignition idx p q u v hsep)
    (gateRead idx support p q a empty) T
    (gateRead_local idx support p q a empty (fun k i hi => ⟨i,⟨k,hi⟩,rfl⟩)) hT
    (gateRead_actual _ E labels hinj hB idx support hSupport p q a empty clock lo up N ha hlo hup)
    map_actual

end PacketGate

end
end PS.ClockPhysicalTable
