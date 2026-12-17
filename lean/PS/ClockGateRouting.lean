import PS.ClockPhysicalTable
import PS.ClockProductPacket

/-! A lane channel shares its physical recovery with the reservoir when
appropriate. Such a channel reads the corresponding packet's support bit,
rather than adding a second observation of the same physical clock marks. -/
namespace PS.ClockGateRouting
open Set Finset MeasureTheory ProbabilityTheory
open ClockSpace TimelineGrid ClockPacketRead Fresh
open scoped NNReal ENNReal Classical
noncomputable section

variable {I A L C : Type} {B : Finset ℝ} {D : I → Type}

def routedIndex (reservoir : Cell B → I) (lane : L → Cell B → I)
    (src : A ⊕ L) (i : Cell B) : I :=
  match src with
  | .inl _ => reservoir i
  | .inr l => lane l i

def routedBit [DecidableEq A] (reservoir : Cell B → I) (lane : L → Cell B → I)
    (support : ∀ i, D (reservoir i) → Finset A)
    (bit : ∀ l i, D (lane l i) → Bool)
    (src : A ⊕ L) (i : Cell B) (x : World D) : Bool :=
  match src with
  | .inl a => decide (a ∈ support i (x (reservoir i)))
  | .inr l => bit l i (x (lane l i))

def gateSupport (reservoir : Cell B → I) (lane : L → Cell B → I)
    (p q : C → Cell B) (src : C → A ⊕ L) : Set I :=
  {z | ∃ k i, i ∈ cells B (p k) (q k) ∧ routedIndex reservoir lane (src k) i = z}

def hasOn [DecidableEq A] (reservoir : Cell B → I) (lane : L → Cell B → I)
    (support : ∀ i, D (reservoir i) → Finset A) (bit : ∀ l i, D (lane l i) → Bool)
    (p q : Cell B) (src : A ⊕ L) (x : World D) : Bool :=
  decide (∃ i ∈ cells B p q, routedBit reservoir lane support bit src i x = true)

def readGate [DecidableEq A] (reservoir : Cell B → I) (lane : L → Cell B → I)
    (support : ∀ i, D (reservoir i) → Finset A) (bit : ∀ l i, D (lane l i) → Bool)
    (p q : C → Cell B) (src : C → A ⊕ L) (empty : C → Bool) (x : World D) : Bool :=
  decide (∀ k, (!(hasOn reservoir lane support bit (p k) (q k) (src k) x)) == empty k)

variable [DecidableEq A]

theorem routedBit_congr (reservoir : Cell B → I) (lane : L → Cell B → I)
    (support : ∀ i, D (reservoir i) → Finset A) (bit : ∀ l i, D (lane l i) → Bool)
    (src : A ⊕ L) (i : Cell B) (x y : World D)
    (h : x (routedIndex reservoir lane src i) = y (routedIndex reservoir lane src i)) :
    routedBit reservoir lane support bit src i x = routedBit reservoir lane support bit src i y := by
  cases src <;> simp only [routedIndex] at h <;> simp only [routedBit,h]

theorem readGate_reads (reservoir : Cell B → I) (lane : L → Cell B → I)
    (support : ∀ i, D (reservoir i) → Finset A) (bit : ∀ l i, D (lane l i) → Bool)
    (p q : C → Cell B) (src : C → A ⊕ L) (empty : C → Bool)
    {U : Set I} (hU : gateSupport reservoir lane p q src ⊆ U) :
    Reads U (readGate reservoir lane support bit p q src empty) := by
  intro x y he
  have h (k : C) :
      hasOn reservoir lane support bit (p k) (q k) (src k) x =
        hasOn reservoir lane support bit (p k) (q k) (src k) y := by
    apply Bool.eq_iff_iff.mpr
    simp only [hasOn, decide_eq_true_eq]
    constructor <;> rintro ⟨i,hi,hb⟩
    · exact ⟨i,hi,(routedBit_congr reservoir lane support bit _ i x y
        (he _ (hU ⟨k,i,hi,rfl⟩))) ▸ hb⟩
    · exact ⟨i,hi,(routedBit_congr reservoir lane support bit _ i x y
        (he _ (hU ⟨k,i,hi,rfl⟩))).symm ▸ hb⟩
  unfold readGate
  simp_rw [h]

omit [DecidableEq A] in
/-- The read mask separates from the ignition read. A reservoir bit uses
the reservoir coordinate itself; its time cell is excluded by endpoint
ordering. Non-reservoir bits have disjoint index ranges by construction. -/
theorem gateSupport_apart (reservoir : Cell B ↪ I) (lane : L → Cell B → I)
    (cross : ∀ l i j, lane l i ≠ reservoir j)
    (p q : C → Cell B) (src : C → A ⊕ L) (u v : Cell B)
    (hsep : (∀ k, time B (q k) ≤ time B u) ∨ (∀ k, time B v ≤ time B (p k))) :
    Disjoint (gateSupport reservoir lane p q src) (reservoir '' {i | i ∈ cells B u v}) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨k,i,hi,hz⟩ ⟨j,hj,hjz⟩
  have hh := hz.trans hjz.symm
  cases hsrc : src k with
  | inl a =>
    rw [hsrc] at hh
    have hij : i = j := reservoir.injective hh
    subst j
    exact Set.disjoint_left.mp
      (ClockPhysicalTable.gateCells_disjoint_ignition p q u v hsep) ⟨k,hi⟩ hj
  | inr l =>
    rw [hsrc] at hh
    exact cross l i j hh


/-- A union over elementary cells checks the original, potentially
overlapping coarse query. The bit for each cell comes from either the
persisted reservoir packet or its unique separately indexed lane clock. -/
theorem hasOn_actual {X : Sample → World D} {ω : Sample}
    (reservoir : Cell B → I) (lane : L → Cell B → I)
    (support : ∀ i, D (reservoir i) → Finset A) (bit : ∀ l i, D (lane l i) → Bool)
    (clock : A ⊕ L → Clock) (p q : Cell B) (src : A ⊕ L)
    (atom : ∀ i ∈ cells B p q,
      routedBit reservoir lane support bit src i (X ω) = true ↔
        ∃ k, mark (clock src) k ω ∈ Ioc (time B i) (atNat B (i.val+1))) :
    hasOn reservoir lane support bit p q src (X ω) = true ↔
      ∃ k, mark (clock src) k ω ∈ Ioc (time B p) (time B q) := by
  simp only [hasOn, decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,hit⟩
    obtain ⟨k,hk⟩ := (atom i hi).mp hit
    exact ⟨k,⟨(mem_cells_time.mp hi).1.trans_lt hk.1,hk.2.trans (cell_end_le hi)⟩⟩
  · rintro ⟨k,hk⟩
    obtain ⟨i,hi,_⟩ := covers_time_right hk.1 hk.2
    exact ⟨i,hi.1,(atom i hi.1).mpr ⟨k,hi.2⟩⟩

theorem readGate_actual [Fintype C] [DecidableEq C] {X : Sample → World D} {r : ℝ≥0}
    (reservoir : Cell B → I) (lane : L → Cell B → I)
    (support : ∀ i, D (reservoir i) → Finset A) (bit : ∀ l i, D (lane l i) → Bool)
    (p q : C → Cell B) (src : C → A ⊕ L) (empty : C → Bool)
    (clock : A ⊕ L → Clock)
    (atom : ∀ᵐ ω ∂law r, ∀ k i, i ∈ cells B (p k) (q k) →
      (routedBit reservoir lane support bit (src k) i (X ω) = true ↔
        ∃ h, mark (clock (src k)) h ω ∈ Ioc (time B i) (atNat B (i.val+1))))
    (N : ℕ) :
    ∀ᵐ ω ∂law r, readGate reservoir lane support bit p q src empty (X ω) = true ↔
      ∀ k, Certificates.bit (empty k)
        (ClockCountSum.soundCount (clock ∘ src) (time B ∘ p) (time B ∘ q) N k ω) = true := by
  filter_upwards [atom] with ω hω
  unfold readGate
  simp only [decide_eq_true_eq]
  have hb (k : C) : (!(hasOn reservoir lane support bit (p k) (q k) (src k) (X ω))) =
      decide (ClockCountSum.soundCount (clock ∘ src) (time B ∘ p) (time B ∘ q) N k ω = 0) := by
    have hh := hasOn_actual reservoir lane support bit clock (p k) (q k) (src k) (hω k)
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true', decide_eq_true_eq, ClockCountSum.soundCount_zero]
    simp only [Function.comp_apply]
    rw [← hh]
    exact Bool.eq_false_iff
  simp_rw [hb, Certificates.bit]


section RouteChoice
variable [Fintype A]

/-- Only clocks not already in the reservoir alphabet get separate bits. -/
def remaining (labels : A → Clock) (requested : Finset Clock) : Finset Clock :=
  requested.filter (fun c => c ∉ Set.range labels)

def chooseRoute (labels : A → Clock) (requested : Finset Clock) (c : Clock)
    (hc : c ∈ requested) : A ⊕ (remaining labels requested : Type) :=
  if h : c ∈ Set.range labels then Sum.inl (Classical.choose h)
  else Sum.inr ⟨c, Finset.mem_filter.mpr ⟨hc,h⟩⟩

omit [DecidableEq A] in
theorem chooseRoute_clock (labels : A → Clock) (requested : Finset Clock) (c : Clock)
    (hc : c ∈ requested) :
    (Sum.elim labels (fun z : (remaining labels requested : Type) => z.val))
      (chooseRoute labels requested c hc) = c := by
  unfold chooseRoute
  split_ifs with h
  · exact Classical.choose_spec h
  · rfl

omit [DecidableEq A] in
theorem remaining_injective (labels : A → Clock) (requested : Finset Clock) :
    Function.Injective (fun z : (remaining labels requested : Type) => z.val) :=
  Subtype.val_injective

omit [DecidableEq A] in
theorem remaining_away (labels : A → Clock) (requested : Finset Clock)
    (a : A) (z : (remaining labels requested : Type)) : labels a ≠ z.val :=
  fun h => (Finset.mem_filter.mp z.property).2 ⟨a,h⟩

end RouteChoice

section Mixed
open ClockProductPacket
variable [Fintype A] [Fintype L] {R : Cell B → Type}

def mixedStart (z : Cell B ⊕ (L × Cell B)) : ℝ := time B (z.elim id Prod.snd)
/-- A harmless last-cell extension keeps every coordinate a positive
window. No genuine gate or map queries that final cell. -/
def cellEnd (i : Cell B) : ℝ :=
  if i.val+1 < B.card then atNat B (i.val+1) else time B i + 1

def mixedEnd (z : Cell B ⊕ (L × Cell B)) : ℝ := cellEnd (z.elim id Prod.snd)

theorem cellEnd_eq {p q i : Cell B} (hi : i ∈ cells B p q) :
    cellEnd i = atNat B (i.val+1) := if_pos (succ_bounded hi)

theorem cellEnd_gt (i : Cell B) : time B i < cellEnd i := by
  unfold cellEnd
  split_ifs with h
  · rw [show atNat B (i.val+1) = time B ⟨i.val+1,h⟩ from atNat_cell B (⟨i.val+1,h⟩ : Cell B)]
    exact time_strict B (Nat.lt_succ_self _)
  · linarith

theorem cellEnd_le_of_lt {i j : Cell B} (h : i < j) : cellEnd i ≤ time B j := by
  have hc : i.val+1 < B.card := (Nat.succ_le_of_lt h).trans_lt j.isLt
  unfold cellEnd
  rw [if_pos hc, show atNat B (i.val+1) = time B ⟨i.val+1,hc⟩ from atNat_cell B (⟨i.val+1,hc⟩ : Cell B)]
  exact (time_strict B).monotone (Nat.succ_le_of_lt h)

theorem cells_disjoint {i j : Cell B} (h : i ≠ j) :
    Disjoint (Ioc (time B i) (cellEnd i)) (Ioc (time B j) (cellEnd j)) := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ClockConcreteLane.separated (cellEnd_le_of_lt h)
  · exact (ClockConcreteLane.separated (cellEnd_le_of_lt h)).symm


set_option maxHeartbeats 500000 in
theorem mixed_bit_actual (r : ℝ≥0) (labels : A → Clock) (hinj : Function.Injective labels)
    (lc : L → Clock) (a₀ : A) (hB : ∀ x ∈ B, 0 ≤ x)
    (obs : ∀ i, List A → R i) (support : ∀ i, R i → Finset A)
    (hobs : ∀ i w, support i (obs i w) = w.toFinset)
    (src : A ⊕ L) (i : Cell B) :
    ∀ᵐ ω ∂law r,
      routedBit (D := Mixed (L := L × Cell B) R) Sum.inl (fun l j => Sum.inr (l,j)) support
        (fun _ _ => id) src i
        (fun z => mixedObserve R (fun _ => labels) (lc ∘ Prod.fst) a₀ mixedStart mixedEnd obs z ω) = true ↔
      ∃ h, mark (src.elim labels lc) h ω ∈ Ioc (time B i) (cellEnd i) := by
  cases src with
  | inl a =>
    filter_upwards [packetHas_iff r labels hinj (s := time B i) (t := cellEnd i)
      (hB _ (time_mem B i))] with ω hw
    have he := mixed_reservoir_exact R (fun _ => labels) (lc ∘ Prod.fst) a₀ mixedStart mixedEnd obs i ω
    simp only [routedBit, he, hobs, mixedStart, mixedEnd, Sum.elim_inl, id_eq,
      decide_eq_true_eq, List.mem_toFinset]
    simpa only [packetHas,decide_eq_true_eq] using hw a
  | inr l =>
    exact mixed_lane_exact R r (fun _ => labels) (lc ∘ Prod.fst) a₀ mixedStart mixedEnd obs
      (l,i) (hB _ (time_mem B i))

/-- The split bit/word implementation matches the entire physical gate.
Alternative gates reuse the same coordinates even for intersecting windows. -/
theorem mixed_gate_actual [Fintype C] [DecidableEq C] (r : ℝ≥0)
    (labels : A → Clock) (hinj : Function.Injective labels)
    (lc : L → Clock) (a₀ : A) (hB : ∀ x ∈ B, 0 ≤ x)
    (obs : ∀ i, List A → R i) (support : ∀ i, R i → Finset A)
    (hobs : ∀ i w, support i (obs i w) = w.toFinset)
    (p q : C → Cell B) (src : C → A ⊕ L) (empty : C → Bool) (N : ℕ) :
    ∀ᵐ ω ∂law r, readGate (D := Mixed (L := L × Cell B) R) Sum.inl
        (fun l j => Sum.inr (l,j)) support (fun _ _ => id) p q src empty
        (fun z => mixedObserve R (fun _ => labels) (lc ∘ Prod.fst) a₀ mixedStart mixedEnd obs z ω) = true ↔
      ∀ k, Certificates.bit (empty k) (ClockCountSum.soundCount
        (Sum.elim labels lc ∘ src) (time B ∘ p) (time B ∘ q) N k ω) = true := by
  apply readGate_actual _ _ _ _ _ _ _ _ (Sum.elim labels lc) _ N
  have h := ae_all_iff.2 (fun k : C => ae_all_iff.2 (fun i : Cell B =>
    mixed_bit_actual r labels hinj lc a₀ hB obs support hobs (src k) i))
  exact h.mono fun _ hh k i hi => by simpa only [cellEnd_eq hi] using hh k i

variable [∀ z, Fintype (Mixed (L := L × Cell B) R z)]

/-- One atom per reservoir time cell and one bit per non-reservoir
clock/time cell. Aliasing reservoir labels are not allowed in the
separate-bit alphabet: such lane channels enter through the word instead. -/
def mixedExperiment (r : ℝ≥0)
    (labels : A → Clock) (hinj : Function.Injective labels)
    (lc : L → Clock) (hlc : Function.Injective lc)
    (haway : ∀ a l, labels a ≠ lc l) (a₀ : A) (hB : ∀ x ∈ B, 0 ≤ x)
    (obs : ∀ i, List A → R i) :
    ClockPhysicalSlot.Experiment (Mixed (L := L × Cell B) R) r := by
  letI (z : Cell B ⊕ (L × Cell B)) : MeasurableSpace (Mixed (L := L × Cell B) R z) := ⊤
  letI (z : Cell B ⊕ (L × Cell B)) : DiscreteMeasurableSpace (Mixed (L := L × Cell B) R z) :=
    ⟨fun _ => trivial⟩
  have hs (z : Cell B ⊕ (L × Cell B)) : 0 ≤ mixedStart z :=
    hB _ (time_mem B (z.elim id Prod.snd))
  have ht (z : Cell B ⊕ (L × Cell B)) : mixedStart z < mixedEnd z :=
    cellEnd_gt (z.elim id Prod.snd)
  refine ClockPhysicalTable.ofObservations
    (mixedObserve R (fun _ => labels) (lc ∘ Prod.fst) a₀ mixedStart mixedEnd obs)
    (mixed_null R r (fun _ => labels) (fun _ => hinj) _ a₀ mixedStart mixedEnd hs ht obs) ?_
  refine mixed_independent R r (fun _ => labels) (fun _ => hinj) _ a₀ mixedStart mixedEnd hs ht
    (fun i j h _ _ _ => cells_disjoint h) ?_ (fun _ i a h => (haway a i.1 h).elim) obs
  intro i j hn he
  have hfst : i.1 = j.1 := hlc he
  exact cells_disjoint (fun ht => hn (Prod.ext hfst ht))

end Mixed
end
end PS.ClockGateRouting
