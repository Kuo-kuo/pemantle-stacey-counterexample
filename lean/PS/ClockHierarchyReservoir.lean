import PS.ClockHierarchyGrid
import PS.ClockActualGridPiece

/-! Equality on a reservoir's actual fine-grid coordinates propagates to
coarser physical windows, in both time directions. All windows and groups
can share one conull event; the observer fields need not be independent
for this pointwise statement. -/
namespace PS.ClockHierarchyReservoir
open Finset MeasureTheory ClockSpace ClockHierarchyGrid TimelineGrid HarrisWindow
open ClockActualGridPiece ClockConcreteReservoir
open scoped Classical NNReal
noncomputable section

variable {G : Finset ℝ} {V : Type}

def play (rev : Bool) (is : List (Cell G)) (A : Finset V)
    (maps : Cell G → SharedMap V) : Finset V :=
  readCells (if rev then is.reverse else is) A maps

theorem play_congr (rev : Bool) (is : List (Cell G)) (A : Finset V)
    {f g : Cell G → SharedMap V} (h : ∀ i ∈ is, f i = g i) :
    play rev is A f = play rev is A g := by
  cases rev
  · exact readCells_local (R := {i | i ∈ is}) (fun _ hi => hi) A f g h
  · exact readCells_local (R := {i | i ∈ is}) (fun _ hi => List.mem_reverse.mp hi) A f g h

/-- Fine cells intersecting a query window are precisely those traversed
by the playback, provided endpoints are in the common refinement. -/
theorem queried_cell_nonterminal {s t : ℝ} {hs : s ∈ G} {ht : t ∈ G}
    {i : Cell G} (hi : i ∈ refineCells hs ht) :
    i.val+1 < G.card :=
  (Nat.succ_le_of_lt (show i.val < (rank ht).val from (mem_cells.mp hi).2)).trans_lt (rank ht).isLt

theorem queried_cell_subset {s t : ℝ} {hs : s ∈ G} {ht : t ∈ G}
    {i : Cell G} (hi : i ∈ refineCells hs ht) :
    Set.Ioc (time G i) (atNat G (i.val+1)) ⊆ Set.Ioc s t := by
  obtain ⟨hL,hR⟩ := refineCells_bounds hs ht hi
  exact fun _ hx => ⟨hL.trans_lt hx.1,hx.2.trans hR⟩

theorem queried_cell_iff_intersects {s t : ℝ} (hs : s ∈ G) (ht : t ∈ G)
    {i : Cell G} (hn : i.val+1 < G.card) :
    i ∈ refineCells hs ht ↔
    (Set.Ioc (time G i) (atNat G (i.val+1)) ∩ Set.Ioc s t).Nonempty := by
  constructor
  · intro hi
    have h : atNat G (i.val+1) ∈ Set.Ioc (time G i) (atNat G (i.val+1)) :=
      ⟨next_strict i hn,le_rfl⟩
    exact ⟨_,h,queried_cell_subset hi h⟩
  · rintro ⟨x,hx,hy⟩
    apply mem_cells_time.mpr
    rw [time_rank,time_rank]
    have h₁ : s ≤ time G i := by
      by_contra! h
      have hr : i < rank hs := (time_strict G).lt_iff_lt.mp (by simpa [time_rank] using h)
      have hr' : next i hn ≤ rank hs := hr
      have hle := (time_strict G).monotone hr'
      rw [next_time, time_rank] at hle
      exact (not_le_of_gt hy.1) (hx.2.trans hle)
    exact ⟨h₁,hx.1.trans_le hy.2⟩

section Physical
variable (Z j : ℕ) (hj : ExpanderThreshold.start ≤ j)

def actual (rev : Bool) (s t : ℝ) (ω : Sample) :
    SharedMap (Reservoir j) :=
  if rev then backwardMap Z j hj s t ω else forwardMap Z j hj s t ω

/-- All refinements with endpoints in this grid, both directions and all
initial sets are correct simultaneously on one outcome. -/
def Good (G : Finset ℝ) (ω : Sample) : Prop :=
  ∀ (rev : Bool) (p q : Cell G), p ≤ q → ∀ A,
    play rev (cells G p q) A (fun i => cellMap Z j hj rev i ω) =
      actual Z j hj rev (time G p) (time G q) ω A

theorem good_ae (rate : ℝ≥0) (hn : ∀ x ∈ G, 0 ≤ x) :
    ∀ᵐ ω ∂law rate, Good Z j hj G ω := by
  have htime (i : Cell G) := hn _ (time_mem _ i)
  filter_upwards [forward_play Z j hj rate htime,backward_play Z j hj rate htime]
    with ω f b
  intro rev p q hp A
  cases rev
  · exact f p q hp A
  · exact b p q hp A

theorem good_refine {ω : Sample} (hgood : Good Z j hj G ω)
    (rev : Bool) {s t : ℝ} (hs : s ∈ G) (ht : t ∈ G) (hst : s ≤ t)
    (A : Finset (Reservoir j)) :
    play rev (refineCells hs ht) A (fun i => cellMap Z j hj rev i ω) =
      actual Z j hj rev s t ω A := by
  have h : rank hs ≤ rank ht := (time_strict G).le_iff_le.mp
    (by simpa only [time_rank] using hst)
  simpa only [refineCells,time_rank] using hgood rev (rank hs) (rank ht) h A

theorem coarse_congr {ω ω' : Sample} (hω : Good Z j hj G ω) (hω' : Good Z j hj G ω')
    {s t : ℝ} (hs : s ∈ G) (ht : t ∈ G) (hst : s ≤ t)
    (heq : ∀ rev : Bool, ∀ i ∈ refineCells hs ht,
      cellMap Z j hj rev i ω = cellMap Z j hj rev i ω') :
    ∀ rev : Bool, actual Z j hj rev s t ω = actual Z j hj rev s t ω' := by
  intro rev
  funext A
  rw [← good_refine Z j hj hω rev hs ht hst A, ← good_refine Z j hj hω' rev hs ht hst A]
  exact play_congr rev _ A (heq rev)

theorem coarse_congr_intersects {ω ω' : Sample}
    (hω : Good Z j hj G ω) (hω' : Good Z j hj G ω')
    {s t : ℝ} (hs : s ∈ G) (ht : t ∈ G) (hst : s < t)
    (heq : ∀ (rev : Bool) (i : Cell G), i.val+1 < G.card →
      (Set.Ioc (time G i) (atNat G (i.val+1)) ∩ Set.Ioc s t).Nonempty →
      cellMap Z j hj rev i ω = cellMap Z j hj rev i ω') :
    ∀ rev : Bool, actual Z j hj rev s t ω = actual Z j hj rev s t ω' :=
  coarse_congr Z j hj hω hω' hs ht hst.le (fun rev i hi =>
    heq rev i (queried_cell_nonterminal hi)
      ((queried_cell_iff_intersects hs ht (queried_cell_nonterminal hi)).mp hi))

/-- The values extracted from any packet decoder may be used in place of
the actual elementary maps, provided the decoder has pointwise agreement
on the coordinates the given coarse query reads. -/
theorem packet_refine {ω : Sample} (hω : Good Z j hj G ω)
    (rev : Bool) {s t : ℝ} (hs : s ∈ G) (ht : t ∈ G) (hst : s ≤ t)
    (A : Finset (Reservoir j)) (maps : Cell G → SharedMap (Reservoir j))
    (heq : ∀ i ∈ refineCells hs ht, maps i = cellMap Z j hj rev i ω) :
    play rev (refineCells hs ht) A maps = actual Z j hj rev s t ω A :=
  (play_congr rev _ A heq).trans (good_refine Z j hj hω rev hs ht hst A)

end Physical

/-- One conull event for every reservoir group and both directions. With
a dependent `decode`, the coordinates can share arbitrary observations. -/
theorem groups_agree_ae {Γ : Type*} [Countable Γ]
    (Z : ℕ) (level : Γ → ℕ) (ha : ∀ g, ExpanderThreshold.start ≤ level g)
    (rate : ℝ≥0) (hn : ∀ x ∈ G, 0 ≤ x)
    (decode : ∀ g, Bool → Cell G → Sample → SharedMap (Reservoir (level g)))
    (hdecode : ∀ᵐ ω ∂law rate, ∀ (g : Γ) (rev : Bool) (i : Cell G),
      decode g rev i ω = cellMap Z (level g) (ha g) rev i ω) :
    ∀ᵐ ω ∂law rate, ∀ (g : Γ) (rev : Bool) (s t : ℝ)
      (hs : s ∈ G) (ht : t ∈ G), s ≤ t → ∀ A,
      play rev (refineCells hs ht) A (fun i => decode g rev i ω) =
        actual Z (level g) (ha g) rev s t ω A := by
  filter_upwards [ae_all_iff.mpr (fun g => good_ae Z (level g) (ha g) rate hn), hdecode] with ω hg hd
  intro g rev s t hs ht hst A
  exact packet_refine Z (level g) (ha g) (hg g) rev hs ht hst A _ (fun i _ => hd g rev i)

/-- The terminal rank is never traversed; it has no physical cell and
the decoder does not need a compatibility proof there. -/
theorem active_groups_agree_ae {Γ : Type*} [Countable Γ]
    (Z : ℕ) (level : Γ → ℕ) (ha : ∀ g, ExpanderThreshold.start ≤ level g)
    (rate : ℝ≥0) (hn : ∀ x ∈ G, 0 ≤ x)
    (decode : ∀ g, Bool → Cell G → Sample → SharedMap (Reservoir (level g)))
    (hdecode : ∀ᵐ ω ∂law rate, ∀ (g : Γ) (rev : Bool) (i : Cell G),
      i.val+1 < G.card → decode g rev i ω = cellMap Z (level g) (ha g) rev i ω) :
    ∀ᵐ ω ∂law rate, ∀ (g : Γ) (rev : Bool) (s t : ℝ)
      (hs : s ∈ G) (ht : t ∈ G), s ≤ t → ∀ A,
      play rev (refineCells hs ht) A (fun i => decode g rev i ω) =
        actual Z (level g) (ha g) rev s t ω A := by
  filter_upwards [ae_all_iff.mpr (fun g => good_ae Z (level g) (ha g) rate hn), hdecode] with ω hg hd
  intro g rev s t hs ht hst A
  exact packet_refine Z (level g) (ha g) (hg g) rev hs ht hst A _
    (fun i hi => hd g rev i (queried_cell_nonterminal hi))

theorem hierarchy_good_ae {Γ : Type*} [Countable Γ] (Z : ℕ)
    (level : Γ → ℕ) (hlevel : ∀ g, ExpanderThreshold.start ≤ level g)
    {bottom j r : ℕ} (h3 : 3 ≤ bottom) (ha : ExpanderThreshold.start ≤ bottom+1)
    (base safety : Finset ℝ) (rate : ℝ≥0) :
    ∀ᵐ ω ∂law rate, ∀ g : Γ, Good Z (level g) (hlevel g)
      (ClockHierarchyGrid.grid bottom j r h3 ha base safety) ω :=
  ae_all_iff.mpr fun g => good_ae Z (level g) (hlevel g) rate
    (fun _ ht => ClockHierarchyGrid.nonnegative h3 ha base safety ht)

end
end PS.ClockHierarchyReservoir
