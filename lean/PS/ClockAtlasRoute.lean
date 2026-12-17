import PS.ClockCanonicalAtlas

/-! Route a requested physical clock to its unique coordinate. Internal
bits are read from their reservoir's packet, never from a second copy of
that clock. -/
namespace PS.ClockAtlasRoute
open Set Finset MeasureTheory ProbabilityTheory
open ClockSpace ClockCanonicalAtlas ClockPacketAtlas ClockConcreteReservoir ClockActualReservoir
open scoped Classical NNReal ENNReal
noncomputable section

variable {Z : ℕ} {Q : Finset ℕ} {hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j}
variable {requested : Finset Clock} {B : Finset ℝ}

inductive Route (Z : ℕ) {Q : Finset ℕ} (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j)
    (requested : Finset Clock) (c : Clock) where
  | internal (j : {j : ℕ // j ∈ Q}) (a : HarrisWindow.Label (Reservoir j.val))
      (h : clockLabels (embed Z j.val (hQ _ j.property)) a = c) : Route Z hQ requested c
  | external (h : c ∈ externalClocks Z hQ requested) : Route Z hQ requested c

def route (Z : ℕ) {Q : Finset ℕ} (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j)
    (requested : Finset Clock) (c : Clock) (hc : c ∈ requested) : Route Z hQ requested c :=
  if h : c ∈ reservoirClocks Z hQ then
    let hex := (reservoirClock_mem_iff Z hQ c).mp h
    .internal hex.choose hex.choose_spec.choose hex.choose_spec.choose_spec
  else .external (Finset.mem_sdiff.mpr ⟨hc,h⟩)

def Route.atom {c : Clock} (rr : Route Z hQ requested c) (i : ActiveCell B) :
    Atom Z hQ requested B :=
  match rr with
  | .internal j _ _ => .inl (j,i)
  | .external h => .inr (⟨c,h⟩,i)

def Route.bit {c : Clock} (rr : Route Z hQ requested c) (i : ActiveCell B)
    (x : Fresh.World (Output (Z := Z) (hQ := hQ) (requested := requested) (B := B))) : Bool :=
  match rr with
  | .internal j a _ => decide (a ∈ (x (.inl (j,i))).1)
  | .external h => x (.inr (⟨c,h⟩,i))

theorem Route.bit_reads {c : Clock} (rr : Route Z hQ requested c) (i : ActiveCell B) :
    Fresh.Reads {rr.atom i} (rr.bit i) := by
  intro x y h
  cases rr with
  | internal j a _ =>
    have he := h (.inl (j,i)) rfl
    simp only [Route.bit,he]
  | external hc =>
    exact h (.inr (⟨c,hc⟩,i)) rfl

theorem Route.bit_exact {c : Clock} (rr : Route Z hQ requested c) (i : ActiveCell B)
    (r : ℝ≥0) (hB : ∀ a ∈ B, 0 ≤ a) :
    ∀ᵐ ω ∂law r, rr.bit i (fun p => observe Z hQ requested B p ω) = true ↔
      ∃ k, mark c k ω ∈ Ioc (cellLeft i) (cellRight i) := by
  cases rr with
  | internal j a h =>
    filter_upwards [observe_owner_has Z hQ requested (j,i) r hB] with ω hw
    simpa only [Route.bit,decide_eq_true_eq,atlasLabels,Function.Embedding.coeFn_mk,h] using hw a
  | external hc =>
    exact observe_lane_has Z hQ requested (⟨c,hc⟩,i) r hB

theorem internal_unique {c : Clock}
    (j k : {j : ℕ // j ∈ Q})
    (a : HarrisWindow.Label (Reservoir j.val)) (b : HarrisWindow.Label (Reservoir k.val))
    (ha : clockLabels (embed Z j.val (hQ _ j.property)) a = c)
    (hb : clockLabels (embed Z k.val (hQ _ k.property)) b = c) :
    Route.internal (requested := requested) j a ha = Route.internal k b hb := by
  have hi : j = k := by
    apply Subtype.ext
    by_contra hn
    exact reservoir_clocks_disjoint Z (hQ _ j.property) (hQ _ k.property) hn a b
      (ha.trans hb.symm)
  subst k
  obtain rfl := (clockLabels_injective _) (ha.trans hb.symm)
  rfl

theorem route_selects_owner {c : Clock} (hc : c ∈ requested)
    (j : {j : ℕ // j ∈ Q}) (a : HarrisWindow.Label (Reservoir j.val))
    (ha : clockLabels (embed Z j.val (hQ _ j.property)) a = c) :
    route Z hQ requested c hc = .internal j a ha := by
  have hm : c ∈ reservoirClocks Z hQ := ha ▸ reservoirClock_mem Z hQ j a
  unfold route
  rw [dif_pos hm]
  exact internal_unique _ _ _ _ _ _

theorem route_selects_external {c : Clock} (hc : c ∈ requested)
    (he : c ∉ reservoirClocks Z hQ) :
    route Z hQ requested c hc = .external (Finset.mem_sdiff.mpr ⟨hc,he⟩) := by
  unfold route
  rw [dif_neg he]

theorem route_owner_atom {c : Clock} (hc : c ∈ requested)
    (j : {j : ℕ // j ∈ Q}) (a : HarrisWindow.Label (Reservoir j.val))
    (ha : clockLabels (embed Z j.val (hQ _ j.property)) a = c) (i : ActiveCell B) :
    (route Z hQ requested c hc).atom i = .inl (j,i) := by
  rw [route_selects_owner hc j a ha]
  rfl

theorem route_external_atom {c : Clock} (hc : c ∈ requested)
    (he : c ∉ reservoirClocks Z hQ) (i : ActiveCell B) :
    (route Z hQ requested c hc).atom i = .inr (⟨c,Finset.mem_sdiff.mpr ⟨hc,he⟩⟩,i) := by
  rw [route_selects_external hc he]
  rfl

end
end PS.ClockAtlasRoute
