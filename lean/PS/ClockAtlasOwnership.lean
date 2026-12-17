import PS.ClockAtlasScope
import PS.ClockAtlasRoute

namespace PS.ClockAtlasOwnership
open Set Finset ClockSpace ClockPacketAtlas ClockAtlasRoute
open ClockCanonicalAtlas ClockAtlasScope ClockFreshSupport ClockFreshSupports
open ExpanderThreshold ClockConcreteReservoir ClockActualReservoir
open scoped Classical
noncomputable section

variable {Z : ℕ} {Q : Finset ℕ} {hQ : ∀ l ∈ Q, start ≤ l}
variable {K : Finset Clock} {G : Finset ℝ}

def atomSupport (p : Atom Z hQ K G) : Set (Clock × ℝ) :=
  match p with
  | .inl w => {q | (∃ x, atlasLabels Z hQ w x = q.1) ∧ q.2 ∈ Ioc (cellLeft w.2) (cellRight w.2)}
  | .inr i => {q | q.1 = i.1.val ∧ q.2 ∈ Ioc (cellLeft i.2) (cellRight i.2)}

abbrev lowAtoms (l : ℕ) : Set (Atom Z hQ K G) := lowCoords Z l atomSupport

theorem route_owns {c : Clock} (rr : Route Z hQ K c) (s : ActiveCell G) :
    ∀ t ∈ Ioc (cellLeft s) (cellRight s), (c,t) ∈ atomSupport (rr.atom s) := by
  intro t ht
  cases rr with
  | internal j a h => exact ⟨⟨a,h⟩,ht⟩
  | external => exact ⟨rfl,ht⟩

theorem route_in_low {c : Clock} {l : ℕ} (rr : Route Z hQ K c) (s : ActiveCell G)
    (h : ∀ t ∈ Ioc (cellLeft s) (cellRight s), (c,t) ∈ low Z l) :
    rr.atom s ∈ lowAtoms l :=
  in_low_of_owned (cellLeft_lt_right s) (route_owns rr s) h

theorem owner_outside_low (w : ReservoirAtom Q G) :
    (.inl w : Atom Z hQ K G) ∉ lowAtoms w.1.val := by
  apply atom_high_of_reservoir (hQ _ w.1.property)
  rintro p ⟨⟨x,hx⟩,_⟩
  exact ⟨x,hx.symm⟩

theorem older_owner_in_low {l : ℕ} (w : ReservoirAtom Q G) (h : w.1.val < l) :
    (.inl w : Atom Z hQ K G) ∈ lowAtoms l := by
  let x : HarrisWindow.Label (Reservoir w.1.val) := Sum.inl (entry _ (hQ _ w.1.property))
  let c := atlasLabels Z hQ w x
  exact ⟨(c,cellRight w.2),⟨⟨x,rfl⟩,cellLeft_lt_right w.2,le_rfl⟩,
    Or.inr (Or.inr ⟨w.1.val,h,hQ _ w.1.property,Or.inr ⟨x,rfl⟩⟩)⟩

theorem current_lane_outside_low {l : ℕ} (hl : start ≤ l) (a : ℕ) (rev : Bool)
    (v : ClockConcreteLane.Chan l) (rr : Route Z hQ K (ClockArrowSupport.laneClock Z l rev v))
    (s : ActiveCell G)
    (h : Ioc (cellLeft s) (cellRight s) ⊆ ClockArrowSupport.laneWindow a l hl rev v) :
    rr.atom s ∉ lowAtoms l := by
  cases rr with
  | internal k x hx =>
    have he : l = k.val := by
      by_contra hh
      exact lane_clock_ne_reservoir_of_level_ne Z hl (hQ _ k.property) hh rev v x hx.symm
    change (.inl (k,s) : Atom Z hQ K G) ∉ lowAtoms l
    rw [he]
    exact owner_outside_low (w := (k,s))
  | external he =>
    apply atom_high_of_lane hl a rev v
    rintro p ⟨hc,ht⟩
    exact ⟨hc,h ht⟩

end
end PS.ClockAtlasOwnership
