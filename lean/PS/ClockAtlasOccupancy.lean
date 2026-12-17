import PS.ClockParentExperiment
import PS.ClockAtlasRoute
import PS.ClockAtlasScope
import PS.ClockOccupancyReads

/-! Transfer agreement of two atlas worlds to equality of occupancy
reads. Only the owner of each requested physical cell is accessed. -/
namespace PS.ClockAtlasOccupancy
open Set Finset TimelineGrid ClockPacketAtlas ClockSpace ClockOccupancyReads
open scoped Classical NNReal
noncomputable section

def occupied {G : Finset ℝ} (ω : Sample) (c : Clock) (i : Cell G) : Bool :=
  decide (∃ k, mark c k ω ∈ cellWindow G i)

theorem occupied_sound (G : Finset ℝ) : Sound (occupied (G := G)) :=
  fun _ _ _ => Iff.of_eq decide_eq_true_eq

structure Route {I : Type} (D : I → Type) (S : I → Set (Clock × ℝ))
    (K : Finset Clock) (G : Finset ℝ) where
  owner : {c : Clock // c ∈ K} → ActiveCell G → I
  read : ∀ c i, D (owner c i) → Bool
  covered : ∀ c i, ∀ x ∈ Ioc (cellLeft i) (cellRight i), (c.val,x) ∈ S (owner c i)

namespace Route

variable {I : Type} {D : I → Type} {S : I → Set (Clock × ℝ)} {K : Finset Clock}
variable {G : Finset ℝ} (R : Route D S K G)

def Realizes (X : (i : I) → D i) (ω : Sample) : Prop :=
  ∀ c i, R.read c i (X (R.owner c i)) = occupied ω c.val i.val

theorem owner_mem_low {Z level : ℕ} (c : {c : Clock // c ∈ K}) (i : ActiveCell G)
    (hL : ∀ x ∈ Ioc (cellLeft i) (cellRight i), (c.val,x) ∈ ClockFreshSupport.low Z level) :
    R.owner c i ∈ ClockAtlasScope.lowCoords Z level S :=
  ClockAtlasScope.in_low_of_owned (cellLeft_lt_right i) (R.covered c i) hL

theorem sameIn {Z level : ℕ} {X Y : (i : I) → D i} {ω ω' : Sample}
    (hx : R.Realizes X ω) (hy : R.Realizes Y ω')
    (he : ∀ i ∈ ClockAtlasScope.lowCoords Z level S, X i = Y i)
    {c : Clock} (hc : c ∈ K) {s t : ℝ}
    (hl : ∀ x ∈ Ioc s t, (c,x) ∈ ClockFreshSupport.low Z level) :
    SameIn (occupied (G := G)) ω ω' c s t := by
  intro i hi hs ht
  let u : {c : Clock // c ∈ K} := ⟨c,hc⟩
  let a : ActiveCell G := ⟨i,hi⟩
  have hO := R.owner_mem_low u a (fun x h => hl x ⟨hs.trans_lt h.1,h.2.trans ht⟩)
  exact (hx u a).symm.trans ((congrArg (R.read u a) (he _ hO)).trans (hy u a))

theorem bottom_accepted_agree {Z level : ℕ} {X Y : (i : I) → D i} {ω ω' : Sample}
    (hx : R.Realizes X ω) (hy : R.Realizes Y ω')
    (he : ∀ i ∈ ClockAtlasScope.lowCoords Z level S, X i = Y i)
    (a : ℝ) (δ : ℝ≥0)
    (hc : ∀ v : Certificates.StarChannel Z, ClockConcreteBase.clock Z v ∈ K)
    (grid : ∀ v : ClockConcreteBase.Slot Z,
      ClockConcreteBase.lower Z a δ v ∈ G ∧ ClockConcreteBase.upper Z a δ v ∈ G) :
    ClockBaseBlocks.accepted Z a δ ω = ClockBaseBlocks.accepted Z a δ ω' := by
  apply bottom_accepted_congr (occupied_sound _) Z a δ (fun v => (grid v).1) (fun v => (grid v).2)
  intro v
  exact R.sameIn hx hy he (hc v.2) (fun _ _ => Or.inr (Or.inl ⟨v.2,rfl⟩))

theorem safety_label_public (Z : ℕ) {j l : ℕ} (v : ClockConcreteSafety.Atom j l) :
    ClockFreshSupport.public Z (ClockConcreteSafety.label Z v) := by
  rcases ConcreteBridgePaths.short_safe_vertex (Z := Z) v.2.isLt with he|⟨k,_,he⟩
  · exact Or.inl (congrArg Sum.inl he)
  · exact Or.inr ⟨k,congrArg Sum.inl he⟩

theorem unsafeBit_agree {Z level : ℕ} {X Y : (i : I) → D i} {ω ω' : Sample}
    (hx : R.Realizes X ω) (hy : R.Realizes Y ω')
    (he : ∀ i ∈ ClockAtlasScope.lowCoords Z level S, X i = Y i)
    (j l a : ℕ) (hc : ∀ v : ClockConcreteSafety.Atom j l, ClockConcreteSafety.label Z v ∈ K)
    (grid : ∀ k : Fin l, ClockConcreteSafety.lower j a k ∈ G ∧ ClockConcreteSafety.upper j a k ∈ G) :
    ClockConcreteSafety.unsafeBit Z j l a ω = ClockConcreteSafety.unsafeBit Z j l a ω' := by
  apply unsafeBit_congr (occupied_sound _) Z j l a (fun k => (grid k).1) (fun k => (grid k).2)
  intro k v
  exact R.sameIn hx hy he (hc (k,v)) (fun _ _ => Or.inl (safety_label_public Z (k,v)))

theorem actualSafe_agree {Z level : ℕ} {X Y : (i : I) → D i} {ω ω' : Sample}
    (hx : R.Realizes X ω) (hy : R.Realizes Y ω')
    (he : ∀ i ∈ ClockAtlasScope.lowCoords Z level S, X i = Y i)
    (j r : ℕ)
    (hc : ∀ v : ClockConcreteSafety.Atom (j+1) (Recurrence.L (j+1)), ClockConcreteSafety.label Z v ∈ K)
    (grid : ∀ k : Fin (Recurrence.L (j+1)),
      ClockConcreteSafety.lower (j+1) (r*Recurrence.L (j+1)) k ∈ G ∧
      ClockConcreteSafety.upper (j+1) (r*Recurrence.L (j+1)) k ∈ G) :
    ClockAdaptiveCuts.actualSafe Z j r ω = ClockAdaptiveCuts.actualSafe Z j r ω' := by
  simp only [ClockPublicReads.actualSafe_fromBits, R.unsafeBit_agree hx hy he _ _ _ hc grid]

open ClockArrowSupport
open ClockConcreteLane (Chan laneWidth active_two)
open Certificates (radius)

theorem anchorGate_agree {Z level : ℕ} {X Y : (i : I) → D i} {ω ω' : Sample}
    (hx : R.Realizes X ω) (hy : R.Realizes Y ω')
    (he : ∀ i ∈ ClockAtlasScope.lowCoords Z level S, X i = Y i)
    (m : ℕ) {j : ℕ} (hj : ExpanderThreshold.start ≤ j) (hjl : j < level) (b : Bool)
    (hc : ∀ v : Chan j, laneClock Z j b v ∈ K)
    (grid : ∀ v : Chan j,
      let w := laneWidth j (active_two hj)
      if b then ClockBackwardLane.lower j ((m:ℝ)-radius j) w v ∈ G ∧
        ClockBackwardLane.upper j ((m:ℝ)-radius j) w v ∈ G
      else ClockConcreteLane.lower j ((m:ℝ)+radius j) w v ∈ G ∧
        ClockConcreteLane.upper j ((m:ℝ)+radius j) w v ∈ G) :
    ω ∈ ClockLaneLocal.anchorGate Z m j hj b ↔ ω' ∈ ClockLaneLocal.anchorGate Z m j hj b := by
  let w := laneWidth j (active_two hj)
  have hl (v : Chan j) (x : ℝ) (hx : x ∈ laneWindow m j hj b v) :
      (laneClock Z j b v,x) ∈ ClockFreshSupport.low Z level :=
    Or.inr (Or.inr ⟨j,hjl,hj,Or.inl ⟨m,b,v,rfl,hx⟩⟩)
  cases b
  · rw [ClockLaneLocal.anchorGate_forward]
    apply forward_gate_congr (occupied_sound _) Z j ((m:ℝ)+radius j) w
      (fun v => (grid v).1) (fun v => (grid v).2)
    exact fun v => R.sameIn hx hy he (hc v) (hl v)
  · rw [ClockLaneLocal.anchorGate_backward]
    apply backward_gate_congr (occupied_sound _) Z j ((m:ℝ)-radius j) w
      (fun v => (grid v).1) (fun v => (grid v).2)
    exact fun v => R.sameIn hx hy he (hc v) (hl v)

end Route
end
section Parent
open MeasureTheory ClockParentExperiment ClockCanonicalAtlas

noncomputable def parentAtomRead (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) {c : Clock}
    (p : ClockAtlasRoute.Route Z (hQ j) (requested Z j) c)
    (i : ActiveCell (ClockParentExperiment.G Z δ j r)) :
    D Z δ j r (physical (p.atom i)) → Bool :=
  match p with
  | .internal _ a _ => fun z => decide (a ∈ z.1)
  | .external _ => id

noncomputable def parentRoute (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) :
    Route (D Z δ j r) (support Z δ j r) (requested Z j) (ClockParentExperiment.G Z δ j r) where
  owner c i := physical ((ClockAtlasRoute.route Z (hQ j) (requested Z j) c.val c.property).atom i)
  read c i := parentAtomRead Z δ j r
    (ClockAtlasRoute.route Z (hQ j) (requested Z j) c.val c.property) i
  covered c i x hx := by
    generalize hp : ClockAtlasRoute.route Z (hQ j) (requested Z j) c.val c.property = p
    cases p with
    | internal k a h =>
      change (c.val,x) ∈ support Z δ j r (physical (.inl (k,i)))
      rw [← h]
      exact support_physical_owner (k,i) a hx
    | external h =>
      exact support_physical_lane (⟨c.val,h⟩,i) hx

theorem parentRoute_read (Z : ℕ) (δ : ℝ≥0) (j r : ℕ)
    (c : {c : Clock // c ∈ requested Z j}) (i : ActiveCell (ClockParentExperiment.G Z δ j r))
    (X : Fresh.World (D Z δ j r)) :
    let R := parentRoute Z δ j r
    R.read c i (X (R.owner c i)) =
      (ClockAtlasRoute.route Z (hQ j) (requested Z j) c.val c.property).bit i (rawWorld X) := by
  dsimp only [parentRoute]
  generalize ClockAtlasRoute.route Z (hQ j) (requested Z j) c.val c.property = p
  cases p <;> rfl

theorem parentRoute_realizes_ae (Z : ℕ) (δ : ℝ≥0) (j r : ℕ) (rate : ℝ≥0) :
    ∀ᵐ ω ∂law rate, (parentRoute Z δ j r).Realizes (sample Z δ j r ω) ω := by
  unfold Route.Realizes
  rw [ae_all_iff]
  intro c
  rw [ae_all_iff]
  intro i
  filter_upwards [(ClockAtlasRoute.route Z (hQ j) (requested Z j) c.val c.property).bit_exact i rate
    (fun _ => nonnegative Z δ j r)] with ω hw
  rw [parentRoute_read]
  have hs := occupied_sound (ClockParentExperiment.G Z δ j r) ω c.val i.val
  have h := hw.trans hs.symm
  match ha : (ClockAtlasRoute.route Z (hQ j) (requested Z j) c.val c.property).bit i
    (fun p => observe Z (hQ j) (requested Z j) (ClockParentExperiment.G Z δ j r) p ω),
    hb : occupied ω c.val i.val with
  | true,true => rfl
  | false,false => rfl
  | true,false => exact False.elim (by rw [ha,hb] at h; simp at h)
  | false,true => exact False.elim (by rw [ha,hb] at h; simp at h)

end Parent

end PS.ClockAtlasOccupancy
