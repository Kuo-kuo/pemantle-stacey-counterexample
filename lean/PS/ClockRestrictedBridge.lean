import PS.ClockAdaptiveCuts
import PS.ClockPhysicalTable

/-! A bridge query runs only the finite designated lane tests and embedded
reservoir maps. It never exhaustively searches the ambient graph. -/
namespace PS.ClockRestrictedBridge
open Set MeasureTheory Filter
open ClockSpace ClockBridgePathSound ClockConcreteReservoir ClockConcreteCuts
open ClockAdaptiveCuts ClockBridgeSchedule ExpanderThreshold InfinitePath
open scoped NNReal Classical
noncomputable section

def Trial {Z j : ℕ} (hj : start ≤ j) (a b : ℕ) (s u o v t : ℝ)
    (ω : Sample) : Prop :=
  ω ∈ ClockConcreteLane.forwardGate Z j a hj ∧
  ω ∈ ClockBackwardLane.backwardGate Z j b hj ∧
  ¬ Disjoint
    (middle (Z := Z) hj s u o v t ω
      (forward (Z := Z) hj (laneExit j a) s ω (entrySet hj)))
    (backward (Z := Z) hj t (laneEntry j b) ω (entrySet hj))

theorem trial_sound {Z j : ℕ} (hj : start ≤ j) (a b : ℕ) {s u o v t : ℝ}
    (has : laneExit j a ≤ s) (hsu : s ≤ u) (huo : u ≤ o) (hov : o ≤ v)
    (hvt : v ≤ t) (htb : t ≤ laneEntry j b) :
    ∀ᵐ ω ∂law Certificates.positiveRate, leftClear Z j a ω → rightClear Z j b ω →
      Trial (Z := Z) hj a b s u o v t ω →
      ∃ k, Reach (Concrete.augmented Z) (M ω) 0 a 0 b k := by
  filter_upwards [actual_bridge_path (Z := Z) hj a b has hsu huo hov hvt htb] with ω he
  rintro hleft hright ⟨hl,hr,hm⟩
  exact he hl hr hleft hright (Finset.not_disjoint_iff.mp hm)

section Read
variable {Z j : ℕ} (hj : start ≤ j)
variable {I : Type} [Fintype I] {D : I → Type} [∀ i, Fintype (D i)]
variable {P : Fresh.Law D} {c : ℝ≥0} {p : ℝ} {S : Set I} {m : ℕ}
variable (T : Timeline.Table P (reservoirGraph Z j hj) c p S m)

theorem scan_success_trial (K : ClockBridgePathSound.Cuts (j := j) m)
    (ω : Sample) (x : Fresh.World D) (h : Agreement hj T K ω x)
    (hzero : Timeline.fail T (entry j hj) x = 0) :
    ∃ i l : Fin m, Trial (Z := Z) hj (K.a i) (K.b l)
      (K.s i) K.u K.o K.v (K.t l) ω := by
  obtain ⟨i,hi,l,hl,A,B,hA,hB,_,_,ht⟩ := failure_zero_witness m
    (Timeline.front T (entry j hj)) (Timeline.back T (entry j hj)) (Timeline.test T) x hzero
  let i' : Fin m := ⟨i,hi⟩
  let l' : Fin m := ⟨l,hl⟩
  obtain ⟨gA,eA⟩ := attempt_some _ _ _ _ hA
  obtain ⟨gB,eB⟩ := attempt_some _ _ _ _ hB
  change (T.X i').map (entrySet hj) x = A at eA
  change (T.Y l').map (entrySet hj) x = B at eB
  rw [h.leftIgnition i'] at eA
  rw [h.rightIgnition l'] at eB
  change Timeline.test T i' A l' B x = 0 at ht
  rw [test_eq_actual hj T K ω x h i' l', ← eA, ← eB] at ht
  exact ⟨i',l',h.leftGate i' gA,h.rightGate l' gB,fun hd => by simp [Dual.miss,hd] at ht⟩

theorem no_trial_failure (K : ClockBridgePathSound.Cuts (j := j) m)
    (ω : Sample) (x : Fresh.World D) (h : Agreement hj T K ω x)
    (hn : ¬ ∃ i l : Fin m, Trial (Z := Z) hj (K.a i) (K.b l)
      (K.s i) K.u K.o K.v (K.t l) ω) : Timeline.fail T (entry j hj) x = 1 :=
  (timeline_fail_binary hj T x).resolve_left (fun hz => hn (scan_success_trial hj T K ω x h hz))
end Read

def roster {Z j : ℕ} (hj : start ≤ j) {m : ℕ}
    (K : ClockBridgePathSound.Cuts (j := j) m) (ω : Sample) : Finset (ℕ × ℕ) :=
  (Finset.univ : Finset (Fin m × Fin m)).filter
    (fun q => Trial (Z := Z) hj (K.a q.1) (K.b q.2)
      (K.s q.1) K.u K.o K.v (K.t q.2) ω) |>.image (fun q => (K.a q.1,K.b q.2))

theorem roster_sound {Z j : ℕ} (hj : start ≤ j) {m : ℕ}
    (K : ClockBridgePathSound.Cuts (j := j) m) :
    ∀ᵐ ω ∂law Certificates.positiveRate,
      (∀ i, leftClear Z j (K.a i) ω) → (∀ l, rightClear Z j (K.b l) ω) →
      ∀ a b, (a,b) ∈ roster (Z := Z) hj K ω →
      ∃ k, Reach (Concrete.augmented Z) (M ω) 0 a 0 b k := by
  have hh := ae_all_iff.2 (fun i : Fin m => ae_all_iff.2 (fun l : Fin m =>
    trial_sound (Z := Z) hj (K.a i) (K.b l) (K.leftGateBefore i)
      (K.leftMiddle i) K.firstHalf K.secondHalf (K.rightMiddle l) (K.rightGateAfter l)))
  filter_upwards [hh] with ω hω
  intro hleft hright a b hab
  obtain ⟨⟨i,l⟩,hi,he⟩ := Finset.mem_image.mp hab
  cases he
  exact hω i l (hleft i) (hright l) (Finset.mem_filter.mp hi).2

theorem roster_mem_iff {Z j : ℕ} (hj : start ≤ j) {m : ℕ}
    (K : ClockBridgePathSound.Cuts (j := j) m) (ω : Sample) {a b : ℕ} :
    (a,b) ∈ roster (Z := Z) hj K ω ↔
      ∃ i l : Fin m, K.a i = a ∧ K.b l = b ∧ Trial (Z := Z) hj (K.a i) (K.b l)
        (K.s i) K.u K.o K.v (K.t l) ω := by
  classical
  simp only [roster, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists, Prod.mk.injEq]
  tauto


section Hierarchy
open Hierarchy Recurrence

def witnessCuts {j r : ℕ} (h3 : 3 ≤ j) {C : Children j}
    {a b : Fin (B (j+1))} {safe : Finset ℕ} (P : @PairWitness j r C a b safe) :
    ClockBridgePathSound.Cuts (j := j+1) (Timeline.count (j+1)) :=
  pathCuts h3 P.cuts (P.width h3) P.front P.back
    (fun i => (P.anchors_eq i).1) (fun i => (P.anchors_eq i).2)

def pairRoster (Z : ℕ) {j r : ℕ} (h3 : 3 ≤ j) (hj : start ≤ j+1)
    (C : Children j) (a b : Fin (B (j+1))) (ω : Sample) : Finset (ℕ × ℕ) :=
  match @select j r C a b (actualSafe Z j r ω) with
  | none => ∅
  | some W => roster (Z := Z) hj (witnessCuts h3 W) ω

def bridgeRoster (Z : ℕ) (j r : ℕ) (C : Children j) (ω : Sample) : Finset (ℕ × ℕ) :=
  if hj : 3 ≤ j ∧ start ≤ j+1 then
    ((Finset.univ : Finset (Fin (B (j+1)) × Fin (B (j+1)))).filter
      (fun q => q.1 < q.2)).biUnion
      (fun q => pairRoster Z (r := r) hj.1 hj.2 C q.1 q.2 ω)
  else ∅

theorem pairRoster_subset (Z : ℕ) {j r : ℕ} (h3 : 3 ≤ j) (hj : start ≤ j+1)
    (C : Children j) (a b : Fin (B (j+1))) (ω : Sample) {x y : ℕ}
    (hx : (x,y) ∈ pairRoster Z (r := r) h3 hj C a b ω) :
    x ∈ Packing.slice (anchors (C a)) ((anchors (C a)).card - trim j) (trim j) ∧
    y ∈ Packing.slice (anchors (C b)) 0 (trim j) := by
  unfold pairRoster at hx
  split at hx
  · simpa using hx
  · rename_i P hP
    obtain ⟨i,l,hi,hl,_⟩ := (roster_mem_iff (Z := Z) hj _ ω).mp hx
    change P.front i = x at hi
    change P.back l = y at hl
    exact ⟨hi ▸ (P.front_mem i).1,hl ▸ (P.back_mem l).1⟩

theorem bridgeRoster_link (Z : ℕ) {j r : ℕ} (h3 : 3 ≤ j) (hj : start ≤ j+1)
    (C : Children j) (ω : Sample) (i : Fin (goodChildren C).card)
    (hi : i.val+1 < (goodChildren C).card)
    (hn : (pairRoster Z (r := r) h3 hj C (rankChild C i) (rankChild C ⟨i.val+1,hi⟩) ω).Nonempty) :
    LinkAt C (bridgeRoster Z j r C ω) i.val := by
  obtain ⟨⟨x,y⟩,hxy⟩ := hn
  obtain ⟨hx,hy⟩ := pairRoster_subset Z h3 hj C _ _ ω hxy
  have hlt : rankChild C i < rankChild C ⟨i.val+1,hi⟩ := by
    unfold rankChild
    exact (Finset.orderEmbOfFin _ _).strictMono (Nat.lt_succ_self i.val)
  unfold LinkAt subRoster
  rw [dif_pos i.isLt,dif_pos hi]
  refine ⟨x,hx,y,hy,?_⟩
  unfold bridgeRoster
  rw [dif_pos (show 3 ≤ j ∧ start ≤ j+1 from ⟨h3,hj⟩)]
  exact Finset.mem_biUnion.mpr ⟨(rankChild C i,rankChild C ⟨i.val+1,hi⟩),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩,hxy⟩

theorem badLink_pair_empty (Z : ℕ) {j r : ℕ} (h3 : 3 ≤ j) (hj : start ≤ j+1)
    (C : Children j) (ω : Sample) {a : Fin (B (j+1))}
    (h : BadLink C (bridgeRoster Z j r C ω) a) :
    ∃ i : Fin (goodChildren C).card, rankChild C i = a ∧
      ∃ hi : i.val+1 < (goodChildren C).card,
        pairRoster Z (r := r) h3 hj C (rankChild C i) (rankChild C ⟨i.val+1,hi⟩) ω = ∅ := by
  obtain ⟨i,he,hi,hn⟩ := h
  exact ⟨i,he,hi,Finset.not_nonempty_iff_eq_empty.mp
    (fun hne => hn (bridgeRoster_link Z h3 hj C ω i hi hne))⟩

end Hierarchy

end
end PS.ClockRestrictedBridge
