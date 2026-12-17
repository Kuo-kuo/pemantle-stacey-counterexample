import PS.ClockRestrictedBridge

/-! A deterministic finite transcript chooses the actual successor of a
specified good child. Neither gate flags nor reservoir maps can affect it. -/
namespace PS.ClockLinkRequest
open Set Finset MeasureTheory
open Recurrence Hierarchy ClockSpace ClockAdaptiveCuts ClockConcreteSafety ClockRestrictedBridge
open scoped Classical NNReal ENNReal
noncomputable section

structure Request {j : ℕ} (C : Children j) (a : Fin (B (j+1))) where
  i : Fin (goodChildren C).card
  left : rankChild C i = a
  existsRight : i.val+1 < (goodChildren C).card

def Request.b {j : ℕ} {C : Children j} {a : Fin (B (j+1))} (R : Request C a) :
    Fin (B (j+1)) := rankChild C ⟨R.i.val+1,R.existsRight⟩

theorem Request.left_lt {j : ℕ} {C : Children j} {a : Fin (B (j+1))} (R : Request C a) :
    a < R.b := by
  have h : rankChild C R.i < R.b :=
    (Finset.orderEmbOfFin (goodChildren C) rfl).strictMono (Nat.lt_succ_self R.i.val)
  exact lt_of_eq_of_lt R.left.symm h

theorem Request.good_left {j : ℕ} {C : Children j} {a : Fin (B (j+1))} (R : Request C a) :
    C a ≠ none := R.left ▸ rank_good C R.i

theorem Request.good_right {j : ℕ} {C : Children j} {a : Fin (B (j+1))} (R : Request C a) :
    C R.b ≠ none := rank_good C ⟨_,R.existsRight⟩

theorem request_unique {j : ℕ} {C : Children j} {a : Fin (B (j+1))}
    (R Q : Request C a) : R = Q := by
  have hi : R.i = Q.i :=
    (Finset.orderEmbOfFin (goodChildren C) rfl).injective (R.left.trans Q.left.symm)
  cases R
  cases Q
  cases hi
  rfl

def request {j : ℕ} (C : Children j) (a : Fin (B (j+1))) : Option (Request C a) :=
  if h : Nonempty (Request C a) then some (Classical.choice h) else none

theorem request_eq_some {j : ℕ} {C : Children j} {a : Fin (B (j+1))}
    (R : Request C a) : request C a = some R := by
  unfold request
  rw [dif_pos (show Nonempty (Request C a) from ⟨R⟩)]
  exact congrArg some (request_unique _ R)

def select {j r : ℕ} (C : Children j) (a : Fin (B (j+1))) (F : Finset ℕ) :
    Option (Σ R : Request C a, @PairWitness j r C a R.b F) :=
  (request C a).bind (fun R =>
    (@ClockAdaptiveCuts.select j r C a R.b F).map (fun W => ⟨R,W⟩))

theorem actual_bad_selection (Z : ℕ) {J j r : ℕ} (hJ : 14000 ≤ J) (hJj : J ≤ j)
    (h3 : 3 ≤ j) (hj : ExpanderThreshold.start ≤ j+1)
    (C : Children j) (ω : Sample) (a : Fin (B (j+1)))
    (hsub : ∀ b, anchors (C b) ⊆ interval j (childId j r b))
    (hsize : ∀ b, C b ≠ none → Union.floorCount J j ≤ (anchors (C b)).card)
    (hSafe : ∀ b, ω ∉ HierarchyUniform.hazard (childUnsafe Z) j r b)
    (hBad : BadLink C (bridgeRoster Z j r C ω) a) :
    ∃ R W, @select j r C a (actualSafe Z j r ω) = some ⟨R,W⟩ ∧
      roster (Z := Z) hj (witnessCuts h3 W) ω = ∅ := by
  obtain ⟨i,hle,hi,hn⟩ := badLink_pair_empty Z h3 hj C ω hBad
  let R : Request C a := ⟨i,hle,hi⟩
  have hnone : pairRoster Z (r := r) h3 hj C a R.b ω = ∅ := by
    change pairRoster Z (r := r) h3 hj C a (rankChild C ⟨i.val+1,hi⟩) ω = ∅
    rwa [← hle]
  obtain ⟨W,hW⟩ := select_actual_pair Z hJ hJj C ω hsub hsize
    R.left_lt R.good_left R.good_right (hSafe _) (hSafe _)
  exact ⟨R,W,by simp [select,request_eq_some R,hW],by simpa [pairRoster,hW] using hnone⟩

theorem scan_failure_of_empty {Z j : ℕ} (hj : ExpanderThreshold.start ≤ j)
    {I : Type} [Fintype I] {D : I → Type} [∀ i, Fintype (D i)]
    {P : Fresh.Law D} {c : ℝ≥0} {p : ℝ} {S : Set I} {m : ℕ}
    (T : Timeline.Table P (ClockConcreteReservoir.reservoirGraph Z j hj) c p S m)
    (K : ClockBridgePathSound.Cuts (j := j) m) (ω : Sample) (x : Fresh.World D)
    (h : ClockBridgePathSound.Agreement hj T K ω x)
    (he : roster (Z := Z) hj K ω = ∅) :
    Timeline.fail T (ClockConcreteReservoir.entry j hj) x = 1 := by
  apply no_trial_failure hj T K ω x h
  rintro ⟨i,l,hi⟩
  have hm := (roster_mem_iff (Z := Z) hj K ω (a := K.a i) (b := K.b l)).mpr
    ⟨i,l,rfl,rfl,hi⟩
  simp [he] at hm

end
end PS.ClockLinkRequest
