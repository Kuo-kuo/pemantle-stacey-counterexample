import PS.ClockArrowSupport
import PS.ClockConcreteReservoir

/-! Cross-family support checks for the physical lane counts and reservoir
words. The only same-level alias requiring a time-band check is a
recovery at the common arm/reservoir entrance. -/
namespace PS.ClockFreshSupports
open Set Arms Concrete ConcreteBridgePaths ExpanderThreshold
open ClockArrowSupport ClockActualReservoir ClockConcreteReservoir ClockSpace
open scoped Classical
noncomputable section

theorem embed_trap (Z : ℕ) {k : ℕ} (hk : start ≤ k) (x : Reservoir k) :
    trap (originalPlan Z) k (embed Z k hk x) := by
  change trap (filledPlan Count.level start Z (prototypeTime Z) (chosenTraps Z (prototypeTime Z))) k _
  exact (trap_setInside _ _ _ _).mpr (trapLabel_mem _ _ _)

theorem embed_ne_rail (Z : ℕ) {k : ℕ} (hk : start ≤ k) (x : Reservoir k) (l : ℕ) :
    embed Z k hk x ≠ rail (originalPlan Z) l := by
  intro he
  have ht := embed_trap Z hk x
  have heq := block_unique (originalPlan Z) (trap_block _ ht)
    (he.symm ▸ rail_block (originalPlan Z) l : block (originalPlan Z) l (embed Z k hk x))
  subst l
  rw [he] at ht
  rcases ht with h|⟨h,_⟩
  · have hl := active_length Z hk
    unfold rail at h
    omega
  · exact (lt_irrefl _) h

theorem embed_ne_private_of_level_ne (Z : ℕ) {j k : ℕ} (hj : start ≤ j)
    (hk : start ≤ k) (hjk : j ≠ k) (i : ℕ) (x : Reservoir k) :
    privateArm Z j i ≠ embed Z k hk x := by
  intro he
  exact hjk (block_unique _ (private_block Z hj i)
    (he.symm ▸ trap_block _ (embed_trap Z hk x)))

theorem embed_private_eq_base (Z : ℕ) {j : ℕ} (hj : start ≤ j)
    (i : ℕ) (x : Reservoir j) (he : privateArm Z j i = embed Z j hj x) :
    privateArm Z j i = base (originalPlan Z) j := by
  have h := embed_trap Z hj x
  rw [← he] at h
  rcases h with h|⟨h,_⟩
  · exact h
  · exact (Nat.lt_asymm h (private_lt_rail Z hj i)).elim

theorem embed_ne_short_tip (Z : ℕ) {j k : ℕ} (hj : start ≤ j)
    (hk : start ≤ k) (x : Reservoir k) :
    shortRoute Z j (j+2) ≠ embed Z k hk x := by
  rw [short_private_aligned Z hj]
  by_cases he : j = k
  · subst k
    intro hx
    have h := embed_private_eq_base Z hj 0 x hx
    have hl := (start_specs hj).2.2.1
    simp only [privateArm,Nat.sub_zero] at h
    omega
  · exact embed_ne_private_of_level_ne Z hj hk he 0 x

theorem embed_ne_short_source (Z : ℕ) {j k : ℕ}
    (hk : start ≤ k) (i : Fin (j+2)) (x : Reservoir k) :
    shortRoute Z j i ≠ embed Z k hk x := by
  rcases short_safe_vertex (Z := Z) i.isLt with he|⟨l,_,he⟩
  · rw [he]
    exact (label_ne_hub Z k hk x).symm
  · rw [he]
    exact (embed_ne_rail Z hk x l).symm

/-- No shared short-route clock, including its tip recovery, is among
the reservoir word labels at any level. -/
theorem short_clock_ne_reservoir (Z : ℕ) {j k : ℕ} (hj : start ≤ j) (hk : start ≤ k)
    (a : Bool) (u : Unit ⊕ Fin (j+2)) (v : HarrisWindow.Label (Reservoir k)) :
    laneClock Z j a (.inl u) ≠ clockLabels (embed Z k hk) v := by
  rcases u with u|i <;> rcases v with x|⟨x,y⟩
  · cases u
    cases a <;> simp [laneClock,ClockBackwardLane.clock,ClockBackwardLane.reverseClock,
      ClockConcreteLane.clock,clockLabels,embed_ne_short_tip Z hj hk x]
  · cases u
    cases a <;> simp [laneClock,ClockBackwardLane.clock,ClockBackwardLane.reverseClock,
      ClockConcreteLane.clock,clockLabels]
  · cases a <;> simp [laneClock,ClockBackwardLane.clock,ClockBackwardLane.reverseClock,
      ClockConcreteLane.clock,clockLabels]
  · cases a <;> simp [laneClock,ClockBackwardLane.clock,ClockBackwardLane.reverseClock,
      ClockConcreteLane.clock,clockLabels,embed_ne_short_source Z hk i x,embed_ne_short_source Z hk i y]

/-- All low lane labels are foreign to a high reservoir word. This
requires no temporal condition on the two physical windows. -/
theorem lane_clock_ne_reservoir_of_level_ne (Z : ℕ) {j k : ℕ}
    (hj : start ≤ j) (hk : start ≤ k) (hjk : j ≠ k)
    (a : Bool) (u : ClockConcreteLane.Chan j) (v : HarrisWindow.Label (Reservoir k)) :
    laneClock Z j a u ≠ clockLabels (embed Z k hk) v := by
  rcases u with u|⟨i,c⟩
  · exact short_clock_ne_reservoir Z hj hk a u v
  · have h (n : ℕ) (x : Reservoir k) := embed_ne_private_of_level_ne Z hj hk hjk n x
    rcases v with x|⟨x,y⟩ <;> cases a <;> fin_cases c <;>
      simp [laneClock,ClockBackwardLane.clock,ClockBackwardLane.reverseClock,
        ClockConcreteLane.clock,clockLabels,h]

theorem reservoir_clock_ne_of_level_ne (Z : ℕ) {j k : ℕ}
    (hj : start ≤ j) (hk : start ≤ k) (hjk : j ≠ k)
    (u : HarrisWindow.Label (Reservoir j)) (v : HarrisWindow.Label (Reservoir k)) :
    clockLabels (embed Z j hj) u ≠ clockLabels (embed Z k hk) v := by
  have h (x : Reservoir j) (y : Reservoir k) : embed Z j hj x ≠ embed Z k hk y := by
    intro hxy
    exact hjk (block_unique _ (trap_block _ (embed_trap Z hj x))
      (hxy.symm ▸ trap_block _ (embed_trap Z hk y)))
  rcases u with x|⟨x,y⟩ <;> rcases v with v|⟨v,w⟩ <;> simp [clockLabels,h]

/-- The minimal mixed-observer cross-check: foreign levels cannot share
clock labels. At the same level the deterministic enclosing bands
may be used instead, including a band on either opposite side. -/
theorem lane_reservoir_same_clock_disjoint (Z m : ℕ) {j k : ℕ}
    (hj : start ≤ j) (hk : start ≤ k) (a : Bool)
    (u : ClockConcreteLane.Chan j) (v : HarrisWindow.Label (Reservoir k))
    (s t : ℝ)
    (h : j ≠ k ∨ t ≤ (if a then (m:ℝ)-span j else (m:ℝ)+Certificates.radius j) ∨
      (if a then (m:ℝ)-Certificates.radius j else (m:ℝ)+span j) ≤ s)
    (he : laneClock Z j a u = clockLabels (embed Z k hk) v) :
    Disjoint (laneWindow m j hj a u) (Ioc s t) := by
  rcases h with h|h|h
  · exact (lane_clock_ne_reservoir_of_level_ne Z hj hk h a u v he).elim
  · cases a <;> exact (ClockConcreteLane.separated h).symm.mono
      (lane_window_subset_span m hj _ u) le_rfl
  · cases a <;> exact (ClockConcreteLane.separated h).mono
      (lane_window_subset_span m hj _ u) le_rfl

theorem lane_clock_eq_reservoir_only_entrance (Z : ℕ) {j : ℕ} (hj : start ≤ j)
    (a : Bool) (u : ClockConcreteLane.Chan j) (v : HarrisWindow.Label (Reservoir j))
    (he : laneClock Z j a u = clockLabels (embed Z j hj) v) :
    laneClock Z j a u = .inl (base (originalPlan Z) j) := by
  rcases u with u|⟨i,c⟩
  · exact (short_clock_ne_reservoir Z hj hj a u v he).elim
  · have hbase (n : ℕ) (x : Reservoir j) (h : privateArm Z j n = embed Z j hj x) :=
      embed_private_eq_base Z hj n x h
    have hne := (private_adj Z hj i.isLt).ne
    have hn (x y : Reservoir j)
        (h₁ : privateArm Z j i = embed Z j hj x)
        (h₂ : privateArm Z j (i.val+1) = embed Z j hj y) : False :=
      hne ((hbase _ _ h₁).trans (hbase _ _ h₂).symm)
    rcases v with x|⟨x,y⟩ <;> cases a <;> fin_cases c <;>
      simp [laneClock,ClockBackwardLane.clock,ClockBackwardLane.reverseClock,
        ClockConcreteLane.clock,clockLabels] at he ⊢
    · exact hbase _ _ he
    · exact hbase _ _ he
    · exact hbase _ _ he
    · exact hbase _ _ he
    · exact hn _ _ he.1 he.2
    · exact hn _ _ he.2 he.1

end
end PS.ClockFreshSupports
