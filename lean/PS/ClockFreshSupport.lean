import PS.ClockFreshSupports
import PS.ClockConcreteBase

/-! Bottom-star and public safety clocks never obstruct a high private
bridge test. In particular the first shortcut arrow uses the star hub
and the rail port, which is not a star leaf. -/
namespace PS.ClockFreshSupport
open Set Concrete Arms ExpanderThreshold ConcreteBridgePaths ClockSpace ClockArrowSupport
open ClockConcreteReservoir ClockActualReservoir Certificates
open scoped Classical
noncomputable section

theorem star_leaf_trap (Z : ℕ) (v : Fin Z) : trap (originalPlan Z) 0 (starLeaf Z v) :=
  trapLabel_mem (P₀ Z) 0 (starLeafIndex v)

theorem rail_ne_zero (Z k : ℕ) : rail (originalPlan Z) k ≠ 0 := by
  by_cases hk : k = 0
  · subst k
    exact (port_ne Z).symm
  · intro h
    have h1 := (rail_block (originalPlan Z) k).1
    have h2 := (base_strict (originalPlan Z)) (Nat.pos_of_ne_zero hk)
    rw [h] at h1
    change 0 < base (originalPlan Z) k at h2
    omega

theorem rail_ne_star_leaf (Z k : ℕ) (v : Fin Z) :
    rail (originalPlan Z) k ≠ starLeaf Z v := by
  intro he
  have hb := trap_block _ (star_leaf_trap Z v)
  have hk := block_unique (originalPlan Z) (rail_block (originalPlan Z) k) (he.symm ▸ hb)
  subst k
  rcases star_leaf_trap Z v with h|h
  · exact rail_ne_zero Z 0 (he.trans h)
  · omega

theorem private_ne_star_leaf (Z : ℕ) {j : ℕ} (hj : start ≤ j) (i : ℕ) (v : Fin Z) :
    privateArm Z j i ≠ starLeaf Z v := by
  intro he
  have hh := block_unique (originalPlan Z) (private_block Z hj i)
    (he.symm ▸ trap_block _ (star_leaf_trap Z v))
  have := start_pos
  omega

theorem embed_ne_star_leaf (Z : ℕ) {j : ℕ} (hj : start ≤ j) (i : Reservoir j) (v : Fin Z) :
    embed Z j hj i ≠ starLeaf Z v := by
  intro he
  have hb : block (originalPlan Z) j (embed Z j hj i) :=
    trap_block _ (ClockFreshSupports.embed_trap Z hj i)
  have hh := block_unique (originalPlan Z) hb (he.symm ▸ trap_block _ (star_leaf_trap Z v))
  have := start_pos
  omega

theorem embed_ne_rail (Z : ℕ) {j : ℕ} (hj : start ≤ j) (i : Reservoir j) (k : ℕ) :
    embed Z j hj i ≠ rail (originalPlan Z) k := by
  intro he
  have ht : trap (originalPlan Z) j (embed Z j hj i) :=
    ClockFreshSupports.embed_trap Z hj i
  have hk := block_unique (originalPlan Z) (trap_block _ ht)
    (he.symm ▸ rail_block (originalPlan Z) k)
  subst k
  rcases ht with h|h
  · have hl := active_length Z hj
    unfold rail at he
    omega
  · omega

theorem short_target_ne_zero (Z : ℕ) {j i : ℕ} (hj : start ≤ j) (hi : i < j+2) :
    shortRoute Z j (i+1) ≠ 0 := by
  by_cases h : i ≤ j
  · simp [shortRoute,h,rail_ne_zero]
  · rw [show i+1 = j+2 by omega,short_private_aligned Z hj]
    exact private_ne_hub Z hj 0

theorem short_target_ne_star_leaf (Z : ℕ) {j i : ℕ} (hj : start ≤ j)
    (hi : i < j+2) (v : Fin Z) : shortRoute Z j (i+1) ≠ starLeaf Z v := by
  by_cases h : i ≤ j
  · simp [shortRoute,h,rail_ne_star_leaf]
  · rw [show i+1 = j+2 by omega,short_private_aligned Z hj]
    exact private_ne_star_leaf Z hj 0 v

theorem lane_ne_star (Z : ℕ) {j : ℕ} (hj : start ≤ j) (b : Bool)
    (u : ClockConcreteLane.Chan j) (v : StarChannel Z) :
    laneClock Z j b u ≠ ClockConcreteBase.clock Z v := by
  rcases u with (u|i)|⟨i,u⟩ <;> rcases v with v|⟨v,c⟩
  · cases b <;> simp [laneClock,ClockBackwardLane.clock,ClockBackwardLane.reverseClock,
      ClockConcreteLane.clock,ClockConcreteBase.clock,short_private_aligned Z hj,
      private_ne_hub Z hj]
  · cases b <;> fin_cases c <;>
      simp [laneClock,ClockBackwardLane.clock,ClockBackwardLane.reverseClock,
        ClockConcreteLane.clock,ClockConcreteBase.clock,short_private_aligned Z hj,
        private_ne_star_leaf Z hj]
  · cases b <;> simp [laneClock,ClockBackwardLane.clock,ClockBackwardLane.reverseClock,
      ClockConcreteLane.clock,ClockConcreteBase.clock]
  · cases b <;> fin_cases c <;>
      simp [laneClock,ClockBackwardLane.clock,ClockBackwardLane.reverseClock,
        ClockConcreteLane.clock,ClockConcreteBase.clock,
        short_target_ne_zero Z hj i.isLt,short_target_ne_star_leaf Z hj i.isLt]
  · cases b <;> fin_cases u <;>
      simp [laneClock,ClockBackwardLane.clock,ClockBackwardLane.reverseClock,
        ClockConcreteLane.clock,ClockConcreteBase.clock,private_ne_hub Z hj]
  · cases b <;> fin_cases u <;> fin_cases c <;>
      simp [laneClock,ClockBackwardLane.clock,ClockBackwardLane.reverseClock,
        ClockConcreteLane.clock,ClockConcreteBase.clock,private_ne_hub Z hj,
        private_ne_star_leaf Z hj]

def public (Z : ℕ) (c : Clock) : Prop :=
  c = .inl 0 ∨ ∃ k, c = .inl (rail (originalPlan Z) k)

theorem lane_not_public (Z : ℕ) {j : ℕ} (hj : start ≤ j) (b : Bool)
    (u : ClockConcreteLane.Chan j) : ¬ public Z (laneClock Z j b u) := by
  rcases u with (u|i)|⟨i,u⟩
  · cases b <;> simp [public,laneClock,ClockBackwardLane.clock,ClockBackwardLane.reverseClock,
      ClockConcreteLane.clock,short_private_aligned Z hj,private_ne_hub Z hj,private_ne_rail Z hj]
  · cases b <;> simp [public,laneClock,ClockBackwardLane.clock,ClockBackwardLane.reverseClock,
      ClockConcreteLane.clock]
  · cases b <;> fin_cases u <;> simp [public,laneClock,ClockBackwardLane.clock,
      ClockBackwardLane.reverseClock,ClockConcreteLane.clock,private_ne_hub Z hj,private_ne_rail Z hj]

theorem reservoir_ne_star (Z : ℕ) {j : ℕ} (hj : start ≤ j)
    (u : HarrisWindow.Label (Reservoir j)) (v : StarChannel Z) :
    clockLabels (embed Z j hj) u ≠ ClockConcreteBase.clock Z v := by
  rcases u with i|⟨i,k⟩ <;> rcases v with v|⟨v,c⟩
  · simp [clockLabels,ClockConcreteBase.clock,label_ne_hub]
  · fin_cases c <;> simp [clockLabels,ClockConcreteBase.clock,embed_ne_star_leaf]
  · simp [clockLabels,ClockConcreteBase.clock]
  · fin_cases c <;> simp [clockLabels,ClockConcreteBase.clock,label_ne_hub,embed_ne_star_leaf]

theorem reservoir_not_public (Z : ℕ) {j : ℕ} (hj : start ≤ j)
    (u : HarrisWindow.Label (Reservoir j)) : ¬ public Z (clockLabels (embed Z j hj) u) := by
  rcases u with i|⟨i,k⟩ <;> simp [public,clockLabels,label_ne_hub,embed_ne_rail]

/-- All lane queries at one level, over both directions and every integer
anchor. The time cut is essential: label sets alone are not disjoint. -/
def lanes (Z j : ℕ) (hj : start ≤ j) : Set (Clock × ℝ) :=
  {x | ∃ (m : ℕ) (b : Bool) (u : ClockConcreteLane.Chan j),
    x.1 = laneClock Z j b u ∧ x.2 ∈ laneWindow m j hj b u}

def reservoir (Z j : ℕ) (hj : start ≤ j) : Set (Clock × ℝ) :=
  {x | ∃ u : HarrisWindow.Label (Reservoir j), x.1 = clockLabels (embed Z j hj) u}

/-- All clock/time pairs needed by the current private bridge tests.
Public safety recoveries are not part of this collection. -/
def high (Z j : ℕ) (hj : start ≤ j) : Set (Clock × ℝ) :=
  lanes Z j hj ∪ reservoir Z j hj

def low (Z j : ℕ) : Set (Clock × ℝ) :=
  {x | public Z x.1 ∨ (∃ v : StarChannel Z, x.1 = ClockConcreteBase.clock Z v) ∨
    ∃ k < j, ∃ hk : start ≤ k, x ∈ high Z k hk}

/-- The complete physical support separation across recursion levels,
even without restricting either side to a particular parent block. -/
theorem high_disjoint_low (Z j : ℕ) (hj : start ≤ j) :
    Disjoint (high Z j hj) (low Z j) := by
  apply Set.disjoint_left.mpr
  rintro x (⟨m,b,u,hu,ht⟩|⟨u,hu⟩) (hp|⟨v,hv⟩|⟨k,hk,hk₀,hlo⟩)
  · exact lane_not_public Z hj b u (hu ▸ hp)
  · exact lane_ne_star Z hj b u v (hu.symm.trans hv)
  · rcases hlo with ⟨n,d,v,hv,ht'⟩|⟨v,hv⟩
    · exact Set.disjoint_left.mp
        (lane_windows_disjoint_of_level_ne Z hj hk₀ (Ne.symm hk.ne) b d u v
          (hu.symm.trans hv)) ht ht'
    · exact ClockFreshSupports.lane_clock_ne_reservoir_of_level_ne Z hj hk₀
        (Ne.symm hk.ne) b u v (hu.symm.trans hv)
  · exact reservoir_not_public Z hj u (hu ▸ hp)
  · exact reservoir_ne_star Z hj u v (hu.symm.trans hv)
  · rcases hlo with ⟨n,d,v,hv,ht'⟩|⟨v,hv⟩
    · exact ClockFreshSupports.lane_clock_ne_reservoir_of_level_ne Z hk₀ hj hk.ne
        d v u (hv.symm.trans hu)
    · exact ClockFreshSupports.reservoir_clock_ne_of_level_ne Z hj hk₀ (Ne.symm hk.ne)
        u v (hu.symm.trans hv)

end
end PS.ClockFreshSupport
