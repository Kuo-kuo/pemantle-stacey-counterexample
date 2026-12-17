import PS.ClockAdaptiveCuts
import PS.ClockRestrictedObservable
import PS.ClockLaneLocal
import PS.ClockAESurvival

/-! Base and public-safety observations are confined to the low support.
Any local roster bridge with one-level support then yields this support
bound for the entire recursive low transcript. -/
namespace PS.ClockAdaptiveLowRead
open Set MeasureTheory ClockSpace ClockReservoirLocal ClockFreshSupport
open Hierarchy Recurrence ConcreteBaseChoice ClockSurvivalAssembly
open scoped Classical NNReal ENNReal
noncomputable section

def blockWindow (j r : ℕ) : Set (Clock × ℝ) :=
  {p | p.2 ∈ Ioc ((r * L j:ℕ):ℝ) (((r+1) * L j:ℕ):ℝ)}

theorem blockWindow_child (j r : ℕ) (i : Fin (B (j+1))) :
    blockWindow j (childId j r i) ⊆ blockWindow (j+1) r := by
  intro p hp
  have hLo : r * L (j+1) ≤ childId j r i * L j := by
    rw [L, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold childId; omega)
  have hHi : (childId j r i+1)*L j ≤ (r+1)*L (j+1) := by
    rw [L, ← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    have hi := i.isLt
    rw [childId,Nat.add_mul,Nat.one_mul]
    omega
  exact ⟨(by exact_mod_cast hLo : ((r * L (j+1):ℕ):ℝ) ≤ ((childId j r i * L j:ℕ):ℝ)).trans_lt hp.1,
    hp.2.trans (by exact_mod_cast hHi)⟩

theorem low_mono (Z : ℕ) {j k : ℕ} (h : j ≤ k) : low Z j ⊆ low Z k := by
  rintro p (hp|hp|⟨q,hq,hstart,hmark⟩)
  · exact Or.inl hp
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr ⟨q,hq.trans_le h,hstart,hmark⟩)

theorem high_sub_low (Z : ℕ) {j k : ℕ} (hstart : ExpanderThreshold.start ≤ j) (h : j < k) :
    high Z j hstart ⊆ low Z k :=
  fun _ hp => Or.inr (Or.inr ⟨j,h,hstart,hp⟩)

def baseScope (Z : ℕ) (δ : ℝ≥0) (r : ℕ) : Set (Clock × ℝ) :=
  ClockLaneLocal.scope (fun v : ClockConcreteBase.Slot Z => ClockConcreteBase.clock Z v.2)
    (fun v => Ioc (ClockConcreteBase.lower Z ((r*L bottomLevel:ℕ):ℝ) δ v)
      (ClockConcreteBase.upper Z ((r*L bottomLevel:ℕ):ℝ) δ v))

theorem baseScope_sub (Z : ℕ) {δ : ℝ≥0} (hδ : (δ:ℝ) < 1/2) (r k : ℕ) :
    baseScope Z δ r ⊆ blockWindow bottomLevel r ∩ low Z k := by
  rintro p ⟨v,hc,ht⟩
  have h := ClockBaseBlocks.slot_inside Z ((r*L bottomLevel:ℕ):ℝ) hδ v ht
  have hcast : (((r+1)*L bottomLevel:ℕ):ℝ) = ((r*L bottomLevel:ℕ):ℝ) + L bottomLevel := by
    rw [Nat.add_mul,Nat.one_mul,Nat.cast_add]
  refine ⟨⟨h.1,?_⟩,Or.inr (Or.inl ⟨v.2,hc⟩)⟩
  rw [hcast]
  exact h.2

theorem base_read (Z : ℕ) (δ : ℝ≥0) (r : ℕ) {ω ω' : Sample}
    (h : AgreeOn (baseScope Z δ r) ω ω') :
    ClockBaseBlocks.base Z δ r ω = ClockBaseBlocks.base Z δ r ω' := by
  have he (v : ClockConcreteBase.Slot Z) :
      ClockBaseBlocks.hit Z ((r*L bottomLevel:ℕ):ℝ) δ v ω ↔
        ClockBaseBlocks.hit Z ((r*L bottomLevel:ℕ):ℝ) δ v ω' := by
    constructor
    · rintro ⟨k,hk⟩
      obtain ⟨l,hl⟩ := (h _ _ ⟨v,rfl,hk⟩).mp ⟨k,rfl⟩
      refine ⟨l, ?_⟩
      rw [show mark (ClockConcreteBase.clock Z v.2) l ω' = mark (ClockConcreteBase.clock Z v.2) k ω from hl]
      exact hk
    · rintro ⟨k,hk⟩
      obtain ⟨l,hl⟩ := (h _ _ ⟨v,rfl,hk⟩).mpr ⟨k,rfl⟩
      refine ⟨l, ?_⟩
      rw [show mark (ClockConcreteBase.clock Z v.2) l ω = mark (ClockConcreteBase.clock Z v.2) k ω' from hl]
      exact hk
  unfold ClockBaseBlocks.base ClockBaseBlocks.accepted ClockBaseBlocks.sample ClockBaseBlocks.bitRead
  simp_rw [he]

def BridgeReads (Z : ℕ) (bridges : (j : ℕ) → ℕ → Children j → Sample → Finset (ℕ × ℕ)) : Prop :=
  ∀ j ≥ bottomLevel, ∀ r C ω ω',
    AgreeOn (blockWindow (j+1) r ∩ low Z (j+2)) ω ω' → bridges j r C ω = bridges j r C ω'

/-- The whole level-j recursion sees only older private clocks, the
bottom star, and public safety recoveries in its own time block. -/
theorem run_low_read {Z : ℕ} {δ : ℝ≥0} {bridges : (j : ℕ) → ℕ → Children j → Sample → Finset (ℕ × ℕ)}
    (hδ : (δ:ℝ) < 1/2) (hbr : BridgeReads Z bridges) :
    ∀ d r ω ω', AgreeOn (blockWindow (bottomLevel+d) r ∩ low Z (bottomLevel+d+1)) ω ω' →
      Hierarchy.run (data Z δ bridges) bottomLevel d r ω =
        Hierarchy.run (data Z δ bridges) bottomLevel d r ω' := by
  intro d
  induction d with
  | zero =>
    intro r ω ω' h
    have he := base_read Z δ r (agree_mono (baseScope_sub Z hδ r (bottomLevel+1)) h)
    simp only [Hierarchy.run,data,he]
  | succ d ih =>
    intro r ω ω' h
    have he (i : Fin (B (bottomLevel+d+1))) :
        Hierarchy.run (data Z δ bridges) bottomLevel d (childId (bottomLevel+d) r i) ω =
          Hierarchy.run (data Z δ bridges) bottomLevel d (childId (bottomLevel+d) r i) ω' := by
      apply ih
      apply agree_mono _ h
      exact Set.inter_subset_inter (blockWindow_child (bottomLevel+d) r i)
        (low_mono Z (by omega))
    have hc : childRuns (data Z δ bridges) bottomLevel d r ω =
        childRuns (data Z δ bridges) bottomLevel d r ω' := funext he
    have hb := hbr (bottomLevel+d) (Nat.le_add_right _ _) r
      (childRuns (data Z δ bridges) bottomLevel d r ω') ω ω' h
    rw [run_next,run_next,hc]
    change assemble _ _ _ _ (bridges _ _ _ ω) = assemble _ _ _ _ (bridges _ _ _ ω')
    rw [hb]

theorem childRuns_low_read {Z : ℕ} {δ : ℝ≥0} {bridges : (j : ℕ) → ℕ → Children j → Sample → Finset (ℕ × ℕ)}
    (hδ : (δ:ℝ) < 1/2) (hbr : BridgeReads Z bridges) (d r : ℕ) {ω ω' : Sample}
    (h : AgreeOn (blockWindow (bottomLevel+d+1) r ∩ low Z (bottomLevel+d+1)) ω ω') :
    childRuns (data Z δ bridges) bottomLevel d r ω =
      childRuns (data Z δ bridges) bottomLevel d r ω' := by
  funext i
  exact run_low_read hδ hbr d _ ω ω'
    (agree_mono (Set.inter_subset_inter (blockWindow_child (bottomLevel+d) r i) (Subset.rfl)) h)

end
end PS.ClockAdaptiveLowRead
