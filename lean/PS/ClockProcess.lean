import PS.ClockCellEvents
import PS.ClockShortNoArrow
import PS.ClockBondLabels
import PS.ClockReset
import PS.ConcreteFilled

/-! Actual Harris nonexplosion and escape identity for the common clock
space. Each directed no-arrow event consults a finite group of cells of
one label; distinct active orientations have disjoint groups. -/
namespace PS.ClockProcess
open Finset Set MeasureTheory ProbabilityTheory ClockSpace ClockCellVectors
open ClockBondLabels ClockShortNoArrow
open scoped NNReal ENNReal Classical
noncomputable section

theorem independent_noMark {I : Type} (r : ℝ≥0) (labels : I → Clock)
    (active : Set I) (hinj : Set.InjOn labels active) {s t : ℝ} (hs : 0 ≤ s) :
    iIndepSet (fun j => if j ∈ active then noMark (labels j) s t else univ) (law r) := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_ge t
  let T (j : I) : Finset CI :=
    if j ∈ active then (range N).map ⟨Prod.mk (labels j), Prod.mk_right_injective _⟩ else ∅
  let A (_ : I) (i : CI) : Set Cell := emptyIn (sectionSet s t i.2)
  apply ClockCellEvents.independent_ae_events r T A
    (fun _ _ _ => emptyIn_measurable measurableSet_Ioc)
  · intro j k hjk
    apply Finset.disjoint_left.mpr
    intro i hi hk
    by_cases hj : j ∈ active
    · by_cases hk' : k ∈ active
      · obtain ⟨a,_,ha⟩ := (Finset.mem_map.mp (by simpa only [T,if_pos hj] using hi))
        obtain ⟨b,_,hb⟩ := (Finset.mem_map.mp (by simpa only [T,if_pos hk'] using hk))
        exact hjk (hinj hj hk' (congrArg Prod.fst (ha.trans hb.symm)))
      · simp [T,hk'] at hk
    · simp [T,hj] at hi
  · intro j
    split
    · exact noMark_measurable _ _ _
    · exact MeasurableSet.univ
  · intro j
    by_cases hj : j ∈ active
    · filter_upwards [all_locations_inside r] with ω hω
      apply propext
      change (ω ∈ ClockCellEvents.cylinderEvent (T j) (A j)) ↔ _
      rw [if_pos hj]
      change (ω ∈ ClockCellEvents.cylinderEvent (T j) (A j)) ↔
        ¬ ∃ k, mark (labels j) k ω ∈ Ioc s t
      rw [clock_event_eq hω (labels j) hs hN]
      simp [ClockCellEvents.cylinderEvent,Set.mem_pi,T,hj,A]
    · simp [T,hj,ClockCellEvents.cylinderEvent]

theorem boundedVisits (r : ℝ≥0) (G : Graph) [G.LocallyFinite]
    (A : Set ℕ) (hA : A.Finite) {D : ℕ} (hD : ∀ x, G.degree x ≤ D) :
    ∀ᵐ ω ∂law r, Survival.boundedVisits
      (InfiniteMeasure.process (G := G) (InfiniteMeasurable.marks enumeration) A) ω := by
  classical
  let cut := NonExplosionReach.grid D (r:ℝ)
  have hm : Monotone cut := NonExplosionReach.grid_mono D (NNReal.coe_nonneg r)
  have hs (n : ℕ) : 0 ≤ cut n := by
    have hz : cut 0 = 0 := NonExplosionReach.grid_zero D (r:ℝ)
    rw [← hz]
    exact hm (Nat.zero_le n)
  apply ClockBondLabels.mesh_boundedVisits G _ A hA hD (r := (r:ℝ)) (NNReal.coe_nonneg r)
  · intro n i
    rw [bondEvent_enumeration]
    split
    · exact noMark_measurable _ _ _
    · exact MeasurableSet.univ
  · intro n
    have hh (i : Sym2 ℕ × Bool) : bondEvent (InfiniteMeasurable.marks enumeration) (NonExplosionReach.grid D r) n i =
        (if i ∈ active then noMark (arrowClock i) (cut n) (cut (n+1)) else univ) :=
      bondEvent_enumeration _ n i
    rw [funext hh]
    exact independent_noMark r arrowClock active arrowClock_injective (hs n)
  · intro n i
    rw [bondEvent_enumeration]
    by_cases hi : i ∈ active
    · rw [if_pos hi]
      change _ ≤ law r (noMark (arrowClock i) (cut n) (cut (n+1)))
      rw [noMark_mass r _ (hs n) (hm (Nat.le_succ n))]
      change ENNReal.ofReal (Real.exp (-((r:ℝ)*NonExplosionReach.width D r))) ≤
        ENNReal.ofReal (Real.exp (-((r:ℝ)*(cut (n+1)-cut n))))
      rw [NonExplosionReach.grid_length]
    · rw [if_neg hi,measure_univ]
      exact (ENNReal.ofReal_le_one).2 (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (NNReal.coe_nonneg r)
          (NonExplosionReach.width_pos D (NNReal.coe_nonneg r)).le)))

theorem escape_identity (r : ℝ≥0) (G : Graph) [G.LocallyFinite] (hG : PS.LocalFinite G)
    (A : Set ℕ) (hA : A.Finite) {D : ℕ} (hD : ∀ x, G.degree x ≤ D) :
    law r (Survival.alive (InfiniteMeasure.process (G := G)
      (InfiniteMeasurable.marks enumeration) A)) =
      ⨅ n, ⨆ k, law r (Survival.escaped (InfiniteMeasure.process (G := G)
        (InfiniteMeasurable.marks enumeration) A) n k) :=
  Survival.escape_formula (law r) _
    (Filter.Eventually.of_forall (InfiniteMeasure.process_absorbing (InfiniteMeasurable.marks enumeration) A))
    (boundedVisits r G A hA hD) (ClockReset.confined_extinction r G hG A)
    (InfiniteMeasurable.measurable_escape enumeration G A)

theorem locallyFinite_of_bounded {G : Graph} {D : ℕ} (h : Arms.Bounded G D) :
    PS.LocalFinite G := by
  intro v
  obtain ⟨s,_,hs⟩ := h v
  exact s.finite_toSet.subset (fun _ he => hs _ he)

def locallyFiniteInstance {G : Graph} {D : ℕ} (h : Arms.Bounded G D) :
    G.LocallyFinite :=
  fun v => (locallyFinite_of_bounded h v).fintype

theorem degree_of_bounded {G : Graph} {D : ℕ} (h : Arms.Bounded G D) (v : ℕ) :
    haveI := locallyFiniteInstance h
    G.degree v ≤ D := by
  classical
  letI := locallyFiniteInstance h
  obtain ⟨s,hs,hsub⟩ := h v
  exact (Finset.card_le_card (show G.neighborFinset v ⊆ s from
    fun _ hy => hsub _ ((G.mem_neighborFinset v _).mp hy))).trans hs

theorem boundedVisits_graph (r : ℝ≥0) {G : Graph} {D : ℕ} (h : Arms.Bounded G D)
    (A : Set ℕ) (hA : A.Finite) :
    ∀ᵐ ω ∂law r, Survival.boundedVisits
      (InfiniteMeasure.process (G := G) (InfiniteMeasurable.marks enumeration) A) ω := by
  letI := locallyFiniteInstance h
  exact boundedVisits r G A hA (degree_of_bounded h)

theorem escape_identity_graph (r : ℝ≥0) {G : Graph} {D : ℕ} (h : Arms.Bounded G D)
    (A : Set ℕ) (hA : A.Finite) :
    law r (Survival.alive (InfiniteMeasure.process (G := G)
      (InfiniteMeasurable.marks enumeration) A)) =
      ⨅ n, ⨆ k, law r (Survival.escaped (InfiniteMeasure.process (G := G)
        (InfiniteMeasurable.marks enumeration) A) n k) := by
  letI := locallyFiniteInstance h
  exact escape_identity r G (locallyFinite_of_bounded h) A hA (degree_of_bounded h)

end
end PS.ClockProcess
