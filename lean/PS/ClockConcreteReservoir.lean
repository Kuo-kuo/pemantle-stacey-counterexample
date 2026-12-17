import PS.ConcreteFilled
import PS.ClockEmbeddedPaths
import PS.ClockReverseReservoir

/-! The actual reservoir in a concrete active layer is exactly the chosen
finite expander. Its physical clocks are those of the augmented graph. -/
namespace PS.ClockConcreteReservoir
open Set Finset MeasureTheory ProbabilityTheory
open Concrete Arms Count Scale ExpanderThreshold ExpanderExist
open ClockSpace ClockActualReservoir ClockReverseReservoir InfinitePath
open scoped Classical NNReal ENNReal
noncomputable section

abbrev Reservoir (j : ℕ) := Fin (mass (level j))

abbrev P₀ (Z : ℕ) := blankPlan level start Z (prototypeTime Z)

theorem active_size (Z j : ℕ) (hj : start ≤ j) :
    (P₀ Z).extra j+1 = mass (level j) := by
  have h0 : j ≠ 0 := by have := start_pos; omega
  have hn := (start_specs hj).2.2.2
  change plannedExtra level start Z j+1 = _
  simp only [plannedExtra, if_neg h0, if_pos hj]
  omega

def relabel (Z j : ℕ) (hj : start ≤ j) : Reservoir j ≃ Fin ((P₀ Z).extra j+1) :=
  finCongr (active_size Z j hj).symm

def embed (Z j : ℕ) (hj : start ≤ j) : Reservoir j ↪ ℕ :=
  (relabel Z j hj).toEmbedding.trans
    ⟨trapLabel (P₀ Z) j, (trapLabel_strict (P₀ Z) j).injective⟩

def reservoirGraph (Z j : ℕ) (hj : start ≤ j) : SimpleGraph (Reservoir j) :=
  (chosenTraps Z (prototypeTime Z) j).comap (relabel Z j hj)

theorem label_ne_hub (Z j : ℕ) (hj : start ≤ j) (v : Reservoir j) :
    embed Z j hj v ≠ 0 := by
  have hp : 0 < base (P₀ Z) j := (base_strict (P₀ Z)) (start_pos.trans_le hj)
  have hb := (trap_block (P₀ Z) (trapLabel_mem (P₀ Z) j (relabel Z j hj v))).1
  change base (P₀ Z) j ≤ embed Z j hj v at hb
  omega

theorem label_ne_port (Z j : ℕ) (hj : start ≤ j) (v : Reservoir j) :
    embed Z j hj v ≠ port Z := by
  intro he
  have hb : block (P₀ Z) j (embed Z j hj v) :=
    trap_block _ (trapLabel_mem (P₀ Z) j (relabel Z j hj v))
  have hp : block (P₀ Z) 0 (port Z) := rail_block (P₀ Z) 0
  rw [he] at hb
  have hh := block_unique (P₀ Z) hb hp
  have := start_pos
  omega

theorem reservoir_adj (Z j : ℕ) (hj : start ≤ j) (v w : Reservoir j) :
    (augmented Z).Adj (embed Z j hj v) (embed Z j hj w) ↔
      (reservoirGraph Z j hj).Adj v w := by
  have h := original_trap_induced Z j (relabel Z j hj v) (relabel Z j hj w)
  constructor
  · rintro (he | ⟨he, _⟩ | ⟨_, he⟩)
    · exact h.mp he
    · exact (label_ne_hub Z j hj v he).elim
    · exact (label_ne_hub Z j hj w he).elim
  · exact fun he => Or.inl (h.mpr he)

theorem relabel_expansion {m n : ℕ} (h : m = n) (G : SimpleGraph (Fin n))
    (d : ℝ) (hd : Jump.Expansion G d) :
    Jump.Expansion (G.comap (finCongr h)) d := by
  subst n
  exact ExpanderRelabel.expansion_comap G (finCongr rfl) d hd

theorem reservoir_expansion (Z j : ℕ) (hj : start ≤ j) :
    Jump.Expansion (reservoirGraph Z j hj) (degreeParameter : ℝ) :=
  relabel_expansion (active_size Z j hj).symm _ _
    ((chosenTraps_spec Z (prototypeTime Z) j).2.2.1 hj)

theorem reservoir_card (j : ℕ) : Fintype.card (Reservoir j) = mass (level j) :=
  Fintype.card_fin _

theorem reservoir_capacity_pos (j : ℕ) (hj : start ≤ j) (r : ℝ≥0) :
    0 < Jump.capacity (Reservoir j) (r:ℝ) := by
  have hn := (start_specs hj).2.2.2
  have hm : 0 < Fintype.card (Reservoir j) := by rw [reservoir_card]; omega
  have hc : 0 < (Fintype.card (Reservoir j):ℝ) := by exact_mod_cast hm
  unfold Jump.capacity
  positivity

def entry (j : ℕ) (hj : start ≤ j) : Reservoir j :=
  ⟨0, by have := (start_specs hj).2.2.2; omega⟩

theorem embed_entry (Z j : ℕ) (hj : start ≤ j) :
    embed Z j hj (entry j hj) = base (originalPlan Z) j := by
  change trapLabel (P₀ Z) j (relabel Z j hj (entry j hj)) = _
  simp [trapLabel,relabel,entry]
  exact (base_setInside (P₀ Z) _ j).symm


abbrev forwardMap (Z j : ℕ) (hj : start ≤ j) :=
  actualMap (reservoirGraph Z j hj) (embed Z j hj)

abbrev backwardMap (Z j : ℕ) (hj : start ≤ j) :=
  reverseActualMap (reservoirGraph Z j hj) (embed Z j hj)

abbrev chosenMap (rev : Bool) (Z j : ℕ) (hj : start ≤ j) :=
  orientedMap rev (reservoirGraph Z j hj) (embed Z j hj)

theorem liftLabel_eq_clockLabels (Z j : ℕ) (hj : start ≤ j) :
    ClockEmbeddedPaths.liftLabel (embed Z j hj) = clockLabels (embed Z j hj) := by
  funext a
  rcases a with x | ⟨x,y⟩ <;> rfl

theorem concrete_reservoir_reach (Z j : ℕ) (hj : start ≤ j)
    (r : ℝ≥0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ᵐ ω ∂law r, ∀ S : Finset (Reservoir j), ∀ y ∈ forwardMap Z j hj s t ω S,
      ∃ x ∈ S, ∃ k, Reach (augmented Z) (InfiniteMeasurable.marks enumeration ω)
        (embed Z j hj x) s (embed Z j hj y) t k := by
  simpa only [liftLabel_eq_clockLabels] using
    ClockEmbeddedPaths.actual_reservoir_reach r (augmented Z) (embed Z j hj)
      (reservoirGraph Z j hj) (reservoir_adj Z j hj) hs hst

theorem concrete_reservoir_meeting (Z j : ℕ) (hj : start ≤ j) (r : ℝ≥0)
    {s u t : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) :
    ∀ᵐ ω ∂law r, ∀ S T : Finset (Reservoir j), ∀ z : Reservoir j,
      z ∈ forwardMap Z j hj s u ω S →
      z ∈ backwardMap Z j hj u t ω T →
      ∃ x ∈ S, ∃ y ∈ T, ∃ k, Reach (augmented Z) (InfiniteMeasurable.marks enumeration ω)
        (embed Z j hj x) s (embed Z j hj y) t k := by
  simpa only [liftLabel_eq_clockLabels] using
    ClockEmbeddedPaths.actual_reservoir_meeting r (augmented Z) (embed Z j hj)
      (reservoirGraph Z j hj) (reservoir_adj Z j hj) hs hsu hut

theorem concrete_entry_return (Z j : ℕ) (hj : start ≤ j) (r : ℝ≥0)
    {s u t : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) :
    ∀ᵐ ω ∂law r, ∀ z : Reservoir j,
      z ∈ forwardMap Z j hj s u ω {entry j hj} →
      z ∈ backwardMap Z j hj u t ω {entry j hj} →
      ∃ k, Reach (augmented Z) (InfiniteMeasurable.marks enumeration ω)
        (base (originalPlan Z) j) s (base (originalPlan Z) j) t k := by
  filter_upwards [concrete_reservoir_meeting Z j hj r hs hsu hut] with ω hω
  intro z h₁ h₂
  obtain ⟨x,hx,y,hy,k,h⟩ := hω _ _ z h₁ h₂
  obtain rfl := Finset.mem_singleton.mp hx
  obtain rfl := Finset.mem_singleton.mp hy
  exact ⟨k, by simpa only [embed_entry] using h⟩

theorem concrete_map_mass (rev : Bool) (Z j : ℕ) (hj : start ≤ j) (r : ℝ≥0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (M : HarrisWindow.SharedMap (Reservoir j)) :
    law r {ω | chosenMap rev Z j hj s t ω = M} =
      ENNReal.ofReal (HarrisWindow.mapMass (reservoirGraph Z j hj) r
        (capacityNN (embed Z j hj) r) ⟨t-s,sub_nonneg.mpr hst.le⟩ M) :=
  oriented_map_mass rev _ _ r (reservoir_capacity_pos j hj r) hs hst M


theorem concrete_map_evaluated (rev : Bool) (Z j : ℕ) (hj : start ≤ j) (r : ℝ≥0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (S A : Finset (Reservoir j)) :
    law r {ω | chosenMap rev Z j hj s t ω S = A} =
      ENNReal.ofReal (Middle.window (reservoirGraph Z j hj) r
        (capacityNN (embed Z j hj) r) ⟨t-s, sub_nonneg.mpr hst.le⟩ (Dual.point A) S) := by
  cases rev
  · exact actual_evaluated_mass _ _ r (reservoir_capacity_pos j hj r) hs hst S A
  · exact reverse_evaluated_mass _ _ r (reservoir_capacity_pos j hj r) hs hst S A

theorem concrete_grid_fiber {W : Type} [Fintype W] (Z j : ℕ) (hj : start ≤ j)
    [MeasurableSpace (HarrisWindow.SharedMap (Reservoir j))]
    [MeasurableSingletonClass (HarrisWindow.SharedMap (Reservoir j))]
    (rev : W → Bool) (s t : W → ℝ) (hs : ∀ w, 0 ≤ s w) (hst : ∀ w, s w < t w)
    (hd : ∀ w v, w ≠ v → Disjoint (Ioc (s w) (t w)) (Ioc (s v) (t v)))
    (x : W → HarrisWindow.SharedMap (Reservoir j)) :
    law baseRate {ω | (fun w => chosenMap (rev w) Z j hj (s w) (t w) ω) = x} =
      ENNReal.ofReal (Fresh.wt (HarrisWindow.gridLaw (reservoirGraph Z j hj)
        (Real.exp_pos _).le (reservoir_capacity_pos j hj baseRate) (capacityNN (embed Z j hj) baseRate)
        (fun w => ⟨t w - s w, sub_nonneg.mpr (hst w).le⟩)) x) :=
  oriented_grid_fiber rev _ (fun _ => embed Z j hj) (reservoir_capacity_pos j hj baseRate)
    s t hs hst (fun w v h _ _ _ => hd w v h) (embed Z j hj) x

end
end PS.ClockConcreteReservoir
