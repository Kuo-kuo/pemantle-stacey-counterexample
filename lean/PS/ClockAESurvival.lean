import PS.ClockSurvivalAssembly
import PS.ClockNoTies

/-! Transfer of local sibling independence and numerical survival to
clock tables whose soundness and locality hold on the full-measure
no-tie sample class. Zeroing whole cells preserves that class. -/
namespace PS.ClockAESurvival
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
noncomputable section
open ClockSpace Certificates ConcreteBaseChoice Recurrence Hierarchy HierarchyUniform
open ClockSurvivalAssembly

def Regular (ω : Sample) : Prop :=
  (∀ i k, (ω i).2 k ∈ Ioo (0:ℝ) 1) ∧
  ∀ p q : Clock × ℕ, mark p.1 p.2 ω ≠ 0 → mark p.1 p.2 ω = mark q.1 q.2 ω → p = q

theorem regular_ae (r : ℝ≥0) : ∀ᵐ ω ∂law r, Regular ω :=
  (all_locations_inside r).and (ClockNoTies.nonzero_marks_no_ties r)

/-- Count-zero cells have no active marks; the particular filler locations
are immaterial but kept inside the open unit interval. -/
def zeroOutside (S : Set (Clock × ℕ)) (ω : Sample) : Sample :=
  fun i => if i ∈ S then ω i else (0, fun _ => 1/2)

theorem zeroOutside_measurable (S : Set (Clock × ℕ)) :
    @Measurable _ _ (supportSigma S) _ (zeroOutside S) := by
  apply (@measurable_pi_iff Sample (Clock × ℕ) (fun _ => Cell) (supportSigma S) _ _).mpr
  intro i
  by_cases hi : i ∈ S
  · have hle : cellSigma i ≤ supportSigma S :=
      le_iSup_of_le i (le_iSup (fun _ : i ∈ S => cellSigma i) hi)
    intro t ht
    have hp : @MeasurableSet _ (cellSigma i) ((fun ω : Sample => ω i) ⁻¹' t) :=
      ⟨t, ht, rfl⟩
    simpa [zeroOutside, hi] using hle _ hp
  · simp [zeroOutside, hi]

theorem mark_zeroOutside (S : Set (Clock × ℕ)) (ω : Sample) (a : Clock) (k : ℕ) :
    mark a k (zeroOutside S ω) =
      if (a,k.unpair.1) ∈ S then mark a k ω else 0 := by
  by_cases h : (a,k.unpair.1) ∈ S <;> simp [zeroOutside,mark,h]

theorem regular_zeroOutside (S : Set (Clock × ℕ)) {ω : Sample} (h : Regular ω) :
    Regular (zeroOutside S ω) := by
  constructor
  · intro i k
    by_cases hi : i ∈ S
    · simpa [zeroOutside,hi] using h.1 i k
    · norm_num [zeroOutside,hi]
  · intro p q hp he
    rw [mark_zeroOutside] at hp
    rw [mark_zeroOutside, mark_zeroOutside] at he
    have hps : (p.1,p.2.unpair.1) ∈ S := by
      by_contra hn
      simp [hn] at hp
    have hqs : (q.1,q.2.unpair.1) ∈ S := by
      by_contra hn
      exact hp (he.trans (if_neg hn))
    rw [if_pos hps,if_pos hqs] at he
    rw [if_pos hps] at hp
    exact h.2 p q hp he

theorem local_zeroOutside {j r : ℕ} {ω : Sample} (h : Regular ω) :
    LocalMarks j r ω (zeroOutside (support j r) ω) := by
  have h0 : (0:ℝ) ≤ ((r*L j:ℕ):ℝ) := Nat.cast_nonneg _
  intro a x hx
  have hx0 := ne_of_gt (h0.trans_lt hx.1)
  constructor
  · rintro ⟨k,hk⟩
    have hs : (a,k.unpair.1) ∈ support j r := by
      have hact := ClockNoTies.nonzero_active (ai := (a,k)) (show mark a k ω ≠ 0 from hk.symm ▸ hx0)
      have hv := h.1 (a,k.unpair.1) k.unpair.2
      rw [ClockNoTies.active_mark_absolute ω (a,k) hact] at hk
      change (k.unpair.1:ℝ) + (ω (a,k.unpair.1)).2 k.unpair.2 = x at hk
      change ((r*L j:ℕ):ℝ) ≤ (k.unpair.1:ℝ) ∧ (k.unpair.1:ℝ) < (((r+1)*L j:ℕ):ℝ)
      constructor
      · by_contra! hn
        have hn' : k.unpair.1 < r*L j := by exact_mod_cast hn
        have hc : (k.unpair.1:ℝ)+1 ≤ ((r*L j:ℕ):ℝ) := by exact_mod_cast hn'
        linarith [hx.1,hv.2]
      · by_contra! hn
        linarith [hx.2,hv.1]
    exact ⟨k,(mark_zeroOutside _ _ _ _).trans ((if_pos hs).trans hk)⟩
  · rintro ⟨k,hk⟩
    rw [mark_zeroOutside] at hk
    split at hk
    · exact ⟨k,hk⟩
    · exact (hx0 hk.symm).elim

theorem local_child {j r : ℕ} (i : Fin (B (j+1))) {ω ω' : Sample}
    (h : LocalMarks (j+1) r ω ω') : LocalMarks j (childId j r i) ω ω' := by
  intro a x hx
  have hl (x : ℝ) (hx : ((childId j r i*L j:ℕ):ℝ) < x) :
      ((r*L (j+1):ℕ):ℝ) < x := by
    have he : (r*L (j+1):ℕ) ≤ childId j r i*L j := by
      rw [L, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by unfold childId; omega)
    exact (by exact_mod_cast he : ((r*L (j+1):ℕ):ℝ) ≤ ((childId j r i*L j:ℕ):ℝ)).trans_lt hx
  have hu : (childId j r i+1)*L j ≤ (r+1)*L (j+1) := by
    rw [L, ← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    have hi := i.isLt
    rw [childId,Nat.add_mul,Nat.one_mul]
    omega
  exact h a x ⟨hl x hx.1,hx.2.trans (by exact_mod_cast hu)⟩

def RegularLocal (bridges : (j : ℕ) → ℕ → Children j → Sample → Finset (ℕ × ℕ)) : Prop :=
  ∀ j r C ω ω', Regular ω → Regular ω' → LocalMarks (j+1) r ω ω' →
    bridges j r C ω = bridges j r C ω'

theorem run_regular_local {Z : ℕ} {δ : ℝ≥0}
    {bridges : (j : ℕ) → ℕ → Children j → Sample → Finset (ℕ × ℕ)}
    (hδ : (δ:ℝ) < 1/2) (hbr : RegularLocal bridges) :
    ∀ d r ω ω', Regular ω → Regular ω' → LocalMarks (bottomLevel+d) r ω ω' →
      Hierarchy.run (data Z δ bridges) bottomLevel d r ω = Hierarchy.run (data Z δ bridges) bottomLevel d r ω' := by
  intro d
  induction d with
  | zero =>
    intro r ω ω' _ _ he
    have hcast : (((r+1) * L bottomLevel : ℕ):ℝ) =
        ((r*L bottomLevel:ℕ):ℝ) + L bottomLevel := by
      rw [Nat.add_mul, Nat.one_mul, Nat.cast_add]
    unfold LocalMarks at he
    rw [Nat.add_zero, hcast] at he
    have hh := ClockBaseBlocks.local_read Z ((r*L bottomLevel:ℕ):ℝ) hδ he
    simp only [Hierarchy.run, data, ClockBaseBlocks.base, ClockBaseBlocks.accepted, hh]
  | succ d ih =>
    intro r ω ω' hω hω' hh
    rw [run_next, run_next]
    have hC : childRuns (data Z δ bridges) bottomLevel d r ω =
        childRuns (data Z δ bridges) bottomLevel d r ω' := by
      funext i
      exact ih _ _ _ hω hω' (local_child i hh)
    rw [hC]
    rw [show (data Z δ bridges).bridges (bottomLevel+d) r
        (childRuns (data Z δ bridges) bottomLevel d r ω') ω =
      (data Z δ bridges).bridges (bottomLevel+d) r
        (childRuns (data Z δ bridges) bottomLevel d r ω') ω' from hbr _ _ _ _ _ hω hω' hh]

theorem sibling_regular_local {Z : ℕ} {δ : ℝ≥0}
    {bridges : (j : ℕ) → ℕ → Children j → Sample → Finset (ℕ × ℕ)}
    (hδ : (δ:ℝ) < 1/2)
    (ho : ∀ j r C, Observable (bridges j r C))
    (hbr : RegularLocal bridges)
    (d r : ℕ) {i k : Fin (B (bottomLevel+d+1))} (hik : i ≠ k) :
    law positiveRate (childBad (data Z δ bridges) bottomLevel d r i ∩
        childBad (data Z δ bridges) bottomLevel d r k) =
      law positiveRate (childBad (data Z δ bridges) bottomLevel d r i) *
        law positiveRate (childBad (data Z δ bridges) bottomLevel d r k) := by
  let D := data Z δ bridges
  let R := childId (bottomLevel+d) r
  let S := fun a => support (bottomLevel+d) (R a)
  let E (a : Fin (B (bottomLevel+d+1))) : Set Sample :=
    zeroOutside (S a) ⁻¹' childBad D bottomLevel d r a
  have hE (a : Fin (B (bottomLevel+d+1))) : @MeasurableSet _ (supportSigma (S a)) (E a) :=
    (observed_run D bottomLevel (ClockBaseBlocks.base_observable Z δ) ho d (R a) none).preimage
      (zeroOutside_measurable (S a))
  have hi := indep_iSup_of_disjoint (m := cellSigma)
    (fun i => (measurable_pi_apply i).comap_le)
    (ClockCellVectors.independent_cells positiveRate).iIndep
    (child_support_disjoint (fun a : Clock × ℕ => (a.2:ℝ)) (bottomLevel+d) r hik)
  have hmul := ((indep_iff_forall_indepSet (law positiveRate)).mp hi (E i) (E k) (hE i) (hE k)).measure_inter_eq_mul
  have he (a : Fin (B (bottomLevel+d+1))) :
      E a =ᶠ[ae (law positiveRate)] childBad D bottomLevel d r a := by
    filter_upwards [regular_ae positiveRate] with ω hω
    change (Hierarchy.run D bottomLevel d (R a) (zeroOutside (S a) ω) = none) =
      (Hierarchy.run D bottomLevel d (R a) ω = none)
    rw [← run_regular_local hδ hbr d (R a) ω (zeroOutside (S a) ω) hω
      (regular_zeroOutside _ hω) (local_zeroOutside hω)]
  rw [measure_congr (he i), measure_congr (he k)] at hmul
  have hinter : (E i ∩ E k : Set Sample) =ᶠ[ae (law positiveRate)]
      (childBad D bottomLevel d r i ∩ childBad D bottomLevel d r k : Set Sample) := by
    filter_upwards [he i, he k] with ω h₁ h₂
    exact congrArg₂ And h₁ h₂
  rwa [measure_congr hinter] at hmul

/-- A single full-measure soundness event suffices for the genuine process.
The auxiliary process is used only on the discarded null event, and has
exactly the same survival probability. -/
theorem survival_ae_sound {Z : ℕ} {δ : ℝ≥0}
    {bridges : (j : ℕ) → ℕ → Children j → Sample → Finset (ℕ × ℕ)}
    (hδ : (δ:ℝ) < 1/2)
    (hb : ∀ r, law positiveRate {ω | ClockBaseBlocks.base Z δ r ω = false} ≤
      ENNReal.ofReal (budget bottomLevel))
    (ho : ∀ j r C, Observable (bridges j r C))
    (hi : ∀ d r (i k : Fin (B (bottomLevel+d+1))), i ≠ k →
      law positiveRate (childBad (data Z δ bridges) bottomLevel d r i ∩
        childBad (data Z δ bridges) bottomLevel d r k) =
      law positiveRate (childBad (data Z δ bridges) bottomLevel d r i) *
        law positiveRate (childBad (data Z δ bridges) bottomLevel d r k))
    (hs : ∀ᵐ ω ∂law positiveRate, ∀ d r x y, x < y →
      (x,y) ∈ bridges (bottomLevel+d) r (childRuns (data Z δ bridges) bottomLevel d r ω) ω →
        ClockBaseBlocks.hubRel Z ω x y)
    (hl : ∀ d r i, law positiveRate
      (bridgeBad (data Z δ bridges) (ClockConcreteSafety.childUnsafe Z) bottomLevel d r i) ≤
      ENNReal.ofReal (Real.exp (-(Count.level (bottomLevel+d+1):ℝ)/5))) :
    ENNReal.ofReal (3/4) ≤ law positiveRate (ClockEscapeApprox.survivalEvent positiveRate (Concrete.augmented Z)) := by
  let D := data Z δ bridges
  let good (ω : Sample) : Prop := ∀ d r x y, x < y →
    (x,y) ∈ D.bridges (bottomLevel+d) r (childRuns D bottomLevel d r ω) ω →
      ClockBaseBlocks.hubRel Z ω x y
  let R (ω : Sample) (x y : ℕ) : Prop := good ω → ClockBaseBlocks.hubRel Z ω x y
  let X : Survival.Path Sample := fun ω t => if good ω then process Z ω t else Set.univ
  have hzero (r : ℕ) : blockBad D bottomLevel 0 r =
      {ω | ClockBaseBlocks.base Z δ r ω = false} := by
    ext ω
    change (if ClockBaseBlocks.base Z δ r ω then some (interval bottomLevel r) else none) =
        none ↔ ClockBaseBlocks.base Z δ r ω = false
    cases ClockBaseBlocks.base Z δ r ω <;> simp
  have ha : ∀ᵐ ω ∂law positiveRate, Survival.absorbing X ω := by
    filter_upwards [hs] with ω hg
    have hh : X ω = process Z ω := by
      funext t
      exact if_pos hg
    rw [show Survival.absorbing X ω = Survival.absorbing (process Z) ω from by
      unfold Survival.absorbing
      rw [hh]]
    exact InfiniteMeasure.process_absorbing _ _ ω
  have ht : ∀ ω, Transitive (R ω) :=
    fun ω _ _ _ h1 h2 hg => ClockBaseBlocks.hub_trans Z ω (h1 hg) (h2 hg)
  have hbase : ∀ ω r, D.base r ω = true → Stitch.Chain (R ω) (interval bottomLevel r) :=
    fun ω r hb x hx y hy hxy _ => ClockBaseBlocks.base_chain Z hδ hb x hx y hy hxy
  have hbridge : ∀ ω d r x y, x < y →
      (x,y) ∈ D.bridges (bottomLevel+d) r (childRuns D bottomLevel d r ω) ω → R ω x y :=
    fun ω d r x y hxy he hg => hg d r x y hxy he
  have hreach : ∀ ω t, 0 < t → R ω 0 t → 0 ∈ X ω t := by
    intro ω t _ he
    by_cases hg : good ω
    · simpa only [X, if_pos hg] using process_reached Z ω t (he hg)
    · simpa only [X, if_neg hg] using (Set.mem_univ (0:ℕ))
  have hp := (survival_uniform_of_link_bound D (ClockConcreteSafety.childUnsafe Z) X 0 ha
    bottomLevel_ge (ClockBaseBlocks.base_observable Z δ) ho
    (fun r => by rw [hzero]; exact hb r) hi (hazard_all Z) hl R ht hbase hbridge hreach).2.2
  have he : Survival.alive X =ᶠ[ae (law positiveRate)]
      ClockEscapeApprox.survivalEvent positiveRate (Concrete.augmented Z) := by
    filter_upwards [hs] with ω hg
    have hh : X ω = process Z ω := by
      funext t
      exact if_pos hg
    change (∀ t : ℝ, 0 ≤ t → (X ω t).Nonempty) =
      (∀ t : ℝ, 0 ≤ t → (process Z ω t).Nonempty)
    rw [hh]
  rwa [measure_congr he] at hp

theorem gap_ae_sound
    (h : ∀ (δ : ℝ≥0) (Z : ℕ), 0 < δ → (δ:ℝ) < 1/2 → 0 < Z →
      ∃ (bridges : (j : ℕ) → ℕ → Children j → Sample → Finset (ℕ × ℕ)),
        (∀ j r C, Observable (bridges j r C)) ∧
        RegularLocal bridges ∧
        (∀ᵐ ω ∂law positiveRate, ∀ d r x y, x < y →
          (x,y) ∈ bridges (bottomLevel+d) r (childRuns (data Z δ bridges) bottomLevel d r ω) ω →
            ClockBaseBlocks.hubRel Z ω x y) ∧
        (∀ d r i, law positiveRate
          (bridgeBad (data Z δ bridges) (ClockConcreteSafety.childUnsafe Z) bottomLevel d r i) ≤
          ENNReal.ofReal (Real.exp (-(Count.level (bottomLevel+d+1):ℝ)/5)))) :
    ∃ Z, ConnectedG (Concrete.original Z) ∧ ConnectedG (Concrete.augmented Z) ∧
      (∃ D, Arms.Bounded (Concrete.original Z) D) ∧ (∃ D, Arms.Bounded (Concrete.augmented Z) D) ∧
      Concrete.original Z < Concrete.augmented Z ∧
      ClockEscapeApprox.hubGlobalThreshold (Concrete.augmented Z) ≤ ENNReal.ofReal (Real.exp (-20)) ∧
      ENNReal.ofReal (Real.exp (-20)) < ENNReal.ofReal (1.02 * Real.exp (-20)) ∧
      ENNReal.ofReal (1.02 * Real.exp (-20)) ≤
        ClockEscapeApprox.hubGlobalThreshold (Concrete.original Z) := by
  obtain ⟨δ, Z, hδ, hδ', hZ, hb, _, _⟩ := ClockBaseBlocks.chosen_base
  obtain ⟨bridges, ho, hm, hs, hl⟩ := h δ Z hδ hδ' hZ
  have hp := survival_ae_sound hδ' hb ho (fun d r _ _ hik =>
    sibling_regular_local hδ' ho hm d r hik) hs hl
  have hpos : 0 < law positiveRate
      (ClockEscapeApprox.survivalEvent positiveRate (Concrete.augmented Z)) :=
    (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 3/4)).trans_le hp
  have hupper : ClockEscapeApprox.hubGlobalThreshold (Concrete.augmented Z) ≤ (positiveRate : ℝ≥0∞) :=
    sInf_le ⟨positiveRate, rfl, hpos⟩
  refine ⟨Z, Concrete.original_connected Z, Concrete.augmented_connected Z,
    ⟨_, Concrete.original_bounded Z⟩, ⟨_, Concrete.augmented_bounded Z⟩,
    Concrete.augmented_genuine Z, ?_, ?_, ClockEscapeApprox.original_global_lower Z⟩
  · simpa only [← ENNReal.ofReal_coe_nnreal] using hupper
  · exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_pos _).le).mpr
      (by linarith [Real.exp_pos (-20 : ℝ)])

end
end PS.ClockAESurvival
