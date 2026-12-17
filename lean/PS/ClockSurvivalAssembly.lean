import PS.ClockBaseBlocks
import PS.ClockConcreteSafety
import PS.ClockEscapeApprox
import PS.ClockCellVectors

/-! Assembly of the actual-law survival argument. The upper block construction
must supply its own observability, sibling independence, link certificates,
and path soundness; the bottom block and unsafe-anchor hazards are actual
Poisson-clock observations already validated independently. -/

open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal Classical
noncomputable section

namespace PS.ClockSurvivalAssembly
open ClockSpace Certificates Concrete ConcreteBaseChoice
open Hierarchy HierarchyUniform Recurrence

def data (Z : ℕ) (δ : ℝ≥0)
    (bridges : (j : ℕ) → ℕ → Children j → Sample → Finset (ℕ × ℕ)) : Data Sample :=
  ⟨ClockBaseBlocks.base Z δ, bridges⟩

def process (Z : ℕ) : Survival.Path Sample :=
  InfiniteMeasure.process (G := augmented Z) (InfiniteMeasurable.marks enumeration) {0}

theorem process_reached (Z : ℕ) (ω : Sample) (t : ℕ)
    (h : ClockBaseBlocks.hubRel Z ω 0 t) : 0 ∈ process Z ω t := by
  obtain ⟨k, hk⟩ := h
  exact ⟨0, Set.mem_singleton 0, k, by simpa only [Nat.cast_zero] using hk⟩

theorem hazard_all (Z d r : ℕ) (i : Fin (B (bottomLevel+d+1))) :
    Transfer.Hazard (law positiveRate) (bottomLevel+d+1) (L (bottomLevel+d))
      (HierarchyUniform.hazard (ClockConcreteSafety.childUnsafe Z) (bottomLevel+d) r i) := by
  have hs : ExpanderThreshold.start ≤ bottomLevel+d+1 := by
    rw [← bottomLevel_succ]
    omega
  exact ClockConcreteSafety.actual_hazard Z hs (by have := bottomLevel_ge; omega) i

structure UpperInputs (Z : ℕ) (δ : ℝ≥0)
    (bridges : (j : ℕ) → ℕ → Children j → Sample → Finset (ℕ × ℕ)) : Prop where
  observable : ∀ j r C, Observable (bridges j r C)
  sibling : ∀ d r (i k : Fin (B (bottomLevel+d+1))), 0 < d → i ≠ k →
    law positiveRate (childBad (data Z δ bridges) bottomLevel d r i ∩
        childBad (data Z δ bridges) bottomLevel d r k) =
      law positiveRate (childBad (data Z δ bridges) bottomLevel d r i) *
        law positiveRate (childBad (data Z δ bridges) bottomLevel d r k)
  link : ∀ d r i, Transfer.Link (law positiveRate) (bottomLevel+d+1)
    (bridgeBad (data Z δ bridges) (ClockConcreteSafety.childUnsafe Z) bottomLevel d r i)
  sound : ∀ ω d r x y, x < y →
    (x,y) ∈ bridges (bottomLevel+d) r (childRuns (data Z δ bridges) bottomLevel d r ω) ω →
      ClockBaseBlocks.hubRel Z ω x y

theorem survival {Z : ℕ} {δ : ℝ≥0}
    {bridges : (j : ℕ) → ℕ → Children j → Sample → Finset (ℕ × ℕ)}
    (hδ' : (δ : ℝ) < 1/2)
    (hb : ∀ r, law positiveRate {ω | ClockBaseBlocks.base Z δ r ω = false} ≤
      ENNReal.ofReal (budget bottomLevel))
    (hu : UpperInputs Z δ bridges) :
    ENNReal.ofReal (3/4) ≤ law positiveRate (Survival.recurrent
      (fun ω t => 0 ∈ process Z ω t)) ∧
    ENNReal.ofReal (3/4) ≤ law positiveRate (Survival.returns (process Z) 0) ∧
    ENNReal.ofReal (3/4) ≤ law positiveRate (ClockEscapeApprox.survivalEvent positiveRate (augmented Z)) := by
  let D := data Z δ bridges
  have hzero (r : ℕ) : blockBad D bottomLevel 0 r =
      {ω | ClockBaseBlocks.base Z δ r ω = false} := by
    ext ω
    change (if ClockBaseBlocks.base Z δ r ω then some (interval bottomLevel r) else none) =
        none ↔ ClockBaseBlocks.base Z δ r ω = false
    cases ClockBaseBlocks.base Z δ r ω <;> simp
  apply survival_uniform D (ClockConcreteSafety.childUnsafe Z) (process Z) 0
    (Filter.Eventually.of_forall (InfiniteMeasure.process_absorbing _ _))
    bottomLevel_ge (ClockBaseBlocks.base_observable Z δ) hu.observable (fun r => by rw [hzero]; exact hb r)
    ?_ (hazard_all Z) hu.link (ClockBaseBlocks.hubRel Z) (ClockBaseBlocks.hub_trans Z)
    (fun _ _ => ClockBaseBlocks.base_chain Z hδ') hu.sound (fun ω t _ => process_reached Z ω t)
  intro d r i k hik
  cases d with
  | zero =>
    simp only [childBad, hzero]
    apply ClockBaseBlocks.aligned_independence Z hδ'
    intro he
    apply hik
    apply Fin.ext
    simpa only [childId, Nat.add_left_cancel_iff] using he
  | succ d => exact hu.sibling _ _ _ _ (Nat.succ_pos _) hik

theorem strict_gap_of_upper
    (h : ∀ (δ : ℝ≥0) (Z : ℕ), 0 < δ → (δ:ℝ) < 1/2 → 0 < Z →
      ∃ bridges, UpperInputs Z δ bridges) :
    ∃ Z, 0 < Z ∧
      ClockEscapeApprox.hubGlobalThreshold (augmented Z) ≤ ENNReal.ofReal (Real.exp (-20)) ∧
      ENNReal.ofReal (Real.exp (-20)) < ENNReal.ofReal (1.02 * Real.exp (-20)) ∧
      ENNReal.ofReal (1.02 * Real.exp (-20)) ≤ ClockEscapeApprox.hubGlobalThreshold (original Z) := by
  obtain ⟨δ, Z, hδ, hδ', hZ, hb, _, _⟩ := ClockBaseBlocks.chosen_base
  obtain ⟨bridges, hu⟩ := h δ Z hδ hδ' hZ
  have hp := (survival hδ' hb hu).2.2
  have hpos : 0 < law positiveRate (ClockEscapeApprox.survivalEvent positiveRate (augmented Z)) :=
    (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 3/4)).trans_le hp
  have hupper : ClockEscapeApprox.hubGlobalThreshold (augmented Z) ≤ (positiveRate : ℝ≥0∞) :=
    sInf_le ⟨positiveRate, rfl, hpos⟩
  refine ⟨Z, hZ, ?_, ?_, ClockEscapeApprox.original_global_lower Z⟩
  · simpa only [← ENNReal.ofReal_coe_nnreal] using hupper
  · exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_pos _).le).mpr
      (by linarith [Real.exp_pos (-20 : ℝ)])
/-- Coordinates with an integer cell lying inside this block. -/
def support (j r : ℕ) : Set (Clock × ℕ) :=
  timeSupport (fun i => (i.2 : ℝ)) j r

/-- On the actual probability space this sanitization changes no cell. Its
pointwise location bounds permit localization even for null samples. -/
def sanitize (ω : Sample) : Sample := fun i =>
  ((ω i).1, fun k => if (ω i).2 k ∈ Ioo (0:ℝ) 1 then (ω i).2 k else 1/2)

theorem sanitize_ae (q : ℝ≥0) : sanitize =ᵐ[law q] id := by
  filter_upwards [all_locations_inside q] with ω hω
  funext i
  exact Prod.ext rfl (funext fun k => if_pos (hω i k))

def LocalMarks (j r : ℕ) (ω ω' : Sample) : Prop :=
  ∀ a x, x ∈ Ioc ((r * L j : ℕ):ℝ) (((r+1) * L j : ℕ):ℝ) →
    ((∃ k, mark a k ω = x) ↔ (∃ k, mark a k ω' = x))

theorem sanitize_local {j r : ℕ} {ω ω' : Sample}
    (he : ∀ i ∈ support j r, ω i = ω' i) :
    LocalMarks j r (sanitize ω) (sanitize ω') := by
  intro a x hx
  have loc (v : Sample) (i : Clock × ℕ) (k : ℕ) :
      (sanitize v i).2 k ∈ Ioo (0:ℝ) 1 := by
    change (if (v i).2 k ∈ Ioo (0:ℝ) 1 then (v i).2 k else 1/2) ∈ _
    split
    · assumption
    · norm_num
  have hcell (v : Sample) (k : ℕ) (hk : mark a k (sanitize v) = x) :
      (a,k.unpair.1) ∈ support j r := by
    unfold mark at hk
    dsimp only at hk
    split at hk
    · have hv := loc v (a,k.unpair.1) k.unpair.2
      have h₁ : r * L j ≤ k.unpair.1 := by
        by_contra! hh
        have hc : ((k.unpair.1:ℕ):ℝ)+1 ≤ ((r * L j : ℕ):ℝ) := by
          exact_mod_cast hh
        linarith [hv.2,hx.1]
      have h₂ : k.unpair.1 < (r+1)*L j := by
        by_contra! hh
        have hc : (((r+1)*L j:ℕ):ℝ) ≤ (k.unpair.1:ℝ) := by exact_mod_cast hh
        linarith [hv.1,hx.2]
      change ((r * L j:ℕ):ℝ) ≤ (k.unpair.1:ℝ) ∧
        (k.unpair.1:ℝ) < (((r+1) * L j:ℕ):ℝ)
      exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
    · have hn : (0:ℝ) ≤ ((r * L j : ℕ):ℝ) := Nat.cast_nonneg _
      linarith [hx.1]
  have hagree (k : ℕ) (hk : (a,k.unpair.1) ∈ support j r) :
      mark a k (sanitize ω) = mark a k (sanitize ω') := by
    have hω := he _ hk
    unfold mark
    simp only [sanitize, hω]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k, (hagree k (hcell ω k hk)).symm.trans hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨k, (hagree k (hcell ω' k hk)).trans hk⟩

theorem local_run {Z : ℕ} {δ : ℝ≥0}
    {bridges : (j : ℕ) → ℕ → Children j → Sample → Finset (ℕ × ℕ)}
    (hδ : (δ:ℝ) < 1/2)
    (hbr : ∀ j r C ω ω', LocalMarks (j+1) r ω ω' → bridges j r C ω = bridges j r C ω') :
    ∀ d r, Fresh.Reads (support (bottomLevel+d) r)
      (fun ω => Hierarchy.run (data Z δ bridges) bottomLevel d r (sanitize ω)) := by
  let E : Data Sample := ⟨fun r ω => ClockBaseBlocks.base Z δ r (sanitize ω),
    fun j r C ω => bridges j r C (sanitize ω)⟩
  have hread := run_reads E bottomLevel support
    (fun j r i => child_support_subset _ j r i) ?_ ?_
  · have he (d r : ℕ) (ω : Sample) :
        Hierarchy.run E bottomLevel d r ω =
          Hierarchy.run (data Z δ bridges) bottomLevel d r (sanitize ω) := by
      induction d generalizing r with
      | zero => rfl
      | succ d ih =>
        rw [run_next, run_next]
        have hC : childRuns E bottomLevel d r ω =
            childRuns (data Z δ bridges) bottomLevel d r (sanitize ω) := by
          funext i
          exact ih _
        rw [hC]
        rfl
    intro d r ω ω' hh
    exact (he d r ω).symm.trans ((hread d r ω ω' hh).trans (he d r ω'))
  · intro r ω ω' he
    have hloc := sanitize_local he
    have hcast : (((r+1) * L bottomLevel : ℕ):ℝ) =
        ((r*L bottomLevel:ℕ):ℝ) + L bottomLevel := by
      rw [Nat.add_mul, Nat.one_mul, Nat.cast_add]
    unfold LocalMarks at hloc
    rw [hcast] at hloc
    have hh := ClockBaseBlocks.local_read Z ((r*L bottomLevel:ℕ):ℝ) hδ hloc
    change ClockBaseBlocks.accepted Z _ δ (sanitize ω) =
      ClockBaseBlocks.accepted Z _ δ (sanitize ω')
    unfold ClockBaseBlocks.accepted
    rw [hh]
  · intro j r C ω ω' he
    exact hbr j r C _ _ (sanitize_local he)

theorem sanitize_measurable : Measurable sanitize := by
  apply measurable_pi_iff.mpr
  intro i
  apply (measurable_fst.comp (measurable_pi_apply i)).prodMk
  apply measurable_pi_iff.mpr
  intro k
  have hm : Measurable fun ω : Sample => (ω i).2 k :=
    (measurable_pi_apply k).comp (measurable_snd.comp (measurable_pi_apply i))
  exact Measurable.ite (hm measurableSet_Ioo) hm measurable_const

def cellSigma (i : Clock × ℕ) : MeasurableSpace Sample :=
  MeasurableSpace.comap (fun ω => ω i) inferInstance

def supportSigma (S : Set (Clock × ℕ)) : MeasurableSpace Sample :=
  ⨆ i ∈ S, cellSigma i

def mask (S : Set (Clock × ℕ)) (ω : Sample) : Sample :=
  fun i => if i ∈ S then ω i else (0, fun _ => 0)

theorem mask_measurable (S : Set (Clock × ℕ)) :
    @Measurable _ _ (supportSigma S) _ (mask S) := by
  apply (@measurable_pi_iff Sample (Clock × ℕ) (fun _ => Cell) (supportSigma S) _ _).mpr
  intro i
  by_cases hi : i ∈ S
  · have hle : cellSigma i ≤ supportSigma S :=
      le_iSup_of_le i (le_iSup (fun _ : i ∈ S => cellSigma i) hi)
    intro t ht
    have hp : @MeasurableSet _ (cellSigma i) ((fun ω : Sample => ω i) ⁻¹' t) :=
      ⟨t, ht, rfl⟩
    simpa [mask, hi] using hle _ hp
  · simp [mask, hi]

theorem measurable_of_reads {α : Type} {f : Sample → α} {S : Set (Clock × ℕ)}
    (hm : Observable f) (hr : Fresh.Reads S f) (a : α) :
    @MeasurableSet _ (supportSigma S) {ω | f ω = a} := by
  have he : {ω | f ω = a} = mask S ⁻¹' {ω | f ω = a} := by
    ext ω
    have h := hr ω (mask S ω) (fun i hi => by simp [mask, hi])
    simp only [mem_setOf_eq, mem_preimage, h]
  rw [he]
  exact (hm a).preimage (mask_measurable S)

theorem sibling_of_local {Z : ℕ} {δ : ℝ≥0}
    {bridges : (j : ℕ) → ℕ → Children j → Sample → Finset (ℕ × ℕ)}
    (hδ : (δ:ℝ) < 1/2)
    (hm : ∀ j r C, Observable (bridges j r C))
    (hbr : ∀ j r C ω ω', LocalMarks (j+1) r ω ω' → bridges j r C ω = bridges j r C ω')
    (d r : ℕ) {i k : Fin (B (bottomLevel+d+1))} (hik : i ≠ k) :
    law positiveRate (childBad (data Z δ bridges) bottomLevel d r i ∩
        childBad (data Z δ bridges) bottomLevel d r k) =
      law positiveRate (childBad (data Z δ bridges) bottomLevel d r i) *
        law positiveRate (childBad (data Z δ bridges) bottomLevel d r k) := by
  let f (a : Fin (B (bottomLevel+d+1))) := Hierarchy.run (data Z δ bridges) bottomLevel d
    (childId (bottomLevel+d) r a)
  let E (a : Fin (B (bottomLevel+d+1))) : Set Sample := {ω | f a (sanitize ω) = none}
  have hE (a : Fin (B (bottomLevel+d+1))) :
      @MeasurableSet _ (supportSigma (support (bottomLevel+d) (childId (bottomLevel+d) r a))) (E a) := by
    have hf : Observable (f a) :=
      observed_run (data Z δ bridges) bottomLevel (ClockBaseBlocks.base_observable Z δ) hm d _
    exact measurable_of_reads (fun b => (hf b).preimage sanitize_measurable)
      (local_run hδ hbr d _) none
  have hi := indep_iSup_of_disjoint (m := cellSigma)
    (fun i => (measurable_pi_apply i).comap_le) (ClockCellVectors.independent_cells positiveRate).iIndep
    (child_support_disjoint (fun a : Clock × ℕ => (a.2:ℝ)) (bottomLevel+d) r hik)
  have hmul := ((indep_iff_forall_indepSet (law positiveRate)).mp hi (E i) (E k) (hE i) (hE k)).measure_inter_eq_mul
  have he (a : Fin (B (bottomLevel+d+1))) :
      E a =ᶠ[ae (law positiveRate)] childBad (data Z δ bridges) bottomLevel d r a := by
    filter_upwards [sanitize_ae positiveRate] with ω hω
    -- Equality of sets almost everywhere is equality of their membership.
    change (f a (sanitize ω) = none) = (f a ω = none)
    rw [hω]
    rfl
  rw [measure_congr (he i), measure_congr (he k)] at hmul
  have hinter : (E i ∩ E k : Set Sample) =ᶠ[ae (law positiveRate)]
      (childBad (data Z δ bridges) bottomLevel d r i ∩
        childBad (data Z δ bridges) bottomLevel d r k : Set Sample) := by
    filter_upwards [he i, he k] with ω h₁ h₂
    exact congrArg₂ And h₁ h₂
  rwa [measure_congr hinter] at hmul

theorem upper_of_local {Z : ℕ} {δ : ℝ≥0}
    {bridges : (j : ℕ) → ℕ → Children j → Sample → Finset (ℕ × ℕ)}
    (hδ : (δ:ℝ) < 1/2)
    (hm : ∀ j r C, Observable (bridges j r C))
    (hbr : ∀ j r C ω ω', LocalMarks (j+1) r ω ω' → bridges j r C ω = bridges j r C ω')
    (hl : ∀ d r i, Transfer.Link (law positiveRate) (bottomLevel+d+1)
      (bridgeBad (data Z δ bridges) (ClockConcreteSafety.childUnsafe Z) bottomLevel d r i))
    (hs : ∀ ω d r x y, x < y →
      (x,y) ∈ bridges (bottomLevel+d) r (childRuns (data Z δ bridges) bottomLevel d r ω) ω →
        ClockBaseBlocks.hubRel Z ω x y) :
    UpperInputs Z δ bridges :=
  ⟨hm, fun d r _ _ _ hik => sibling_of_local hδ hm hbr d r hik, hl, hs⟩

/-- Once a local bridge generator and its link certificate are given, the
actual common-clock inequality holds on connected, bounded-degree graphs
differing by a genuine edge insertion. -/
theorem strict_gap_of_local
    (h : ∀ (δ : ℝ≥0) (Z : ℕ), 0 < δ → (δ:ℝ) < 1/2 → 0 < Z →
      ∃ (bridges : (j : ℕ) → ℕ → Children j → Sample → Finset (ℕ × ℕ)),
        (∀ j r C, Observable (bridges j r C)) ∧
        (∀ j r C ω ω', LocalMarks (j+1) r ω ω' → bridges j r C ω = bridges j r C ω') ∧
        (∀ d r i, Transfer.Link (law positiveRate) (bottomLevel+d+1)
          (bridgeBad (data Z δ bridges) (ClockConcreteSafety.childUnsafe Z) bottomLevel d r i)) ∧
        (∀ ω d r x y, x < y →
          (x,y) ∈ bridges (bottomLevel+d) r (childRuns (data Z δ bridges) bottomLevel d r ω) ω →
            ClockBaseBlocks.hubRel Z ω x y)) :
    ∃ Z, ConnectedG (original Z) ∧ ConnectedG (augmented Z) ∧
      (∃ D, Arms.Bounded (original Z) D) ∧ (∃ D, Arms.Bounded (augmented Z) D) ∧
      original Z < augmented Z ∧
      ClockEscapeApprox.hubGlobalThreshold (augmented Z) ≤ ENNReal.ofReal (Real.exp (-20)) ∧
      ENNReal.ofReal (Real.exp (-20)) < ENNReal.ofReal (1.02 * Real.exp (-20)) ∧
      ENNReal.ofReal (1.02 * Real.exp (-20)) ≤ ClockEscapeApprox.hubGlobalThreshold (original Z) := by
  obtain ⟨Z, _, hU, hS, hL⟩ := strict_gap_of_upper (fun δ Z hδ hδ' hZ => by
    obtain ⟨bridges, ho, hm, hl, hs⟩ := h δ Z hδ hδ' hZ
    exact ⟨bridges, upper_of_local hδ' ho hm hl hs⟩)
  exact ⟨Z, original_connected Z, augmented_connected Z, ⟨_, original_bounded Z⟩,
    ⟨_, augmented_bounded Z⟩, augmented_genuine Z, hU, hS, hL⟩

open InfinitePath in
theorem reach_of_local {G : Graph} {M N : Marks} {lo hi : ℝ}
    (hr : ∀ v x, x ∈ Ioc lo hi → (x ∈ M.recover v ↔ x ∈ N.recover v))
    (ha : ∀ u v x, x ∈ Ioc lo hi → (x ∈ M.arrow u v ↔ x ∈ N.arrow u v))
    {u v : ℕ} {s t : ℝ} {k : ℕ} (h : Reach G M u s v t k) :
    lo ≤ s → t ≤ hi → Reach G N u s v t k := by
  induction h with
  | @stay u s t hst hc =>
    intro hs ht
    exact .stay hst (fun x hx hxt => hc x ((hr u x ⟨hs.trans_lt hxt.1, hxt.2.trans ht⟩).mpr hx) hxt)
  | @send u s v a z t k hsa hadj ha' hc htail ih =>
    intro hs ht
    have hat := (reach_time htail).trans ht
    exact .send hsa hadj ((ha u v a ⟨hs.trans_lt hsa, hat⟩).mp ha')
      (fun x hx hxt => hc x ((hr u x ⟨hs.trans_lt hxt.1, hxt.2.trans hat⟩).mpr hx) hxt)
      (ih (hs.trans hsa.le) ht)

theorem relation_of_local {Z j r u v : ℕ} {ω ω' : Sample} (h : LocalMarks j r ω ω')
    (hu : r * L j ≤ u) (hv : v ≤ (r+1) * L j)
    (hs : ClockBaseBlocks.hubRel Z ω u v) : ClockBaseBlocks.hubRel Z ω' u v := by
  obtain ⟨k,hk⟩ := hs
  exact ⟨k, reach_of_local
    (M := InfiniteMeasurable.marks enumeration ω)
    (N := InfiniteMeasurable.marks enumeration ω')
    (fun a x hx => h (.inl a) x hx) (fun a b x hx => h (.inr (a,b)) x hx) hk (by exact_mod_cast hu) (by exact_mod_cast hv)⟩

/-- Exhaustive fallback roster. Although measurable and local in time,
it reads unrestricted clock labels. It is NOT a fresh-adaptive roster:
conditioning on its child lists does not give independence of future
levels' clock queries. Use a restricted roster for that argument. -/
def actualBridges (Z j r : ℕ) (_ : Children j) (ω : Sample) : Finset (ℕ × ℕ) :=
  ((interval (j+1) r).product (interval (j+1) r)).filter
    (fun p => p.1 < p.2 ∧ ClockBaseBlocks.hubRel Z ω p.1 p.2)

theorem actual_sound (Z j r : ℕ) (C : Children j) (ω : Sample) {u v : ℕ}
    (h : (u,v) ∈ actualBridges Z j r C ω) : ClockBaseBlocks.hubRel Z ω u v :=
  (Finset.mem_filter.mp h).2.2

theorem actual_local (Z j r : ℕ) (C : Children j) (ω ω' : Sample)
    (h : LocalMarks (j+1) r ω ω') : actualBridges Z j r C ω = actualBridges Z j r C ω' := by
  ext p
  rcases p with ⟨u,v⟩
  simp only [actualBridges, Finset.mem_filter, Finset.mem_product]
  let p : ℕ × ℕ := (u,v)
  have hgo {ω ω' : Sample} (hh : LocalMarks (j+1) r ω ω')
      (hp : (p.1 ∈ interval (j+1) r ∧ p.2 ∈ interval (j+1) r) ∧
        p.1 < p.2 ∧ ClockBaseBlocks.hubRel Z ω p.1 p.2) :
      (p.1 ∈ interval (j+1) r ∧ p.2 ∈ interval (j+1) r) ∧
        p.1 < p.2 ∧ ClockBaseBlocks.hubRel Z ω' p.1 p.2 := by
    have hu := (Finset.mem_Ico.mp hp.1.1).1
    have hv := (Finset.mem_Ico.mp hp.1.2).2.le
    exact ⟨hp.1,hp.2.1,relation_of_local hh hu hv hp.2.2⟩
  constructor
  · intro hp
    obtain ⟨huv,hlt,hrel⟩ := hgo h ⟨Finset.mem_product.mp hp.1,hp.2⟩
    exact ⟨Finset.mem_product.mpr huv,hlt,hrel⟩
  · intro hp
    obtain ⟨huv,hlt,hrel⟩ := hgo (fun a x hx => (h a x hx).symm)
      ⟨Finset.mem_product.mp hp.1,hp.2⟩
    exact ⟨Finset.mem_product.mpr huv,hlt,hrel⟩

theorem hubRel_measurable (Z u v : ℕ) :
    MeasurableSet {ω | ClockBaseBlocks.hubRel Z ω u v} := by
  unfold ClockBaseBlocks.hubRel
  rw [setOf_exists]
  exact MeasurableSet.iUnion fun k => InfiniteMeasurable.measurable_reach enumeration
    (augmented Z) k 0 0 measurable_const measurable_const

theorem actual_observable (Z j r : ℕ) (C : Children j) :
    Observable (actualBridges Z j r C) := by
  intro T
  rw [show {ω | actualBridges Z j r C ω = T} =
      ⋂ p : ℕ × ℕ, {ω | p ∈ actualBridges Z j r C ω ↔ p ∈ T} by
    ext ω
    simp only [mem_setOf_eq, mem_iInter, Finset.ext_iff]]
  refine MeasurableSet.iInter fun p => ?_
  have hm : MeasurableSet {ω | p ∈ actualBridges Z j r C ω} := by
    by_cases h : p ∈ (interval (j+1) r).product (interval (j+1) r) ∧ p.1 < p.2
    · simpa only [actualBridges, Finset.mem_filter, h.1, h.2, true_and] using
        hubRel_measurable Z p.1 p.2
    · have hf (ω : Sample) : p ∉ actualBridges Z j r C ω := fun hi =>
        h ⟨(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2.1⟩
      simp only [hf, setOf_false, MeasurableSet.empty]
  by_cases h : p ∈ T
  · simpa only [h, iff_true] using hm
  · simpa only [h, iff_false] using hm.compl

theorem bad_uniform_of_link_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (D : Data Ω) (U : HierarchyUniform.Unsafe Ω) {J : ℕ}
    (hJ : 1000000000000 ≤ J)
    (hb : ∀ r, μ (blockBad D J 0 r) ≤ ENNReal.ofReal (budget J))
    (hi : ∀ d r i k, i ≠ k → μ (childBad D J d r i ∩ childBad D J d r k) =
      μ (childBad D J d r i) * μ (childBad D J d r k))
    (hh : ∀ d r i, Transfer.Hazard μ (J+d+1) (L (J+d)) (hazard U (J+d) r i))
    (hl : ∀ d r i, μ (bridgeBad D U J d r i) ≤
      ENNReal.ofReal (Real.exp (-(Count.level (J+d+1):ℝ)/5))) :
    ∀ d r, μ (blockBad D J d r) ≤ ENNReal.ofReal (budget (J+d)) := by
  intro d
  induction d with
  | zero => exact hb
  | succ d ih =>
    intro r
    let j := J+d
    have hj : 14000 ≤ j := by dsimp [j]; omega
    have he := Union.parent_failure (μ:=μ) (j:=j) (n:=Count.level (j+1))
      (p:=budget j) (childBad D J d r) (hazard U j r) (bridgeBad D U J d r)
      (blockBad D J (d+1) r) (fun i => ih (childId j r i)) (hi d r)
      (fun i => by
        simpa only [Nat.cast_add, Nat.cast_one] using
          Transfer.hazard_bound (by omega : 10 ≤ j+1) (hh d r i))
      (hl d r)
      (Real.exp_pos _).le (fun ω hω => cover D U J d r (by omega) hω)
    have hs := Recurrence.step hj (Count.level_upper (j+1))
      (Real.exp_pos _).le (le_refl (budget j))
    have hf := ENNReal.ofReal_le_ofReal (he.trans hs)
    rw [ENNReal.ofReal_toReal (measure_ne_top μ _)] at hf
    simpa only [j, Nat.add_assoc] using hf

theorem survival_uniform_of_link_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (D : Data Ω) (U : HierarchyUniform.Unsafe Ω)
    (X : Survival.Path Ω) (v : ℕ) (ha : ∀ᵐ ω ∂μ, Survival.absorbing X ω)
    {J : ℕ} (hJ : 1000000000000 ≤ J)
    (hmBase : ∀ r, Observable (D.base r))
    (hmLink : ∀ j r C, Observable (D.bridges j r C))
    (hb : ∀ r, μ (blockBad D J 0 r) ≤ ENNReal.ofReal (budget J))
    (hi : ∀ d r i k, i ≠ k → μ (childBad D J d r i ∩ childBad D J d r k) =
      μ (childBad D J d r i) * μ (childBad D J d r k))
    (hh : ∀ d r i, Transfer.Hazard μ (J+d+1) (L (J+d)) (hazard U (J+d) r i))
    (hl : ∀ d r i, μ (bridgeBad D U J d r i) ≤
      ENNReal.ofReal (Real.exp (-(Count.level (J+d+1):ℝ)/5)))
    (R : Ω → ℕ → ℕ → Prop) (htrans : ∀ ω, Transitive (R ω))
    (hbaseSound : ∀ ω r, D.base r ω = true → Stitch.Chain (R ω) (interval J r))
    (hbridgeSound : ∀ ω d r x y, x < y →
      (x,y) ∈ D.bridges (J+d) r (childRuns D J d r ω) ω → R ω x y)
    (hreach : ∀ ω t, 0 < t → R ω 0 t → v ∈ X ω t) :
    ENNReal.ofReal (3/4) ≤ μ (Survival.recurrent (fun ω j => v ∈ X ω j)) ∧
    ENNReal.ofReal (3/4) ≤ μ (Survival.returns X v) ∧ ENNReal.ofReal (3/4) ≤ μ (Survival.alive X) := by
  have hbudget := bad_uniform_of_link_bound D U hJ hb hi hh hl
  let good : ℕ → Set Ω := fun d => (blockBad D J d 0)ᶜ
  let roster : ℕ → Ω → Finset ℕ := fun d ω => anchors (Hierarchy.run D J d 0 ω)
  have hgood : ∀ d, MeasurableSet (good d) :=
    fun d => (observed_run D J hmBase hmLink d 0 none).compl
  have hn : ∀ d, μ (good d)ᶜ ≤ ENNReal.ofReal (Real.exp (-4*((J:ℝ)+d))) := by
    intro d
    simpa only [good, compl_compl, budget, Nat.cast_add] using hbudget d 0
  have hr := Survival.local_survival μ good hgood (by omega : 1 ≤ J) hn
    (fun d => L (J+d)) roster (fun ω j => v ∈ X ω j)
    (fun d => Survival.length_grows (J+d))
    (fun ω hω => run_zero D J ω hω)
    (fun d ω _ hω hzero => run_keep D J d ω hω hzero)
    (fun d ω hω => (Union.floor_dense (by omega : 14000 ≤ J) (Nat.le_add_right J d)).trans
      (Nat.mul_le_mul_left 2 (run_count D J d 0 ω hω)))
    (fun d ω _ hzero t hmem ht => hreach ω t ht
      (run_chain D J ω (htrans ω) (hbaseSound ω) (hbridgeSound ω) d 0 0 hzero t hmem ht))
  have hp := hr.trans (measure_mono (Survival.integer_returns X v))
  refine ⟨hr, hp, hp.trans (measure_mono_ae ?_)⟩
  filter_upwards [ha] with ω hω
  exact Survival.alive_of_returns X v ω hω

theorem survival_of_local_link_bound {Z : ℕ} {δ : ℝ≥0}
    {bridges : (j : ℕ) → ℕ → Children j → Sample → Finset (ℕ × ℕ)}
    (hδ : (δ:ℝ) < 1/2)
    (hb : ∀ r, law positiveRate {ω | ClockBaseBlocks.base Z δ r ω = false} ≤
      ENNReal.ofReal (budget bottomLevel))
    (ho : ∀ j r C, Observable (bridges j r C))
    (hm : ∀ j r C ω ω', LocalMarks (j+1) r ω ω' → bridges j r C ω = bridges j r C ω')
    (hs : ∀ ω d r x y, x < y →
      (x,y) ∈ bridges (bottomLevel+d) r (childRuns (data Z δ bridges) bottomLevel d r ω) ω →
        ClockBaseBlocks.hubRel Z ω x y)
    (hl : ∀ d r i, law positiveRate
      (bridgeBad (data Z δ bridges) (ClockConcreteSafety.childUnsafe Z) bottomLevel d r i) ≤
      ENNReal.ofReal (Real.exp (-(Count.level (bottomLevel+d+1):ℝ)/5))) :
    ENNReal.ofReal (3/4) ≤ law positiveRate (ClockEscapeApprox.survivalEvent positiveRate (augmented Z)) := by
  let D := data Z δ bridges
  have hzero (r : ℕ) : blockBad D bottomLevel 0 r =
      {ω | ClockBaseBlocks.base Z δ r ω = false} := by
    ext ω
    change (if ClockBaseBlocks.base Z δ r ω then some (interval bottomLevel r) else none) =
        none ↔ ClockBaseBlocks.base Z δ r ω = false
    cases ClockBaseBlocks.base Z δ r ω <;> simp
  exact (survival_uniform_of_link_bound D (ClockConcreteSafety.childUnsafe Z) (process Z) 0
    (Filter.Eventually.of_forall (InfiniteMeasure.process_absorbing _ _))
    bottomLevel_ge (ClockBaseBlocks.base_observable Z δ) ho
    (fun r => by rw [hzero]; exact hb r)
    (fun d r _ _ hik => sibling_of_local hδ ho hm d r hik)
    (hazard_all Z) hl (ClockBaseBlocks.hubRel Z) (ClockBaseBlocks.hub_trans Z)
    (fun _ _ => ClockBaseBlocks.base_chain Z hδ) hs
    (fun ω t _ => process_reached Z ω t)).2.2

/-- Final deterministic and probabilistic assembly. The numerical link
bound can be proved via a restriction with fresh higher-level clocks and
an almost-sure observation agreement; no abstract Link witness is needed. -/
theorem gap_of_local_link_bound
    (h : ∀ (δ : ℝ≥0) (Z : ℕ), 0 < δ → (δ:ℝ) < 1/2 → 0 < Z →
      ∃ (bridges : (j : ℕ) → ℕ → Children j → Sample → Finset (ℕ × ℕ)),
        (∀ j r C, Observable (bridges j r C)) ∧
        (∀ j r C ω ω', LocalMarks (j+1) r ω ω' → bridges j r C ω = bridges j r C ω') ∧
        (∀ ω d r x y, x < y →
          (x,y) ∈ bridges (bottomLevel+d) r (childRuns (data Z δ bridges) bottomLevel d r ω) ω →
            ClockBaseBlocks.hubRel Z ω x y) ∧
        (∀ d r i, law positiveRate
          (bridgeBad (data Z δ bridges) (ClockConcreteSafety.childUnsafe Z) bottomLevel d r i) ≤
          ENNReal.ofReal (Real.exp (-(Count.level (bottomLevel+d+1):ℝ)/5)))) :
    ∃ Z, ConnectedG (original Z) ∧ ConnectedG (augmented Z) ∧
      (∃ D, Arms.Bounded (original Z) D) ∧ (∃ D, Arms.Bounded (augmented Z) D) ∧
      original Z < augmented Z ∧
      ClockEscapeApprox.hubGlobalThreshold (augmented Z) ≤ ENNReal.ofReal (Real.exp (-20)) ∧
      ENNReal.ofReal (Real.exp (-20)) < ENNReal.ofReal (1.02 * Real.exp (-20)) ∧
      ENNReal.ofReal (1.02 * Real.exp (-20)) ≤ ClockEscapeApprox.hubGlobalThreshold (original Z) := by
  obtain ⟨δ, Z, hδ, hδ', hZ, hb, _, _⟩ := ClockBaseBlocks.chosen_base
  obtain ⟨bridges, ho, hm, hs, hl⟩ := h δ Z hδ hδ' hZ
  have hp := survival_of_local_link_bound hδ' hb ho hm hs hl
  have hpos : 0 < law positiveRate (ClockEscapeApprox.survivalEvent positiveRate (augmented Z)) :=
    (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 3/4)).trans_le hp
  have hupper : ClockEscapeApprox.hubGlobalThreshold (augmented Z) ≤ (positiveRate : ℝ≥0∞) :=
    sInf_le ⟨positiveRate, rfl, hpos⟩
  refine ⟨Z, original_connected Z, augmented_connected Z, ⟨_, original_bounded Z⟩,
    ⟨_, augmented_bounded Z⟩, augmented_genuine Z, ?_, ?_, ClockEscapeApprox.original_global_lower Z⟩
  · simpa only [← ENNReal.ofReal_coe_nnreal] using hupper
  · exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_pos _).le).mpr
      (by linarith [Real.exp_pos (-20 : ℝ)])

/-- A static mask specifies clock labels and time regions a level is
permitted to inspect. Neither the sample nor the chosen child lists
determine the mask. Disabled marks become unused time-zero dummies. -/
def maskedMark (A : Clock → Set ℝ) (a : Clock) (k : ℕ) (ω : Sample) : ℝ :=
  if mark a k ω ∈ A a then mark a k ω else 0

def maskedEnumeration (A : Clock → Set ℝ) (hA : ∀ a, MeasurableSet (A a)) :
    InfiniteMeasurable.Enumeration Sample where
  recover a := maskedMark A (.inl a)
  arrow a b := maskedMark A (.inr (a,b))
  measurable_recover _ _ := Measurable.ite (measurable_mark _ _ (hA _)) (measurable_mark _ _) measurable_const
  measurable_arrow _ _ _ := Measurable.ite (measurable_mark _ _ (hA _)) (measurable_mark _ _) measurable_const

theorem masked_mem {A : Clock → Set ℝ} {a : Clock} {ω : Sample} {x : ℝ} (hx : 0 < x) :
    (∃ k, maskedMark A a k ω = x) ↔ x ∈ A a ∧ ∃ k, mark a k ω = x := by
  constructor
  · rintro ⟨k,hk⟩
    unfold maskedMark at hk
    split at hk
    · exact ⟨hk ▸ ‹mark a k ω ∈ A a›, k, hk⟩
    · linarith
  · rintro ⟨ha,k,hk⟩
    exact ⟨k, if_pos (hk.symm ▸ ha) |>.trans hk⟩

def maskedRel (Z : ℕ) (A : Clock → Set ℝ) (hA : ∀ a, MeasurableSet (A a))
    (ω : Sample) (u v : ℕ) : Prop :=
  ∃ k, InfinitePath.Reach (augmented Z) (InfiniteMeasurable.marks (maskedEnumeration A hA) ω)
    0 u 0 v k

theorem maskedRel_measurable (Z : ℕ) {A : Clock → Set ℝ} (hA : ∀ a, MeasurableSet (A a)) (u v : ℕ) :
    MeasurableSet {ω | maskedRel Z A hA ω u v} := by
  unfold maskedRel
  rw [setOf_exists]
  exact MeasurableSet.iUnion fun k => InfiniteMeasurable.measurable_reach (maskedEnumeration A hA)
    (augmented Z) k 0 0 measurable_const measurable_const

open InfinitePath in
theorem reach_of_submarks {G : Graph} {M N : Marks} {u v : ℕ} {s t : ℝ} {k : ℕ}
    (h : Reach G M u s v t k)
    (hr : ∀ w x, s < x → x ≤ t → x ∈ N.recover w → x ∈ M.recover w)
    (ha : ∀ w z x, s < x → x ≤ t → x ∈ M.arrow w z → x ∈ N.arrow w z) :
    Reach G N u s v t k := by
  induction h with
  | stay hst hc => exact .stay hst (fun x hx he => hc x (hr _ x he.1 he.2 hx) he)
  | send hsa hadj hmark hc ht ih =>
    exact .send hsa hadj (ha _ _ _ hsa (reach_time ht) hmark)
      (fun x hx he => hc x (hr _ x he.1 (he.2.trans (reach_time ht)) hx) he)
      (ih (fun _ _ hx => hr _ _ (hsa.trans hx)) (fun _ _ _ hx => ha _ _ _ (hsa.trans hx)))

/-- Soundness requires retaining every recovery mark relevant to a path.
Arrows may be freely suppressed. A restricted comparison can instead
prove soundness for individual path witnesses to avoid measuring all recoveries. -/
theorem masked_sound (Z : ℕ) {A : Clock → Set ℝ} (hA : ∀ a, MeasurableSet (A a))
    (hRec : ∀ v x, 0 < x → x ∈ A (.inl v)) {ω : Sample} {u v : ℕ} :
    maskedRel Z A hA ω u v → ClockBaseBlocks.hubRel Z ω u v := by
  rintro ⟨k,hk⟩
  refine ⟨k, reach_of_submarks hk ?_ ?_⟩
  · intro w x hx ht hm
    have hx' : 0 < x := (Nat.cast_nonneg u).trans_lt hx
    exact masked_mem hx' |>.mpr ⟨hRec _ _ hx', hm⟩
  · intro w z x hx ht hm
    have hx' : 0 < x := (Nat.cast_nonneg u).trans_lt hx
    exact (masked_mem hx').mp hm |>.2

/-- Reject edges incident to disabled vertices, retaining original labels. -/
def vertexRestricted (G : Graph) (P : Set ℕ) : Graph where
  Adj u v := G.Adj u v ∧ u ∈ P ∧ v ∈ P
  symm := fun _ _ h => ⟨G.symm h.1,h.2.2,h.2.1⟩
  loopless := fun _ h => G.loopless _ h.1

open InfinitePath in
theorem restricted_reach_sound {G : Graph} {P : Set ℕ} {M N : Marks}
    {u v : ℕ} {s t : ℝ} {k : ℕ}
    (h : Reach (vertexRestricted G P) M u s v t k) (hu : u ∈ P)
    (hr : ∀ w ∈ P, ∀ x, s < x → x ≤ t → x ∈ N.recover w → x ∈ M.recover w)
    (ha : ∀ w z x, s < x → x ≤ t → x ∈ M.arrow w z → x ∈ N.arrow w z) :
    Reach G N u s v t k := by
  induction h with
  | stay hst hc => exact .stay hst (fun x hx he => hc x (hr _ hu x he.1 he.2 hx) he)
  | send hsa hadj hmark hc ht ih =>
    exact .send hsa hadj.1 (ha _ _ _ hsa (reach_time ht) hmark)
      (fun x hx he => hc x (hr _ hu x he.1 (he.2.trans (reach_time ht)) hx) he)
      (ih hadj.2.2 (fun w hw x hx => hr w hw x (hsa.trans hx)) (fun _ _ _ hx => ha _ _ _ (hsa.trans hx)))

/-- Both the vertex cut and the clock/time mask may depend on the level.
The hub is retained, and every recovery at an enabled vertex is retained. -/
structure BridgeMask where
  vertices : ℕ → Set ℕ
  keepsHub : ∀ j, 0 ∈ vertices j
  marks : ℕ → Clock → Set ℝ
  observable : ∀ j a, MeasurableSet (marks j a)
  recover : ∀ j v, v ∈ vertices j → ∀ t, 0 < t → t ∈ marks j (.inl v)

def maskedHub (Z : ℕ) (K : BridgeMask) (j : ℕ) (ω : Sample) (u v : ℕ) : Prop :=
  ∃ k, InfinitePath.Reach (vertexRestricted (augmented Z) (K.vertices j))
    (InfiniteMeasurable.marks (maskedEnumeration (K.marks j) (K.observable j)) ω) 0 u 0 v k

theorem maskedHub_measurable (Z : ℕ) (K : BridgeMask) (j u v : ℕ) :
    MeasurableSet {ω | maskedHub Z K j ω u v} := by
  unfold maskedHub
  rw [setOf_exists]
  exact MeasurableSet.iUnion fun k =>
    InfiniteMeasurable.measurable_reach (maskedEnumeration (K.marks j) (K.observable j))
      (vertexRestricted (augmented Z) (K.vertices j)) k 0 0 measurable_const measurable_const

theorem maskedHub_sound (Z : ℕ) (K : BridgeMask) (j : ℕ) {ω : Sample} {u v : ℕ} :
    maskedHub Z K j ω u v → ClockBaseBlocks.hubRel Z ω u v := by
  rintro ⟨k,hk⟩
  refine ⟨k, restricted_reach_sound hk (K.keepsHub j) ?_ ?_⟩
  · intro w hw x hx ht hm
    have hx' : 0 < x := (Nat.cast_nonneg u).trans_lt hx
    exact masked_mem hx' |>.mpr ⟨K.recover j w hw _ hx', hm⟩
  · intro w z x hx ht hm
    have hx' : 0 < x := (Nat.cast_nonneg u).trans_lt hx
    exact (masked_mem hx').mp hm |>.2

/-- Restricted clock agreement suffices: unmasked points are never needed. -/
theorem maskedHub_local (Z : ℕ) (K : BridgeMask) (j r : ℕ) {ω ω' : Sample} {u v : ℕ}
    (hu : r * L (j+1) ≤ u) (hv : v ≤ (r+1) * L (j+1))
    (h : ∀ a x, x ∈ Ioc ((r * L (j+1) : ℕ):ℝ) (((r+1) * L (j+1) : ℕ):ℝ) →
      x ∈ K.marks j a → ((∃ k, mark a k ω = x) ↔ ∃ k, mark a k ω' = x))
    (hs : maskedHub Z K j ω u v) : maskedHub Z K j ω' u v := by
  have hcast : (0:ℝ) ≤ ((r * L (j+1) : ℕ):ℝ) := Nat.cast_nonneg _
  have he (a : Clock) (x : ℝ) (hx : x ∈ Ioc ((r * L (j+1) : ℕ):ℝ)
      (((r+1) * L (j+1) : ℕ):ℝ)) :
      (∃ k, maskedMark (K.marks j) a k ω = x) ↔
        ∃ k, maskedMark (K.marks j) a k ω' = x := by
    rw [masked_mem (hcast.trans_lt hx.1),masked_mem (hcast.trans_lt hx.1)]
    exact and_congr_right (h a x hx)
  obtain ⟨k,hk⟩ := hs
  exact ⟨k, reach_of_local
    (M := InfiniteMeasurable.marks (maskedEnumeration (K.marks j) (K.observable j)) ω)
    (N := InfiniteMeasurable.marks (maskedEnumeration (K.marks j) (K.observable j)) ω')
    (fun a x hx => he (.inl a) x hx) (fun a b x hx => he (.inr (a,b)) x hx)
    hk (by exact_mod_cast hu) (by exact_mod_cast hv)⟩

def maskedBridges (Z : ℕ) (K : BridgeMask) (j r : ℕ) (_ : Children j) (ω : Sample) : Finset (ℕ × ℕ) :=
  ((interval (j+1) r).product (interval (j+1) r)).filter
    (fun p => p.1 < p.2 ∧ maskedHub Z K j ω p.1 p.2)

theorem maskedBridges_sound (Z : ℕ) (K : BridgeMask) (j r : ℕ) (C : Children j) (ω : Sample) {u v : ℕ}
    (h : (u,v) ∈ maskedBridges Z K j r C ω) : ClockBaseBlocks.hubRel Z ω u v :=
  maskedHub_sound Z K j (Finset.mem_filter.mp h).2.2

theorem maskedBridges_read (Z : ℕ) (K : BridgeMask) (j r : ℕ) (C : Children j) (ω ω' : Sample)
    (h : (∀ a x, x ∈ Ioc ((r * L (j+1) : ℕ):ℝ) (((r+1) * L (j+1) : ℕ):ℝ) →
        x ∈ K.marks j a → ((∃ k, mark a k ω = x) ↔ ∃ k, mark a k ω' = x))) : maskedBridges Z K j r C ω = maskedBridges Z K j r C ω' := by
  ext p
  rcases p with ⟨u,v⟩
  simp only [maskedBridges, Finset.mem_filter, Finset.mem_product]
  let p : ℕ × ℕ := (u,v)
  have hgo {ω ω' : Sample} (hh : (∀ a x, x ∈ Ioc ((r * L (j+1) : ℕ):ℝ) (((r+1) * L (j+1) : ℕ):ℝ) →
        x ∈ K.marks j a → ((∃ k, mark a k ω = x) ↔ ∃ k, mark a k ω' = x)))
      (hp : (p.1 ∈ interval (j+1) r ∧ p.2 ∈ interval (j+1) r) ∧
        p.1 < p.2 ∧ maskedHub Z K j ω p.1 p.2) :
      (p.1 ∈ interval (j+1) r ∧ p.2 ∈ interval (j+1) r) ∧
        p.1 < p.2 ∧ maskedHub Z K j ω' p.1 p.2 := by
    have hu := (Finset.mem_Ico.mp hp.1.1).1
    have hv := (Finset.mem_Ico.mp hp.1.2).2.le
    exact ⟨hp.1,hp.2.1,maskedHub_local Z K j r hu hv hh hp.2.2⟩
  constructor
  · intro hp
    obtain ⟨huv,hlt,hrel⟩ := hgo h ⟨Finset.mem_product.mp hp.1,hp.2⟩
    exact ⟨Finset.mem_product.mpr huv,hlt,hrel⟩
  · intro hp
    obtain ⟨huv,hlt,hrel⟩ := hgo (fun a x hx ha => (h a x hx ha).symm)
      ⟨Finset.mem_product.mp hp.1,hp.2⟩
    exact ⟨Finset.mem_product.mpr huv,hlt,hrel⟩

theorem maskedBridges_local (Z : ℕ) (K : BridgeMask) (j r : ℕ) (C : Children j)
    (ω ω' : Sample) (h : LocalMarks (j+1) r ω ω') :
    maskedBridges Z K j r C ω = maskedBridges Z K j r C ω' :=
  maskedBridges_read Z K j r C ω ω' (fun a x hx _ => h a x hx)

theorem maskedBridges_observable (Z : ℕ) (K : BridgeMask) (j r : ℕ) (C : Children j) :
    Observable (maskedBridges Z K j r C) := by
  intro T
  rw [show {ω | maskedBridges Z K j r C ω = T} =
      ⋂ p : ℕ × ℕ, {ω | p ∈ maskedBridges Z K j r C ω ↔ p ∈ T} by
    ext ω
    simp only [mem_setOf_eq, mem_iInter, Finset.ext_iff]]
  refine MeasurableSet.iInter fun p => ?_
  have hm : MeasurableSet {ω | p ∈ maskedBridges Z K j r C ω} := by
    by_cases h : p ∈ (interval (j+1) r).product (interval (j+1) r) ∧ p.1 < p.2
    · simpa only [maskedBridges, Finset.mem_filter, h.1, h.2, true_and] using
        maskedHub_measurable Z K j p.1 p.2
    · have hf (ω : Sample) : p ∉ maskedBridges Z K j r C ω := fun hi =>
        h ⟨(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2.1⟩
      simp only [hf, setOf_false, MeasurableSet.empty]
  by_cases h : p ∈ T
  · simpa only [h, iff_true] using hm
  · simpa only [h, iff_false] using hm.compl

end PS.ClockSurvivalAssembly
