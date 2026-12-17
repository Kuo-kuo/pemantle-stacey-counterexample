import PS.ClockSpace

/-! Distinctness of genuine clock points on the common sample space. -/
namespace PS.ClockNoTies
open PS.ClockSpace Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

variable {I T : Type*} [MeasurableSpace T]

theorem two_cylinder (μ : Measure (I → T)) (ν : I → Measure T)
    (hc : ∀ (s : Finset I) (F : I → Set T), (∀ i ∈ s, MeasurableSet (F i)) →
      μ (Set.pi (↑s : Set I) F) = ∏ i ∈ s, ν i (F i))
    {i j : I} (hij : i ≠ j) {A B : Set T} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ {ω | ω i ∈ A ∧ ω j ∈ B} = ν i A * ν j B := by
  classical
  let F (k : I) := if k = j then B else A
  have hF (k : I) : MeasurableSet (F k) := by
    by_cases hk : k = j <;> simp [F,hk,hA,hB]
  have he : Set.pi (↑({i,j} : Finset I) : Set I) F = {ω | ω i ∈ A ∧ ω j ∈ B} := by
    ext ω
    simp only [Set.mem_pi, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · intro h
      exact ⟨by simpa [F,hij] using h i (Or.inl rfl), by simpa [F] using h j (Or.inr rfl)⟩
    · rintro ⟨ha,hb⟩ k (rfl | rfl)
      · simpa [F,hij] using ha
      · simpa [F] using hb
  rw [←he, hc _ F (fun k _ => hF k)]
  simp [F,hij]

theorem location_marginal (k : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    locations {q | q k ∈ A} = uniform A := by
  have h : Set.pi (↑({k} : Finset ℕ) : Set ℕ) (fun _ => A) = {q : ℕ → ℝ | q k ∈ A} := by
    ext q
    simp [Set.mem_pi]
  rw [← h, location_cylinder _ _ (fun _ _ => hA)]
  simp

theorem cell_snd (r : ℝ≥0) (i : Clock × ℕ) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
    law r {ω | (ω i).2 ∈ A} = locations A := by
  let B := (univ : Set ℕ) ×ˢ A
  have h : Set.pi (↑({i} : Finset (Clock × ℕ)) : Set (Clock × ℕ)) (fun _ => B)
      = {ω : Sample | (ω i).2 ∈ A} := by
    ext ω
    simp [B, Set.mem_pi]
  rw [←h, cell_cylinder _ _ _ (fun _ _ => MeasurableSet.univ.prod hA)]
  simp [B, cellLaw, Measure.prod_prod]

def slot (i : (Clock × ℕ) × ℕ) (ω : Sample) : ℝ := (ω i.1).2 i.2

theorem slot_measurable (i : (Clock × ℕ) × ℕ) : Measurable (slot i) :=
  (measurable_pi_apply _).comp (measurable_snd.comp (measurable_pi_apply _))

theorem slot_marginal (r : ℝ≥0) (i : (Clock × ℕ) × ℕ) {A : Set ℝ}
    (hA : MeasurableSet A) : law r {ω | slot i ω ∈ A} = uniform A := by
  exact (cell_snd r i.1 ((measurable_pi_apply i.2) hA)).trans (location_marginal i.2 hA)

theorem slot_map (r : ℝ≥0) (i : (Clock × ℕ) × ℕ) :
    Measure.map (slot i) (law r) = uniform := by
  ext A hA
  rw [Measure.map_apply (slot_measurable i) hA]
  exact slot_marginal r i hA

theorem pair_slots_rectangle (r : ℝ≥0) {i j : (Clock × ℕ) × ℕ} (hij : i ≠ j)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    law r {ω | slot i ω ∈ A ∧ slot j ω ∈ B} = uniform A * uniform B := by
  classical
  obtain ⟨i,k⟩ := i
  obtain ⟨j,l⟩ := j
  by_cases h : i = j
  · subst j
    have hk : k ≠ l := fun h => hij (congrArg (Prod.mk i) h)
    have hs : MeasurableSet {q : ℕ → ℝ | q k ∈ A ∧ q l ∈ B} :=
      ((measurable_pi_apply k) hA).inter ((measurable_pi_apply l) hB)
    exact (cell_snd r i hs).trans
      (two_cylinder locations (fun _ => uniform) location_cylinder hk hA hB)
  · let C : Set (ℕ → ℝ) := {q | q k ∈ A}
    let D : Set (ℕ → ℝ) := {q | q l ∈ B}
    have hC : MeasurableSet C := (measurable_pi_apply k) hA
    have hD : MeasurableSet D := (measurable_pi_apply l) hB
    have he : {ω : Sample | slot (i,k) ω ∈ A ∧ slot (j,l) ω ∈ B} =
        {ω : Sample | ω i ∈ (univ : Set ℕ) ×ˢ C ∧ ω j ∈ (univ : Set ℕ) ×ˢ D} := by
      ext ω
      simp [C,D,slot]
    rw [he, two_cylinder (law r) (fun c => cellLaw (rate r c.1)) (cell_cylinder r) h
          (MeasurableSet.univ.prod hC) (MeasurableSet.univ.prod hD)]
    simp [cellLaw, Measure.prod_prod, C, D, location_marginal _ hA, location_marginal _ hB]

theorem pair_slots_map (r : ℝ≥0) {i j : (Clock × ℕ) × ℕ} (hij : i ≠ j) :
    Measure.map (fun ω => (slot i ω,slot j ω)) (law r) = uniform.prod uniform := by
  symm
  apply Measure.prod_eq
  intro A B hA hB
  rw [Measure.map_apply ((slot_measurable i).prodMk (slot_measurable j)) (hA.prod hB)]
  exact pair_slots_rectangle r hij hA hB

theorem uniform_singleton (t : ℝ) : uniform {t} = 0 := by
  rw [uniform, Measure.restrict_apply (measurableSet_singleton _)]
  exact le_antisymm ((measure_mono inter_subset_left).trans_eq (measure_singleton t)) bot_le

theorem slot_avoids (r : ℝ≥0) (i : (Clock × ℕ) × ℕ) (t : ℝ) :
    ∀ᵐ ω ∂law r, slot i ω ≠ t := by
  rw [ae_iff]
  simpa only [not_ne_iff] using (slot_marginal r i (measurableSet_singleton t)).trans
    (uniform_singleton t)

theorem uniform_diag_null : uniform.prod uniform {z : ℝ × ℝ | z.1 = z.2} = 0 := by
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} := measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.prod_apply hm]
  have he (x : ℝ) :
      Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {x} := by ext y; simp [eq_comm]
  simp only [he,uniform_singleton,lintegral_zero]

theorem slots_distinct_ae (r : ℝ≥0) {i j : (Clock × ℕ) × ℕ} (hij : i ≠ j) :
    ∀ᵐ ω ∂law r, slot i ω ≠ slot j ω := by
  rw [ae_iff]
  simp only [not_ne_iff]
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} := measurableSet_eq_fun measurable_fst measurable_snd
  rw [← uniform_diag_null, ← pair_slots_map r hij,
    Measure.map_apply ((slot_measurable i).prodMk (slot_measurable j)) hm]
  rfl

theorem all_slots_injective (r : ℝ≥0) :
    ∀ᵐ ω ∂law r, Function.Injective (fun i => slot i ω) := by
  change ∀ᵐ ω ∂law r, ∀ i j, slot i ω = slot j ω → i = j
  simp only [ae_all_iff]
  intro i j
  by_cases h : i = j
  · exact Filter.Eventually.of_forall (fun _ _ => h)
  · exact (slots_distinct_ae r h).mono fun _ hh he => (hh he).elim


/-- Time of a slot before truncating the sampled locations at the cell count. -/
def absolute (i : (Clock × ℕ) × ℕ) (ω : Sample) : ℝ :=
  (i.1.2 : ℝ) + slot i ω

theorem absolute_injective_ae (r : ℝ≥0) :
    ∀ᵐ ω ∂law r, Function.Injective (fun i => absolute i ω) := by
  filter_upwards [all_locations_inside r, all_slots_injective r] with ω hω hi
  intro i j hh
  have hu : slot i ω ∈ Ioo (0:ℝ) 1 := hω i.1 i.2
  have hv : slot j ω ∈ Ioo (0:ℝ) 1 := hω j.1 j.2
  change (i.1.2 : ℝ) + slot i ω = (j.1.2 : ℝ) + slot j ω at hh
  have hn : i.1.2 = j.1.2 := by
    rcases lt_trichotomy i.1.2 j.1.2 with h | h | h
    · have h' : (i.1.2 : ℝ) + 1 ≤ (j.1.2 : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt h
      linarith [hu.2,hv.1]
    · exact h
    · have h' : (j.1.2 : ℝ) + 1 ≤ (i.1.2 : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt h
      linarith [hu.1,hv.2]
  rw [hn] at hh
  exact hi (add_left_cancel hh)

theorem absolute_avoids (r : ℝ≥0) (i : (Clock × ℕ) × ℕ) (t : ℝ) :
    ∀ᵐ ω ∂law r, absolute i ω ≠ t := by
  refine (slot_avoids r i (t-(i.1.2:ℝ))).mono fun ω h ht => h ?_
  change (i.1.2 : ℝ) + slot i ω = t at ht
  linarith

/-- Inactive enumeration entries may all equal zero; active entries are distinct
across all clocks, not just within one bounded window. -/
def active (ω : Sample) (ai : Clock × ℕ) : Prop :=
  ai.2.unpair.2 < (ω (ai.1,ai.2.unpair.1)).1

theorem active_mark_absolute (ω : Sample) (ai : Clock × ℕ) (h : active ω ai) :
    mark ai.1 ai.2 ω = absolute ((ai.1,ai.2.unpair.1),ai.2.unpair.2) ω := by
  simpa only [mark, active, absolute, slot] using if_pos h

theorem active_marks_injective_ae (r : ℝ≥0) :
    ∀ᵐ ω ∂law r, Set.InjOn (fun ai : Clock × ℕ => mark ai.1 ai.2 ω) {ai | active ω ai} := by
  refine (absolute_injective_ae r).mono ?_
  intro ω h i hi j hj he
  change mark i.1 i.2 ω = mark j.1 j.2 ω at he
  rw [active_mark_absolute ω i hi, active_mark_absolute ω j hj] at he
  have hh := h he
  have h1 := congrArg (fun a : (Clock × ℕ) × ℕ => a.1.1) hh
  have h2 := congrArg (fun a : (Clock × ℕ) × ℕ => a.1.2) hh
  have h3 := congrArg (fun a : (Clock × ℕ) × ℕ => a.2) hh
  change i.2.unpair.1 = j.2.unpair.1 at h2
  change i.2.unpair.2 = j.2.unpair.2 at h3
  exact Prod.ext h1 (by rw [←Nat.pair_unpair i.2, ←Nat.pair_unpair j.2, h2,h3])

/-- Every active mark avoids any prescribed deterministic time. Countable use
for a fixed family of boundaries follows by applying ae_all_iff again. -/
theorem active_marks_avoid (r : ℝ≥0) (t : ℝ) :
    ∀ᵐ ω ∂law r, ∀ ai : Clock × ℕ, active ω ai → mark ai.1 ai.2 ω ≠ t := by
  rw [ae_all_iff]
  intro ai
  exact (absolute_avoids r ((ai.1,ai.2.unpair.1),ai.2.unpair.2) t).mono fun ω h hi =>
    active_mark_absolute ω ai hi ▸ h

theorem active_marks_avoid_countable (r : ℝ≥0) {J : Type*} [Countable J] (t : J → ℝ) :
    ∀ᵐ ω ∂law r, ∀ j (ai : Clock × ℕ), active ω ai → mark ai.1 ai.2 ω ≠ t j := by
  rw [ae_all_iff]
  exact fun j => active_marks_avoid r (t j)


theorem nonzero_active {ω : Sample} {ai : Clock × ℕ} (h : mark ai.1 ai.2 ω ≠ 0) :
    active ω ai := by
  by_contra hn
  exact h (if_neg hn)

theorem nonzero_marks_no_ties (r : ℝ≥0) :
    ∀ᵐ ω ∂law r, ∀ i j : Clock × ℕ,
      mark i.1 i.2 ω ≠ 0 → mark i.1 i.2 ω = mark j.1 j.2 ω → i = j := by
  refine (active_marks_injective_ae r).mono ?_
  intro ω h i j hi he
  exact h (nonzero_active hi) (nonzero_active (he ▸ hi)) he

theorem no_marks_at_nonzero (r : ℝ≥0) {t : ℝ} (ht : t ≠ 0) :
    ∀ᵐ ω ∂law r, ∀ a : Clock, t ∉ Set.range (fun i => mark a i ω) := by
  refine (active_marks_avoid r t).mono ?_
  rintro ω h a ⟨i, hi⟩
  have ht' : mark a i ω ≠ 0 := by
    change mark a i ω = t at hi
    rwa [hi]
  exact h (a,i) (nonzero_active ht') hi

end
end PS.ClockNoTies
