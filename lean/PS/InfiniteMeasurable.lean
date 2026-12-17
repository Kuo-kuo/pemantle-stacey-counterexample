import PS.InfiniteMeasure

/-! Countable enumerations of real clock marks make the finite-word path
events measurable. An enumeration may use nonpositive dummy values for
unoccupied indices; such marks are never used by paths from time zero. -/
namespace PS.InfiniteMeasurable

open Set MeasureTheory
open scoped ENNReal
open PS.InfinitePath PS.InfiniteMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

structure Enumeration (Ω : Type*) [MeasurableSpace Ω] where
  recover : ℕ → ℕ → Ω → ℝ
  arrow : ℕ → ℕ → ℕ → Ω → ℝ
  measurable_recover : ∀ x i, Measurable (recover x i)
  measurable_arrow : ∀ x y i, Measurable (arrow x y i)

def marks (E : Enumeration Ω) (ω : Ω) : Marks where
  recover x := Set.range fun i => E.recover x i ω
  arrow x y := Set.range fun i => E.arrow x y i ω

variable (E : Enumeration Ω) {s t : Ω → ℝ} {G : Graph}

theorem measurable_clear (x : ℕ) (hs : Measurable s) (ht : Measurable t) :
    MeasurableSet {ω | Clear (marks E ω) x (s ω) (t ω)} := by
  rw [show {ω | Clear (marks E ω) x (s ω) (t ω)} =
      ⋂ i : ℕ, ({ω | s ω < E.recover x i ω} ∩ {ω | E.recover x i ω ≤ t ω})ᶜ by
    ext ω
    simp only [Clear, marks, mem_setOf_eq, mem_iInter, mem_compl_iff, mem_inter_iff, mem_range]
    constructor
    · exact fun h i => h _ ⟨i, rfl⟩
    · rintro h _ ⟨i, rfl⟩
      exact h i]
  exact MeasurableSet.iInter fun i => ((measurableSet_lt hs (E.measurable_recover x i)).inter
    (measurableSet_le (E.measurable_recover x i) ht)).compl

theorem measurable_reach (G : Graph) (k : ℕ) (x y : ℕ) (hs : Measurable s) (ht : Measurable t) :
    MeasurableSet {ω | Reach G (marks E ω) x (s ω) y (t ω) k} := by
  induction k generalizing x y s t with
  | zero =>
      by_cases hxy : x = y
      · subst y
        rw [show {ω | Reach G (marks E ω) x (s ω) x (t ω) 0} =
            {ω | s ω ≤ t ω} ∩ {ω | Clear (marks E ω) x (s ω) (t ω)} by
          ext ω
          constructor
          · intro h
            cases h with
            | stay h₁ h₂ => exact ⟨h₁, h₂⟩
          · exact fun h => .stay h.1 h.2]
        exact (measurableSet_le hs ht).inter (measurable_clear E x hs ht)
      · have hn : {ω | Reach G (marks E ω) x (s ω) y (t ω) 0} = ∅ := by
          apply Set.eq_empty_of_forall_not_mem
          intro ω h
          cases h with
          | stay => exact hxy rfl
        rw [hn]
        exact MeasurableSet.empty
  | succ k ih =>
      rw [show {ω | Reach G (marks E ω) x (s ω) y (t ω) (k+1)} =
          ⋃ v : ℕ, ⋃ i : ℕ, {ω | G.Adj x v ∧ s ω < E.arrow x v i ω ∧
            Clear (marks E ω) x (s ω) (E.arrow x v i ω) ∧
            Reach G (marks E ω) v (E.arrow x v i ω) y (t ω) k} by
        ext ω
        constructor
        · intro h
          cases h with
          | send hlt hadj ha hc hr =>
              obtain ⟨i, rfl⟩ := ha
              exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨i, hadj, hlt, hc, hr⟩⟩
        · intro h
          obtain ⟨v, hv⟩ := mem_iUnion.mp h
          obtain ⟨i, hxy, hlt, hc, hr⟩ := mem_iUnion.mp hv
          exact .send hlt hxy ⟨i, rfl⟩ hc hr]
      refine MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun i => ?_
      by_cases hxy : G.Adj x v
      · simpa only [hxy, true_and] using (measurableSet_lt hs (E.measurable_arrow x v i)).inter
          ((measurable_clear E x hs (E.measurable_arrow x v i)).inter
          (ih v y (E.measurable_arrow x v i) ht))
      · simp [hxy]

theorem measurable_state (G : Graph) (A : Set ℕ) (y : ℕ) (ht : Measurable t) :
    MeasurableSet {ω | y ∈ state G (marks E ω) A (t ω)} := by
  change MeasurableSet {ω | ∃ x ∈ A, ∃ k, Reach G (marks E ω) x 0 y (t ω) k}
  rw [setOf_exists]
  refine MeasurableSet.iUnion fun x => ?_
  by_cases hx : x ∈ A
  · simp only [hx, true_and, setOf_exists]
    exact MeasurableSet.iUnion fun k => measurable_reach E G k x y measurable_const ht
  · simp [hx]

/-- Infection by a deterministic horizon is tested at time zero and at the
countably indexed incoming arrow times. No path regularity is required. -/
theorem measurable_visited (G : Graph) (A : Set ℕ) (y : ℕ) (u : ℝ) :
    MeasurableSet {ω | ∃ v, 0 ≤ v ∧ v ≤ u ∧ y ∈ state G (marks E ω) A v} := by
  rw [show {ω | ∃ v, 0 ≤ v ∧ v ≤ u ∧ y ∈ state G (marks E ω) A v} =
      ({ω | (0:ℝ) ≤ u} ∩ {ω | y ∈ state G (marks E ω) A 0}) ∪
        ⋃ z : ℕ, ⋃ i : ℕ, {ω | E.arrow z y i ω ≤ u} ∩
          {ω | y ∈ state G (marks E ω) A (E.arrow z y i ω)} by
    ext ω
    constructor
    · rintro ⟨v, _, hv, x, hx, k, hr⟩
      obtain ⟨w, hw, hr', hmark⟩ := reach_at_mark hr
      rcases hmark with ⟨rfl, _⟩ | ⟨z, i, rfl⟩
      · exact Or.inl ⟨hw.trans hv, x, hx, k, hr'⟩
      · exact Or.inr (mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨i, hw.trans hv, x, hx, k, hr'⟩⟩)
    · intro h
      rcases h with h | h
      · exact ⟨0, le_rfl, h.1, h.2⟩
      · obtain ⟨z, hz⟩ := mem_iUnion.mp h
        obtain ⟨i, hi, x, hx, k, hp⟩ := mem_iUnion.mp hz
        exact ⟨_, reach_time hp, hi, x, hx, k, hp⟩]
  apply MeasurableSet.union
  · exact (MeasurableSet.const _).inter (measurable_state E G A y measurable_const)
  · exact MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun i =>
      (measurableSet_le (E.measurable_arrow z y i) measurable_const).inter
        (measurable_state E G A y (E.measurable_arrow z y i))

theorem measurable_escape (G : Graph) (A : Set ℕ) (n k : ℕ) :
    MeasurableSet (Survival.escaped (process (G := G) (marks E) A) n k) := by
  rw [show Survival.escaped (process (G := G) (marks E) A) n k =
      ⋃ y : ℕ, {ω | n ≤ y} ∩ {ω | ∃ v, 0 ≤ v ∧ v ≤ (k:ℝ) ∧
        y ∈ state G (marks E ω) A v} by
    ext ω
    constructor
    · rintro ⟨v, hv, hvk, y, hy, hny⟩
      exact mem_iUnion.mpr ⟨y, hny, v, hv, hvk, hy⟩
    · intro h
      obtain ⟨y, hny, v, hv, hvk, hvy⟩ := mem_iUnion.mp h
      exact ⟨v, hv, hvk, y, hvy, hny⟩]
  exact MeasurableSet.iUnion fun y => (MeasurableSet.const _).inter (measurable_visited E G A y k)

/-- Each reset event is measurable from the enumerated clocks. -/
theorem measurable_flush (G : Graph) (n : ℕ) (a b : ℝ) :
    MeasurableSet {ω | Flush G (marks E ω) n a b} := by
  have hrec : ∀ x, MeasurableSet {ω |
      ∃ v ∈ (marks E ω).recover x, a < v ∧ v ≤ b} := by
    intro x
    rw [show {ω | ∃ v ∈ (marks E ω).recover x, a < v ∧ v ≤ b} =
        ⋃ i : ℕ, {ω | a < E.recover x i ω} ∩ {ω | E.recover x i ω ≤ b} by
      ext ω
      constructor
      · rintro ⟨v, hv, hi⟩
        obtain ⟨i, rfl⟩ := (show v ∈ Set.range (fun j => E.recover x j ω) from hv)
        exact mem_iUnion.mpr ⟨i, hi⟩
      · intro h
        obtain ⟨i, hi⟩ := mem_iUnion.mp h
        exact ⟨_, ⟨i, rfl⟩, hi⟩]
    exact MeasurableSet.iUnion fun i => (measurableSet_lt measurable_const
      (E.measurable_recover x i)).inter (measurableSet_le (E.measurable_recover x i) measurable_const)
  have harr : ∀ x y, MeasurableSet {ω | ∀ v ∈ (marks E ω).arrow x y, ¬ (a < v ∧ v ≤ b)} := by
    intro x y
    rw [show {ω | ∀ v ∈ (marks E ω).arrow x y, ¬ (a < v ∧ v ≤ b)} =
        ⋂ i : ℕ, ({ω | a < E.arrow x y i ω} ∩ {ω | E.arrow x y i ω ≤ b})ᶜ by
      ext ω
      simp only [marks, mem_setOf_eq, mem_iInter, mem_compl_iff, mem_inter_iff, mem_range]
      constructor
      · exact fun h i => h _ ⟨i, rfl⟩
      · rintro h _ ⟨i, rfl⟩
        exact h i]
    exact MeasurableSet.iInter fun i => ((measurableSet_lt measurable_const
      (E.measurable_arrow x y i)).inter (measurableSet_le (E.measurable_arrow x y i) measurable_const)).compl
  unfold Flush
  rw [setOf_and, setOf_forall, setOf_forall]
  refine (MeasurableSet.iInter ?_).inter (MeasurableSet.iInter ?_)
  · intro x
    by_cases hx : x < n
    · simpa only [hx, true_implies] using hrec x
    · simp [hx]
  · intro x
    by_cases hx : x < n
    · simp only [hx, true_implies]
      rw [setOf_forall]
      refine MeasurableSet.iInter fun y => ?_
      by_cases hxy : G.Adj x y
      · simpa only [hxy, true_implies] using harr x y
      · simp [hxy]
    · simp [hx]

/-- Exact survival measure under a nonexplosive enumerated clock model and
uniformly successful independent resets. The finite-box representation and
its rate law are still separate from this formula. -/
theorem harris_enumerated_escape (G : Graph) (A : Set ℕ) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hbounded : ∀ᵐ ω ∂μ, Survival.boundedVisits (process (G := G) (marks E) A) ω)
    (q : ℕ → ℝ≥0∞) (hq : ∀ n, q n < 1)
    (hi : ∀ n, ProbabilityTheory.iIndepSet (fun j : ℕ =>
      {ω | ¬ Flush G (marks E ω) n j (j+1 : ℕ)}) μ)
    (hb : ∀ n j : ℕ, μ {ω | ¬ Flush G (marks E ω) n j (j+1 : ℕ)} ≤ q n) :
    μ (Survival.alive (process (G := G) (marks E) A)) =
      ⨅ n, ⨆ k, μ (Survival.escaped (process (G := G) (marks E) A) n k) :=
  Survival.escape_formula μ _ (Filter.Eventually.of_forall (process_absorbing (marks E) A))
    hbounded (fun n => ae_extinct_of_confined μ (marks E) A n (hq n) (hi n) (hb n))
    (measurable_escape E G A)


