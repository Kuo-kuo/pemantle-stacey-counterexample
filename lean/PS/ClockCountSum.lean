import PS.ClockCellVectors
import PS.ClockShortNoArrow
import PS.HarrisWindow

/-! Aggregating independent clock counts over deterministic finite refinements. -/
namespace PS.ClockCountSum
open Set Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
noncomputable section

theorem poisson_singleton (u : ℝ≥0) (n : ℕ) :
    poissonMeasure u {n} = ENNReal.ofReal (poissonPMFReal u n) := by
  rw [poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

theorem poisson_zero : poissonMeasure 0 = Measure.dirac (0:ℕ) := by
  apply Measure.ext_of_singleton
  intro n
  rw [poisson_singleton, Measure.dirac_apply' _ (measurableSet_singleton _)]
  cases n <;> simp [poissonPMFReal]

theorem poisson_pair_add (u v : ℝ≥0) :
    Measure.map (fun z : ℕ × ℕ => z.1 + z.2) ((poissonMeasure u).prod (poissonMeasure v)) =
      poissonMeasure (u+v) := by
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    poisson_singleton, ← HarrisWindow.poisson_convolution, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => mul_nonneg poissonPMFReal_nonneg poissonPMFReal_nonneg)]
  have h : (fun z : ℕ × ℕ => z.1 + z.2) ⁻¹' ({n} : Set ℕ) =
      ⋃ z ∈ antidiagonal n, ({z} : Set (ℕ × ℕ)) := by
    ext z
    simp
  rw [h, measure_biUnion_finset]
  · apply sum_congr rfl
    intro z _
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, poisson_singleton, poisson_singleton,
      ENNReal.ofReal_mul poissonPMFReal_nonneg]
  · intro a _ b _ h
    simp [Set.disjoint_singleton_left, h]
  · exact fun a _ => measurableSet_singleton a

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem add_independent {X Y : Ω → ℕ} (hX : Measurable X) (hY : Measurable Y)
    (hi : IndepFun X Y μ) [IsProbabilityMeasure μ] {u v : ℝ≥0}
    (hx : Measure.map X μ = poissonMeasure u) (hy : Measure.map Y μ = poissonMeasure v) :
    Measure.map (fun ω => X ω + Y ω) μ = poissonMeasure (u+v) := by
  have h := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hi
  change Measure.map ((fun z : ℕ × ℕ => z.1+z.2) ∘ (fun ω => (X ω,Y ω))) μ = _
  rw [← Measure.map_map (measurable_of_countable _) (hX.prodMk hY), h, hx, hy, poisson_pair_add]

theorem independent_finset_sum {X : I → Ω → ℕ} (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (u : I → ℝ≥0)
    (hu : ∀ i, Measure.map (X i) μ = poissonMeasure (u i)) (s : Finset I) :
    Measure.map (fun ω => ∑ i ∈ s, X i ω) μ = poissonMeasure (∑ i ∈ s, u i) := by
  haveI : IsProbabilityMeasure μ := hi.isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
      simp only [sum_empty, poisson_zero]
      simp [Measure.map_const]
  | @insert i s hin ih =>
      simp only [Finset.sum_insert hin]
      have hd : Disjoint ({i}:Finset I) s := Finset.disjoint_singleton_left.mpr hin
      have hf := iIndepFun.indepFun_finset {i} s hd hi hm
      let g : (({i} : Finset I) → ℕ) → ℕ := fun x => x ⟨i, Finset.mem_singleton_self i⟩
      let h : (s → ℕ) → ℕ := fun x => ∑ j : s, x j
      have hh := hf.comp (φ := g) (ψ := h) (measurable_of_countable _) (measurable_of_countable _)
      have hh' : IndepFun (X i) (fun ω => ∑ j ∈ s, X j ω) μ := by
        have he : h ∘ (fun ω (j : s) => X j ω) = fun ω => ∑ j ∈ s, X j ω := by
          funext ω
          exact Finset.sum_attach s (fun j : I => X j ω)
        rw [he] at hh
        exact hh
      exact add_independent (hm i) (Finset.measurable_sum _ (fun j _ => hm j)) hh' (hu i) ih

open ClockSpace ClockCellVectors ClockSplitMeasure in
/-- A window represented by the union of finitely many distinct clock bins
has Poisson count, with mean equal to the sum of their bin intensities. -/
theorem actual_bin_sum {J : Type} [Fintype J] [DecidableEq J] (r : ℝ≥0)
    (f : CI → ℝ → J) (hf : ∀ i j, MeasurableSet {x | f i x = j})
    (s : Finset (CI × J)) :
    Measure.map (fun ω : Sample => ∑ ij ∈ s, allCounts (f ij.1) (ω ij.1) ij.2) (law r) =
      poissonMeasure (∑ ij ∈ s, rate r ij.1.1 * proportion (f ij.1) ij.2) := by
  apply independent_finset_sum _ (independent_actual_bins r f hf) _ (actual_bin_map r f hf)
  intro i
  exact (measurable_pi_apply i.2).comp ((measurable_allCounts (f i.1) (hf i.1)).comp
    (measurable_pi_apply i.1))


/-- Observations of disjoint finite coordinate groups remain jointly
independent, even when the observations use all coordinates in a group. -/
theorem independent_grouped {J : Type*} {X : I → Ω → ℕ}
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (S : J → Finset I) (hS : ∀ j k, j ≠ k → Disjoint (S j) (S k))
    (g : ∀ j, (S j → ℕ) → ℕ) :
    iIndepFun (fun j ω => g j (fun i => X i ω)) μ := by
  haveI : IsProbabilityMeasure μ := hi.isProbabilityMeasure
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.2
  intro s A hA
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    let T := s.biUnion S
    have hd : Disjoint (S j) T := by
      apply Finset.disjoint_left.mpr
      intro i hij hiT
      obtain ⟨k,hk,hik⟩ := Finset.mem_biUnion.mp hiT
      exact Finset.disjoint_left.mp (hS j k (fun h => hj (h ▸ hk))) hij hik
    let F : (T → ℕ) → Bool := fun x =>
      decide (∀ k : s, g k (fun i : S k => x ⟨i, Finset.mem_biUnion.mpr ⟨k,k.property,i.property⟩⟩) ∈ A k)
    have hf := (iIndepFun.indepFun_finset (S j) T hd hi hm).comp
      (φ := g j) (ψ := F) (measurable_of_countable _) (measurable_of_countable _)
    have he : (F ∘ (fun ω (i : T) => X i ω)) ⁻¹' ({true}:Set Bool) =
        ⋂ k ∈ s, (fun ω => g k (fun i => X i ω)) ⁻¹' A k := by
      ext ω
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
        F, decide_eq_true_eq, Set.mem_iInter]
      exact ⟨fun h k hk => h ⟨k,hk⟩, fun h k => h k k.property⟩
    have hsplit : (⋂ k ∈ insert j s, (fun ω => g k (fun i => X i ω)) ⁻¹' A k) =
        ((fun ω => g j (fun i => X i ω)) ⁻¹' A j) ∩
          ⋂ k ∈ s, (fun ω => g k (fun i => X i ω)) ⁻¹' A k := by
      ext ω
      simp only [Set.mem_iInter,Set.mem_inter_iff,Finset.mem_insert]
      exact ⟨fun h => ⟨h j (Or.inl rfl),fun k hk => h k (Or.inr hk)⟩,
        fun ⟨h,h'⟩ k hk => by rcases hk with rfl|hk; exact h; exact h' _ hk⟩
    rw [hsplit, Finset.prod_insert hj, ← ih (fun k hk => hA k (Finset.mem_insert_of_mem hk))]
    rw [← he]
    exact hf.measure_inter_preimage_eq_mul (A j) {true} (hA j (Finset.mem_insert_self _ _)) (measurableSet_singleton _)

theorem independent_group_sums {J : Type*} {X : I → Ω → ℕ}
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (S : J → Finset I) (hS : ∀ j k, j ≠ k → Disjoint (S j) (S k)) :
    iIndepFun (fun j ω => ∑ i ∈ S j, X i ω) μ := by
  have h := independent_grouped hm hi S hS (fun j x => ∑ i : S j, x i)
  have he : (fun j ω => ∑ i : S j, X i ω) = fun j ω => ∑ i ∈ S j, X i ω := by
    funext j ω
    exact Finset.sum_attach (S j) (fun i : I => X i ω)
  rw [← he]
  exact h


open ClockSpace ClockCellVectors ClockSplitMeasure ClockShortNoArrow

section Windows

variable {J : Type} [Fintype J] [DecidableEq J]

def selected (c : J → Clock) (s t : J → ℝ) (i : CI) (x : ℝ) (j : J) : Prop :=
  i.1 = c j ∧ x ∈ sectionSet (s j) (t j) i.2

def windowLabel (c : J → Clock) (s t : J → ℝ) (i : CI) (x : ℝ) : Option J :=
  if h : ∃ j, selected c s t i x j then some (Classical.choose h) else none

variable {c : J → Clock} {s t : J → ℝ}

omit [Fintype J] [DecidableEq J] in
theorem selected_unique
    (hd : ∀ j k, j ≠ k → c j = c k → Disjoint (Ioc (s j) (t j)) (Ioc (s k) (t k)))
    {i : CI} {x : ℝ} {j k : J}
    (hj : selected c s t i x j) (hk : selected c s t i x k) : j = k := by
  by_contra hn
  have h := Set.disjoint_left.mp (hd j k hn (hj.1.symm.trans hk.1))
  apply h (a := (i.2:ℝ)+x)
  · exact ⟨by linarith [hj.2.1], by linarith [hj.2.2]⟩
  · exact ⟨by linarith [hk.2.1], by linarith [hk.2.2]⟩

omit [DecidableEq J] in
theorem windowLabel_some
    (hd : ∀ j k, j ≠ k → c j = c k → Disjoint (Ioc (s j) (t j)) (Ioc (s k) (t k)))
    (i : CI) (x : ℝ) (j : J) :
    windowLabel c s t i x = some j ↔ selected c s t i x j := by
  unfold windowLabel
  split
  · rename_i h
    simpa only [Option.some.injEq] using
      (show Classical.choose h = j ↔ selected c s t i x j from
        ⟨fun e => e ▸ Classical.choose_spec h,
          fun hj => selected_unique hd (Classical.choose_spec h) hj⟩)
  · rename_i h
    simp [show ¬selected c s t i x j from fun hj => h ⟨j,hj⟩]

omit [DecidableEq J] in
theorem measurable_windowLabel
    (hd : ∀ j k, j ≠ k → c j = c k → Disjoint (Ioc (s j) (t j)) (Ioc (s k) (t k)))
    (i : CI) (p : Option J) :
    MeasurableSet {x | windowLabel c s t i x = p} := by
  have hm (j : J) : MeasurableSet {x | selected c s t i x j} :=
    (MeasurableSet.const _).inter measurableSet_Ioc
  cases p with
  | some j =>
      simpa only [windowLabel_some hd] using hm j
  | none =>
      have he : {x | windowLabel c s t i x = none} =
          ⋂ j, {x | selected c s t i x j}ᶜ := by
        ext x
        simp only [Set.mem_setOf_eq,Set.mem_iInter,Set.mem_compl_iff]
        unfold windowLabel
        split
        · rename_i h
          simp [h, ← not_exists]
        · rename_i h
          simp [h, ← not_exists]
      rw [he]
      exact MeasurableSet.iInter fun j => (hm j).compl

def windowBins (c : J → Clock) (N : ℕ) (j : J) : Finset (CI × Option J) :=
  (Finset.range N).image fun i => ((c j,i),some j)

omit [Fintype J] in
theorem windowBins_disjoint (c : J → Clock) (N : ℕ) {j k : J} (h : j ≠ k) :
    Disjoint (windowBins c N j) (windowBins c N k) := by
  apply Finset.disjoint_left.mpr
  intro z hj hk
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨l,_,hl⟩ := Finset.mem_image.mp hk
  exact h (Option.some.inj (congrArg Prod.snd hl).symm)

def windowCounts (c : J → Clock) (s t : J → ℝ) (N : ℕ) (j : J) (ω : Sample) : ℕ :=
  ∑ ij ∈ windowBins c N j, allCounts (windowLabel c s t ij.1) (ω ij.1) ij.2

theorem independent_windowCounts
    (hd : ∀ j k, j ≠ k → c j = c k → Disjoint (Ioc (s j) (t j)) (Ioc (s k) (t k)))
    (r : ℝ≥0) (N : ℕ) :
    iIndepFun (windowCounts c s t N) (law r) := by
  apply independent_group_sums _ (independent_actual_bins r _ (measurable_windowLabel hd))
    _ (fun _ _ => windowBins_disjoint c N)
  intro ij
  exact (measurable_pi_apply ij.2).comp
    ((measurable_allCounts (windowLabel c s t ij.1) (measurable_windowLabel hd ij.1)).comp
      (measurable_pi_apply ij.1))

theorem windowCounts_map
    (hd : ∀ j k, j ≠ k → c j = c k → Disjoint (Ioc (s j) (t j)) (Ioc (s k) (t k)))
    (r : ℝ≥0) (N : ℕ) (j : J) (hs : 0 ≤ s j) (hst : s j ≤ t j) (ht : t j ≤ N) :
    Measure.map (windowCounts c s t N j) (law r) =
      poissonMeasure (rate r (c j) * ⟨t j-s j,sub_nonneg.mpr hst⟩) := by
  unfold windowCounts
  rw [actual_bin_sum r _ (measurable_windowLabel hd)]
  congr 1
  rw [windowBins, Finset.sum_image (fun _ _ _ _ h => congrArg (fun z : CI × Option J => z.1.2) h)]
  change (∑ i ∈ range N, rate r (c j) * proportion (windowLabel c s t (c j,i)) (some j)) =
    rate r (c j) * ⟨t j-s j,sub_nonneg.mpr hst⟩
  apply NNReal.eq
  simp only [NNReal.coe_sum, NNReal.coe_mul]
  rw [← mul_sum]
  congr 1
  change (∑ i ∈ range N, (proportion (windowLabel c s t (c j,i)) (some j) : ℝ)) = t j-s j
  rw [← sum_width hs hst ht]
  apply sum_congr rfl
  intro i _
  simp only [proportion, windowLabel_some hd, selected, and_self_left]
  change (uniform {x | True ∧ x ∈ sectionSet (s j) (t j) i}).toReal = _
  simp only [true_and, Set.setOf_mem_eq]
  rw [section_mass hst, ENNReal.toReal_ofReal (width_nonneg hst i)]


theorem local_window_zero
    (hd : ∀ j k, j ≠ k → c j = c k → Disjoint (Ioc (s j) (t j)) (Ioc (s k) (t k)))
    (j : J) (i : ℕ) (w : Cell) :
    allCounts (windowLabel c s t (c j,i)) w (some j) = 0 ↔
      w ∈ emptyIn (sectionSet (s j) (t j) i) := by
  simp only [allCounts, ClockAssignment.count, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_not_mem, Finset.mem_filter, Finset.mem_univ, true_and,
    readWord, windowLabel_some hd, selected, true_and, emptyIn, Set.mem_setOf_eq]
  exact ⟨fun h k hk => h ⟨k,hk⟩, fun h k => h k k.isLt⟩

theorem window_zero_iff
    (hd : ∀ j k, j ≠ k → c j = c k → Disjoint (Ioc (s j) (t j)) (Ioc (s k) (t k)))
    (N : ℕ) (j : J) (hs : 0 ≤ s j) (ht : t j ≤ N) {ω : Sample}
    (hω : ∀ (i : Clock × ℕ) (k : ℕ), (ω i).2 k ∈ Ioo (0:ℝ) 1) :
    windowCounts c s t N j ω = 0 ↔ ¬ ∃ i, mark (c j) i ω ∈ Ioc (s j) (t j) := by
  rw [clock_event_eq hω (c j) hs ht]
  unfold windowCounts
  rw [windowBins, Finset.sum_image (fun _ _ _ _ h => congrArg (fun z : CI × Option J => z.1.2) h),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [local_window_zero hd j]

theorem ae_window_zero_iff
    (hd : ∀ j k, j ≠ k → c j = c k → Disjoint (Ioc (s j) (t j)) (Ioc (s k) (t k)))
    (r : ℝ≥0) (N : ℕ) (hs : ∀ j, 0 ≤ s j) (ht : ∀ j, t j ≤ N) :
    ∀ᵐ ω ∂law r, ∀ j, windowCounts c s t N j ω = 0 ↔
      ¬ ∃ i, mark (c j) i ω ∈ Ioc (s j) (t j) :=
  (all_locations_inside r).mono fun _ h j => window_zero_iff hd N j (hs j) (ht j) h


theorem measurable_windowCounts (c : J → Clock) (s t : J → ℝ)
    (hd : ∀ j k, j ≠ k → c j = c k → Disjoint (Ioc (s j) (t j)) (Ioc (s k) (t k)))
    (N : ℕ) (j : J) : Measurable (windowCounts c s t N j) := by
  apply Finset.measurable_sum
  intro ij _
  exact (measurable_pi_apply ij.2).comp
    ((measurable_allCounts (windowLabel c s t ij.1) (measurable_windowLabel hd ij.1)).comp
      (measurable_pi_apply ij.1))

/-- On the null set where a sampled location is outside its defining cell,
normalize just zero versus positive to agree pointwise with actual marks.
This does not change any of the independent Poisson laws. -/
def soundCount (c : J → Clock) (s t : J → ℝ) (N : ℕ) (j : J) (ω : Sample) : ℕ :=
  if ∃ i, mark (c j) i ω ∈ Ioc (s j) (t j) then max 1 (windowCounts c s t N j ω) else 0

theorem soundCount_zero (c : J → Clock) (s t : J → ℝ) (N : ℕ) (j : J) (ω : Sample) :
    soundCount c s t N j ω = 0 ↔ ¬∃ i, mark (c j) i ω ∈ Ioc (s j) (t j) := by
  unfold soundCount
  by_cases h : ∃ i, mark (c j) i ω ∈ Ioc (s j) (t j)
  · simp [h, Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))]
  · simp [h]

theorem measurable_soundCount
    (hd : ∀ j k, j ≠ k → c j = c k → Disjoint (Ioc (s j) (t j)) (Ioc (s k) (t k)))
    (N : ℕ) (j : J) : Measurable (soundCount c s t N j) := by
  have hm : MeasurableSet {ω : Sample | ∃ i, mark (c j) i ω ∈ Ioc (s j) (t j)} := by
    rw [show {ω : Sample | ∃ i, mark (c j) i ω ∈ Ioc (s j) (t j)} =
      ⋃ i, mark (c j) i ⁻¹' Ioc (s j) (t j) by ext ω; simp]
    exact MeasurableSet.iUnion (fun i => measurable_mark (c j) i measurableSet_Ioc)
  exact (measurable_const.max (measurable_windowCounts c s t hd N j)).ite hm measurable_const

theorem soundCount_ae
    (hd : ∀ j k, j ≠ k → c j = c k → Disjoint (Ioc (s j) (t j)) (Ioc (s k) (t k)))
    (r : ℝ≥0) (N : ℕ) (j : J) (hs : 0 ≤ s j) (ht : t j ≤ N) :
    windowCounts c s t N j =ᵐ[law r] soundCount c s t N j := by
  filter_upwards [all_locations_inside r] with ω hω
  have h := window_zero_iff hd N j hs ht hω
  unfold soundCount
  split_ifs with he
  · have hn : windowCounts c s t N j ω ≠ 0 := fun h0 => h.mp h0 he
    have hh : 1 ≤ windowCounts c s t N j ω := by omega
    exact (max_eq_right hh).symm
  · exact h.mpr he

theorem independent_soundCounts
    (hd : ∀ j k, j ≠ k → c j = c k → Disjoint (Ioc (s j) (t j)) (Ioc (s k) (t k)))
    (r : ℝ≥0) (N : ℕ) (hs : ∀ j, 0 ≤ s j) (ht : ∀ j, t j ≤ N) :
    iIndepFun (soundCount c s t N) (law r) :=
  (independent_windowCounts hd r N).congr (fun j => soundCount_ae hd r N j (hs j) (ht j))

theorem soundCount_map
    (hd : ∀ j k, j ≠ k → c j = c k → Disjoint (Ioc (s j) (t j)) (Ioc (s k) (t k)))
    (r : ℝ≥0) (N : ℕ) (j : J) (hs : 0 ≤ s j) (hst : s j ≤ t j) (ht : t j ≤ N) :
    Measure.map (soundCount c s t N j) (law r) =
      poissonMeasure (rate r (c j) * ⟨t j-s j,sub_nonneg.mpr hst⟩) := by
  rw [← Measure.map_congr (soundCount_ae hd r N j hs ht), windowCounts_map hd r N j hs hst ht]

end Windows
end
end PS.ClockCountSum
