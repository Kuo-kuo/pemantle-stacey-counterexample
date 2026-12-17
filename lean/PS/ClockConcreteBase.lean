import PS.ConcreteBaseChoice
import PS.ClockCountSum

/-! The concrete bottom-star certificate on the shared Harris sample.
The two hub windows use the same clock but disjoint portions of it. -/
open scoped Classical NNReal ENNReal
noncomputable section
namespace PS.ClockConcreteBase
open Set MeasureTheory ProbabilityTheory Recurrence Certificates CertificatesPaths
  Concrete ConcreteBaseChoice ConcreteBridgePaths ClockSpace ClockCountSum InfinitePath

abbrev Slot (Z : ℕ) := Fin (L bottomLevel-1) × StarChannel Z

def clock (Z : ℕ) : StarChannel Z → Clock
  | .inl _ => .inl 0
  | .inr (i,c) => if c = 0 then .inl (starLeaf Z i)
      else if c = 1 then .inr (0,starLeaf Z i) else .inr (starLeaf Z i,0)

def lower (Z : ℕ) (t : ℝ) (δ : ℝ≥0) (v : Slot Z) : ℝ :=
  let a := t+(v.1:ℕ)
  match v.2 with
  | .inl c => if c = 0 then a else a+1-δ
  | .inr (_, c) => if c = 2 then a+1-δ else a

def upper (Z : ℕ) (t : ℝ) (δ : ℝ≥0) (v : Slot Z) : ℝ :=
  let a := t+(v.1:ℕ)
  match v.2 with
  | .inl c => if c = 0 then a+δ else a+1
  | .inr (_, c) => if c = 1 then a+δ else a+1

theorem leaf_ne_zero {Z : ℕ} (i : Fin Z) : starLeaf Z i ≠ 0 := by
  intro h
  have he := star_leaf_edge Z i
  rw [h] at he
  exact (augmented Z).loopless 0 he

theorem clock_collision (Z : ℕ) {a b : StarChannel Z} (h : clock Z a = clock Z b) :
    a = b ∨ ∃ i j, a = Sum.inl i ∧ b = Sum.inl j := by
  rcases a with p|⟨i,u⟩ <;> rcases b with q|⟨j,v⟩
  · exact .inr ⟨p,q,rfl,rfl⟩
  · fin_cases v <;> simp [clock,leaf_ne_zero,Ne.symm (leaf_ne_zero j)] at h
  · fin_cases u <;> simp [clock,leaf_ne_zero,Ne.symm (leaf_ne_zero i)] at h
  · have hinj (i j : Fin Z) : starLeaf Z i = starLeaf Z j ↔ i = j :=
      ⟨fun h => star_leaf_injective Z h,congrArg _⟩
    fin_cases u <;> fin_cases v <;> simp [clock,leaf_ne_zero,hinj] at h ⊢ <;> exact h

theorem within_unit (Z : ℕ) (t : ℝ) {δ : ℝ≥0} (hδ : (δ:ℝ) < 1/2) (v : Slot Z) :
    t+(v.1:ℕ) ≤ lower Z t δ v ∧ lower Z t δ v ≤ upper Z t δ v ∧
    upper Z t δ v ≤ t+(v.1:ℕ)+1 := by
  have hd : 0 ≤ (δ:ℝ) := δ.property
  have hd' : δ ≤ 1 := by exact_mod_cast (show (δ:ℝ) ≤ 1 by linarith)
  rcases v with ⟨k,c|⟨i,c⟩⟩ <;> fin_cases c <;> simp [lower,upper,hd'] <;> linarith

theorem same_clock_disjoint (Z : ℕ) (t : ℝ) {δ : ℝ≥0} (hδ : (δ:ℝ) < 1/2)
    (a b : Slot Z) (hne : a ≠ b) (hc : clock Z a.2 = clock Z b.2) :
    Disjoint (Ioc (lower Z t δ a) (upper Z t δ a)) (Ioc (lower Z t δ b) (upper Z t δ b)) := by
  obtain ⟨ka,ca⟩ := a
  obtain ⟨kb,cb⟩ := b
  have hwa := within_unit Z t hδ (ka,ca)
  have hwb := within_unit Z t hδ (kb,cb)
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_trichotomy ka.val kb.val with hab|hab|hab
  · have h' : (ka.val:ℝ)+1 ≤ kb.val := by
      exact_mod_cast (Nat.succ_le_of_lt hab)
    linarith [hx.2,hy.1,hwa.2.2,hwb.1]
  · obtain rfl : ka = kb := Fin.ext hab
    have hne' : ca ≠ cb := fun h => hne (by rw [h])
    rcases clock_collision Z hc with h|⟨p,q,rfl,rfl⟩
    · exact hne' h
    · fin_cases p <;> fin_cases q
      · exact hne' rfl
      · have ha := hx.2
        have hb := hy.1
        simp [upper,lower] at ha hb
        linarith
      · have ha := hx.1
        have hb := hy.2
        simp [upper,lower] at ha hb
        linarith
      · exact hne' rfl
  · have h' : (kb.val:ℝ)+1 ≤ ka.val := by
      exact_mod_cast (Nat.succ_le_of_lt hab)
    linarith [hy.2,hx.1,hwb.2.2,hwa.1]

theorem mean_eq (Z : ℕ) (t : ℝ) (δ : ℝ≥0) (v : Slot Z)
    (hn : lower Z t δ v ≤ upper Z t δ v) :
    rate positiveRate (clock Z v.2) * ⟨upper Z t δ v - lower Z t δ v,sub_nonneg.mpr hn⟩ =
      starMean δ v.2 := by
  apply NNReal.eq
  rcases v with ⟨k,c|⟨i,c⟩⟩ <;> fin_cases c <;>
    simp [rate,clock,lower,upper,starMean]


def horizon (t : ℝ) : ℕ := ⌈t+L bottomLevel⌉₊

theorem upper_le_horizon (Z : ℕ) (t : ℝ) {δ : ℝ≥0} (hδ : (δ:ℝ) < 1/2)
    (v : Slot Z) : upper Z t δ v ≤ horizon t := by
  have h : (v.1.val:ℝ)+1 ≤ (L bottomLevel:ℝ) := by
    have hh := v.1.isLt
    exact_mod_cast (show v.1.val+1 ≤ L bottomLevel by omega)
  exact (within_unit Z t hδ v).2.2.trans ((by linarith : t+(v.1:ℕ)+1 ≤
    t+L bottomLevel).trans (Nat.le_ceil _))

def counts (Z : ℕ) (t : ℝ) (δ : ℝ≥0) (v : Slot Z) : Sample → ℕ :=
  windowCounts (fun i => clock Z i.2) (lower Z t δ) (upper Z t δ) (horizon t) v

theorem counts_measurable (Z : ℕ) (t : ℝ) {δ : ℝ≥0} (hδ : (δ:ℝ) < 1/2)
    (v : Slot Z) : Measurable (counts Z t δ v) := by
  unfold counts windowCounts
  apply Finset.measurable_sum
  intro ij _
  exact (measurable_pi_apply ij.2).comp
    ((ClockSplitMeasure.measurable_allCounts (windowLabel _ _ _ ij.1)
      (measurable_windowLabel (same_clock_disjoint Z t hδ) ij.1)).comp
      (measurable_pi_apply ij.1))

theorem counts_independent (Z : ℕ) (t : ℝ) {δ : ℝ≥0} (hδ : (δ:ℝ) < 1/2) :
    iIndepFun (counts Z t δ) (law positiveRate) :=
  independent_windowCounts (same_clock_disjoint Z t hδ) positiveRate (horizon t)

theorem counts_map (Z : ℕ) {t : ℝ} (ht : 0 ≤ t) {δ : ℝ≥0} (hδ : (δ:ℝ) < 1/2)
    (v : Slot Z) : Measure.map (counts Z t δ v) (law positiveRate) =
      poissonMeasure (starMean δ v.2) := by
  rw [counts, windowCounts_map (same_clock_disjoint Z t hδ)]
  · rw [mean_eq Z t δ v (within_unit Z t hδ v).2.1]
  · exact (add_nonneg ht (Nat.cast_nonneg _)).trans (within_unit Z t hδ v).1
  · exact (within_unit Z t hδ v).2.1
  · exact upper_le_horizon Z t hδ v

theorem no_recovery_iff (ω : Sample) (x : ℕ) (s t : ℝ) :
    (¬ ∃ k, mark (.inl x) k ω ∈ Ioc s t) ↔
      Clear (InfiniteMeasurable.marks enumeration ω) x s t := by
  constructor
  · rintro h _ ⟨k,rfl⟩ hk
    exact h ⟨k,hk⟩
  · rintro h ⟨k,hk⟩
    exact h _ ⟨k,rfl⟩ hk

theorem has_arrow_iff (ω : Sample) (x y : ℕ) (s t : ℝ) :
    (∃ k, mark (.inr (x,y)) k ω ∈ Ioc s t) ↔
      HasArrow (InfiniteMeasurable.marks enumeration ω) x y s t := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨_,⟨k,rfl⟩,hk⟩
  · rintro ⟨_,⟨k,rfl⟩,hk⟩
    exact ⟨k,hk⟩

theorem star_count_ok_ae (Z : ℕ) {t : ℝ} (ht : 0 ≤ t) {δ : ℝ≥0} (hδ : (δ:ℝ) < 1/2) :
    ∀ᵐ ω ∂law positiveRate, ∀ k : Fin (L bottomLevel-1),
      StarCountOK (InfiniteMeasurable.marks enumeration ω) 0 (starLeaf Z) (t+(k:ℕ)) δ
        (fun c => counts Z t δ (k,c) ω) := by
  have h := ae_window_zero_iff (same_clock_disjoint Z t hδ) positiveRate (horizon t)
    (fun v => (add_nonneg ht (Nat.cast_nonneg _)).trans (within_unit Z t hδ v).1)
    (upper_le_horizon Z t hδ)
  filter_upwards [h] with ω hw
  intro k
  refine ⟨?_,?_,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · exact (hw (k,Sum.inl 0)).trans (no_recovery_iff ω 0 _ _)
  · exact (hw (k,Sum.inl 1)).trans (no_recovery_iff ω 0 _ _)
  · exact (hw (k,Sum.inr (i,0))).trans (no_recovery_iff ω (starLeaf Z i) _ _)
  · exact (not_congr (hw (k,Sum.inr (i,1)))).trans
      (not_not.trans (has_arrow_iff ω 0 (starLeaf Z i) _ _))
  · exact (not_congr (hw (k,Sum.inr (i,2)))).trans
      (not_not.trans (has_arrow_iff ω (starLeaf Z i) 0 _ _))


def bottomBad (Z : ℕ) (t : ℝ) : Set Sample :=
  {ω | ¬ ∀ k : Fin (L bottomLevel-1),
    ∃ l, Reach (augmented Z) (InfiniteMeasurable.marks enumeration ω)
      0 (t+(k:ℕ)) 0 (t+(k:ℕ)+1) l}

/-- Concrete base bound on the actual product of shared Harris clocks,
with no independent-copy or path/clock law axioms. -/
theorem actual_bottom_bad (Z : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {δ : ℝ≥0} (hδ : 0 < δ) (hδ' : (δ:ℝ) < 1/2) (hbudget : bottomWindowBudget δ Z) :
    (law positiveRate (bottomBad Z t)).toReal ≤ budget bottomLevel := by
  let E := bottomBad Z t
  let GoodCounts : Set Sample := {ω | ∀ k : Fin (L bottomLevel-1),
    StarCountOK (InfiniteMeasurable.marks enumeration ω) 0 (starLeaf Z) (t+(k:ℕ)) δ
      (fun c => counts Z t δ (k,c) ω)}
  have ha := star_count_ok_ae Z ht hδ'
  have hc : (E ∩ GoodCounts : Set Sample) =ᵐ[law positiveRate] E :=
    ha.mono fun ω h => propext ⟨And.left, fun he => ⟨he,h⟩⟩
  have cert : Transfer.Base (law positiveRate) (L bottomLevel) Z δ (E ∩ GoodCounts) := by
    refine ⟨fun ω k => starDecode (fun c => bit (starEmpty c) (counts Z t δ (k,c) ω)), ?_, ?_⟩
    · exact base_fiber δ (counts Z t δ) (counts_measurable Z t hδ')
        (counts_independent Z t hδ') (fun v =>
          poisson_empty (counts_measurable Z t hδ' v) _ (counts_map Z ht hδ' v))
    · intro ω hω hall
      apply hω.1
      intro k
      obtain ⟨h0,h1,h2,h3,h4⟩ := hω.2 k
      have he := star_read_count (M := InfiniteMeasurable.marks enumeration ω)
        (N := fun c => counts Z t δ (k,c) ω) (hub := 0)
        (leaf := starLeaf Z) (t := t+(k:ℕ)) (δ := (δ:ℝ)) h0 h1 h2 h3 h4
      exact ⟨2, star_sound hδ' (star_leaf_edge Z) (he ▸ hall k)⟩
  change (law positiveRate E).toReal ≤ _
  rw [← measure_congr hc]
  exact bottom_certificate_bound hδ hbudget cert

/-- One finite star and positive hub-window width work for all
nonnegative bottom-block start times in that same graph and law. -/
theorem chosen_bottom_bad :
    ∃ (δ : ℝ≥0) (Z : ℕ), 0 < δ ∧ (δ:ℝ) < 1/2 ∧ 0 < Z ∧
      ∀ t ≥ 0, (law positiveRate (bottomBad Z t)).toReal ≤ budget bottomLevel := by
  obtain ⟨δ,Z,hδ,hδ',hZ,hb⟩ := bottom_positive_star
  exact ⟨δ,Z,hδ,hδ',hZ,fun _ ht => actual_bottom_bad Z ht hδ hδ' hb⟩


theorem bottomBad_measurable (Z : ℕ) (t : ℝ) : MeasurableSet (bottomBad Z t) := by
  have he : bottomBad Z t =
      (⋂ k : Fin (L bottomLevel-1), ⋃ l : ℕ,
        {ω | Reach (augmented Z) (InfiniteMeasurable.marks enumeration ω)
          0 (t+(k:ℕ)) 0 (t+(k:ℕ)+1) l})ᶜ := by
    ext ω
    simp [bottomBad]
  rw [he]
  exact (MeasurableSet.iInter fun k => MeasurableSet.iUnion fun l =>
    InfiniteMeasurable.measurable_reach enumeration (augmented Z) l 0 0
      measurable_const measurable_const).compl

end PS.ClockConcreteBase
