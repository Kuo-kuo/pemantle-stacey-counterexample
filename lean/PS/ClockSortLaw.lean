import PS.ClockAssignment
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm

/-! Iid continuous mark locations have a uniformly random chronological
ordering, before any graph-dependent path event is evaluated. -/

open MeasureTheory Set Finset
open scoped Classical ENNReal
noncomputable section
namespace PS.ClockSortLaw

variable {n : ℕ}

/-- The event that the indices listed by e are strictly chronological. -/
def orderEvent (e : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {x | StrictMono (x ∘ e)}

theorem measurable_orderEvent (e : Equiv.Perm (Fin n)) : MeasurableSet (orderEvent e) := by
  have he : orderEvent e = ⋂ (i : Fin n) (j : Fin n),
      if i < j then {x | x (e i) < x (e j)} else univ := by
    ext x
    simp only [orderEvent, Set.mem_setOf_eq, Set.mem_iInter, StrictMono, Function.comp_apply]
    constructor
    · intro h i j
      by_cases hij : i < j
      · simpa [hij] using h hij
      · simp [hij]
    · intro h i j hij
      simpa [hij] using h i j
  rw [he]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i < j
  · simpa [hij] using measurableSet_lt (measurable_pi_apply (e i)) (measurable_pi_apply (e j))
  · simp [hij]

theorem sort_exists (x : Fin n → ℝ) (hx : Function.Injective x) :
    ∃ e : Equiv.Perm (Fin n), x ∈ orderEvent e := by
  let s := (univ : Finset (Fin n)).image x
  have hs : s.card = n := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  let f : Fin n ≃ ↥s := Equiv.ofBijective (fun i => ⟨x i, mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun i j h => hx (congrArg Subtype.val h), fun y => by
      obtain ⟨i, _, hi⟩ := mem_image.mp y.property
      exact ⟨i, Subtype.ext hi⟩⟩
  let g := s.orderIsoOfFin hs
  refine ⟨g.toEquiv.trans f.symm, ?_⟩
  change StrictMono (x ∘ (g.toEquiv.trans f.symm))
  have hp (i : Fin n) : x ((g.toEquiv.trans f.symm) i) = (g i).val :=
    congrArg Subtype.val (f.apply_symm_apply (g i))
  intro i j hij
  simpa only [Function.comp_apply, hp] using g.strictMono hij

theorem sort_unique {x : Fin n → ℝ} {e f : Equiv.Perm (Fin n)}
    (he : x ∈ orderEvent e) (hf : x ∈ orderEvent f) : e = f := by
  change StrictMono (x ∘ e) at he
  change StrictMono (x ∘ f) at hf
  let g := e.trans f.symm
  have hg : StrictMono g := by
    intro i j hij
    apply hf.lt_iff_lt.mp
    change x (f (f.symm (e i))) < x (f (f.symm (e j)))
    simpa only [f.apply_symm_apply] using he hij
  let o : Fin n ≃o Fin n := ⟨g, hg.le_iff_le⟩
  ext i
  have h : o i = i := Fin.ext (Fin.coe_orderIso_apply _ _)
  change f.symm (e i) = i at h
  exact congrArg Fin.val (f.symm_apply_eq.mp h)

theorem orderEvent_disjoint : Pairwise (fun e f : Equiv.Perm (Fin n) => Disjoint (orderEvent e) (orderEvent f)) := by
  intro e f hne
  exact Set.disjoint_left.mpr fun _ he hf => hne (sort_unique he hf)

theorem iUnion_orderEvent :
    (⋃ e : Equiv.Perm (Fin n), orderEvent e) = {x | Function.Injective x} := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨e, he⟩
    exact (show StrictMono (x ∘ e) from he).injective.of_comp_right e.surjective
  · exact sort_exists x

/-- Reindexing iid coordinates preserves each order-event mass up to the
corresponding renaming of its index order. -/
theorem orderEvent_measure_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (e : Equiv.Perm (Fin n)) :
    Measure.pi (fun _ : Fin n => μ) (orderEvent e) =
      Measure.pi (fun _ : Fin n => μ) (orderEvent (Equiv.refl (Fin n))) := by
  let P := Measure.pi (fun _ : Fin n => μ)
  let σ := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm
  have hσ : MeasurePreserving σ P P :=
    measurePreserving_piCongrLeft (fun _ : Fin n => μ) e.symm
  have he : σ ⁻¹' orderEvent (Equiv.refl (Fin n)) = orderEvent e := by
    ext x
    have hs (i : Fin n) : σ x i = x (e i) := by
      simpa only [σ, Equiv.symm_apply_apply] using
        (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) e.symm x (e i))
    change StrictMono (σ x ∘ Equiv.refl (Fin n)) ↔ StrictMono (x ∘ e)
    simp only [Function.comp_def, Equiv.refl_apply, hs]
  rw [← he]
  exact hσ.measure_preimage (measurable_orderEvent _).nullMeasurableSet

/-- Pair-coordinate marginal of a finite iid vector, proved on rectangles. -/
theorem pair_map (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {i j : Fin n} (hij : i ≠ j) :
    Measure.map (fun x : Fin n → ℝ => (x i,x j)) (Measure.pi (fun _ : Fin n => μ)) =
      μ.prod μ := by
  symm
  apply Measure.prod_eq
  intro S T hS hT
  let B : Fin n → Set ℝ := Function.update (Function.update (fun _ => univ) i S) j T
  have he : (fun x : Fin n → ℝ => (x i,x j)) ⁻¹' (S ×ˢ T) = Set.pi univ B := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨hi,hj⟩ k
      by_cases hk : k = j
      · subst k
        simpa [B] using hj
      · by_cases hl : k = i
        · subst k
          simpa [B,hij] using hi
        · simp [B, Function.update_of_ne, hk, hl]
    · intro h
      exact ⟨by simpa [B,hij] using h i, by simpa [B] using h j⟩
  rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hS.prod hT),
    he, Measure.pi_pi]
  rw [← prod_mul_prod_compl (s := ({i,j} : Finset (Fin n))) (f := fun k => μ (B k))]
  have h0 : ∏ k ∈ ({i,j} : Finset (Fin n))ᶜ, μ (B k) = 1 := by
    apply prod_eq_one
    intro k hk
    have hk' : k ≠ i ∧ k ≠ j := by simpa using hk
    simp [B,Function.update_of_ne,hk'.1,hk'.2]
  rw [h0,mul_one,prod_insert (by simp [hij]),Finset.prod_singleton]
  simp [B,hij]

theorem pair_distinct_ae (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    {i j : Fin n} (hij : i ≠ j) :
    ∀ᵐ x ∂(Measure.pi (fun _ : Fin n => μ)), x i ≠ x j := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hn : μ.prod μ {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply hm]
    have he (v : ℝ) : Prod.mk v ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {v} := by
      ext y
      simp [eq_comm]
    simp only [he, measure_singleton, lintegral_zero]
  rw [ae_iff]
  simp only [not_ne_iff]
  rw [← hn, ← pair_map μ hij,
    Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hm]
  rfl

theorem distinct_ae (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] :
    ∀ᵐ x ∂(Measure.pi (fun _ : Fin n => μ)), Function.Injective x := by
  change ∀ᵐ x ∂(Measure.pi (fun _ : Fin n => μ)), ∀ i j, x i = x j → i = j
  simp only [ae_all_iff]
  intro i j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall (fun _ _ => hij)
  · exact (pair_distinct_ae μ hij).mono fun _ h hn => (h hn).elim

/-- Uniform chronological permutation law, including the empty vector. -/
theorem orderEvent_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (e : Equiv.Perm (Fin n)) :
    Measure.pi (fun _ : Fin n => μ) (orderEvent e) = 1 / (n.factorial : ℝ≥0∞) := by
  let P := Measure.pi (fun _ : Fin n => μ)
  have hu : P (⋃ f : Equiv.Perm (Fin n), orderEvent f) = 1 := by
    rw [iUnion_orderEvent, ← measure_univ (μ := P)]
    apply measure_congr
    exact (distinct_ae μ).mono fun x h => by
      change Function.Injective x = True
      simp [h]
  rw [measure_iUnion orderEvent_disjoint measurable_orderEvent, tsum_fintype] at hu
  have he (f : Equiv.Perm (Fin n)) : P (orderEvent f) = P (orderEvent e) :=
    (orderEvent_measure_eq μ f).trans (orderEvent_measure_eq μ e).symm
  simp_rw [he, sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at hu
  have hne : (n.factorial : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero n)
  rw [← hu, mul_comm, ENNReal.mul_div_cancel_right hne (by simp)]

/-- Sorting map with the identity assigned to tied configurations, which are
null for an atomless iid sample. -/
def sortIndex (x : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  if hx : Function.Injective x then Classical.choose (sort_exists x hx) else Equiv.refl _

theorem sortIndex_order (x : Fin n → ℝ) (hx : Function.Injective x) :
    x ∈ orderEvent (sortIndex x) := by
  rw [sortIndex, dif_pos hx]
  exact Classical.choose_spec (sort_exists x hx)

theorem measurable_sortIndex [MeasurableSpace (Equiv.Perm (Fin n))] :
    Measurable (sortIndex (n := n)) := by
  apply measurable_to_countable'
  intro e
  have hm : MeasurableSet {x : Fin n → ℝ | Function.Injective x} := by
    rw [← iUnion_orderEvent]
    exact MeasurableSet.iUnion measurable_orderEvent
  have he : sortIndex ⁻¹' {e} =
      orderEvent e ∪ (if e = Equiv.refl (Fin n) then
        {x : Fin n → ℝ | Function.Injective x}ᶜ else ∅) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
    by_cases hx : Function.Injective x
    · have h : sortIndex x = e ↔ x ∈ orderEvent e :=
        ⟨fun h => h ▸ sortIndex_order x hx,
          fun h => sort_unique (sortIndex_order x hx) h⟩
      by_cases he : e = Equiv.refl (Fin n)
      · subst e
        simp [hx,h]
      · simp [he,h]
    · have hn : x ∉ orderEvent e := fun he =>
        hx ((show StrictMono (x ∘ e) from he).injective.of_comp_right e.surjective)
      by_cases he : e = Equiv.refl (Fin n) <;> simp [sortIndex,hx,hn,he,eq_comm]
  rw [he]
  apply (measurable_orderEvent _).union
  split
  · exact hm.compl
  · exact MeasurableSet.empty

variable {A : Type} [Fintype A] [DecidableEq A]

abbrev PatternPerms (labels w : Fin n → A) := {e : Equiv.Perm (Fin n) // labels ∘ e = w}

abbrev LabelFiberEquivs (labels w : Fin n → A) :=
  ∀ a, {i // w i = a} ≃ {i // labels i = a}

/-- A matching permutation is exactly a separate bijection for
each occurrence class. -/
def labelFiberEquiv (labels w : Fin n → A) :
    PatternPerms labels w ≃ LabelFiberEquivs labels w where
  toFun f a := f.val.subtypeEquiv fun i => by
    have h := congrFun f.property i
    change labels (f.val i) = w i at h
    change w i = a ↔ labels (f.val i) = a
    rw [← h]
  invFun f :=
    let e : Equiv.Perm (Fin n) :=
      (Equiv.sigmaFiberEquiv w).symm.trans
        ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv labels))
    ⟨e, funext fun i => (f (w i) ⟨i,rfl⟩).property⟩
  left_inv f := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rfl
  right_inv f := by
    funext a
    apply Equiv.ext
    rintro ⟨i,ha⟩
    subst a
    rfl

theorem card_patternPerms (labels w : Fin n → A)
    (h : ∀ a, PS.ClockAssignment.count w a = PS.ClockAssignment.count labels a) :
    Fintype.card (PatternPerms labels w) =
      ∏ a, (PS.ClockAssignment.count w a).factorial := by
  rw [Fintype.card_congr (labelFiberEquiv labels w), Fintype.card_pi]
  apply prod_congr rfl
  intro a _
  have hc : Fintype.card {i // w i = a} = Fintype.card {i // labels i = a} := by
    rw [← PS.ClockAssignment.count_eq_fiber, ← PS.ClockAssignment.count_eq_fiber]
    exact h a
  have he : {i // w i = a} ≃ {i // labels i = a} :=
    Classical.choice (Fintype.card_eq.mp hc)
  rw [Fintype.card_equiv he, ← PS.ClockAssignment.count_eq_fiber]

/-- The chronological label word is uniformly distributed among all words
with the same multiplicities as the fixed list of labels. -/
theorem chronological_pattern_probability (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NoAtoms μ] (labels w : Fin n → A)
    (h : ∀ a, PS.ClockAssignment.count w a = PS.ClockAssignment.count labels a) :
    Measure.pi (fun _ : Fin n => μ) {x | labels ∘ sortIndex x = w} =
      (∏ a, ((PS.ClockAssignment.count w a).factorial : ℝ≥0∞)) /
        (n.factorial : ℝ≥0∞) := by
  let P := Measure.pi (fun _ : Fin n => μ)
  let E (f : PatternPerms labels w) := orderEvent f.val
  have he : {x | labels ∘ sortIndex x = w} =ᵐ[P] ⋃ f, E f :=
    (distinct_ae μ).mono fun x hx => by
      apply propext
      change labels ∘ sortIndex x = w ↔ x ∈ ⋃ f, E f
      rw [Set.mem_iUnion]
      constructor
      · intro hw
        exact ⟨⟨sortIndex x, hw⟩, sortIndex_order x hx⟩
      · rintro ⟨f, hf⟩
        rw [sort_unique (sortIndex_order x hx) hf]
        exact f.property
  calc
    _ = P (⋃ f, E f) := measure_congr he
    _ = ∑ f, P (E f) := by
      rw [measure_iUnion (fun f g hf => orderEvent_disjoint (fun h' => hf (Subtype.ext h')))
        (fun f => measurable_orderEvent f.val), tsum_fintype]
    _ = _ := by
      simp only [P,E,orderEvent_probability,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [card_patternPerms labels w h, Nat.cast_prod, div_eq_mul_inv, one_mul, div_eq_mul_inv]

end PS.ClockSortLaw
