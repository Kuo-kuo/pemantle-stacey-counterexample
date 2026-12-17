import PS.ClockWordMass
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic

/-! Exact count-array atoms on a deterministic grid without collisions. -/
namespace PS.ClockSimpleBins
open Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def oneCount (x : Option I) : I → ℕ :=
  fun i => if x = some i then 1 else 0

theorem poisson_singleton (r : ℝ≥0) (n : ℕ) :
    poissonMeasure r {n} = ENNReal.ofReal (poissonPMFReal r n) := by
  rw [poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

theorem product_singleton (μ : I → Measure ℕ) [∀ i, SigmaFinite (μ i)] (v : I → ℕ) :
    Measure.pi μ {v} = ∏ i, μ i {v i} := by
  have h : {v} = Set.pi Set.univ (fun i => {v i}) := by ext w; simp [funext_iff]
  rw [h,Measure.pi_pi]

theorem product_poisson_atom (ρ : I → ℝ≥0) (v : I → ℕ) :
    (Measure.pi fun i => poissonMeasure (ρ i)) {v} =
    ENNReal.ofReal (∏ i, poissonPMFReal (ρ i) (v i)) := by
  rw [product_singleton, ENNReal.ofReal_prod_of_nonneg (fun _ _ => poissonPMFReal_nonneg)]
  exact Finset.prod_congr rfl (fun i _ => poisson_singleton _ _)

def total (ρ : I → ℝ≥0) : ℝ≥0 := ∑ i, ρ i

theorem empty_atom (ρ : I → ℝ≥0) (t : ℝ≥0) :
    (Measure.pi fun i => poissonMeasure (ρ i * t)) {oneCount none} =
      ENNReal.ofReal (Real.exp (-((total ρ : ℝ)*(t:ℝ)))) := by
  rw [product_poisson_atom]
  congr 1
  simp only [oneCount, reduceCtorEq, if_false, poissonPMFReal, pow_zero, mul_one,
    Nat.factorial_zero, Nat.cast_one, div_one, ← Real.exp_sum, NNReal.coe_mul, Finset.sum_neg_distrib,
    ← sum_mul, total, NNReal.coe_sum]

theorem single_atom (ρ : I → ℝ≥0) (t : ℝ≥0) (i : I) :
    (Measure.pi fun j => poissonMeasure (ρ j * t)) {oneCount (some i)} =
      ENNReal.ofReal (Real.exp (-((total ρ : ℝ)*(t:ℝ))) * ((ρ i:ℝ)*(t:ℝ))) := by
  classical
  rw [product_poisson_atom]
  congr 1
  have hh (j : I) : poissonPMFReal (ρ j * t) (oneCount (some i) j) =
      Real.exp (-((ρ j:ℝ)*(t:ℝ))) * (if j = i then ((ρ i:ℝ)*(t:ℝ)) else 1) := by
    by_cases h : j = i
    · subst j
      simp [oneCount,poissonPMFReal,NNReal.coe_mul]
    · simp [oneCount,poissonPMFReal,NNReal.coe_mul,h,Ne.symm h]
  simp_rw [hh]
  rw [prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, ← sum_mul,
    Finset.prod_eq_single i]
  · simp [total,NNReal.coe_sum]
  · intro j _ hj
    simp [hj]
  · simp

def optionWeight (ρ : I → ℝ≥0) (x : Option I) : ℝ :=
  match x with
  | none => 1
  | some i => (ρ i:ℝ) / (total ρ:ℝ)

def shapeAtom (R t : ℝ≥0) (x : Option I) : ℝ :=
  Real.exp (-((R:ℝ)*(t:ℝ))) * (if x.isSome then (R:ℝ)*(t:ℝ) else 1)

theorem simple_bin_atom (ρ : I → ℝ≥0) (t : ℝ≥0) (hρ : 0 < total ρ) (x : Option I) :
    (Measure.pi fun i => poissonMeasure (ρ i*t)) {oneCount x} =
      ENNReal.ofReal (shapeAtom (total ρ) t x * optionWeight ρ x) := by
  cases x with
  | none => simpa [shapeAtom,optionWeight] using empty_atom ρ t
  | some i =>
    rw [single_atom]
    congr 1
    simp only [shapeAtom,optionWeight,Option.isSome_some,if_true]
    have h : (total ρ : ℝ) ≠ 0 := by exact_mod_cast hρ.ne'
    field_simp
    ring

theorem array_atom (ρ : I → ℝ≥0) (t : J → ℝ≥0) (hρ : 0 < total ρ)
    (x : J → Option I) :
    (Measure.pi fun j => Measure.pi fun i => poissonMeasure (ρ i * t j))
      {fun j => oneCount (x j)} =
      ENNReal.ofReal ((∏ j, shapeAtom (total ρ) (t j) (x j)) *
        ∏ j, optionWeight ρ (x j)) := by
  have he : {fun j => oneCount (x j)} = Set.pi Set.univ (fun j => {oneCount (x j)}) := by
    ext w
    simp [funext_iff]
  rw [he, Measure.pi_pi, ← Finset.prod_mul_distrib,
    ENNReal.ofReal_prod_of_nonneg]
  · exact Finset.prod_congr rfl (fun j _ => simple_bin_atom ρ (t j) hρ (x j))
  · intro j _
    have h1 : 0 ≤ shapeAtom (total ρ) (t j) (x j) := by
      unfold shapeAtom
      exact mul_nonneg (Real.exp_nonneg _) (by split <;> positivity)
    have h2 : 0 ≤ optionWeight ρ (x j) := by
      cases h : x j <;> simp [optionWeight,h] <;> positivity
    exact mul_nonneg h1 h2

def onShape (B : Finset J) (f : B → I) (j : J) : Option I :=
  if h : j ∈ B then some (f ⟨j,h⟩) else none

def occupancyMass (R : ℝ≥0) (t : J → ℝ≥0) (B : Finset J) : ℝ :=
  ∏ j, Real.exp (-((R:ℝ)*(t j:ℝ))) * (if j ∈ B then (R:ℝ)*(t j:ℝ) else 1)

def labelWeight (ρ : I → ℝ≥0) (i : I) : ℝ≥0∞ :=
  ENNReal.ofReal ((ρ i:ℝ)/(total ρ:ℝ))

theorem sum_labelWeight (ρ : I → ℝ≥0) (hρ : 0 < total ρ) :
    (∑ i, labelWeight ρ i) = 1 := by
  unfold labelWeight
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  simp only [div_eq_mul_inv, ← sum_mul]
  have he : (∑ i, (ρ i:ℝ)) = (total ρ:ℝ) := by simp [total,NNReal.coe_sum]
  rw [he,mul_inv_cancel₀,ENNReal.ofReal_one]
  exact_mod_cast hρ.ne'

omit [Fintype I] in
theorem oneCount_injective : Function.Injective (oneCount (I := I)) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j => have f := congrFun h j; simp [oneCount] at f
  | some i =>
    have f := congrFun h i
    cases b with
    | none => simp [oneCount] at f
    | some j =>
      by_contra hh
      have hji : j ≠ i := fun he => hh (congrArg some he.symm)
      simp [oneCount,hji] at f

omit [Fintype I] [Fintype J] in
theorem shape_assignment_injective (B : Finset J) :
    Function.Injective (fun (f : B → I) j => oneCount (onShape B f j)) := by
  intro f g h
  funext j
  have hj := oneCount_injective (congrFun h j.1)
  simpa [onShape,j.2] using hj

theorem shape_assignment_atom (ρ : I → ℝ≥0) (t : J → ℝ≥0) (hρ : 0 < total ρ)
    (B : Finset J) (f : B → I) :
    (Measure.pi fun j => Measure.pi fun i => poissonMeasure (ρ i * t j))
      {fun j => oneCount (onShape B f j)} =
      ENNReal.ofReal (occupancyMass (total ρ) t B) * ∏ j : B, labelWeight ρ (f j) := by
  rw [array_atom ρ t hρ]
  have hshape j : shapeAtom (total ρ) (t j) (onShape B f j) =
      Real.exp (-((total ρ:ℝ)*(t j:ℝ))) *
        (if j ∈ B then (total ρ:ℝ)*(t j:ℝ) else 1) := by
    by_cases h : j ∈ B <;> simp [onShape,shapeAtom,h]
  simp_rw [hshape]
  change ENNReal.ofReal (occupancyMass (total ρ) t B *
    ∏ j, optionWeight ρ (onShape B f j)) = _
  have hn : 0 ≤ occupancyMass (total ρ) t B := by
    unfold occupancyMass
    exact Finset.prod_nonneg (fun j _ => mul_nonneg (Real.exp_nonneg _) (by split <;> positivity))
  rw [ENNReal.ofReal_mul hn, ENNReal.ofReal_prod_of_nonneg]
  · congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset J))
      (p := fun j => j ∈ B)]
    have hnot : (∏ j ∈ Finset.univ.filter (fun j => j ∉ B),
        ENNReal.ofReal (optionWeight ρ (onShape B f j))) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      simp [onShape,optionWeight,(Finset.mem_filter.mp hj).2]
    rw [hnot,mul_one]
    have he : (Finset.univ.filter fun j => j ∈ B) = B := by ext j; simp
    rw [he, ← Finset.prod_finset_coe]
    apply Finset.prod_congr rfl
    intro j _
    simp [labelWeight,onShape,j.2,optionWeight]
  · intro j _
    by_cases hj : j ∈ B <;> simp [onShape,optionWeight,hj] <;> positivity

/-- Summing all labels on one prescribed simple occupancy shape leaves
only its probability. No conditioning on a zero-mass event is used. -/
theorem shape_probability (ρ : I → ℝ≥0) (t : J → ℝ≥0) (hρ : 0 < total ρ)
    (B : Finset J) :
    (Measure.pi fun j => Measure.pi fun i => poissonMeasure (ρ i * t j))
      (Set.range fun (f : B → I) j => oneCount (onShape B f j)) =
        ENNReal.ofReal (occupancyMass (total ρ) t B) := by
  classical
  rw [show (Set.range fun (f : B → I) j => oneCount (onShape B f j)) =
      ⋃ f : B → I, {fun j => oneCount (onShape B f j)} by ext; simp [eq_comm]]
  rw [measure_iUnion]
  · simp_rw [shape_assignment_atom ρ t hρ]
    rw [tsum_fintype, ← Finset.mul_sum, ← Fintype.prod_sum]
    simp [sum_labelWeight ρ hρ]
  · intro f g hfg
    exact Set.disjoint_singleton.mpr (fun h => hfg (shape_assignment_injective B h))
  · intro f
    exact measurableSet_singleton _

def shapeEvent (B : Finset J) : Set (J → I → ℕ) :=
  Set.range (fun (f : B → I) j => oneCount (onShape B f j))

omit [Fintype I] [Fintype J] in
theorem onShape_isSome {B : Finset J} (f : B → I) (j : J) :
    (onShape B f j).isSome = true ↔ j ∈ B := by
  by_cases h : j ∈ B <;> simp [onShape,h]

omit [Fintype I] [Fintype J] in
theorem shapeEvents_disjoint : Pairwise (fun B C : Finset J =>
    Disjoint (shapeEvent (I := I) B) (shapeEvent (I := I) C)) := by
  intro B C hBC
  apply Set.disjoint_left.mpr
  rintro v ⟨f,rfl⟩ ⟨g,hg⟩
  apply hBC
  ext j
  have h := oneCount_injective (congrFun hg j)
  rw [← onShape_isSome f, ← onShape_isSome g, h]

abbrev Shapes (J : Type) (k : ℕ) := {B : Finset J // B.card = k}

def labelOn {k : ℕ} (w : Fin k → I) (B : Shapes J k)
    (e : (B.1 : Type) ≃ Fin k) : B.1 → I := w ∘ e

/-- If each occupied bin has one mark, the chronological label word at a
given length has the iid label product as an exact factor. The equivalence
used to read occupied bins can be their increasing time enumeration. -/
theorem word_on_simple_grid (ρ : I → ℝ≥0) (t : J → ℝ≥0) (hρ : 0 < total ρ)
    {k : ℕ} (w : Fin k → I)
    (e : ∀ B : Shapes J k, (B.1 : Type) ≃ Fin k) :
    (Measure.pi fun j => Measure.pi fun i => poissonMeasure (ρ i * t j))
      (⋃ B : Shapes J k, {fun j => oneCount (onShape B.1 (labelOn w B (e B)) j)}) =
      (∏ i, labelWeight ρ (w i)) *
      (Measure.pi fun j => Measure.pi fun i => poissonMeasure (ρ i * t j))
        (⋃ B : Shapes J k, shapeEvent (I := I) B.1) := by
  classical
  let μ := Measure.pi fun j => Measure.pi fun i => poissonMeasure (ρ i * t j)
  let S (B : Shapes J k) : Set (J → I → ℕ) :=
    {fun j => oneCount (onShape B.1 (labelOn w B (e B)) j)}
  have hs (B : Shapes J k) : S B ⊆ shapeEvent (I := I) B.1 := by
    rintro _ rfl
    exact ⟨labelOn w B (e B),rfl⟩
  have hd : Pairwise (fun B C : Shapes J k => Disjoint (shapeEvent (I := I) B.1)
      (shapeEvent (I := I) C.1)) :=
    fun B C h => shapeEvents_disjoint (fun e => h (Subtype.ext e))
  have hm (B : Shapes J k) : MeasurableSet (shapeEvent (I := I) B.1) := by
    apply (Set.countable_range _).measurableSet
  have hS (B : Shapes J k) : MeasurableSet (S B) := measurableSet_singleton _
  change μ (⋃ B, S B) = _ * μ (⋃ B : Shapes J k, shapeEvent (I := I) B.1)
  rw [measure_iUnion (fun B C h => (hd h).mono (hs B) (hs C)) hS, measure_iUnion hd hm,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro B
  change μ (S B) = _ * μ (shapeEvent (I := I) B.1)
  have hsh : μ (shapeEvent (I := I) B.1) = ENNReal.ofReal (occupancyMass (total ρ) t B.1) :=
    shape_probability ρ t hρ B.1
  rw [show μ (S B) = _ from shape_assignment_atom ρ t hρ _ _, hsh]
  rw [mul_comm (∏ i, labelWeight ρ (w i))]
  congr 1
  apply Fintype.prod_equiv (e B)
  intro j
  rfl

end
end PS.ClockSimpleBins
