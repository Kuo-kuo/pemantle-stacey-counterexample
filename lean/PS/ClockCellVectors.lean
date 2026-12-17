import PS.ClockSpace
import PS.ClockSplitMeasure

/-! Independence lifts from product laws of bin vectors inside each
unit cell to all bins of all cells together. This matters because
a single deterministic time refinement may use many cells and clocks. -/
namespace PS.ClockCellVectors
open MeasureTheory ProbabilityTheory Set Finset ClockSpace
open scoped ENNReal NNReal
noncomputable section

abbrev CI := Clock × ℕ

theorem independent_cells (r : ℝ≥0) :
    iIndepFun (fun (i : CI) (ω : Sample) => ω i) (law r) := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.2
  intro s A hA
  have h : (⋂ i ∈ s, (fun ω : Sample => ω i) ⁻¹' A i) = Set.pi (↑s : Set CI) A := by
    ext ω; simp [Set.mem_pi]
  rw [h, cell_cylinder _ _ _ hA]
  apply Finset.prod_congr rfl
  intro i hi
  have hsingle : ((fun ω : Sample => ω i) ⁻¹' A i) = Set.pi (↑({i} : Finset CI)) A := by
    ext ω; simp [Set.mem_pi]
  rw [hsingle, cell_cylinder r {i} A (fun j hj => hA j (Finset.mem_singleton.mp hj ▸ hi))]
  simp

theorem cell_map (r : ℝ≥0) (i : CI) :
    Measure.map (fun ω : Sample => ω i) (law r) = cellLaw (rate r i.1) := by
  ext A hA
  rw [Measure.map_apply (measurable_pi_apply i) hA]
  rw [show ((fun ω : Sample => ω i) ⁻¹' A) = Set.pi (↑({i} : Finset CI)) (fun _ => A) by
    ext ω; simp [Set.mem_pi]]
  simpa using cell_cylinder r {i} (fun _ => A) (fun _ _ => hA)

theorem finite_obs_map {J : Type} [Fintype J] (r : ℝ≥0)
    (X : CI → Cell → J → ℕ) (hX : ∀ i, Measurable (X i))
    (ν : CI → J → Measure ℕ) [∀ i j, IsProbabilityMeasure (ν i j)]
    (hν : ∀ i, Measure.map (X i) (cellLaw (rate r i.1)) = Measure.pi (ν i))
    (ij : CI × J) :
    Measure.map (fun ω : Sample => X ij.1 (ω ij.1) ij.2) (law r) = ν ij.1 ij.2 := by
  classical
  ext A hA
  let i := ij.1
  let j := ij.2
  let B : J → Set ℕ := fun z => if z = j then A else univ
  classical
  have hB : MeasurableSet (Set.pi (Set.univ : Set J) B) :=
    MeasurableSet.univ_pi (fun z => by unfold B; split <;> simp [hA])
  have hm : Measurable (fun ω : Sample => X i (ω i)) := (hX i).comp (measurable_pi_apply i)
  have h : Measure.map (fun ω : Sample => X i (ω i)) (law r) = Measure.pi (ν i) := by
    change Measure.map (X i ∘ (fun ω : Sample => ω i)) (law r) = _
    rw [← Measure.map_map (hX i) (measurable_pi_apply _),cell_map,hν]
  have he : {ω : Sample | X i (ω i) j ∈ A} =
      (fun ω : Sample => X i (ω i)) ⁻¹' Set.pi Set.univ B := by
    ext ω
    constructor
    · intro H
      intro k hk
      by_cases e : k = j <;> simp [B,e] at *
      exact H
    · intro H
      simpa [B] using H j (Set.mem_univ j)
  change (Measure.map (fun ω : Sample => X i (ω i) j) (law r)) A = ν i j A
  have hm' : Measurable (fun ω : Sample => X i (ω i) j) :=
    (measurable_pi_apply j).comp hm
  rw [Measure.map_apply hm' hA]
  change law r {ω : Sample | X i (ω i) j ∈ A} = _
  rw [he, ← Measure.map_apply hm hB, h, Measure.pi_pi]
  rw [Finset.prod_eq_single j]
  · simp [B]
  · intro z _ hz
    simp [B,hz]
  · simp

/-- Flatten independent cells with law a product in each cell.
This assertion uses actual finite-dimensional product laws, not just
the pairwise independence of the underlying counts. -/
theorem independent_bins {J : Type} [Fintype J] (r : ℝ≥0)
    (X : CI → Cell → J → ℕ) (hX : ∀ i, Measurable (X i))
    (ν : CI → J → Measure ℕ) [∀ i j, IsProbabilityMeasure (ν i j)]
    (hν : ∀ i, Measure.map (X i) (cellLaw (rate r i.1)) = Measure.pi (ν i)) :
    iIndepFun (fun (ij : CI × J) (ω : Sample) => X ij.1 (ω ij.1) ij.2) (law r) := by
  classical
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.2
  intro s A hA
  let Bs (i : CI) (j : J) : Set ℕ := if (i,j) ∈ s then A (i,j) else univ
  let B (i : CI) : Set Cell := X i ⁻¹' Set.pi Set.univ (Bs i)
  have hBs (i : CI) (j : J) : MeasurableSet (Bs i j) :=
    if h : (i,j) ∈ s then by simp [Bs, h, hA _ h] else by simp [Bs,h]
  have hB (i : CI) : MeasurableSet (Set.pi (Set.univ : Set J) (Bs i)) :=
    MeasurableSet.univ_pi (hBs i)
  have hEq : (⋂ ij ∈ s, (fun ω : Sample => X ij.1 (ω ij.1) ij.2) ⁻¹' A ij) =
      Set.pi (↑(s.image Prod.fst) : Set CI) B := by
    ext ω
    constructor
    · intro H i hi
      change X i (ω i) ∈ Set.pi Set.univ (Bs i)
      intro j hj
      by_cases hij : (i,j) ∈ s
      · have hh := Set.mem_iInter₂.mp H (i,j) hij
        simpa [Bs,hij] using hh
      · simp [Bs,hij]
    · intro H
      apply Set.mem_iInter₂.mpr
      intro ij hij
      have h := H ij.1 (Finset.mem_image_of_mem _ hij)
      have hh := h ij.2 (Set.mem_univ ij.2)
      simpa [B, Bs,hij] using hh
  rw [hEq, cell_cylinder _ _ _ (fun i _ => hX i (hB i))]
  have hμ (i : CI) : cellLaw (rate r i.1) (B i) = ∏ j, ν i j (Bs i j) := by
    exact (Measure.map_apply (hX i) (hB i)).symm.trans (by rw [hν, Measure.pi_pi])
  have hr (ij : CI × J) :
      law r ((fun ω : Sample => X ij.1 (ω ij.1) ij.2) ⁻¹' A ij) = ν ij.1 ij.2 (A ij) := by
    rw [← finite_obs_map r X hX ν hν ij]
    exact (Measure.map_apply ((measurable_pi_apply ij.2).comp
      ((hX ij.1).comp (measurable_pi_apply ij.1))) (MeasurableSet.of_discrete)).symm
  refine Eq.trans (Finset.prod_congr rfl (fun i _ => hμ i)) ?_
  refine Eq.trans ?_ (Finset.prod_congr rfl (fun ij _ => (hr ij).symm))
  have hh : ∀ ij ∈ s, (Prod.fst ij) ∈ s.image Prod.fst :=
    fun ij hij => Finset.mem_image_of_mem _ hij
  rw [← Finset.prod_fiberwise_of_maps_to hh (fun ij => ν ij.1 ij.2 (A ij))]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset J))
    (p := fun j => (i,j) ∈ s)]
  have hnot : (∏ j ∈ Finset.univ.filter (fun j : J => ¬ (i,j) ∈ s), ν i j (Bs i j)) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    simp [Bs,(Finset.mem_filter.mp hj).2]
  rw [hnot,mul_one]
  apply Finset.prod_bij (fun j _ => (i,j))
  · intro j hj
    simp [(Finset.mem_filter.mp hj).2]
  · intro _ _ _ _ h
    exact congrArg Prod.snd h
  · rintro ⟨k,j⟩ hj
    obtain ⟨hkj,rfl⟩ := Finset.mem_filter.mp hj
    exact ⟨j, by simp [hkj], rfl⟩
  · intro j hj
    simp [Bs,(Finset.mem_filter.mp hj).2]

theorem independent_actual_bins {J : Type} [Fintype J] [DecidableEq J] (r : ℝ≥0)
    (f : CI → ℝ → J) (hf : ∀ i j, MeasurableSet {x | f i x = j}) :
    iIndepFun (fun (ij : CI × J) (ω : Sample) =>
      ClockSplitMeasure.allCounts (f ij.1) (ω ij.1) ij.2) (law r) :=
  independent_bins r (fun i => ClockSplitMeasure.allCounts (f i))
    (fun i => ClockSplitMeasure.measurable_allCounts (f i) (hf i))
    (fun i j => poissonMeasure (rate r i.1 * ClockSplitMeasure.proportion (f i) j))
    (fun i => ClockSplitMeasure.allCounts_map (rate r i.1) (f i) (hf i))

theorem actual_bin_map {J : Type} [Fintype J] [DecidableEq J] (r : ℝ≥0)
    (f : CI → ℝ → J) (hf : ∀ i j, MeasurableSet {x | f i x = j}) (ij : CI × J) :
    Measure.map (fun ω : Sample => ClockSplitMeasure.allCounts (f ij.1) (ω ij.1) ij.2) (law r) =
      poissonMeasure (rate r ij.1.1 * ClockSplitMeasure.proportion (f ij.1) ij.2) :=
  finite_obs_map r (fun i => ClockSplitMeasure.allCounts (f i))
    (fun i => ClockSplitMeasure.measurable_allCounts (f i) (hf i))
    (fun i j => poissonMeasure (rate r i.1 * ClockSplitMeasure.proportion (f i) j))
    (fun i => ClockSplitMeasure.allCounts_map (rate r i.1) (f i) (hf i)) ij

end
end PS.ClockCellVectors
