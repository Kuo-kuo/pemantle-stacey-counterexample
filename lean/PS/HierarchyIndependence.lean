import PS.Hierarchy

/-! From the law of a single clock observation to independence of
different subblocks. The sample must represent both children on the
same outcome and must have the joint product law, not just marginals. -/
open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace PS.HierarchyIndependence
open Hierarchy Recurrence Fresh

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {I : Type} [Fintype I] {W : I → Type} [∀ i, Fintype (W i)]
variable (P : Law W) (sample : Ω → World W)
variable (hm : Observable sample)
variable (law : ∀ x, μ {ω | sample ω = x} = ENNReal.ofReal (wt P x))

def flag (Q : World W → Prop) (x : World W) : ℝ := if Q x then 1 else 0

omit [Fintype I] [∀ i, Fintype (W i)] in
theorem flag_nonneg (Q : World W → Prop) (x : World W) :
    0 ≤ flag Q x := by
  unfold flag
  split <;> norm_num

include P sample hm law

theorem flag_mass (Q : World W → Prop) :
    μ {ω | Q (sample ω)} = ENNReal.ofReal (avg P (flag Q)) := by
  let F : Finset (World W) := univ.filter Q
  let A : World W → Set Ω := fun x => {ω | sample ω = x}
  have hA : {ω | Q (sample ω)} = ⋃ x ∈ F, A x := by
    ext ω
    simp only [F, A, Set.mem_setOf_eq, Set.mem_iUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨sample ω,h,rfl⟩, fun ⟨x,h,he⟩ => he.symm ▸ h⟩
  have hd : (↑F : Set (World W)).PairwiseDisjoint A := by
    intro x _ y _ hxy
    refine Set.disjoint_left.mpr ?_
    intro ω hx hy
    exact hxy (hx.symm.trans hy)
  rw [hA, measure_biUnion_finset hd (fun x _ => hm x)]
  simp_rw [show ∀ x, μ (A x) = ENNReal.ofReal (wt P x) from law]
  have hpos : ∀ x : World W, 0 ≤ wt P x := fun x =>
    Finset.prod_nonneg (fun i _ => P.pos i (x i))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hpos x)]
  congr 1
  simp only [F, sum_filter, avg, flag]
  exact sum_congr rfl (fun x _ => by split <;> simp)

theorem disjoint_flags {S T : Set I} {A B : World W → Prop} (hd : Disjoint S T)
    (ha : Reads S (flag A)) (hb : Reads T (flag B)) :
    μ ({ω | A (sample ω)} ∩ {ω | B (sample ω)}) =
      μ {ω | A (sample ω)} * μ {ω | B (sample ω)} := by
  have hbt : Reads Sᶜ (flag B) := by
    intro x y he
    apply hb x y
    intro i hi
    exact he i (fun hj => Set.disjoint_left.mp hd hj hi)
  have he : flag (fun x => A x ∧ B x) = fun x => flag A x * flag B x := by
    funext x
    by_cases ha' : A x <;> by_cases hb' : B x <;> simp [flag, ha', hb']
  change μ {ω | A (sample ω) ∧ B (sample ω)} = _
  rw [flag_mass P sample hm law (fun x => A x ∧ B x), he, factor P ha hbt,
    flag_mass P sample hm law A, flag_mass P sample hm law B,
    ENNReal.ofReal_mul]
  exact sum_nonneg (fun x _ => mul_nonneg
    (prod_nonneg fun i _ => P.pos i (x i)) (flag_nonneg A x))

theorem child_flags (D : Data (World W)) (J d r : ℕ) (clock : I → ℝ)
    (hb : ∀ r', Reads (timeSupport clock J r') (D.base r'))
    (hl : ∀ j r' C, Reads (timeSupport clock (j+1) r') (D.bridges j r' C))
    {i k : Fin (B (J+d+1))} (h : i ≠ k) :
    let E := fun a : Fin (B (J+d+1)) =>
      {ω | Hierarchy.run D J d (childId (J+d) r a) (sample ω) = none}
    μ (E i ∩ E k) = μ (E i) * μ (E k) := by
  have hread (a : Fin (B (J+d+1))) :=
    run_reads D J (timeSupport clock) (child_support_subset clock) hb hl d (childId (J+d) r a)
  have hf (a : Fin (B (J+d+1))) :
      Reads (timeSupport clock (J+d) (childId (J+d) r a))
        (flag (fun x => Hierarchy.run D J d (childId (J+d) r a) x = none)) := by
    intro x y he
    by_cases hN : Hierarchy.run D J d (childId (J+d) r a) y = none <;>
      simp [flag, hread a x y he, hN]
  exact disjoint_flags P sample hm law (child_support_disjoint clock (J+d) r h) (hf i) (hf k)

end PS.HierarchyIndependence
