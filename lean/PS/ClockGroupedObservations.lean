import PS.ClockCountSum
import PS.ClockIndependenceLimit

/-! General independence of finite groups of window count observations. -/
namespace PS.ClockGroupedObservations
open Set Finset MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem independent_grouped {J B : Type*} [MeasurableSpace B] {X : I → Ω → ℕ}
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (S : J → Finset I) (hS : ∀ j k, j ≠ k → Disjoint (S j) (S k))
    (g : ∀ j, (S j → ℕ) → B) :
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

end
end PS.ClockGroupedObservations
