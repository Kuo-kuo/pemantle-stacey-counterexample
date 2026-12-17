import PS.ConcreteFilled
import PS.Transfer
import PS.ConcreteBridgePaths

/-! One concrete bottom level and one window/leaf choice, aligned with
both the constructed graph and the numerical survival recursion. -/
open Real Finset MeasureTheory
open scoped Classical NNReal ENNReal
noncomputable section
namespace PS.ConcreteBaseChoice

open ExpanderThreshold ExpanderExist Recurrence

def bottomLevel : ℕ := start-1

theorem start_gt_threshold : 1000000000000 < start := by
  have hc : (1000000:ℝ) ≤ exp 1000 := by
    have h₁ : (251:ℝ) ≤ exp 250 := by
      linarith [add_one_le_exp 250]
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 251) h₁ 4
    rw [← exp_nat_mul] at hp
    norm_num at hp ⊢
    linarith
  have hd : 1000000 ≤ degreeParameter := by
    have hh : (1000000:ℝ) ≤ degreeParameter := hc.trans degreeParameter_ge_exp
    exact_mod_cast hh
  have hb : Nat.choose 1000000 3 ≤ Nat.choose degreeParameter 3 := Nat.choose_mono 3 hd
  have hv : Nat.choose 1000000 3 = 166666166667000000 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    norm_num [Nat.descFactorial,Nat.factorial]
  rw [hv] at hb
  exact lt_of_lt_of_le (show 1000000000000 < 16*degreeParameter.choose 3+1 by omega)
    (le_max_right _ _)

theorem bottomLevel_succ : bottomLevel+1 = start := by
  unfold bottomLevel
  have := start_pos
  omega

theorem bottomLevel_ge : 1000000000000 ≤ bottomLevel := by
  have h := start_gt_threshold
  unfold bottomLevel
  omega

theorem bottom_length_pos : 0 < L bottomLevel := by
  suffices h : ∀ j, 0 < L j from h _
  intro j
  induction j with
  | zero => decide
  | succ j ih =>
    rw [L]
    have hB : (0:ℝ) < exp ((j+1:ℕ):ℝ) := exp_pos _
    have hceil : 0 < (B (j+1):ℝ) := hB.trans_le (Nat.le_ceil _)
    exact Nat.mul_pos (by exact_mod_cast hceil) ih

def bottomWindowBudget (δ : ℝ≥0) (Z : ℕ) : Prop :=
  ((((L bottomLevel)-1:ℕ):ℝ) * (1-Star.witness Scale.lam δ Z) ≤ budget bottomLevel) ∧
  1 - Star.witness Scale.lam δ Z ^ (L bottomLevel-1) ≤ budget bottomLevel

/-- A single positive width and threshold work for all larger star sizes.
The original graph already chooses its long star arm after fixing Z. -/
theorem bottom_parameters :
    ∃ δ : ℝ≥0, 0 < δ ∧ (δ:ℝ) < 1/2 ∧ ∃ N : ℕ, ∀ Z ≥ N, bottomWindowBudget δ Z := by
  obtain ⟨δ,hδ,hδ',N,hN⟩ := Star.base_star bottomLevel (L bottomLevel)
  exact ⟨⟨δ,hδ.le⟩,hδ,hδ',N,hN⟩

theorem bottom_positive_star :
    ∃ (δ : ℝ≥0) (Z : ℕ), 0 < δ ∧ (δ:ℝ) < 1/2 ∧ 0 < Z ∧ bottomWindowBudget δ Z := by
  obtain ⟨δ,hδ,hδ',N,hN⟩ := bottom_parameters
  exact ⟨δ,N+1,hδ,hδ',Nat.succ_pos _,hN (N+1) (Nat.le_succ _)⟩

theorem bottom_bad_mass {δ : ℝ≥0} {Z : ℕ} (h : bottomWindowBudget δ Z) :
    (∑ x : Fin (L bottomLevel-1) → Star.Outcome Z,
       if ∀ i, Star.Good (x i) then 0 else ∏ i, Star.weight Scale.lam δ (x i)) ≤
      budget bottomLevel := by
  have ht : (∑ x : Fin (L bottomLevel-1) → Star.Outcome Z,
    ∏ i, Star.weight Scale.lam δ (x i)) = 1 := by
    simpa only [Star.weight_sum,prod_const_one] using
      (Fintype.prod_sum (fun (_ : Fin (L bottomLevel-1)) (a : Star.Outcome Z) =>
        Star.weight Scale.lam δ a)).symm
  have he := h.2
  rw [← Star.block_mass,← ht,← sum_sub_distrib] at he
  refine le_trans (le_of_eq ?_) he
  apply sum_congr rfl
  intro x _
  split <;> simp

/-- Numerical choice applied to a bottom certificate on the common space,
without selecting a new δ after the common process is constructed. -/
theorem bottom_certificate_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} {δ : ℝ≥0} {Z : ℕ} (hδ : 0 < δ)
    (h : bottomWindowBudget δ Z) (cert : Transfer.Base μ (L bottomLevel) Z δ E) :
    (μ E).toReal ≤ budget bottomLevel := by
  obtain ⟨sample,law,sound⟩ := cert
  have h : μ E ≤ ENNReal.ofReal (budget bottomLevel) := by
    refine Transfer.observe sample _ ?_ ?_ (bottom_bad_mass h)
    · intro x
      split
      · exact le_rfl
      · exact prod_nonneg fun i _ => Star.weight_nonneg (exp_pos _) hδ _
    · intro x
      split
      · rename_i hgood
        have hem : E ∩ {ω | sample ω = x} = ∅ := by
          apply Set.not_nonempty_iff_eq_empty.mp
          rintro ⟨ω,he,hx⟩
          exact sound ω he ((show sample ω = x from hx).symm ▸ hgood)
        simp [hem]
      · rw [← law]
        exact measure_mono Set.inter_subset_right
  simpa [ENNReal.toReal_ofReal (show 0 ≤ budget bottomLevel from (exp_pos _).le)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h


open ProbabilityTheory InfinitePath CertificatesPaths Certificates Concrete ConcreteBridgePaths

/-- The concrete bottom event in the very same augmented graph used by
the higher-level arm certificates. Only its shared-clock count law and
pathwise count identification remain as inputs. -/
theorem concrete_bottom_bad_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℕ} {δ : ℝ≥0} (hδ : 0 < δ)
    (hδ' : (δ:ℝ) < 1/2) (h : bottomWindowBudget δ Z) (t : ℝ)
    (M : Ω → Marks) (N : Fin (L bottomLevel-1) × StarChannel Z → Ω → ℕ)
    (hN : ∀ i, Measurable (N i)) (hind : iIndepFun N μ)
    (hu : ∀ i, Measure.map (N i) μ = poissonMeasure (starMean δ i.2))
    (hcount : ∀ ω (k : Fin (L bottomLevel-1)),
      StarCountOK (M ω) 0 (starLeaf Z) (t+(k:ℕ)) δ (fun c => N (k,c) ω)) :
    (μ {ω | ¬ ∀ k : Fin (L bottomLevel-1),
      ∃ l, Reach (augmented Z) (M ω) 0 (t+(k:ℕ)) 0 (t+(k:ℕ)+1) l}).toReal ≤
      budget bottomLevel :=
  bottom_certificate_bound hδ h
    (base_marks t δ hδ' (star_leaf_edge Z) M N hN hind hu hcount)

end PS.ConcreteBaseChoice
