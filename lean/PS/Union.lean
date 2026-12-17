import PS.Survival
import PS.Count

/-! Union estimates for individual errors within one parent block. -/
open Real Finset
noncomputable section
namespace PS.Union
open Recurrence Survival

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem union_bound {ι : Type*} [Fintype ι] (A : ι → Set Ω) {p : ℝ}
    (h : ∀ i, μ (A i) ≤ ENNReal.ofReal p) :
    μ (⋃ i, A i) ≤ ENNReal.ofReal (Fintype.card ι * p) := by
  refine (measure_iUnion_fintype_le μ _).trans ((sum_le_sum (fun i _ => h i)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

/-- One event per left child for failed bridges to the next good child.
Their marginal bounds may be obtained by averaging over lower-level data.
Only pairs of distinct bad children require independence. -/
theorem parent_failure [IsProbabilityMeasure μ] {j n : ℕ} {p : ℝ}
    (bad hazard bridge : Fin (B (j+1)) → Set Ω) (parent : Set Ω)
    (hbad : ∀ i, μ (bad i) ≤ ENNReal.ofReal p)
    (hind : ∀ i k, i ≠ k → μ (bad i ∩ bad k) = μ (bad i) * μ (bad k))
    (hs : ∀ i, μ (hazard i) ≤ ENNReal.ofReal (exp (-(L j:ℝ)/(2*((j:ℝ)+1)^2))))
    (hb : ∀ i, μ (bridge i) ≤ ENNReal.ofReal (exp (-(n:ℝ)/5)))
    (hp : 0 ≤ p)
    (hcover : ∀ ω ∈ parent, (∃ i k, i ≠ k ∧ ω ∈ bad i ∧ ω ∈ bad k) ∨
      (∃ i, ω ∈ hazard i) ∨ (∃ i, ω ∈ bridge i)) :
    (μ parent).toReal ≤ rhs j n p := by
  let pair : Fin (B (j+1)) × Fin (B (j+1)) → Set Ω :=
    fun z => if z.1 = z.2 then ∅ else bad z.1 ∩ bad z.2
  have hh : ∀ z, μ (pair z) ≤ ENNReal.ofReal (p^2) := by
    rintro ⟨i,k⟩
    by_cases h : i = k
    · simp [pair,h]
    · simp only [pair,if_neg h,hind i k h,pow_two,ENNReal.ofReal_mul hp]
      exact mul_le_mul' (hbad i) (hbad k)
  have sub : parent ⊆ ((⋃ z, pair z) ∪ (⋃ i, hazard i)) ∪ (⋃ i, bridge i) := by
    intro ω hw
    rcases hcover ω hw with ⟨i,k,h,hi,hk⟩ | ⟨i,hi⟩ | ⟨i,hi⟩
    · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨(i,k),by simp [pair,h,hi,hk]⟩))
    · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i,hi⟩))
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i,hi⟩)
  have h := (measure_mono sub (μ:=μ)).trans ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans
        (add_le_add (union_bound pair hh) (union_bound hazard hs))) (union_bound bridge hb)))
  simp only [Fintype.card_prod,Fintype.card_fin,← pow_two,Nat.cast_pow] at h
  unfold rhs
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at h
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans ?_
  exact
    (ENNReal.toReal_ofReal (by positivity)).le



/-- The guaranteed count retained from a successful block, when all anchors
are kept at level J and at most one child is skipped at each later step. -/
def floorCount (J : ℕ) : ℕ → ℕ
  | 0 => L 0
  | j+1 => if j < J then L (j+1)
    else (B (j+1)-1)*(floorCount J j-2*trim j)

theorem floor_base (J : ℕ) : floorCount J J = L J := by
  cases J with
  | zero => rfl
  | succ j => simp [floorCount]

theorem floor_step {J j : ℕ} (hj : J ≤ j) :
    floorCount J (j+1) = (B (j+1)-1)*(floorCount J j-2*trim j) := by
  rw [floorCount,if_neg (not_lt.mpr hj)]

theorem floor_dense {J j : ℕ} (hJ : 14000 ≤ J) (hj : J ≤ j) :
    L j ≤ 2*floorCount J j := by
  refine roster_bound hJ (floor_base J).ge ?_ (fun i hi => (floor_step hi).ge) j hj
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact (floor_base J).le
  | succ i hi ih =>
    rw [floor_step hi,L]
    exact Nat.mul_le_mul (Nat.sub_le _ _) ((Nat.sub_le _ _).trans ih)

/-- Assumptions are about individual events, not the recursive bad rate.
For a fixed parent, the failed link indexed by i is to the next good child,
and is empty if no such connection is required. -/
theorem survival [IsProbabilityMeasure μ] (X : Survival.Path Ω) (h : ℕ)
    (ha : ∀ᵐ ω ∂μ, absorbing X ω) {J : ℕ} (hJ : 14000 ≤ J)
    (good : ℕ → Set Ω) (hg : ∀ j ≥ J, MeasurableSet (good j))
    (hb : (μ (good J)ᶜ).toReal ≤ budget J)
    (bad hazard bridge : (j : ℕ) → Fin (B (j+1)) → Set Ω)
    (hbad : ∀ j ≥ J, ∀ i, μ (bad j i) ≤ μ (good j)ᶜ)
    (hind : ∀ j ≥ J, ∀ i k, i ≠ k → μ (bad j i ∩ bad j k) = μ (bad j i) * μ (bad j k))
    (hs : ∀ j ≥ J, ∀ i, μ (hazard j i) ≤ ENNReal.ofReal (exp (-(L j:ℝ)/(2*((j:ℝ)+1)^2))))
    (hbridge : ∀ j ≥ J, ∀ i, μ (bridge j i) ≤ ENNReal.ofReal (exp (-(Count.level (j+1):ℝ)/5)))
    (hcover : ∀ j ≥ J, ∀ ω ∈ (good (j+1))ᶜ, (∃ i k, i ≠ k ∧ ω ∈ bad j i ∧ ω ∈ bad j k) ∨
      (∃ i, ω ∈ hazard j i) ∨ (∃ i, ω ∈ bridge j i))
    (roster : ℕ → Ω → Finset ℕ)
    (base : ∀ ω ∈ good J, 0 ∈ roster J ω)
    (keep : ∀ j ≥ J, ∀ ω ∈ good j, ω ∈ good (j+1) → 0 ∈ roster j ω → 0 ∈ roster (j+1) ω)
    (count : ∀ j ≥ J, ∀ ω ∈ good j, floorCount J j ≤ (roster j ω).card)
    (link : ∀ j ≥ J, ∀ ω ∈ good j, 0 ∈ roster j ω → ∀ t ∈ roster j ω, 0 < t → h ∈ X ω t) :
    ENNReal.ofReal (3/4) ≤ μ (recurrent (fun ω j => h ∈ X ω j)) ∧
    ENNReal.ofReal (3/4) ≤ μ (returns X h) ∧ ENNReal.ofReal (3/4) ≤ μ (alive X) := by
  refine survival_from_recurrence μ X h ha hJ Count.level (fun j _ => Count.level_upper _)
    good hg hb ?_ roster base keep ?_ link
  · intro j hj
    refine parent_failure (bad j) (hazard j) (bridge j) _ ?_ (hind j hj) (hs j hj)
      (hbridge j hj) ENNReal.toReal_nonneg (hcover j hj)
    intro i
    rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact hbad j hj i
  · intro j hj ω hw
    exact (floor_dense hJ hj).trans (Nat.mul_le_mul_left _ (count j hj ω hw))

end PS.Union
