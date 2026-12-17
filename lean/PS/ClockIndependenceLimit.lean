import PS.ClockEventMix
import Mathlib.Probability.Independence.Basic

/-! Independence is preserved when every finite group of measurable
clock events eventually agrees almost surely with its count-grid tests. -/
namespace PS.ClockIndependenceLimit
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology Classical
noncomputable section

variable {Ω I : Type} [MeasurableSpace Ω]

theorem product_tendsto {f : ℕ → I → ℝ≥0∞} {v : I → ℝ≥0∞} (S : Finset I)
    (hf : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (v i)))
    (hv : ∀ i, v i ≠ ∞) :
    Tendsto (fun n => ∏ i ∈ S, f n i) atTop (𝓝 (∏ i ∈ S, v i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact ENNReal.Tendsto.mul (hf i) (Or.inr (ENNReal.prod_ne_top (fun j _ => hv j)))
      ih (Or.inr (hv i))

theorem independent_stabilized (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : I → Set Ω) (En : ℕ → I → Set Ω)
    (hE : ∀ i, MeasurableSet (E i)) (hEn : ∀ n i, MeasurableSet (En n i))
    (hi : ∀ n, iIndepSet (En n) μ)
    (ha : ∀ i, ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ω ∈ En n i ↔ ω ∈ E i) :
    iIndepSet E μ := by
  apply (iIndepSet_iff_meas_biInter hE).2
  intro S
  let U (n : ℕ) : Set Ω := ⋂ i ∈ S, En n i
  let V : Set Ω := ⋂ i ∈ S, E i
  have hU (n : ℕ) : MeasurableSet (U n) :=
    MeasurableSet.biInter (Finset.countable_toSet S) (fun i _ => hEn n i)
  have hV : MeasurableSet V :=
    MeasurableSet.biInter (Finset.countable_toSet S) (fun i _ => hE i)
  have he : ∀ᵐ ω ∂μ, ∀ i : S, ∀ᶠ n : ℕ in atTop,
      ω ∈ En n i ↔ ω ∈ E i := ae_all_iff.2 (fun i => ha i)
  have hlim : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ω ∈ U n ↔ ω ∈ V := by
    filter_upwards [he] with ω hω
    filter_upwards [Filter.eventually_all.2 hω] with n hn
    simp only [U,V,Set.mem_iInter]
    exact ⟨fun h i hi => (hn ⟨i,hi⟩).1 (h i hi),
      fun h i hi => (hn ⟨i,hi⟩).2 (h i hi)⟩
  have h1 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hV hU hlim
  have h2 := product_tendsto (f := fun n i => μ (En n i)) (v := fun i => μ (E i)) S
    (fun i => tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      (hE i) (fun n => hEn n i) (ha i)) (fun i => measure_ne_top μ (E i))
  exact tendsto_nhds_unique h1
    (h2.congr' (Eventually.of_forall (fun n => ((hi n).meas_biInter S).symm)))

/-- Genuine observation independence follows from finite approximations
on one space. Actual observation events need only be null-measurable. -/
theorem independent_obs_stabilized {B : Type} [MeasurableSpace B]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y : I → Ω → B) (Yn : ℕ → I → Ω → B)
    (hY : ∀ i A, MeasurableSet A → NullMeasurableSet (Y i ⁻¹' A) μ)
    (hYn : ∀ n i, Measurable (Yn n i)) (hi : ∀ n, iIndepFun (Yn n) μ)
    (ha : ∀ i, ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, Yn n i ω = Y i ω) :
    iIndepFun Y μ := by
  classical
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.2
  intro S A hA
  let D (i : I) := if i ∈ S then A i else univ
  have hD (i : I) : MeasurableSet (D i) := by
    by_cases hi : i ∈ S <;> simp [D,hi,hA]
  have hM (i : I) : ∃ T : Set Ω, MeasurableSet T ∧ Y i ⁻¹' D i =ᵐ[μ] T :=
    hY i (D i) (hD i)
  choose E hE he using hM
  let En (n : ℕ) (i : I) := Yn n i ⁻¹' D i
  have hn (n : ℕ) : iIndepSet (En n) μ :=
    (iIndepSet_iff_meas_biInter (fun i => hYn n i (hD i))).2
      (fun S' => (hi n).measure_inter_preimage_eq_mul S' (fun i _ => hD i))
  have hlim (i : I) : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ω ∈ En n i ↔ ω ∈ E i := by
    filter_upwards [ha i,he i] with ω hw hω
    filter_upwards [hw] with n hn
    change Yn n i ω ∈ D i ↔ E i ω
    rw [hn]
    exact iff_of_eq hω
  have hF := (independent_stabilized μ E En hE (fun n i => hYn n i (hD i)) hn hlim).meas_biInter S
  have hSD (i : I) (hi : i ∈ S) : D i = A i := if_pos hi
  have hInt : (⋂ i ∈ S, Y i ⁻¹' A i) =ᵐ[μ] (⋂ i ∈ S, E i) := by
    have hAE : ∀ᵐ ω ∂μ, ∀ i : S, (Y i.1 ⁻¹' D i.1) ω = E i.1 ω :=
      ae_all_iff.2 (fun i => he i.1)
    filter_upwards [hAE] with ω hω
    apply propext
    change (ω ∈ ⋂ i ∈ S, Y i ⁻¹' A i) ↔ (ω ∈ ⋂ i ∈ S, E i)
    simp only [Set.mem_iInter]
    constructor
    · intro h i hi
      have hc : (ω ∈ (Y i ⁻¹' D i)) = (ω ∈ E i) := hω ⟨i,hi⟩
      rw [hSD i hi] at hc
      exact Eq.mp hc (h i hi)
    · intro h i hi
      have hc : (ω ∈ (Y i ⁻¹' D i)) = (ω ∈ E i) := hω ⟨i,hi⟩
      rw [hSD i hi] at hc
      exact Eq.mpr hc (h i hi)
  rw [measure_congr hInt,hF]
  apply Finset.prod_congr rfl
  intro i hi
  exact (measure_congr (hSD i hi ▸ he i)).symm

end
end PS.ClockIndependenceLimit
