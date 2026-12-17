import PS.InfinitePath
import PS.Survival
import Mathlib.Probability.Independence.Basic

/-! Probability interfaces for deterministic Harris paths. The hypotheses
describe the still-needed actual clock law, not an alternative definition of
survival. In particular confinement is now deduced from finite reset windows. -/
namespace PS.InfiniteMeasure

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
open PS.InfinitePath

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem eventually_window (bad : ℕ → Set Ω) {q : ℝ≥0∞} (hq : q < 1)
    (hi : iIndepSet bad μ) (hb : ∀ j, μ (bad j) ≤ q) :
    ∀ᵐ ω ∂μ, ∃ j, ω ∉ bad j := by
  rw [ae_iff]
  apply le_antisymm ?_ bot_le
  apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
  intro N
  calc
    μ {a | ¬ ∃ j, a ∉ bad j} ≤ μ (⋂ j ∈ Finset.range N, bad j) := by
      apply measure_mono
      intro ω hω
      refine mem_iInter.mpr fun j => mem_iInter.mpr fun _ => ?_
      exact not_not.mp (fun hn => hω ⟨j, hn⟩)
    _ = ∏ j ∈ Finset.range N, μ (bad j) := hi.meas_biInter _
    _ ≤ q ^ N := by
      simpa using (Finset.prod_le_prod' (s := Finset.range N) (fun j _ => hb j) :
        ∏ j ∈ Finset.range N, μ (bad j) ≤ ∏ _ ∈ Finset.range N, q)

variable {G : Graph} (M : Ω → Marks) (A : Set ℕ)

def process : Survival.Path Ω := fun ω t => state G (M ω) A t

omit [MeasurableSpace Ω] in
theorem process_absorbing (ω : Ω) : Survival.absorbing (process (G := G) M A) ω :=
  fun _ _ hs ht he => state_absorbing G (M ω) A hs ht he

omit [IsProbabilityMeasure μ] in
/-- For each integer horizon, any sequence of vanishing uniform upper bounds
for arbitrarily long ordered arrow paths suffices. This statement does not
assert that the Harris law has supplied these bounds. -/
theorem ae_boundedVisits (hG : LocalFinite G) {n : ℕ} (hn : ∀ x ∈ A, x < n)
    (bound : ℕ → ℕ → ℝ≥0∞)
    (ht : ∀ t, Tendsto (bound t) atTop (𝓝 0))
    (hprob : ∀ t k : ℕ,
      μ {ω | ∃ x ∈ A, ∃ y s, s ≤ (t : ℝ) ∧ Reach G (M ω) x 0 y s k}
        ≤ bound t k) :
    ∀ᵐ ω ∂μ, Survival.boundedVisits (process (G := G) M A) ω := by
  unfold Survival.boundedVisits
  rw [ae_all_iff]
  intro t
  have hno : ∀ᵐ ω ∂μ, ∃ k : ℕ,
      ¬ ∃ x ∈ A, ∃ y s, s ≤ (t : ℝ) ∧ Reach G (M ω) x 0 y s k := by
    rw [ae_iff]
    apply le_antisymm ?_ bot_le
    apply ge_of_tendsto' (ht t)
    intro k
    refine (measure_mono ?_).trans (hprob t k)
    intro ω hω
    exact not_not.mp (fun hh => hω ⟨k, hh⟩)
  filter_upwards [hno] with ω h
  obtain ⟨k, hk⟩ := h
  obtain ⟨m, hm⟩ := state_bounded_of_no_long hG A hn hk
  exact ⟨m, fun ⟨s, _, hst, y, hy, hm'⟩ => (not_lt_of_ge hm') (hm s hst y hy)⟩

omit [IsProbabilityMeasure μ] in
/-- On paths never escaping the box, a genuine reset among these windows
ends the process. The only probabilistic inputs are independence and a
uniform success probability for the reset windows. -/
theorem ae_extinct_of_confined (n : ℕ) {q : ℝ≥0∞} (hq : q < 1)
    (hi : iIndepSet (fun j : ℕ => {ω | ¬ Flush G (M ω) n j (j+1 : ℕ)}) μ)
    (hb : ∀ j : ℕ, μ {ω | ¬ Flush G (M ω) n j (j+1 : ℕ)} ≤ q) :
    ∀ᵐ ω ∂μ, ω ∉ Survival.exits (process (G := G) M A) n →
      ∃ t : ℝ, 0 ≤ t ∧ process (G := G) M A ω t = ∅ := by
  filter_upwards [eventually_window μ _ hq hi hb] with ω hwin hstay
  obtain ⟨j, hj⟩ := hwin
  have hf : Flush G (M ω) n j (j+1 : ℕ) := not_not.mp hj
  have hd : ∀ x ∈ state G (M ω) A j, x < n := by
    intro x hx
    by_contra! hn
    exact hstay (mem_iUnion.mpr ⟨j, j, Nat.cast_nonneg _, le_rfl, x, hx, hn⟩)
  have hle : (j : ℝ) ≤ (↑(j+1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
  exact ⟨_, Nat.cast_nonneg _, flush_empty A (Nat.cast_nonneg _) hle hf hd⟩

/-- The exact probability of global survival for the concrete timed path
relation, once the listed clock estimates and event measurability are
available. No abstract trajectory assumptions about absorption or permanent
confinement are used. -/
theorem harris_escape_formula (hG : LocalFinite G) {n₀ : ℕ} (hn : ∀ x ∈ A, x < n₀)
    (bound : ℕ → ℕ → ℝ≥0∞)
    (ht : ∀ t, Tendsto (bound t) atTop (𝓝 0))
    (hprob : ∀ t k : ℕ,
      μ {ω | ∃ x ∈ A, ∃ y s, s ≤ (t : ℝ) ∧ Reach G (M ω) x 0 y s k} ≤ bound t k)
    (q : ℕ → ℝ≥0∞) (hq : ∀ n, q n < 1)
    (hi : ∀ n, iIndepSet (fun j : ℕ => {ω | ¬ Flush G (M ω) n j (j+1 : ℕ)}) μ)
    (hb : ∀ n j : ℕ, μ {ω | ¬ Flush G (M ω) n j (j+1 : ℕ)} ≤ q n)
    (hm : ∀ n k, MeasurableSet (Survival.escaped (process (G := G) M A) n k)) :
    μ (Survival.alive (process (G := G) M A)) =
      ⨅ n, ⨆ k, μ (Survival.escaped (process (G := G) M A) n k) :=
  Survival.escape_formula μ _ (Filter.Eventually.of_forall (process_absorbing M A))
    (ae_boundedVisits μ M A hG hn bound ht hprob)
    (fun n => ae_extinct_of_confined μ M A n (hq n) (hi n) (hb n)) hm

omit [IsProbabilityMeasure μ] in
theorem harris_returns_measurable (x : ℕ)
    (hr : ∀ᵐ ω ∂μ, ∀ t : ℝ, 0 ≤ t → ((M ω).recover x ∩ Set.Ioc t (t+1)).Finite)
    (hm : ∀ q : ℚ, 0 ≤ q → MeasurableSet {ω | x ∈ process (G := G) M A ω q}) :
    NullMeasurableSet (Survival.returns (process (G := G) M A) x) μ := by
  apply Survival.returns_measurable μ _ _ ?_ hm
  filter_upwards [hr] with ω hw t ht hx
  exact right_persistent A hx (hw t ht)

end PS.InfiniteMeasure
