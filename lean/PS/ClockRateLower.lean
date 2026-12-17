import PS.InfiniteCritical
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! A route to the strict lower bound that only needs one-sided rational
approximation of escape probabilities, not a full shared thinning coupling. -/
namespace PS.ClockRateLower
open Set Filter Finset
open scoped Topology ENNReal NNReal Classical
noncomputable section

theorem partial_sum_lower {I : Type} (f : ℝ → I → ℝ≥0∞) (x : ℝ)
    (hf : ∀ i, ContinuousAt (fun q => f q i) x) {e : ℝ≥0∞}
    (he : e < ∑' i, f x i) :
    ∀ᶠ q in 𝓝 x, e < ∑' i, f q i := by
  rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at he
  obtain ⟨S,hS⟩ := he
  have h : ContinuousAt (fun z => ∑ i ∈ S, f z i) x := by
    clear hS
    induction S using Finset.induction_on with
    | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ≥0∞)) x)
    | @insert i S hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih
  have hw : ∀ᶠ q in 𝓝 x, e < ∑ i ∈ S, f q i := h.tendsto (Ioi_mem_nhds hS)
  filter_upwards [hw] with q hq
  exact hq.trans_le (ENNReal.sum_le_tsum S)

theorem nearby_rational_lower {I : Type} (f : ℝ → I → ℝ≥0∞) {x s : ℝ}
    (hx : 0 ≤ x) (hxs : x < s) (hf : ∀ i, ContinuousAt (fun q => f q i) x)
    {e : ℝ≥0∞} (he : e < ∑' i, f x i) :
    ∃ q : ℚ, 0 ≤ q ∧ (q:ℝ) < s ∧ e < ∑' i, f q i := by
  have h := partial_sum_lower f x hf he
  rw [Metric.eventually_nhds_iff] at h
  obtain ⟨δ,hδ,h⟩ := h
  obtain ⟨q,hxq,hq⟩ : ∃ q : ℚ, x < (q:ℝ) ∧ (q:ℝ) < min s (x+δ) :=
    exists_rat_btwn (lt_min hxs (lt_add_of_pos_right x hδ))
  refine ⟨q, by exact_mod_cast hx.trans hxq.le,hq.trans_le (min_le_left _ _),h ?_⟩
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hxq)]
  exact sub_lt_iff_lt_add.mpr (by linarith [hq.trans_le (min_le_right s (x+δ))])

/-- A witness at a real rate below the candidate bound would give a
single intermediate real rate in the word model. For each box one can
use a different rational approximation, as allowed by the definition. -/
theorem lower_of_q_approx (G : Graph) (P : ℝ → ℕ → ℝ≥0 → ℝ)
    (hLaw : ∀ n : ℕ, 0 < n → ∃ m₀ : ℕ, n ≤ m₀ ∧ ∀ m ≥ m₀, ∀ a b t,
      Clock.escapeTime G n m a b t = P ((a:ℝ)/((b:ℝ)+1)) n t)
    (hApprox : ∀ r s n t e, 0 ≤ r → r < s → e < P r n t →
      ∃ a b : ℕ, (a:ℝ)/((b:ℝ)+1) ≤ s ∧ e ≤ P ((a:ℝ)/((b:ℝ)+1)) n t)
    {μ r : ℝ} (hμ : μ ∈ critical G) (hr : r < μ) :
    r ∉ InfiniteCritical.EscapeRates P := by
  rintro ⟨hr0,e,he,hP⟩
  obtain ⟨s,hrs,hsμ⟩ := exists_between hr
  have hs : s ∈ rates G := by
    rw [← Clock.clock_eq]
    obtain ⟨c,hc⟩ := exists_nat_gt (2/e)
    have hc' : (0:ℝ) < c := (show 0 < 2/e by positivity).trans hc
    refine ⟨hr0.trans hrs.le,c,by exact_mod_cast hc',?_⟩
    intro n hn
    obtain ⟨t,ht⟩ := hP n hn
    obtain ⟨a,b,hab,hq⟩ := hApprox r s n t (e/2) hr0 hrs
      ((show e/2 < e by linarith).trans_le ht)
    obtain ⟨m₀,hm,hl⟩ := hLaw n hn
    refine ⟨m₀,hm,fun m hm' => ⟨a,b,t,hab,?_⟩⟩
    rw [hl m hm' a b t]
    have hm₁ := (div_lt_iff₀ he).mp hc
    exact (show 1 ≤ (c:ℝ)*(e/2) by linarith).trans
      (mul_le_mul_of_nonneg_left hq hc'.le)
  exact (not_le_of_gt hsμ) (hμ hs)

end
end PS.ClockRateLower
