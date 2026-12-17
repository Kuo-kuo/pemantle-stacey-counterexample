import PS.Clock
import PS.InfinitePath
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Data.Rat.Cast.Order

/-! Finite threshold stability for strict thinning, and the analytic bridge
from true finite-horizon escape probabilities to the word critical cut.
The stochastic clock and its uniformization law are not asserted here. -/
namespace PS.InfiniteCritical

open Set
open scoped NNReal

/-- On a finite list of marked arrows, strict thinning at r agrees with
all sufficiently close rates from below. Strict inequality also handles
a threshold exactly equal to r. -/
theorem thin_stable (T : Finset ℝ) (r : ℝ) :
    ∃ s < r, ∀ q, s < q → q ≤ r → ∀ u ∈ T, (u < q ↔ u < r) := by
  classical
  let F := T.filter (fun u => u < r)
  by_cases hF : F.Nonempty
  · let m := F.max' hF
    have hmr : m < r := (Finset.mem_filter.mp (Finset.max'_mem F hF)).2
    refine ⟨m, hmr, fun q hmq hqr u hu => ⟨fun huq => huq.trans_le hqr, ?_⟩⟩
    intro hur
    have hm : u ≤ m := Finset.le_max' F u (Finset.mem_filter.mpr ⟨hu, hur⟩)
    exact hm.trans_lt hmq
  · refine ⟨r-1, by linarith, fun q _ hqr u hu => ⟨fun huq => huq.trans_le hqr, ?_⟩⟩
    intro hur
    exact (hF ⟨u, Finset.mem_filter.mpr ⟨hu, hur⟩⟩).elim

/-- Uniform positive finite-horizon escape lower bound. For the actual
Harris process this characterization follows from the escape formula,
after turning its outer infimum into one uniform positive bound. -/
def EscapeRates (P : ℝ → ℕ → ℝ≥0 → ℝ) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 0 < n → ∃ t, ε ≤ P r n t}

/-- Identifies the word rates with the finite-horizon formulation for any
escape family with the named stochastic properties. The rational
uniformization equality and approximation in probability are inputs. -/
theorem rate_bridge (G : Graph) (P : ℝ → ℕ → ℝ≥0 → ℝ)
    (mono : ∀ n t, Monotone (fun r => P r n t))
    (law : ∀ n : ℕ, 0 < n → ∃ m₀ : ℕ, n ≤ m₀ ∧ ∀ m ≥ m₀, ∀ a b t,
        Clock.escapeTime G n m a b t = P ((a : ℝ) / ((b : ℝ) + 1)) n t)
    (approx : ∀ r n t e, 0 ≤ r → e < P r n t →
      ∃ a b : ℕ, (a : ℝ) / ((b : ℝ) + 1) ≤ r ∧
        e ≤ P ((a : ℝ) / ((b : ℝ) + 1)) n t) :
    rates G = EscapeRates P := by
  rw [← Clock.clock_eq]
  ext r
  constructor
  · rintro ⟨hr, c, hc, h⟩
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    refine ⟨hr, 1/c, by positivity, ?_⟩
    intro n hn
    obtain ⟨m₁, hm₁, hw⟩ := h n hn
    obtain ⟨m₂, hm₂, hl⟩ := law n hn
    obtain ⟨a, b, t, hq, he⟩ := hw (max m₁ m₂) (le_max_left _ _)
    rw [hl _ (le_max_right _ _) a b t] at he
    refine ⟨t, ?_⟩
    have hq' := mono n t hq
    rw [div_le_iff₀ hc', mul_comm]
    exact he.trans (mul_le_mul_of_nonneg_left hq' hc'.le)
  · rintro ⟨hr, e, he, h⟩
    obtain ⟨c, hc⟩ := exists_nat_gt (2/e)
    have hc' : (0 : ℝ) < c := (by positivity : (0:ℝ) < 2/e).trans hc
    refine ⟨hr, c, by exact_mod_cast hc', ?_⟩
    intro n hn
    obtain ⟨t, ht⟩ := h n hn
    obtain ⟨a, b, hq, hp⟩ := approx r n t (e/2) hr ((by linarith : e/2 < e).trans_le ht)
    obtain ⟨m₀, hm, hl⟩ := law n hn
    refine ⟨m₀, hm, fun m hmo => ⟨a,b,t,hq,?_⟩⟩
    rw [hl m hmo a b t]
    have hmul := (div_lt_iff₀ he).mp hc
    have hec : 1 ≤ (c:ℝ) * (e/2) := by linarith
    exact hec.trans (mul_le_mul_of_nonneg_left hp hc'.le)

open PS.InfinitePath

/-- Clocks restricted to one horizon, retaining marked arrows below the
requested strict threshold. The first component of a candidate is its
time; the second component is its thinning mark. -/
def thinned (recovery : ℕ → Set ℝ) (candidates : ℕ → ℕ → Set (ℝ × ℝ))
    (t r : ℝ) : Marks where
  recover := recovery
  arrow x y := {v | v ≤ t ∧ ∃ z < r, (v,z) ∈ candidates x y}

theorem thinned_exit_stable (G : Graph) (A : Set ℕ) (n : ℕ) (t r : ℝ)
    (recovery : ℕ → Set ℝ) (candidates : ℕ → ℕ → Set (ℝ × ℝ)) (T : Finset ℝ)
    (hT : ∀ x < n, ∀ y, G.Adj x y → ∀ v ≤ t, ∀ z, (v,z) ∈ candidates x y → z ∈ T) :
    ∃ s < r, ∀ q, s < q → q ≤ r →
      (exitsBy G (thinned recovery candidates t q) A n t ↔
        exitsBy G (thinned recovery candidates t r) A n t) := by
  obtain ⟨s, hs, hm⟩ := thin_stable T r
  refine ⟨s, hs, fun q hsq hqr => ?_⟩
  apply exitsBy_congr (G := G) (n := n) (t := t) (A := A)
  refine ⟨fun _ _ => rfl, ?_⟩
  intro x hx y hxy
  ext v
  constructor
  · rintro ⟨hv, z, hz, hmem⟩
    exact ⟨hv, z, hz.trans_le hqr, hmem⟩
  · rintro ⟨hv, z, hz, hmem⟩
    exact ⟨hv, z, (hm q hsq hqr z (hT x hx y hxy v hv z hmem)).mpr hz, hmem⟩

open MeasureTheory Filter
open scoped ENNReal

/-- Pathwise equality eventually from below and monotone escape imply
approximation of escape probabilities. The sequence can be any nondecreasing
cofinal sequence of approximating rates below r. -/
theorem thinning_measure_iSup {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : ℝ → Set Ω) (r : ℝ) (q : ℕ → ℝ)
    (hm : Monotone E) (hq : Monotone q) (hqle : ∀ j, q j ≤ r)
    (cofinal : ∀ s < r, ∃ j, s < q j)
    (stable : ∀ᵐ ω ∂μ, ∃ s < r, ∀ v, s < v → v ≤ r → (ω ∈ E v ↔ ω ∈ E r)) :
    μ (E r) = ⨆ j, μ (E (q j)) := by
  have hv : E r =ᵐ[μ] ⋃ j, E (q j) := by
    filter_upwards [stable] with ω hω
    obtain ⟨s, hs, hω⟩ := hω
    obtain ⟨j, hj⟩ := cofinal s hs
    apply propext
    constructor
    · intro hr
      exact mem_iUnion.mpr ⟨j, (hω (q j) hj (hqle j)).mpr hr⟩
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact hm (hqle i) hi
  rw [measure_congr hv]
  exact (show Monotone (fun j => E (q j)) from hm.comp hq).measure_iUnion

/-- Nonnegative rational approximations can be chosen increasing and
cofinal from below, including a constant approximation at zero. -/
theorem exists_rational_cofinal {r : ℝ} (hr : 0 ≤ r) :
    ∃ q : ℕ → ℚ, Monotone q ∧ (∀ j, 0 ≤ q j ∧ (q j : ℝ) ≤ r) ∧
      (∀ s < r, ∃ j, s < (q j : ℝ)) := by
  rcases hr.eq_or_lt with h | h
  · subst r
    refine ⟨fun _ => 0, monotone_const, by simp, ?_⟩
    intro s hs
    exact ⟨0, by simpa using hs⟩
  · let Q := {v : ℚ // (v:ℝ) < r}
    have hex (n : ℕ) (p : Q) :
        ∃ v : Q, max (p.val:ℝ) (r - 1/(n+1:ℝ)) < (v.val:ℝ) := by
      have hh : max (p.val:ℝ) (r - 1/(n+1:ℝ)) < r :=
        max_lt p.property (sub_lt_self _ (by positivity))
      obtain ⟨v, hv, hvr⟩ := exists_rat_btwn hh
      exact ⟨⟨v, hvr⟩, hv⟩
    choose next hnext using hex
    let initial : Q := ⟨0, by simpa using h⟩
    let seq : ℕ → Q := Nat.rec initial next
    let q : ℕ → ℚ := fun n => (seq n).val
    have hstep (n : ℕ) : max (q n:ℝ) (r - 1/(n+1:ℝ)) < (q (n+1):ℝ) :=
      hnext n (seq n)
    have hmono : Monotone q := by
      apply monotone_nat_of_le_succ
      intro n
      exact_mod_cast ((le_max_left _ _).trans_lt (hstep n)).le
    refine ⟨q, hmono, fun j => ⟨?_, (seq j).property.le⟩, ?_⟩
    · exact (show 0 ≤ q 0 by rfl).trans (hmono (Nat.zero_le _))
    · intro s hs
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hs)
      refine ⟨n+1, (show s < r - 1/(n+1:ℝ) by linarith).trans ?_⟩
      exact (le_max_right _ _).trans_lt (hstep n)

theorem rational_label_form {q : ℚ} (hq : 0 ≤ q) :
    ∃ a b : ℕ, (q : ℝ) = (a : ℝ) / ((b : ℝ) + 1) := by
  refine ⟨q.num.toNat, q.den-1, ?_⟩
  have ha : (q.num.toNat : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  have hb : (↑(q.den-1) : ℝ) + 1 = q.den := by
    exact_mod_cast Nat.sub_add_cancel (show 1 ≤ q.den from q.den_pos)
  rw [Rat.cast_def, ha, hb]

/-- The finite-horizon approximation hypothesis in rate_bridge follows
from pathwise finite thinning stability of the common-clock events. -/
theorem thinning_approx {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : ℝ → Set Ω) {r e : ℝ} (hr : 0 ≤ r) (he : e < (μ (E r)).toReal)
    (hm : Monotone E)
    (stable : ∀ᵐ ω ∂μ, ∃ s < r, ∀ v, s < v → v ≤ r → (ω ∈ E v ↔ ω ∈ E r)) :
    ∃ a b : ℕ, (a : ℝ) / ((b : ℝ) + 1) ≤ r ∧
      e ≤ (μ (E ((a : ℝ) / ((b : ℝ) + 1)))).toReal := by
  by_cases h0 : e ≤ 0
  · refine ⟨0, 0, by simpa using hr, h0.trans ENNReal.toReal_nonneg⟩
  have he' : ENNReal.ofReal e < μ (E r) :=
    (ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_ge h0) (measure_ne_top μ _)).mpr he
  obtain ⟨q, hq, hqr, hc⟩ := exists_rational_cofinal hr
  have hqm : Monotone (fun j => (q j : ℝ)) := by
    intro i j hij
    change (q i : ℝ) ≤ (q j : ℝ)
    exact_mod_cast hq hij
  rw [thinning_measure_iSup μ E r (fun j => (q j : ℝ)) hm hqm (fun j => (hqr j).2) hc stable] at he'
  obtain ⟨j, hj⟩ := lt_iSup_iff.mp he'
  obtain ⟨a, b, hab⟩ := rational_label_form (hqr j).1
  have hj' := (ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_ge h0) (measure_ne_top μ _)).mp hj
  rw [hab] at hj'
  exact ⟨a, b, hab ▸ (hqr j).2, hj'.le⟩

end PS.InfiniteCritical
