import PS.Recurrence

/-! The first block of each level, indexed starting at level b.
No independence between levels or between the rosters and the good events. -/
open MeasureTheory Real Set
open scoped ENNReal
noncomputable section
namespace PS.Survival

variable {Ω : Type*} {b : ℕ}

theorem geometric_majorant (hb : 1 ≤ b) (j : ℕ) :
    exp (-4 * ((b : ℝ) + j)) ≤ (1/5 : ℝ) * (1/5 : ℝ) ^ j := by
  have h : exp (-4) ≤ 1/5 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 4])
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  rw [mul_add, exp_add, mul_comm (-4 : ℝ) (j : ℝ), exp_nat_mul]
  exact mul_le_mul ((exp_le_exp.mpr (by linarith : -4 * (b : ℝ) ≤ -4)).trans h)
    (pow_le_pow_left₀ (exp_pos _).le h _) (pow_nonneg (exp_pos _).le _) (by norm_num)

theorem majorant_sum :
    (∑' j : ℕ, ENNReal.ofReal ((1/5 : ℝ) * (1/5 : ℝ) ^ j)) = ENNReal.ofReal (1/4) := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/5)
    (by norm_num : (1:ℝ)/5 < 1)).mul_left (1/5)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Good events may use arbitrary overlapping randomness across levels. -/
theorem simultaneous [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (good : ℕ → Set Ω) (hg : ∀ j, MeasurableSet (good j)) (hb : 1 ≤ b)
    (hf : ∀ j, μ (good j)ᶜ ≤ ENNReal.ofReal (exp (-4 * ((b : ℝ) + j)))) :
    ENNReal.ofReal (3/4) ≤ μ (⋂ j, good j) := by
  have h : μ (⋃ j, (good j)ᶜ) ≤ ENNReal.ofReal (1/4) := by
    refine (measure_iUnion_le _).trans ?_
    rw [← majorant_sum]
    exact ENNReal.tsum_le_tsum fun j =>
      (hf j).trans (ENNReal.ofReal_le_ofReal (geometric_majorant hb j))
  rw [← compl_compl (⋂ j, good j), prob_compl_eq_one_sub (MeasurableSet.iInter hg).compl,
    compl_iInter, show (3:ℝ)/4 = 1 - 1/4 by norm_num, ENNReal.ofReal_sub _ (by norm_num),
    ENNReal.ofReal_one]
  exact tsub_le_tsub_left h _

/-- A list of distinct integer anchors with more than N+1 entries reaches beyond N. -/
theorem late_anchor (s : Finset ℕ) (N : ℕ) (h : N+1 < s.card) : ∃ t ∈ s, N < t := by
  by_contra! hn
  have hs : s ⊆ Finset.range (N+1) := fun t ht => Finset.mem_range.mpr (Nat.lt_succ_of_le (hn t ht))
  have := Finset.card_le_card hs
  rw [Finset.card_range] at this
  omega

/-- Reach ω t means that the distinguished point at time t is reached
from that same point at time 0. -/
def recurrent (reach : Ω → ℕ → Prop) : Set Ω := {ω | ∀ N : ℕ, ∃ t, N < t ∧ reach ω t}

theorem measurable_recurrent [MeasurableSpace Ω] (reach : Ω → ℕ → Prop)
    (hm : ∀ t, MeasurableSet {ω | reach ω t}) : MeasurableSet (recurrent reach) := by
  unfold recurrent
  rw [setOf_forall]
  apply MeasurableSet.iInter
  intro N
  rw [setOf_exists]
  apply MeasurableSet.iUnion
  intro t
  by_cases ht : N < t
  · simpa [ht] using hm t
  · simp [ht]

theorem first_blocks (good : ℕ → Set Ω) (L : ℕ → ℕ) (roster : ℕ → Ω → Finset ℕ)
    (reach : Ω → ℕ → Prop) (grow : ∀ j, L j < L (j+1))
    (base : ∀ ω ∈ good 0, 0 ∈ roster 0 ω)
    (keep : ∀ j, ∀ ω ∈ good j, ω ∈ good (j+1) → 0 ∈ roster j ω → 0 ∈ roster (j+1) ω)
    (dense : ∀ j, ∀ ω ∈ good j, L j ≤ 2 * (roster j ω).card)
    (link : ∀ j, ∀ ω ∈ good j, 0 ∈ roster j ω → ∀ t ∈ roster j ω, 0 < t → reach ω t) :
    (⋂ j, good j) ⊆ recurrent reach := by
  intro ω hw N
  have h := mem_iInter.mp hw
  have keep0 : ∀ j, 0 ∈ roster j ω := by
    intro j
    induction j with
    | zero => exact base ω (h 0)
    | succ j ih => exact keep j ω (h j) (h (j+1)) ih
  have hL : ∀ j, j ≤ L j := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (grow j))
  let j := 2*N + 3
  have ha := hL j
  have hd := dense j ω (h j)
  obtain ⟨t, ht, hn⟩ := late_anchor (roster j ω) N (by dsimp [j] at *; omega)
  exact ⟨t, hn, link j ω (h j) (keep0 j) t ht (by omega)⟩

theorem local_survival [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (good : ℕ → Set Ω) (hg : ∀ j, MeasurableSet (good j)) (hb : 1 ≤ b)
    (hf : ∀ j, μ (good j)ᶜ ≤ ENNReal.ofReal (exp (-4 * ((b : ℝ) + j))))
    (L : ℕ → ℕ) (roster : ℕ → Ω → Finset ℕ)
    (reach : Ω → ℕ → Prop) (grow : ∀ j, L j < L (j+1))
    (base : ∀ ω ∈ good 0, 0 ∈ roster 0 ω)
    (keep : ∀ j, ∀ ω ∈ good j, ω ∈ good (j+1) → 0 ∈ roster j ω → 0 ∈ roster (j+1) ω)
    (dense : ∀ j, ∀ ω ∈ good j, L j ≤ 2 * (roster j ω).card)
    (link : ∀ j, ∀ ω ∈ good j, 0 ∈ roster j ω → ∀ t ∈ roster j ω, 0 < t → reach ω t) :
    ENNReal.ofReal (3/4) ≤ μ (recurrent reach) :=
  (simultaneous μ good hg hb hf).trans
    (measure_mono (first_blocks good L roster reach grow base keep dense link))

/-- Trajectories are indexed by real time. Only t ≥ 0 is used. -/
abbrev Path (Ω : Type*) := Ω → ℝ → Set ℕ

def alive (X : Path Ω) : Set Ω := {ω | ∀ t : ℝ, 0 ≤ t → (X ω t).Nonempty}

def returns (X : Path Ω) (h : ℕ) : Set Ω :=
  {ω | ∀ T : ℝ, ∃ t : ℝ, T < t ∧ 0 ≤ t ∧ h ∈ X ω t}

def absorbing (X : Path Ω) (ω : Ω) :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → X ω s = ∅ → X ω t = ∅

theorem integer_returns (X : Path Ω) (h : ℕ) :
    recurrent (fun ω j => h ∈ X ω j) ⊆ returns X h := by
  intro ω hω T
  obtain ⟨N, hN⟩ := exists_nat_gt T
  obtain ⟨j, hj, hj'⟩ := hω N
  exact ⟨j, hN.trans (Nat.cast_lt.mpr hj), Nat.cast_nonneg _, hj'⟩

theorem alive_of_returns (X : Path Ω) (h : ℕ) (ω : Ω)
    (ha : absorbing X ω) (hr : ω ∈ returns X h) : ω ∈ alive X := by
  intro t ht
  obtain ⟨u, hu, _, hh⟩ := hr t
  exact Set.nonempty_iff_ne_empty.mpr fun he => (Set.nonempty_iff_ne_empty.mp ⟨h, hh⟩)
    (ha t u ht hu.le he)

/-- Has the trajectory left the first n labels by integer time k? -/
def escaped (X : Path Ω) (n k : ℕ) : Set Ω :=
  {ω | ∃ t : ℝ, 0 ≤ t ∧ t ≤ k ∧ ∃ x ∈ X ω t, n ≤ x}

def exits (X : Path Ω) (n : ℕ) := ⋃ k, escaped X n k

theorem earlier_escape (X : Path Ω) (n : ℕ) : Monotone (escaped X n) := by
  rintro k l hkl ω ⟨t, ht, hk, hx⟩
  exact ⟨t, ht, hk.trans (Nat.cast_le.mpr hkl), hx⟩

theorem nested_exits (X : Path Ω) : Antitone (exits X) := by
  intro n m hnm ω hω
  obtain ⟨k, t, ht, hk, x, hx, hm⟩ := mem_iUnion.mp hω
  exact mem_iUnion.mpr ⟨k, t, ht, hk, x, hx, hnm.trans hm⟩

/-- Only finitely many labels are visited over each bounded interval. -/
def boundedVisits (X : Path Ω) (ω : Ω) := ∀ k : ℕ, ∃ n : ℕ, ω ∉ escaped X n k

theorem alive_of_all_exits (X : Path Ω) (ω : Ω) (ha : absorbing X ω)
    (hb : boundedVisits X ω) (he : ω ∈ ⋂ n, exits X n) : ω ∈ alive X := by
  intro s hs
  obtain ⟨k, hk⟩ := exists_nat_gt s
  obtain ⟨n, hn⟩ := hb k
  obtain ⟨l, t, ht, _, x, hx, hnx⟩ := mem_iUnion.mp (mem_iInter.mp he n)
  by_cases h : t ≤ k
  · exact (hn ⟨t, ht, h, x, hx, hnx⟩).elim
  exact Set.nonempty_iff_ne_empty.mpr fun h₀ => (Set.nonempty_iff_ne_empty.mp ⟨x, hx⟩)
    (ha s t hs (hk.trans (lt_of_not_ge h)).le h₀)

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- If confinement to each fixed box entails extinction almost surely,
then the exact survival probability is an infimum of finite-horizon suprema. -/
theorem escape_formula (X : Path Ω) (ha : ∀ᵐ ω ∂μ, absorbing X ω)
    (hb : ∀ᵐ ω ∂μ, boundedVisits X ω)
    (hc : ∀ n, ∀ᵐ ω ∂μ, ω ∉ exits X n → ∃ t : ℝ, 0 ≤ t ∧ X ω t = ∅)
    (hm : ∀ n k, MeasurableSet (escaped X n k)) :
    μ (alive X) = ⨅ n, ⨆ k, μ (escaped X n k) := by
  have hm' : ∀ n, NullMeasurableSet (exits X n) μ :=
    fun n => (MeasurableSet.iUnion (hm n)).nullMeasurableSet
  have he : ∀ n, μ (exits X n) = ⨆ k, μ (escaped X n k) :=
    fun n => (earlier_escape X n).measure_iUnion
  simp_rw [← he]
  apply le_antisymm
  · refine le_iInf fun n => measure_mono_ae ?_
    filter_upwards [hc n] with ω hω
    intro hl
    by_contra hn
    obtain ⟨t, ht, ht'⟩ := hω hn
    exact Set.nonempty_iff_ne_empty.mp (hl t ht) ht'
  · rw [← (nested_exits X).measure_iInter hm' ⟨0, measure_ne_top μ _⟩]
    apply measure_mono_ae
    filter_upwards [ha, hb] with ω hω hω'
    exact alive_of_all_exits X ω hω hω'

open Recurrence

theorem length_grows (j : ℕ) : L j < L (j+1) := by
  have h : 1 < (B (j+1) : ℝ) :=
    (one_lt_exp_iff.mpr (by positivity : (0:ℝ) < ↑(j+1 : ℕ))).trans_le (branching (j+1)).1
  have h' : 1 < B (j+1) := by exact_mod_cast h
  have hp : (0 : ℝ) < L j := (exp_pos _).trans_le (length_lower j)
  rw [L]
  simpa using Nat.mul_lt_mul_of_pos_right h' (Nat.cast_pos.mp hp)

/-- From a block recursion bound, chain properties and absorption, obtain a
uniform lower bound for both integer returns and continuous-time survival. -/
theorem survival_from_recurrence (X : Path Ω) (h : ℕ) (ha : ∀ᵐ ω ∂μ, absorbing X ω)
    {J : ℕ} (hJ : 14000 ≤ J) (n : ℕ → ℕ)
    (hs : ∀ j ≥ J, (L (j+1):ℝ) ≤ exp (225*n (j+1)))
    (good : ℕ → Set Ω) (hg : ∀ j ≥ J, MeasurableSet (good j))
    (hb : (μ (good J)ᶜ).toReal ≤ budget J)
    (hq : ∀ j ≥ J, (μ (good (j+1))ᶜ).toReal ≤ rhs j (n (j+1)) (μ (good j)ᶜ).toReal)
    (roster : ℕ → Ω → Finset ℕ)
    (base : ∀ ω ∈ good J, 0 ∈ roster J ω)
    (keep : ∀ j ≥ J, ∀ ω ∈ good j, ω ∈ good (j+1) → 0 ∈ roster j ω → 0 ∈ roster (j+1) ω)
    (dense : ∀ j ≥ J, ∀ ω ∈ good j, L j ≤ 2 * (roster j ω).card)
    (link : ∀ j ≥ J, ∀ ω ∈ good j, 0 ∈ roster j ω → ∀ t ∈ roster j ω, 0 < t → h ∈ X ω t) :
    ENNReal.ofReal (3/4) ≤ μ (recurrent (fun ω j => h ∈ X ω j)) ∧
    ENNReal.ofReal (3/4) ≤ μ (returns X h) ∧ ENNReal.ofReal (3/4) ≤ μ (alive X) := by
  have hf := failure (f := fun j => (μ (good j)ᶜ).toReal) hJ hs hb
    (fun j hj => ⟨ENNReal.toReal_nonneg, hq j hj⟩)
  have hstep : ∀ j, μ (good (J+j))ᶜ ≤ ENNReal.ofReal (exp (-4 * ((J:ℝ) + j))) := by
    intro j
    have h₁ := ENNReal.ofReal_le_ofReal (hf (J+j) (Nat.le_add_right _ _))
    rwa [ENNReal.ofReal_toReal (measure_ne_top μ _), budget, Nat.cast_add] at h₁
  have hr := local_survival μ (fun j => good (J+j)) (fun j => hg _ (Nat.le_add_right _ _))
    (by omega : 1 ≤ J) hstep (fun j => L (J+j)) (fun j => roster (J+j))
    (fun ω j => h ∈ X ω j) (fun j => length_grows (J+j)) base
    (fun j => keep _ (Nat.le_add_right _ _)) (fun j => dense _ (Nat.le_add_right _ _))
    (fun j => link _ (Nat.le_add_right _ _))
  have hr' := hr.trans (measure_mono (integer_returns X h))
  refine ⟨hr, hr', hr'.trans (measure_mono_ae ?_)⟩
  filter_upwards [ha] with ω hω
  exact alive_of_returns X h ω hω

omit [IsProbabilityMeasure μ] in
theorem alive_measurable (X : Path Ω) (ha : ∀ᵐ ω ∂μ, absorbing X ω)
    (hm : ∀ k : ℕ, MeasurableSet {ω | (X ω k).Nonempty}) :
    NullMeasurableSet (alive X) μ := by
  refine (MeasurableSet.iInter hm).nullMeasurableSet.congr ?_
  filter_upwards [ha] with ω hω
  apply propext
  change ω ∈ (⋂ k : ℕ, {ω | (X ω k).Nonempty}) ↔ _
  rw [mem_iInter]
  constructor
  · intro hall s hs
    obtain ⟨k, hk⟩ := exists_nat_gt s
    exact Set.nonempty_iff_ne_empty.mpr fun h₀ => Set.nonempty_iff_ne_empty.mp
      (hall k) (hω s k hs hk.le h₀)
  · exact fun h k => h k (Nat.cast_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem returns_measurable (X : Path Ω) (h : ℕ)
    (hp : ∀ᵐ ω ∂μ, ∀ t : ℝ, 0 ≤ t → h ∈ X ω t →
      ∃ u, t < u ∧ ∀ v, t < v → v < u → h ∈ X ω v)
    (hm : ∀ q : ℚ, 0 ≤ q → MeasurableSet {ω | h ∈ X ω q}) :
    NullMeasurableSet (returns X h) μ := by
  have haux : MeasurableSet {ω | ∀ k : ℕ, ∃ q : ℚ, (k : ℝ) < q ∧ h ∈ X ω q} := by
    rw [setOf_forall]
    apply MeasurableSet.iInter
    intro k
    rw [setOf_exists]
    apply MeasurableSet.iUnion
    intro q
    by_cases hq : (k:ℝ) < q
    · have h₀ : (0:ℝ) ≤ q := (Nat.cast_nonneg _).trans hq.le
      simpa [hq] using hm q (by exact_mod_cast h₀)
    · simp [hq]
  refine haux.nullMeasurableSet.congr ?_
  filter_upwards [hp] with ω hω
  apply propext
  constructor
  · intro hall T
    obtain ⟨k, hk⟩ := exists_nat_gt T
    obtain ⟨q, hq, hit⟩ := hall k
    exact ⟨q, hk.trans hq, (Nat.cast_nonneg _).trans hq.le, hit⟩
  · intro hr k
    obtain ⟨t, ht, ht', hit⟩ := hr k
    obtain ⟨u, hu, keep⟩ := hω t ht' hit
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hu
    exact ⟨q, ht.trans hq, keep q hq hq'⟩

omit [MeasurableSpace Ω] in
/-- Supply the density hypothesis of survival_from_recurrence from
a deterministic lower bound on the retained fraction at every level. -/
theorem dense_from_trim {J : ℕ} (hJ : 14000 ≤ J) {r : ℕ → ℝ} (hb : 1 ≤ r J)
    (hstep : ∀ j ≥ J, r j - (1/(B (j+1):ℝ) + 2*(trim j:ℝ)/(L j:ℝ)) ≤ r (j+1))
    (good : ℕ → Set Ω) (roster : ℕ → Ω → Finset ℕ)
    (hs : ∀ j ≥ J, ∀ ω ∈ good j, r j * L j ≤ ((roster j ω).card : ℝ)) :
    ∀ j ≥ J, ∀ ω ∈ good j, L j ≤ 2 * (roster j ω).card := by
  intro j hj ω hω
  have h := mul_le_mul_of_nonneg_right (density hJ hb hstep j hj) (Nat.cast_nonneg (L j))
  have hx : (L j : ℝ) ≤ 2 * (roster j ω).card := by
    linarith [hs j hj ω hω, Nat.cast_nonneg (α := ℝ) (L j)]
  exact_mod_cast hx

end PS.Survival
