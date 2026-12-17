import PS.ClockEscapeApprox
import PS.ClockThinning

/-! Exact rate-set identification for the genuine Harris process started
from vertex zero. The law on the common clock sample space, monotonicity,
continuity from below, and rational uniformization are all used as proved
theorems, not additional assumptions. -/
namespace PS.ClockRates

open Set MeasureTheory ClockSpace ClockThinning ClockEscapeApprox InfiniteCritical
open scoped ENNReal NNReal

theorem escapeProb_mono (G : Graph) (n : ℕ) (t : ℝ≥0) :
    Monotone (fun r => escapeProb G r n t) := by
  intro a b hab
  have hq : a.toNNReal ≤ b.toNNReal := Real.toNNReal_le_toNNReal hab
  exact ENNReal.toReal_mono (measure_ne_top _ _) (escape_monotone G {0} n t hq)

theorem escapeProb_rational_from_below (G : Graph) (r : ℝ) (n : ℕ) (t : ℝ≥0) (e : ℝ)
    (hr : 0 ≤ r) (he : e < escapeProb G r n t) :
    ∃ a b : ℕ, (a:ℝ)/((b:ℝ)+1) ≤ r ∧ e ≤ escapeProb G ((a:ℝ)/((b:ℝ)+1)) n t := by
  by_cases he0 : e ≤ 0
  · exact ⟨0,0,by simpa using hr, he0.trans ENNReal.toReal_nonneg⟩
  let E := baseExit G {0} n t
  have he' : ENNReal.ofReal e < law r.toNNReal E :=
    (ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_ge he0) (measure_ne_top _ _)).mpr he
  obtain ⟨q,hq,hqr,hcof⟩ := exists_rational_cofinal hr
  let u (j : ℕ) : ℝ≥0 := ((q j : ℝ)).toNNReal
  have hu : ∀ j, (u j : ℝ) = q j := fun j =>
    Real.coe_toNNReal _ (by exact_mod_cast (hqr j).1)
  have hum : Monotone u := by
    intro i j hij
    apply NNReal.coe_le_coe.mp
    rw [hu,hu]
    exact_mod_cast hq hij
  have hur : ∀ j, u j ≤ r.toNNReal := fun j =>
    NNReal.coe_le_coe.mp (by rw [hu,Real.coe_toNNReal _ hr]; exact (hqr j).2)
  have hnear : ∀ x : ℝ, x < r.toNNReal → ∃ j, x < u j := by
    intro x hx
    rw [Real.coe_toNNReal _ hr] at hx
    simpa only [hu] using hcof x hx
  rw [escape_from_below G {0} n t r.toNNReal u hum hnear hur] at he'
  obtain ⟨j,hj⟩ := lt_iSup_iff.mp he'
  obtain ⟨a,b,hab⟩ := rational_label_form (hqr j).1
  refine ⟨a,b,hab ▸ (hqr j).2,?_⟩
  have hh := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr hj
  rw [ENNReal.toReal_ofReal (le_of_not_ge he0)] at hh
  rw [← hab]
  exact hh.le

theorem rates_eq_escapeRates (G : Graph) (hG : PS.LocalFinite G) :
    rates G = EscapeRates (escapeProb G) :=
  rate_bridge G (escapeProb G) (escapeProb_mono G) (rational_law G hG)
    (escapeProb_rational_from_below G)

theorem escapeEvent_mono_horizon_box (G : Graph) {n m : ℕ} {s t : ℝ}
    (hn : n ≤ m) (ht : s ≤ t) : baseExit G {0} m s ⊆ baseExit G {0} n t := by
  rintro ω ⟨v,hv,hvs,x,hx,hm⟩
  exact ⟨v,hv,hvs.trans ht,x,hx,hn.trans hm⟩

theorem escapeRates_to_survival {G : Graph} {D : ℕ} (hG : Arms.Bounded G D)
    (r : ℝ≥0) (hr : (r:ℝ) ∈ EscapeRates (escapeProb G)) :
    0 < law r (survivalEvent r G) := by
  obtain ⟨_,e,he,hP⟩ := hr
  have hex := ClockProcess.escape_identity_graph r hG ({0} : Set ℕ) (Set.finite_singleton 0)
  have hpos : 0 < ENNReal.ofReal e := ENNReal.ofReal_pos.mpr he
  apply hpos.trans_le
  change ENNReal.ofReal e ≤ law r (Survival.alive _)
  rw [hex]
  apply le_iInf
  intro n
  let m := max n 1
  obtain ⟨t,ht⟩ := hP m (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
  obtain ⟨k,hk⟩ := exists_nat_ge (t:ℝ)
  have hE : ENNReal.ofReal e ≤ law r (baseExit G {0} m t) := by
    have h := ENNReal.ofReal_le_ofReal ht
    unfold escapeProb at h
    rw [Real.toNNReal_coe, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
    exact h
  exact (hE.trans (measure_mono (escapeEvent_mono_horizon_box G (le_max_left _ _) hk))).trans
    (le_iSup (fun k : ℕ => law r (Survival.escaped
      (InfiniteMeasure.process (G := G) (InfiniteMeasurable.marks enumeration) {0}) n k)) k)

/-- Genuine real-rate survival set of the Harris process, from the seed
used by the word criterion. -/
def actualRates (G : Graph) : Set ℝ :=
  {r | 0 ≤ r ∧ 0 < law r.toNNReal (survivalEvent r.toNNReal G)}

theorem rates_eq_actualRates {G : Graph} {D : ℕ} (hG : Arms.Bounded G D) :
    rates G = actualRates G := by
  rw [rates_eq_escapeRates G (ClockProcess.locallyFinite_of_bounded hG)]
  ext r
  constructor
  · intro hr
    refine ⟨hr.1, escapeRates_to_survival hG r.toNNReal ?_⟩
    rwa [Real.coe_toNNReal _ hr.1]
  · rintro ⟨hr,hpos⟩
    have hh := survival_to_escapeRates hG r.toNNReal hpos
    rwa [Real.coe_toNNReal _ hr] at hh

theorem critical_eq_actualLowerBounds {G : Graph} {D : ℕ} (hG : Arms.Bounded G D) :
    critical G = lowerBounds (actualRates G) := by
  rw [critical, rates_eq_actualRates hG]

theorem threshold_cut_iff {G : Graph} {D : ℕ} (hG : Arms.Bounded G D) (q : ℝ) :
    q ∈ critical G ↔ ENNReal.ofReal q ≤ hubGlobalThreshold G := by
  rw [critical_eq_actualLowerBounds hG]
  constructor
  · intro h
    apply le_sInf
    rintro _ ⟨r,rfl,hr⟩
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    apply h
    exact ⟨NNReal.coe_nonneg r, by simpa using hr⟩
  · intro h r ⟨hr,hpos⟩
    have h' : hubGlobalThreshold G ≤ (r.toNNReal : ℝ≥0∞) := sInf_le ⟨_,rfl,hpos⟩
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hr] at h'
    exact (ENNReal.ofReal_le_ofReal_iff hr).mp (h.trans h')

open InfinitePath InfiniteMeasure

def aliveFrom (G : Graph) (A : Set ℕ) : Set Sample :=
  Survival.alive (process (G := G) (InfiniteMeasurable.marks enumeration) A)

theorem aliveFrom_union (G : Graph) (A B : Set ℕ) :
    aliveFrom G (A ∪ B) = aliveFrom G A ∪ aliveFrom G B := by
  ext ω
  constructor
  · intro hw
    by_contra! hn
    rw [Set.mem_union, not_or] at hn
    have hwA := hn.1
    have hwB := hn.2
    change ¬ (∀ s : ℝ, 0 ≤ s → (state G (InfiniteMeasurable.marks enumeration ω) A s).Nonempty) at hwA
    change ¬ (∀ s : ℝ, 0 ≤ s → (state G (InfiniteMeasurable.marks enumeration ω) B s).Nonempty) at hwB
    push_neg at hwA hwB
    obtain ⟨s,hs,he₁⟩ := hwA
    obtain ⟨t,ht,he₂⟩ := hwB
    have ha := state_absorbing G _ A hs (le_max_left s t) he₁
    have hb := state_absorbing G _ B ht (le_max_right s t) he₂
    have hh := hw (max s t) (hs.trans (le_max_left s t))
    change (state G _ (A ∪ B) (max s t)).Nonempty at hh
    rw [state_union,ha,hb,Set.empty_union] at hh
    exact Set.not_nonempty_empty hh
  · rintro (ha | hb) t ht <;>
      change (state G _ (A ∪ B) t).Nonempty <;> rw [state_union]
    · exact (ha t ht).inl
    · exact (hb t ht).inr

theorem aliveFrom_finset (G : Graph) (S : Finset ℕ) :
    aliveFrom G (S : Set ℕ) = ⋃ x ∈ S, aliveFrom G {x} := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [Finset.coe_empty]
    ext ω
    constructor
    · intro h
      have he := h 0 le_rfl
      change (state G _ ∅ 0).Nonempty at he
      rw [state_zero] at he
      exact (Set.not_nonempty_empty he).elim
    · simp
  | insert a S ha ih =>
    rw [Finset.coe_insert, ← Set.singleton_union, aliveFrom_union, ih]
    ext ω
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert]
    aesop

/-- Positive survival from a finite seed is exactly positive survival from
at least one of its singleton seeds. This needs no connectivity. -/
theorem positive_finite_seed_iff (r : ℝ≥0) (G : Graph) (S : Finset ℕ) :
    0 < law r (aliveFrom G (S : Set ℕ)) ↔
      ∃ x ∈ S, 0 < law r (aliveFrom G {x}) := by
  rw [aliveFrom_finset]
  constructor
  · intro h
    by_contra! hn
    have hle := measure_biUnion_finset_le (μ := law r) S (fun x => aliveFrom G {x})
    have hz : (∑ x ∈ S, law r (aliveFrom G {x})) = 0 :=
      Finset.sum_eq_zero fun x hx => (hn x hx).antisymm bot_le
    rw [hz] at hle
    exact (not_lt_of_ge hle) h
  · rintro ⟨x,hx,hp⟩
    exact hp.trans_le (measure_mono (Set.subset_iUnion₂ (s := fun x (_ : x ∈ S) => aliveFrom G {x}) x hx))

end PS.ClockRates
