import PS.ClockActualRational
import PS.ClockRateLower
import PS.ClockProcess

/-! Lower continuity from the actual chronological-word atom law. A finite
partial sum witnesses every strict positive lower estimate. -/
namespace PS.ClockEscapeApprox
open Set MeasureTheory ProbabilityTheory Finset
open ClockSpace ClockRationalLabels ClockSimpleBins ClockActualRational
open scoped ENNReal NNReal Topology Classical
noncomputable section

theorem atom_formula {I : Type} [Fintype I] (ρ : I → ℝ≥0) (t : ℝ≥0)
    (hρ : 0 < total ρ) {k : ℕ} (w : Fin k → I) :
    poissonPMF (total ρ*t) k * (∏ i, labelWeight ρ (w i)) =
      ENNReal.ofReal (Real.exp (-((total ρ:ℝ)*(t:ℝ))) * (t:ℝ)^k *
        (∏ i, (ρ (w i):ℝ)) / (k.factorial:ℝ)) := by
  have hn (i : Fin k) : 0 ≤ (ρ (w i):ℝ) / (total ρ:ℝ) := by positivity
  simp only [labelWeight]
  change ENNReal.ofReal (poissonPMFReal (total ρ*t) k) * _ = _
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hn i), ← ENNReal.ofReal_mul poissonPMFReal_nonneg]
  congr 1
  simp only [poissonPMFReal, NNReal.coe_mul, mul_pow, prod_div_distrib, prod_const,
    card_univ, Fintype.card_fin]
  have hr : (total ρ:ℝ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hk : (k.factorial:ℝ) ≠ 0 := by positivity
  field_simp [hr,hk]
  ring

theorem total_positive {n m : ℕ} (hn : 0 < n) (r : ℝ≥0) :
    0 < total (fun i : Physical n m => rate r (label i)) := by
  let i : Physical n m := (⟨0,hn⟩,.inl ())
  exact (show (0:ℝ≥0) < rate r (label i) from zero_lt_one).trans_le
    (Finset.single_le_sum (f := fun i => rate r (label i)) (fun _ _ => zero_le _)
      (Finset.mem_univ i))

def atomReal {n m : ℕ} (G : Graph) (t : ℝ≥0) (r : ℝ) (p : Σ k, PhysicalWord n m k) :
    ℝ≥0∞ :=
  if ranOutside G p.2 then
    poissonPMF (total (fun i : Physical n m => rate r.toNNReal (label i))*t) p.1 *
      ∏ j, labelWeight (fun i => rate r.toNNReal (label i)) (p.2 j)
  else 0

theorem rate_continuous (a : Clock) : Continuous (fun q : ℝ => (rate q.toNNReal a:ℝ)) := by
  cases a
  · exact continuous_const
  · change Continuous (fun q : ℝ => (q.toNNReal:ℝ))
    simp only [Real.coe_toNNReal']
    exact continuous_id.max continuous_const

theorem atom_continuous {n m : ℕ} (G : Graph) (hn : 0 < n) (t : ℝ≥0)
    (p : Σ k, PhysicalWord n m k) :
    Continuous (fun r => atomReal G t r p) := by
  unfold atomReal
  by_cases h : ranOutside G p.2
  · simp only [if_pos h]
    simp_rw [atom_formula _ _ (total_positive hn _)]
    apply ENNReal.continuous_ofReal.comp
    have hC : Continuous (fun q : ℝ => ∑ i : Physical n m, (rate q.toNNReal (label i):ℝ)) :=
      continuous_finset_sum _ (fun i _ => rate_continuous (label i))
    have hh : Continuous (fun q : ℝ => ∏ j, (rate q.toNNReal (label (p.2 j)):ℝ)) :=
      continuous_finset_prod _ (fun j _ => rate_continuous (label (p.2 j)))
    simp only [total, NNReal.coe_sum]
    exact ((((hC.mul continuous_const).neg).rexp.mul continuous_const).mul hh).div_const _
  · simp only [if_neg h]
    exact continuous_const

def escapeProb (G : Graph) (r : ℝ) (n : ℕ) (t : ℝ≥0) : ℝ :=
  (law r.toNNReal {ω | InfinitePath.exitsBy G (InfiniteMeasurable.marks enumeration ω) {0} n t}).toReal

theorem escapeProb_zero (G : Graph) (r : ℝ) {n : ℕ} (hn : 0 < n) :
    escapeProb G r n 0 = 0 := by
  have he : {ω : Sample | InfinitePath.exitsBy G (InfiniteMeasurable.marks enumeration ω)
      {0} n ((0:ℝ≥0):ℝ)} = ∅ := by
    apply Set.eq_empty_of_forall_not_mem
    rintro ω ⟨s,hs,ht,z,hz,hnz⟩
    norm_cast at ht
    obtain rfl : s = 0 := le_antisymm ht hs
    rw [InfinitePath.state_zero] at hz
    have hz0 : z = 0 := hz
    exact (Nat.not_le_of_lt hn) (hz0 ▸ hnz)
  unfold escapeProb
  rw [he,measure_empty,ENNReal.toReal_zero]

theorem rational_law (G : Graph) (hG : PS.LocalFinite G) :
    ∀ n : ℕ, 0 < n → ∃ m₀ : ℕ, n ≤ m₀ ∧ ∀ m ≥ m₀, ∀ a b t,
        Clock.escapeTime G n m a b t = escapeProb G ((a : ℝ)/((b : ℝ)+1)) n t := by
  intro n hn
  obtain ⟨m₀,hm₀,hcover⟩ := HarrisWordPath.finite_box_targets G hG n
  refine ⟨m₀,hm₀,?_⟩
  intro m hm a b t
  have hcast : (((a:ℝ)/((b:ℝ)+1)).toNNReal) = (a:ℝ≥0)/(b+1) := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_div]
    simp
  have he := actual_escape_mass_all G hn a b t (hcover m hm)
  unfold escapeProb
  rw [hcast,he,ENNReal.toReal_ofReal]
  unfold Clock.escapeTime Clock.mix
  exact tsum_nonneg fun k => mul_nonneg poissonPMFReal_nonneg (Clock.ratio_bounds hn G m a b k).1

theorem escape_approximable (G : Graph) (hG : PS.LocalFinite G)
    {r s : ℝ} {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (e : ℝ)
    (hr : 0 ≤ r) (hrs : r < s) (he : e < escapeProb G r n t) :
    ∃ a b : ℕ, (a:ℝ)/((b:ℝ)+1) ≤ s ∧
      e ≤ escapeProb G ((a:ℝ)/((b:ℝ)+1)) n t := by
  by_cases heNeg : e ≤ 0
  · exact ⟨0,0,by simpa using hr.trans hrs.le,heNeg.trans ENNReal.toReal_nonneg⟩
  have he0 : 0 < e := lt_of_not_ge heNeg
  have ht : 0 < t := by
    by_contra h
    have h' : t = 0 := le_antisymm (le_of_not_gt h) (zero_le _)
    rw [h',escapeProb_zero G r hn] at he
    exact heNeg he.le
  obtain ⟨m,_,hcov⟩ := HarrisWordPath.finite_box_targets G hG n
  have hcover := hcov _ le_rfl
  let M (q : ℝ) := law q.toNNReal {ω | InfinitePath.exitsBy G
    (InfiniteMeasurable.marks enumeration ω) {0} n t}
  have hE (q : ℝ) : M q = ∑' p : Σ k, PhysicalWord n m k, atomReal G t q p :=
    real_rate_escape_sum G hn q.toNNReal t ht hcover
  have hlt : ENNReal.ofReal e < ∑' p : Σ k, PhysicalWord n m k, atomReal G t r p := by
    have hh : ENNReal.ofReal e < ENNReal.ofReal (escapeProb G r n t) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg he0.le).mpr he
    unfold escapeProb at hh
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
    exact (hE r) ▸ hh
  obtain ⟨q,hq0,hqs,hq⟩ := ClockRateLower.nearby_rational_lower
    (atomReal G t) hr hrs (fun p => (atom_continuous G hn t p).continuousAt) hlt
  obtain ⟨a,b,hab⟩ := InfiniteCritical.rational_label_form hq0
  refine ⟨a,b,hab ▸ hqs.le,?_⟩
  rw [← hab]
  have hh : ENNReal.ofReal e < M q := (hE q).symm ▸ hq
  have hf := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr hh
  simpa [M,escapeProb,ENNReal.toReal_ofReal he0.le] using hf.le

theorem no_escapeRates_below (G : Graph) (hG : PS.LocalFinite G)
    {μ r : ℝ} (hμ : μ ∈ critical G) (hr : r < μ) :
    r ∉ InfiniteCritical.EscapeRates (escapeProb G) := by
  rintro ⟨hr0,e,he,hP⟩
  obtain ⟨s,hrs,hsμ⟩ := exists_between hr
  have hs : s ∈ rates G := by
    rw [← Clock.clock_eq]
    obtain ⟨c,hc⟩ := exists_nat_gt (2/e)
    have hc' : (0:ℝ) < c := (show 0 < 2/e by positivity).trans hc
    refine ⟨hr0.trans hrs.le,c,by exact_mod_cast hc',?_⟩
    intro n hn
    obtain ⟨t,ht⟩ := hP n hn
    obtain ⟨a,b,hab,hq⟩ := escape_approximable G hG hn t (e/2) hr0 hrs
      ((show e/2 < e by linarith).trans_le ht)
    obtain ⟨m₀,hm,hl⟩ := rational_law G hG n hn
    refine ⟨m₀,hm,fun m hm' => ⟨a,b,t,hab,?_⟩⟩
    rw [hl m hm' a b t]
    have hm₁ := (div_lt_iff₀ he).mp hc
    exact (show 1 ≤ (c:ℝ)*(e/2) by linarith).trans
      (mul_le_mul_of_nonneg_left hq hc'.le)
  exact (not_le_of_gt hsμ) (hμ hs)

def survivalEvent (_r : ℝ≥0) (G : Graph) : Set Sample :=
  Survival.alive (InfiniteMeasure.process (G := G) (InfiniteMeasurable.marks enumeration) {0})

theorem survival_to_escapeRates {G : Graph} {D : ℕ} (hG : Arms.Bounded G D)
    (r : ℝ≥0) (hr : 0 < law r (survivalEvent r G)) :
    (r:ℝ) ∈ InfiniteCritical.EscapeRates (escapeProb G) := by
  let p := law r (survivalEvent r G)
  have hp0 : 0 < p := hr
  have hpT : p ≠ ∞ := measure_ne_top _ _
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hpT
  let e := p.toReal/2
  have he : 0 < e := by unfold e; positivity
  have hep : ENNReal.ofReal e < p := by
    rw [← ENNReal.ofReal_toReal hpT]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg he.le).mpr (by unfold e; linarith)
  refine ⟨NNReal.coe_nonneg _,e,he,?_⟩
  intro n hn
  have hEsc := ClockProcess.escape_identity_graph r hG ({0} : Set ℕ) (Set.finite_singleton 0)
  have hSup : p ≤ ⨆ k, law r (Survival.escaped
      (InfiniteMeasure.process (G := G) (InfiniteMeasurable.marks enumeration) {0}) n k) := by
    change law r (Survival.alive (InfiniteMeasure.process (G := G)
      (InfiniteMeasurable.marks enumeration) {0})) ≤ _
    rw [hEsc]
    exact iInf_le _ n
  obtain ⟨k,hk⟩ := lt_iSup_iff.mp (hep.trans_le hSup)
  refine ⟨(k:ℝ≥0),?_⟩
  have hh := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr hk
  have hrr : ((r:ℝ).toNNReal) = r := by simp
  unfold escapeProb
  rw [hrr]
  simpa [ENNReal.toReal_ofReal he.le,Survival.escaped,
    InfinitePath.exitsBy,InfiniteMeasure.process] using hh.le

theorem original_extinction_below (Z : ℕ) (r : ℝ≥0) (hr : (r:ℝ) < Drift.mu) :
    law r (survivalEvent r (Concrete.original Z)) = 0 := by
  by_contra h
  exact (no_escapeRates_below (Concrete.original Z)
    (ClockProcess.locallyFinite_of_bounded (Concrete.original_bounded Z))
    (Concrete.original_word_critical Z) hr)
    (survival_to_escapeRates (Concrete.original_bounded Z) r (pos_iff_ne_zero.mpr h))

/-- The usual global threshold, using the fixed hub seed and the extended
infimum convention; no nonemptiness assumption for survival rates. -/
def hubGlobalThreshold (G : Graph) : ℝ≥0∞ :=
  sInf {u | ∃ r : ℝ≥0, u = r ∧ 0 < law r (survivalEvent r G)}

theorem original_global_lower (Z : ℕ) :
    ENNReal.ofReal Drift.mu ≤ hubGlobalThreshold (Concrete.original Z) := by
  apply le_sInf
  rintro u ⟨r,rfl,hr⟩
  by_contra hn
  have hh : (r:ℝ) < Drift.mu := by
    have h := lt_of_not_ge hn
    rw [← ENNReal.ofReal_coe_nnreal] at h
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg r)).mp h
  rw [original_extinction_below Z r hh] at hr
  exact (lt_irrefl 0) hr

end
end PS.ClockEscapeApprox
