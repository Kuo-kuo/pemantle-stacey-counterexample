import PS.ClockGlobalSeeds

/-! A source vertex can infect an adjacent target in one unit cell
before an independently distributed future starts. This identifies the
fixed-root and arbitrary-finite-seed survival criteria. -/
namespace PS.ClockSeedTransport
open Set MeasureTheory ProbabilityTheory ClockSpace ClockGlobalSeeds ClockRates
open InfinitePath InfiniteMeasurable
open scoped ENNReal NNReal Classical
noncomputable section

theorem shifted_marks (N : ℕ) {ω : Sample}
    (hω : ∀ i k, (ω i).2 k ∈ Ioo (0:ℝ) 1)
    (a : Clock) {t : ℝ} (ht : 0 < t) :
    (∃ k, mark a k (shift N ω) = t) ↔ (∃ k, mark a k ω = (N:ℝ)+t) := by
  constructor
  · rintro ⟨k,hk⟩
    by_cases h : k.unpair.2 < (ω (a,N+k.unpair.1)).1
    · refine ⟨Nat.pair (N+k.unpair.1) k.unpair.2,?_⟩
      simp only [mark,shift,shiftIndex,if_pos h] at hk
      simp only [mark,Nat.unpair_pair,if_pos h,Nat.cast_add]
      linarith
    · simp only [mark,shift,shiftIndex,if_neg h] at hk
      linarith
  · rintro ⟨k,hk⟩
    by_cases h : k.unpair.2 < (ω (a,k.unpair.1)).1
    · have hle : N ≤ k.unpair.1 := by
        by_contra! hn
        have hc : ((k.unpair.1:ℕ):ℝ)+1 ≤ N := by exact_mod_cast hn
        have hv := (hω (a,k.unpair.1) k.unpair.2).2
        simp only [mark,if_pos h] at hk
        linarith
      have he : N + (k.unpair.1-N) = k.unpair.1 := by omega
      have hcast : ((k.unpair.1-N:ℕ):ℝ) = k.unpair.1 - (N:ℝ) := Nat.cast_sub hle
      refine ⟨Nat.pair (k.unpair.1-N) k.unpair.2,?_⟩
      simp only [mark,Nat.unpair_pair,shift,shiftIndex,he,if_pos h,hcast]
      simp only [mark,if_pos h] at hk
      linarith
    · simp only [mark,if_neg h] at hk
      linarith [Nat.cast_nonneg (α:=ℝ) N]

theorem shifted_clear (N : ℕ) {ω : Sample}
    (hω : ∀ i k, (ω i).2 k ∈ Ioo (0:ℝ) 1)
    {x : ℕ} {s t : ℝ} (hs : 0 ≤ s)
    (h : Clear (marks enumeration (shift N ω)) x s t) :
    Clear (marks enumeration ω) x ((N:ℝ)+s) ((N:ℝ)+t) := by
  intro u hu hh
  have hp : 0 < u-(N:ℝ) := by linarith [hh.1]
  have he : (N:ℝ)+(u-(N:ℝ)) = u := by ring
  have hm : ∃ k, mark (.inl x) k ω = u := hu
  rw [← he] at hm
  have hnew := (shifted_marks N hω (.inl x) hp).mpr hm
  exact h _ hnew ⟨by linarith [hh.1],by linarith [hh.2]⟩

theorem shifted_reach (N : ℕ) {G : Graph} {ω : Sample}
    (hω : ∀ i k, (ω i).2 k ∈ Ioo (0:ℝ) 1)
    {x y k : ℕ} {s t : ℝ} (hs : 0 ≤ s)
    (h : Reach G (marks enumeration (shift N ω)) x s y t k) :
    Reach G (marks enumeration ω) x ((N:ℝ)+s) y ((N:ℝ)+t) k := by
  induction h with
  | stay hst hc => exact .stay (add_le_add_left hst _) (shifted_clear N hω hs hc)
  | @send x s y u z t k hsu hadj ha hc _ ih =>
    exact .send (add_lt_add_left hsu _) hadj
      ((shifted_marks N hω (.inr (x,y)) (hs.trans_lt hsu)).mp ha)
      (shifted_clear N hω hs hc) (ih (hs.trans hsu.le))

theorem alive_measurable_from (G : Graph) (A : Set ℕ) :
    MeasurableSet (aliveFrom G A) := by
  have he : aliveFrom G A = ⋂ n : ℕ,
      ⋃ y : ℕ, {ω | y ∈ state G (marks enumeration ω) A n} := by
    ext ω
    simp only [Set.mem_iInter,Set.mem_iUnion,Set.mem_setOf_eq]
    constructor
    · intro h n
      exact h n (Nat.cast_nonneg n)
    · intro h t ht
      obtain ⟨n,hn⟩ := exists_nat_ge t
      exact Set.nonempty_iff_ne_empty.mpr (fun h0 =>
        Set.nonempty_iff_ne_empty.mp (h n) (state_absorbing G _ A ht hn h0))
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun y =>
    measurable_state enumeration G A y measurable_const

def prefixCells (x y : ℕ) : Finset CI := {(.inl x,0),(.inl y,0),(.inr (x,y),0)}

def prefixReq (i : CI) : Set ℕ := match i.1 with
  | .inl _ => {0}
  | .inr _ => {1}

def prefixEvent (x y : ℕ) : Set Sample :=
  Set.pi (↑(prefixCells x y) : Set CI) (fun i => prefixReq i ×ˢ univ)

theorem prefix_factor (r : ℝ≥0) (x y : ℕ) (F : Set Sample) (hF : MeasurableSet F) :
    law r (prefixEvent x y ∩ shift 1 ⁻¹' F) = law r (prefixEvent x y) * law r F := by
  apply prefix_future_factor
  · simp only [prefixCells,Finset.mem_insert,Finset.mem_singleton]
    intro i hi
    rcases hi with rfl|rfl|rfl <;> exact Nat.zero_lt_succ 0
  · exact fun _ _ => (MeasurableSet.of_discrete).prod MeasurableSet.univ
  · exact hF

theorem prefix_positive {r : ℝ≥0} (hr : 0 < r) (x y : ℕ) :
    0 < law r (prefixEvent x y) := by
  rw [show prefixEvent x y = {ω | ∀ i ∈ prefixCells x y, (ω i).1 ∈ prefixReq i} by
    ext ω; simp [prefixEvent,Set.mem_pi],count_cylinder]
  refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => ne_of_gt ?_))
  rcases i with ⟨a,n⟩
  cases a
  · rw [prefixReq,rate,poissonMeasure,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact ENNReal.ofReal_pos.mpr (poissonPMFReal_pos (by norm_num))
  · rw [prefixReq,rate,poissonMeasure,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact ENNReal.ofReal_pos.mpr (poissonPMFReal_pos hr)

theorem prefix_path {G : Graph} {x y : ℕ} (hxy : G.Adj x y) {ω : Sample}
    (hω : ∀ i k, (ω i).2 k ∈ Ioo (0:ℝ) 1) (he : ω ∈ prefixEvent x y) :
    Reach G (marks enumeration ω) x 0 y 1 1 := by
  have hcnt (i : CI) (hi : i ∈ prefixCells x y) : (ω i).1 ∈ prefixReq i :=
    (he i hi).1
  have hx : (ω (.inl x,0)).1 = 0 := hcnt (.inl x,0) (by simp [prefixCells])
  have hy : (ω (.inl y,0)).1 = 0 := hcnt (.inl y,0) (by simp [prefixCells])
  have ha : (ω (.inr (x,y),0)).1 = 1 := hcnt (.inr (x,y),0) (by simp [prefixCells])
  have hc (z : ℕ) (hz : (ω (.inl z,0)).1 = 0) :
      Clear (marks enumeration ω) z 0 1 := by
    rintro t ⟨k,hk⟩ ht
    by_cases h : k.unpair.2 < (ω (.inl z,k.unpair.1)).1
    · have h0 : k.unpair.1 = 0 := by
        by_contra hh
        have hc' : (1:ℝ) ≤ k.unpair.1 := by exact_mod_cast (Nat.pos_of_ne_zero hh)
        have hv := (hω (.inl z,k.unpair.1) k.unpair.2).1
        change mark (.inl z) k ω = t at hk
        simp only [mark,if_pos h] at hk
        linarith [ht.2]
      rw [h0,hz] at h
      omega
    · change mark (.inl z) k ω = t at hk
      simp only [mark,if_neg h] at hk
      linarith [ht.1]
  let u := (ω (.inr (x,y),0)).2 0
  have hu : u ∈ Ioo (0:ℝ) 1 := hω (.inr (x,y),0) 0
  have hm : u ∈ (marks enumeration ω).arrow x y := by
    refine ⟨Nat.pair 0 0,?_⟩
    change mark (.inr (x,y)) (Nat.pair 0 0) ω = u
    simp [mark,Nat.unpair_pair,ha,u]
  exact .send hu.1 hxy hm (clear_sub (hc x hx) le_rfl hu.2.le)
    (.stay hu.2.le (clear_sub (hc y hy) hu.1.le le_rfl))

theorem adjacent_survival {r : ℝ≥0} (hr : 0 < r) {G : Graph} {x y : ℕ}
    (hxy : G.Adj x y) (hy : 0 < law r (aliveFrom G {y})) :
    0 < law r (aliveFrom G {x}) := by
  have hP := prefix_factor r x y (aliveFrom G {y}) (alive_measurable_from G {y})
  have hp : 0 < law r (prefixEvent x y ∩ shift 1 ⁻¹' aliveFrom G {y}) := by
    rw [hP]
    exact ENNReal.mul_pos (prefix_positive hr x y).ne' hy.ne'
  refine hp.trans_le (measure_mono_ae ?_)
  filter_upwards [all_locations_inside r] with ω hw
  rintro ⟨hpre,hfuture⟩ t ht
  have hstep := prefix_path hxy hw hpre
  change (state G (marks enumeration ω) {x} t).Nonempty
  by_cases h : t ≤ 1
  · obtain ⟨z,k,l,ha,_⟩ := reach_cut hstep ht h
    exact ⟨z,x,rfl,k,ha⟩
  · have h₁ : (0:ℝ) ≤ t-1 := sub_nonneg.mpr (lt_of_not_ge h).le
    obtain ⟨z,w,hw',k,hk⟩ := hfuture (t-1) h₁
    obtain rfl := Set.mem_singleton_iff.mp hw'
    have hs := shifted_reach 1 hw (s := 0) le_rfl hk
    norm_num at hs
    exact ⟨z,x,rfl,_,reach_comp hstep hs⟩

theorem connected_survival_iff {r : ℝ≥0} (hr : 0 < r)
    {G : Graph} (hG : ConnectedG G) (x y : ℕ) :
    0 < law r (aliveFrom G {x}) ↔ 0 < law r (aliveFrom G {y}) := by
  have hwalk (a b : ℕ) (h : Relation.ReflTransGen G.Adj a b)
      (hp : 0 < law r (aliveFrom G {a})) : 0 < law r (aliveFrom G {b}) := by
    induction h with
    | refl => exact hp
    | tail _ e ih => exact adjacent_survival hr (G.symm e) ih
  exact ⟨hwalk x y (hG x y),hwalk y x (hG y x)⟩

theorem no_arrows_zero : ∀ᵐ ω ∂law 0, ∀ x y k, mark (.inr (x,y)) k ω = 0 := by
  have hcount (xy : ℕ × ℕ) (n : ℕ) : ∀ᵐ ω ∂law 0, (ω (.inr xy,n)).1 = 0 := by
    let f : Sample → ℕ := fun ω => (ω (.inr xy,n)).1
    have hm : Measurable f := measurable_fst.comp (measurable_pi_apply _)
    apply (ae_iff_measure_eq (hm (measurableSet_singleton 0)).nullMeasurableSet).2
    rw [measure_univ]
    change law 0 (f ⁻¹' ({0} : Set ℕ)) = 1
    rw [← Measure.map_apply hm (measurableSet_singleton 0),count_map]
    rw [rate,poissonMeasure,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    change ENNReal.ofReal (poissonPMFReal (0:ℝ≥0) 0) = 1
    simp [poissonPMFReal]
  have hA := ae_all_iff.2 fun xy => ae_all_iff.2 fun n => hcount xy n
  filter_upwards [hA] with ω hw
  intro x y k
  simp [mark,hw]

theorem singleton_zero (G : Graph) (hG : LocalFinite G) (x : ℕ) :
    law 0 (aliveFrom G {x}) = 0 := by
  apply measure_zero_iff_ae_nmem.mpr
  filter_upwards [no_arrows_zero,ClockReset.confined_extinction 0 G hG {x} (x+1)] with ω hA hExt
  intro h
  have hn : ω ∉ Survival.exits (InfiniteMeasure.process (G := G) (marks enumeration) {x}) (x+1) := by
    intro he
    obtain ⟨n,t,ht,hn,z,hz,hx⟩ := Set.mem_iUnion.mp he
    obtain ⟨a,ha,k,hreach⟩ := hz
    obtain rfl := Set.mem_singleton_iff.mp ha
    cases hreach with
    | stay _ _ => omega
    | @send x s y u z t k hu hadj hm hc htail =>
      obtain ⟨k,hk⟩ := hm
      simp only [enumeration,hA] at hk
      linarith
  obtain ⟨t,ht,he⟩ := hExt hn
  exact Set.nonempty_iff_ne_empty.mp (h t ht) he

theorem any_finite_survival_iff (r : ℝ≥0) {G : Graph} (hG : ConnectedG G)
    (hLoc : LocalFinite G) (x : ℕ) :
    (∃ S : Finset ℕ, 0 < law r (aliveFrom G (S : Set ℕ))) ↔
      0 < law r (aliveFrom G {x}) := by
  constructor
  · rintro ⟨S,hS⟩
    obtain ⟨y,_,hy⟩ := (positive_finite_seed_iff r G S).mp hS
    by_cases h : r = 0
    · subst r
      rw [singleton_zero G hLoc y] at hy
      exact (lt_irrefl 0 hy).elim
    · exact (connected_survival_iff (pos_iff_ne_zero.mpr h) hG y x).mp hy
  · intro hs
    exact ⟨{x},by simpa using hs⟩

/-- Infimum of rates with positive survival from some finite seed.
The requirement that the seed be nonempty is automatic. -/
def finiteSeedThreshold (G : Graph) : ℝ≥0∞ :=
  sInf {u | ∃ r : ℝ≥0, u = r ∧ ∃ S : Finset ℕ, 0 < law r (aliveFrom G (S : Set ℕ))}

theorem finiteSeedThreshold_eq_hub {G : Graph} (hG : ConnectedG G) (hLoc : LocalFinite G) :
    finiteSeedThreshold G = ClockEscapeApprox.hubGlobalThreshold G := by
  unfold finiteSeedThreshold ClockEscapeApprox.hubGlobalThreshold
  congr 1
  ext u
  simp only [Set.mem_setOf_eq,any_finite_survival_iff _ hG hLoc 0]
  rfl

end
end PS.ClockSeedTransport
