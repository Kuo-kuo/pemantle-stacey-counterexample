import PS.ClockSlotFactor
import PS.ClockWordObservers

/-! A physical forward attempt supplies the abstract slot without imposing
a fresh copy of its word or of the lane gates. Its coordinates may belong
to a larger observation table. -/
namespace PS.ClockPhysicalSlot
open Set Finset MeasureTheory ProbabilityTheory
open ClockSpace ClockConcreteLane ClockActualReservoir ClockMixedWindows Fresh
open scoped NNReal ENNReal Classical
noncomputable section

theorem mass_flag {Ω I B : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : I → Type} [Fintype I] [∀ i, Fintype (D i)]
    (P : Law D) (X : Ω → World D)
    (hm : ∀ x, NullMeasurableSet {ω | X ω = x} μ)
    (hp : ∀ x, μ {ω | X ω = x} = ENNReal.ofReal (wt P x))
    (g : World D → B) (b : B) :
    μ {ω | g (X ω) = b} = ENNReal.ofReal (avg P (flag g b)) := by
  have he : {ω | g (X ω) = b} = ⋃ x ∈ (univ : Finset (World D)).filter (fun x => g x = b), {ω | X ω = x} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨X ω,h,rfl⟩,fun ⟨x,h,hx⟩ => hx.symm ▸ h⟩
  rw [he, measure_biUnion_finset₀]
  · simp_rw [hp]
    rw [← ENNReal.ofReal_sum_of_nonneg (f := wt P) (fun x _ =>
      prod_nonneg (fun i _ => P.pos i (x i)))]
    congr 1
    unfold avg
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : g x = b <;> simp [flag,h]
  · intro x _ y _ h
    apply Disjoint.aedisjoint
    exact (Set.disjoint_singleton.mpr h).preimage X
  · exact fun x _ => hm x

variable {V I : Type} [Fintype V] [DecidableEq V]
variable {D : I → Type} [Fintype I] [∀ i, Fintype (D i)]

theorem avg_flag_nonneg {B : Type} (P : Law D) (g : World D → B) (b : B) :
    0 ≤ avg P (flag g b) := by
  apply sum_nonneg
  intro x _
  apply mul_nonneg (prod_nonneg fun i _ => P.pos i (x i))
  unfold flag
  split <;> norm_num

/-- The gate's exact lane mass and the chronological reservoir map law
give a concrete slot whenever the observations genuinely read those
events. No independence between gate and map is assumed here: it is
deduced in `Timeline` from the supplied product and disjoint reads. -/
def forwardSlot (P : Law D) (X : Sample → World D)
    (hm : ∀ x, NullMeasurableSet {ω | X ω = x} (law Certificates.positiveRate))
    (hp : ∀ x, law Certificates.positiveRate {ω | X ω = x} = ENNReal.ofReal (wt P x))
    (Z : ℕ) {j : ℕ} (hj : ExpanderThreshold.start ≤ j) {a : ℝ} (ha : 0 ≤ a)
    (w : ℝ≥0) (hw : (w:ℝ) = Count.width j)
    (G : SimpleGraph V) (e : V ↪ ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t)
    (hlen : ⟨t-s,sub_nonneg.mpr hst.le⟩ = (8 * Fintype.card V : ℝ≥0))
    (hc : 0 < Jump.capacity V (Certificates.positiveRate:ℝ))
    {R mask : Set I}
    (g : World D → Bool) (T : MapAt D V)
    (hg : Reads mask g) (hT : ∀ A, Reads maskᶜ (T A))
    (hRg : Reads R g) (hRT : ∀ A, Reads R (T A))
    (gate_actual : ∀ᵐ ω ∂law Certificates.positiveRate, g (X ω) = true ↔ ω ∈ gate Z j a w)
    (map_actual : ∀ A, ∀ᵐ ω ∂law Certificates.positiveRate, T A (X ω) = actualMap G e s t ω A) :
    Timeline.Slot P G (capacityNN e Certificates.positiveRate)
      (Trials.lane (Count.shortcut j) (Count.level j)) R where
  gate := g
  map := T
  mask := mask
  early := hg
  late := hT
  localGate := hRg
  localMap := hRT
  prob := by
    have hEq : {ω | g (X ω) = true} =ᵐ[law Certificates.positiveRate] gate Z j a w :=
      gate_actual.mono fun _ h => propext h
    have hh := mass_flag P X hm hp g true
    rw [measure_congr hEq, gate_mass Z hj ha w hw] at hh
    obtain ⟨h0,h1⟩ := Count.shortcut_bounds ((le_max_left _ _).trans hj) (Count.level_lower j)
    exact (ENNReal.ofReal_eq_ofReal_iff
      (Trials.lane_valid ((Real.exp_pos _).le.trans h0) h1 _).1 (avg_flag_nonneg P g true)).mp hh |>.symm
  law A K := by
    have hEq : {ω | T A (X ω) = K} =ᵐ[law Certificates.positiveRate]
      {ω | actualMap G e s t ω A = K} := (map_actual A).mono fun _ h => congrArg (fun y => y = K) h
    have hh := mass_flag P X hm hp (T A) K
    rw [measure_congr hEq, actual_evaluated_mass G e Certificates.positiveRate hc hs hst, hlen] at hh
    have hcap := capacityNN_real e Certificates.positiveRate
    exact (ENNReal.ofReal_eq_ofReal_iff
      ((Middle.window_unit Certificates.positiveRate.coe_nonneg (hcap.symm ▸ hc)
        hcap.ge (Dual.point_unit K) _ A).1)
      (avg_flag_nonneg P (T A) K)).mp hh |>.symm


/-- A finite common physical experiment, including the exact world atom
law and null measurability needed to transfer arbitrary tests. -/
structure Experiment {J : Type} [Fintype J] (E : J → Type) [∀ i, Fintype (E i)] (r : ℝ≥0) where
  P : Law E
  sample : Sample → World E
  null_atom : ∀ x, NullMeasurableSet {ω | sample ω = x} (law r)
  atom : ∀ x, law r {ω | sample ω = x} = ENNReal.ofReal (wt P x)

variable {C W L : Type} [Fintype C] [Fintype W] [Fintype L] [DecidableEq L]

/-- Supply a single product law for finite postprocessings of actual mixed
clock data. A finite postprocessing stores all outputs later tests may
need from its region; subsequent reads reuse that output. -/
def mixedExperiment
    (r : ℝ≥0) (c : C → Clock) (a b : C → ℝ) (labels : W → L → Clock)
    (s t : W → ℝ) (N : ℕ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, b k ≤ N)
    (hs : ∀ w, 0 ≤ s w) (hst : ∀ w, s w < t w) (ht : ∀ w, t w ≤ N)
    (hinj : ∀ w, Function.Injective (labels w))
    (hdc : ∀ k l, k ≠ l → c k = c l → Disjoint (Ioc (a k) (b k)) (Ioc (a l) (b l)))
    (hdm : ∀ k w i, c k = labels w i →
      Disjoint (Ioc (a k) (b k)) (Ioc (s w) (t w)))
    (hdw : ∀ w v, w ≠ v → ∀ i j, labels w i = labels v j →
      Disjoint (Ioc (s w) (t w)) (Ioc (s v) (t v)))
    (E : C ⊕ W → Type) [∀ i, Fintype (E i)]
    (f : ∀ i, ℕ ⊕ List L → E i) : Experiment E r := by
  letI : MeasurableSpace (ℕ ⊕ List L) := ⊤
  letI : DiscreteMeasurableSpace (ℕ ⊕ List L) := ⟨fun _ => trivial⟩
  letI (i : C ⊕ W) : MeasurableSpace (E i) := ⊤
  letI (i : C ⊕ W) : MeasurableSingletonClass (E i) := ⟨fun _ => trivial⟩
  let X (i : C ⊕ W) (ω : Sample) := f i (mixedWords c a b labels s t N i ω)
  have hX (i : C ⊕ W) (x : E i) : NullMeasurableSet (X i ⁻¹' {x}) (law r) :=
    mixedWords_null_preimage r c a b labels s t N hs hst hinj hdc i (f i ⁻¹' {x})
  have hi : iIndepFun X (law r) :=
    (independent_mixedWords r c a b labels s t N ha hb hs hst ht hinj hdc hdm hdw).comp
      f (fun _ => measurable_of_countable _)
  refine ⟨ClockAdaptiveAdapter.nullObservationLaw X hX, fun ω i => X i ω, ?_,
    ClockAdaptiveAdapter.null_observation_fiber X hX hi⟩
  intro x
  have he : {ω | (fun i => X i ω) = x} = ⋂ i, X i ⁻¹' {x i} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      funext_iff]
  rw [he]
  exact NullMeasurableSet.iInter fun i => hX i (x i)


/-- Factor the lane gate against the entire action map, not merely its
output on one starting subset. All evaluations of the map are coherent. -/
theorem forward_gate_shared_map_atom
    (Z : ℕ) {j : ℕ} (hj : ExpanderThreshold.start ≤ j) {a : ℝ} (ha : 0 ≤ a)
    (w : ℝ≥0) (hw : (w:ℝ) = Count.width j)
    (G : SimpleGraph V) (e : V ↪ ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t)
    (hafter : ∀ v : Chan j, upper j a w v ≤ s)
    (hc : 0 < Jump.capacity V (Certificates.positiveRate:ℝ))
    (M : HarrisWindow.SharedMap V) :
    law Certificates.positiveRate (gate Z j a w ∩ {ω | actualMap G e s t ω = M}) =
      ENNReal.ofReal (Trials.lane (Count.shortcut j) (Count.level j)) *
      ENNReal.ofReal (HarrisWindow.mapMass G Certificates.positiveRate
        (capacityNN e Certificates.positiveRate) ⟨t-s,sub_nonneg.mpr hst.le⟩ M) := by
  obtain ⟨N,hN⟩ := exists_nat_ge t
  let A (v : Chan j) : Set ℕ := {n | Certificates.bit (Certificates.laneEmpty v) n = true}
  let B : Set (List (HarrisWindow.Label V)) := {v | HarrisWindow.applyWord G v = M}
  have hgate : gate Z j a w =
    {ω | ∀ i, ClockCountSum.soundCount (clock Z j) (lower j a w) (upper j a w) N i ω ∈ A i} := by
    ext ω
    simp only [gate, counts, A, Set.mem_setOf_eq]
    simp_rw [ClockSlotFactor.soundCount_bit_horizon _ _ _ (horizon j a w) N _ ω]
  have hmap : {ω | actualMap G e s t ω = M} =
    {ω | (ClockShiftedWord.windowWord (clockLabels e) s t ω).map Prod.snd ∈ B} := rfl
  have h := ClockSlotFactor.count_gate_word_factor Certificates.positiveRate (clock Z j)
    (lower j a w) (upper j a w) (clockLabels e) s t N (lower_nonneg j ha w)
    (fun v => (hafter v).trans (hst.le.trans hN)) hs hst hN
    (clockLabels_injective e) (same_clock_disjoint Z hj a w)
    (fun _ _ _ => separated (hafter _)) A B
  rw [← hgate, ← hmap, gate_mass Z hj ha w hw,
    actual_map_mass G e Certificates.positiveRate hc hs hst] at h
  exact h

end
end PS.ClockPhysicalSlot
