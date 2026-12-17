import PS.Transfer
import Mathlib.Probability.Independence.Basic

/-! Clock-count observations on one probability space. We use precisely one
independent coordinate for each disjoint clock interval in a certificate.
No independence from the lower-level observation is asserted here. -/
open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace PS.Certificates

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def bit (empty : Bool) (n : ℕ) : Bool := decide (n = 0) == empty

def parameter (empty : Bool) (u : ℝ≥0) : ℝ :=
  if empty then exp (-(u:ℝ)) else 1 - exp (-(u:ℝ))

/-- The standard Poisson distribution is sufficient to verify the empty-count
hypothesis in the certificate lemmas. -/
theorem poisson_empty {N : Ω → ℕ} (hN : Measurable N) (u : ℝ≥0)
    (h : Measure.map N μ = poissonMeasure u) :
    μ {ω | N ω = 0} = ENNReal.ofReal (exp (-(u:ℝ))) := by
  change μ (N ⁻¹' ({0} : Set ℕ)) = _
  rw [← Measure.map_apply hN (measurableSet_singleton (0:ℕ)), h, poissonMeasure,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change ENNReal.ofReal (poissonPMFReal u 0) = _
  simp [poissonPMFReal]

theorem parameter_range (e : Bool) (u : ℝ≥0) :
    0 ≤ parameter e u ∧ parameter e u ≤ 1 := by
  have h : exp (-(u:ℝ)) ≤ 1 := exp_le_one_iff.mpr (by simp)
  cases e <;> simp [parameter, (exp_pos (-(u:ℝ))).le, h, sub_nonneg.mpr h]

theorem bit_mass [IsProbabilityMeasure μ] (N : Ω → ℕ) (hN : Measurable N)
    (e b : Bool) (u : ℝ≥0)
    (h : μ {ω | N ω = 0} = ENNReal.ofReal (exp (-(u:ℝ)))) :
    μ {ω | bit e (N ω) = b} = ENNReal.ofReal (Star.bitMass (parameter e u) b) := by
  have hs : MeasurableSet {ω | N ω = 0} := hN (measurableSet_singleton 0)
  have h0 : 0 ≤ exp (-(u:ℝ)) := (exp_pos _).le
  have h1 : exp (-(u:ℝ)) ≤ 1 := exp_le_one_iff.mpr (by simp)
  have hc : μ {ω | N ω ≠ 0} = ENNReal.ofReal (1 - exp (-(u:ℝ))) := by
    change μ ({ω | N ω = 0}ᶜ) = _
    rw [measure_compl hs (measure_ne_top μ _), measure_univ, h, ENNReal.ofReal_sub _ h0]
    norm_num
  cases e <;> cases b <;> simp [bit, parameter, Star.bitMass, h, hc]

theorem fiber (X : I → Ω → Bool) [Fintype I]
    (hX : iIndepFun X μ) (x : I → Bool) :
    μ {ω | (fun i => X i ω) = x} = ∏ i, μ {ω | X i ω = x i} := by
  have hS : {ω | (fun i => X i ω) = x} = ⋂ i ∈ (univ : Finset I), X i ⁻¹' {x i} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h i _ => congrFun h i, fun h => funext fun i => h i (mem_univ i)⟩
  rw [hS, hX.measure_inter_preimage_eq_mul univ (fun i _ => measurableSet_singleton (x i))]
  rfl

theorem poisson_bits [Fintype I] [IsProbabilityMeasure μ]
    (N : I → Ω → ℕ) (hN : ∀ i, Measurable (N i)) (hi : iIndepFun N μ)
    (e : I → Bool) (u : I → ℝ≥0)
    (hu : ∀ i, μ {ω | N i ω = 0} = ENNReal.ofReal (exp (-(u i:ℝ))))
    (x : I → Bool) :
    μ {ω | (fun i => bit (e i) (N i ω)) = x} =
      ENNReal.ofReal (∏ i, Star.bitMass (parameter (e i) (u i)) (x i)) := by
  have hind : iIndepFun (fun i ω => bit (e i) (N i ω)) μ :=
    hi.comp (fun i => bit (e i)) (fun _ => measurable_of_countable _)
  rw [fiber _ hind]
  simp_rw [bit_mass _ (hN _) _ _ _ (hu _)]
  rw [ENNReal.ofReal_prod_of_nonneg]
  intro i _
  exact Star.bit_nonneg (parameter_range (e i) (u i)).1 (parameter_range (e i) (u i)).2 _

/-- One Poisson count aggregates the recovery channels for an anchor. If
these counts belong to disjoint windows, the certificate only needs their
independence and the empty-count probability, not the full Poisson law. -/
theorem hazard [IsProbabilityMeasure μ] {j L : ℕ} (N : Fin L → Ω → ℕ)
    (hN : ∀ i, Measurable (N i)) (hind : iIndepFun N μ)
    (u : Fin L → ℝ≥0)
    (hU : ∀ i, (u i:ℝ) ≤ 2*((j:ℝ)+2)/((j:ℝ)-1)^8)
    (hu : ∀ i, μ {ω | N i ω = 0} = ENNReal.ofReal (exp (-(u i:ℝ)))) :
    Transfer.Hazard μ j L {ω | (L:ℝ)/(j:ℝ)^2 <
      Safety.count (fun i => bit false (N i ω))} := by
  refine ⟨fun i => parameter false (u i), fun ω i => bit false (N i ω),
    fun i => parameter_range false (u i), ?_, ?_, fun _ h => h⟩
  · intro i
    change 1 - exp (-(u i:ℝ)) ≤ _
    linarith [add_one_le_exp (-(u i:ℝ)), hU i]
  · exact poisson_bits N hN hind (fun _ => false) u hu


abbrev StarChannel (Z : ℕ) := Fin 2 ⊕ (Fin Z × Fin 3)

def positiveRate : ℝ≥0 := ⟨Scale.lam, (exp_pos _).le⟩

def starEmpty {Z : ℕ} : StarChannel Z → Bool
  | .inl _ => true
  | .inr (_, c) => decide (c = 0)

def starMean {Z : ℕ} (δ : ℝ≥0) : StarChannel Z → ℝ≥0
  | .inl _ => δ
  | .inr (_, c) => if c = 0 then 1 else positiveRate * δ

def starDecode {Z : ℕ} (x : StarChannel Z → Bool) : Star.Outcome Z :=
  ((x (.inl 0), x (.inl 1)), fun i => (x (.inr (i,0)), x (.inr (i,1)), x (.inr (i,2))))

def starEncode {Z : ℕ} (b : Star.Outcome Z) : StarChannel Z → Bool
  | .inl c => if c = 0 then b.1.1 else b.1.2
  | .inr (i, c) => if c = 0 then (b.2 i).1 else if c = 1 then (b.2 i).2.1 else (b.2 i).2.2

theorem star_decode_encode {Z : ℕ} (b : Star.Outcome Z) :
    starDecode (starEncode b) = b := by
  rcases b with ⟨⟨a,b⟩, f⟩
  refine Prod.ext ?_ ?_
  · simp [starDecode, starEncode]
  · funext i
    rcases h : f i with ⟨a,b,c⟩
    simp [starDecode, starEncode, h]

theorem star_encode_decode {Z : ℕ} (x : StarChannel Z → Bool) :
    starEncode (starDecode x) = x := by
  funext i
  rcases i with a|⟨a,b⟩
  · fin_cases a <;> simp [starEncode, starDecode]
  · fin_cases b <;> simp [starEncode, starDecode]

theorem star_weight {Z : ℕ} (δ : ℝ≥0) (b : Star.Outcome Z) :
    (∏ i : StarChannel Z, Star.bitMass (parameter (starEmpty i) (starMean δ i))
      (starEncode b i)) = Star.weight Scale.lam δ b := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp [Fin.prod_univ_succ, starEmpty, starMean, starEncode, positiveRate,
    parameter, Star.weight, Star.hubMass, Star.leafMass, Star.arrow, mul_assoc]

/-- The whole block uses one independent family of counts. Indexing by
interval and star channel explicitly separates leaf-arrow and recovery bits. -/
theorem base_fiber [IsProbabilityMeasure μ] {Z L : ℕ} (δ : ℝ≥0)
    (N : Fin (L-1) × StarChannel Z → Ω → ℕ)
    (hN : ∀ i, Measurable (N i)) (hind : iIndepFun N μ)
    (hu : ∀ i, μ {ω | N i ω = 0} = ENNReal.ofReal (exp (-(starMean δ i.2:ℝ))))
    (x : Fin (L-1) → Star.Outcome Z) :
    μ {ω | (fun k => starDecode (fun c => bit (starEmpty c) (N (k,c) ω))) = x} =
      ENNReal.ofReal (∏ i, Star.weight Scale.lam δ (x i)) := by
  let sample : Ω → Fin (L-1) → Star.Outcome Z :=
    fun ω k => starDecode (fun c => bit (starEmpty c) (N (k,c) ω))
  change μ {ω | sample ω = x} = _
  let y : Fin (L-1) × StarChannel Z → Bool := fun i => starEncode (x i.1) i.2
  have he : {ω | sample ω = x} =
      {ω | (fun i : Fin (L-1) × StarChannel Z => bit (starEmpty i.2) (N i ω)) = y} := by
    ext ω
    constructor
    · intro h
      funext i
      have h' := congrFun (congrArg starEncode (congrFun h i.1)) i.2
      simpa [sample, y, star_encode_decode] using h'
    · intro h
      funext k
      have h' := congrArg starDecode (show (fun c => bit (starEmpty c) (N (k,c) ω)) =
          starEncode (x k) from funext fun c => congrFun h (k,c))
      simpa [sample, star_decode_encode] using h'
  rw [he, poisson_bits N hN hind (fun i => starEmpty i.2) (fun i => starMean δ i.2) hu,
    Fintype.prod_prod_type]
  apply congrArg ENNReal.ofReal
  exact prod_congr rfl (fun i _ => star_weight δ (x i))


theorem base [IsProbabilityMeasure μ] {Z L : ℕ} (δ : ℝ≥0)
    (N : Fin (L-1) × StarChannel Z → Ω → ℕ)
    (hN : ∀ i, Measurable (N i)) (hind : iIndepFun N μ)
    (hu : ∀ i, μ {ω | N i ω = 0} = ENNReal.ofReal (exp (-(starMean δ i.2:ℝ)))) :
    Transfer.Base μ L Z δ {ω | ¬∀ k : Fin (L-1),
      Star.Good (starDecode (fun c => bit (starEmpty c) (N (k,c) ω)))} :=
  ⟨fun ω k => starDecode (fun c => bit (starEmpty c) (N (k,c) ω)),
    base_fiber δ N hN hind hu, fun _ h => h⟩

abbrev LaneChannel (j n : ℕ) :=
  (Unit ⊕ Fin (j+2)) ⊕ (Fin (10*n) × Fin 3)

def laneEmpty {j n : ℕ} : LaneChannel j n → Bool
  | .inl (.inl _) => true
  | .inl (.inr _) => false
  | .inr (_, c) => decide (c ≠ 2)

def laneMean {j n : ℕ} (w : ℝ≥0) : LaneChannel j n → ℝ≥0
  | .inl (.inl _) => w
  | .inl (.inr _) => positiveRate * w / ((j : ℝ≥0) + 2)
  | .inr (_, c) => if c = 2 then positiveRate else 1

theorem lane_weight (j n : ℕ) (w : ℝ≥0) (hw : (w:ℝ) = Count.width j) :
    (∏ i : LaneChannel j n, parameter (laneEmpty i) (laneMean w i)) =
    Trials.lane (Count.shortcut j) n := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp [laneEmpty, laneMean, parameter, positiveRate, Fin.prod_univ_succ, Trials.lane,
    Count.shortcut, hw]
  left
  rw [← mul_assoc, ← exp_add]
  norm_num

/-- The gate includes one recovery-free window at the shortcut's endpoint,
the shortcut arrows in their individual subwindows, and all three clock
tests per arm edge. Safe upstream anchors were already observed, and do
not enter this fresh probability product. -/
theorem lane_mass [IsProbabilityMeasure μ] {j n : ℕ}
    (w : ℝ≥0) (hw : (w:ℝ) = Count.width j)
    (N : LaneChannel j n → Ω → ℕ) (hN : ∀ i, Measurable (N i)) (hind : iIndepFun N μ)
    (hu : ∀ i, μ {ω | N i ω = 0} = ENNReal.ofReal (exp (-(laneMean w i:ℝ)))) :
    μ {ω | ∀ i, bit (laneEmpty i) (N i ω) = true} =
      ENNReal.ofReal (Trials.lane (Count.shortcut j) n) := by
  have he : {ω | ∀ i, bit (laneEmpty i) (N i ω) = true} =
      {ω | (fun i => bit (laneEmpty i) (N i ω)) = fun _ => true} := by
    ext ω
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  rw [he, poisson_bits N hN hind laneEmpty (laneMean w) hu]
  simp_rw [Star.bitMass, if_true]
  rw [lane_weight j n w hw]


/-- Radius of the shared shortcut arrow annulus. Its outer boundary at
level j is the inner boundary at level j-1. -/
def radius (j : ℕ) : ℝ := 1 / (j:ℝ)^8

theorem radius_nonneg (j : ℕ) : 0 ≤ radius j := by unfold radius; positivity

theorem radius_antitone {j k : ℕ} (hj : 0 < j) (h : j ≤ k) : radius k ≤ radius j := by
  unfold radius
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h) _

theorem radius_half {j : ℕ} (hj : 2 ≤ j) : radius j ≤ 1/2 := by
  exact (radius_antitone (by decide : 0 < 2) hj).trans (by norm_num [radius])

def annulus (m j : ℕ) (back : Bool) : Set ℝ :=
  if back then Set.Ico ((m:ℝ) - radius (j-1)) ((m:ℝ) - radius j)
  else Set.Ico ((m:ℝ) + radius j) ((m:ℝ) + radius (j-1))

theorem annulus_inside {m j : ℕ} (hj : 3 ≤ j) (back : Bool) :
    annulus m j back ⊆ Set.Ico ((m:ℝ)-1/2) ((m:ℝ)+1/2) := by
  have h := radius_half (show 2 ≤ j-1 by omega)
  have hz := radius_nonneg j
  cases back <;> intro t ht <;> simp [annulus] at ht <;> exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Different anchors, directions, or levels never re-read the same arrow
times. Half-open endpoints eliminate even boundary overlap. -/
theorem annulus_disjoint {m m' j k : ℕ} {a b : Bool} (hj : 3 ≤ j) (hk : 3 ≤ k)
    (h : m ≠ m' ∨ a ≠ b ∨ j ≠ k) :
    Disjoint (annulus m j a) (annulus m' k b) := by
  apply Set.disjoint_left.mpr
  intro t ht hu
  by_cases hm : m = m'
  · subst m'
    cases a <;> cases b <;> simp [annulus] at ht hu h
    · rcases lt_or_gt_of_ne h with h|h
      · linarith [ht.1, hu.2, radius_antitone (by omega : 0 < j) (by omega : j ≤ k-1)]
      · linarith [ht.2, hu.1, radius_antitone (by omega : 0 < k) (by omega : k ≤ j-1)]
    · linarith [ht.1, hu.2, radius_nonneg j, radius_nonneg k]
    · linarith [ht.2, hu.1, radius_nonneg j, radius_nonneg k]
    · rcases lt_or_gt_of_ne h with h|h
      · linarith [ht.2, hu.1, radius_antitone (by omega : 0 < j) (by omega : j ≤ k-1)]
      · linarith [ht.1, hu.2, radius_antitone (by omega : 0 < k) (by omega : k ≤ j-1)]
  · have ht' := annulus_inside hj a ht
    have hu' := annulus_inside hk b hu
    rcases lt_or_gt_of_ne hm with hm|hm
    · have hm' : (m:ℝ) + 1 ≤ m' := by exact_mod_cast hm
      linarith [ht'.2,hu'.1]
    · have hm' : (m':ℝ) + 1 ≤ m := by exact_mod_cast hm
      linarith [ht'.1,hu'.2]


open Fresh in
/-- Exact acceptance of a conjunction of local Boolean tests. Use the constant
true test on all coordinates outside the gate mask. -/
theorem gate_avg {ι : Type} [Fintype ι] {D : ι → Type} [∀ i, Fintype (D i)]
    (P : Law D) (ok : ∀ i, D i → Bool) :
    avg P (flag (fun x => decide (∀ i, ok i (x i) = true)) true) =
      ∏ i, ∑ a, if ok i a then P.p i a else 0 := by
  rw [Fintype.prod_sum]
  unfold avg
  apply sum_congr rfl
  intro x _
  by_cases h : ∀ i, ok i (x i) = true
  · simp [flag, wt, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hz : (∏ k, if ok k (x k) then P.p k (x k) else 0) = 0 :=
      prod_eq_zero (mem_univ i) (if_neg hi)
    simp [flag, h, hz]

end PS.Certificates
