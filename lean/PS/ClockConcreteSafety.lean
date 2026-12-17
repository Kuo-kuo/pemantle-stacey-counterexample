import PS.ClockConcreteLane
import PS.HierarchyHazard

/-! Concrete unsafe-anchor observations for the upper recursion. Position
zero is never a candidate: its window is intentionally empty. All other
recovery windows lie inside the child block; read the hub and every
upstream rail vertex, but not the destination's private recovery clock. -/
open Set Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
noncomputable section
namespace PS.ClockConcreteSafety
open Arms Recurrence Concrete ConcreteBridgePaths ExpanderThreshold
  Certificates ClockSpace ClockCountSum InfinitePath

def radius (j : ℕ) : ℝ := 1 / ((j:ℝ)-1)^8

theorem radius_range {j : ℕ} (hj : 3 ≤ j) : 0 ≤ radius j ∧ radius j ≤ 1/2 := by
  have h : (3:ℝ) ≤ j := by exact_mod_cast hj
  have hd : (0:ℝ) < ((j:ℝ)-1)^8 := pow_pos (by linarith) _
  refine ⟨div_nonneg (by norm_num) hd.le, (div_le_iff₀ hd).mpr ?_⟩
  have hb := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num)
    (show (2:ℝ) ≤ (j:ℝ)-1 by linarith) 8
  norm_num at hb
  linarith

abbrev Atom (j l : ℕ) := Fin l × Fin (j+2)

def anchor {l : ℕ} (a : ℕ) (k : Fin l) : ℝ := ((a+k.val:ℕ):ℝ)

def padding {l : ℕ} (j : ℕ) (k : Fin l) : ℝ :=
  if k.val = 0 then 0 else radius j

def lower {l : ℕ} (j a : ℕ) (k : Fin l) : ℝ := anchor a k - padding j k
def upper {l : ℕ} (j a : ℕ) (k : Fin l) : ℝ := anchor a k + padding j k

def label {j l : ℕ} (Z : ℕ) (v : Atom j l) : Clock :=
  Sum.inl (shortRoute Z j v.2)

theorem positive_rail (Z : ℕ) {j : ℕ} (hj : start ≤ j) (i : ℕ) :
    0 < rail (originalPlan Z) i := by
  cases i with
  | zero =>
    have e := (short_adj Z hj (i:=0) (by omega)).ne
    change 0 ≠ shortRoute Z j 1 at e
    exact Nat.pos_of_ne_zero (fun h => e (by simp [shortRoute,h]))
  | succ i =>
    have h := base_strict (originalPlan Z) (Nat.zero_lt_succ i)
    unfold rail
    exact h.trans_le (Nat.le_add_right _ _)

theorem safe_vertex_injective (Z : ℕ) {j : ℕ} (hj : start ≤ j) :
    Function.Injective (fun i : Fin (j+2) => shortRoute Z j i) := by
  rintro ⟨(_|i),hi⟩ ⟨(_|k),hk⟩ he
  · rfl
  · have h : k ≤ j := by omega
    change 0 = shortRoute Z j (k+1) at he
    simp [shortRoute,h] at he
    exact (Nat.ne_of_gt (positive_rail Z hj k) he.symm).elim
  · have h : i ≤ j := by omega
    change shortRoute Z j (i+1) = 0 at he
    simp [shortRoute,h] at he
    exact (Nat.ne_of_gt (positive_rail Z hj i) he).elim
  · have h₁ : i ≤ j := by omega
    have h₂ : k ≤ j := by omega
    change shortRoute Z j (i+1) = shortRoute Z j (k+1) at he
    simp [shortRoute,h₁,h₂] at he
    have h := rail_inj (originalPlan Z) he
    subst k
    rfl

theorem padding_bounds {j l : ℕ} (hj : 3 ≤ j) (k : Fin l) :
    0 ≤ padding j k ∧ padding j k ≤ 1/2 := by
  by_cases he : k.val = 0
  · simp [padding,he]
  · simpa [padding,he] using radius_range hj

theorem endpoints {j l : ℕ} (hj : 3 ≤ j) (a : ℕ) (k : Fin l) :
    (a:ℝ) ≤ lower j a k ∧ lower j a k ≤ upper j a k ∧ upper j a k ≤ (a+l:ℕ) := by
  have hp := padding_bounds hj k
  have hk : (k.val:ℝ)+1 ≤ l := by
    exact_mod_cast Nat.succ_le_of_lt k.isLt
  have ha : (anchor a k:ℝ) = a+k.val := by simp [anchor]
  have hh : ((a+l:ℕ):ℝ) = a+l := by simp
  refine ⟨?_, by unfold lower upper; linarith [hp.1], ?_⟩
  · by_cases hz : k.val = 0
    · simp [lower,padding,hz,anchor]
    · have h : (1:ℝ) ≤ k.val := by exact_mod_cast (show 1 ≤ k.val by omega)
      unfold lower
      linarith [hp.2]
  · unfold upper
    linarith [hp.2]

theorem disjoint_group_windows (Z : ℕ) {j l : ℕ} (hj : start ≤ j) (h3 : 3 ≤ j) (a : ℕ) :
    ∀ v w : Atom j l, v ≠ w → label Z v = label Z w →
      Disjoint (Ioc (lower j a v.1) (upper j a v.1))
        (Ioc (lower j a w.1) (upper j a w.1)) := by
  rintro ⟨v,i⟩ ⟨w,k⟩ hne he
  have hik : i = k := safe_vertex_injective Z hj (Sum.inl.inj he)
  subst k
  have hvw : v ≠ w := fun e => hne (by rw [e])
  have hsep {v' w' : Fin l} (h : v' < w') : upper j a v' ≤ lower j a w' := by
    have hn : v'.val+1 ≤ w'.val := Nat.succ_le_of_lt h
    have hn' : (v'.val:ℝ)+1 ≤ w'.val := by exact_mod_cast hn
    unfold upper lower anchor
    push_cast
    linarith [(padding_bounds h3 v').2, (padding_bounds h3 w').2]
  rcases lt_or_gt_of_ne hvw with h|h
  · exact ClockConcreteLane.separated (hsep h)
  · exact (ClockConcreteLane.separated (hsep h)).symm

def count (Z j l a : ℕ) (v : Atom j l) : Sample → ℕ :=
  soundCount (label Z) (fun v => lower j a v.1) (fun v => upper j a v.1) (a+l) v

def group {j l : ℕ} (k : Fin l) : Finset (Atom j l) :=
  univ.image (Prod.mk k)

theorem group_disjoint {j l : ℕ} {k k' : Fin l} (h : k ≠ k') :
    Disjoint (group (j:=j) k) (group (j:=j) k') := by
  apply Finset.disjoint_left.mpr
  intro w hw hw'
  obtain ⟨a,_,rfl⟩ := mem_image.mp hw
  obtain ⟨b,_,he⟩ := mem_image.mp hw'
  exact h (congrArg Prod.fst he).symm

def total (Z j l a : ℕ) (k : Fin l) (ω : Sample) : ℕ :=
  ∑ v ∈ group (j:=j) k, count Z j l a v ω

def mean {l : ℕ} (j : ℕ) (k : Fin l) : ℝ≥0 :=
  (j+2:ℕ) * Real.toNNReal (2 * padding j k)

theorem mean_upper {j l : ℕ} (h3 : 3 ≤ j) (k : Fin l) :
    (mean j k:ℝ) ≤ 2*((j:ℝ)+2)/((j:ℝ)-1)^8 := by
  have hnn : 0 ≤ 2*padding j k := by linarith [(padding_bounds h3 k).1]
  have hr : 0 ≤ radius j := (radius_range h3).1
  have hu : padding j k ≤ radius j := by by_cases h : k.val = 0 <;> simp [padding,h,hr]
  simp only [mean, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_add, Nat.cast_ofNat, Real.coe_toNNReal _ hnn]
  calc
    _ ≤ ((j:ℝ)+2)*(2*radius j) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu (by norm_num)) (by positivity)
    _ = _ := by unfold radius; ring

theorem count_measurable (Z : ℕ) {j l : ℕ} (hj : start ≤ j) (h3 : 3 ≤ j) (a : ℕ)
    (v : Atom j l) : Measurable (count Z j l a v) :=
  measurable_soundCount (disjoint_group_windows Z hj h3 a) _ v

theorem counts_indep (Z : ℕ) {j l : ℕ} (hj : start ≤ j) (h3 : 3 ≤ j) (a : ℕ) :
    iIndepFun (count Z j l a) (law positiveRate) := by
  apply independent_soundCounts (disjoint_group_windows Z hj h3 a) positiveRate (a+l)
  · exact fun v => (Nat.cast_nonneg a).trans (endpoints h3 a v.1).1
  · exact fun v => (endpoints h3 a v.1).2.2

theorem total_measurable (Z : ℕ) {j l : ℕ} (hj : start ≤ j) (h3 : 3 ≤ j) (a : ℕ)
    (k : Fin l) : Measurable (total Z j l a k) :=
  Finset.measurable_sum _ (fun v _ => count_measurable Z hj h3 a v)

theorem totals_indep (Z : ℕ) {j l : ℕ} (hj : start ≤ j) (h3 : 3 ≤ j) (a : ℕ) :
    iIndepFun (total Z j l a) (law positiveRate) :=
  independent_group_sums (count_measurable Z hj h3 a) (counts_indep Z hj h3 a)
    group (fun _ _ h => group_disjoint h)

theorem totals_map (Z : ℕ) {j l : ℕ} (hj : start ≤ j) (h3 : 3 ≤ j) (a : ℕ)
    (k : Fin l) : Measure.map (total Z j l a k) (law positiveRate) = poissonMeasure (mean j k) := by
  have hp (v : Atom j l) : Measure.map (count Z j l a v) (law positiveRate) =
      poissonMeasure (Real.toNNReal (2*padding j v.1)) := by
    have he := endpoints h3 a v.1
    rw [count, soundCount_map (disjoint_group_windows Z hj h3 a) positiveRate _ _
      ((Nat.cast_nonneg a).trans he.1) he.2.1 he.2.2]
    congr 1
    apply NNReal.eq
    have hnn : 0 ≤ 2*padding j v.1 := by linarith [(padding_bounds h3 v.1).1]
    simp [label,rate, Real.coe_toNNReal _ hnn,lower,upper]
    ring
  unfold total
  rw [independent_finset_sum (count_measurable Z hj h3 a) (counts_indep Z hj h3 a) _ hp]
  congr 1
  rw [group, sum_image]
  · simp [mean,nsmul_eq_mul]
  · intro u _ v _ h
    exact congrArg Prod.snd h


def unsafeBit (Z j l a : ℕ) (ω : Sample) (k : Fin l) : Bool :=
  bit false (total Z j l a k ω)

theorem unsafe_measurable (Z : ℕ) {j l : ℕ} (hj : start ≤ j) (h3 : 3 ≤ j) (a : ℕ) :
    Measurable (unsafeBit Z j l a) :=
  measurable_pi_lambda _ (fun k => (measurable_of_countable (bit false)).comp
    (total_measurable Z hj h3 a k))

theorem unsafe_fiber (Z : ℕ) {j l : ℕ} (hj : start ≤ j) (h3 : 3 ≤ j) (a : ℕ)
    (x : Fin l → Bool) :
    law positiveRate {ω | unsafeBit Z j l a ω = x} =
      ENNReal.ofReal (Safety.weight (fun k => parameter false (mean j k)) x) := by
  exact poisson_bits (total Z j l a) (total_measurable Z hj h3 a)
    (totals_indep Z hj h3 a) _ _
    (fun k => poisson_empty (total_measurable Z hj h3 a k) _ (totals_map Z hj h3 a k)) x

theorem nzero_iff (Z j l a : ℕ) (ω : Sample) (k : Fin l) :
    total Z j l a k ω = 0 ↔ ∀ i : Fin (j+2), count Z j l a (k,i) ω = 0 := by
  unfold total
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro h i
    exact h (k,i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  · rintro h v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact h i

theorem safe_iff (Z j l a : ℕ) (ω : Sample) (k : Fin l) :
    unsafeBit Z j l a ω k = false ↔ ∀ i : Fin (j+2),
      Clear (InfiniteMeasurable.marks enumeration ω) (shortRoute Z j i)
        (lower j a k) (upper j a k) := by
  have hb : unsafeBit Z j l a ω k = false ↔ total Z j l a k ω = 0 := by
    simp [unsafeBit,bit]
  rw [hb,nzero_iff]
  apply forall_congr'
  intro i
  exact (soundCount_zero (label Z) (fun v : Atom j l => lower j a v.1)
    (fun v : Atom j l => upper j a v.1) (a+l) (k,i) ω).trans
      (ClockConcreteBase.no_recovery_iff ω _ _ _)

theorem boundary_dropped (Z j l a : ℕ) (ω : Sample) (k : Fin l) (h : k.val = 0) :
    unsafeBit Z j l a ω k = false := by
  apply (safe_iff Z j l a ω k).mpr
  intro i t ht
  simp [lower,upper,padding,h]

theorem safety_at (Z j l a : ℕ) (ω : Sample) {x : ℕ} (hx : a < x) (hy : x < a+l)
    (hs : x ∉ HierarchyHazard.unsafeAnchors a (unsafeBit Z j l a ω)) :
    let M := InfiniteMeasurable.marks enumeration ω
    Clear M 0 ((x:ℝ)-radius j) ((x:ℝ)+radius j) ∧
    ∀ i ≤ j, Clear M (rail (originalPlan Z) i) ((x:ℝ)-radius j) ((x:ℝ)+radius j) := by
  let k : Fin l := ⟨x-a,by omega⟩
  have hpos : k.val ≠ 0 := by dsimp [k]; omega
  have hk : a+k.val = x := by dsimp [k]; omega
  have hb : unsafeBit Z j l a ω k = false := by
    cases h : unsafeBit Z j l a ω k with
    | false => rfl
    | true => exact (hs (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,h⟩,hk⟩)).elim
  have hh := (safe_iff Z j l a ω k).mp hb
  have hs' : ∀ i : Fin (j+2), Clear (InfiniteMeasurable.marks enumeration ω)
      (shortRoute Z j i) ((x:ℝ)-radius j) ((x:ℝ)+radius j) := by
    intro i
    simpa [lower,upper,padding,hpos,anchor,hk] using hh i
  refine ⟨hs' ⟨0,by omega⟩,?_⟩
  intro i hi
  simpa [shortRoute,hi] using hs' ⟨i+1,by omega⟩

def childSample (Z j r : ℕ) (i : Fin (B (j+1))) :
    Sample → Fin (L j) → Bool :=
  unsafeBit Z (j+1) (L j) (Hierarchy.childId j r i * L j)

def childUnsafe (Z : ℕ) : HierarchyUniform.Unsafe Sample :=
  HierarchyHazard.observedUnsafe (childSample Z)

theorem actual_hazard (Z : ℕ) {j r : ℕ} (hj : start ≤ j+1) (h3 : 3 ≤ j+1)
    (i : Fin (B (j+1))) :
    Transfer.Hazard (law positiveRate) (j+1) (L j)
      (HierarchyUniform.hazard (childUnsafe Z) j r i) := by
  let p (k : Fin (L j)) := parameter false (mean (j+1) k)
  refine HierarchyHazard.observed_hazard (childSample Z) p
    (fun k => parameter_range false _) (fun k => ?_)
    (unsafe_fiber Z hj h3 _)
  have hp : (mean (j+1) k:ℝ) ≤ _ := mean_upper h3 k
  change 1 - Real.exp (-(mean (j+1) k:ℝ)) ≤ _
  exact (by linarith [Real.add_one_le_exp (-(mean (j+1) k:ℝ))] :
    1 - Real.exp (-(mean (j+1) k:ℝ)) ≤ (mean (j+1) k:ℝ)).trans hp

theorem actual_hazard_bound (Z : ℕ) {j r : ℕ} (hj : start ≤ j+1)
    (i : Fin (B (j+1))) :
    law positiveRate (HierarchyUniform.hazard (childUnsafe Z) j r i) ≤
      ENNReal.ofReal (Real.exp (-(L j:ℝ)/(2*((j:ℝ)+1)^2))) := by
  have hs := (start_specs hj).1
  have ht : 10 ≤ j+1 := by omega
  simpa only [Nat.cast_add,Nat.cast_one] using
    Transfer.hazard_bound ht (actual_hazard Z hj (by omega) i)


/-- Only the upstream recovery marks in the child's own (a,a+l] matter.
This pointwise statement also holds on exceptional sample outcomes. -/
theorem local_observation (Z : ℕ) {j l : ℕ} (h3 : 3 ≤ j) (a : ℕ) {ω ω' : Sample}
    (he : ∀ (i : Fin (j+2)) t, t ∈ Ioc (a:ℝ) (a+l:ℕ) →
      (t ∈ (InfiniteMeasurable.marks enumeration ω).recover (shortRoute Z j i) ↔
        t ∈ (InfiniteMeasurable.marks enumeration ω').recover (shortRoute Z j i))) :
    unsafeBit Z j l a ω = unsafeBit Z j l a ω' := by
  have hclear (k : Fin l) (i : Fin (j+2)) :
      Clear (InfiniteMeasurable.marks enumeration ω) (shortRoute Z j i)
          (lower j a k) (upper j a k) ↔
        Clear (InfiniteMeasurable.marks enumeration ω') (shortRoute Z j i)
          (lower j a k) (upper j a k) := by
    have hbox (t : ℝ) (ht : lower j a k < t ∧ t ≤ upper j a k) :
        t ∈ Ioc (a:ℝ) (a+l:ℕ) :=
      ⟨(endpoints h3 a k).1.trans_lt ht.1,ht.2.trans (endpoints h3 a k).2.2⟩
    constructor
    · intro h t ht ht'
      exact h t ((he i t (hbox t ht')).mpr ht) ht'
    · intro h t ht ht'
      exact h t ((he i t (hbox t ht')).mp ht) ht'
  funext k
  have hiff := (safe_iff Z j l a ω k).trans
    ((forall_congr' (hclear k)).trans (safe_iff Z j l a ω' k).symm)
  cases h : unsafeBit Z j l a ω k <;> cases h' : unsafeBit Z j l a ω' k
  · rfl
  · exact (hiff.mp h).symm.trans h'
  · exact h.symm.trans (hiff.mpr h')
  · rfl

def Clean (Z j : ℕ) (ω : Sample) (x : ℕ) : Prop :=
  let M := InfiniteMeasurable.marks enumeration ω
  Clear M 0 ((x:ℝ)-radius j) ((x:ℝ)+radius j) ∧
    ∀ i ≤ j, Clear M (rail (originalPlan Z) i) ((x:ℝ)-radius j) ((x:ℝ)+radius j)

theorem clean_usable (Z : ℕ) {j r : ℕ} (i : Fin (B (j+1))) {ω : Sample} {x : ℕ}
    (hlo : Hierarchy.childId j r i * L j + Packing.marginSlots (Count.level (j+1)) ≤ x)
    (hhi : x + Packing.marginSlots (Count.level (j+1)) < Hierarchy.childId j r i * L j + L j)
    (h : x ∉ childUnsafe Z j r i ω) :
    Clean Z (j+1) ω x := by
  have hb : 0 < Packing.marginSlots (Count.level (j+1)) := by
    unfold Packing.marginSlots
    exact Nat.ceil_pos.mpr (by positivity)
  exact safety_at Z (j+1) (L j) (Hierarchy.childId j r i * L j) ω (by omega) (by omega) h

/-- Integrate the genuine unsafe set with chronological shortlist packing.
The selected clocks themselves witness recovery safety, not just numeric
absence from a separately hypothesized hazard list. -/
theorem actual_guarded_scans (Z : ℕ) {J j r : ℕ} (hJ : 14000 ≤ J) (hj : J ≤ j)
    (C : Hierarchy.Children j) (ω : Sample)
    (hsub : ∀ a, Hierarchy.anchors (C a) ⊆ Hierarchy.interval j (Hierarchy.childId j r a))
    (hsize : ∀ a, C a ≠ none → Union.floorCount J j ≤ (Hierarchy.anchors (C a)).card)
    {a b : Fin (B (j+1))} (hab : a < b) (ha : C a ≠ none) (hb : C b ≠ none)
    (hua : ω ∉ HierarchyUniform.hazard (childUnsafe Z) j r a)
    (hub : ω ∉ HierarchyUniform.hazard (childUnsafe Z) j r b) :
    let n := Count.level (j+1)
    let w := Packing.marginSlots n
    let S := Hierarchy.anchors (C a)
    let T := Hierarchy.anchors (C b)
    let U := Hierarchy.childId j r a * L j
    let V := Hierarchy.childId j r b * L j
    ∃ f g : Fin (Count.attempts (j+1) n (L j)) → ℕ,
      (∀ i, f i ∈ Packing.slice S (S.card-trim j) (trim j) ∧ Clean Z (j+1) ω (f i) ∧
        U+w ≤ f i ∧ f i+w < U+L j) ∧
      (∀ i, g i ∈ Packing.slice T 0 (trim j) ∧ Clean Z (j+1) ω (g i) ∧
        V+w ≤ g i ∧ g i+w < V+L j) ∧
      (∀ i k, i < k → f i + Count.gap n ≤ f k) ∧
      (∀ i k, i < k → g k + Count.gap n ≤ g i) ∧
      ∀ i k, f i + 2*w < g k := by
  obtain ⟨f,g,hf,hg,hfsep,hgsep,hfg⟩ := Hierarchy.guarded_scan hJ hj C
    (fun i => childUnsafe Z j r i ω) hsub hsize hab ha hb (le_of_not_gt hua) (le_of_not_gt hub)
  refine ⟨f,g,?_,?_,hfsep,hgsep,hfg⟩
  · intro i
    obtain ⟨hs,hn,hlo,hhi⟩ := hf i
    exact ⟨hs, clean_usable Z a hlo hhi hn, hlo, hhi⟩
  · intro i
    obtain ⟨hs,hn,hlo,hhi⟩ := hg i
    exact ⟨hs, clean_usable Z b hlo hhi hn, hlo, hhi⟩


theorem actual_unsafe_observable (Z : ℕ) {j r : ℕ} (hj : start ≤ j+1) (h3 : 3 ≤ j+1)
    (i : Fin (B (j+1))) : Hierarchy.Observable (childUnsafe Z j r i) := by
  have h : Hierarchy.Observable (childSample Z j r i) := fun x =>
    unsafe_measurable Z hj h3 _ (measurableSet_singleton x)
  exact Hierarchy.observed_map h (HierarchyHazard.unsafeAnchors (Hierarchy.childId j r i * L j))

theorem actual_hazard_measurable (Z : ℕ) {j r : ℕ} (hj : start ≤ j+1) (h3 : 3 ≤ j+1)
    (i : Fin (B (j+1))) : MeasurableSet (HierarchyUniform.hazard (childUnsafe Z) j r i) := by
  have h := (Hierarchy.observed_map (actual_unsafe_observable Z (r:=r) hj h3 i)
    (fun s => decide (L j / (j+1)^2 < (s : Finset ℕ).card))) true
  simpa only [Function.comp_apply, decide_eq_true_eq] using h

end PS.ClockConcreteSafety
