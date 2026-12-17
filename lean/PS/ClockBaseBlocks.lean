import PS.ClockConcreteBase
import PS.HierarchyUniform

/-! A bottom block is accepted only when its finite star observation
witnesses all its links. No unrestricted reachability event is used to
decide acceptance. The observation is supported on the block's own
half-open clock windows, and sibling failures are independent. -/
open Set MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section
namespace PS.ClockBaseBlocks
open Recurrence Certificates CertificatesPaths ClockConcreteBase ConcreteBaseChoice
  Concrete ConcreteBridgePaths ClockSpace ClockCountSum InfinitePath

def hit (Z : ℕ) (t : ℝ) (δ : ℝ≥0) (v : Slot Z) (ω : Sample) : Prop :=
  ∃ k, mark (clock Z v.2) k ω ∈ Ioc (lower Z t δ v) (upper Z t δ v)

def bitRead (Z : ℕ) (t : ℝ) (δ : ℝ≥0) (v : Slot Z) (ω : Sample) : Bool :=
  bit (starEmpty v.2) (if hit Z t δ v ω then 1 else 0)

def sample (Z : ℕ) (t : ℝ) (δ : ℝ≥0) (ω : Sample) :
    Fin (L bottomLevel-1) → Star.Outcome Z :=
  fun k => starDecode (fun c => bitRead Z t δ (k,c) ω)

def accepted (Z : ℕ) (t : ℝ) (δ : ℝ≥0) (ω : Sample) : Bool :=
  decide (∀ k, Star.Good (sample Z t δ ω k))

def failed (Z : ℕ) (t : ℝ) (δ : ℝ≥0) : Set Sample :=
  {ω | accepted Z t δ ω = false}

theorem bit_agree (e : Bool) {n m : ℕ} (h : n = 0 ↔ m = 0) : bit e n = bit e m := by
  simp only [bit]
  rw [show decide (n = 0) = decide (m = 0) by simp only [h]]

theorem read_from_count (Z : ℕ) (t : ℝ) (δ : ℝ≥0) (v : Slot Z) (ω : Sample) (n : ℕ)
    (h : n = 0 ↔ ¬ hit Z t δ v ω) : bit (starEmpty v.2) n = bitRead Z t δ v ω := by
  unfold bitRead
  apply bit_agree
  by_cases he : hit Z t δ v ω <;> simp [he, h]

theorem bitRead_measurable (Z : ℕ) (t : ℝ) (δ : ℝ≥0) (v : Slot Z) :
    Measurable (bitRead Z t δ v) := by
  have h : MeasurableSet {ω | hit Z t δ v ω} := by
    rw [show {ω | hit Z t δ v ω} = ⋃ k, mark (clock Z v.2) k ⁻¹'
      Ioc (lower Z t δ v) (upper Z t δ v) by ext ω; simp [hit]]
    exact MeasurableSet.iUnion fun k => measurable_mark _ _ measurableSet_Ioc
  exact (measurable_of_countable (bit (starEmpty v.2))).comp
    ((measurable_const.ite h measurable_const) :
      Measurable (fun ω => if hit Z t δ v ω then (1:ℕ) else 0))

def decode {Z : ℕ} (x : Slot Z → Bool) : Fin (L bottomLevel-1) → Star.Outcome Z :=
  fun k => starDecode (fun c => x (k,c))

theorem sample_measurable (Z : ℕ) (t : ℝ) (δ : ℝ≥0) :
    Measurable (sample Z t δ) :=
  (measurable_of_countable decode).comp (measurable_pi_lambda _ (bitRead_measurable Z t δ))

theorem accepted_measurable (Z : ℕ) (t : ℝ) (δ : ℝ≥0) :
    Measurable (accepted Z t δ) :=
  (measurable_of_countable (fun x : Fin (L bottomLevel-1) → Star.Outcome Z =>
    decide (∀ k, Star.Good (x k)))).comp (sample_measurable Z t δ)

theorem failed_measurable (Z : ℕ) (t : ℝ) (δ : ℝ≥0) :
    MeasurableSet (failed Z t δ) :=
  accepted_measurable Z t δ (measurableSet_singleton false)

theorem sample_eq (Z : ℕ) (t : ℝ) (δ : ℝ≥0) (ω : Sample) (k : Fin (L bottomLevel-1)) :
    sample Z t δ ω k =
      starRead (InfiniteMeasurable.marks enumeration ω) 0 (starLeaf Z) (t+(k:ℕ)) δ := by
  let N (c : StarChannel Z) := if hit Z t δ (k,c) ω then (1:ℕ) else 0
  have hz (c : StarChannel Z) : N c = 0 ↔ ¬ hit Z t δ (k,c) ω := by
    by_cases h : hit Z t δ (k,c) ω <;> simp [N,h]
  apply star_read_count (N:=N)
  · exact (hz (.inl 0)).trans (no_recovery_iff ω 0 _ _)
  · exact (hz (.inl 1)).trans (no_recovery_iff ω 0 _ _)
  · intro i
    exact (hz (.inr (i,0))).trans (no_recovery_iff ω (starLeaf Z i) _ _)
  · intro i
    exact (not_congr (hz (.inr (i,1)))).trans
      (not_not.trans (has_arrow_iff ω 0 (starLeaf Z i) _ _))
  · intro i
    exact (not_congr (hz (.inr (i,2)))).trans
      (not_not.trans (has_arrow_iff ω (starLeaf Z i) 0 _ _))

theorem accepted_unit_sound {Z : ℕ} {t : ℝ} {δ : ℝ≥0} {ω : Sample}
    (hδ : (δ:ℝ) < 1/2) (h : accepted Z t δ ω = true) (k : Fin (L bottomLevel-1)) :
    Reach (augmented Z) (InfiniteMeasurable.marks enumeration ω) 0
      (t+(k:ℕ)) 0 (t+(k:ℕ)+1) 2 := by
  have hh : ∀ k, Star.Good (sample Z t δ ω k) := of_decide_eq_true h
  exact star_sound hδ (star_leaf_edge Z) (sample_eq Z t δ ω k ▸ hh k)

theorem slot_inside (Z : ℕ) (t : ℝ) {δ : ℝ≥0} (hδ : (δ:ℝ) < 1/2)
    (v : Slot Z) : Ioc (lower Z t δ v) (upper Z t δ v) ⊆ Ioc t (t+L bottomLevel) := by
  intro x hx
  have h := within_unit Z t hδ v
  have hi : ((v.1.val+1:ℕ):ℝ) ≤ L bottomLevel := by
    have hv := v.1.isLt
    exact_mod_cast (show v.1.val+1 ≤ L bottomLevel by omega)
  have h0 : (0:ℝ) ≤ v.1.val := Nat.cast_nonneg _
  exact ⟨by linarith [hx.1,h.1], by push_cast at hi; linarith [hx.2,h.2.2]⟩

theorem local_read (Z : ℕ) (t : ℝ) {δ : ℝ≥0} (hδ : (δ:ℝ) < 1/2)
    {ω ω' : Sample}
    (he : ∀ a x, x ∈ Ioc t (t+L bottomLevel) →
      ((∃ k, mark a k ω = x) ↔ (∃ k, mark a k ω' = x))) :
    sample Z t δ ω = sample Z t δ ω' := by
  have hhit (v : Slot Z) : hit Z t δ v ω ↔ hit Z t δ v ω' := by
    constructor
    · rintro ⟨k,hk⟩
      obtain ⟨l, hl⟩ := (he _ _ (slot_inside Z t hδ v hk)).mp ⟨k,rfl⟩
      exact ⟨l,by rw [hl]; exact hk⟩
    · rintro ⟨k,hk⟩
      obtain ⟨l, hl⟩ := (he _ _ (slot_inside Z t hδ v hk)).mpr ⟨k,rfl⟩
      exact ⟨l,by rw [hl]; exact hk⟩
  unfold sample bitRead
  simp_rw [hhit]

theorem witnessed_fiber (Z : ℕ) {t : ℝ} (ht : 0 ≤ t) {δ : ℝ≥0}
    (hδ : (δ:ℝ) < 1/2) (x : Fin (L bottomLevel-1) → Star.Outcome Z) :
    law positiveRate {ω | sample Z t δ ω = x} =
      ENNReal.ofReal (∏ k, Star.weight Scale.lam δ (x k)) := by
  let c : Slot Z → Clock := fun v => clock Z v.2
  let N := soundCount c (lower Z t δ) (upper Z t δ) (horizon t)
  have hd := same_clock_disjoint Z t hδ
  have hm := measurable_soundCount hd (horizon t)
  have hlow : ∀ v, 0 ≤ lower Z t δ v :=
    fun v => (add_nonneg ht (Nat.cast_nonneg _)).trans (within_unit Z t hδ v).1
  have hupper := upper_le_horizon Z t hδ
  have hi := independent_soundCounts hd positiveRate (horizon t) hlow hupper
  have hu (v : Slot Z) : Measure.map (N v) (law positiveRate) = poissonMeasure (starMean δ v.2) := by
    rw [soundCount_map hd positiveRate _ _ (hlow _) (within_unit Z t hδ v).2.1 (hupper _),
      mean_eq Z t δ v (within_unit Z t hδ v).2.1]
  have he := base_fiber δ N hm hi (fun v => poisson_empty (hm v) _ (hu v)) x
  have hep (ω : Sample) (k : Fin (L bottomLevel-1)) :
      starDecode (fun c => bit (starEmpty c) (N (k,c) ω)) = sample Z t δ ω k := by
    unfold sample
    congr 1
    funext d
    exact read_from_count Z t δ (k,d) ω _ (soundCount_zero c _ _ _ _ _)
  simpa only [hep] using he

theorem witnessed_budget (Z : ℕ) {t : ℝ} (ht : 0 ≤ t) {δ : ℝ≥0}
    (hδ : 0 < δ) (hδ' : (δ:ℝ) < 1/2) (hb : bottomWindowBudget δ Z) :
    law positiveRate (failed Z t δ) ≤ ENNReal.ofReal (budget bottomLevel) := by
  have h := bottom_certificate_bound hδ hb
    (cert := ⟨sample Z t δ, witnessed_fiber Z ht hδ', fun ω hω hg => by
      change decide (∀ k, Star.Good (sample Z t δ ω k)) = false at hω
      exact (of_decide_eq_false hω) hg⟩)
  have hed := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_toReal (measure_ne_top _ _)] at hed


theorem independent_sum_tuples {Ω A B : Type*} [MeasurableSpace Ω] [Fintype A] [Fintype B]
    {μ : Measure Ω} {X : A ⊕ B → Ω → ℕ} (hi : iIndepFun X μ)
    (hm : ∀ i, Measurable (X i)) :
    IndepFun (fun ω a => X (.inl a) ω) (fun ω b => X (.inr b) ω) μ := by
  let U : Finset (A ⊕ B) := Finset.univ.image Sum.inl
  let W : Finset (A ⊕ B) := Finset.univ.image Sum.inr
  have hU (a : A) : Sum.inl a ∈ U := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  have hW (b : B) : Sum.inr b ∈ W := Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
  have hd : Disjoint U W := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,he⟩ := Finset.mem_image.mp hy
    cases he
  exact (hi.indepFun_finset U W hd hm).comp
    (measurable_pi_lambda _ (fun a => measurable_pi_apply ⟨Sum.inl a, hU a⟩))
    (measurable_pi_lambda _ (fun b => measurable_pi_apply ⟨Sum.inr b, hW b⟩))

def pairClock (Z : ℕ) : Slot Z ⊕ Slot Z → Clock :=
  Sum.elim (fun v => clock Z v.2) (fun v => clock Z v.2)

def pairLower (Z : ℕ) (t u : ℝ) (δ : ℝ≥0) : Slot Z ⊕ Slot Z → ℝ :=
  Sum.elim (lower Z t δ) (lower Z u δ)

def pairUpper (Z : ℕ) (t u : ℝ) (δ : ℝ≥0) : Slot Z ⊕ Slot Z → ℝ :=
  Sum.elim (upper Z t δ) (upper Z u δ)

theorem pair_disjoint (Z : ℕ) {t u : ℝ} (htu : t+L bottomLevel ≤ u)
    {δ : ℝ≥0} (hδ : (δ:ℝ) < 1/2) :
    ∀ a b, a ≠ b → pairClock Z a = pairClock Z b →
      Disjoint (Ioc (pairLower Z t u δ a) (pairUpper Z t u δ a))
        (Ioc (pairLower Z t u δ b) (pairUpper Z t u δ b)) := by
  have hcross (v w : Slot Z) : Disjoint
      (Ioc (lower Z t δ v) (upper Z t δ v)) (Ioc (lower Z u δ w) (upper Z u δ w)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact (not_lt_of_ge (((slot_inside Z t hδ v hx).2).trans htu)) (slot_inside Z u hδ w hy).1
  rintro (a|a) (b|b) hne hc
  · exact same_clock_disjoint Z t hδ a b (fun he => hne (congrArg Sum.inl he)) hc
  · exact hcross a b
  · exact (hcross b a).symm
  · exact same_clock_disjoint Z u hδ a b (fun he => hne (congrArg Sum.inr he)) hc

def acceptCount {Z : ℕ} (x : Slot Z → ℕ) : Bool :=
  decide (∀ k, Star.Good (decode (fun v => bit (starEmpty v.2) (x v)) k))

theorem accept_count_eq (Z : ℕ) (t : ℝ) (δ : ℝ≥0) (ω : Sample) (x : Slot Z → ℕ)
    (h : ∀ v, x v = 0 ↔ ¬ hit Z t δ v ω) :
    acceptCount x = accepted Z t δ ω := by
  have he : (fun v => bit (starEmpty v.2) (x v)) = fun v => bitRead Z t δ v ω :=
    funext (fun v => read_from_count Z t δ v ω _ (h v))
  exact congrArg (fun y : Slot Z → Bool => decide (∀ k, Star.Good (decode y k))) he

theorem independent_accept (Z : ℕ) {t u : ℝ} (ht : 0 ≤ t) (htu : t+L bottomLevel ≤ u)
    {δ : ℝ≥0} (hδ : (δ:ℝ) < 1/2) :
    IndepFun (accepted Z t δ) (accepted Z u δ) (law positiveRate) := by
  let N := soundCount (pairClock Z) (pairLower Z t u δ) (pairUpper Z t u δ) (horizon u)
  have htu' : t ≤ u := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans htu
  have hd := pair_disjoint Z htu hδ
  have hlow (a : Slot Z ⊕ Slot Z) : 0 ≤ pairLower Z t u δ a := by
    rcases a with v|v
    · exact (add_nonneg ht (Nat.cast_nonneg _)).trans (within_unit Z t hδ v).1
    · exact (add_nonneg (ht.trans htu') (Nat.cast_nonneg _)).trans (within_unit Z u hδ v).1
  have hup (a : Slot Z ⊕ Slot Z) : pairUpper Z t u δ a ≤ horizon u := by
    rcases a with v|v
    · exact (upper_le_horizon Z t hδ v).trans
        (Nat.cast_le.mpr (Nat.ceil_mono (add_le_add_right htu' _)))
    · exact upper_le_horizon Z u hδ v
  have hi : iIndepFun N (law positiveRate) :=
    independent_soundCounts hd positiveRate (horizon u) hlow hup
  have hm : ∀ i, Measurable (N i) := measurable_soundCount hd (horizon u)
  have hI := (independent_sum_tuples hi hm).comp
    (measurable_of_countable (acceptCount (Z:=Z))) (measurable_of_countable (acceptCount (Z:=Z)))
  have htEq : (acceptCount ∘ fun (ω : Sample) (v : Slot Z) => N (Sum.inl v) ω) = accepted Z t δ := by
    funext ω
    exact accept_count_eq Z t δ ω _ (fun v => soundCount_zero (pairClock Z) (pairLower Z t u δ) (pairUpper Z t u δ) (horizon u) (Sum.inl v) ω)
  have huEq : (acceptCount ∘ fun (ω : Sample) (v : Slot Z) => N (Sum.inr v) ω) = accepted Z u δ := by
    funext ω
    exact accept_count_eq Z u δ ω _ (fun v => soundCount_zero (pairClock Z) (pairLower Z t u δ) (pairUpper Z t u δ) (horizon u) (Sum.inr v) ω)
  rwa [htEq, huEq] at hI

theorem independent_failed (Z : ℕ) {t u : ℝ} (ht : 0 ≤ t) (htu : t+L bottomLevel ≤ u)
    {δ : ℝ≥0} (hδ : (δ:ℝ) < 1/2) :
    law positiveRate (failed Z t δ ∩ failed Z u δ) =
      law positiveRate (failed Z t δ) * law positiveRate (failed Z u δ) :=
  (independent_accept Z ht htu hδ).measure_inter_preimage_eq_mul
    {false} {false} (measurableSet_singleton false) (measurableSet_singleton false)

def base (Z : ℕ) (δ : ℝ≥0) (r : ℕ) : Sample → Bool :=
  accepted Z ((r * L bottomLevel:ℕ):ℝ) δ

set_option maxHeartbeats 1000000 in
theorem aligned_independence (Z : ℕ) {δ : ℝ≥0} (hδ : (δ:ℝ) < 1/2)
    {r s : ℕ} (h : r ≠ s) :
    law positiveRate ({ω | base Z δ r ω = false} ∩ {ω | base Z δ s ω = false}) =
      law positiveRate {ω | base Z δ r ω = false} * law positiveRate {ω | base Z δ s ω = false} := by
  have hf (a b : ℕ) (hab : a < b) :
      law positiveRate ({ω | base Z δ a ω = false} ∩ {ω | base Z δ b ω = false}) =
        law positiveRate {ω | base Z δ a ω = false} * law positiveRate {ω | base Z δ b ω = false} := by
    have hsep : ((a * L bottomLevel:ℕ):ℝ) + L bottomLevel ≤ ((b * L bottomLevel:ℕ):ℝ) := by
      exact_mod_cast (show (a * L bottomLevel) + L bottomLevel ≤ b * L bottomLevel by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hab))
    exact independent_failed Z (Nat.cast_nonneg _) hsep hδ
  rcases lt_or_gt_of_ne h with hr|hs
  · exact hf r s hr
  · simpa only [Set.inter_comm, mul_comm] using hf s r hs


def hubRel (Z : ℕ) (ω : Sample) (a b : ℕ) : Prop :=
  ∃ k, Reach (augmented Z) (InfiniteMeasurable.marks enumeration ω) 0 a 0 b k

theorem hub_trans (Z : ℕ) (ω : Sample) : Transitive (hubRel Z ω) := by
  rintro a b c ⟨i,hi⟩ ⟨j,hj⟩
  exact ⟨j+i,reach_comp hi hj⟩

set_option maxHeartbeats 1000000 in
theorem base_chain (Z : ℕ) {δ : ℝ≥0} (hδ : (δ:ℝ) < 1/2)
    {ω : Sample} {r : ℕ} (h : base Z δ r ω = true) :
    Stitch.Chain (hubRel Z ω) (Hierarchy.interval bottomLevel r) := by
  let start := r * L bottomLevel
  intro x hx y hy hxy
  rw [Hierarchy.interval, Finset.mem_Ico] at hx hy
  have hEnd : (r+1) * L bottomLevel = start + L bottomLevel := by simp [start, Nat.add_mul]
  rw [hEnd] at hx hy
  have hp : ∀ z ≥ x, z < start + L bottomLevel → hubRel Z ω x z := by
    intro z hz
    induction z,hz using Nat.le_induction with
    | base =>
      intro _
      exact ⟨0, stay_now _ _ _ _⟩
    | succ z hz ih =>
      intro hzs
      have hstart : start ≤ z := hx.1.trans hz
      have hk : z-start < L bottomLevel-1 := by omega
      let k : Fin (L bottomLevel-1) := ⟨z-start,hk⟩
      have hcast : (start:ℝ) + (k.val:ℝ) = z := by
        exact_mod_cast (Nat.add_sub_of_le hstart)
      have hc : (z:ℝ) + 1 = ((z+1:ℕ):ℝ) := by push_cast; ring
      have ht : Reach (augmented Z) (InfiniteMeasurable.marks enumeration ω) 0
          ((start:ℝ)+(k:ℕ)) 0 ((start:ℝ)+(k:ℕ)+1) 2 :=
        accepted_unit_sound hδ (by exact h) k
      rw [hcast,hc] at ht
      exact hub_trans Z ω (ih (by omega)) ⟨2,ht⟩
  exact hp y hxy.le hy.2

theorem base_observable (Z : ℕ) (δ : ℝ≥0) (r : ℕ) :
    Hierarchy.Observable (base Z δ r) :=
  fun b => accepted_measurable Z _ δ (measurableSet_singleton b)

theorem base_budget (Z : ℕ) {δ : ℝ≥0} (hδ : 0 < δ) (hδ' : (δ:ℝ) < 1/2)
    (hb : bottomWindowBudget δ Z) (r : ℕ) :
    law positiveRate {ω | base Z δ r ω = false} ≤ ENNReal.ofReal (budget bottomLevel) :=
  witnessed_budget Z (Nat.cast_nonneg _) hδ hδ' hb

/-- The concrete base slot needed by the multiscale recursion: a fixed
star and δ for all aligned blocks and all sibling pairs. -/
theorem chosen_base :
    ∃ (δ : ℝ≥0) (Z : ℕ), 0 < δ ∧ (δ:ℝ) < 1/2 ∧ 0 < Z ∧
      (∀ r, law positiveRate {ω | base Z δ r ω = false} ≤ ENNReal.ofReal (budget bottomLevel)) ∧
      (∀ r s, r ≠ s →
        law positiveRate ({ω | base Z δ r ω = false} ∩ {ω | base Z δ s ω = false}) =
          law positiveRate {ω | base Z δ r ω = false} *
          law positiveRate {ω | base Z δ s ω = false}) ∧
      (∀ ω r, base Z δ r ω = true →
        Stitch.Chain (hubRel Z ω) (Hierarchy.interval bottomLevel r)) := by
  obtain ⟨δ,Z,hδ,hδ',hZ,hb⟩ := bottom_positive_star
  exact ⟨δ,Z,hδ,hδ',hZ,base_budget Z hδ hδ' hb,
    fun _ _ h => aligned_independence Z hδ' h, fun _ _ h => base_chain Z hδ' h⟩

end PS.ClockBaseBlocks
