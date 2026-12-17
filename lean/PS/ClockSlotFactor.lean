import PS.ClockMixedWindows
import PS.ClockActualReservoir
import PS.ClockConcreteLane

/-! Factor an actual lane gate and the subsequent ignition word before
constructing the adaptive table. The product identity is on the original
common clock space, including repeated recovery clocks within the lane. -/
namespace PS.ClockSlotFactor
open MeasureTheory ProbabilityTheory Set Finset
open ClockSpace ClockCountSum ClockMixedWindows ClockShiftedWord
open scoped ENNReal NNReal Classical
noncomputable section

variable {C I : Type} [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]

theorem count_gate_word_factor (r : ℝ≥0) (c : C → Clock) (a b : C → ℝ)
    (labels : I → Clock) (s t : ℝ) (N : ℕ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, b k ≤ N)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ N) (hinj : Function.Injective labels)
    (hdc : ∀ k l, k ≠ l → c k = c l → Disjoint (Ioc (a k) (b k)) (Ioc (a l) (b l)))
    (hdm : ∀ k i, c k = labels i → Disjoint (Ioc (a k) (b k)) (Ioc s t))
    (A : C → Set ℕ) (B : Set (List I)) :
    law r ({ω | ∀ i, soundCount c a b N i ω ∈ A i} ∩
      {ω | (windowWord labels s t ω).map Prod.snd ∈ B}) =
    law r {ω | ∀ i, soundCount c a b N i ω ∈ A i} *
      law r {ω | (windowWord labels s t ω).map Prod.snd ∈ B} := by
  letI : MeasurableSpace (ℕ ⊕ List I) := ⊤
  let D : C ⊕ Unit → Set (ℕ ⊕ List I) :=
    Sum.elim (fun i => Sum.inl '' A i) (fun _ => Sum.inr '' B)
  let X := mixedWords c a b (fun _ : Unit => labels) (fun _ => s) (fun _ => t) N
  have hi : iIndepFun X (law r) :=
    independent_mixedWords r c a b (fun _ : Unit => labels) (fun _ => s) (fun _ => t) N
      ha hb (fun _ => hs) (fun _ => hst) (fun _ => ht) (fun _ => hinj) hdc
      (fun k _ i => hdm k i) (fun w v h => (h (Subsingleton.elim w v)).elim)
  have hu := hi.measure_inter_preimage_eq_mul (Finset.univ : Finset (C ⊕ Unit))
    (sets := D) (fun _ _ => (show MeasurableSet (D _) from trivial))
  have hcount (i : C) :
      X (.inl i) ⁻¹' D (.inl i) = {ω | soundCount c a b N i ω ∈ A i} := by
    ext ω
    simp [X,D,mixedWords]
    have hd : (Classical.decEq C : DecidableEq C) = (inferInstance : DecidableEq C) := Subsingleton.elim _ _
    change (@soundCount C _ (Classical.decEq C) c a b N i ω ∈ A i) ↔
      (@soundCount C _ inferInstance c a b N i ω ∈ A i)
    rw [hd]
  have hword (z : Unit) :
      X (.inr z) ⁻¹' D (.inr z) = {ω | (windowWord labels s t ω).map Prod.snd ∈ B} := by
    ext ω; simp [X,D,mixedWords] <;> rfl
  have he : (⋂ z ∈ (Finset.univ : Finset (C ⊕ Unit)), X z ⁻¹' D z) =
      {ω | ∀ i, soundCount c a b N i ω ∈ A i} ∩
      {ω | (windowWord labels s t ω).map Prod.snd ∈ B} := by
    ext ω
    simp only [Set.mem_iInter,Finset.mem_univ,forall_const,Set.mem_inter_iff,Set.mem_setOf_eq]
    constructor
    · intro h
      refine ⟨?_,?_⟩
      · intro i
        have hi := h (.inl i)
        rw [hcount i] at hi
        exact hi
      · have hj := h (.inr ())
        rw [hword ()] at hj
        exact hj
    · rintro ⟨hl,hr⟩ (i|z)
      · exact (hcount i).symm ▸ hl i
      · exact (hword z).symm ▸ hr
  rw [he,Fintype.prod_sum_type] at hu
  simp_rw [hcount,hword] at hu
  have hc' := (independent_soundCounts hdc r N ha hb).measure_inter_preimage_eq_mul
    (Finset.univ : Finset C) (sets := A) (fun _ _ => MeasurableSet.of_discrete)
  have he' : (⋂ i ∈ (Finset.univ : Finset C), soundCount c a b N i ⁻¹' A i) =
      {ω | ∀ i, soundCount c a b N i ω ∈ A i} := by ext ω; simp
  rw [he'] at hc'
  rw [hc']
  simpa only [Fintype.prod_unique] using hu

open ClockConcreteLane ClockActualReservoir HarrisWindow

theorem soundCount_bit_horizon (c : C → Clock) (a b : C → ℝ) (N M : ℕ)
    (i : C) (ω : Sample) (flag : Bool) :
    Certificates.bit flag (soundCount c a b N i ω) =
      Certificates.bit flag (soundCount c a b M i ω) := by
  have h : soundCount c a b N i ω = 0 ↔ soundCount c a b M i ω = 0 :=
    (soundCount_zero c a b N i ω).trans (soundCount_zero c a b M i ω).symm
  unfold Certificates.bit
  have hh : decide (soundCount c a b N i ω = 0) = decide (soundCount c a b M i ω = 0) := by
    by_cases hN : soundCount c a b N i ω = 0
    · simp [hN,h.mp hN]
    · have hM : ¬soundCount c a b M i ω = 0 := fun hM => hN (h.mpr hM)
      rw [decide_eq_false hN, decide_eq_false hM]
  rw [hh]

/-- An actual fixed forward trial uses the lane gate and the subsequent
reservoir map from the same realization. Their tested events factor. -/
theorem forward_gate_map_factor {V : Type} [Fintype V] [DecidableEq V]
    (Z : ℕ) {j : ℕ} (hj : ExpanderThreshold.start ≤ j) {a : ℝ} (ha : 0 ≤ a)
    (w : ℝ≥0) (hwidth : (w:ℝ) = Count.width j)
    (G : SimpleGraph V) (e : V ↪ ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t)
    (hafter : ∀ v : Chan j, upper j a w v ≤ s)
    (hc : 0 < Jump.capacity V (Certificates.positiveRate:ℝ)) (S K : Finset V) :
    law Certificates.positiveRate (gate Z j a w ∩ {ω | actualMap G e s t ω S = K}) =
      ENNReal.ofReal (Trials.lane (Count.shortcut j) (Count.level j)) *
      ENNReal.ofReal (Middle.window G Certificates.positiveRate (capacityNN e Certificates.positiveRate)
        ⟨t-s,sub_nonneg.mpr hst.le⟩ (Dual.point K) S) := by
  obtain ⟨N,hN⟩ := exists_nat_ge t
  let A (v : Chan j) : Set ℕ := {n | Certificates.bit (Certificates.laneEmpty v) n = true}
  let B : Set (List (Label V)) := {v | applyWord G v S = K}
  have hgate : gate Z j a w =
    {ω | ∀ i, soundCount (clock Z j) (lower j a w) (upper j a w) N i ω ∈ A i} := by
    ext ω
    simp only [gate, counts, A, Set.mem_setOf_eq]
    simp_rw [soundCount_bit_horizon _ _ _ (horizon j a w) N _ ω]
  have hmap : {ω | actualMap G e s t ω S = K} =
    {ω | (windowWord (clockLabels e) s t ω).map Prod.snd ∈ B} := rfl
  have h := count_gate_word_factor Certificates.positiveRate (clock Z j) (lower j a w)
    (upper j a w) (clockLabels e) s t N (lower_nonneg j ha w)
    (fun v => (hafter v).trans (hst.le.trans hN)) hs hst hN
    (clockLabels_injective e) (same_clock_disjoint Z hj a w)
    (fun _ _ _ => separated (hafter _)) A B
  rw [← hgate, ← hmap, gate_mass Z hj ha w hwidth,
    actual_evaluated_mass G e Certificates.positiveRate hc hs hst] at h
  exact h

end
end PS.ClockSlotFactor
