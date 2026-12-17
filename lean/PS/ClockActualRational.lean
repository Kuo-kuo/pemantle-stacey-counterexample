import PS.ClockRationalLabels
import PS.ClockActualWord
import PS.ClockWordLaw

/-! From chronological word atoms to the finite-horizon escape probability.
The main bridge states exactly which word-law input is used; the event is
the true timed Harris exit on the common sample space. -/
namespace PS.ClockActualRational
open Set Finset MeasureTheory ProbabilityTheory
open ClockSpace ClockRationalLabels HarrisWordPath InfinitePath
open scoped NNReal ENNReal Classical
noncomputable section

variable {n m : ℕ}

def ranOutside (G : Graph) {k : ℕ} (w : PhysicalWord n m k) : Prop :=
  ∃ z, n ≤ z ∧ z ∈ runPhysical G {0} w

def timedAtom (word : Sample → List (Physical n m)) {k : ℕ} (w : PhysicalWord n m k) :
    Set Sample := {ω | word ω = List.ofFn w}

def exitAtom (G : Graph) (word : Sample → List (Physical n m)) (p : Σ k, PhysicalWord n m k) :
    Set Sample :=
  if ranOutside G p.2 then timedAtom word p.2 else ∅

theorem physicalList_injective :
    Function.Injective (fun p : Σ k, PhysicalWord n m k => List.ofFn p.2) := by
  intro p q h
  obtain ⟨k,w⟩ := p
  obtain ⟨l,v⟩ := q
  have hlen : k = l := by simpa using congrArg List.length h
  subst l
  exact congrArg (Sigma.mk k) (List.ofFn_injective h)

theorem exitAtom_disjoint (G : Graph) (word : Sample → List (Physical n m)) :
    Pairwise (fun i j => Disjoint (exitAtom G word i) (exitAtom G word j)) := by
  intro ⟨i,u⟩ ⟨j,v⟩ hij
  by_cases hi : ranOutside G u <;> by_cases hj : ranOutside G v
  · simp only [exitAtom, if_pos hi, if_pos hj]
    apply Set.disjoint_left.mpr
    intro ω h₁ h₂
    exact hij (physicalList_injective (h₁.symm.trans h₂))
  all_goals simp [exitAtom, *]

/-- Pathwise identification using a finite strictly chronological schedule
of all cropped labels, independently of its distribution. -/
theorem exit_iff_union (G : Graph) (M : Marks) (ω : Sample)
    (stamps : List (ℝ × Physical n m)) (word : Sample → List (Physical n m))
    (hword : word ω = stamps.map Prod.snd) {t : ℝ} (ht : 0 ≤ t)
    (hcover : ∀ x < n, ∀ y, G.Adj x y → y < m)
    (hs : exactWord (crop M n m) 0 t (stamps.map fun p => (p.1,label p.2))) :
    exitsBy G M {0} n t ↔ ω ∈ ⋃ p : Σ k, PhysicalWord n m k, exitAtom G word p := by
  let w := List.get (word ω)
  have hw : List.ofFn w = word ω := List.ofFn_get _
  have hm : (stamps.map (fun p => (p.1,label p.2))).map Prod.snd =
      List.ofFn (fun i => label (w i)) := by
    rw [← Function.comp_def, ← List.map_ofFn, hw, hword]
    simp only [List.map_map]
    rfl
  rw [physical_escape_iff G M w _ ht hcover hs hm]
  constructor
  · intro h
    exact mem_iUnion.mpr ⟨⟨_,w⟩, by simpa only [exitAtom, if_pos (show ranOutside G w from h)] using (show ω ∈ timedAtom word w from hw.symm)⟩
  · intro h
    obtain ⟨⟨l,v⟩,hv⟩ := mem_iUnion.mp h
    have he : ranOutside G v ∧ word ω = List.ofFn v := by
      by_cases hh : ranOutside G v
      · exact ⟨hh, by simpa [exitAtom,hh,timedAtom] using hv⟩
      · simp [exitAtom,hh] at hv
    have he' : (⟨(word ω).length,w⟩ : Σ k, PhysicalWord n m k) = ⟨l,v⟩ :=
      physicalList_injective (hw.trans he.2)
    cases he'
    exact he.1

/-- Sum the exact countable word-atom masses. No measurability of the
real-valued schedule as a list is assumed: null measurability of each word
fiber suffices. -/
theorem union_atom_mass (G : Graph) (word : Sample → List (Physical n m))
    (hn : 0 < n) (a b : ℕ) (t : ℝ≥0)
    (hnull : ∀ k (w : PhysicalWord n m k),
      NullMeasurableSet (timedAtom word w) (law ((a:ℝ≥0)/(b+1))))
    (hatom : ∀ k (w : PhysicalWord n m k), law ((a:ℝ≥0)/(b+1)) (timedAtom word w) =
      ENNReal.ofReal (poissonPMFReal (Clock.total n m a b * t) k *
        ∏ i : Fin k, prob a b (w i))) :
    law ((a:ℝ≥0)/(b+1)) (⋃ p : Σ k, PhysicalWord n m k, exitAtom G word p) =
      ENNReal.ofReal (Clock.escapeTime G n m a b t) := by
  let r : ℝ≥0 := (a:ℝ≥0)/(b+1)
  have hm (p : Σ k, PhysicalWord n m k) : NullMeasurableSet (exitAtom G word p) (law r) := by
    rcases p with ⟨k,w⟩
    by_cases hh : ranOutside G w
    · simpa [exitAtom,hh,r] using hnull k w
    · simp [exitAtom,hh]
  rw [measure_iUnion₀ (fun _ _ h => (exitAtom_disjoint G word h).aedisjoint) hm,
    ENNReal.tsum_sigma']
  have hblock (k : ℕ) :
      ∑' w : PhysicalWord n m k, law r (exitAtom G word ⟨k,w⟩) =
        ENNReal.ofReal (poissonPMFReal (Clock.total n m a b * t) k *
          weightedEscape G n m a b k) := by
    rw [tsum_fintype, weightedEscape, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg (fun v _ =>
        mul_nonneg poissonPMFReal_nonneg (mul_nonneg
          (by unfold Barrier.bit; split <;> norm_num)
          (prod_nonneg fun i _ => by unfold prob; positivity)))]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : ranOutside G w
    · have he : ∃ z, n ≤ z ∧ z ∈ runPhysical G {0} w := hw
      simpa [exitAtom,hw,r,Barrier.bit,he] using hatom k w
    · have he : ¬∃ z, n ≤ z ∧ z ∈ runPhysical G {0} w := hw
      simp [exitAtom,hw,Barrier.bit,he]
  simp_rw [hblock]
  rw [escapeTime_weighted G hn, PS.Clock.mix]
  have hb (k : ℕ) : 0 ≤ weightedEscape G n m a b k ∧ weightedEscape G n m a b k ≤ 1 := by
    rw [← ratio_weighted G hn]
    exact Clock.ratio_bounds hn G m a b k
  exact (ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg poissonPMFReal_nonneg (hb k).1)
    (Clock.mix_summable _ hb)).symm

/-- Finite-horizon true Harris escape equals the uniformized word mixture
provided the exact cropped chronological word atoms have been established. -/
theorem escape_mass_of_atoms (G : Graph) (hn : 0 < n) (a b : ℕ) (t : ℝ≥0)
    (word : Sample → List (Physical n m))
    (hcover : ∀ x < n, ∀ y, G.Adj x y → y < m)
    (hschedule : ∀ᵐ ω ∂law ((a:ℝ≥0)/(b+1)), ∃ stamps : List (ℝ × Physical n m),
      word ω = stamps.map Prod.snd ∧
      exactWord (crop (InfiniteMeasurable.marks enumeration ω) n m) 0 (t:ℝ)
        (stamps.map fun p => (p.1,label p.2)))
    (hnull : ∀ k (w : PhysicalWord n m k),
      NullMeasurableSet (timedAtom word w) (law ((a:ℝ≥0)/(b+1))))
    (hatom : ∀ k (w : PhysicalWord n m k), law ((a:ℝ≥0)/(b+1)) (timedAtom word w) =
      ENNReal.ofReal (poissonPMFReal (Clock.total n m a b * t) k *
        ∏ i : Fin k, prob a b (w i))) :
    law ((a:ℝ≥0)/(b+1)) {ω | exitsBy G (InfiniteMeasurable.marks enumeration ω) {0} n (t:ℝ)} =
      ENNReal.ofReal (Clock.escapeTime G n m a b t) := by
  have he : {ω | exitsBy G (InfiniteMeasurable.marks enumeration ω) {0} n (t:ℝ)} =ᵐ[
      law ((a:ℝ≥0)/(b+1))] ⋃ p : Σ k, PhysicalWord n m k, exitAtom G word p := by
    filter_upwards [hschedule] with ω h
    obtain ⟨stamps,hw,hs⟩ := h
    exact propext (exit_iff_union G _ ω stamps word hw (NNReal.coe_nonneg _) hcover hs)
  rw [measure_congr he, union_atom_mass G word hn a b t hnull hatom]


section Actual
open ClockChronologicalLaw ClockGridDecode ClockDyadicCounts ClockWordApprox ClockGridLaw
open ClockGridLimit ClockSimpleBins Filter

theorem label_injective {n m : ℕ} : Function.Injective (@label n m) := by
  rintro ⟨x, ⟨⟩ | y⟩ ⟨z, ⟨⟩ | w⟩ h
  · exact Prod.ext (Fin.ext (Sum.inl.inj h)) rfl
  · cases h
  · cases h
  · have hh := Sum.inr.inj h
    exact Prod.ext (Fin.ext (congrArg Prod.fst hh)) (congrArg Sum.inr (Fin.ext (congrArg Prod.snd hh)))

def fromBox {n m : ℕ} : ClockActualWord.BoxLabel n m → Physical n m
  | .inl x => (x,.inl ())
  | .inr (x,y) => (x,.inr y)

theorem label_fromBox {n m : ℕ} (i : ClockActualWord.BoxLabel n m) :
    label (fromBox i) = ClockActualWord.boxLabel i := by
  rcases i with _ | ⟨_,_⟩ <;> rfl

theorem cropped_of_schedule {ω : Sample} {t : ℝ} {stamps : List (ℝ × Physical n m)}
    (hs : IsSchedule (@label n m) t ω stamps) :
    exactWord (crop (InfiniteMeasurable.marks enumeration ω) n m) 0 t
      (stamps.map fun p => (p.1,label p.2)) := by
  refine ⟨List.pairwise_map.mpr hs.1, ?_, ?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact hs.2.1 q hq
  · intro x e hx hxt
    rw [ClockActualWord.occurs_crop_iff]
    constructor
    · rintro ⟨i,rfl,h⟩
      have hi := (hs.2.2 x (fromBox i) ⟨hx,hxt⟩).mpr (by simpa [label_fromBox] using h)
      exact List.mem_map.mpr ⟨(x,fromBox i),hi,by simp [label_fromBox]⟩
    · intro h
      obtain ⟨⟨v,i⟩, hvi, he⟩ := List.mem_map.mp h
      have hh := congrArg Prod.fst he
      change v = x at hh
      subst v
      have hl : label i = e := congrArg Prod.snd he
      have hmark := (hs.2.2 x i ⟨hx,hxt⟩).mp hvi
      rcases i with ⟨z,⟨⟩ | y⟩
      · exact ⟨.inl z,hl,hmark⟩
      · exact ⟨.inr (z,y),hl,hmark⟩

/-- On the actual shared Harris space, a positive-horizon finite box exit
has exactly the rational uniformization probability. -/
theorem actual_escape_mass (G : Graph) (hn : 0 < n) (a b : ℕ) (t : ℝ≥0)
    (ht : 0 < t) (hcover : ∀ x < n, ∀ y, G.Adj x y → y < m) :
    law ((a:ℝ≥0)/(b+1)) {ω | exitsBy G (InfiniteMeasurable.marks enumeration ω) {0} n (t:ℝ)} =
      ENNReal.ofReal (Clock.escapeTime G n m a b t) := by
  let r : ℝ≥0 := (a:ℝ≥0)/(b+1)
  let labels := @label n m
  let W := timedWord labels (t:ℝ)
  let word := fun ω => (W ω).map Prod.snd
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hi : Function.Injective labels := label_injective
  have htot : total (fun i => ClockSpace.rate r (labels i)) = Clock.total n m a b := by
    simp only [total, labels, r, rate_agrees, rate_sum]
  have hp : 0 < total (fun i => ClockSpace.rate r (labels i)) :=
    htot ▸ Clock.total_pos hn m a b
  have hW := ae_timedWord r labels hi (t:ℝ)
  refine escape_mass_of_atoms G hn a b t word hcover ?_ ?_ ?_
  · exact hW.mono fun ω hw => ⟨W ω,rfl,cropped_of_schedule hw⟩
  · exact fun k w => ClockWordLaw.nullMeasurable_wordFiber r labels hi _ ht' (List.ofFn w)
  · intro k w
    have hf := ClockWordLaw.exact_chronological_word r labels hi t ht' hp w
    change law r {ω | (W ω).map Prod.snd = List.ofFn w} = _
    rw [hf, htot]
    have hw (j : Fin k) : labelWeight (fun i => ClockSpace.rate r (labels i)) (w j) =
        ENNReal.ofReal (prob a b (w j)) := by
      rw [labelWeight, htot, prob]
      have ha := rate_agrees a b (w j)
      rw [ha]
    simp_rw [hw]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => by unfold prob; positivity)]
    exact (ENNReal.ofReal_mul poissonPMFReal_nonneg).symm


theorem zero_escapeTime (G : Graph) (hn : 0 < n) (m a b : ℕ) :
    PS.Clock.escapeTime G n m a b 0 = 0 := by
  unfold PS.Clock.escapeTime PS.Clock.mix
  rw [mul_zero]
  have hz : PS.Clock.ratio G n m a b 0 = 0 := by
    unfold PS.Clock.ratio
    have he (w : Word n m a b 0) : ¬ Esc G w := by
      rintro ⟨z, hz, hz'⟩
      have hz0 : z = 0 := hz'
      exact (Nat.not_le_of_lt hn) (hz0 ▸ hz)
    simp [Barrier.bit, he]
  have hf (k : ℕ) : poissonPMFReal 0 k * PS.Clock.ratio G n m a b k = 0 := by
    cases k with
    | zero => rw [hz, mul_zero]
    | succ k => simp [poissonPMFReal]
  simp_rw [hf]
  exact tsum_zero

/-- Actual finite-horizon rational escape; also valid at time zero. -/
theorem actual_escape_mass_all (G : Graph) (hn : 0 < n) (a b : ℕ) (t : ℝ≥0)
    (hcover : ∀ x < n, ∀ y, G.Adj x y → y < m) :
    law ((a:ℝ≥0)/(b+1)) {ω | exitsBy G (InfiniteMeasurable.marks enumeration ω) {0} n (t:ℝ)} =
      ENNReal.ofReal (PS.Clock.escapeTime G n m a b t) := by
  rcases eq_or_lt_of_le (zero_le t) with ht | ht
  · subst t
    rw [zero_escapeTime G hn]
    have he : {ω | exitsBy G (InfiniteMeasurable.marks enumeration ω) {0} n ((0:ℝ≥0):ℝ)} = ∅ := by
      apply Set.eq_empty_of_forall_not_mem
      rintro ω ⟨s, hs, ht, z, hz, hnz⟩
      norm_cast at ht
      obtain rfl : s = 0 := le_antisymm ht hs
      rw [state_zero] at hz
      have hz0 : z = 0 := hz
      exact (Nat.not_le_of_lt hn) (hz0 ▸ hnz)
    rw [he, measure_empty, ENNReal.ofReal_zero]
  · exact actual_escape_mass G hn a b t ht hcover


/-- Word-atom sum for all nonnegative rates, not just the rational clocks.
Its individual summands are explicit continuous expressions at any rate
where the total intensity is positive (which holds when n > 0). -/
theorem real_rate_escape_sum (G : Graph) (hn : 0 < n) (r t : ℝ≥0)
    (ht : 0 < t) (hcover : ∀ x < n, ∀ y, G.Adj x y → y < m) :
    law r {ω | exitsBy G (InfiniteMeasurable.marks enumeration ω) {0} n (t:ℝ)} =
      ∑' p : Σ k, PhysicalWord n m k, if ranOutside G p.2 then
        poissonPMF ((total (fun i : Physical n m => ClockSpace.rate r (label i)))*t) p.1 *
          ∏ j, labelWeight (fun i : Physical n m => ClockSpace.rate r (label i)) (p.2 j)
        else 0 := by
  let labels := @label n m
  let W := timedWord labels (t:ℝ)
  let word := fun ω => (W ω).map Prod.snd
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hi : Function.Injective labels := label_injective
  have hp : 0 < total (fun i => ClockSpace.rate r (labels i)) := by
    let i : Physical n m := (⟨0,hn⟩,.inl ())
    have hs : ClockSpace.rate r (labels i) ≤ total (fun i => ClockSpace.rate r (labels i)) :=
      Finset.single_le_sum (f := fun i => ClockSpace.rate r (labels i)) (fun _ _ => zero_le _)
        (Finset.mem_univ i)
    exact (show (0:ℝ≥0) < ClockSpace.rate r (labels i) from zero_lt_one).trans_le hs
  have he : {ω | exitsBy G (InfiniteMeasurable.marks enumeration ω) {0} n (t:ℝ)} =ᵐ[
      law r] ⋃ p : Σ k, PhysicalWord n m k, exitAtom G word p := by
    filter_upwards [ae_timedWord r labels hi (t:ℝ)] with ω hw
    exact propext (exit_iff_union G _ ω (W ω) word rfl
      (NNReal.coe_nonneg _) hcover (cropped_of_schedule hw))
  have hnull (p : Σ k, PhysicalWord n m k) : NullMeasurableSet (exitAtom G word p) (law r) := by
    rcases p with ⟨k,w⟩
    by_cases hw : ranOutside G w
    · simpa only [exitAtom, if_pos hw] using
        ClockWordLaw.nullMeasurable_wordFiber r labels hi _ ht' (List.ofFn w)
    · simp [exitAtom,hw]
  rw [measure_congr he, measure_iUnion₀ (fun _ _ h => (exitAtom_disjoint G word h).aedisjoint) hnull]
  apply tsum_congr
  rintro ⟨k,w⟩
  by_cases hw : ranOutside G w
  · simpa only [exitAtom, if_pos hw] using
      ClockWordLaw.exact_chronological_word r labels hi t ht' hp w
  · simp [exitAtom, hw]

end Actual
end
end PS.ClockActualRational
