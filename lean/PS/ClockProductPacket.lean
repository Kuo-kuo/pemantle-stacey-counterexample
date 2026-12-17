import PS.ClockWindowIndependence
import PS.ClockWordObservers
import PS.ClockPacketRead
import PS.ClockAdaptiveAdapter

/-! Finite clock-local packets at dyadic resolution. Each physical clock
uses its own coordinate in each elementary nonempty time cell. Ordered
words may be decoded using only the selected clocks; this decoding
stabilizes almost surely as the common refinement is increased. -/
namespace PS.ClockProductPacket
open Set Filter Finset MeasureTheory ProbabilityTheory
open ClockSpace ClockShiftedWord ClockGridLaw ClockWordApprox
open scoped Classical NNReal ENNReal
noncomputable section

variable {W A : Type} [Fintype W] [Fintype A] [DecidableEq A]

abbrev Packet (n : ℕ) := Fin (2^n) → Bool
def normalized (b : Bool) : ℕ := if b then 1 else 0

def lower (s t : W → ℝ) (n : ℕ) (w : W) (k : Fin (2^n)) := leftShift (s w) (t w) k
def upper (s t : W → ℝ) (n : ℕ) (w : W) (k : Fin (2^n)) := rightShift (s w) (t w) k

def physical (labels : A → Clock) (s t : W → ℝ) (n N : ℕ)
    (p : W × A) (ω : Sample) : Packet n :=
  fun k => decide (0 < gridRead (fun _ : Unit => labels p.2)
    (lower s t n p.1) (upper s t n p.1) N ω k ())

omit [Fintype W] [Fintype A] [DecidableEq A] in
theorem packet_disjoint {labels : A → Clock} (hinj : Function.Injective labels)
    {s t : W → ℝ} (hst : ∀ w, s w < t w)
    (hd : ∀ w v, w ≠ v → Disjoint (Ioc (s w) (t w)) (Ioc (s v) (t v)))
    (n : ℕ)
    (p q : (W × A) × (Fin (2^n) × Unit)) (hpq : p ≠ q)
    (he : labels p.1.2 = labels q.1.2) :
    Disjoint (Ioc (lower s t n p.1.1 p.2.1) (upper s t n p.1.1 p.2.1))
      (Ioc (lower s t n q.1.1 q.2.1) (upper s t n q.1.1 q.2.1)) := by
  rcases p with ⟨⟨w,a⟩,k,⟨⟩⟩
  rcases q with ⟨⟨v,b⟩,l,⟨⟩⟩
  by_cases hw : w = v
  · subst v
    obtain rfl := hinj he
    exact shifted_disjoint (hst w) (fun h => hpq (by cases h; rfl))
  · apply (hd w v hw).mono <;> intro x hx
    · exact ⟨(leftShift_ge _ _ _ (hst w).le).trans_lt hx.1,
        hx.2.trans (rightShift_le _ _ _ (hst w).le)⟩
    · exact ⟨(leftShift_ge _ _ _ (hst v).le).trans_lt hx.1,
        hx.2.trans (rightShift_le _ _ _ (hst v).le)⟩

omit [DecidableEq A] in
theorem physical_independent {labels : A → Clock} (hinj : Function.Injective labels)
    {s t : W → ℝ} (hs : ∀ w, 0 ≤ s w) (hst : ∀ w, s w < t w)
    (hd : ∀ w v, w ≠ v → Disjoint (Ioc (s w) (t w)) (Ioc (s v) (t v)))
    (n N : ℕ) (hN : ∀ w, t w ≤ N) [MeasurableSpace (Packet n)] :
    iIndepFun (physical labels s t n N) (law r) := by
  let c (p : W × A) (_ : Unit) := labels p.2
  have h := ClockGridWindows.independent_gridRead r c
    (fun p => lower s t n p.1) (fun p => upper s t n p.1) N
    (packet_disjoint hinj hst hd n)
    (fun p k => (hs p.1).trans (leftShift_ge _ _ _ (hst p.1).le))
    (fun p k => (rightShift_le _ _ _ (hst p.1).le).trans (hN p.1))
  exact h.comp (fun _ (x : Fin (2^n) → Unit → ℕ) k => decide (0 < x k ()))
    (fun _ => measurable_of_countable _)

variable {J : Type} [Fintype J] [DecidableEq J]

def chosenWord {n : ℕ} (e : J ↪ A) (w : W) (x : W × A → Packet n) : List J :=
  readCounts (fun k a => normalized (x (w,e a) k))

omit [Fintype W] [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] in
theorem chosenWord_reads {n : ℕ} (e : J ↪ A) (w : W) :
    Fresh.Reads {p : W × A | p.1 = w ∧ p.2 ∈ Set.range e} (chosenWord (n := n) e w) := by
  intro x y h
  unfold chosenWord
  congr 1
  funext k a
  rw [h (w,e a) ⟨rfl,⟨a,rfl⟩⟩]

omit [Fintype J] [DecidableEq J] in
theorem readCounts_normalized {K : Type} [LinearOrder K] (c : K → J → ℕ) :
    readCounts (fun k a => normalized (decide (0 < c k a))) = readCounts c := by
  have he (k : K) (a : J) : 0 < normalized (decide (0 < c k a)) ↔ 0 < c k a := by
    by_cases h : 0 < c k a <;> simp [normalized,h]
  have hv (l : List (K × J)) :
      gridValid (fun k a => normalized (decide (0 < c k a))) l ↔ gridValid c l := by
    simp only [gridValid, he]
  by_cases h : ∃ l, gridValid c l
  · obtain ⟨l,hl⟩ := h
    rw [readCounts_exact ((hv l).mpr hl), readCounts_exact hl]
  · unfold readCounts
    rw [dif_neg h, dif_neg (fun ⟨l,hl⟩ => h ⟨l,(hv l).mp hl⟩)]


omit [Fintype W] [Fintype A] [DecidableEq A] in
theorem physical_chosenWord_stabilizes (r : ℝ≥0) {labels : A → Clock}
    (hinj : Function.Injective labels) {s t : W → ℝ} (hs : ∀ w, 0 ≤ s w)
    (hst : ∀ w, s w < t w) (N : ℕ) (hN : ∀ w, t w ≤ N)
    (e : J ↪ A) (w : W) :
    ∀ᵐ ω ∂law r, ∀ᶠ n : ℕ in atTop,
      chosenWord e w (fun p => physical labels s t n N p ω) =
        (windowWord (labels ∘ e) (s w) (t w) ω).map Prod.snd := by
  let c := labels ∘ e
  have hi : Function.Injective c := hinj.comp e.injective
  have hc (n : ℕ) (ω : Sample) (j : J) (k : Fin (2^n)) :
      (0 < gridRead (fun _ : Unit => c j) (lower s t n w) (upper s t n w) N ω k ()) ↔
        (0 < gridRead c (lower s t n w) (upper s t n w) N ω k j) := by
    rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero]
    unfold gridRead
    exact (not_congr ((@ClockCountSum.soundCount_zero _ _ (@instDecidableEqProd (Fin (2^n)) Unit (Classical.decEq _) (Classical.decEq _))) (fun _ : Fin (2^n) × Unit => c j)
      (lower s t n w ∘ Prod.fst) (upper s t n w ∘ Prod.fst) N (k,()) ω)).trans
      (not_congr ((@ClockCountSum.soundCount_zero _ _ (@instDecidableEqProd (Fin (2^n)) J (Classical.decEq _) (Classical.decEq _))) (fun p : Fin (2^n) × J => c p.2)
      (lower s t n w ∘ Prod.fst) (upper s t n w ∘ Prod.fst) N (k,j) ω)).symm
  have hd := ae_all_iff.2 (fun n : ℕ =>
    grid_card_shifted r c hi (hs w) (hst w) N (hN w) (2^n))
  filter_upwards [hd,ae_windowWord r c hi (hs w) (t := t w)] with ω hg hw
  let v := windowWord c (s w) (t w) ω
  filter_upwards [dyadic_horizon_read (t w-s w) (sub_pos.mpr (hst w))
    (relativeWord (s w) v) (relative_sorted (s w) v hw.1)
    (relative_in_window v hw.2.1)] with n hn
  unfold chosenWord physical
  change readCounts (fun k j => normalized (decide
    (0 < gridRead (fun _ : Unit => c j) (lower s t n w) (upper s t n w) N ω k ()))) =
      v.map Prod.snd
  simp_rw [hc n ω]
  rw [readCounts_normalized,
    show gridRead c (lower s t n w) (upper s t n w) N ω =
      listCounts (binStamps (t w-s w) (2^n) (relativeWord (s w) v)) from hg n v hw,
    hn,relative_labels]

section Mixed
variable {L : Type} [Fintype L]

def recoveryIndex : Clock → ℕ
  | .inl a => a
  | .inr _ => 0

def ceiling (labs : W → A → Clock) (lane : L → Clock) : ℕ :=
  (Finset.univ.sup (fun p : W × A => recoveryIndex (labs p.1 p.2))) +
    (Finset.univ.sup fun i : L => recoveryIndex (lane i)) + 1

omit [DecidableEq A] in
theorem reservoir_below_ceiling (labs : W → A → Clock) (lane : L → Clock) (w : W) (a : A) :
    recoveryIndex (labs w a) < ceiling labs lane := by
  have h : recoveryIndex (labs w a) ≤ Finset.univ.sup
      (fun p : W × A => recoveryIndex (labs p.1 p.2)) :=
    Finset.le_sup (f := fun p : W × A => recoveryIndex (labs p.1 p.2)) (Finset.mem_univ (w,a))
  unfold ceiling
  omega

omit [DecidableEq A] in
theorem lane_below_ceiling (labs : W → A → Clock) (lane : L → Clock) (i : L) :
    recoveryIndex (lane i) < ceiling labs lane := by
  have h : recoveryIndex (lane i) ≤ Finset.univ.sup (fun i => recoveryIndex (lane i)) :=
    Finset.le_sup (f := fun i => recoveryIndex (lane i)) (Finset.mem_univ i)
  unfold ceiling
  omega

/-- Auxiliary recovery clocks pad the lane word to the reservoir alphabet.
They are all distinct, never belong to either physical support, and are not
read by the lane output. -/
def laneLabels (labs : W → A → Clock) (lane : L → Clock) (a₀ : A) (i : L) (a : A) : Clock :=
  if a = a₀ then lane i
  else .inl (ceiling labs lane + (Fintype.equivFin (L × A) (i,a)).val)

theorem laneLabels_eq_main (labs : W → A → Clock) (lane : L → Clock) (a₀ : A) (i : L) :
    laneLabels labs lane a₀ i a₀ = lane i := by simp [laneLabels]

theorem laneLabels_cases (labs : W → A → Clock) (lane : L → Clock) (a₀ : A)
    {i i' : L} {a b : A} (h : laneLabels labs lane a₀ i a = laneLabels labs lane a₀ i' b) :
    (a = a₀ ∧ b = a₀ ∧ lane i = lane i') ∨ (i = i' ∧ a = b) := by
  have hi := lane_below_ceiling labs lane i
  have hi' := lane_below_ceiling labs lane i'
  by_cases ha : a = a₀ <;> by_cases hb : b = a₀
  · exact Or.inl ⟨ha,hb,by simpa [laneLabels,ha,hb] using h⟩
  · simp only [laneLabels,ha,hb,if_true,if_false] at h
    rw [h] at hi
    simp [recoveryIndex] at hi
  · simp only [laneLabels,ha,hb,if_true,if_false] at h
    rw [← h] at hi'
    simp [recoveryIndex] at hi'
  · simp only [laneLabels,ha,hb,if_true,if_false,Sum.inl.injEq,Nat.add_left_cancel_iff] at h
    exact Or.inr (Prod.ext_iff.mp ((Fintype.equivFin (L × A)).injective (Fin.ext h)))

theorem laneLabels_inj (labs : W → A → Clock) (lane : L → Clock) (a₀ : A) (i : L) :
    Function.Injective (laneLabels labs lane a₀ i) := by
  intro a b h
  rcases laneLabels_cases labs lane a₀ h with ⟨h1,h2,_⟩ | ⟨_,h'⟩
  · exact h1.trans h2.symm
  · exact h'

theorem laneLabels_hits_reservoir (labs : W → A → Clock) (lane : L → Clock) (a₀ : A)
    {w : W} {a b : A} {i : L} (h : labs w a = laneLabels labs lane a₀ i b) :
    labs w a = lane i := by
  by_cases hb : b = a₀
  · simpa [laneLabels,hb] using h
  · have hk := reservoir_below_ceiling labs lane w a
    rw [h] at hk
    simp [laneLabels,hb,recoveryIndex] at hk

variable (D : W → Type)
abbrev Mixed (x : W ⊕ L) : Type := Sum.elim D (fun _ => Bool) x

def mixedLabels (labs : W → A → Clock) (lane : L → Clock) (a₀ : A) :
    W ⊕ L → A → Clock :=
  Sum.elim labs (laneLabels labs lane a₀)

def mixedRead (observe : ∀ w, List A → D w) (a₀ : A) :
    ∀ p : W ⊕ L, List A → Mixed D p
  | .inl w => observe w
  | .inr _ => fun l => decide (a₀ ∈ l)

theorem mixedLabels_inj (labs : W → A → Clock) (hinj : ∀ w, Function.Injective (labs w))
    (lane : L → Clock) (a₀ : A) (p : W ⊕ L) :
    Function.Injective (mixedLabels labs lane a₀ p) := by
  cases p with
  | inl w => exact hinj w
  | inr i => exact laneLabels_inj labs lane a₀ i

theorem mixed_support_disjoint
    (labs : W → A → Clock) (lane : L → Clock) (a₀ : A) (s t : W ⊕ L → ℝ)
    (hW : ∀ w v, w ≠ v → ∀ a b, labs w a = labs v b →
      Disjoint (Ioc (s (.inl w)) (t (.inl w))) (Ioc (s (.inl v)) (t (.inl v))))
    (hL : ∀ i j, i ≠ j → lane i = lane j →
      Disjoint (Ioc (s (.inr i)) (t (.inr i))) (Ioc (s (.inr j)) (t (.inr j))))
    (hWL : ∀ w i a, labs w a = lane i →
      Disjoint (Ioc (s (.inl w)) (t (.inl w))) (Ioc (s (.inr i)) (t (.inr i))))
    (p q : W ⊕ L) (hpq : p ≠ q) (a b : A)
    (h : mixedLabels labs lane a₀ p a = mixedLabels labs lane a₀ q b) :
    Disjoint (Ioc (s p) (t p)) (Ioc (s q) (t q)) := by
  rcases p with w|i <;> rcases q with v|j
  · exact hW w v (fun he => hpq (congrArg Sum.inl he)) a b h
  · exact hWL w j a (laneLabels_hits_reservoir labs lane a₀ h)
  · exact (hWL v i b (laneLabels_hits_reservoir labs lane a₀ h.symm)).symm
  · rcases laneLabels_cases labs lane a₀ h with ⟨_,_,h'⟩ | ⟨he,_⟩
    · exact hL i j (fun he => hpq (congrArg Sum.inr he)) h'
    · exact (hpq (congrArg Sum.inr he)).elim

def mixedObserve (labs : W → A → Clock) (lane : L → Clock) (a₀ : A) (s t : W ⊕ L → ℝ)
    (observe : ∀ w, List A → D w) (p : W ⊕ L) (ω : Sample) : Mixed D p :=
  ClockWordObservers.observe (Mixed D) (mixedLabels labs lane a₀) s t (mixedRead D observe a₀) p ω

theorem mixed_lane_exact (r : ℝ≥0) (labs : W → A → Clock) (lane : L → Clock)
    (a₀ : A) (s t : W ⊕ L → ℝ) (observe : ∀ w, List A → D w) (i : L)
    (hs : 0 ≤ s (.inr i)) :
    ∀ᵐ ω ∂law r, mixedObserve D labs lane a₀ s t observe (.inr i) ω = true ↔
      ∃ k, mark (lane i) k ω ∈ Ioc (s (.inr i)) (t (.inr i)) := by
  filter_upwards [ClockPacketRead.packetHas_iff r (laneLabels labs lane a₀ i)
    (laneLabels_inj labs lane a₀ i) (t := t (.inr i)) hs] with ω hω
  simpa only [laneLabels_eq_main] using hω a₀

theorem mixed_reservoir_exact (labs : W → A → Clock) (lane : L → Clock)
    (a₀ : A) (s t : W ⊕ L → ℝ) (observe : ∀ w, List A → D w) (w : W) (ω : Sample) :
    mixedObserve D labs lane a₀ s t observe (.inl w) ω =
      observe w ((windowWord (labs w) (s (.inl w)) (t (.inl w)) ω).map Prod.snd) := rfl

variable [∀ p, Fintype (Mixed (L := L) D p)]
variable [∀ p, MeasurableSpace (Mixed (L := L) D p)]
variable [∀ p, DiscreteMeasurableSpace (Mixed (L := L) D p)]

theorem mixed_independent (r : ℝ≥0)
    (labs : W → A → Clock) (hinj : ∀ w, Function.Injective (labs w))
    (lane : L → Clock) (a₀ : A) (s t : W ⊕ L → ℝ)
    (hs : ∀ p, 0 ≤ s p) (hst : ∀ p, s p < t p)
    (hW : ∀ w v, w ≠ v → ∀ a b, labs w a = labs v b →
      Disjoint (Ioc (s (.inl w)) (t (.inl w))) (Ioc (s (.inl v)) (t (.inl v))))
    (hL : ∀ i j, i ≠ j → lane i = lane j →
      Disjoint (Ioc (s (.inr i)) (t (.inr i))) (Ioc (s (.inr j)) (t (.inr j))))
    (hWL : ∀ w i a, labs w a = lane i →
      Disjoint (Ioc (s (.inl w)) (t (.inl w))) (Ioc (s (.inr i)) (t (.inr i))))
    (observe : ∀ w, List A → D w) :
    iIndepFun (mixedObserve D labs lane a₀ s t observe) (law r) :=
  ClockWordObservers.observe_independent (Mixed D) r (mixedLabels labs lane a₀)
    (mixedLabels_inj labs hinj lane a₀) s t hs hst
    (mixed_support_disjoint labs lane a₀ s t hW hL hWL) (mixedRead D observe a₀)

theorem mixed_null (r : ℝ≥0)
    (labs : W → A → Clock) (hinj : ∀ w, Function.Injective (labs w))
    (lane : L → Clock) (a₀ : A) (s t : W ⊕ L → ℝ)
    (hs : ∀ p, 0 ≤ s p) (hst : ∀ p, s p < t p)
    (observe : ∀ w, List A → D w) (p : W ⊕ L) (b : Mixed D p) :
    NullMeasurableSet (mixedObserve D labs lane a₀ s t observe p ⁻¹' {b}) (law r) :=
  ClockWordObservers.observe_fiber_null (Mixed D) r (mixedLabels labs lane a₀)
    (mixedLabels_inj labs hinj lane a₀) s t hs hst (mixedRead D observe a₀) p b


def mixedLaw (r : ℝ≥0)
    (labs : W → A → Clock) (hinj : ∀ w, Function.Injective (labs w))
    (lane : L → Clock) (a₀ : A) (s t : W ⊕ L → ℝ)
    (hs : ∀ p, 0 ≤ s p) (hst : ∀ p, s p < t p)
    (observe : ∀ w, List A → D w) : Fresh.Law (Mixed (L := L) D) :=
  ClockAdaptiveAdapter.nullObservationLaw (mixedObserve D labs lane a₀ s t observe)
    (mixed_null D r labs hinj lane a₀ s t hs hst observe)

theorem mixed_fiber (r : ℝ≥0)
    (labs : W → A → Clock) (hinj : ∀ w, Function.Injective (labs w))
    (lane : L → Clock) (a₀ : A) (s t : W ⊕ L → ℝ)
    (hs : ∀ p, 0 ≤ s p) (hst : ∀ p, s p < t p)
    (hW : ∀ w v, w ≠ v → ∀ a b, labs w a = labs v b →
      Disjoint (Ioc (s (.inl w)) (t (.inl w))) (Ioc (s (.inl v)) (t (.inl v))))
    (hL : ∀ i j, i ≠ j → lane i = lane j →
      Disjoint (Ioc (s (.inr i)) (t (.inr i))) (Ioc (s (.inr j)) (t (.inr j))))
    (hWL : ∀ w i a, labs w a = lane i →
      Disjoint (Ioc (s (.inl w)) (t (.inl w))) (Ioc (s (.inr i)) (t (.inr i))))
    (observe : ∀ w, List A → D w) (x : Fresh.World (Mixed D)) :
    law r {ω | (fun p => mixedObserve D labs lane a₀ s t observe p ω) = x} =
      ENNReal.ofReal (Fresh.wt (mixedLaw D r labs hinj lane a₀ s t hs hst observe) x) :=
  ClockAdaptiveAdapter.null_observation_fiber (mixedObserve D labs lane a₀ s t observe)
    (mixed_null D r labs hinj lane a₀ s t hs hst observe)
    (mixed_independent D r labs hinj lane a₀ s t hs hst hW hL hWL observe) x

end Mixed
end
end PS.ClockProductPacket
