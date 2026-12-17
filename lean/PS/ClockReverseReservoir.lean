import PS.ClockActualReservoir

/-! Both orientations are evaluations of the same physical word.
The reversed word, with arrows switched, has the same marginal law. -/
namespace PS.ClockReverseReservoir
open Finset Set MeasureTheory ProbabilityTheory ClockSpace
open HarrisWindow ClockReservoirWord ClockActualReservoir
open scoped ENNReal NNReal Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def turn (l : List (Label V)) : List (Label V) := l.reverse.map backwards

omit [Fintype V] [DecidableEq V] in
@[simp]
theorem backwards_backwards (a : Label V) : backwards (backwards a) = a := by
  rcases a with a | ⟨a,b⟩ <;> rfl

omit [Fintype V] [DecidableEq V] in
@[simp]
theorem turn_turn (l : List (Label V)) : turn (turn l) = l := by
  simp [turn, ← List.map_reverse, List.map_map, Function.comp_def]

omit [Fintype V] [DecidableEq V] in
theorem turn_ofFn {k : ℕ} (w : Fin k → Label V) :
    turn (List.ofFn w) = List.ofFn (fun i => backwards (w i.rev)) := by
  apply List.ext_getElem
  · simp [turn]
  · intro n h₁ h₂
    simp [turn, List.getElem_reverse, Fin.rev]
    apply congrArg (fun i => backwards (w i))
    apply Fin.ext
    simp
    omega

omit [DecidableEq V] in
@[simp]
theorem weight_backwards (r : ℝ) (a : Label V) :
    weight r (backwards a) = weight r a := by
  rcases a with a | ⟨a,b⟩ <;> rfl

def reverseLabelsIn (e : V ↪ ℕ) (s t : ℝ) (ω : Sample) : List (Label V) :=
  turn (labelsIn e s t ω)

omit [Fintype V] [DecidableEq V] in
theorem reverse_atom_eq (e : V ↪ ℕ) (s t : ℝ) {k : ℕ} (w : Fin k → Label V) :
    wordAtom (reverseLabelsIn e s t) w =
      wordAtom (labelsIn e s t) (fun i => backwards (w i.rev)) := by
  ext ω
  change (turn (labelsIn e s t ω) = List.ofFn w) ↔
    labelsIn e s t ω = List.ofFn (fun i => backwards (w i.rev))
  rw [← turn_ofFn]
  exact ⟨fun h => by simpa only [turn_turn] using congrArg turn h,
    fun h => by simpa only [turn_turn] using congrArg turn h⟩

theorem reverse_word_atom (e : V ↪ ℕ) (r : ℝ≥0)
    (hc : 0 < Jump.capacity V (r:ℝ)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {k : ℕ} (w : Fin k → Label V) :
    law r (wordAtom (reverseLabelsIn e s t) w) =
      ENNReal.ofReal (poissonPMFReal (capacityNN e r * ⟨t-s,sub_nonneg.mpr hst⟩) k *
        ∏ i, weight (r:ℝ) (w i)) := by
  rw [reverse_atom_eq, window_word_atom e r hc hs hst]
  simp only [weight_backwards]
  rw [← Equiv.prod_comp (Fin.revPerm : Fin k ≃ Fin k) (fun i => weight (r:ℝ) (w i))]
  rfl

theorem reverse_word_null (e : V ↪ ℕ) (r : ℝ≥0) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    {k : ℕ} (w : Fin k → Label V) :
    NullMeasurableSet (wordAtom (reverseLabelsIn e s t) w) (law r) := by
  rw [reverse_atom_eq]
  exact window_word_null e r hs hst _

def reverseActualMap (G : SimpleGraph V) (e : V ↪ ℕ) (s t : ℝ) (ω : Sample) : SharedMap V :=
  applyWord G (reverseLabelsIn e s t ω)

omit [Fintype V] in
theorem actual_reverse_dual (G : SimpleGraph V) (e : V ↪ ℕ) (s t : ℝ) (ω : Sample)
    (S T : Finset V) :
    Dual.miss (actualMap G e s t ω S) T = Dual.miss S (reverseActualMap G e s t ω T) :=
  word_dual G (labelsIn e s t ω) S T

theorem reverse_map_mass (G : SimpleGraph V) (e : V ↪ ℕ) (r : ℝ≥0)
    (hc : 0 < Jump.capacity V (r:ℝ)) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (M : SharedMap V) :
    law r {ω | reverseActualMap G e s t ω = M} =
      ENNReal.ofReal (mapMass G r (capacityNN e r) ⟨t-s,sub_nonneg.mpr hst.le⟩ M) :=
  shared_map_mass G r r.coe_nonneg hc (capacityNN e r) _
    (reverseLabelsIn e s t) (fun _ => reverse_word_null e r hs hst)
    (fun _ => reverse_word_atom e r hc hs hst.le) M

theorem reverse_evaluated_mass (G : SimpleGraph V) (e : V ↪ ℕ) (r : ℝ≥0)
    (hc : 0 < Jump.capacity V (r:ℝ)) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (S Z : Finset V) :
    law r {ω | reverseActualMap G e s t ω S = Z} =
      ENNReal.ofReal (Middle.window G r (capacityNN e r) ⟨t-s,sub_nonneg.mpr hst.le⟩
        (Dual.point Z) S) :=
  evaluated_mass G r r.coe_nonneg (capacityNN e r) _ (capacityNN_real e r)
    (by rwa [capacityNN_real]) (reverseLabelsIn e s t) (fun _ => reverse_word_null e r hs hst)
    (fun _ => reverse_word_atom e r hc hs hst.le) S Z


def orientedMap (rev : Bool) (G : SimpleGraph V) (e : V ↪ ℕ)
    (s t : ℝ) (ω : Sample) : SharedMap V :=
  if rev then reverseActualMap G e s t ω else actualMap G e s t ω

theorem oriented_map_mass (rev : Bool) (G : SimpleGraph V) (e : V ↪ ℕ) (r : ℝ≥0)
    (hc : 0 < Jump.capacity V (r:ℝ)) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (M : SharedMap V) :
    law r {ω | orientedMap rev G e s t ω = M} =
      ENNReal.ofReal (mapMass G r (capacityNN e r) ⟨t-s,sub_nonneg.mpr hst.le⟩ M) := by
  cases rev
  · exact actual_map_mass G e r hc hs hst M
  · exact reverse_map_mass G e r hc hs hst M

/-- Each physical region is used in exactly one orientation. We do not
assert independence between the two orientations of a single region. -/
theorem oriented_maps_independent {W : Type} [Fintype W]
    [MeasurableSpace (SharedMap V)]
    (rev : W → Bool) (G : W → SimpleGraph V) (e : W → V ↪ ℕ) (r : ℝ≥0)
    (s t : W → ℝ) (hs : ∀ w, 0 ≤ s w) (hst : ∀ w, s w < t w)
    (hd : ∀ w v, w ≠ v → ∀ i j, clockLabels (e w) i = clockLabels (e v) j →
      Disjoint (Ioc (s w) (t w)) (Ioc (s v) (t v))) :
    iIndepFun (fun w => orientedMap (rev w) (G w) (e w) (s w) (t w)) (law r) := by
  letI : MeasurableSpace (List (Label V)) := ⊤
  have h := ClockWindowIndependence.independent_words r (fun w => clockLabels (e w))
    (fun w => clockLabels_injective (e w)) s t hs hst hd
  let f (w : W) (l : List (Label V)) := applyWord (G w) (if rev w then turn l else l)
  have he (w : W) (ω : Sample) :
      f w ((ClockShiftedWord.windowWord (clockLabels (e w)) (s w) (t w) ω).map Prod.snd) =
        orientedMap (rev w) (G w) (e w) (s w) (t w) ω := by
    cases hr : rev w <;> simp [f,hr,orientedMap,actualMap,reverseActualMap,reverseLabelsIn,labelsIn]
  have hf := h.comp f (fun _ => Measurable.of_discrete)
  change iIndepFun (fun w ω =>
    f w ((ClockShiftedWord.windowWord (clockLabels (e w)) (s w) (t w) ω).map Prod.snd)) _ at hf
  simpa only [he] using hf

theorem oriented_grid_fiber {W : Type} [Fintype W]
    [MeasurableSpace (SharedMap V)] [MeasurableSingletonClass (SharedMap V)]
    (rev : W → Bool) (G : SimpleGraph V) (e : W → V ↪ ℕ)
    (hc : 0 < Jump.capacity V Scale.lam)
    (s t : W → ℝ) (hs : ∀ w, 0 ≤ s w) (hst : ∀ w, s w < t w)
    (hd : ∀ w v, w ≠ v → ∀ i j, clockLabels (e w) i = clockLabels (e v) j →
      Disjoint (Ioc (s w) (t w)) (Ioc (s v) (t v)))
    (e₀ : V ↪ ℕ) (x : W → SharedMap V) :
    law baseRate {ω | (fun w => orientedMap (rev w) G (e w) (s w) (t w) ω) = x} =
      ENNReal.ofReal
        (Fresh.wt (gridLaw G (Real.exp_pos _).le hc (capacityNN e₀ baseRate)
          (fun w => ⟨t w - s w, sub_nonneg.mpr (hst w).le⟩)) x) := by
  have hcap : (capacityNN e₀ baseRate : ℝ) = Jump.capacity V Scale.lam :=
    capacityNN_real e₀ baseRate
  have he (w) : capacityNN (e w) baseRate = capacityNN e₀ baseRate :=
    NNReal.eq (by rw [capacityNN_real, hcap]; rfl)
  apply shared_grid_fiber G hcap (hcap.symm ▸ hc)
    (fun w => ⟨t w - s w, sub_nonneg.mpr (hst w).le⟩) _
    (oriented_maps_independent rev (fun _ => G) e baseRate s t hs hst hd)
  intro w M
  rw [oriented_map_mass (rev w) G (e w) baseRate hc (hs w) (hst w), he w]
  rfl

end
end PS.ClockReverseReservoir
