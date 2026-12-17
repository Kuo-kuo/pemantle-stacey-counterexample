import PS.ClockShiftedWord
import PS.ClockReservoirWord
import PS.ClockWindowIndependence
import PS.Transfer

/-! The shared finite-state reservoir map read from an embedded finite
family of physical Harris clocks. Candidate nonedges are present in the
alphabet but act as null ticks. -/
namespace PS.ClockActualReservoir
open Finset Set MeasureTheory ProbabilityTheory ClockSpace ClockShiftedWord
open HarrisWindow ClockReservoirWord
open scoped ENNReal NNReal Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def clockLabels (e : V ↪ ℕ) : Label V → Clock
  | .inl v => .inl (e v)
  | .inr (u,v) => .inr (e u,e v)

omit [Fintype V] [DecidableEq V] in
theorem clockLabels_injective (e : V ↪ ℕ) : Function.Injective (clockLabels e) := by
  rintro (x|⟨x,y⟩) (u|⟨u,v⟩) h
  · exact congrArg Sum.inl (e.injective (Sum.inl.inj h))
  · cases h
  · cases h
  · have hh := Sum.inr.inj h
    exact congrArg Sum.inr (Prod.ext (e.injective (congrArg Prod.fst hh))
      (e.injective (congrArg Prod.snd hh)))

def capacityNN (e : V ↪ ℕ) (r : ℝ≥0) : ℝ≥0 :=
  ClockSimpleBins.total (fun a => rate r (clockLabels e a))

omit [DecidableEq V] in
theorem capacityNN_real (e : V ↪ ℕ) (r : ℝ≥0) :
    (capacityNN e r : ℝ) = Jump.capacity V r := by
  unfold capacityNN ClockSimpleBins.total Jump.capacity
  rw [Fintype.sum_sum_type]
  simp [clockLabels, rate, Fintype.card_prod, Nat.cast_mul, pow_two, mul_comm]

omit [Fintype V] [DecidableEq V] in
theorem rate_clockLabels (e : V ↪ ℕ) (r : ℝ≥0) (a : Label V) :
    (rate r (clockLabels e a) : ℝ) = match a with | .inl _ => 1 | .inr _ => (r:ℝ) := by
  rcases a with v | ⟨u,v⟩ <;> rfl

omit [DecidableEq V] in
theorem weight_clockLabels (e : V ↪ ℕ) (r : ℝ≥0) (a : Label V) :
    ClockSimpleBins.labelWeight (fun b => rate r (clockLabels e b)) a =
      ENNReal.ofReal (weight (r:ℝ) a) := by
  unfold ClockSimpleBins.labelWeight weight
  change ENNReal.ofReal ((rate r (clockLabels e a):ℝ) / (capacityNN e r:ℝ)) = _
  rw [capacityNN_real, rate_clockLabels]
  rfl

def labelsIn (e : V ↪ ℕ) (s t : ℝ) (ω : Sample) : List (Label V) :=
  (windowWord (clockLabels e) s t ω).map Prod.snd

theorem window_word_atom (e : V ↪ ℕ) (r : ℝ≥0) (hc : 0 < Jump.capacity V (r:ℝ))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {k : ℕ} (w : Fin k → Label V) :
    law r (wordAtom (labelsIn e s t) w) =
      ENNReal.ofReal (poissonPMFReal (capacityNN e r * ⟨t-s,sub_nonneg.mpr hst⟩) k *
        ∏ i, weight (r:ℝ) (w i)) := by
  have hp : 0 < capacityNN e r := by
    exact_mod_cast (show (0:ℝ) < (capacityNN e r:ℝ) by rw [capacityNN_real]; exact hc)
  rw [show wordAtom (labelsIn e s t) w = {ω | (windowWord (clockLabels e) s t ω).map Prod.snd =
    List.ofFn w} from rfl, exact_shifted_word r _ (clockLabels_injective e) hs hst hp]
  simp_rw [weight_clockLabels]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => weight_nonneg r.coe_nonneg hc _)]
  change ENNReal.ofReal _ * ENNReal.ofReal _ = _
  rw [← ENNReal.ofReal_mul poissonPMFReal_nonneg]
  rfl

theorem window_word_null (e : V ↪ ℕ) (r : ℝ≥0) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    {k : ℕ} (w : Fin k → Label V) :
    NullMeasurableSet (wordAtom (labelsIn e s t) w) (law r) :=
  nullMeasurable_shifted_wordFiber r _ (clockLabels_injective e) hs hst _

def actualMap (G : SimpleGraph V) (e : V ↪ ℕ) (s t : ℝ) (ω : Sample) : SharedMap V :=
  applyWord G (labelsIn e s t ω)

theorem actual_map_mass (G : SimpleGraph V) (e : V ↪ ℕ) (r : ℝ≥0)
    (hc : 0 < Jump.capacity V (r:ℝ)) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (M : SharedMap V) :
    law r {ω | actualMap G e s t ω = M} =
      ENNReal.ofReal (mapMass G r (capacityNN e r) ⟨t-s,sub_nonneg.mpr hst.le⟩ M) :=
  shared_map_mass G r r.coe_nonneg hc (capacityNN e r) _
    (labelsIn e s t) (fun _ => window_word_null e r hs hst)
    (fun _ => window_word_atom e r hc hs hst.le) M

theorem actual_evaluated_mass (G : SimpleGraph V) (e : V ↪ ℕ) (r : ℝ≥0)
    (hc : 0 < Jump.capacity V (r:ℝ)) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (S Z : Finset V) :
    law r {ω | actualMap G e s t ω S = Z} =
      ENNReal.ofReal (Middle.window G r (capacityNN e r) ⟨t-s,sub_nonneg.mpr hst.le⟩
        (Dual.point Z) S) :=
  evaluated_mass G r r.coe_nonneg (capacityNN e r) _ (capacityNN_real e r)
    (by rwa [capacityNN_real]) (labelsIn e s t) (fun _ => window_word_null e r hs hst)
    (fun _ => window_word_atom e r hc hs hst.le) S Z


theorem actual_maps_independent {W : Type} [Fintype W]
    [MeasurableSpace (SharedMap V)]
    (G : W → SimpleGraph V) (e : W → V ↪ ℕ) (r : ℝ≥0)
    (s t : W → ℝ) (hs : ∀ w, 0 ≤ s w) (hst : ∀ w, s w < t w)
    (hd : ∀ w v, w ≠ v → ∀ i j, clockLabels (e w) i = clockLabels (e v) j →
      Disjoint (Ioc (s w) (t w)) (Ioc (s v) (t v))) :
    iIndepFun (fun w => actualMap (G w) (e w) (s w) (t w)) (law r) := by
  letI : MeasurableSpace (List (Label V)) := ⊤
  have h := ClockWindowIndependence.independent_words r (fun w => clockLabels (e w))
    (fun w => clockLabels_injective (e w)) s t hs hst hd
  exact h.comp (fun w => applyWord (G w)) (fun _ => Measurable.of_discrete)


theorem actual_map_null (G : SimpleGraph V) (e : V ↪ ℕ) (r : ℝ≥0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (M : SharedMap V) :
    NullMeasurableSet {ω | actualMap G e s t ω = M} (law r) := by
  let U (w : List (Label V)) := {ω | labelsIn e s t ω = w}
  have hU (w) : NullMeasurableSet (U w) (law r) := by
    simpa only [U, wordAtom, List.ofFn_get] using window_word_null e r hs hst
      (fun i : Fin w.length => w.get i)
  rw [show {ω | actualMap G e s t ω = M} =
      ⋃ w : {l : List (Label V) // applyWord G l = M}, U w.1 by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    exact ⟨fun h => ⟨⟨labelsIn e s t ω,h⟩,rfl⟩, fun ⟨w,h⟩ => by
      change labelsIn e s t ω = _ at h
      simpa only [actualMap, h] using w.property⟩]
  exact NullMeasurableSet.iUnion fun w => hU w.val

def baseRate : ℝ≥0 := ⟨Scale.lam, Real.exp_nonneg _⟩

theorem actual_grid_fiber {W : Type} [Fintype W]
    [MeasurableSpace (SharedMap V)] [MeasurableSingletonClass (SharedMap V)]
    (G : SimpleGraph V) (e : W → V ↪ ℕ)
    (hc : 0 < Jump.capacity V Scale.lam)
    (s t : W → ℝ) (hs : ∀ w, 0 ≤ s w) (hst : ∀ w, s w < t w)
    (hd : ∀ w v, w ≠ v → ∀ i j, clockLabels (e w) i = clockLabels (e v) j →
      Disjoint (Ioc (s w) (t w)) (Ioc (s v) (t v)))
    (e₀ : V ↪ ℕ) (x : W → SharedMap V) :
    law baseRate {ω | (fun w => actualMap G (e w) (s w) (t w) ω) = x} =
      ENNReal.ofReal
        (Fresh.wt (gridLaw G (Real.exp_pos _).le hc (capacityNN e₀ baseRate)
          (fun w => ⟨t w - s w, sub_nonneg.mpr (hst w).le⟩)) x) := by
  have hcap : (capacityNN e₀ baseRate : ℝ) = Jump.capacity V Scale.lam :=
    capacityNN_real e₀ baseRate
  have he (w) : capacityNN (e w) baseRate = capacityNN e₀ baseRate :=
    NNReal.eq (by rw [capacityNN_real, hcap]; rfl)
  apply shared_grid_fiber G hcap (hcap.symm ▸ hc)
    (fun w => ⟨t w - s w, sub_nonneg.mpr (hst w).le⟩) _
    (actual_maps_independent (fun _ => G) e baseRate s t hs hst hd)
  intro w M
  rw [actual_map_mass G (e w) baseRate hc (hs w) (hst w), he w]
  rfl

/-- The physical grid supplies the law premise of the adaptive window
bound. The table and its pathwise soundness are separate premises. -/
theorem actual_grid_adaptive_bound {W α : Type} [Fintype W] [Fintype α]
    [MeasurableSpace (SharedMap V)] [MeasurableSingletonClass (SharedMap V)]
    (G : SimpleGraph V) (e : W → V ↪ ℕ)
    (hc : 0 < Jump.capacity V Scale.lam)
    (s t : W → ℝ) (hs : ∀ w, 0 ≤ s w) (hst : ∀ w, s w < t w)
    (hd : ∀ w v, w ≠ v → ∀ i j, clockLabels (e w) i = clockLabels (e v) j →
      Disjoint (Ioc (s w) (t w)) (Ioc (s v) (t v)))
    (e₀ : V ↪ ℕ) {d : ℝ} {S : Set W} {j : ℕ}
    (hj : 1000000000000 ≤ j)
    (hm : Fintype.card V = Scale.mass (Count.level j)) (hex : Jump.Expansion G d)
    (he : Real.exp 1000 ≤ d)
    (v : V) {Y : Fresh.World (fun _ : W => SharedMap V) → α} (hy : Fresh.Reads S Y)
    (choose : α → Option (Timeline.At
      (gridLaw G (Real.exp_pos _).le hc (capacityNN e₀ baseRate)
        (fun w => ⟨t w - s w, sub_nonneg.mpr (hst w).le⟩))
      G (capacityNN e₀ baseRate) S j))
    (fit : ∀ a U, choose a = some U → Timeline.fits U)
    {E : Set Sample}
    (sound : ∀ᵐ ω ∂law baseRate, ω ∈ E →
      Timeline.outcome v (choose (Y (fun w => actualMap G (e w) (s w) (t w) ω)))
        (fun w => actualMap G (e w) (s w) (t w) ω) = 1) :
    law baseRate E ≤ ENNReal.ofReal (Real.exp (-(Count.level j:ℝ)/5)) := by
  let sample := fun ω w => actualMap G (e w) (s w) (t w) ω
  let E' := E ∩ {ω | Timeline.outcome v (choose (Y (sample ω))) (sample ω) = 1}
  have hEq : E =ᵐ[law baseRate] E' :=
    sound.mono (fun ω hω => propext ⟨fun h => ⟨h,hω h⟩, And.left⟩)
  rw [measure_congr hEq]
  exact Transfer.link_bound hj (.ofWindows hm hex he (capacityNN_real e₀ baseRate) v
    hy choose fit sample (actual_grid_fiber G e hc s t hs hst hd e₀) (fun _ h => h.2))
end
end PS.ClockActualReservoir
