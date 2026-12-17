import PS.ClockWindowIndependence
import PS.ClockAdaptiveAdapter

/-! Physical finite observations of independent word packets. Each packet
is read once; its finite output may store a shared map, gate bits, or both,
so several later tests can use the very same physical observation. -/
namespace PS.ClockWordObservers
open Set MeasureTheory ProbabilityTheory ClockSpace ClockShiftedWord ClockWindowIndependence
open scoped ENNReal NNReal Classical
noncomputable section

variable {W I : Type} [Fintype W] [Fintype I] [DecidableEq I]
variable (D : W → Type) [∀ w, Fintype (D w)]
variable [∀ w, MeasurableSpace (D w)] [∀ w, DiscreteMeasurableSpace (D w)]

def observe (labels : W → I → Clock) (s t : W → ℝ) (h : ∀ w, List I → D w)
    (w : W) (ω : Sample) : D w :=
  h w ((windowWord (labels w) (s w) (t w) ω).map Prod.snd)

theorem observe_fiber_null (r : ℝ≥0) (labels : W → I → Clock)
    (hinj : ∀ w, Function.Injective (labels w))
    (s t : W → ℝ) (hs : ∀ w, 0 ≤ s w) (hst : ∀ w, s w < t w)
    (h : ∀ w, List I → D w) (w : W) (a : D w) :
    NullMeasurableSet (observe D labels s t h w ⁻¹' {a}) (law r) := by
  have he : observe D labels s t h w ⁻¹' {a} =
    ⋃ v : {v : List I // h w v = a}, {ω | (windowWord (labels w) (s w) (t w) ω).map Prod.snd = v.1} := by
    ext ω
    simp [observe]
  rw [he]
  exact NullMeasurableSet.iUnion fun v =>
    nullMeasurable_shifted_wordFiber r (labels w) (hinj w) (hs w) (hst w) v.1

theorem observe_independent (r : ℝ≥0) (labels : W → I → Clock)
    (hinj : ∀ w, Function.Injective (labels w))
    (s t : W → ℝ) (hs : ∀ w, 0 ≤ s w) (hst : ∀ w, s w < t w)
    (hd : ∀ w v, w ≠ v → ∀ i j, labels w i = labels v j →
      Disjoint (Ioc (s w) (t w)) (Ioc (s v) (t v)))
    (h : ∀ w, List I → D w) :
    iIndepFun (observe D labels s t h) (law r) := by
  letI : MeasurableSpace (List I) := ⊤
  letI : DiscreteMeasurableSpace (List I) := ⟨fun _ => trivial⟩
  exact (independent_words r labels hinj s t hs hst hd).comp h
    (fun w => measurable_of_countable _)

def actualObservationLaw (r : ℝ≥0) (labels : W → I → Clock)
    (hinj : ∀ w, Function.Injective (labels w))
    (s t : W → ℝ) (hs : ∀ w, 0 ≤ s w) (hst : ∀ w, s w < t w)
    (h : ∀ w, List I → D w) : Fresh.Law D :=
  ClockAdaptiveAdapter.nullObservationLaw (μ := law r) (observe D labels s t h)
    (observe_fiber_null D r labels hinj s t hs hst h)

theorem actual_observation_atom (r : ℝ≥0) (labels : W → I → Clock)
    (hinj : ∀ w, Function.Injective (labels w))
    (s t : W → ℝ) (hs : ∀ w, 0 ≤ s w) (hst : ∀ w, s w < t w)
    (hd : ∀ w v, w ≠ v → ∀ i j, labels w i = labels v j →
      Disjoint (Ioc (s w) (t w)) (Ioc (s v) (t v)))
    (h : ∀ w, List I → D w) (x : Fresh.World D) :
    law r {ω | (fun w => observe D labels s t h w ω) = x} =
      ENNReal.ofReal (Fresh.wt (actualObservationLaw D r labels hinj s t hs hst h) x) :=
  ClockAdaptiveAdapter.null_observation_fiber (observe D labels s t h)
    (observe_fiber_null D r labels hinj s t hs hst h)
    (observe_independent D r labels hinj s t hs hst hd h) x

end
end PS.ClockWordObservers
