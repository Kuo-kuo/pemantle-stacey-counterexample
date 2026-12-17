import PS.ClockRestrictedMeet
import PS.ClockLocalMapObservable

/-! The restricted physical meeting test is a genuinely measurable
finite-valued observable, with no completion or exceptional-sample
modification required. -/
namespace PS.ClockRestrictedObservable
open Set MeasureTheory ClockSpace ClockRestrictedMeet ClockLocalMapObservable
open ClockConcreteReservoir ClockBridgePathSound ExpanderThreshold Hierarchy
open scoped Classical
noncomputable section

theorem observed_apply {Ω A B : Type} [MeasurableSpace Ω] [Countable A] [Countable B] [Countable (A → B)]
    {f : Ω → A → B} {g : Ω → A} (hf : Observable f) (hg : Observable g) :
    Observable (fun ω => f ω (g ω)) :=
  observed_map (observed_adapt hg (fun a => observed_map hf (fun f => f a))) Prod.snd

theorem observed_const {Ω A : Type} [MeasurableSpace Ω] (a : A) :
    Observable (fun _ : Ω => a) := by
  intro b
  by_cases h : a = b <;> simp [h]

theorem map_observable {Z j : ℕ} (hj : start ≤ j) (rev : Bool) (s t : ℝ) :
    Observable (map (Z := Z) hj rev s t) :=
  localMap_observable rev (reservoirGraph Z j hj) (embed Z j hj) s t

theorem left_observable {Z j : ℕ} (hj : start ≤ j) (a : ℕ) (s u o v t : ℝ) :
    Observable (left (Z := Z) hj a s u o v t) := by
  unfold left
  exact observed_apply (map_observable hj false v t) (observed_apply (map_observable hj false o v)
    (observed_apply (map_observable hj false u o) (observed_apply (map_observable hj false s u)
      (observed_apply (map_observable hj false (laneExit j a) s) (observed_const (entrySet hj))))))

theorem right_observable {Z j : ℕ} (hj : start ≤ j) (b : ℕ) (t : ℝ) :
    Observable (right (Z := Z) hj b t) := by
  unfold right
  exact observed_apply (map_observable hj true t (laneEntry j b)) (observed_const (entrySet hj))

theorem meets_measurable {Z j : ℕ} (hj : start ≤ j) (a b : ℕ) (s u o v t : ℝ) :
    MeasurableSet {ω | Meets (Z := Z) hj a b s u o v t ω} := by
  have hobs := observed_adapt (left_observable (Z := Z) hj a s u o v t)
    (fun _ => right_observable (Z := Z) hj b t)
  exact observed_map hobs (fun p => decide (¬Disjoint p.1 p.2)) true |>.congr
    (by ext ω; simp [Meets,Function.comp_apply])

/-- A measurable finite gate family gives a measurable filtered roster. -/
theorem observed_filter_image {Ω I A : Type} [MeasurableSpace Ω] [Fintype I]
    (f : I → A) (gate : I → Ω → Prop) (hg : ∀ i, MeasurableSet {ω | gate i ω}) :
    Observable (fun ω => ((Finset.univ : Finset I).filter (fun i => gate i ω)).image f) := by
  have hbit (i : I) : Observable (fun ω => decide (gate i ω)) := by
    intro b
    cases b
    · convert (hg i).compl using 1
      ext ω
      simp
    · simpa only [decide_eq_true_eq] using hg i
  have hh := observed_map (observed_family hbit)
    (fun b : I → Bool => ((Finset.univ : Finset I).filter (fun i => b i = true)).image f)
  convert hh using 1
  funext ω
  change _ = ((Finset.univ : Finset I).filter (fun i => decide (gate i ω) = true)).image f
  congr 1
  ext i
  simp

end
end PS.ClockRestrictedObservable
