import PS.ClockPacketProjection
import PS.ClockPacketGate
import PS.ClockReverseReservoir

/-! One packet stores the gate support and both orientations of any
embedded reservoir subalphabet. It is one finite observation, not three
independent ones. -/
namespace PS.ClockPacketReservoir
open Set Finset Filter MeasureTheory ProbabilityTheory
open ClockSpace ClockShiftedWord ClockPacketProjection ClockActualReservoir ClockReverseReservoir
open scoped NNReal ENNReal Classical
noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

def projectedLabels {A : Type} [Fintype A] (e : A ↪ I) (w : List I) : List A :=
  w.filterMap (prelabel e)

theorem project_labels {A : Type} [Fintype A] (e : A ↪ I) (w : List (ℝ × I)) :
    (project e w).map Prod.snd = projectedLabels e (w.map Prod.snd) := by
  rw [project,projectedLabels,List.map_filterMap,List.filterMap_map]
  congr 1
  funext p
  cases h : prelabel e p.2 <;> simp [h,Function.comp_def]

abbrev Packet (I V : Type) := Finset I × (HarrisWindow.SharedMap V × HarrisWindow.SharedMap V)

def decode (G : SimpleGraph V) (e : HarrisWindow.Label V ↪ I) (w : List I) : Packet I V :=
  let l := projectedLabels e w
  (w.toFinset,HarrisWindow.applyWord G l,HarrisWindow.applyWord G (turn l))

theorem actual_packet_maps (r : ℝ≥0) (labels : I → Clock) (hinj : Function.Injective labels)
    (G : SimpleGraph V) (e : V ↪ ℕ) (sub : HarrisWindow.Label V ↪ I)
    (hsub : labels ∘ sub = clockLabels e) {s t : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ ω ∂law r,
      decode G sub ((windowWord labels s t ω).map Prod.snd) =
        (((windowWord labels s t ω).map Prod.snd).toFinset,
          actualMap G e s t ω,reverseActualMap G e s t ω) := by
  filter_upwards [actual_packet_projection r labels hinj sub (t := t) hs] with ω hω
  have hh := congrArg (List.map Prod.snd) hω
  rw [project_labels,hsub] at hh
  simp [decode, hh, actualMap, reverseActualMap, reverseLabelsIn, labelsIn]

theorem actual_packet_forward (r : ℝ≥0) (labels : I → Clock)
    (hinj : Function.Injective labels) (G : SimpleGraph V) (e : V ↪ ℕ)
    (sub : HarrisWindow.Label V ↪ I) (hsub : labels ∘ sub = clockLabels e)
    {s t : ℝ} (hs : 0 ≤ s) :
    (fun ω => (decode G sub ((windowWord labels s t ω).map Prod.snd)).2.1) =ᵐ[law r]
      actualMap G e s t :=
  (actual_packet_maps r labels hinj G e sub hsub hs).mono fun _ h => congrArg (fun p => p.2.1) h

theorem actual_packet_backward (r : ℝ≥0) (labels : I → Clock)
    (hinj : Function.Injective labels) (G : SimpleGraph V) (e : V ↪ ℕ)
    (sub : HarrisWindow.Label V ↪ I) (hsub : labels ∘ sub = clockLabels e)
    {s t : ℝ} (hs : 0 ≤ s) :
    (fun ω => (decode G sub ((windowWord labels s t ω).map Prod.snd)).2.2) =ᵐ[law r]
      reverseActualMap G e s t :=
  (actual_packet_maps r labels hinj G e sub hsub hs).mono fun _ h => congrArg (fun p => p.2.2) h

end
end PS.ClockPacketReservoir
