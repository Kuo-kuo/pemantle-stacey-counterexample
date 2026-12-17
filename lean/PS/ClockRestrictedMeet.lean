import PS.ClockRestrictedBridge
import PS.ClockReservoirLocal

namespace PS.ClockRestrictedMeet
open Set MeasureTheory Filter
open ClockSpace ClockBridgePathSound ClockConcreteReservoir ClockReservoirLocal
  ClockActualReservoir ExpanderThreshold
open scoped NNReal Classical
noncomputable section

abbrev map {Z j : ℕ} (hj : start ≤ j) (rev : Bool) :=
  localMap rev (reservoirGraph Z j hj) (embed Z j hj)

def left {Z j : ℕ} (hj : start ≤ j) (a : ℕ) (s u o v t : ℝ)
    (ω : Sample) : Finset (Reservoir j) :=
  map (Z := Z) hj false v t ω (map (Z := Z) hj false o v ω
    (map (Z := Z) hj false u o ω (map (Z := Z) hj false s u ω
      (map (Z := Z) hj false (laneExit j a) s ω (entrySet hj)))))

def right {Z j : ℕ} (hj : start ≤ j) (b : ℕ) (t : ℝ)
    (ω : Sample) : Finset (Reservoir j) :=
  map (Z := Z) hj true t (laneEntry j b) ω (entrySet hj)

def Meets {Z j : ℕ} (hj : start ≤ j) (a b : ℕ) (s u o v t : ℝ)
    (ω : Sample) : Prop :=
  ¬Disjoint (left (Z := Z) hj a s u o v t ω) (right (Z := Z) hj b t ω)

theorem meets_congr {Z j : ℕ} (hj : start ≤ j) (a b : ℕ) {s u o v t : ℝ} {ω ω' : Sample}
    (ha : laneExit j a ≤ s) (hs : s ≤ u) (hu : u ≤ o) (ho : o ≤ v) (hv : v ≤ t)
    (ht : t ≤ laneEntry j b)
    (h : AgreeOn (scope (clockLabels (embed Z j hj)) (laneExit j a) (laneEntry j b)) ω ω') :
    Meets (Z := Z) hj a b s u o v t ω ↔ Meets (Z := Z) hj a b s u o v t ω' := by
  have eq (rev : Bool) {x y : ℝ} (hx : laneExit j a ≤ x) (hy : y ≤ laneEntry j b) :
      map (Z := Z) hj rev x y ω = map (Z := Z) hj rev x y ω' := by
    have hsub : scope (clockLabels (embed Z j hj)) x y ⊆
        scope (clockLabels (embed Z j hj)) (laneExit j a) (laneEntry j b) := by
      rintro z ⟨hl,hlo,hhi⟩
      exact ⟨hl,hx.trans_lt hlo,hhi.trans hy⟩
    exact localMap_congr rev _ _ _ _ (agree_mono hsub h)
  have h₁ := eq false (x := laneExit j a) (y := s) le_rfl (hs.trans (hu.trans (ho.trans (hv.trans ht))))
  have h₂ := eq false (x := s) (y := u) ha (hu.trans (ho.trans (hv.trans ht)))
  have h₃ := eq false (x := u) (y := o) (ha.trans hs) (ho.trans (hv.trans ht))
  have h₄ := eq false (x := o) (y := v) (ha.trans (hs.trans hu)) (hv.trans ht)
  have h₅ := eq false (x := v) (y := t) (ha.trans (hs.trans (hu.trans ho))) ht
  have h₆ := eq true (x := t) (y := laneEntry j b) (ha.trans (hs.trans (hu.trans (ho.trans hv)))) le_rfl
  simp only [Meets,left,right,h₁,h₂,h₃,h₄,h₅,h₆]

theorem meets_actual {Z j : ℕ} (hj : start ≤ j) (a b : ℕ) {s u o v t : ℝ}
    (ha : laneExit j a ≤ s) (hs : s ≤ u) (hu : u ≤ o) (ho : o ≤ v) (hv : v ≤ t) :
    ∀ᵐ ω ∂law Certificates.positiveRate,
      Meets (Z := Z) hj a b s u o v t ω ↔
      ¬ Disjoint
        (middle (Z := Z) hj s u o v t ω
          (forward (Z := Z) hj (laneExit j a) s ω (entrySet hj)))
        (backward (Z := Z) hj t (laneEntry j b) ω (entrySet hj)) := by
  have hz : 0 ≤ laneExit j a := by
    unfold laneExit
    exact add_nonneg (add_nonneg (Nat.cast_nonneg _) (Certificates.radius_nonneg _)) (Nat.cast_nonneg _)
  have h₁ := hz.trans ha
  have h₂ := h₁.trans hs
  have h₃ := h₂.trans hu
  have h₄ := h₃.trans ho
  have h₅ := h₄.trans hv
  let G := reservoirGraph Z j hj
  let e := embed Z j hj
  filter_upwards [localMap_ae Certificates.positiveRate false G e (t := s) hz,
    localMap_ae Certificates.positiveRate false G e (t := u) h₁,
    localMap_ae Certificates.positiveRate false G e (t := o) h₂,
    localMap_ae Certificates.positiveRate false G e (t := v) h₃,
    localMap_ae Certificates.positiveRate false G e (t := t) h₄,
    localMap_ae Certificates.positiveRate true G e (t := laneEntry j b) h₅] with ω f g h i k l
  change ¬ Disjoint (map hj false v t ω (map hj false o v ω (map hj false u o ω
    (map hj false s u ω (map hj false (laneExit j a) s ω (entrySet hj))))))
    (map hj true t (laneEntry j b) ω (entrySet hj)) ↔ _
  change map (Z := Z) hj false (laneExit j a) s ω = _ at f
  change map (Z := Z) hj false s u ω = _ at g
  change map (Z := Z) hj false u o ω = _ at h
  change map (Z := Z) hj false o v ω = _ at i
  change map (Z := Z) hj false v t ω = _ at k
  change map (Z := Z) hj true t (laneEntry j b) ω = _ at l
  rw [f,g,h,i,k,l]
  rfl

end
end PS.ClockRestrictedMeet
