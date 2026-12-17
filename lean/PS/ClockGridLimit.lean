import PS.ClockGridLaw
import PS.ClockEventMix

/-! Pass the verified finite-grid word factor through almost-sure
stabilization. The two limiting sets are the actual word event and
the event of its length; only their eventual identification is needed. -/
namespace PS.ClockGridLimit
open Set Filter MeasureTheory ClockSpace ClockSimpleBins ClockGridLaw
open scoped NNReal ENNReal Topology Classical
noncomputable section

variable {I : Type} [Fintype I]

def wordSet {J : Type} {k : ℕ} (w : Fin k → I)
    (e : ∀ B : Shapes J k, (B.1 : Type) ≃ Fin k) : Set (J → I → ℕ) :=
  ⋃ B : Shapes J k, {fun j => oneCount (onShape B.1 (labelOn w B (e B)) j)}

def lenSet (J : Type) (I : Type) (k : ℕ) : Set (J → I → ℕ) :=
  ⋃ B : Shapes J k, shapeEvent (I := I) B.1

theorem actual_word_factor_limit (r : ℝ≥0) (labels : I → Clock)
    (hinj : Function.Injective labels)
    {J : ℕ → Type} [∀ n, Fintype (J n)]
    (s t : ∀ n, J n → ℝ) (N : ℕ → ℕ)
    (hdis : ∀ n j k, j ≠ k → Disjoint (Ioc (s n j) (t n j)) (Ioc (s n k) (t n k)))
    (hs : ∀ n j, 0 ≤ s n j) (hst : ∀ n j, s n j ≤ t n j) (hN : ∀ n j, t n j ≤ N n)
    (hρ : 0 < total (fun i => rate r (labels i))) {k : ℕ} (w : Fin k → I)
    (e : ∀ n (B : Shapes (J n) k), (B.1 : Type) ≃ Fin k)
    (E L : Set Sample) (hE : MeasurableSet E) (hL : MeasurableSet L)
    (he : ∀ᵐ ω ∂law r, ∀ᶠ n in atTop,
      gridRead labels (s n) (t n) (N n) ω ∈ wordSet w (e n) ↔ ω ∈ E)
    (hl : ∀ᵐ ω ∂law r, ∀ᶠ n in atTop,
      gridRead labels (s n) (t n) (N n) ω ∈ lenSet (J n) I k ↔ ω ∈ L) :
    law r E = (∏ i, labelWeight (fun a => rate r (labels a)) (w i)) * law r L := by
  let En (n : ℕ) : Set Sample := gridRead labels (s n) (t n) (N n) ⁻¹' wordSet w (e n)
  let Ln (n : ℕ) : Set Sample := gridRead labels (s n) (t n) (N n) ⁻¹' lenSet (J n) I k
  have hEn (n : ℕ) : MeasurableSet (En n) :=
    (measurable_gridRead labels (s n) (t n) (N n) (hdis n) hinj)
      (wordSet w (e n)).to_countable.measurableSet
  have hLn (n : ℕ) : MeasurableSet (Ln n) :=
    (measurable_gridRead labels (s n) (t n) (N n) (hdis n) hinj)
      (lenSet (J n) I k).to_countable.measurableSet
  have hq : (∏ i, labelWeight (fun a => rate r (labels a)) (w i)) ≠ ∞ :=
    ENNReal.prod_ne_top (by simp [labelWeight])
  exact ClockEventMix.stabilized_factor (law r) E L En Ln hE hL hEn hLn he hl _ hq
    (fun n => actual_word_factor r labels (s n) (t n) (N n) (hdis n) hinj
      (hs n) (hst n) (hN n) hρ w (e n))

end
end PS.ClockGridLimit
