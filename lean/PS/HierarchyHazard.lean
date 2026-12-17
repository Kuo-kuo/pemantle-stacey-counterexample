import PS.HierarchyUniform

/-! Exact conversion of the Bernoulli sample count to the integer unsafe
set used by the concrete shortlist algorithm. -/
open Finset MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace PS.HierarchyHazard
open Recurrence

def unsafeAnchors {l : ℕ} (a : ℕ) (x : Fin l → Bool) : Finset ℕ :=
  (univ.filter fun i => x i = true).image (fun i => a + i.val)

theorem unsafe_count {l : ℕ} (a : ℕ) (x : Fin l → Bool) :
    ((unsafeAnchors a x).card : ℝ) = Safety.count x := by
  rw [unsafeAnchors, card_image_of_injective _ (fun i k h => Fin.ext (Nat.add_left_cancel h))]
  unfold Safety.count
  have he : (((univ.filter fun i => x i = true).card : ℕ) : ℝ) =
      ∑ _ ∈ (univ.filter fun i => x i = true), (1 : ℝ) := by simp
  rw [he, sum_filter]
  apply sum_congr rfl
  intro i _
  cases hi : x i <;> simp [hi, Safety.val]

theorem hazard_count {l j : ℕ} (hj : 0 < j) (a : ℕ) (x : Fin l → Bool) :
    l / j^2 < (unsafeAnchors a x).card ↔ (l:ℝ)/(j:ℝ)^2 < Safety.count x := by
  rw [← unsafe_count a x, Nat.div_lt_iff_lt_mul (pow_pos hj 2),
    div_lt_iff₀ (pow_pos (Nat.cast_pos.mpr hj) 2)]
  exact_mod_cast Iff.rfl

def observedUnsafe {Ω : Type*}
    (Y : (j : ℕ) → ℕ → Fin (B (j+1)) → Ω → Fin (L j) → Bool) :
    HierarchyUniform.Unsafe Ω :=
  fun j r i ω => unsafeAnchors (Hierarchy.childId j r i * L j) (Y j r i ω)

theorem observed_hazard {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Y : (j : ℕ) → ℕ → Fin (B (j+1)) → Ω → Fin (L j) → Bool)
    {j r : ℕ} {i : Fin (B (j+1))} (p : Fin (L j) → ℝ)
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1)
    (hu : ∀ k, p k ≤ 2*((((j+1:ℕ):ℝ))+2)/((((j+1:ℕ):ℝ))-1)^8)
    (hl : ∀ x, μ {ω | Y j r i ω = x} = ENNReal.ofReal (Safety.weight p x)) :
    Transfer.Hazard μ (j+1) (L j) (HierarchyUniform.hazard (observedUnsafe Y) j r i) :=
  ⟨p, Y j r i, hp, hu, hl, fun _ h =>
    (hazard_count (Nat.succ_pos j) _ _).mp h⟩

end PS.HierarchyHazard
