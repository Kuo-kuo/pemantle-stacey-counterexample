import PS.Concrete

open Finset
open scoped Classical
noncomputable section
namespace PS.Concrete
open Arms Drift

def plannedLength (n : ℕ → ℕ) (j₀ t j : ℕ) : ℕ :=
  if j = 0 then 9*t else if j₀ ≤ j then 10*n j+1 else 0

def plannedExtra (n : ℕ → ℕ) (j₀ Z j : ℕ) : ℕ :=
  if j = 0 then Z else if j₀ ≤ j then Scale.mass (n j)-1 else 0

def plannedScale (n : ℕ → ℕ) (j₀ t j : ℕ) : ℕ :=
  if j = 0 then t else if j₀ ≤ j then n j else j

/-- The exact lengths, trap sizes and indexing from ONE_ARM §2. -/
def plan (n : ℕ → ℕ) (j₀ Z t : ℕ) (inside : Graph) : Plan :=
  ⟨plannedLength n j₀ t,plannedExtra n j₀ Z,inside⟩

theorem critical_planned (n : ℕ → ℕ) (j₀ Z t : ℕ) (inside : Graph)
    (ht : 1 ≤ t) (hsize : concreteLog Z 0 * ((Z:ℝ)+1) + 1 ≤ 250*t)
    (hn : ∀ j, j₀ ≤ j → j ≤ n j ∧ 10000 ≤ n j)
    (hdeg : ∀ i x, 0 < plannedLength n j₀ t i → trap (plan n j₀ Z t inside) i x →
      ∃ S : Finset ℕ, S.card ≤ (if i = 0 then Z else 2*⌈Real.exp 1000⌉₊) ∧
        ∀ y, trap (plan n j₀ Z t inside) i y → inside.Adj x y → y ∈ S) :
    mu ∈ critical (graph (plan n j₀ Z t inside)) := by
  let P := plan n j₀ Z t inside
  apply critical_of_planned_caps P (plannedScale n j₀ t) Z
  · simp [P,plan,plannedLength,plannedScale]
  · simpa [plannedScale] using ht
  · simp [P,plan,plannedExtra]
  · simpa [plannedScale] using hsize
  · intro i hi
    change plannedLength n j₀ t i = 0 at hi
    change plannedExtra n j₀ Z i = 0
    by_cases h₀ : i = 0
    · simp [plannedLength,h₀] at hi
      omega
    · by_cases hj : j₀ ≤ i
      · simp [plannedLength,h₀,hj] at hi
      · simp [plannedExtra,h₀,hj]
  · intro i
    unfold plannedScale
    split
    · rename_i he
      rw [he]
      exact Nat.zero_le _
    · split
      · rename_i hj
        exact (hn i hj).1
      · exact le_rfl
  · intro i hi hl
    change 0 < plannedLength n j₀ t i at hl
    have hj : j₀ ≤ i := by
      by_contra hj
      simp [plannedLength,hi,hj] at hl
    have hni := (hn i hj).2
    simp only [P,plan,plannedLength,plannedExtra,plannedScale,if_neg hi,if_pos hj]
    refine ⟨by omega,hni,?_⟩
    unfold Scale.mass
    omega
  · exact hdeg

end PS.Concrete
