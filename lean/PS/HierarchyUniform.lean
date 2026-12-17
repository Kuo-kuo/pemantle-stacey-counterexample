import PS.Hierarchy

/-! Uniform block estimates avoid assuming that noncanonical choices of
the rosters commute with translations, even on a stationary clock space. -/
open Finset MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace PS.HierarchyUniform
open Hierarchy Recurrence

def blockBad {Ω : Type*} (D : Data Ω) (J d r : ℕ) : Set Ω :=
  {ω | Hierarchy.run D J d r ω = none}

def childBad {Ω : Type*} (D : Data Ω) (J d r : ℕ)
    (i : Fin (B (J+d+1))) : Set Ω :=
  blockBad D J d (childId (J+d) r i)

abbrev Unsafe (Ω : Type*) :=
  (j : ℕ) → ℕ → Fin (B (j+1)) → Ω → Finset ℕ

def hazard {Ω : Type*} (U : Unsafe Ω) (j r : ℕ) (i : Fin (B (j+1))) : Set Ω :=
  {ω | L j / (j+1)^2 < (U j r i ω).card}

def bridgeBad {Ω : Type*} (D : Data Ω) (U : Unsafe Ω) (J d r : ℕ)
    (i : Fin (B (J+d+1))) : Set Ω :=
  {ω | (∀ a, ω ∉ hazard U (J+d) r a) ∧
    BadLink (childRuns D J d r ω) (D.bridges (J+d) r (childRuns D J d r ω) ω) i}

theorem cover {Ω : Type*} (D : Data Ω) (U : Unsafe Ω) (J d r : ℕ) (hJ : 14000 ≤ J)
    {ω : Ω} (h : ω ∈ blockBad D J (d+1) r) :
    (∃ i k, i ≠ k ∧ ω ∈ childBad D J d r i ∧ ω ∈ childBad D J d r k) ∨
      (∃ i, ω ∈ hazard U (J+d) r i) ∨ ∃ i, ω ∈ bridgeBad D U J d r i := by
  by_cases hu : ∃ i, ω ∈ hazard U (J+d) r i
  · exact Or.inr (Or.inl hu)
  rcases run_cover D J d r ω hJ h with ⟨i, k, hn, hi, hk⟩ | ⟨i, hi⟩
  · exact Or.inl ⟨i, k, hn, hi, hk⟩
  · exact Or.inr (Or.inr ⟨i, fun a ha => hu ⟨a, ha⟩, hi⟩)

theorem bad_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (D : Data Ω) (U : Unsafe Ω) {J : ℕ}
    (hJ : 1000000000000 ≤ J)
    (hb : ∀ r, μ (blockBad D J 0 r) ≤ ENNReal.ofReal (budget J))
    (hi : ∀ d r i k, i ≠ k → μ (childBad D J d r i ∩ childBad D J d r k) =
      μ (childBad D J d r i) * μ (childBad D J d r k))
    (hh : ∀ d r i, Transfer.Hazard μ (J+d+1) (L (J+d)) (hazard U (J+d) r i))
    (hl : ∀ d r i, Transfer.Link μ (J+d+1) (bridgeBad D U J d r i)) :
    ∀ d r, μ (blockBad D J d r) ≤ ENNReal.ofReal (budget (J+d)) := by
  intro d
  induction d with
  | zero => exact hb
  | succ d ih =>
    intro r
    let j := J+d
    have hj : 14000 ≤ j := by dsimp [j]; omega
    have he := Union.parent_failure (μ:=μ) (j:=j) (n:=Count.level (j+1))
      (p:=budget j) (childBad D J d r) (hazard U j r) (bridgeBad D U J d r)
      (blockBad D J (d+1) r) (fun i => ih (childId j r i)) (hi d r)
      (fun i => by
        simpa only [Nat.cast_add, Nat.cast_one] using
          Transfer.hazard_bound (by omega : 10 ≤ j+1) (hh d r i))
      (fun i => Transfer.link_bound (by dsimp [j]; omega : 1000000000000 ≤ j+1) (hl d r i))
      (Real.exp_pos _).le (fun ω hω => cover D U J d r (by omega) hω)
    have hs := Recurrence.step hj (Count.level_upper (j+1))
      (Real.exp_pos _).le (le_refl (budget j))
    have hf := ENNReal.ofReal_le_ofReal (he.trans hs)
    rw [ENNReal.ofReal_toReal (measure_ne_top μ _)] at hf
    simpa only [j, Nat.add_assoc] using hf

theorem survival_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (D : Data Ω) (U : Unsafe Ω)
    (X : Survival.Path Ω) (v : ℕ) (ha : ∀ᵐ ω ∂μ, Survival.absorbing X ω)
    {J : ℕ} (hJ : 1000000000000 ≤ J)
    (hmBase : ∀ r, Observable (D.base r))
    (hmLink : ∀ j r C, Observable (D.bridges j r C))
    (hb : ∀ r, μ (blockBad D J 0 r) ≤ ENNReal.ofReal (budget J))
    (hi : ∀ d r i k, i ≠ k → μ (childBad D J d r i ∩ childBad D J d r k) =
      μ (childBad D J d r i) * μ (childBad D J d r k))
    (hh : ∀ d r i, Transfer.Hazard μ (J+d+1) (L (J+d)) (hazard U (J+d) r i))
    (hl : ∀ d r i, Transfer.Link μ (J+d+1) (bridgeBad D U J d r i))
    (R : Ω → ℕ → ℕ → Prop) (htrans : ∀ ω, Transitive (R ω))
    (hbaseSound : ∀ ω r, D.base r ω = true → Stitch.Chain (R ω) (interval J r))
    (hbridgeSound : ∀ ω d r x y, x < y →
      (x,y) ∈ D.bridges (J+d) r (childRuns D J d r ω) ω → R ω x y)
    (hreach : ∀ ω t, 0 < t → R ω 0 t → v ∈ X ω t) :
    ENNReal.ofReal (3/4) ≤ μ (Survival.recurrent (fun ω j => v ∈ X ω j)) ∧
    ENNReal.ofReal (3/4) ≤ μ (Survival.returns X v) ∧ ENNReal.ofReal (3/4) ≤ μ (Survival.alive X) := by
  have hbudget := bad_uniform D U hJ hb hi hh hl
  let good : ℕ → Set Ω := fun d => (blockBad D J d 0)ᶜ
  let roster : ℕ → Ω → Finset ℕ := fun d ω => anchors (Hierarchy.run D J d 0 ω)
  have hgood : ∀ d, MeasurableSet (good d) :=
    fun d => (observed_run D J hmBase hmLink d 0 none).compl
  have hn : ∀ d, μ (good d)ᶜ ≤ ENNReal.ofReal (Real.exp (-4*((J:ℝ)+d))) := by
    intro d
    simpa only [good, compl_compl, budget, Nat.cast_add] using hbudget d 0
  have hr := Survival.local_survival μ good hgood (by omega : 1 ≤ J) hn
    (fun d => L (J+d)) roster (fun ω j => v ∈ X ω j)
    (fun d => Survival.length_grows (J+d))
    (fun ω hω => run_zero D J ω hω)
    (fun d ω _ hω hzero => run_keep D J d ω hω hzero)
    (fun d ω hω => (Union.floor_dense (by omega : 14000 ≤ J) (Nat.le_add_right J d)).trans
      (Nat.mul_le_mul_left 2 (run_count D J d 0 ω hω)))
    (fun d ω _ hzero t hmem ht => hreach ω t ht
      (run_chain D J ω (htrans ω) (hbaseSound ω) (hbridgeSound ω) d 0 0 hzero t hmem ht))
  have hp := hr.trans (measure_mono (Survival.integer_returns X v))
  refine ⟨hr, hp, hp.trans (measure_mono_ae ?_)⟩
  filter_upwards [ha] with ω hω
  exact Survival.alive_of_returns X v ω hω

end PS.HierarchyUniform
