import PS.ClockGroupedObservations
import PS.ClockCountCard
import PS.ClockGridLaw

/-! Independent finite grid observations of windows whose clock-time
regions do not intersect. All arrays are observed within one common
finite product classification. -/
namespace PS.ClockGridWindows
open Finset Set MeasureTheory ProbabilityTheory ClockSpace ClockCountSum
open scoped ENNReal NNReal Classical
noncomputable section

variable {W J I : Type} [Fintype W] [Fintype J] [Fintype I]

def arrayCounts (c : W → I → Clock) (s t : W → J → ℝ) (N : ℕ)
    (w : W) (ω : Sample) (j : J) (i : I) : ℕ :=
  soundCount (fun p : W × (J × I) => c p.1 p.2.2)
    (fun p => s p.1 p.2.1) (fun p => t p.1 p.2.1) N (w,(j,i)) ω

theorem independent_arrayCounts (r : ℝ≥0) (c : W → I → Clock) (s t : W → J → ℝ)
    (N : ℕ)
    (hd : ∀ p q : W × (J × I), p ≠ q → c p.1 p.2.2 = c q.1 q.2.2 →
      Disjoint (Ioc (s p.1 p.2.1) (t p.1 p.2.1)) (Ioc (s q.1 q.2.1) (t q.1 q.2.1)))
    (hs : ∀ w j, 0 ≤ s w j) (hN : ∀ w j, t w j ≤ N) :
    iIndepFun (arrayCounts c s t N) (law r) := by
  let X := soundCount (fun p : W × (J × I) => c p.1 p.2.2)
    (fun p => s p.1 p.2.1) (fun p => t p.1 p.2.1) N
  have hm (p : W × (J × I)) : Measurable (X p) := measurable_soundCount hd N p
  have hi : iIndepFun X (law r) := independent_soundCounts hd r N
    (fun p => hs p.1 p.2.1) (fun p => hN p.1 p.2.1)
  let S (w : W) : Finset (W × (J × I)) := univ.filter (fun p => p.1 = w)
  have hS (w v : W) (h : w ≠ v) : Disjoint (S w) (S v) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact h ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
  let g (w : W) (x : S w → ℕ) (j : J) (i : I) := x ⟨(w,(j,i)),by simp [S]⟩
  exact ClockGroupedObservations.independent_grouped hm hi S hS g

theorem arrayCounts_ae_local (r : ℝ≥0) (c : W → I → Clock) (s t : W → J → ℝ)
    (N : ℕ)
    (hd : ∀ p q : W × (J × I), p ≠ q → c p.1 p.2.2 = c q.1 q.2.2 →
      Disjoint (Ioc (s p.1 p.2.1) (t p.1 p.2.1)) (Ioc (s q.1 q.2.1) (t q.1 q.2.1)))
    (hs : ∀ w j, 0 ≤ s w j) (hN : ∀ w j, t w j ≤ N) (w : W) :
    arrayCounts c s t N w =ᵐ[law r] ClockGridLaw.gridRead (c w) (s w) (t w) N := by
  have hloc (p q : J × I) (hpq : p ≠ q) (he : c w p.2 = c w q.2) :
      Disjoint (Ioc (s w p.1) (t w p.1)) (Ioc (s w q.1) (t w q.1)) :=
    hd (w,p) (w,q) (fun h => hpq (congrArg Prod.snd h)) he
  have h₁ := ClockCountCard.ae_soundCount_card hd r N
    (fun p => hs p.1 p.2.1) (fun p => hN p.1 p.2.1)
  have h₂ := ClockCountCard.ae_soundCount_card hloc r N
    (fun p => hs w p.1) (fun p => hN w p.1)
  filter_upwards [h₁,h₂] with ω hω hg
  funext j i
  exact (hω (w,(j,i))).trans (hg (j,i)).symm

theorem independent_gridRead (r : ℝ≥0) (c : W → I → Clock) (s t : W → J → ℝ)
    (N : ℕ)
    (hd : ∀ p q : W × (J × I), p ≠ q → c p.1 p.2.2 = c q.1 q.2.2 →
      Disjoint (Ioc (s p.1 p.2.1) (t p.1 p.2.1)) (Ioc (s q.1 q.2.1) (t q.1 q.2.1)))
    (hs : ∀ w j, 0 ≤ s w j) (hN : ∀ w j, t w j ≤ N) :
    iIndepFun (fun w => ClockGridLaw.gridRead (c w) (s w) (t w) N) (law r) :=
  (independent_arrayCounts r c s t N hd hs hN).congr (arrayCounts_ae_local r c s t N hd hs hN)

end
end PS.ClockGridWindows
