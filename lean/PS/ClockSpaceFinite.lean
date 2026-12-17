import PS.ClockSpace
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.Floor.Semiring

/-! On the common mark space, a single clock has finitely many marks in
every bounded time horizon, simultaneously for all clocks and horizons. -/
namespace PS.ClockSpaceFinite
open PS.ClockSpace Set MeasureTheory
open scoped NNReal

theorem clock_finite {ω : Sample}
    (hω : ∀ (i : Clock × ℕ) (k : ℕ), (ω i).2 k ∈ Ioo (0:ℝ) 1)
    (a : Clock) (t : ℝ) :
    ((Set.range fun i => mark a i ω) ∩ Ioc (0:ℝ) t).Finite := by
  classical
  let B : ℕ := ⌈t⌉₊
  let K : ℕ := (Finset.range (B+1)).sup (fun j => (ω (a,j)).1)
  let C := ((Finset.range (B+1)).product (Finset.range K)).image
    (fun jk => mark a (Nat.pair jk.1 jk.2) ω)
  apply C.finite_toSet.subset
  rintro v ⟨⟨i,rfl⟩,hi⟩
  have hactive : i.unpair.2 < (ω (a,i.unpair.1)).1 := by
    by_contra hn
    simp [mark, hn] at hi
  have hjlt : (i.unpair.1 : ℝ) < t := by
    have hl := (hω (a,i.unpair.1) i.unpair.2).1
    have hle := hi.2
    change mark a i ω ≤ t at hle
    rw [show mark a i ω = (i.unpair.1 : ℝ) + (ω (a,i.unpair.1)).2 i.unpair.2 by simp [mark,hactive]] at hle
    linarith
  have hj : i.unpair.1 ∈ Finset.range (B+1) := by
    apply Finset.mem_range.mpr
    have hab : (i.unpair.1 : ℝ) ≤ B := hjlt.le.trans (Nat.le_ceil t)
    exact Nat.lt_succ_of_le (by exact_mod_cast hab)
  have hk : i.unpair.2 ∈ Finset.range K :=
    Finset.mem_range.mpr (hactive.trans_le (Finset.le_sup (f := fun j => (ω (a,j)).1) hj))
  exact Finset.mem_image.mpr ⟨i.unpair, Finset.mem_product.mpr ⟨hj,hk⟩, by rw [Nat.pair_unpair]⟩

theorem ae_clock_finite (r : ℝ≥0) :
    ∀ᵐ ω ∂law r, ∀ (a : Clock) (t : ℝ),
      ((Set.range fun i => mark a i ω) ∩ Ioc (0:ℝ) t).Finite :=
  (all_locations_inside r).mono fun _ h a t => clock_finite h a t

end PS.ClockSpaceFinite
