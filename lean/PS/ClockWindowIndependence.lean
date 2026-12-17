import PS.ClockGridWindows
import PS.ClockShiftedWord

/-! The actual chronological words on disjoint clock-time regions are
jointly independent. Regions may overlap in time when their labels are
different. This is a limit of independent observations on one common
refinement, not a resampling of individual words. -/
namespace PS.ClockWindowIndependence
open Set Filter Finset MeasureTheory ProbabilityTheory
open ClockSpace ClockShiftedWord ClockGridLaw ClockWordApprox
open scoped ENNReal NNReal Classical
noncomputable section

variable {W I : Type} [Fintype W] [Fintype I] [DecidableEq I]

theorem independent_words [MeasurableSpace (List I)] (r : ℝ≥0)
    (labels : W → I → Clock) (hinj : ∀ w, Function.Injective (labels w))
    (s t : W → ℝ) (hs : ∀ w, 0 ≤ s w) (hst : ∀ w, s w < t w)
    (hd : ∀ w v, w ≠ v → ∀ i j, labels w i = labels v j →
      Disjoint (Ioc (s w) (t w)) (Ioc (s v) (t v))) :
    iIndepFun (fun w ω => (windowWord (labels w) (s w) (t w) ω).map Prod.snd) (law r) := by
  obtain ⟨N,hN⟩ : ∃ N : ℕ, ∀ w, t w ≤ N := by
    classical
    choose b hb using fun w => exists_nat_ge (t w)
    refine ⟨∑ w, b w, fun w => (hb w).trans ?_⟩
    exact_mod_cast (Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w))
  let lo (n : ℕ) (w : W) (k : Fin (2^n)) := leftShift (s w) (t w) k
  let up (n : ℕ) (w : W) (k : Fin (2^n)) := rightShift (s w) (t w) k
  let Y (w : W) (ω : Sample) := (windowWord (labels w) (s w) (t w) ω).map Prod.snd
  let Yn (n : ℕ) (w : W) (ω : Sample) := readCounts (gridRead (labels w) (lo n w) (up n w) N ω)
  have hds (n : ℕ) (p q : W × (Fin (2^n) × I)) (hpq : p ≠ q)
      (he : labels p.1 p.2.2 = labels q.1 q.2.2) :
      Disjoint (Ioc (lo n p.1 p.2.1) (up n p.1 p.2.1))
        (Ioc (lo n q.1 q.2.1) (up n q.1 q.2.1)) := by
    rcases p with ⟨w,k,i⟩
    rcases q with ⟨v,l,j⟩
    by_cases hw : w = v
    · subst v
      have hij := hinj w he
      change i = j at hij
      subst j
      exact shifted_disjoint (hst w) (fun hkl => hpq (by change k = l at hkl; subst l; rfl))
    · apply (hd w v hw i j he).mono <;> intro x hx
      · exact ⟨(leftShift_ge _ _ _ (hst w).le).trans_lt hx.1,
          hx.2.trans (rightShift_le _ _ _ (hst w).le)⟩
      · exact ⟨(leftShift_ge _ _ _ (hst v).le).trans_lt hx.1,
          hx.2.trans (rightShift_le _ _ _ (hst v).le)⟩
  have hlo (n : ℕ) (w : W) (j : Fin (2^n)) : 0 ≤ lo n w j :=
    (hs w).trans (leftShift_ge _ _ _ (hst w).le)
  have hup (n : ℕ) (w : W) (j : Fin (2^n)) : up n w j ≤ N :=
    (rightShift_le _ _ _ (hst w).le).trans (hN w)
  have hi (n : ℕ) : iIndepFun (Yn n) (law r) := by
    have h := ClockGridWindows.independent_gridRead r labels (lo n) (up n) N (hds n) (hlo n) (hup n)
    exact h.comp (fun _ => readCounts) (fun _ => measurable_of_countable _)
  refine ClockIndependenceLimit.independent_obs_stabilized (law r) Y Yn ?_ ?_ hi ?_
  · intro w A hA
    have he : Y w ⁻¹' A = ⋃ v : A, {ω | Y w ω = v.1} := by
      ext ω
      simp
    rw [he]
    exact NullMeasurableSet.iUnion (fun v =>
      nullMeasurable_shifted_wordFiber r (labels w) (hinj w) (hs w) (hst w) v.1)
  · intro n w
    apply (measurable_of_countable readCounts).comp
    exact measurable_gridRead _ _ _ N (fun j k h => shifted_disjoint (hst w) h) (hinj w)
  · intro w
    have hc := ae_all_iff.2 (fun n : ℕ =>
      grid_card_shifted r (labels w) (hinj w) (hs w) (hst w) N (hN w) (2^n))
    filter_upwards [hc,ae_windowWord r (labels w) (hinj w) (hs w)] with ω hω hword
    let v := windowWord (labels w) (s w) (t w) ω
    filter_upwards [dyadic_horizon_read (t w-s w) (sub_pos.mpr (hst w))
      (relativeWord (s w) v) (relative_sorted (s w) v hword.1)
      (relative_in_window v hword.2.1)] with n hn
    change readCounts (gridRead (labels w) (lo n w) (up n w) N ω) = v.map Prod.snd
    rw [show gridRead (labels w) (lo n w) (up n w) N ω =
        listCounts (binStamps (t w-s w) (2^n) (relativeWord (s w) v)) from hω n v hword,
      hn,relative_labels]

end
end PS.ClockWindowIndependence
