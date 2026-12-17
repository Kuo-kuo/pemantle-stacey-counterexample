import PS.Timeline
import PS.Union
import PS.Safety
/-! Transfer from finite clock observations to events on one probability
space. Different links may use different observations of the same outcome. -/
open MeasureTheory Real Finset
open scoped NNReal ENNReal Classical
noncomputable section
namespace PS.Transfer
open Timeline Fresh Count Jump Scale Recurrence Survival
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω}
variable {β : Type} [Fintype β]

theorem observe (sample : Ω → β) (w : β → ℝ) {r : ℝ}
    (hw : ∀ x, 0 ≤ w x) (h : ∀ x, μ (E ∩ {ω | sample ω = x}) ≤ ENNReal.ofReal (w x))
    (hr : ∑ x, w x ≤ r) : μ E ≤ ENNReal.ofReal r := by
  have hsub : E ⊆ ⋃ x, E ∩ {ω | sample ω = x} :=
    fun ω he => Set.mem_iUnion.mpr ⟨sample ω,he,rfl⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le μ _).trans ?_)
  refine (sum_le_sum (fun x _ => h x)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hw x)]
  exact ENNReal.ofReal_le_ofReal hr

variable {I : Type} {D : I → Type} {V : Type}
theorem first_nonneg (m : ℕ) (X : ℕ → Probe D V) (F : Pay D V)
    (h : ∀ i A x, 0 ≤ F i A x) (x : World D) : 0 ≤ first m X F x := by
  induction m generalizing X F with
  | zero => exact zero_le_one
  | succ m ih =>
    rw [first]
    cases X 0 x with
    | none => exact ih _ (fun i => F (i+1)) (fun i => h _)
    | some A => exact h 0 A x

variable [Fintype I] [∀ i, Fintype (D i)] [Fintype V] [DecidableEq V]
variable {P : Law D} {G : SimpleGraph V} {c : ℝ≥0} {S : Set I} {j : ℕ}

theorem outcome_nonneg (v : V) (U : Option (At P G c S j)) (x : World D) :
    0 ≤ outcome v U x := by
  cases U with
  | none => exact le_rfl
  | some U =>
    apply first_nonneg
    intro i A y
    apply first_nonneg
    intro k Z z
    simp only [test,chain,travel,Dual.miss]
    split <;> norm_num

/-- An observation of finitely many coordinates, and a witness that
a failed connection forces the scheduled test to fail. -/
inductive Link (μ : Measure Ω) (j : ℕ) (E : Set Ω) : Prop where
  | ofWindows {I V α : Type} {D : I → Type}
    [Fintype I] [∀ i, Fintype (D i)] [Fintype V] [DecidableEq V] [Fintype α]
    {P : Law D} {G : SimpleGraph V} {c : ℝ≥0} {d : ℝ} {S : Set I}
    (hm : Fintype.card V = mass (level j)) (hex : Expansion G d)
    (hd : exp 1000 ≤ d) (hc : (c:ℝ) = capacity V lam)
    (v : V) {Y : World D → α} (hy : Reads S Y)
    (choose : α → Option (At P G c S j))
    (fit : ∀ a U, choose a = some U → fits U)
    (sample : Ω → World D)
    (law : ∀ x, μ {ω | sample ω = x} = ENNReal.ofReal (wt P x))
    (sound : ∀ ω ∈ E, outcome v (choose (Y (sample ω))) (sample ω) = 1) : Link μ j E

theorem link_bound (hj : 1000000000000 ≤ j) (H : Link μ j E) :
    μ E ≤ ENNReal.ofReal (exp (-(level j:ℝ)/5)) := by
  cases H with
  | ofWindows hm hex hd hc v hy choose fit sample law sound =>
    refine observe sample _ ?_ ?_ (adaptive_bridge hj hm hex hd hc v hy choose fit)
    · intro x
      exact mul_nonneg (prod_nonneg fun i _ => Law.pos _ i _) (outcome_nonneg _ _ _)
    · intro x
      by_cases he : (E ∩ {ω | sample ω = x}).Nonempty
      · obtain ⟨ω,hω,hx⟩ := he
        change sample ω = x at hx
        subst x
        dsimp only
        rw [sound ω hω,mul_one,← law]
        exact measure_mono Set.inter_subset_right
      · rw [Set.not_nonempty_iff_eq_empty.mp he,measure_empty]
        exact zero_le _

def Hazard (μ : Measure Ω) (j l : ℕ) (E : Set Ω) : Prop :=
  ∃ (p : Fin l → ℝ) (sample : Ω → Fin l → Bool),
  (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ (∀ i, p i ≤ 2*((j:ℝ)+2)/((j:ℝ)-1)^8) ∧
  (∀ x, μ {ω | sample ω = x} = ENNReal.ofReal (Safety.weight p x)) ∧
  (∀ ω ∈ E, (l:ℝ)/(j:ℝ)^2 < Safety.count (sample ω))

theorem hazard_bound {l : ℕ} (hj : 10 ≤ j) (H : Hazard μ j l E) :
    μ E ≤ ENNReal.ofReal (exp (-(l:ℝ)/(2*(j:ℝ)^2))) := by
  obtain ⟨p,sample,hp,hu,law,sound⟩ := H
  refine observe sample _ ?_ ?_ (Safety.unsafe_tail hj p hp hu)
  · intro x
    split
    · exact prod_nonneg fun i _ => Star.bit_nonneg (hp i).1 (hp i).2 _
    · exact le_rfl
  · intro x
    split
    · rw [← law]
      exact measure_mono Set.inter_subset_right
    · rename_i h
      have hem : E ∩ {ω | sample ω = x} = ∅ := by
        apply Set.not_nonempty_iff_eq_empty.mp
        rintro ⟨ω,he,hx⟩
        exact h ((show sample ω = x from hx) ▸ sound ω he)
      simp [hem]

def Base (μ : Measure Ω) (l Z : ℕ) (δ : ℝ) (E : Set Ω) : Prop :=
  ∃ sample : Ω → Fin (l-1) → Star.Outcome Z,
  (∀ x, μ {ω | sample ω = x} = ENNReal.ofReal (∏ i, Star.weight lam δ (x i))) ∧
  (∀ ω ∈ E, ¬∀ i, Star.Good (sample ω i))

theorem base_bound (J : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ ∃ N : ℕ, ∀ Z ≥ N, ∀ E : Set Ω,
      Base μ (L J) Z δ E → (μ E).toReal ≤ Recurrence.budget J := by
  obtain ⟨δ,hδ,hu,N,hN⟩ := Star.base_failure J (L J)
  refine ⟨δ,hδ,hu,N,?_⟩
  intro Z hz A H
  obtain ⟨sample,law,sound⟩ := H
  have h : μ A ≤ ENNReal.ofReal (Recurrence.budget J) := by
    refine observe sample _ ?_ ?_ (hN Z hz)
    · intro x
      split
      · exact le_rfl
      · exact prod_nonneg fun i _ => Star.weight_nonneg (exp_pos _) hδ _
    · intro x
      split
      · rename_i h
        have hem : A ∩ {ω | sample ω = x} = ∅ := by
          apply Set.not_nonempty_iff_eq_empty.mp
          rintro ⟨ω,he,hx⟩
          exact sound ω he ((show sample ω = x from hx).symm ▸ h)
        simp [hem]
      · rw [← law]
        exact measure_mono Set.inter_subset_right
  simpa [ENNReal.toReal_ofReal (show 0 ≤ Recurrence.budget J from (exp_pos _).le)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

theorem survival [IsProbabilityMeasure μ] (X : Survival.Path Ω) (h : ℕ)
    (ha : ∀ᵐ ω ∂μ, absorbing X ω) {J : ℕ} (hJ : 1000000000000 ≤ J)
    (good : ℕ → Set Ω) (hg : ∀ j ≥ J, MeasurableSet (good j))
    (hb : (μ (good J)ᶜ).toReal ≤ Recurrence.budget J)
    (bad hazard bridge : (j : ℕ) → Fin (B (j+1)) → Set Ω)
    (hbad : ∀ j ≥ J, ∀ i, μ (bad j i) ≤ μ (good j)ᶜ)
    (hind : ∀ j ≥ J, ∀ i k, i ≠ k → μ (bad j i ∩ bad j k) = μ (bad j i) * μ (bad j k))
    (hs : ∀ j ≥ J, ∀ i, Hazard μ (j+1) (L j) (hazard j i))
    (hbridge : ∀ j ≥ J, ∀ i, Link μ (j+1) (bridge j i))
    (hcover : ∀ j ≥ J, ∀ ω ∈ (good (j+1))ᶜ, (∃ i k, i ≠ k ∧ ω ∈ bad j i ∧ ω ∈ bad j k) ∨
      (∃ i, ω ∈ hazard j i) ∨ (∃ i, ω ∈ bridge j i))
    (roster : ℕ → Ω → Finset ℕ)
    (base : ∀ ω ∈ good J, 0 ∈ roster J ω)
    (keep : ∀ j ≥ J, ∀ ω ∈ good j, ω ∈ good (j+1) → 0 ∈ roster j ω → 0 ∈ roster (j+1) ω)
    (count : ∀ j ≥ J, ∀ ω ∈ good j, PS.Union.floorCount J j ≤ (roster j ω).card)
    (link : ∀ j ≥ J, ∀ ω ∈ good j, 0 ∈ roster j ω → ∀ t ∈ roster j ω, 0 < t → h ∈ X ω t) :
    ENNReal.ofReal (3/4) ≤ μ (recurrent (fun ω j => h ∈ X ω j)) ∧
    ENNReal.ofReal (3/4) ≤ μ (returns X h) ∧ ENNReal.ofReal (3/4) ≤ μ (alive X) := by
  apply PS.Union.survival X h ha (by omega : 14000 ≤ J) good hg hb bad hazard bridge
    hbad hind _ _ hcover roster base keep count link
  · intro j hj i
    simpa only [Nat.cast_add,Nat.cast_one] using hazard_bound (by omega) (hs j hj i)
  · intro j hj i
    exact link_bound (by omega) (hbridge j hj i)

end PS.Transfer
