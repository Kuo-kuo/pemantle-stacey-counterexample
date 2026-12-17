import PS.ClockActualWord
import PS.ClockDyadicCounts
import PS.ClockGridDecode

/-! Exact probability of the chronological label word on the shared
Harris space. Counts, sorting, and limiting probabilities all refer to
the same sample. This proof uses a.e. stabilization of deterministic
grids. -/
namespace PS.ClockChronologicalLaw
open Set Finset MeasureTheory ProbabilityTheory Filter
open ClockSpace ClockGridLaw ClockSimpleBins ClockDyadicCounts ClockWordApprox
open ClockGridLimit ClockGridDecode ClockActualWord ClockCountSum
open scoped NNReal ENNReal Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def IsSchedule (labels : I → Clock) (t : ℝ) (ω : Sample) (w : List (ℝ × I)) : Prop :=
  w.Pairwise (fun p q => p.1 < q.1) ∧
    (∀ p ∈ w, p.1 ∈ Ioc (0:ℝ) t) ∧
    ∀ x i, x ∈ Ioc (0:ℝ) t →
      ((x,i) ∈ w ↔ x ∈ Set.range (fun k => mark (labels i) k ω))

def timedWord (labels : I → Clock) (t : ℝ) (ω : Sample) : List (ℝ × I) :=
  if h : ∃ w, IsSchedule labels t ω w then h.choose else []

theorem ae_timedWord (r : ℝ≥0) (labels : I → Clock) (hinj : Function.Injective labels) (t : ℝ) :
    ∀ᵐ ω ∂law r, IsSchedule labels t ω (timedWord labels t ω) := by
  filter_upwards [ae_schedule r labels hinj t] with ω hω
  have h : ∃ w, IsSchedule labels t ω w := hω
  rw [timedWord, dif_pos h]
  exact h.choose_spec

def stabilized (E : ℕ → Set Sample) : Set Sample := ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), E n

theorem stabilized_measurable (E : ℕ → Set Sample) (hE : ∀ n, MeasurableSet (E n)) :
    MeasurableSet (stabilized E) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => hE n

theorem stabilized_iff {E : ℕ → Set Sample} {ω : Sample} {P : Prop}
    (h : ∀ᶠ n : ℕ in atTop, ω ∈ E n ↔ P) :
    ω ∈ stabilized E ↔ P := by
  rw [Filter.eventually_atTop] at h
  obtain ⟨a,ha⟩ := h
  simp only [stabilized, mem_iUnion, mem_iInter]
  exact ⟨fun ⟨b,hb⟩ => (ha (max a b) (le_max_left _ _)).mp (hb (max a b) (le_max_right _ _)),
    fun hp => ⟨a, fun n hn => (ha n hn).2 hp⟩⟩

def approxWordEvent (labels : I → Clock) (t : ℝ) (N : ℕ) {k : ℕ}
    (w : Fin k → I) (n : ℕ) : Set Sample :=
  gridRead labels (left t : Fin (2^n) → ℝ) (right t) N ⁻¹' wordSet w gridOrder

def approxLenEvent (labels : I → Clock) (t : ℝ) (N k n : ℕ) : Set Sample :=
  gridRead labels (left t : Fin (2^n) → ℝ) (right t) N ⁻¹' lenSet (Fin (2^n)) I k

theorem chronological_word_factor (r : ℝ≥0) (labels : I → Clock) (hinj : Function.Injective labels)
    (t : ℝ) (ht : 0 < t) (N : ℕ) (hN : t ≤ N)
    (hρ : 0 < total (fun i => rate r (labels i))) {k : ℕ} (w : Fin k → I) :
    law r {ω | (timedWord labels t ω).map Prod.snd = List.ofFn w} =
      (∏ i, labelWeight (fun a => rate r (labels a)) (w i)) *
      law r {ω | (timedWord labels t ω).length = k} := by
  let E := approxWordEvent labels t N w
  let L := approxLenEvent labels t N k
  have hm (n : ℕ) : Measurable (gridRead labels (left t : Fin (2^n) → ℝ) (right t) N) :=
    measurable_gridRead labels (left t) (right t) N
      (fun _ _ h => bin_disjoint t ht h) hinj
  have hEm (n : ℕ) : MeasurableSet (E n) :=
    hm n ((wordSet w (gridOrder (J := Fin (2^n)))).to_countable.measurableSet)
  have hLm (n : ℕ) : MeasurableSet (L n) :=
    hm n ((lenSet (Fin (2^n)) I k).to_countable.measurableSet)
  have ha : ∀ᵐ ω ∂law r, ∀ n : ℕ, ∀ v : List (ℝ × I),
      v.Pairwise (fun p q => p.1 < q.1) →
      (∀ x i, x ∈ Ioc (0:ℝ) t → ((x,i) ∈ v ↔ x ∈ Set.range (fun p => mark (labels i) p ω))) →
      gridRead labels (left t : Fin (2^n) → ℝ) (right t) N ω = listCounts (binStamps t (2^n) v) :=
    ae_all_iff.2 (fun n => grid_card r labels hinj t ht N hN (2^n))
  have hlim : ∀ᵐ ω ∂law r, ∀ᶠ n : ℕ in atTop,
      (ω ∈ E n ↔ (timedWord labels t ω).map Prod.snd = List.ofFn w) ∧
      (ω ∈ L n ↔ (timedWord labels t ω).length = k) := by
    filter_upwards [ha,ae_timedWord r labels hinj t] with ω hω hw
    filter_upwards [eventual_dyadic_memberships t ht _ hw.1 hw.2.1 w] with n hn
    have hg := hω n _ hw.1 hw.2.2
    simpa only [E,L,approxWordEvent,approxLenEvent,Set.mem_preimage,hg] using And.intro hn.2 hn.1
  have hEeq : stabilized E =ᵐ[law r] {ω | (timedWord labels t ω).map Prod.snd = List.ofFn w} :=
    hlim.mono fun ω hω => propext (stabilized_iff (hω.mono fun _ => And.left))
  have hLeq : stabilized L =ᵐ[law r] {ω | (timedWord labels t ω).length = k} :=
    hlim.mono fun ω hω => propext (stabilized_iff (hω.mono fun _ => And.right))
  have hE' : ∀ᵐ ω ∂law r, ∀ᶠ n : ℕ in atTop, ω ∈ E n ↔ ω ∈ stabilized E := by
    filter_upwards [hlim,hEeq] with ω hω he
    exact hω.mono (fun _ h => h.1.trans (iff_of_eq he.symm))
  have hL' : ∀ᵐ ω ∂law r, ∀ᶠ n : ℕ in atTop, ω ∈ L n ↔ ω ∈ stabilized L := by
    filter_upwards [hlim,hLeq] with ω hω hl
    exact hω.mono (fun _ h => h.2.trans (iff_of_eq hl.symm))
  rw [← measure_congr hEeq, ← measure_congr hLeq]
  exact actual_word_factor_limit r labels hinj
    (J := fun n => Fin (2^n)) (fun _ => left t) (fun _ => right t) (fun _ => N)
    (fun _ _ _ h => bin_disjoint t ht h) (fun _ => left_nonneg t ht.le)
    (fun _ => left_le_right t ht.le) (fun _ j => (right_le_horizon t ht.le j).trans hN)
    hρ w (fun _ => gridOrder) _ _ (stabilized_measurable _ hEm) (stabilized_measurable _ hLm) hE' hL'

end
end PS.ClockChronologicalLaw
