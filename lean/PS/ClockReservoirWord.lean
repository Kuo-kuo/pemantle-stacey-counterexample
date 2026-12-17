import PS.HarrisWindow
import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! Finite iid word atoms evaluated by the single shared Harris map. The
same word acts on all initial configurations, with no rationality assumption. -/
namespace PS.ClockReservoirWord
open MeasureTheory ProbabilityTheory Set Finset HarrisWindow
open scoped ENNReal NNReal Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def foldMap (G : SimpleGraph V) (M : SharedMap V) (w : List (Label V)) : SharedMap V :=
  w.foldl (fun N a => applyLabel G a ∘ N) M

theorem average_words (G : SimpleGraph V) (r : ℝ) (f : SharedMap V → ℝ)
    (n : ℕ) (M : SharedMap V) :
    (∑ w : Fin n → Label V, (∏ i, weight r (w i)) * f (foldMap G M (List.ofFn w))) =
      sharedAvg G r f n M := by
  induction n generalizing M with
  | zero =>
      have h (w : Fin 0 → Label V) : List.ofFn w = [] := rfl
      simp [h, foldMap, sharedAvg]
  | succ n ih =>
      let e := Fin.consEquiv (fun _ : Fin (n+1) => Label V)
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, sharedAvg]
      apply sum_congr rfl
      intro a _
      rw [← ih (applyLabel G a ∘ M),mul_sum]
      apply sum_congr rfl
      intro w _
      simp only [e,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
        List.ofFn_succ,foldMap,List.foldl_cons]
      ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def wordAtom (W : Ω → List (Label V)) {n : ℕ} (w : Fin n → Label V) : Set Ω :=
  {ω | W ω = List.ofFn w}

omit [Fintype V] [DecidableEq V] in
theorem listEmbedding_injective :
    Function.Injective (fun p : Σ n, Fin n → Label V => List.ofFn p.2) := by
  rintro ⟨n,w⟩ ⟨m,v⟩ he
  have hm : n = m := by simpa using congrArg List.length he
  subst m
  exact congrArg (Sigma.mk n) (List.ofFn_injective he)

/-- An atom of the shared random map is the disjoint union of all finite words
that evaluate to that same map. -/
def mapAtom (G : SimpleGraph V) (W : Ω → List (Label V)) (M : SharedMap V)
    (p : Σ n, Fin n → Label V) : Set Ω :=
  if applyWord G (List.ofFn p.2) = M then wordAtom W p.2 else ∅

omit [MeasurableSpace Ω] in
theorem mapAtom_disjoint (G : SimpleGraph V) (W : Ω → List (Label V)) (M : SharedMap V) :
    Pairwise (fun p q => Disjoint (mapAtom G W M p) (mapAtom G W M q)) := by
  intro p q h
  by_cases hp : applyWord G (List.ofFn p.2) = M <;>
    by_cases hq : applyWord G (List.ofFn q.2) = M
  · apply Set.disjoint_left.mpr
    intro ω hω hω'
    have he : W ω = List.ofFn p.2 := by simpa [mapAtom,hp,wordAtom] using hω
    have he' : W ω = List.ofFn q.2 := by simpa [mapAtom,hq,wordAtom] using hω'
    exact h (listEmbedding_injective (he.symm.trans he'))
  all_goals simp [mapAtom,hp,hq]

omit [MeasurableSpace Ω] in
theorem mapAtom_union (G : SimpleGraph V) (W : Ω → List (Label V)) (M : SharedMap V) :
    {ω | applyWord G (W ω) = M} = ⋃ p : Σ n, Fin n → Label V, mapAtom G W M p := by
  ext ω
  constructor
  · intro h
    have hep : List.ofFn (W ω).get = W ω := List.ofFn_get _
    exact Set.mem_iUnion.mpr ⟨⟨(W ω).length,(W ω).get⟩,by
      simp [mapAtom,wordAtom,hep,show applyWord G (W ω) = M from h]⟩
  · intro h
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp h
    by_cases he : applyWord G (List.ofFn p.2) = M
    · have hw : W ω = List.ofFn p.2 := by simpa [mapAtom,he,wordAtom] using hp
      change applyWord G (W ω) = M
      rw [hw]
      exact he
    · simp [mapAtom,he] at hp

/-- Mix actual iid word atoms over their Poisson lengths. -/
theorem shared_map_mass (G : SimpleGraph V) (r : ℝ)
    (hr : 0 ≤ r) (hc : 0 < Jump.capacity V r) (c t : ℝ≥0)
    (W : Ω → List (Label V))
    (hnull : ∀ n (w : Fin n → Label V), NullMeasurableSet (wordAtom W w) μ)
    (hmass : ∀ n (w : Fin n → Label V),
      μ (wordAtom W w) =
        ENNReal.ofReal (poissonPMFReal (c*t) n * ∏ i, weight r (w i)))
    (M : SharedMap V) :
    μ {ω | applyWord G (W ω) = M} = ENNReal.ofReal (mapMass G r c t M) := by
  have hNm (p : Σ n, Fin n → Label V) : NullMeasurableSet (mapAtom G W M p) μ := by
    unfold mapAtom
    split
    · exact hnull _ _
    · exact MeasurableSet.empty.nullMeasurableSet
  rw [mapAtom_union, measure_iUnion₀ (fun _ _ h => (mapAtom_disjoint G W M h).aedisjoint) hNm,
    ENNReal.tsum_sigma']
  have hblock (n : ℕ) :
      ∑' w : Fin n → Label V, μ (mapAtom G W M ⟨n,w⟩) =
        ENNReal.ofReal (poissonPMFReal (c*t) n *
          sharedAvg G r (fun N => if N = M then 1 else 0) n id) := by
    rw [tsum_fintype, ← average_words, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro w _
      change μ (mapAtom G W M ⟨n,w⟩) = ENNReal.ofReal
        (poissonPMFReal (c*t) n * ((∏ i,weight r (w i)) *
          (if applyWord G (List.ofFn w) = M then 1 else 0)))
      by_cases hw : applyWord G (List.ofFn w) = M
      · simp [mapAtom,hw,hmass]
      · simp [mapAtom,hw]
    · intro w _
      exact mul_nonneg poissonPMFReal_nonneg (mul_nonneg
        (prod_nonneg (fun i _ => weight_nonneg hr hc _)) (by split <;> norm_num))
  simp_rw [hblock]
  unfold mapMass Clock.mix
  exact (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg poissonPMFReal_nonneg
    (sharedAvg_bounds G hr hc _ (fun N => by split <;> simp) n id).1)
    (Clock.mix_summable (c*t) (fun n =>
      sharedAvg_bounds G hr hc _ (fun N => by split <;> simp) n id))).symm


theorem map_fiber_null (G : SimpleGraph V) (W : Ω → List (Label V))
    (hnull : ∀ n (w : Fin n → Label V), NullMeasurableSet (wordAtom W w) μ)
    (M : SharedMap V) :
    NullMeasurableSet {ω | applyWord G (W ω) = M} μ := by
  rw [mapAtom_union]
  apply NullMeasurableSet.iUnion
  intro p
  unfold mapAtom
  split
  · exact hnull _ _
  · exact MeasurableSet.empty.nullMeasurableSet

/-- Actual one-point evaluation of the shared map at an initial configuration. -/
theorem evaluated_mass (G : SimpleGraph V) (r : ℝ) (hr : 0 ≤ r) (c t : ℝ≥0)
    (hc : (c:ℝ) = Jump.capacity V r) (hp : 0 < (c:ℝ))
    (W : Ω → List (Label V))
    (hnull : ∀ n (w : Fin n → Label V), NullMeasurableSet (wordAtom W w) μ)
    (hmass : ∀ n (w : Fin n → Label V),
      μ (wordAtom W w) = ENNReal.ofReal (poissonPMFReal (c*t) n * ∏ i, weight r (w i)))
    (S Z : Finset V) :
    μ {ω | applyWord G (W ω) S = Z} = ENNReal.ofReal (Middle.window G r c t (Dual.point Z) S) := by
  let E (M : SharedMap V) : Set Ω := if M S = Z then {ω | applyWord G (W ω) = M} else ∅
  have hE : {ω | applyWord G (W ω) S = Z} = ⋃ M, E M := by
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨applyWord G (W ω),by simp [E,h]⟩
    · rintro ⟨M,hM⟩
      by_cases h : M S = Z
      · have he : applyWord G (W ω) = M := by simpa [E,h] using hM
        rw [he,h]
      · simp [E,h] at hM
  have hd : Pairwise (fun M N => AEDisjoint μ (E M) (E N)) := by
    intro M N hMN
    apply Disjoint.aedisjoint
    by_cases hM : M S = Z <;> by_cases hN : N S = Z
    · apply Set.disjoint_left.mpr
      simp only [E,hM,hN,if_true,Set.mem_setOf_eq]
      exact fun _ ha hb => hMN (ha.symm.trans hb)
    all_goals simp [E,hM,hN]
  have hn (M : SharedMap V) : NullMeasurableSet (E M) μ := by
    unfold E
    split
    · exact map_fiber_null G W hnull _
    · exact MeasurableSet.empty.nullMeasurableSet
  rw [hE, measure_iUnion₀ hd hn, tsum_fintype, ← mapMass_eval G hr hc hp]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro M _
    by_cases h : M S = Z
    · simpa [E,h,Dual.point,eq_comm] using shared_map_mass G r hr (hc ▸ hp) c t W hnull hmass M
    · simp [E,h,Dual.point,Ne.symm h]
  · intro M _
    exact mul_nonneg (mapMass_nonneg G hr (hc ▸ hp) c t M) (by unfold Dual.point; split <;> norm_num)

/-- Exact finite product observation law, given independent actual cell maps.
The associated Fresh.Marginal is supplied by HarrisWindow.grid_coord_law. -/
theorem shared_grid_fiber {I : Type} [Fintype I]
    [MeasurableSpace (SharedMap V)] [MeasurableSingletonClass (SharedMap V)]
    (G : SimpleGraph V) {c : ℝ≥0} (hc : (c:ℝ) = Jump.capacity V Scale.lam)
    (hp : 0 < (c:ℝ)) (len : I → ℝ≥0) (cell : I → Ω → SharedMap V)
    (hind : iIndepFun cell μ)
    (hmass : ∀ i M, μ {ω | cell i ω = M} =
      ENNReal.ofReal (mapMass G Scale.lam c (len i) M)) (x : I → SharedMap V) :
    μ {ω | (fun i => cell i ω) = x} =
      ENNReal.ofReal (Fresh.wt (gridLaw G (Real.exp_pos _).le (hc ▸ hp) c len) x) := by
  have he : {ω | (fun i => cell i ω) = x} =
      ⋂ i ∈ (univ : Finset I), cell i ⁻¹' {x i} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h i _ => congrFun h i, fun h => funext fun i => h i (Finset.mem_univ i)⟩
  rw [he, hind.measure_inter_preimage_eq_mul Finset.univ (fun i _ => measurableSet_singleton (x i))]
  change (∏ i, μ {ω | cell i ω = x i}) = _
  simp_rw [hmass]
  rw [Fresh.wt, ENNReal.ofReal_prod_of_nonneg]
  · rfl
  · exact fun i _ => mapMass_nonneg G (Real.exp_pos _).le (hc ▸ hp) c (len i) (x i)

end
end PS.ClockReservoirWord
