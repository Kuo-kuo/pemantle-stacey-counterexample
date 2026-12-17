import Mathlib.Probability.Independence.Basic
import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Complex.Exponential

/-! A short-window bound for open-bond propagation. This uses deterministic
window laws; it does not construct a countable family of Poisson clocks. -/
noncomputable section
namespace PS.NonExplosion
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For a fixed simple path, the event that every distinct bond is open. -/
def allOpen (B : E → Set Ω) (s : Finset E) : Set Ω := ⋂ e ∈ s, B e

theorem allOpen_measure (B : E → Set Ω) (h : iIndepSet B μ) {p : ℝ≥0∞}
    (hp : ∀ e, μ (B e) ≤ p) (s : Finset E) :
    μ (allOpen B s) ≤ p ^ s.card := by
  rw [allOpen, h.meas_biInter, ← Finset.prod_const]
  exact Finset.prod_le_prod' fun e _ => hp e

/-- Union over a finite collection of candidate simple paths of length k. -/
theorem path_union {ι : Type*} [Fintype ι] (B : E → Set Ω)
    (h : iIndepSet B μ) {p : ℝ≥0∞} (hp : ∀ e, μ (B e) ≤ p)
    (k : ℕ) (S : ι → Finset E) (hlen : ∀ i, (S i).card = k) :
    μ (⋃ i, allOpen B (S i)) ≤ Fintype.card ι * p ^ k := by
  refine (measure_iUnion_fintype_le μ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, p ^ k := Finset.sum_le_sum fun i _ => by
      simpa only [hlen i] using allOpen_measure B h hp (S i)
    _ = _ := by simp [nsmul_eq_mul]

/-- Arbitrarily long path events have measure zero under a uniform geometric bound.
No measurable-limit interchange, or even nesting of the candidate events, is needed. -/
theorem unbounded_null (A : ℕ → Set Ω) {q : ℝ≥0∞} (hq : q < 1)
    (h : ∀ k, μ (A k) ≤ q ^ k) : μ (⋂ k, A k) = 0 := by
  apply le_antisymm _ bot_le
  have hb (k : ℕ) : μ (⋂ k, A k) ≤ q ^ k :=
    (measure_mono (Set.iInter_subset A k)).trans (h k)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) hb



/-- A bond is closed if neither directed channel has an arrow. -/
def closedBond (C : E × Bool → Set Ω) (e : E) : Set Ω :=
  C (e,true) ∩ C (e,false)

theorem closedBond_measure (C : E × Bool → Set Ω) (h : iIndepSet C μ) (e : E) :
    μ (closedBond C e) = μ (C (e,true)) * μ (C (e,false)) := by
  classical
  simpa [closedBond, Set.biInter_insert, Set.biInter_singleton] using
    (h.meas_biInter ({(e,true), (e,false)} : Finset (E × Bool)))

theorem closedBond_indep (C : E × Bool → Set Ω)
    (hm : ∀ i, MeasurableSet (C i)) (h : iIndepSet C μ) :
    iIndepSet (closedBond C) μ := by
  classical
  have hcm (e : E) : MeasurableSet (closedBond C e) := (hm (e,true)).inter (hm (e,false))
  rw [iIndepSet_iff_meas_biInter hcm]
  intro s
  have hh : (⋂ e ∈ s, closedBond C e) = ⋂ i ∈ s ×ˢ (Finset.univ : Finset Bool), C i := by
    ext ω
    simp only [Set.mem_iInter, closedBond, Set.mem_inter_iff, Finset.mem_product,
      Finset.mem_univ, and_true, Prod.forall]
    constructor
    · intro hh e b he
      cases b
      · exact (hh e he).2
      · exact (hh e he).1
    · exact fun hh e he => ⟨hh e true he,hh e false he⟩
  rw [hh, h.meas_biInter, Finset.prod_product]
  simp only [Fintype.prod_bool, closedBond_measure C h]

theorem independent_complements (A : E → Set Ω) (h : iIndepSet A μ) :
    iIndepSet (fun e => (A e)ᶜ) μ := by
  have hg (s : Set Ω) :
      MeasurableSpace.generateFrom {sᶜ} = MeasurableSpace.generateFrom {s} := by
    apply le_antisymm
    · refine MeasurableSpace.generateFrom_le ?_
      intro t ht
      have ht' : t = sᶜ := ht
      rw [ht']
      exact (MeasurableSpace.measurableSet_generateFrom (by simp)).compl
    · refine MeasurableSpace.generateFrom_le ?_
      intro t ht
      have ht' : t = s := ht
      rw [ht', ← compl_compl s]
      exact (MeasurableSpace.measurableSet_generateFrom (by simp)).compl
  rw [iIndepSet_iff_iIndep] at h ⊢
  simpa only [hg] using h

/-- Specialization to rate-times-width u: no-arrow probability exp(-u) in
each directed channel yields the short-window open-bond probability. -/
theorem openBond_measure [IsProbabilityMeasure μ] (C : E × Bool → Set Ω)
    (hm : ∀ i, MeasurableSet (C i)) (h : iIndepSet C μ)
    {u : ℝ} (hlaw : ∀ i, μ (C i) = ENNReal.ofReal (Real.exp (-u)))
    (e : E) :
    μ (closedBond C e)ᶜ = ENNReal.ofReal (1 - Real.exp (-(2*u))) := by
  have hcm : MeasurableSet (closedBond C e) := (hm (e,true)).inter (hm (e,false))
  rw [measure_compl hcm (measure_ne_top _ _),
    measure_univ, closedBond_measure C h, hlaw, hlaw,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
  rw [show -u + -u = -(2*u) by ring]

theorem rate_small {D : ℕ} {u : ℝ} (hd : (D : ℝ) * (2*u) < 1) :
    (D : ℝ≥0∞) * ENNReal.ofReal (1 - Real.exp (-(2*u))) < 1 := by
  have hb : 1 - Real.exp (-(2*u)) ≤ 2*u := by
    linarith [Real.add_one_le_exp (-(2*u))]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))).trans_lt ?_
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hd

section Graph
open SimpleGraph
universe u
variable {V : Type u} (G : SimpleGraph V)

/-- Length-indexed walks rooted at a given vertex. -/
def Route (x : V) : ℕ → Type u
  | 0 => ULift.{u} Unit
  | k+1 => Σ y : G.neighborSet x, Route y.val k

variable [lf : G.LocallyFinite]

def routeFintype (x : V) : (k : ℕ) → Fintype (Route G x k)
  | 0 => by unfold Route; infer_instance
  | k+1 => by
    unfold Route
    letI : (y : G.neighborSet x) → Fintype (Route G y.val k) := fun y => routeFintype y.val k
    infer_instance

local instance (x : V) (k : ℕ) : Fintype (Route G x k) := routeFintype G x k

theorem route_card {D : ℕ} (hD : ∀ x, G.degree x ≤ D) (x : V) (k : ℕ) :
    Fintype.card (Route G x k) ≤ D ^ k := by
  induction k generalizing x with
  | zero =>
    change Fintype.card (ULift.{u} Unit) ≤ D ^ 0
    simp
  | succ k ih =>
    change Fintype.card (Σ y : G.neighborSet x, Route G y.val k) ≤ D ^ (k+1)
    rw [Fintype.card_sigma, pow_succ']
    calc
      _ ≤ ∑ _y : G.neighborSet x, D ^ k := Finset.sum_le_sum fun y _ => ih y.val
      _ = G.degree x * D ^ k := by simp [nsmul_eq_mul, card_neighborSet_eq_degree]
      _ ≤ _ := Nat.mul_le_mul_right _ (hD x)

/-- Record the endpoint and the unordered edge list of a rooted walk. -/
def data (x : V) : (k : ℕ) → Route G x k → V × List (Sym2 V)
  | 0, _ => (x,[])
  | k+1, ⟨y,t⟩ => let d := data y.val k t; (d.1,s(x,y.val) :: d.2)

omit lf in
/-- Encode a walk in the finite route family. -/
theorem route_of_walk {x y : V} (w : G.Walk x y) :
    ∃ r : Route G x w.length, data G x w.length r = (y,w.edges) := by
  induction w with
  | nil => exact ⟨⟨()⟩, rfl⟩
  | @cons x y z h w ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨⟨⟨y,h⟩,r⟩, by change (_, _) = _; simp [data, hr]⟩

omit lf in
theorem route_of_length {x y : V} (w : G.Walk x y) {k : ℕ} (h : w.length = k) :
    ∃ r : Route G x k, data G x k r = (y,w.edges) := by
  subst k
  exact route_of_walk G w


omit lf in
theorem take_edges {x y : V} (w : G.Walk x y) (k : ℕ) :
    (w.take k).edges = w.edges.take k := by
  induction w generalizing k with
  | nil => cases k <;> rfl
  | cons h w ih =>
    cases k with
    | zero => simp [Walk.take]
    | succ k => simp [Walk.take, ih]

/-- Every length-k route is checked for distinct edges before testing the bonds. -/
def routeOpen (B : Sym2 V → Set Ω) (x : V) (k : ℕ) (t : Route G x k) : Set Ω := by
  classical
  let es := (data G x k t).2
  exact if es.Nodup ∧ es.length = k then allOpen B es.toFinset else ∅

omit lf in
theorem route_bound (B : Sym2 V → Set Ω) (h : iIndepSet B μ)
    {p : ℝ≥0∞} (hp : ∀ e, μ (B e) ≤ p)
    (x : V) (k : ℕ) (t : Route G x k) :
    μ (routeOpen G B x k t) ≤ p ^ k := by
  classical
  simp only [routeOpen]
  split_ifs with hh
  · have hc := List.toFinset_card_of_nodup hh.1
    simpa only [hc, hh.2] using allOpen_measure B h hp (data G x k t).2.toFinset
  · simp

/-- Existence of an open distinct-edge route of length k from x. -/
def long (B : Sym2 V → Set Ω) (x : V) (k : ℕ) : Set Ω :=
  ⋃ t : Route G x k, routeOpen G B x k t

theorem long_bound (B : Sym2 V → Set Ω) (h : iIndepSet B μ)
    {p : ℝ≥0∞} (hp : ∀ e, μ (B e) ≤ p)
    {D : ℕ} (hD : ∀ x, G.degree x ≤ D) (x : V) (k : ℕ) :
    μ (long G B x k) ≤ ((D : ℝ≥0∞) * p) ^ k := by
  have hc : (Fintype.card (Route G x k) : ℝ≥0∞) ≤ (D : ℝ≥0∞) ^ k := by
    exact_mod_cast route_card G hD x k
  rw [long, mul_pow]
  refine (measure_iUnion_fintype_le μ _).trans ?_
  calc
    _ ≤ ∑ _t : Route G x k, p ^ k :=
      Finset.sum_le_sum fun t _ => route_bound G B h hp x k t
    _ = (Fintype.card (Route G x k) : ℝ≥0∞) * p ^ k := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul' hc le_rfl

/-- The open component of x, defined by walks, without an assumption of simple paths. -/
def cluster (B : Sym2 V → Set Ω) (x : V) (ω : Ω) : Set V :=
  {y | ∃ w : G.Walk x y, ∀ e ∈ w.edges, ω ∈ B e}

def shortEndpoints (x : V) (k : ℕ) : Set V :=
  ⋃ j : Fin k, Set.range fun t : Route G x j.val => (data G x j.val t).1

theorem shortEndpoints_finite (x : V) (k : ℕ) :
    (shortEndpoints G x k).Finite := by
  unfold shortEndpoints
  exact Set.finite_iUnion fun j => Set.finite_range _

omit [MeasurableSpace Ω] in
theorem cluster_finite_of_not_long (B : Sym2 V → Set Ω) (x : V) (ω : Ω)
    (k : ℕ) (hh : ω ∉ long G B x k) : (cluster G B x ω).Finite := by
  classical
  apply (shortEndpoints_finite G x k).subset
  rintro y ⟨w, hw⟩
  let v : G.Walk x y := w.toPath.val
  have hv : ∀ e ∈ v.edges, ω ∈ B e :=
    fun e he => hw e (Walk.edges_toPath_subset w he)
  by_cases hlen : v.length < k
  · obtain ⟨t, ht⟩ := route_of_walk G v
    exact Set.mem_iUnion.mpr ⟨⟨v.length,hlen⟩, t, congrArg Prod.fst ht⟩
  · let a := v.take k
    have ha : a.edges = v.edges.take k := take_edges G v k
    have hak : a.length = k := by
      rw [← Walk.length_edges, ha, List.length_take, Walk.length_edges,
        min_eq_left (Nat.le_of_not_gt hlen)]
    have hnd : a.edges.Nodup := by
      rw [ha]
      exact w.toPath.property.isTrail.edges_nodup.sublist (List.take_sublist _ _)
    obtain ⟨t, ht⟩ := route_of_length G a hak
    have he : (data G x k t).2 = a.edges := congrArg Prod.snd ht
    apply False.elim (hh (Set.mem_iUnion.mpr ⟨t, ?_⟩))
    rw [routeOpen, he, if_pos ⟨hnd, by rwa [Walk.length_edges]⟩]
    simp only [allOpen, Set.mem_iInter, List.mem_toFinset]
    intro e hmem
    exact hv e (List.mem_of_mem_take (ha ▸ hmem))

/-- A single short deterministic window has almost surely finite open clusters.
Distinct bond independence is only needed within this window; no independence
of windows is used in the estimate. -/
theorem cluster_infinite_null (B : Sym2 V → Set Ω) (h : iIndepSet B μ)
    {p : ℝ≥0∞} (hp : ∀ e, μ (B e) ≤ p)
    {D : ℕ} (hD : ∀ x, G.degree x ≤ D) (hsmall : (D : ℝ≥0∞) * p < 1) (x : V) :
    μ {ω | ¬ (cluster G B x ω).Finite} = 0 := by
  refine le_antisymm ((measure_mono ?_).trans_eq
    (unbounded_null (long G B x) hsmall fun k => long_bound G B h hp hD x k)) bot_le
  intro ω hω
  refine Set.mem_iInter.mpr fun k => ?_
  by_contra hx
  exact hω (cluster_finite_of_not_long G B x ω k hx)


theorem all_clusters_ae [Countable V] (B : ℕ → Sym2 V → Set Ω)
    (h : ∀ n, iIndepSet (B n) μ) {p : ℝ≥0∞} (hp : ∀ n e, μ (B n e) ≤ p)
    {D : ℕ} (hD : ∀ x, G.degree x ≤ D) (hsmall : (D : ℝ≥0∞) * p < 1) :
    ∀ᵐ ω ∂μ, ∀ n x, (cluster G (B n) x ω).Finite := by
  rw [ae_all_iff]
  intro n
  rw [ae_all_iff]
  intro x
  exact ae_iff.2 (cluster_infinite_null G (B n) (h n) (hp n) hD hsmall x)

/-- A deterministic upper bound on where infection can reach in consecutive
windows, ignoring all recovery marks. -/
def spread (B : ℕ → Sym2 V → Set Ω) (ω : Ω) (A : Set V) : ℕ → Set V
  | 0 => A
  | n+1 => ⋃ x ∈ spread B ω A n, cluster G (B n) x ω

omit lf [MeasurableSpace Ω] in
theorem spread_finite (B : ℕ → Sym2 V → Set Ω) (ω : Ω) (A : Set V)
    (hA : A.Finite) (h : ∀ n x, (cluster G (B n) x ω).Finite) (n : ℕ) :
    (spread G B ω A n).Finite := by
  induction n with
  | zero => exact hA
  | succ n ih => exact ih.biUnion (fun x _ => h n x)

theorem spread_ae_finite [Countable V] (B : ℕ → Sym2 V → Set Ω)
    (h : ∀ n, iIndepSet (B n) μ) {p : ℝ≥0∞} (hp : ∀ n e, μ (B n e) ≤ p)
    {D : ℕ} (hD : ∀ x, G.degree x ≤ D) (hsmall : (D : ℝ≥0∞) * p < 1) :
    ∀ᵐ ω ∂μ, ∀ A : Set V, A.Finite → ∀ n, (spread G B ω A n).Finite := by
  filter_upwards [all_clusters_ae G B h hp hD hsmall] with ω hω A hA n
  exact spread_finite G B ω A hA hω n


/-- For equally short windows with u = rate * width, independent no-arrow
events for the two directed channels give the finite-spread bound on the
actual union of the active bonds. There is no cross-window independence
premise. -/
theorem poisson_spread_ae_finite [Countable V] [IsProbabilityMeasure μ]
    (C : ℕ → Sym2 V × Bool → Set Ω)
    (hm : ∀ n i, MeasurableSet (C n i)) (h : ∀ n, iIndepSet (C n) μ)
    {u : ℝ} (hlaw : ∀ n i, μ (C n i) = ENNReal.ofReal (Real.exp (-u)))
    {D : ℕ} (hD : ∀ x, G.degree x ≤ D) (hsmall : (D : ℝ) * (2*u) < 1) :
    ∀ᵐ ω ∂μ, ∀ A : Set V, A.Finite → ∀ n,
      (spread G (fun j e => (closedBond (C j) e)ᶜ) ω A n).Finite := by
  apply spread_ae_finite G _ (fun n =>
    independent_complements _ (closedBond_indep (C n) (hm n) (h n))) (p :=
      ENNReal.ofReal (1 - Real.exp (-(2*u)))) _ hD (rate_small hsmall)
  intro n e
  exact (openBond_measure (C n) (hm n) (h n) (hlaw n) e).le

end Graph

end PS.NonExplosion
