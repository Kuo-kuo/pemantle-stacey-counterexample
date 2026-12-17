import PS.NonExplosion
import PS.InfiniteMeasure

/-! Pathwise comparison of chronological Harris reachability with successive
undirected bond components, without assuming path-cut or nonexplosion laws. -/
noncomputable section
namespace PS.NonExplosionReach

open Set SimpleGraph MeasureTheory ProbabilityTheory InfinitePath NonExplosion
open scoped ENNReal

variable {Ω : Type*} {G : Graph} {M : Marks} {B : Sym2 ℕ → Set Ω} {ω : Ω}

/-- Every arrow used by a timed path in a window witnesses an open bond.
Recoveries are dropped only for the upper bound. -/
theorem reach_cluster {a b s t : ℝ} {x y k : ℕ}
    (hopen : ∀ i j, G.Adj i j → ∀ r ∈ M.arrow i j,
      a < r → r ≤ b → ω ∈ B s(i,j))
    (h : Reach G M x s y t k) (hs : a ≤ s) (ht : t ≤ b) :
    y ∈ cluster G B x ω := by
  induction h with
  | @stay x s t hst hc =>
    exact ⟨Walk.nil, by simp⟩
  | @send x s z r y t k hsr he hm hc hp ih =>
    obtain ⟨w, hw⟩ := ih (hs.trans hsr.le) ht
    refine ⟨Walk.cons he w, ?_⟩
    intro e he'
    rw [Walk.edges_cons, List.mem_cons] at he'
    rcases he' with rfl | he'
    · exact hopen _ _ he r hm (hs.trans_lt hsr) ((reach_time hp).trans ht)
    · exact hw e he'

/-- An undirected bond component always contains the starting point. -/
theorem cluster_self (G : Graph) (B : Sym2 ℕ → Set Ω) (x : ℕ) (ω : Ω) :
    x ∈ cluster G B x ω := ⟨Walk.nil, by simp⟩

theorem spread_step_mono (G : Graph) (B : ℕ → Sym2 ℕ → Set Ω)
    (ω : Ω) (A : Set ℕ) (n : ℕ) :
    spread G B ω A n ⊆ spread G B ω A (n+1) := by
  intro x hx
  exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, cluster_self G (B n) x ω⟩⟩

/-- The chronological state at any point up to the nth window end is
contained in the nth spread, provided the cover holds on (boundary n,
boundary (n+1)]. -/
theorem state_subset_spread (G : Graph) (M : Marks) (B : ℕ → Sym2 ℕ → Set Ω)
    (ω : Ω) (A : Set ℕ) (cut : ℕ → ℝ) (hz : cut 0 = 0) (hcut : Monotone cut)
    (hopen : ∀ n i j, G.Adj i j → ∀ r ∈ M.arrow i j,
      cut n < r → r ≤ cut (n+1) → ω ∈ B n s(i,j)) :
    ∀ n t, 0 ≤ t → t ≤ cut n → state G M A t ⊆ spread G B ω A n := by
  intro n
  induction n with
  | zero =>
    intro t ht htn
    have : t = 0 := le_antisymm (htn.trans_eq hz) ht
    subst t
    simpa only [state_zero, spread] using (Subset.rfl : A ⊆ A)
  | succ n ih =>
    intro t ht htn z hstate
    by_cases hc : t ≤ cut n
    · exact spread_step_mono G B ω A n (ih t ht hc hstate)
    · obtain ⟨x, hx, k, hr⟩ := hstate
      have hn : 0 ≤ cut n := hz ▸ hcut (Nat.zero_le n)
      obtain ⟨y, i, j, hi, hj⟩ := reach_cut hr hn (le_of_not_ge hc)
      have hy := ih (cut n) hn le_rfl ⟨x,hx,i,hi⟩
      exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hy,
        reach_cluster (hopen n) hj le_rfl htn⟩⟩

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- Instantiating the deterministic containment with a.s. finite spreads
discharges the finite-horizon bounded-visits hypothesis. -/
theorem boundedVisits_of_spread (G : Graph) (M : Ω → Marks) (A : Set ℕ)
    (B : ℕ → Sym2 ℕ → Set Ω) (cut : ℕ → ℝ) (hz : cut 0 = 0) (hcut : Monotone cut)
    (hunbounded : ∀ k : ℕ, ∃ n, (k : ℝ) ≤ cut n)
    (hopen : ∀ᵐ ω ∂μ, ∀ n i j, G.Adj i j → ∀ r ∈ (M ω).arrow i j,
      cut n < r → r ≤ cut (n+1) → ω ∈ B n s(i,j))
    (hfinite : ∀ᵐ ω ∂μ, ∀ n, (spread G B ω A n).Finite) :
    ∀ᵐ ω ∂μ, Survival.boundedVisits (InfiniteMeasure.process (G := G) M A) ω := by
  classical
  filter_upwards [hopen, hfinite] with ω ho hf
  intro k
  obtain ⟨m, hm⟩ := hunbounded k
  let F := (hf m).toFinset
  refine ⟨F.sup id + 1, ?_⟩
  rintro ⟨t, ht, htk, z, hz', hzn⟩
  have hF := state_subset_spread G (M ω) B ω A cut hz hcut ho m t ht (htk.trans hm) hz'
  have hmem : z ∈ F := (hf m).mem_toFinset.mpr hF
  exact (not_le_of_gt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hmem))) hzn

variable [IsProbabilityMeasure μ]

/-- Discharge bounded visits using directed Poisson no-arrow laws for a mesh
of short deterministic windows. The only path-to-clock premise is that an
actual arrow in a window makes its bond open. -/
theorem poisson_boundedVisits (G : Graph) [G.LocallyFinite] (M : Ω → Marks)
    (A : Set ℕ) (hA : A.Finite)
    (C : ℕ → Sym2 ℕ × Bool → Set Ω)
    (hm : ∀ n i, MeasurableSet (C n i)) (h : ∀ n, iIndepSet (C n) μ)
    {u : ℝ} (hlaw : ∀ n i, μ (C n i) = ENNReal.ofReal (Real.exp (-u)))
    {D : ℕ} (hD : ∀ x, G.degree x ≤ D) (hsmall : (D : ℝ) * (2*u) < 1)
    (cut : ℕ → ℝ) (hz : cut 0 = 0) (hcut : Monotone cut)
    (hunbounded : ∀ k : ℕ, ∃ n, (k : ℝ) ≤ cut n)
    (hopen : ∀ᵐ ω ∂μ, ∀ n i j, G.Adj i j → ∀ r ∈ (M ω).arrow i j,
      cut n < r → r ≤ cut (n+1) → ω ∈ (closedBond (C n) s(i,j))ᶜ) :
    ∀ᵐ ω ∂μ, Survival.boundedVisits (InfiniteMeasure.process (G := G) M A) ω := by
  have hh := poisson_spread_ae_finite G C hm h hlaw hD hsmall
  exact boundedVisits_of_spread G M A _ cut hz hcut hunbounded hopen
    (hh.mono fun ω hw => hw A hA)


/-- No-arrow event for a chosen orientation of an unordered bond. The
representative is immaterial when the two directions are tested together. -/
def noArrow (M : Ω → Marks) (cut : ℕ → ℝ) (n : ℕ) (i : Sym2 ℕ × Bool) : Set Ω :=
  let a := i.1.out.1
  let b := i.1.out.2
  let c := if i.2 then (a,b) else (b,a)
  {ω | ∀ t ∈ (M ω).arrow c.1 c.2, ¬ (cut n < t ∧ t ≤ cut (n+1))}

omit [MeasurableSpace Ω] in
theorem arrow_opens (M : Ω → Marks) (cut : ℕ → ℝ) (ω : Ω) (n i j : ℕ)
    {r : ℝ} (hr : r ∈ (M ω).arrow i j) (hl : cut n < r) (hu : r ≤ cut (n+1)) :
    ω ∈ (closedBond (noArrow M cut n) s(i,j))ᶜ := by
  set e : Sym2 ℕ := s(i,j) with he
  have hh : s(e.out.1,e.out.2) = s(i,j) := by
    rw [Sym2.mk, e.out_eq, he]
  rcases Sym2.eq_iff.mp hh with h | h
  · intro hc
    have hn := hc.1
    change ∀ t ∈ (M ω).arrow e.out.1 e.out.2, ¬ (cut n < t ∧ t ≤ cut (n+1)) at hn
    rw [h.1,h.2] at hn
    exact hn r hr ⟨hl,hu⟩
  · intro hc
    have hn := hc.2
    change ∀ t ∈ (M ω).arrow e.out.2 e.out.1, ¬ (cut n < t ∧ t ≤ cut (n+1)) at hn
    rw [h.1,h.2] at hn
    exact hn r hr ⟨hl,hu⟩

/-- Lower no-arrow bounds suffice, permitting inactive channels to be constant.
This matters, e.g., for diagonal bonds, where there are no genuine arrows. -/
theorem openBond_upper (C : Sym2 ℕ × Bool → Set Ω)
    (hm : ∀ i, MeasurableSet (C i)) (h : iIndepSet C μ)
    {u : ℝ} (hlaw : ∀ i, ENNReal.ofReal (Real.exp (-u)) ≤ μ (C i)) (e : Sym2 ℕ) :
    μ (closedBond C e)ᶜ ≤ ENNReal.ofReal (1 - Real.exp (-(2*u))) := by
  have hcm : MeasurableSet (closedBond C e) := (hm (e,true)).inter (hm (e,false))
  have hb : ENNReal.ofReal (Real.exp (-(2*u))) ≤ μ (closedBond C e) := by
    rw [closedBond_measure C h, show -(2*u) = -u + -u by ring, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact mul_le_mul' (hlaw (e,true)) (hlaw (e,false))
  rw [measure_compl hcm (measure_ne_top _ _), measure_univ,
    ENNReal.ofReal_sub _ (Real.exp_nonneg _), ENNReal.ofReal_one]
  exact tsub_le_tsub_left hb 1

/-- Applying the estimate to the no-arrow events read directly from the same
timed path realization, one needs only deterministic-window measurability,
independence and marginal lower bounds. -/
theorem mark_boundedVisits (G : Graph) [G.LocallyFinite] (M : Ω → Marks)
    (A : Set ℕ) (hA : A.Finite)
    (cut : ℕ → ℝ) (hz : cut 0 = 0) (hcut : Monotone cut)
    (hunbounded : ∀ k : ℕ, ∃ n, (k : ℝ) ≤ cut n)
    (hm : ∀ n i, MeasurableSet (noArrow M cut n i))
    (h : ∀ n, iIndepSet (noArrow M cut n) μ)
    {u : ℝ} (hlaw : ∀ n i, ENNReal.ofReal (Real.exp (-u)) ≤ μ (noArrow M cut n i))
    {D : ℕ} (hD : ∀ x, G.degree x ≤ D) (hsmall : (D : ℝ) * (2*u) < 1) :
    ∀ᵐ ω ∂μ, Survival.boundedVisits (InfiniteMeasure.process (G := G) M A) ω := by
  let B : ℕ → Sym2 ℕ → Set Ω := fun n e => (closedBond (noArrow M cut n) e)ᶜ
  have hh := spread_ae_finite G B
    (fun n => independent_complements _ (closedBond_indep (noArrow M cut n) (hm n) (h n)))
    (fun n e => openBond_upper (noArrow M cut n) (hm n) (h n) (hlaw n) e) hD (rate_small hsmall)
  exact boundedVisits_of_spread G M A B cut hz hcut hunbounded
    (Filter.Eventually.of_forall fun ω n i j _ r hr hl hu => arrow_opens M cut ω n i j hr hl hu)
    (hh.mono fun ω hw => hw A hA)


/-- A concrete short mesh for degree cap D and nonnegative arrow rate r. -/
def width (D : ℕ) (r : ℝ) : ℝ := 1 / (2*(D:ℝ)*r + 1)

def grid (D : ℕ) (r : ℝ) (n : ℕ) : ℝ := (n : ℝ)*width D r

theorem width_pos (D : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 < width D r := by
  unfold width
  positivity

theorem grid_zero (D : ℕ) (r : ℝ) : grid D r 0 = 0 := by simp [grid]

theorem grid_mono (D : ℕ) {r : ℝ} (hr : 0 ≤ r) : Monotone (grid D r) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) (width_pos D hr).le

theorem grid_unbounded (D : ℕ) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    ∃ n, (k : ℝ) ≤ grid D r n := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((k : ℝ) / width D r)
  exact ⟨n, (div_le_iff₀ (width_pos D hr)).mp hn⟩

theorem grid_length (D : ℕ) (r : ℝ) (n : ℕ) :
    grid D r (n+1) - grid D r n = width D r := by
  push_cast [grid]
  ring

theorem grid_small (D : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (D : ℝ) * (2 * (r * width D r)) < 1 := by
  have hd : 0 < 2*(D:ℝ)*r + 1 := by positivity
  have he : (D : ℝ) * (2 * (r * width D r)) = (2*(D:ℝ)*r) / (2*(D:ℝ)*r + 1) := by
    unfold width
    ring
  rw [he, div_lt_iff₀ hd, one_mul]
  linarith

theorem mesh_boundedVisits (G : Graph) [G.LocallyFinite] (M : Ω → Marks)
    (A : Set ℕ) (hA : A.Finite) {D : ℕ} (hD : ∀ x, G.degree x ≤ D)
    {r : ℝ} (hr : 0 ≤ r)
    (hm : ∀ n i, MeasurableSet (noArrow M (grid D r) n i))
    (h : ∀ n, iIndepSet (noArrow M (grid D r) n) μ)
    (hlaw : ∀ n i, ENNReal.ofReal (Real.exp (-(r*width D r))) ≤
      μ (noArrow M (grid D r) n i)) :
    ∀ᵐ ω ∂μ, Survival.boundedVisits (InfiniteMeasure.process (G := G) M A) ω :=
  mark_boundedVisits G M A hA _ (grid_zero D r) (grid_mono D hr) (grid_unbounded D hr)
    hm h hlaw hD (grid_small D hr)

end PS.NonExplosionReach
