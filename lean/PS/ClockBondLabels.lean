import PS.ClockSpace
import PS.NonExplosionReach

/-! The two directions of each bond have distinct clock coordinates,
except on the diagonal, which is assigned the always-empty-arrow event. -/
open scoped ENNReal NNReal Classical
noncomputable section
namespace PS.ClockBondLabels
open Set MeasureTheory ProbabilityTheory InfinitePath NonExplosion

def directed (i : Sym2 ℕ × Bool) : ℕ × ℕ :=
  if i.2 then i.1.out else i.1.out.swap

def arrowClock (i : Sym2 ℕ × Bool) : ClockSpace.Clock := .inr (directed i)

def active : Set (Sym2 ℕ × Bool) := {i | ¬ i.1.IsDiag}

theorem directed_bond (i : Sym2 ℕ × Bool) : Sym2.mk (directed i) = i.1 := by
  rcases i with ⟨e,b⟩
  cases b
  · change s(e.out.2,e.out.1) = e
    rw [Sym2.eq_swap, Sym2.mk, e.out_eq]
  · change Sym2.mk e.out = e
    exact e.out_eq

theorem representative_ne {i : Sym2 ℕ × Bool} (hi : i ∈ active) :
    i.1.out.1 ≠ i.1.out.2 := by
  intro h
  apply hi
  rw [← i.1.out_eq]
  exact (Sym2.isDiag_iff_proj_eq _).mpr h

theorem directed_injective : Set.InjOn directed active := by
  rintro ⟨e,b⟩ hi ⟨f,c⟩ hj h
  have he : e = f := by
    simpa only [directed_bond] using congrArg Sym2.mk h
  subst f
  cases b <;> cases c
  · rfl
  · exact (representative_ne hi ((congrArg Prod.snd h))).elim
  · exact (representative_ne hi ((congrArg Prod.fst h))).elim
  · rfl

theorem arrowClock_injective : Set.InjOn arrowClock active :=
  fun _ hi _ hj h => directed_injective hi hj (Sum.inr.inj h)

theorem directed_recovery_disjoint (x : ℕ) (i : Sym2 ℕ × Bool) :
    (Sum.inl x : ClockSpace.Clock) ≠ arrowClock i := by
  simp [arrowClock]

variable {Ω : Type*}

/-- Ignore the inactive diagonal coordinates. The original graph is simple,
so no Reach derivation can ever use a diagonal arrow. -/
def bondEvent (M : Ω → Marks) (cut : ℕ → ℝ) (n : ℕ)
    (i : Sym2 ℕ × Bool) : Set Ω :=
  if i ∈ active then NonExplosionReach.noArrow M cut n i else univ

theorem bondEvent_diagonal (M : Ω → Marks) (cut : ℕ → ℝ) (n x : ℕ) (b : Bool) :
    bondEvent M cut n (s(x,x),b) = univ := by
  simp [bondEvent,active,Sym2.mk_isDiag_iff]

theorem bondEvent_mem_active (M : Ω → Marks) (cut : ℕ → ℝ) (n : ℕ)
    {i : Sym2 ℕ × Bool} (h : i ∈ active) (ω : Ω) :
    ω ∈ bondEvent M cut n i ↔
      ∀ t ∈ (M ω).arrow (directed i).1 (directed i).2,
        ¬ (cut n < t ∧ t ≤ cut (n+1)) := by
  rcases i with ⟨e,b⟩
  cases b <;> simp [bondEvent,h,NonExplosionReach.noArrow,directed]

theorem bondEvent_enumeration (cut : ℕ → ℝ) (n : ℕ) (i : Sym2 ℕ × Bool) :
    bondEvent (InfiniteMeasurable.marks ClockSpace.enumeration) cut n i =
      if i ∈ active then
        {ω | ¬ ∃ k, ClockSpace.mark (arrowClock i) k ω ∈ Ioc (cut n) (cut (n+1))}
      else univ := by
  by_cases hi : i ∈ active
  · rw [if_pos hi]
    ext ω
    rw [bondEvent_mem_active _ _ _ hi]
    change (∀ t ∈ Set.range (fun k => ClockSpace.mark (arrowClock i) k ω),
      ¬ (cut n < t ∧ t ≤ cut (n+1))) ↔
      ¬ ∃ k, ClockSpace.mark (arrowClock i) k ω ∈ Ioc (cut n) (cut (n+1))
    constructor
    · rintro h ⟨k,hk⟩
      exact h _ ⟨k,rfl⟩ hk
    · intro h t ht hwin
      obtain ⟨k,rfl⟩ := ht
      exact h ⟨k,hwin⟩
  · simp [bondEvent,hi]

theorem arrow_opens (G : Graph) (M : Ω → Marks) (cut : ℕ → ℝ)
    (ω : Ω) (n : ℕ) {i j : ℕ} (hedge : G.Adj i j)
    {r : ℝ} (hr : r ∈ (M ω).arrow i j) (hl : cut n < r) (hu : r ≤ cut (n+1)) :
    ω ∈ (closedBond (bondEvent M cut n) s(i,j))ᶜ := by
  have ha (b : Bool) : (s(i,j),b) ∈ active := by
    simpa [active,Sym2.mk_isDiag_iff] using hedge.ne
  simpa only [closedBond,bondEvent,if_pos (ha true),if_pos (ha false)] using
    NonExplosionReach.arrow_opens M cut ω n i j hr hl hu

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Transfer the diagonally padded no-arrow events to the verified mesh
argument. Directed independence is needed within each window only. -/
theorem mesh_boundedVisits (G : Graph) [G.LocallyFinite] (M : Ω → Marks)
    (A : Set ℕ) (hA : A.Finite) {D : ℕ} (hD : ∀ x, G.degree x ≤ D)
    {r : ℝ} (hr : 0 ≤ r)
    (hm : ∀ n i, MeasurableSet (bondEvent M (NonExplosionReach.grid D r) n i))
    (hi : ∀ n, iIndepSet (bondEvent M (NonExplosionReach.grid D r) n) μ)
    (hlaw : ∀ n i, ENNReal.ofReal (Real.exp (-(r*NonExplosionReach.width D r))) ≤
      μ (bondEvent M (NonExplosionReach.grid D r) n i)) :
    ∀ᵐ ω ∂μ, Survival.boundedVisits (InfiniteMeasure.process (G := G) M A) ω := by
  let cut := NonExplosionReach.grid D r
  let C := bondEvent M cut
  let B : ℕ → Sym2 ℕ → Set Ω := fun n e => (closedBond (C n) e)ᶜ
  have hh := spread_ae_finite G B
    (fun n => independent_complements _ (closedBond_indep (C n) (hm n) (hi n)))
    (fun n e => NonExplosionReach.openBond_upper (C n) (hm n) (hi n) (hlaw n) e)
    hD (rate_small (NonExplosionReach.grid_small D hr))
  exact NonExplosionReach.boundedVisits_of_spread G M A B cut
    (NonExplosionReach.grid_zero D r) (NonExplosionReach.grid_mono D hr)
    (NonExplosionReach.grid_unbounded D hr) (Filter.Eventually.of_forall
      fun ω n i j hij _ hr hl hu => arrow_opens G M cut ω n hij hr hl hu)
    (hh.mono fun ω hw => hw A hA)

end PS.ClockBondLabels
