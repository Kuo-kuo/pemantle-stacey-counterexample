import PS.ClockWindowIndependence

/-! Joint observations on one physical clock sample, using distinct
clock-time regions for separate observations. -/
namespace PS.ClockMixedWindows
open Set Filter Finset MeasureTheory ProbabilityTheory
open ClockSpace ClockCountSum ClockShiftedWord ClockGridLaw ClockWordApprox
open scoped ENNReal NNReal Classical
noncomputable section

variable {C W J I : Type} [Fintype C] [Fintype W] [Fintype J] [Fintype I]

def mixedGrid (c : C → Clock) (a b : C → ℝ) (labels : W → I → Clock)
    (s t : W → J → ℝ) (N : ℕ) (z : C ⊕ W) (ω : Sample) : ℕ ⊕ (J → I → ℕ) :=
  match z with
  | .inl k => .inl (soundCount c a b N k ω)
  | .inr w => .inr (gridRead (labels w) (s w) (t w) N ω)

theorem independent_mixedGrid [MeasurableSpace (ℕ ⊕ (J → I → ℕ))]
    (r : ℝ≥0) (c : C → Clock) (a b : C → ℝ) (labels : W → I → Clock)
    (s t : W → J → ℝ) (N : ℕ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, b k ≤ N)
    (hs : ∀ w j, 0 ≤ s w j) (ht : ∀ w j, t w j ≤ N)
    (hdc : ∀ k l, k ≠ l → c k = c l → Disjoint (Ioc (a k) (b k)) (Ioc (a l) (b l)))
    (hdm : ∀ k w j i, c k = labels w i →
      Disjoint (Ioc (a k) (b k)) (Ioc (s w j) (t w j)))
    (hdw : ∀ p q : W × (J × I), p ≠ q → labels p.1 p.2.2 = labels q.1 q.2.2 →
      Disjoint (Ioc (s p.1 p.2.1) (t p.1 p.2.1)) (Ioc (s q.1 q.2.1) (t q.1 q.2.1))) :
    iIndepFun (mixedGrid c a b labels s t N) (law r) := by
  let F := C ⊕ (W × (J × I))
  let c' : F → Clock := Sum.elim c (fun p => labels p.1 p.2.2)
  let a' : F → ℝ := Sum.elim a (fun p => s p.1 p.2.1)
  let b' : F → ℝ := Sum.elim b (fun p => t p.1 p.2.1)
  have hl : ∀ k, 0 ≤ a' k := fun k => by cases k with | inl k => exact ha k | inr p => exact hs p.1 p.2.1
  have hu : ∀ k, b' k ≤ N := fun k => by cases k with | inl k => exact hb k | inr p => exact ht p.1 p.2.1
  have hd : ∀ k l, k ≠ l → c' k = c' l → Disjoint (Ioc (a' k) (b' k)) (Ioc (a' l) (b' l)) := by
    intro k l hn he
    cases k with
    | inl k =>
      cases l with
      | inl l => exact hdc k l (fun h => hn (congrArg Sum.inl h)) he
      | inr p => exact hdm k p.1 p.2.1 p.2.2 he
    | inr p =>
      cases l with
      | inl l => exact (hdm l p.1 p.2.1 p.2.2 he.symm).symm
      | inr q => exact hdw p q (fun h => hn (congrArg Sum.inr h)) he
  let X := soundCount c' a' b' N
  let owner : F → C ⊕ W := Sum.elim Sum.inl (fun p => Sum.inr p.1)
  let S (z : C ⊕ W) : Finset F := univ.filter (fun k => owner k = z)
  have hS (z y : C ⊕ W) (h : z ≠ y) : Disjoint (S z) (S y) := by
    apply Finset.disjoint_left.mpr
    intro k hk hy
    exact h ((Finset.mem_filter.mp hk).2.symm.trans (Finset.mem_filter.mp hy).2)
  let g : ∀ z, (S z → ℕ) → ℕ ⊕ (J → I → ℕ)
    | .inl k => fun x => .inl (x ⟨.inl k, by simp [S, owner]⟩)
    | .inr w => fun x => .inr (fun j i => x ⟨.inr (w,j,i), by simp [S, owner]⟩)
  refine (ClockGroupedObservations.independent_grouped (measurable_soundCount hd N)
    (independent_soundCounts hd r N hl hu) S hS g).congr ?_
  intro z
  have hc := ClockCountCard.ae_soundCount_card hd r N hl hu
  cases z with
  | inl k =>
    have hg := ClockCountCard.ae_soundCount_card hdc r N ha hb
    filter_upwards [hc, hg] with ω hω hω'
    change Sum.inl (X (.inl k) ω) = Sum.inl (soundCount c a b N k ω)
    exact congrArg Sum.inl ((hω (.inl k)).trans (hω' k).symm)
  | inr w =>
    have hloc (p q : J × I) (hpq : p ≠ q) (he : labels w p.2 = labels w q.2) :
        Disjoint (Ioc (s w p.1) (t w p.1)) (Ioc (s w q.1) (t w q.1)) :=
      hdw (w,p) (w,q) (fun h => hpq (congrArg Prod.snd h)) he
    have hg := ClockCountCard.ae_soundCount_card hloc r N (fun p => hs w p.1) (fun p => ht w p.1)
    filter_upwards [hc, hg] with ω hω hω'
    change Sum.inr (fun j i => X (.inr (w,j,i)) ω) =
      Sum.inr (gridRead (labels w) (s w) (t w) N ω)
    congr 1
    funext j i
    exact (hω (.inr (w,j,i))).trans (hω' (j,i)).symm


variable [DecidableEq I]

def mixedWords (c : C → Clock) (a b : C → ℝ) (labels : W → I → Clock)
    (s t : W → ℝ) (N : ℕ) (z : C ⊕ W) (ω : Sample) : ℕ ⊕ List I :=
  match z with
  | .inl k => .inl (soundCount c a b N k ω)
  | .inr w => .inr ((windowWord (labels w) (s w) (t w) ω).map Prod.snd)

omit [Fintype W] in
/-- All sets of mixed observations have null-measurable preimages. -/
theorem mixedWords_null_preimage
    (r : ℝ≥0) (c : C → Clock) (a b : C → ℝ) (labels : W → I → Clock)
    (s t : W → ℝ) (N : ℕ) (hs : ∀ w, 0 ≤ s w) (hst : ∀ w, s w < t w)
    (hinj : ∀ w, Function.Injective (labels w))
    (hdc : ∀ k l, k ≠ l → c k = c l → Disjoint (Ioc (a k) (b k)) (Ioc (a l) (b l)))
    (z : C ⊕ W) (A : Set (ℕ ⊕ List I)) :
    NullMeasurableSet (mixedWords c a b labels s t N z ⁻¹' A) (law r) := by
  cases z with
  | inl k =>
    change NullMeasurableSet (soundCount c a b N k ⁻¹' (Sum.inl ⁻¹' A)) (law r)
    exact ((measurable_soundCount hdc N k) (Set.to_countable _).measurableSet).nullMeasurableSet
  | inr w =>
    have he : mixedWords c a b labels s t N (.inr w) ⁻¹' A =
        ⋃ v : (Sum.inr ⁻¹' A : Set (List I)),
          {ω | (windowWord (labels w) (s w) (t w) ω).map Prod.snd = v.1} := by
      ext ω
      simp [mixedWords]
    rw [he]
    exact NullMeasurableSet.iUnion (fun v =>
      nullMeasurable_shifted_wordFiber r (labels w) (hinj w) (hs w) (hst w) v.1)

/-- Counts and chronological words are independent on a common sample provided
distinct observations never request the same clock in intersecting time windows. -/
theorem independent_mixedWords [MeasurableSpace (ℕ ⊕ List I)]
    (r : ℝ≥0) (c : C → Clock) (a b : C → ℝ) (labels : W → I → Clock)
    (s t : W → ℝ) (N : ℕ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, b k ≤ N)
    (hs : ∀ w, 0 ≤ s w) (hst : ∀ w, s w < t w) (ht : ∀ w, t w ≤ N)
    (hinj : ∀ w, Function.Injective (labels w))
    (hdc : ∀ k l, k ≠ l → c k = c l → Disjoint (Ioc (a k) (b k)) (Ioc (a l) (b l)))
    (hdm : ∀ k w i, c k = labels w i →
      Disjoint (Ioc (a k) (b k)) (Ioc (s w) (t w)))
    (hdw : ∀ w v, w ≠ v → ∀ i j, labels w i = labels v j →
      Disjoint (Ioc (s w) (t w)) (Ioc (s v) (t v))) :
    iIndepFun (mixedWords c a b labels s t N) (law r) := by
  let lo (n : ℕ) (w : W) (k : Fin (2^n)) := leftShift (s w) (t w) k
  let up (n : ℕ) (w : W) (k : Fin (2^n)) := rightShift (s w) (t w) k
  let Y := mixedWords c a b labels s t N
  let f (n : ℕ) : ℕ ⊕ (Fin (2^n) → I → ℕ) → ℕ ⊕ List I :=
    Sum.elim Sum.inl (fun x => Sum.inr (readCounts x))
  let Yn (n : ℕ) (z : C ⊕ W) := f n ∘ mixedGrid c a b labels (lo n) (up n) N z
  have hsub (n : ℕ) (w : W) (j : Fin (2^n)) :
      Ioc (lo n w j) (up n w j) ⊆ Ioc (s w) (t w) :=
    fun _ hx => ⟨(leftShift_ge _ _ _ (hst w).le).trans_lt hx.1,
      hx.2.trans (rightShift_le _ _ _ (hst w).le)⟩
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
    · exact (hdw w v hw i j he).mono (hsub n w k) (hsub n v l)
  have hlo (n : ℕ) (w : W) (j : Fin (2^n)) : 0 ≤ lo n w j :=
    (hs w).trans (leftShift_ge _ _ _ (hst w).le)
  have hup (n : ℕ) (w : W) (j : Fin (2^n)) : up n w j ≤ N :=
    (rightShift_le _ _ _ (hst w).le).trans (ht w)
  letI (n : ℕ) : MeasurableSpace (ℕ ⊕ (Fin (2^n) → I → ℕ)) := ⊤
  letI (n : ℕ) : DiscreteMeasurableSpace (ℕ ⊕ (Fin (2^n) → I → ℕ)) :=
    ⟨fun _ => trivial⟩
  have hi (n : ℕ) : iIndepFun (Yn n) (law r) := by
    have h := independent_mixedGrid r c a b labels (lo n) (up n) N ha hb
      (hlo n) (hup n) hdc
      (fun k w j i h => (hdm k w i h).mono Set.Subset.rfl (hsub n w j)) (hds n)
    exact h.comp (fun _ => f n) (fun _ => measurable_of_countable _)
  refine ClockIndependenceLimit.independent_obs_stabilized (law r) Y Yn ?_ ?_ hi ?_
  · exact fun z A _ => mixedWords_null_preimage r c a b labels s t N hs hst hinj hdc z A
  · intro n z
    cases z with
    | inl k => exact (measurable_of_countable Sum.inl).comp (measurable_soundCount hdc N k)
    | inr w =>
      apply (measurable_of_countable (fun x => Sum.inr (readCounts x))).comp
      exact measurable_gridRead _ _ _ N (fun j k h => shifted_disjoint (hst w) h) (hinj w)
  · intro z
    cases z with
    | inl k => exact Filter.Eventually.of_forall (fun _ => Filter.Eventually.of_forall (fun _ => rfl))
    | inr w =>
      have hc := ae_all_iff.2 (fun n : ℕ =>
        grid_card_shifted r (labels w) (hinj w) (hs w) (hst w) N (ht w) (2^n))
      filter_upwards [hc,ae_windowWord r (labels w) (hinj w) (hs w)] with ω hω hword
      let v := windowWord (labels w) (s w) (t w) ω
      filter_upwards [dyadic_horizon_read (t w-s w) (sub_pos.mpr (hst w))
        (relativeWord (s w) v) (relative_sorted (s w) v hword.1)
        (relative_in_window v hword.2.1)] with n hn
      change Sum.inr (readCounts (gridRead (labels w) (lo n w) (up n w) N ω)) =
        (Sum.inr (v.map Prod.snd) : ℕ ⊕ List I)
      rw [show gridRead (labels w) (lo n w) (up n w) N ω =
          listCounts (binStamps (t w-s w) (2^n) (relativeWord (s w) v)) from hω n v hword,
        hn,relative_labels]

end
end PS.ClockMixedWindows
