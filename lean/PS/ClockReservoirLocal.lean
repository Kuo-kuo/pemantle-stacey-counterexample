import PS.ClockReverseReservoir
import PS.ClockFreshSupport

/-! A canonical reservoir word defined using only marks inside its
literal clock/window support. The earlier whole-history word agrees
almost surely; this version is local even on exceptional samples. -/
namespace PS.ClockReservoirLocal
open Set MeasureTheory ClockSpace ClockShiftedWord ClockActualReservoir ClockReverseReservoir
open scoped NNReal Classical
noncomputable section

def AgreeOn (S : Set (Clock × ℝ)) (ω ω' : Sample) : Prop :=
  ∀ a x, (a,x) ∈ S →
    (x ∈ Set.range (fun k => mark a k ω) ↔ x ∈ Set.range (fun k => mark a k ω'))

def scope {I : Type*} (labels : I → Clock) (s t : ℝ) : Set (Clock × ℝ) :=
  {p | p.1 ∈ Set.range labels ∧ p.2 ∈ Ioc s t}

theorem agree_mono {S T : Set (Clock × ℝ)} {ω ω' : Sample} (h : S ⊆ T)
    (ha : AgreeOn T ω ω') : AgreeOn S ω ω' :=
  fun a x hx => ha a x (h hx)

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem schedule_unique {labels : I → Clock} {s t : ℝ} {ω : Sample}
    {w v : List (ℝ × I)} (hw : IsWindowSchedule labels s t ω w)
    (hv : IsWindowSchedule labels s t ω v) : w = v := by
  let R : (ℝ × I) → (ℝ × I) → Prop := fun a b => a.1 < b.1
  letI : IsAntisymm (ℝ × I) R := ⟨fun a b hab hba => (lt_asymm hab hba).elim⟩
  letI : IsIrrefl (ℝ × I) R := ⟨fun a => lt_irrefl a.1⟩
  apply List.Sorted.eq_of_mem_iff (r := R) hw.1 hv.1
  rintro ⟨x,i⟩
  constructor
  · intro h
    have hxt := hw.2.1 _ h
    exact (hv.2.2 x i hxt).mpr ((hw.2.2 x i hxt).mp h)
  · intro h
    have hxt := hv.2.1 _ h
    exact (hw.2.2 x i hxt).mpr ((hv.2.2 x i hxt).mp h)

omit [Fintype I] [DecidableEq I] in
theorem schedule_congr (labels : I → Clock) (s t : ℝ) {ω ω' : Sample}
    (h : AgreeOn (scope labels s t) ω ω') (w : List (ℝ × I)) :
    IsWindowSchedule labels s t ω w ↔ IsWindowSchedule labels s t ω' w := by
  have hh (x : ℝ) (i : I) (hx : x ∈ Ioc s t) :=
    h (labels i) x ⟨⟨i,rfl⟩,hx⟩
  constructor
  · intro hw
    exact ⟨hw.1,hw.2.1,fun x i hx => (hw.2.2 x i hx).trans (hh x i hx)⟩
  · intro hw
    exact ⟨hw.1,hw.2.1,fun x i hx => (hw.2.2 x i hx).trans (hh x i hx).symm⟩

def localWord (labels : I → Clock) (s t : ℝ) (ω : Sample) : List (ℝ × I) :=
  if h : ∃ w, IsWindowSchedule labels s t ω w then h.choose else []

omit [Fintype I] [DecidableEq I] in
theorem localWord_congr (labels : I → Clock) (s t : ℝ) {ω ω' : Sample}
    (h : AgreeOn (scope labels s t) ω ω') :
    localWord labels s t ω = localWord labels s t ω' := by
  have he : (∃ w, IsWindowSchedule labels s t ω w) ↔
      (∃ w, IsWindowSchedule labels s t ω' w) :=
    exists_congr (schedule_congr labels s t h)
  by_cases hh : ∃ w, IsWindowSchedule labels s t ω w
  · have hh' := he.mp hh
    rw [localWord, dif_pos hh, localWord, dif_pos hh']
    exact schedule_unique ((schedule_congr labels s t h _).mp hh.choose_spec) hh'.choose_spec
  · rw [localWord,dif_neg hh,localWord,dif_neg (fun hh' => hh (he.mpr hh'))]

theorem localWord_ae (r : ℝ≥0) (labels : I → Clock) (hinj : Function.Injective labels)
    {s t : ℝ} (hs : 0 ≤ s) :
    localWord labels s t =ᵐ[law r] windowWord labels s t := by
  filter_upwards [ae_windowWord r labels hinj (t := t) hs] with ω hw
  have he : ∃ w, IsWindowSchedule labels s t ω w := ⟨_,hw⟩
  rw [localWord,dif_pos he]
  exact schedule_unique he.choose_spec hw

/-- A single conull event validates locality for every real cut, not
just each cut separately. Integer horizons dominate every finite time. -/
theorem localWord_ae_all (r : ℝ≥0) (labels : I → Clock) (hinj : Function.Injective labels) :
    ∀ᵐ ω ∂law r, ∀ s t : ℝ, 0 ≤ s → localWord labels s t ω = windowWord labels s t ω := by
  have H := ae_all_iff.2 (fun n : ℕ => ClockChronologicalLaw.ae_timedWord r labels hinj (n:ℝ))
  filter_upwards [H] with ω hω
  intro s t hs
  obtain ⟨n,hn⟩ := exists_nat_ge t
  let v := (ClockChronologicalLaw.timedWord labels n ω).filter (fun p => decide (p.1 ≤ t))
  have hv : ClockChronologicalLaw.IsSchedule labels t ω v := by
    have hN := hω n
    refine ⟨hN.1.sublist List.filter_sublist, ?_, ?_⟩
    · intro p hp
      obtain ⟨hp,hpt⟩ := List.mem_filter.mp hp
      exact ⟨(hN.2.1 _ hp).1, of_decide_eq_true hpt⟩
    · intro x i hx
      simp only [v,List.mem_filter,decide_eq_true_eq,hx.2,and_true]
      exact hN.2.2 x i ⟨hx.1,hx.2.trans hn⟩
  have ht : ClockChronologicalLaw.IsSchedule labels t ω (ClockChronologicalLaw.timedWord labels t ω) := by
    have he : ∃ w, ClockChronologicalLaw.IsSchedule labels t ω w := ⟨v,hv⟩
    rw [ClockChronologicalLaw.timedWord,dif_pos he]
    exact he.choose_spec
  have hw : IsWindowSchedule labels s t ω (windowWord labels s t ω) := by
    refine ⟨ht.1.sublist List.filter_sublist,?_,?_⟩
    · intro p hp
      obtain ⟨hp,hp'⟩ := List.mem_filter.mp hp
      exact ⟨of_decide_eq_true hp',(ht.2.1 _ hp).2⟩
    · intro x i hx
      simp only [windowWord,List.mem_filter,decide_eq_true_eq,hx.1,and_true]
      exact ht.2.2 x i ⟨hs.trans_lt hx.1,hx.2⟩
  have he : ∃ w, IsWindowSchedule labels s t ω w := ⟨_,hw⟩
  rw [localWord,dif_pos he]
  exact schedule_unique he.choose_spec hw

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Fold the actual local word, reversing order and arrow orientation
on a backward test. This uses no resampling or altered time convention. -/
def localMap (rev : Bool) (G : SimpleGraph V) (e : V ↪ ℕ)
    (s t : ℝ) (ω : Sample) : HarrisWindow.SharedMap V :=
  let w := (localWord (clockLabels e) s t ω).map Prod.snd
  HarrisWindow.applyWord G (if rev then turn w else w)

omit [Fintype V] in
theorem localMap_congr (rev : Bool) (G : SimpleGraph V) (e : V ↪ ℕ)
    (s t : ℝ) {ω ω' : Sample} (h : AgreeOn (scope (clockLabels e) s t) ω ω') :
    localMap rev G e s t ω = localMap rev G e s t ω' := by
  simp only [localMap,localWord_congr _ _ _ h]

theorem localMap_ae (r : ℝ≥0) (rev : Bool) (G : SimpleGraph V) (e : V ↪ ℕ)
    {s t : ℝ} (hs : 0 ≤ s) :
    localMap rev G e s t =ᵐ[law r] orientedMap rev G e s t := by
  filter_upwards [localWord_ae r (clockLabels e) (clockLabels_injective e) (t := t) hs] with ω hw
  cases rev <;> simp [localMap,orientedMap,actualMap,reverseActualMap,reverseLabelsIn,labelsIn,hw]

theorem localMap_ae_all (r : ℝ≥0) (G : SimpleGraph V) (e : V ↪ ℕ) :
    ∀ᵐ ω ∂law r, ∀ (rev : Bool) (s t : ℝ), 0 ≤ s →
      localMap rev G e s t ω = orientedMap rev G e s t ω := by
  filter_upwards [localWord_ae_all r (clockLabels e) (clockLabels_injective e)] with ω hω
  intro rev s t hs
  cases rev <;> simp [localMap,orientedMap,actualMap,reverseActualMap,reverseLabelsIn,labelsIn,hω s t hs]

omit [Fintype I] [DecidableEq I] in
theorem localWord_of_le (labels : I → Clock) {s t : ℝ} (h : t ≤ s) (ω : Sample) :
    localWord labels s t ω = [] := by
  have he : IsWindowSchedule labels s t ω [] := by
    refine ⟨List.Pairwise.nil, ?_, ?_⟩
    · simp
    · intro x i hx
      exact (not_lt_of_ge (hx.2.trans h) hx.1).elim
  have hx : ∃ w, IsWindowSchedule labels s t ω w := ⟨[],he⟩
  rw [localWord,dif_pos hx]
  exact schedule_unique hx.choose_spec he

omit [Fintype V] in
theorem localMap_of_le (rev : Bool) (G : SimpleGraph V) (e : V ↪ ℕ)
    {s t : ℝ} (h : t ≤ s) (ω : Sample) : localMap rev G e s t ω = id := by
  cases rev <;> simp [localMap,localWord_of_le _ h,turn,HarrisWindow.applyWord]

theorem localMap_null (r : ℝ≥0) (rev : Bool) (G : SimpleGraph V) (e : V ↪ ℕ)
    {s t : ℝ} (hs : 0 ≤ s) (M : HarrisWindow.SharedMap V) :
    NullMeasurableSet {ω | localMap rev G e s t ω = M} (law r) := by
  by_cases hst : s < t
  · let F (w : List (HarrisWindow.Label V)) := HarrisWindow.applyWord G (if rev then turn w else w)
    let U (w : List (HarrisWindow.Label V)) := {ω | labelsIn e s t ω = w}
    have hU (w : List (HarrisWindow.Label V)) : NullMeasurableSet (U w) (law r) := by
      simpa only [U, ClockReservoirWord.wordAtom, List.ofFn_get] using
        window_word_null e r hs hst (fun i : Fin w.length => w.get i)
    have hO : {ω | orientedMap rev G e s t ω = M} =
        ⋃ w : {w // F w = M}, U w.1 := by
      ext ω
      cases rev <;> simp [orientedMap,actualMap,reverseActualMap,reverseLabelsIn,F,U,
        and_comm, eq_comm]
    have hN : NullMeasurableSet {ω | orientedMap rev G e s t ω = M} (law r) := by
      rw [hO]
      exact NullMeasurableSet.iUnion fun w => hU w.1
    apply hN.congr
    filter_upwards [localMap_ae r rev G e (t := t) hs] with ω hw
    change (orientedMap rev G e s t ω = M) = (localMap rev G e s t ω = M)
    rw [hw]
  · have he : {ω | localMap rev G e s t ω = M} = {ω | id = M} := by
      ext ω
      simp only [Set.mem_setOf_eq,localMap_of_le rev G e (le_of_not_gt hst) ω]
    rw [he]
    by_cases h : (id : HarrisWindow.SharedMap V) = M <;> simp [h]

theorem concrete_scope_subset (Z : ℕ) {j : ℕ} (hj : ExpanderThreshold.start ≤ j)
    (s t : ℝ) :
    scope (clockLabels (ClockConcreteReservoir.embed Z j hj)) s t ⊆
      ClockFreshSupport.reservoir Z j hj := by
  rintro p ⟨⟨i,hi⟩,_⟩
  exact ⟨i,hi.symm⟩

end
end PS.ClockReservoirLocal
