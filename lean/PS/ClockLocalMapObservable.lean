import PS.ClockReservoirLocal
import PS.Hierarchy

/-! Exact (not merely completed) measurability of the deterministic local
word fold. Every finite word of witnessed marks is represented by a
countable list of channel/index pairs. -/
namespace PS.ClockLocalMapObservable
open Set MeasureTheory ClockSpace ClockReservoirLocal ClockShiftedWord
open scoped Classical
noncomputable section

variable {I : Type}

def indexWord (labels : I → Clock) (ids : List (I × ℕ)) (ω : Sample) : List (ℝ × I) :=
  ids.map fun p => (mark (labels p.1) p.2 ω, p.1)

theorem listed (labels : I → Clock) (ids : List (I × ℕ)) (ω : Sample)
    {x : ℝ} {i : I} (h : (x,i) ∈ indexWord labels ids ω) :
    ∃ k, mark (labels i) k ω = x := by
  obtain ⟨⟨a,k⟩,_,he⟩ := List.mem_map.mp h
  obtain ⟨hv, rfl⟩ := Prod.mk.inj he
  exact ⟨k,hv⟩

theorem indexed_exists (labels : I → Clock) {s t : ℝ} {ω : Sample}
    {w : List (ℝ × I)} (h : IsWindowSchedule labels s t ω w) :
    ∃ ids, indexWord labels ids ω = w := by
  have hw : ∀ (x : ℝ) (i : I), (x,i) ∈ w → ∃ k, mark (labels i) k ω = x :=
    fun x i hx => (h.2.2 x i (h.2.1 _ hx)).mp hx
  clear h
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons z zs ih =>
    obtain ⟨k,hk⟩ := hw z.1 z.2 (List.mem_cons_self)
    obtain ⟨ids,hids⟩ := ih (fun x i h => hw x i (List.mem_cons_of_mem _ h))
    exact ⟨(z.2,k)::ids, by simp [indexWord,hk,← hids,indexWord]⟩

theorem pair_mem_measurable (labels : I → Clock) (ids : List (I × ℕ)) (i : I) (k : ℕ) :
    MeasurableSet {ω | (mark (labels i) k ω,i) ∈ indexWord labels ids ω} := by
  induction ids with
  | nil => simp [indexWord]
  | cons z zs ih =>
    by_cases hi : i = z.1
    · subst hi
      simpa only [indexWord,List.map_cons,List.mem_cons,Prod.mk.injEq,and_true]
        using (measurableSet_eq_fun (measurable_mark (labels z.1) k)
          (measurable_mark (labels z.1) z.2)).union ih
    · simp only [indexWord,List.map_cons,List.mem_cons,Prod.mk.injEq,hi,and_false,false_or]
      exact ih

variable [Fintype I]

theorem pairwise_measurable (labels : I → Clock) (ids : List (I × ℕ)) :
    MeasurableSet {ω | (indexWord labels ids ω).Pairwise (fun p q => p.1 < q.1)} := by
  induction ids with
  | nil => simp [indexWord]
  | cons z zs ih =>
    have hh : MeasurableSet {ω | ∀ p ∈ zs,
      mark (labels z.1) z.2 ω < mark (labels p.1) p.2 ω} := by
      rw [setOf_forall]
      apply MeasurableSet.iInter
      intro p
      by_cases hp : p ∈ zs
      · simpa only [hp,true_implies] using
          measurableSet_lt (measurable_mark (labels z.1) z.2) (measurable_mark (labels p.1) p.2)
      · simp [hp]
    simpa only [indexWord,List.map_cons,List.pairwise_cons,List.forall_mem_map,Set.setOf_and] using hh.inter ih

theorem indexed_schedule_measurable (labels : I → Clock) (s t : ℝ) (ids : List (I × ℕ)) :
    MeasurableSet {ω | IsWindowSchedule labels s t ω (indexWord labels ids ω)} := by
  have he : {ω | IsWindowSchedule labels s t ω (indexWord labels ids ω)} =
      {ω | (indexWord labels ids ω).Pairwise (fun p q => p.1 < q.1)} ∩
      ({ω | ∀ p ∈ ids, mark (labels p.1) p.2 ω ∈ Ioc s t} ∩
       {ω | ∀ i k, mark (labels i) k ω ∈ Ioc s t →
         (mark (labels i) k ω,i) ∈ indexWord labels ids ω}) := by
    ext ω
    simp only [mem_inter_iff,mem_setOf_eq,IsWindowSchedule]
    constructor
    · rintro ⟨hp,ht,hc⟩
      exact ⟨hp,(by simpa only [indexWord,List.forall_mem_map] using ht),
        fun i k h => (hc _ i h).mpr ⟨k,rfl⟩⟩
    · rintro ⟨hp,ht,hc⟩
      refine ⟨hp,(by simpa only [indexWord,List.forall_mem_map] using ht), ?_⟩
      intro x i hx
      refine ⟨listed labels ids ω, ?_⟩
      rintro ⟨k,rfl⟩
      exact hc i k hx
  rw [he]
  have hm₁ : MeasurableSet {ω | ∀ p ∈ ids, mark (labels p.1) p.2 ω ∈ Ioc s t} := by
    rw [setOf_forall]
    apply MeasurableSet.iInter
    intro p
    by_cases hp : p ∈ ids
    · simpa only [hp,true_implies] using
        (measurable_mark (labels p.1) p.2) (measurableSet_Ioc (a := s) (b := t))
    · simp [hp]
  have hm₂ : MeasurableSet {ω | ∀ i k, mark (labels i) k ω ∈ Ioc s t →
      (mark (labels i) k ω,i) ∈ indexWord labels ids ω} := by
    rw [setOf_forall]
    apply MeasurableSet.iInter
    intro i
    rw [setOf_forall]
    apply MeasurableSet.iInter
    intro k
    simpa only [imp_iff_not_or] using
      ((measurable_mark (labels i) k) (measurableSet_Ioc (a := s) (b := t))).compl.union
        (pair_mem_measurable labels ids i k)
  exact (pairwise_measurable labels ids).inter (hm₁.inter hm₂)


theorem has_schedule_measurable (labels : I → Clock) (s t : ℝ) :
    MeasurableSet {ω | ∃ w, IsWindowSchedule labels s t ω w} := by
  rw [show {ω | ∃ w, IsWindowSchedule labels s t ω w} =
      ⋃ ids : List (I × ℕ), {ω | IsWindowSchedule labels s t ω (indexWord labels ids ω)} by
    ext ω
    simp only [mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨w,hw⟩
      obtain ⟨ids,he⟩ := indexed_exists labels hw
      exact ⟨ids,he.symm ▸ hw⟩
    · rintro ⟨ids,hi⟩
      exact ⟨_,hi⟩]
  exact MeasurableSet.iUnion (indexed_schedule_measurable labels s t)

theorem mapped_localWord_observable {β : Type} (F : List I → β) (labels : I → Clock) (s t : ℝ) :
    Hierarchy.Observable (fun ω => F ((localWord labels s t ω).map Prod.snd)) := by
  intro b
  have he : {ω | F ((localWord labels s t ω).map Prod.snd) = b} =
      (⋃ ids : {ids : List (I × ℕ) // F (ids.map Prod.fst) = b},
        {ω | IsWindowSchedule labels s t ω (indexWord labels ids.val ω)}) ∪
      ({ω | ∃ w, IsWindowSchedule labels s t ω w}ᶜ ∩ {ω | F [] = b}) := by
    ext ω
    simp only [mem_setOf_eq,mem_union,mem_iUnion,mem_inter_iff,mem_compl_iff,Subtype.exists]
    by_cases h : ∃ w, IsWindowSchedule labels s t ω w
    · rw [localWord, dif_pos h]
      simp only [h,not_true_eq_false,false_and,or_false]
      constructor
      · intro hp
        obtain ⟨ids,hi⟩ := indexed_exists labels h.choose_spec
        refine ⟨ids, ?_, hi.symm ▸ h.choose_spec⟩
        rw [← hi] at hp
        simpa [indexWord,List.map_map,Function.comp_def] using hp
      · rintro ⟨ids,hF,hi⟩
        rw [schedule_unique h.choose_spec hi]
        simpa [indexWord,List.map_map,Function.comp_def] using hF
    · rw [localWord,dif_neg h,List.map_nil]
      simp only [h,not_false_eq_true,true_and]
      constructor
      · exact Or.inr
      · rintro (⟨ids,_,hi⟩ | hb)
        · exact (h ⟨_,hi⟩).elim
        · exact hb
  rw [he]
  have hU : MeasurableSet (⋃ ids : {ids : List (I × ℕ) // F (ids.map Prod.fst) = b},
      {ω | IsWindowSchedule labels s t ω (indexWord labels ids.val ω)}) :=
    MeasurableSet.iUnion fun i => indexed_schedule_measurable labels s t i.val
  refine hU.union ((has_schedule_measurable labels s t).compl.inter ?_)
  by_cases h : F [] = b <;> simp [h]

variable {V : Type} [Fintype V] [DecidableEq V]

theorem localMap_observable (rev : Bool) (G : SimpleGraph V) (e : V ↪ ℕ) (s t : ℝ) :
    Hierarchy.Observable (localMap rev G e s t) :=
  mapped_localWord_observable
    (fun w => HarrisWindow.applyWord G (if rev then ClockReverseReservoir.turn w else w))
    (ClockActualReservoir.clockLabels e) s t

end
end PS.ClockLocalMapObservable
