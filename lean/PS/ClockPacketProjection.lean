import PS.ClockPacketRead
import PS.ClockWordObservers

/-! A single elementary word packet can be restricted to many subsets
of its physical clocks. These restrictions are exact readings of the same
packet, not independent copies, and can supply several finite reservoir
maps and gate bits simultaneously. -/
namespace PS.ClockPacketProjection
open Set MeasureTheory Filter ClockSpace ClockShiftedWord ClockWordObservers
open scoped NNReal ENNReal Classical
noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

def prelabel (e : A ↪ I) (i : I) : Option A :=
  if h : ∃ a, e a = i then some h.choose else none

theorem prelabel_some_iff (e : A ↪ I) (i : I) (a : A) :
    prelabel e i = some a ↔ e a = i := by
  unfold prelabel
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec, fun ha => e.injective (h.choose_spec.trans ha.symm)⟩
  · rename_i h
    exact ⟨fun h => (Option.noConfusion h),fun ha => (h ⟨a,ha⟩).elim⟩

def project (e : A ↪ I) (w : List (ℝ × I)) : List (ℝ × A) :=
  w.filterMap fun p => (prelabel e p.2).map (fun a => (p.1,a))

theorem project_mem (e : A ↪ I) (w : List (ℝ × I)) (x : ℝ) (a : A) :
    (x,a) ∈ project e w ↔ (x,e a) ∈ w := by
  rw [project,List.mem_filterMap]
  constructor
  · rintro ⟨⟨y,i⟩,hp,he⟩
    cases h : prelabel e i with
    | none => simp [h] at he
    | some b =>
      simp only [h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      obtain rfl := (prelabel_some_iff e i a).mp h
      exact hp
  · intro hp
    exact ⟨(x,e a),hp,by simp [(prelabel_some_iff e (e a) a).2 rfl]⟩

theorem project_sorted (e : A ↪ I) {w : List (ℝ × I)}
    (h : w.Pairwise (fun p q => p.1 < q.1)) :
    (project e w).Pairwise (fun p q => p.1 < q.1) := by
  rw [project,List.pairwise_filterMap]
  apply h.imp
  intro p q hp u hu v hv
  have h₁ : p.1 = u.1 := by
    cases h : prelabel e p.2 <;> simp [h] at hu
    exact congrArg Prod.fst hu
  have h₂ : q.1 = v.1 := by
    cases h : prelabel e q.2 <;> simp [h] at hv
    exact congrArg Prod.fst hv
  simpa [h₁,h₂] using hp

theorem exact_schedule_unique (labels : A → Clock) {s t : ℝ} (ω : Sample)
    {u v : List (ℝ × A)}
    (hu : IsWindowSchedule labels s t ω u) (hv : IsWindowSchedule labels s t ω v) :
    u = v := by
  let R : (ℝ × A) → (ℝ × A) → Prop := fun a b => a.1 < b.1
  letI : IsAntisymm (ℝ × A) R := ⟨fun _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim⟩
  letI : IsIrrefl (ℝ × A) R := ⟨fun _ => lt_irrefl _⟩
  apply List.Sorted.eq_of_mem_iff (r := R) hu.1 hv.1
  rintro ⟨x,a⟩
  exact ⟨fun h => (hv.2.2 x a (hu.2.1 _ h)).2 ((hu.2.2 x a (hu.2.1 _ h)).1 h),
    fun h => (hu.2.2 x a (hv.2.1 _ h)).2 ((hv.2.2 x a (hv.2.1 _ h)).1 h)⟩

theorem project_isSchedule (labels : I → Clock) (e : A ↪ I) {s t : ℝ} (ω : Sample)
    {u : List (ℝ × I)} (hu : IsWindowSchedule labels s t ω u) :
    IsWindowSchedule (labels ∘ e) s t ω (project e u) := by
  refine ⟨project_sorted e hu.1,?_,?_⟩
  · rintro ⟨x,a⟩ ha
    exact hu.2.1 _ ((project_mem e u x a).1 ha)
  · intro x a hx
    rw [project_mem]
    exact hu.2.2 x (e a) hx

theorem actual_packet_projection (r : ℝ≥0) (labels : I → Clock)
    (hinj : Function.Injective labels) (e : A ↪ I) {s t : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ ω ∂law r, project e (windowWord labels s t ω) =
      windowWord (labels ∘ e) s t ω := by
  filter_upwards [ae_windowWord r labels hinj (t := t) hs,
    ae_windowWord r (labels ∘ e) (hinj.comp e.injective) (t := t) hs] with ω hu hv
  exact exact_schedule_unique (labels ∘ e) ω (project_isSchedule labels e ω hu) hv

end
end PS.ClockPacketProjection
