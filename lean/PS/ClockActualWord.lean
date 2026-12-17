import PS.ClockSpaceFinite
import PS.HarrisWordPath
import PS.ClockNoTies
import Mathlib.Data.Finset.Sort

/-! A finite family of channels on the actual common clock space has a
strictly chronological finite schedule almost surely on every fixed bounded
positive horizon. This is not a statement of its probability distribution. -/
namespace PS.ClockActualWord

open PS.ClockSpace PS.ClockSpaceFinite PS.ClockNoTies Set MeasureTheory
open scoped NNReal

variable {I : Type*} [Finite I]

theorem exists_schedule (ω : Sample) (labels : I → Clock)
    (hinj : Function.Injective labels) (t : ℝ)
    (hf : ∀ a : Clock, ((Set.range fun k => mark a k ω) ∩ Ioc (0:ℝ) t).Finite)
    (htie : ∀ p q : Clock × ℕ,
      mark p.1 p.2 ω ≠ 0 → mark p.1 p.2 ω = mark q.1 q.2 ω → p = q) :
    ∃ w : List (ℝ × I), w.Pairwise (fun p q => p.1 < q.1) ∧
      (∀ p ∈ w, p.1 ∈ Ioc (0:ℝ) t) ∧
      ∀ x i, x ∈ Ioc (0:ℝ) t →
        ((x,i) ∈ w ↔ x ∈ Set.range (fun k => mark (labels i) k ω)) := by
  classical
  let D (i : I) := (Set.range fun k => mark (labels i) k ω) ∩ Ioc (0:ℝ) t
  let U := ⋃ i : I, D i
  have hU : U.Finite := Set.finite_iUnion (fun i => hf (labels i))
  let L := hU.toFinset.sort (· ≤ ·)
  have hL (x : ℝ) : x ∈ L ↔ x ∈ U := (Finset.mem_sort _).trans hU.mem_toFinset
  have hx (x : ℝ) (hx' : x ∈ L) : ∃ i, x ∈ D i := mem_iUnion.mp ((hL x).mp hx')
  let g (p : {x // x ∈ L}) : ℝ × I := (p.val, (hx p.val p.property).choose)
  have hg (p : {x // x ∈ L}) : p.val ∈ D (g p).2 := (hx p.val p.property).choose_spec
  refine ⟨L.attach.map g, ?_, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hs : L.Pairwise (fun x y => x < y) := Finset.sort_sorted_lt _
    have hi' : i < L.length := by simpa using hi
    have hj' : j < L.length := by simpa using hj
    simpa only [List.getElem_attach] using List.pairwise_iff_getElem.mp hs i j hi' hj' hij
  · intro p hp
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hp
    exact (hg z).2
  · intro x i hxt
    constructor
    · intro hp
      obtain ⟨z, hz, he⟩ := List.mem_map.mp hp
      have he1 := congrArg Prod.fst he
      have he2 := congrArg Prod.snd he
      change z.val = x at he1
      have hz' := hg z
      rw [he1, he2] at hz'
      exact hz'.1
    · intro hx'
      have hm : x ∈ D i := ⟨hx', hxt⟩
      have hxl : x ∈ L := (hL x).mpr (mem_iUnion.mpr ⟨i,hm⟩)
      let z : {x // x ∈ L} := ⟨x,hxl⟩
      refine List.mem_map.mpr ⟨z,List.mem_attach _ _, Prod.ext rfl ?_⟩
      obtain ⟨k,hk⟩ := (hg z).1
      obtain ⟨l,hl⟩ := hx'
      have hkl : mark (labels (g z).2) k ω = mark (labels i) l ω := hk.trans hl.symm
      have hzero : mark (labels (g z).2) k ω ≠ 0 := by
        change mark (labels (g z).2) k ω = x at hk
        rw [hk]
        exact (ne_of_gt hxt.1)
      exact hinj (congrArg Prod.fst (htie (labels (g z).2,k) (labels i,l) hzero hkl))

theorem ae_schedule (r : ℝ≥0) (labels : I → Clock)
    (hinj : Function.Injective labels) (t : ℝ) :
    ∀ᵐ ω ∂law r, ∃ w : List (ℝ × I), w.Pairwise (fun p q => p.1 < q.1) ∧
      (∀ p ∈ w, p.1 ∈ Ioc (0:ℝ) t) ∧
      ∀ x i, x ∈ Ioc (0:ℝ) t →
        ((x,i) ∈ w ↔ x ∈ Set.range (fun k => mark (labels i) k ω)) := by
  filter_upwards [ae_clock_finite r, nonzero_marks_no_ties r] with ω hf htie
  exact exists_schedule ω labels hinj t (fun a => hf a t) htie

abbrev BoxLabel (n m : ℕ) := Fin n ⊕ (Fin n × Fin m)

def boxLabel {n m : ℕ} : BoxLabel n m → Clock
  | .inl x => .inl x.val
  | .inr (x,y) => .inr (x.val,y.val)

theorem boxLabel_injective {n m : ℕ} : Function.Injective (@boxLabel n m) := by
  rintro (x | ⟨x,y⟩) (x' | ⟨x',y'⟩) h
  · exact congrArg Sum.inl (Fin.ext (Sum.inl.inj h))
  · cases h
  · cases h
  · have hh := Sum.inr.inj h
    exact congrArg Sum.inr (Prod.ext (Fin.ext (congrArg Prod.fst hh))
      (Fin.ext (congrArg Prod.snd hh)))

theorem occurs_crop_iff {ω : Sample} {n m : ℕ} {x : ℝ} (e : Clock) :
    HarrisWordPath.occurs (HarrisWordPath.crop (InfiniteMeasurable.marks enumeration ω) n m) e x ↔
    ∃ i : BoxLabel n m, boxLabel i = e ∧ x ∈ Set.range (fun k => mark (boxLabel i) k ω) := by
  classical
  have hrec (v : ℕ) : (InfiniteMeasurable.marks enumeration ω).recover v =
      Set.range (fun k => mark (.inl v) k ω) := rfl
  have harr (v w : ℕ) : (InfiniteMeasurable.marks enumeration ω).arrow v w =
      Set.range (fun k => mark (.inr (v,w)) k ω) := rfl
  constructor
  · intro he
    rcases e with v | ⟨v,w⟩
    · by_cases hv : v < n
      · exact ⟨.inl ⟨v,hv⟩,rfl,by
          simpa [HarrisWordPath.occurs,HarrisWordPath.crop,HarrisWordPath.onlySources,hv,hrec] using he⟩
      · simp [HarrisWordPath.occurs,HarrisWordPath.crop,HarrisWordPath.onlySources,hv] at he
    · by_cases hv : v < n <;> by_cases hw : w < m
      · exact ⟨.inr (⟨v,hv⟩,⟨w,hw⟩),rfl,by
          simpa [HarrisWordPath.occurs,HarrisWordPath.crop,HarrisWordPath.onlySources,hv,hw,harr] using he⟩
      all_goals simp [HarrisWordPath.occurs,HarrisWordPath.crop,HarrisWordPath.onlySources,hv,hw] at he
  · rintro ⟨i,rfl,hi⟩
    rcases i with v | ⟨v,w⟩
    · simpa [boxLabel,HarrisWordPath.occurs,HarrisWordPath.crop,HarrisWordPath.onlySources,v.isLt,hrec] using hi
    · simpa [boxLabel,HarrisWordPath.occurs,HarrisWordPath.crop,HarrisWordPath.onlySources,v.isLt,w.isLt,harr] using hi

theorem ae_cropped_word (r : ℝ≥0) (n m : ℕ) (t : ℝ) :
    ∀ᵐ ω ∂law r, ∃ w : List (ℝ × BoxLabel n m),
      w.Pairwise (fun p q => p.1 < q.1) ∧
      (∀ p ∈ w, p.1 ∈ Ioc (0:ℝ) t) ∧
      (∀ x i, x ∈ Ioc (0:ℝ) t →
        ((x,i) ∈ w ↔ x ∈ Set.range (fun k => mark (boxLabel i) k ω))) ∧
      HarrisWordPath.exactWord (HarrisWordPath.crop (InfiniteMeasurable.marks enumeration ω) n m)
        0 t (w.map fun p => (p.1,boxLabel p.2)) := by
  filter_upwards [ae_schedule r (@boxLabel n m) boxLabel_injective t] with ω h
  obtain ⟨w,hs,hi,hm⟩ := h
  refine ⟨w,hs,hi,hm,List.pairwise_map.mpr hs,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact hi q hq
  · intro x e hx hxt
    rw [occurs_crop_iff]
    constructor
    · rintro ⟨i,rfl,h⟩
      exact List.mem_map.mpr ⟨(x,i),(hm x i ⟨hx,hxt⟩).mpr h,rfl⟩
    · intro h
      obtain ⟨⟨v,i⟩,hvi,he⟩ := List.mem_map.mp h
      have he1 := congrArg Prod.fst he
      change v = x at he1
      subst v
      exact ⟨i,congrArg Prod.snd he,(hm x i ⟨hx,hxt⟩).mp hvi⟩

end PS.ClockActualWord
