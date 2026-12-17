import PS.HarrisWindow
import PS.HarrisWordPath
import PS.ClockShiftedWord

/-! Deterministic realization of a finite reservoir word inside the
global Harris graph. Restricting an arrow to the reservoir changes no
recoveries along a path that stays in the reservoir. -/
namespace PS.ClockEmbeddedPaths
open Set Finset InfinitePath
open scoped Classical NNReal
noncomputable section

variable {V : Type} [DecidableEq V]

def liftLabel (e : V ↪ ℕ) : HarrisWindow.Label V → HarrisWordPath.Label
  | .inl x => .inl (e x)
  | .inr (x,y) => .inr (e x,e y)

def restrictedMarks (e : V ↪ ℕ) (M : Marks) : Marks where
  recover x := if x ∈ Set.range e then M.recover x else ∅
  arrow x y := if x ∈ Set.range e ∧ y ∈ Set.range e then M.arrow x y else ∅

omit [DecidableEq V] in
theorem restricted_clear (e : V ↪ ℕ) (M : Marks) {x : ℕ} (hx : x ∈ Set.range e)
    {s t : ℝ} :
    Clear (restrictedMarks e M) x s t ↔ Clear M x s t := by
  simp only [Clear,restrictedMarks,if_pos hx]

omit [DecidableEq V] in
theorem restricted_arrow_mem (e : V ↪ ℕ) (M : Marks) {x y : ℕ} {t : ℝ}
    (h : t ∈ (restrictedMarks e M).arrow x y) :
    x ∈ Set.range e ∧ y ∈ Set.range e ∧ t ∈ M.arrow x y := by
  change t ∈ (if x ∈ Set.range e ∧ y ∈ Set.range e then M.arrow x y else ∅) at h
  split at h
  · rename_i he
    exact ⟨he.1,he.2,h⟩
  · exact False.elim h

omit [DecidableEq V] in
theorem restricted_reach_lift (G : PS.Graph) (e : V ↪ ℕ) (M : Marks)
    {x y : ℕ} {s t : ℝ} {k : ℕ} (h : Reach G (restrictedMarks e M) x s y t k) :
    x ∈ Set.range e → Reach G M x s y t k := by
  induction h with
  | stay htime hc =>
    intro hx
    exact .stay htime ((restricted_clear e M hx).1 hc)
  | send htime hedge harrow hc _ ih =>
    intro hx
    obtain ⟨_,hy,ha⟩ := restricted_arrow_mem e M harrow
    exact .send htime hedge ha ((restricted_clear e M hx).1 hc) (ih hy)

theorem image_applyLabel (G : PS.Graph) (e : V ↪ ℕ) (H : SimpleGraph V)
    (hAdj : ∀ x y, G.Adj (e x) (e y) ↔ H.Adj x y)
    (a : HarrisWindow.Label V) (S : Finset V) :
    (e '' (↑(HarrisWindow.applyLabel H a S) : Set V)) =
      HarrisWordPath.applyLabel G (liftLabel e a) (e '' (↑S : Set V)) := by
  classical
  rcases a with x | ⟨x,y⟩
  · ext z
    simp only [HarrisWindow.applyLabel, liftLabel, HarrisWordPath.applyLabel,
      Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, Finset.mem_erase]
    constructor
    · rintro ⟨v,⟨hv,hS⟩,rfl⟩
      exact ⟨⟨v,hS,rfl⟩,fun h => hv (e.injective h)⟩
    · rintro ⟨⟨v,hS,rfl⟩,hv⟩
      exact ⟨v,⟨fun h => hv (congrArg e h),hS⟩,rfl⟩
  · have hx : e x ∈ e '' (↑S : Set V) ↔ x ∈ S := by
      constructor
      · rintro ⟨u,hu,he⟩
        simpa only [e.injective he] using hu
      · intro hu
        exact ⟨x,hu,rfl⟩
    simp only [HarrisWindow.applyLabel, Jump.arrow, liftLabel, HarrisWordPath.applyLabel,hx,hAdj]
    by_cases h : x ∈ S ∧ H.Adj x y
    · rw [if_pos h]
      ext z
      simp only [Set.mem_setOf_eq,h.1,h.2,true_and]
      simp only [Set.mem_image,Finset.mem_coe,Finset.mem_insert]
      constructor
      · rintro ⟨u,hu,huz⟩
        rcases hu with rfl | hu
        · exact Or.inr huz.symm
        · exact Or.inl ⟨u,hu,huz⟩
      · rintro (⟨u,hu,huz⟩ | huz)
        · exact ⟨u,Or.inr hu,huz⟩
        · exact ⟨y,Or.inl rfl,huz.symm⟩
    · rw [if_neg h]
      ext z
      change z ∈ e '' (↑S : Set V) ↔ z ∈ e '' (↑S : Set V) ∨ (x ∈ S ∧ H.Adj x y ∧ z = e y)
      constructor
      · exact Or.inl
      · rintro (hz | ⟨hx,hy,_⟩)
        · exact hz
        · exact (h ⟨hx,hy⟩).elim

theorem embedded_fold (G : PS.Graph) (e : V ↪ ℕ) (H : SimpleGraph V)
    (hAdj : ∀ x y, G.Adj (e x) (e y) ↔ H.Adj x y)
    (w : List (HarrisWindow.Label V)) (S : Finset V) :
    e '' (↑(HarrisWindow.applyWord H w S) : Set V) =
      (w.map (liftLabel e)).foldl (fun A a => HarrisWordPath.applyLabel G a A) (e '' ↑S) := by
  unfold HarrisWindow.applyWord
  rw [HarrisWindow.word_eval]
  induction w generalizing S with
  | nil => rfl
  | cons a w ih =>
    simp only [List.foldl_cons,List.map_cons,id_eq]
    rw [← image_applyLabel G e H hAdj]
    exact ih _

/-- Finite-reservoir infection implies actual reachability in the source
space. Assigning the same finite word to all initial states is essential. -/
theorem reservoir_fold_path (G : PS.Graph) (e : V ↪ ℕ) (H : SimpleGraph V)
    (hAdj : ∀ x y, G.Adj (e x) (e y) ↔ H.Adj x y)
    (M : Marks) {s t : ℝ} (hst : s ≤ t)
    (w : List (ℝ × HarrisWindow.Label V))
    (hex : HarrisWordPath.exactWord (restrictedMarks e M) s t
      (w.map fun p => (p.1,liftLabel e p.2))) (S : Finset V) {y : V}
    (hy : y ∈ HarrisWindow.applyWord H (w.map Prod.snd) S) :
    ∃ x ∈ S, ∃ k, Reach G M (e x) s (e y) t k := by
  have hh := HarrisWordPath.chronological_word G (restrictedMarks e M)
    (w.map fun p => (p.1,liftLabel e p.2)) (e '' (↑S : Set V)) hst hex
  rw [List.foldl_map] at hh
  have hf := embedded_fold G e H hAdj (w.map Prod.snd) S
  simp only [List.map_map, List.foldl_map] at hf
  have hz : e y ∈ HarrisWordPath.evol G (restrictedMarks e M) s t (e '' (↑S : Set V)) := by
    rw [hh]
    change e y ∈ w.foldl (fun A p => HarrisWordPath.applyLabel G ((liftLabel e ∘ Prod.snd) p) A)
      (e '' (↑S : Set V))
    rw [← hf]
    exact ⟨y,hy,rfl⟩
  obtain ⟨_,⟨x,hx,rfl⟩,k,hpath⟩ := hz
  exact ⟨x,hx,k,restricted_reach_lift G e M hpath ⟨x,rfl⟩⟩

omit [DecidableEq V] in
theorem liftLabel_injective (e : V ↪ ℕ) : Function.Injective (liftLabel e) := by
  rintro (x|⟨x,y⟩) (z|⟨z,u⟩) h
  · exact congrArg Sum.inl (e.injective (Sum.inl.inj h))
  · cases h
  · cases h
  · obtain ⟨hx,hy⟩ := Prod.ext_iff.mp (Sum.inr.inj h)
    exact congrArg Sum.inr (Prod.ext (e.injective hx) (e.injective hy))

omit [DecidableEq V] in
theorem restricted_occurs (e : V ↪ ℕ) (M : Marks) (a : HarrisWordPath.Label) (t : ℝ) :
    HarrisWordPath.occurs (restrictedMarks e M) a t ↔
      ∃ b, liftLabel e b = a ∧ HarrisWordPath.occurs M a t := by
  rcases a with x | ⟨x,y⟩
  · change t ∈ (if x ∈ Set.range e then M.recover x else ∅) ↔ _
    split
    · rename_i hx
      obtain ⟨v,rfl⟩ := hx
      exact ⟨fun h => ⟨.inl v,rfl,h⟩,fun ⟨_,_,h⟩ => h⟩
    · rename_i hx
      constructor
      · exact False.elim
      · rintro ⟨(v|v),he,_⟩
        · exact (hx ⟨v,Sum.inl.inj he⟩).elim
        · cases he
  · change t ∈ (if x ∈ Set.range e ∧ y ∈ Set.range e then M.arrow x y else ∅) ↔ _
    split
    · rename_i hx
      obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := hx
      exact ⟨fun h => ⟨.inr (u,v),rfl,h⟩,fun ⟨_,_,h⟩ => h⟩
    · rename_i hx
      constructor
      · exact False.elim
      · rintro ⟨(u|⟨u,v⟩),he,_⟩
        · cases he
        · obtain ⟨hu,hv⟩ := Prod.ext_iff.mp (Sum.inr.inj he)
          exact (hx ⟨⟨u,hu⟩,⟨v,hv⟩⟩).elim

omit [DecidableEq V] in
theorem occurs_actual_mark (a : HarrisWordPath.Label) (t : ℝ) (ω : ClockSpace.Sample) :
    HarrisWordPath.occurs (InfiniteMeasurable.marks ClockSpace.enumeration ω) a t ↔
      t ∈ Set.range (fun k => ClockSpace.mark a k ω) := by
  rcases a with x | ⟨x,y⟩ <;> rfl

theorem actual_reservoir_word [Fintype V] (r : ℝ≥0) (e : V ↪ ℕ) {s t : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ ω ∂ClockSpace.law r,
      HarrisWordPath.exactWord (restrictedMarks e (InfiniteMeasurable.marks ClockSpace.enumeration ω)) s t
        ((ClockShiftedWord.windowWord (liftLabel e) s t ω).map (fun p => (p.1,liftLabel e p.2))) := by
  filter_upwards [ClockShiftedWord.ae_windowWord r (liftLabel e) (liftLabel_injective e) hs] with ω hw
  refine ⟨List.pairwise_map.mpr hw.1,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact hw.2.1 q hq
  · intro x a hx ht
    rw [restricted_occurs, occurs_actual_mark]
    constructor
    · rintro ⟨b,rfl,hb⟩
      exact List.mem_map.mpr ⟨(x,b),(hw.2.2 x b ⟨hx,ht⟩).mpr hb,rfl⟩
    · intro h
      obtain ⟨⟨y,b⟩, hb, he⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp he
      exact ⟨b,rfl,(hw.2.2 _ b ⟨hx,ht⟩).mp hb⟩

theorem actual_reservoir_reach [Fintype V] (r : ℝ≥0) (G : PS.Graph)
    (e : V ↪ ℕ) (H : SimpleGraph V) (hAdj : ∀ x y, G.Adj (e x) (e y) ↔ H.Adj x y)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ᵐ ω ∂ClockSpace.law r, ∀ S : Finset V, ∀ y ∈
      HarrisWindow.applyWord H ((ClockShiftedWord.windowWord (liftLabel e) s t ω).map Prod.snd) S,
      ∃ x ∈ S, ∃ k, Reach G (InfiniteMeasurable.marks ClockSpace.enumeration ω) (e x) s (e y) t k := by
  filter_upwards [actual_reservoir_word r e hs] with ω hω
  intro S y hy
  exact reservoir_fold_path G e H hAdj _ hst _ hω S hy

/-- A finite backward occupied vertex certifies a real forward suffix
to one of the target vertices. No reverse-time resampling is involved. -/
theorem backwards_witness (H : SimpleGraph V) (w : List (HarrisWindow.Label V))
    (T : Finset V) {z : V}
    (hz : z ∈ HarrisWindow.applyWord H (w.reverse.map HarrisWindow.backwards) T) :
    ∃ y ∈ T, y ∈ HarrisWindow.applyWord H w {z} := by
  classical
  have hnd : ¬ Disjoint ({z} : Finset V)
      (HarrisWindow.applyWord H (w.reverse.map HarrisWindow.backwards) T) := by
    intro h
    exact Finset.disjoint_left.mp h (Finset.mem_singleton_self z) hz
  have he := HarrisWindow.word_dual H w {z} T
  rw [Dual.miss, Dual.miss, if_neg hnd] at he
  by_contra hn
  have hd : Disjoint (HarrisWindow.applyWord H w {z}) T := by
    apply Finset.disjoint_left.mpr
    intro y hy ht
    exact hn ⟨y,ht,hy⟩
  rw [if_pos hd] at he
  norm_num at he

/-- The actual forward and backward sets on the two reservoir subwindows
use one physical sample. A common midpoint gives an actual global path. -/
theorem actual_reservoir_meeting [Fintype V] (r : ℝ≥0) (G : PS.Graph)
    (e : V ↪ ℕ) (H : SimpleGraph V) (hAdj : ∀ x y, G.Adj (e x) (e y) ↔ H.Adj x y)
    {s u t : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hut : u ≤ t) :
    ∀ᵐ ω ∂ClockSpace.law r, ∀ S T : Finset V, ∀ z : V,
      z ∈ HarrisWindow.applyWord H
        ((ClockShiftedWord.windowWord (liftLabel e) s u ω).map Prod.snd) S →
      z ∈ HarrisWindow.applyWord H
        (((ClockShiftedWord.windowWord (liftLabel e) u t ω).map Prod.snd).reverse.map
          HarrisWindow.backwards) T →
      ∃ x ∈ S, ∃ y ∈ T, ∃ k, Reach G (InfiniteMeasurable.marks ClockSpace.enumeration ω)
        (e x) s (e y) t k := by
  filter_upwards [actual_reservoir_reach r G e H hAdj hs hsu,
    actual_reservoir_reach r G e H hAdj (hs.trans hsu) hut] with ω hL hR
  intro S T z hzL hzR
  obtain ⟨x,hx,i,hl⟩ := hL S z hzL
  obtain ⟨y,hy,hyR⟩ := backwards_witness H _ T hzR
  obtain ⟨v,hv,j,hr⟩ := hR {z} y hyR
  have hv' : v = z := Finset.mem_singleton.mp hv
  subst v
  exact ⟨x,hx,y,hy,_,reach_comp hl hr⟩

end
end PS.ClockEmbeddedPaths
