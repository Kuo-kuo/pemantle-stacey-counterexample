import PS.InfinitePath
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn

/-! A deterministic bridge from one strictly chronological finite word
to actual timed Harris reachability. The left boundary is open and the
right boundary closed. No probability or distributional claim is used. -/
namespace PS.HarrisWordPath

open Set PS.InfinitePath

abbrev Label := ℕ ⊕ (ℕ × ℕ)
abbrev Stamp := ℝ × Label

def occurs (M : Marks) (e : Label) (t : ℝ) : Prop :=
  match e with
  | .inl x => t ∈ M.recover x
  | .inr (x,y) => t ∈ M.arrow x y

def applyLabel (G : Graph) : Label → Set ℕ → Set ℕ
  | .inl x, A => {y | y ∈ A ∧ y ≠ x}
  | .inr (x,y), A => {z | z ∈ A ∨ (x ∈ A ∧ G.Adj x y ∧ z = y)}

def evol (G : Graph) (M : Marks) (s t : ℝ) (A : Set ℕ) : Set ℕ :=
  {y | ∃ x ∈ A, ∃ k, Reach G M x s y t k}

def exactWord (M : Marks) (s t : ℝ) (w : List Stamp) : Prop :=
  w.Pairwise (fun x y => x.1 < y.1) ∧
    (∀ e ∈ w, s < e.1 ∧ e.1 ≤ t) ∧
    ∀ a e, s < a → a ≤ t → (occurs M e a ↔ (a,e) ∈ w)

theorem evol_comp (G : Graph) (M : Marks) (A : Set ℕ) {s a t : ℝ}
    (hs : s ≤ a) (ht : a ≤ t) :
    evol G M a t (evol G M s a A) = evol G M s t A := by
  ext y
  constructor
  · rintro ⟨v, ⟨x, hx, i, hi⟩, j, hj⟩
    exact ⟨x, hx, j+i, reach_comp hi hj⟩
  · rintro ⟨x, hx, k, h⟩
    obtain ⟨v, i, j, hi, hj⟩ := reach_cut h hs ht
    exact ⟨v, ⟨x, hx, i, hi⟩, j, hj⟩

theorem reach_same_time {G : Graph} {M : Marks} {a : ℝ} {x y k : ℕ}
    (h : Reach G M x a y a k) : x = y := by
  cases h with
  | stay => rfl
  | send ha _ _ _ hh => exact (not_lt_of_ge (reach_time hh) ha).elim

theorem evol_empty (G : Graph) (M : Marks) (A : Set ℕ) {s t : ℝ} (hst : s ≤ t)
    (h : exactWord M s t []) : evol G M s t A = A := by
  have noMark : ∀ a e, s < a → a ≤ t → ¬ occurs M e a :=
    fun _ _ ha ht hm => List.not_mem_nil ((h.2.2 _ _ ha ht).mp hm)
  ext y
  constructor
  · rintro ⟨x, hx, k, hr⟩
    cases hr with
    | stay => exact hx
    | @send x s y a z t k ha _ hm _ hh =>
        exact (noMark a (.inr (x,y)) ha (reach_time hh) hm).elim
  · intro hy
    exact ⟨y, hy, 0, .stay hst (fun a ha hv => noMark a (.inl y) hv.1 hv.2 ha)⟩

theorem single_marker {M : Marks} {s t a : ℝ} {e f : Label}
    (h : exactWord M s t [(t,e)]) (hsa : s < a) (hat : a ≤ t) (hm : occurs M f a) :
    a = t ∧ f = e := by
  have hh := (h.2.2 a f hsa hat).mp hm
  simpa only [List.mem_singleton, Prod.mk.injEq] using hh

theorem exact_single_at_right (G : Graph) (M : Marks) (A : Set ℕ) {s t : ℝ} (e : Label)
    (h : exactWord M s t [(t,e)]) : evol G M s t A = applyLabel G e A := by
  have hst := (h.2.1 (t,e) (by simp)).1
  have hmark : occurs M e t := (h.2.2 t e hst le_rfl).mpr (by simp)
  rcases e with v | ⟨v,w⟩
  · ext y
    constructor
    · rintro ⟨x, hx, k, hr⟩
      cases hr with
      | stay _ hc =>
          refine ⟨hx, ?_⟩
          intro he
          subst y
          exact hc t hmark ⟨hst, le_rfl⟩
      | @send x s y a z t k ha _ ham _ hh =>
          obtain ⟨_, he⟩ := single_marker h ha (reach_time hh) (show occurs M (.inr (x,y)) a from ham)
          contradiction
    · rintro ⟨hy, hne⟩
      refine ⟨y, hy, 0, .stay hst.le ?_⟩
      intro a ham hsa
      obtain ⟨_, he⟩ := single_marker h hsa.1 hsa.2 (show occurs M (.inl y) a from ham)
      exact hne (Sum.inl.inj he)
  · have clear (x : ℕ) : Clear M x s t := by
      intro a ham hsa
      obtain ⟨_, he⟩ := single_marker h hsa.1 hsa.2 (show occurs M (.inl x) a from ham)
      contradiction
    ext y
    constructor
    · rintro ⟨x, hx, k, hr⟩
      cases hr with
      | stay => exact Or.inl hx
      | @send x s y a z t k ha hadj ham _ hh =>
          obtain ⟨rfl, he⟩ := single_marker h ha (reach_time hh) (show occurs M (.inr (x,y)) a from ham)
          have eqpair := Sum.inr.inj he
          cases eqpair
          exact Or.inr ⟨hx, hadj, (reach_same_time hh).symm⟩
    · rintro (hy | ⟨hv, hadj, rfl⟩)
      · exact ⟨y, hy, 0, .stay hst.le (clear y)⟩
      · exact ⟨v, hv, 1, .send hst hadj hmark (clear v) (stay_now G M _ t)⟩

theorem exact_cons_split {M : Marks} {s t a : ℝ} {e : Label} {w : List Stamp}
    (h : exactWord M s t ((a,e)::w)) :
    s < a ∧ a ≤ t ∧ exactWord M s a [(a,e)] ∧ exactWord M a t w := by
  have hsa := h.2.1 (a,e) List.mem_cons_self
  obtain ⟨hbefore, hp⟩ := List.pairwise_cons.mp h.1
  have htim : ∀ z ∈ w, a < z.1 := hbefore
  refine ⟨hsa.1, hsa.2, ⟨by simp, ?_, ?_⟩, ⟨hp, ?_, ?_⟩⟩
  · intro z hz
    simp only [List.mem_singleton] at hz
    subst z
    exact ⟨hsa.1, le_rfl⟩
  · intro v f hv hva
    rw [h.2.2 v f hv (hva.trans hsa.2), List.mem_cons, List.mem_singleton]
    exact ⟨fun hm => hm.elim id (fun hh => ((not_lt_of_ge hva) (htim _ hh)).elim), Or.inl⟩
  · intro z hz
    exact ⟨htim z hz, (h.2.1 z (List.mem_cons_of_mem _ hz)).2⟩
  · intro v f hav hvt
    rw [h.2.2 v f (hsa.1.trans hav) hvt, List.mem_cons]
    refine ⟨fun hm => hm.elim ?_ id, Or.inr⟩
    intro he
    cases he
    exact (lt_irrefl _ hav).elim

/-- Exact agreement of the image of any starting set under real-time
reachability with the left fold of the one-event configurations. -/
theorem chronological_word (G : Graph) (M : Marks) (w : List Stamp) (A : Set ℕ)
    {s t : ℝ} (hst : s ≤ t) (h : exactWord M s t w) :
    evol G M s t A = w.foldl (fun S e => applyLabel G e.2 S) A := by
  induction w generalizing s A with
  | nil => exact evol_empty G M A hst h
  | cons p w ih =>
      rcases p with ⟨a,e⟩
      obtain ⟨hsa, hat, hfirst, htail⟩ := exact_cons_split h
      rw [← evol_comp G M A hsa.le hat, exact_single_at_right G M A e hfirst]
      exact ih _ hat htail

/-- Finite event times and absence of distinct simultaneous labels give an
exact chronological encoding. Identical marks have no multiplicity in the
underlying graphical set. -/
theorem exists_exactWord (M : Marks) (s t : ℝ)
    (hf : {a | s < a ∧ a ≤ t ∧ ∃ e, occurs M e a}.Finite)
    (htie : ∀ a, s < a → a ≤ t → ∀ e f, occurs M e a → occurs M f a → e = f) :
    ∃ w, exactWord M s t w := by
  classical
  let L := hf.toFinset.sort (· ≤ ·)
  let f (a : ℝ) : Label := if h : ∃ e, occurs M e a then h.choose else .inl 0
  have hL (a : ℝ) : a ∈ L ↔ s < a ∧ a ≤ t ∧ ∃ e, occurs M e a :=
    (Finset.mem_sort _).trans (hf.mem_toFinset)
  have hocc (a : ℝ) (ha : a ∈ L) : occurs M (f a) a := by
    have he := ((hL a).mp ha).2.2
    simpa only [f, dif_pos he] using he.choose_spec
  refine ⟨L.map (fun a => (a,f a)), ?_, ?_, ?_⟩
  · exact List.pairwise_map.mpr (Finset.sort_sorted_lt _)
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    exact ⟨((hL a).mp ha).1, ((hL a).mp ha).2.1⟩
  · intro a e has hat
    constructor
    · intro he
      have ha := (hL a).mpr ⟨has,hat,e,he⟩
      exact List.mem_map.mpr ⟨a, ha, congrArg (fun z => (a,z)) (htie a has hat _ _ (hocc a ha) he)⟩
    · intro he
      obtain ⟨v, hv, heq⟩ := List.mem_map.mp he
      cases heq
      exact hocc _ hv

def decode {n m a b : ℕ} (e : Letter n m a b) : Label :=
  match e.2 with
  | .inl _ => .inl e.1.val
  | .inr p => .inr (e.1.val, p.1.val)

theorem step_decode (G : Graph) (A : Set ℕ) {n m a b : ℕ} (e : Letter n m a b) :
    applyLabel G (decode e) A = step G A e := by
  rcases e with ⟨_, _ | ⟨_,_⟩⟩ <;> rfl

theorem run_decode (G : Graph) (A : Set ℕ) {n m a b k : ℕ} (w : Word n m a b k) :
    (List.ofFn (fun i => decode (w i))).foldl (fun S e => applyLabel G e S) A = run G A k w := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.ofFn_succ', List.concat_eq_append, List.foldl_append, ih,
        List.foldl_cons, List.foldl_nil, run, step_decode]

def onlySources (M : Marks) (n : ℕ) : Marks where
  recover x := if x < n then M.recover x else ∅
  arrow x y := if x < n then M.arrow x y else ∅

theorem exits_onlySources (G : Graph) (M : Marks) (A : Set ℕ) (n : ℕ) (t : ℝ) :
    exitsBy G M A n t ↔ exitsBy G (onlySources M n) A n t := by
  apply exitsBy_congr (G := G) (n := n) (t := t) (A := A)
  exact ⟨fun x hx => by simp [onlySources,hx], fun x hx _ _ => by simp [onlySources,hx]⟩

theorem outside_persists_time (G : Graph) (M : Marks) (A : Set ℕ) {n x : ℕ} {s t : ℝ}
    (hst : s ≤ t) (hx : n ≤ x) (hi : x ∈ evol G (onlySources M n) 0 s A) :
    x ∈ evol G (onlySources M n) 0 t A := by
  obtain ⟨y, hy, k, hr⟩ := hi
  have hc : Clear (onlySources M n) x s t := by
    intro a ha
    simp [onlySources, not_lt_of_ge hx] at ha
  exact ⟨y, hy, 0+k, reach_comp hr (.stay hst hc)⟩

/-- After stopping action from outside sources, the genuine Harris exit
event is the existing finite-word criterion for a chronological word
decoding exactly the relevant marks. -/
theorem escape_word_iff (G : Graph) (M : Marks) {n m a b k : ℕ} (w : Word n m a b k)
    (stamps : List Stamp) {t : ℝ} (ht : 0 ≤ t)
    (h : exactWord (onlySources M n) 0 t stamps)
    (he : stamps.map Prod.snd = List.ofFn (fun i => decode (w i))) :
    exitsBy G M {0} n t ↔ Esc G w := by
  rw [exits_onlySources]
  have hrun : evol G (onlySources M n) 0 t {0} = run G {0} k w := by
    rw [chronological_word G (onlySources M n) stamps {0} ht h]
    simpa only [List.foldl_map] using
      (show (stamps.map Prod.snd).foldl (fun S e => applyLabel G e S) {0} = run G {0} k w by
        rw [he, run_decode])
  constructor
  · rintro ⟨s, hs, hst, z, hz, hnz⟩
    exact ⟨z, hnz, hrun ▸ outside_persists_time G M {0} hst hnz hz⟩
  · rintro ⟨z, hnz, hz⟩
    refine ⟨t, ht, le_rfl, z, ?_, hnz⟩
    change z ∈ evol G (onlySources M n) 0 t {0}
    rwa [hrun]

/-- The finite clock alphabet may include nonedges below m but need retain
no channels to larger targets, provided no actual inside edge is lost. -/
def crop (M : Marks) (n m : ℕ) : Marks where
  recover x := (onlySources M n).recover x
  arrow x y := if y < m then (onlySources M n).arrow x y else ∅

theorem exits_crop (G : Graph) (M : Marks) (A : Set ℕ) {n m : ℕ} (t : ℝ)
    (h : ∀ x < n, ∀ y, G.Adj x y → y < m) :
    exitsBy G M A n t ↔ exitsBy G (crop M n m) A n t := by
  apply exitsBy_congr (G := G) (n := n) (t := t) (A := A)
  exact ⟨fun x hx => by simp [crop,onlySources,hx],
    fun x hx y ha => by simp [crop,onlySources,hx,h x hx y ha]⟩

/-- Deterministic uniformization boundary with exactly the finite candidate
source and target label ranges used by the countable word test. -/
theorem escape_cropped_word_iff (G : Graph) (M : Marks) {n m a b k : ℕ} (w : Word n m a b k)
    (stamps : List Stamp) {t : ℝ} (ht : 0 ≤ t)
    (hcover : ∀ x < n, ∀ y, G.Adj x y → y < m)
    (h : exactWord (crop M n m) 0 t stamps)
    (he : stamps.map Prod.snd = List.ofFn (fun i => decode (w i))) :
    exitsBy G M {0} n t ↔ Esc G w := by
  have hid : onlySources (crop M n m) n = crop M n m := by
    cases M
    simp only [crop, onlySources]
    congr 1
    · funext x
      by_cases hx : x < n <;> simp [hx]
    · funext x y
      by_cases hx : x < n <;> by_cases hy : y < m <;> simp [hx,hy]
  exact (exits_crop G M {0} t hcover).trans
    (escape_word_iff G (crop M n m) w stamps ht (hid.symm ▸ h) he)

theorem finite_box_targets (G : Graph) (hG : LocalFinite G) (n : ℕ) :
    ∃ m₀ ≥ n, ∀ m ≥ m₀, ∀ x < n, ∀ y, G.Adj x y → y < m := by
  refine ⟨max n (nextCap G hG n), le_max_left _ _, ?_⟩
  intro m hm x hx y hy
  exact (adj_lt_nextCap G hG hx hy).trans_le ((le_max_right _ _).trans hm)

end PS.HarrisWordPath
