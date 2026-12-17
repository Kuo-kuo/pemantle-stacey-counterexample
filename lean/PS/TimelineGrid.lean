import PS.HarrisWindow
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

/-! One common refinement for all candidate schedules. A cell is identified
by its left endpoint's rank in the sorted set of all proposed boundaries.
Half-open slices are chronological, share no cells past their common end,
and telescope to the proposed interval length. -/
open Finset
open scoped NNReal Classical
noncomputable section
namespace PS.TimelineGrid

def boundaries {A : Type} [Fintype A] (candidate : A → Finset ℝ) : Finset ℝ :=
  univ.biUnion candidate

theorem boundary_mem {A : Type} [Fintype A] (candidate : A → Finset ℝ)
    (a : A) {x : ℝ} (hx : x ∈ candidate a) : x ∈ boundaries candidate :=
  mem_biUnion.mpr ⟨a, mem_univ _, hx⟩

abbrev Cell (B : Finset ℝ) := Fin B.card

def time (B : Finset ℝ) (i : Cell B) : ℝ := B.orderEmbOfFin rfl i

theorem time_strict (B : Finset ℝ) : StrictMono (time B) :=
  (B.orderEmbOfFin rfl).strictMono

theorem time_mem (B : Finset ℝ) (i : Cell B) : time B i ∈ B :=
  orderEmbOfFin_mem B rfl i

theorem exists_rank {B : Finset ℝ} {t : ℝ} (ht : t ∈ B) : ∃ i, time B i = t := by
  have h : t ∈ Set.range (B.orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]
    exact ht
  exact h

def rank {B : Finset ℝ} {t : ℝ} (ht : t ∈ B) : Cell B := (exists_rank ht).choose

theorem time_rank {B : Finset ℝ} {t : ℝ} (ht : t ∈ B) : time B (rank ht) = t :=
  (exists_rank ht).choose_spec

def atNat (B : Finset ℝ) (k : ℕ) : ℝ := if h : k < B.card then time B ⟨k,h⟩ else 0

theorem atNat_cell (B : Finset ℝ) (i : Cell B) : atNat B i.val = time B i := by
  simp [atNat, i.isLt]

def len (B : Finset ℝ) (i : Cell B) : ℝ≥0 :=
  Real.toNNReal (atNat B (i.val+1) - time B i)

/-- The largest index has no physical successor; its length is explicitly
zero so it can never affect any interval. -/
def cellLen (B : Finset ℝ) (i : Cell B) : ℝ≥0 :=
  if i.val+1 < B.card then len B i else 0

def loc {n : ℕ} (p q : Fin n) (k : Fin (q.val-p.val)) : Fin n :=
  ⟨p.val+k.val, by have := k.isLt; have := q.isLt; omega⟩

def cells (B : Finset ℝ) (p q : Cell B) : List (Cell B) := List.ofFn (loc p q)

theorem mem_cells {B : Finset ℝ} {p q i : Cell B} :
    i ∈ cells B p q ↔ p ≤ i ∧ i < q := by
  rw [cells, List.mem_ofFn]
  constructor
  · rintro ⟨k, rfl⟩
    have := k.isLt
    change p.val ≤ p.val+k.val ∧ p.val+k.val < q.val
    omega
  · rintro ⟨h₁,h₂⟩
    change p.val ≤ i.val at h₁
    change i.val < q.val at h₂
    refine ⟨⟨i.val-p.val, by omega⟩, Fin.ext ?_⟩
    dsimp [loc]
    omega

theorem mem_cells_time {B : Finset ℝ} {p q i : Cell B} :
    i ∈ cells B p q ↔ time B p ≤ time B i ∧ time B i < time B q := by
  rw [mem_cells, (time_strict B).le_iff_le, (time_strict B).lt_iff_lt]

theorem nodup_cells (B : Finset ℝ) (p q : Cell B) : (cells B p q).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j h
  apply Fin.ext
  have hh := congrArg Fin.val h
  change p.val+i.val = p.val+j.val at hh
  omega

theorem cells_apart {B : Finset ℝ} {p q r s : Cell B} (h : q ≤ r) :
    Disjoint {i | i ∈ cells B p q} {i | i ∈ cells B r s} := by
  refine Set.disjoint_left.mpr ?_
  intro i h₁ h₂
  exact (lt_irrefl i) ((mem_cells.mp h₁).2.trans_le (h.trans (mem_cells.mp h₂).1))

theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (f (i+1) - f i) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

theorem loc_len {B : Finset ℝ} (p q : Cell B) (k : Fin (q.val-p.val)) :
    ((cellLen B (loc p q k)) : ℝ) =
      atNat B (p.val+k.val+1) - atNat B (p.val+k.val) := by
  have hk := k.isLt
  have hq := q.isLt
  have hi : p.val+k.val+1 < B.card := by omega
  have hh : p.val+k.val < B.card := by omega
  have hs : time B (loc p q k) ≤ time B ⟨p.val+k.val+1, hi⟩ :=
    (time_strict B).monotone (by show p.val+k.val ≤ p.val+k.val+1; omega)
  rw [cellLen, if_pos (show (loc p q k).val+1 < B.card from hi), len,
    show (loc p q k).val = p.val+k.val from rfl,
    show time B (loc p q k) = time B ⟨p.val+k.val, hh⟩ from rfl,
    atNat, dif_pos hi, atNat, dif_pos hh]
  exact Real.coe_toNNReal _ (sub_nonneg.mpr hs)

theorem sum_lengths {B : Finset ℝ} {p q : Cell B} (h : p ≤ q) :
    (((cells B p q).map (cellLen B)).sum : ℝ) = time B q - time B p := by
  have hpq : p.val ≤ q.val := h
  rw [cells, List.map_ofFn, List.sum_ofFn, NNReal.coe_sum]
  simp only [Function.comp_apply, loc_len]
  rw [Fin.sum_univ_eq_sum_range (fun i => atNat B (p.val+i+1) - atNat B (p.val+i))]
  simp only [Nat.add_assoc]
  rw [telescope (fun i => atNat B (p.val+i))]
  simp only [Nat.add_sub_of_le hpq, Nat.add_zero, atNat_cell]

theorem sum_lengths_nnreal {B : Finset ℝ} {p q : Cell B} (h : p ≤ q) :
    ((cells B p q).map (cellLen B)).sum = Real.toNNReal (time B q - time B p) := by
  ext
  change (((cells B p q).map (cellLen B)).sum : ℝ) = _
  rw [sum_lengths h, Real.coe_toNNReal _ (sub_nonneg.mpr ((time_strict B).monotone h))]

theorem chronological (B : Finset ℝ) (p q : Cell B) :
    (cells B p q).Pairwise (fun i k => time B i < time B k) := by
  rw [cells, List.pairwise_ofFn]
  intro i j h
  apply time_strict
  change p.val+i.val < p.val+j.val
  exact Nat.add_lt_add_left h _

theorem cells_append {B : Finset ℝ} {p q r : Cell B} (hpq : p ≤ q) (hqr : q ≤ r) :
    cells B p r = cells B p q ++ cells B q r := by
  have hp : p.val ≤ q.val := hpq
  have hq : q.val ≤ r.val := hqr
  apply List.ext_getElem
  · simp only [cells, List.length_ofFn, List.length_append]
    omega
  · intro i hi hj
    simp only [cells, List.getElem_append, List.length_ofFn, List.getElem_ofFn]
    split
    · rfl
    · apply Fin.ext
      simp only [loc]
      omega

theorem covers_time {B : Finset ℝ} {p q : Cell B} {x : ℝ}
    (hp : time B p ≤ x) (hq : x < time B q) :
    ∃! i : Cell B, i ∈ cells B p q ∧ time B i ≤ x ∧ x < atNat B (i.val+1) := by
  let E : Finset (Cell B) := univ.filter fun i => i ∈ cells B p q ∧ time B i ≤ x
  have hE : E.Nonempty := by
    refine ⟨p, mem_filter.mpr ⟨mem_univ _, mem_cells_time.mpr ⟨le_rfl, hp.trans_lt hq⟩, hp⟩⟩
  let i := E.max' hE
  have hi : i ∈ E := max'_mem _ _
  have hiC : i ∈ cells B p q := (mem_filter.mp hi).2.1
  have hiL : time B i ≤ x := (mem_filter.mp hi).2.2
  have hiQ : i.val+1 < B.card := by
    have hh : i.val < q.val := (mem_cells.mp hiC).2
    have hQ := q.isLt
    omega
  let k : Cell B := ⟨i.val+1, hiQ⟩
  have hiK : i < k := Nat.lt_succ_self _
  have hR : x < atNat B (i.val+1) := by
    rw [show atNat B (i.val+1) = time B k from atNat_cell _ k]
    apply lt_of_not_ge
    intro hk
    have hkE : k ∈ E := mem_filter.mpr ⟨mem_univ _, mem_cells_time.mpr
      ⟨(mem_cells_time.mp hiC).1.trans ((time_strict B).monotone hiK.le),
       hk.trans_lt hq⟩, hk⟩
    exact (not_lt_of_ge (le_max' _ _ hkE)) hiK
  refine ⟨i, ⟨hiC, hiL, hR⟩, ?_⟩
  intro j hj
  have hjE : j ∈ E := mem_filter.mpr ⟨mem_univ _, hj.1, hj.2.1⟩
  have hji : j ≤ i := le_max' _ _ hjE
  apply le_antisymm hji
  apply le_of_not_gt
  intro hn
  have hlt : j.val < i.val := hn
  have hj0 : j.val+1 < B.card := by have := i.isLt; omega
  have hj' : (⟨j.val+1, hj0⟩ : Cell B) ≤ i := hlt
  have hle : atNat B (j.val+1) ≤ time B i := by
    rw [show atNat B (j.val+1) = time B ⟨j.val+1, hj0⟩ from atNat_cell _ ⟨_,hj0⟩]
    exact (time_strict B).monotone hj'
  exact (not_lt_of_ge (hle.trans hiL)) hj.2.2

theorem cells_band {B : Finset ℝ} {p q : Cell B} {S : Set (Cell B)} {o : ℝ}
    (h : ∀ i ∈ cells B p q, i ∉ S) :
    ∀ i ∈ cells B p q, i ∈ Timeline.band S (fun i => time B i - o) (time B p-o) (time B q-o) := by
  intro i hi
  obtain ⟨hl, hr⟩ := mem_cells_time.mp hi
  exact ⟨h i hi, sub_le_sub_right hl _, sub_lt_sub_right hr _⟩


open Fresh
variable {I V : Type} {D : I → Type} [Fintype I] [∀ i, Fintype (D i)]
  [Fintype V] [DecidableEq V]
variable {P : Law D} {G : SimpleGraph V} {c : ℝ≥0} {B : Finset ℝ}

/-- Reservoir clocks are embedded in a larger product space, so gate
and lower-layer coordinates need not have the reservoir map alphabet. -/
structure Reservoir (P : Law D) (G : SimpleGraph V) (c : ℝ≥0) (B : Finset ℝ) where
  index : Cell B ↪ I
  map : Cell B → MapAt D V
  law : ∀ i, Marginal P G c (cellLen B i) (map i)
  reads : ∀ i A, Reads {index i} (map i A)

def Reservoir.slice (M : Reservoir P G c B) (i : Cell B) : Slice D V :=
  ⟨cellLen B i, M.map i, {M.index i}⟩

def Reservoir.play (M : Reservoir P G c B) (is : List (Cell B)) : MapAt D V :=
  fun A x => HarrisWindow.readCells is A (fun i A => M.map i A x)

theorem reservoir_reads (M : Reservoir P G c B) {is : List (Cell B)} {R : Set I}
    (h : ∀ i ∈ is, M.index i ∈ R) (A : Finset V) : Reads R (M.play is A) := by
  intro x y he
  apply HarrisWindow.readCells_local (R := {i | i ∈ is}) (fun _ hi => hi) A
  intro i hi
  funext Z
  exact M.reads i Z x y (fun k hk => by
    have hk' : k = M.index i := hk
    rw [hk']
    exact he _ (h i hi))

theorem reservoir_travel (M : Reservoir P G c B) (is : List (Cell B))
    (f : Finset V → ℝ) (A : Finset V) (x : World D) :
    travel f (is.map M.slice) A x = f (M.play is A x) := by
  induction is generalizing A with
  | nil => rfl
  | cons i is ih => exact ih (M.map i A x)

theorem reservoir_flow (M : Reservoir P G c B) (is : List (Cell B))
    {f : Finset V → ℝ} (hf : Middle.UnitVal f)
    (hc : (c:ℝ) = Jump.capacity V Scale.lam) (hp : 0 < (c:ℝ)) (A : Finset V) :
    flow G c f (is.map M.slice) A =
      Middle.window G Scale.lam c ((is.map (cellLen B)).sum) f A := by
  have he : flow G c f (is.map M.slice) A = flow G c f
      (is.map (HarrisWindow.gridSlice (V:=V) (cellLen B))) A := by
    induction is generalizing A with
    | nil => rfl
    | cons i is ih =>
      change Middle.window G Scale.lam c (cellLen B i) (flow G c f (is.map M.slice)) A =
        Middle.window G Scale.lam c (cellLen B i)
          (flow G c f (is.map (HarrisWindow.gridSlice (V:=V) (cellLen B)))) A
      rw [funext ih]
  exact he.trans (HarrisWindow.flow_grid G hc hp (cellLen B) is hf A)

theorem reservoir_law (M : Reservoir P G c B) (is : List (Cell B)) (hd : is.Nodup)
    (hc : (c:ℝ) = Jump.capacity V Scale.lam) (hp : 0 < (c:ℝ)) :
    Marginal P G c ((is.map (cellLen B)).sum) (M.play is) := by
  intro A Z
  have he : flag (M.play is A) Z = travel (Dual.point Z) (is.map M.slice) A := by
    funext x
    rw [reservoir_travel]
    simp [flag, Dual.point, eq_comm]
  rw [he, travel_law P _ hc hp, reservoir_flow M is (Dual.point_unit Z) hc hp A]
  · intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact M.law i
  · intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact M.reads i
  · rw [List.pairwise_map]
    exact hd.imp fun h => by
      simpa [Reservoir.slice, M.index.injective.eq_iff] using h

/-- Instantiate a reservoir piece of any candidate schedule using the
same elementary grid as all the other pieces and candidate schedules. -/
def bandPiece (M : Reservoir P G c B) (hc : (c:ℝ) = Jump.capacity V Scale.lam)
    (hp : 0 < (c:ℝ)) (S : Set I) (τ : I → ℝ) (o a b : ℝ) (t : ℝ≥0)
    (ha : o+a ∈ B) (hb : o+b ∈ B) (ht : (t:ℝ) = b-a)
    (hτ : ∀ i, τ (M.index i) = time B i - o) (hS : ∀ i, M.index i ∉ S) :
    Timeline.Piece P G c t (Timeline.band S τ a b) where
  map := M.play (cells B (rank ha) (rank hb))
  law := by
    have hle : rank ha ≤ rank hb := by
      apply (time_strict B).le_iff_le.mp
      rw [time_rank, time_rank]
      have ht0 : 0 ≤ (t:ℝ) := t.property
      linarith
    have hsum : ((cells B (rank ha) (rank hb)).map (cellLen B)).sum = t := by
      apply NNReal.eq
      rw [sum_lengths hle, time_rank, time_rank, ht]
      ring
    rw [← hsum]
    exact reservoir_law M _ (nodup_cells _ _ _) hc hp
  locality A := reservoir_reads M (fun i hi => by
    obtain ⟨hl,hr⟩ := mem_cells_time.mp hi
    rw [time_rank] at hl hr
    refine ⟨hS i, ?_, ?_⟩ <;> rw [hτ] <;> linarith) A


theorem play_append (M : Reservoir P G c B) {p q r : Cell B}
    (hp : p ≤ q) (hq : q ≤ r) (A : Finset V) (x : World D) :
    M.play (cells B p r) A x =
      M.play (cells B q r) (M.play (cells B p q) A x) x := by
  rw [cells_append hp hq]
  exact HarrisWindow.readCells_append _ _ _ _

/-- The reservoir cuts for one schedule, all expressed in absolute time
relative to the selected midpoint. They may be pooled over candidates
using `boundaries`; each schedule uses the same resulting reservoir. -/
structure Cuts (B : Finset ℝ) (o : ℝ) (u : ℝ≥0) (t s : ℕ → ℝ≥0) : Prop where
  A : ∀ i, o + (-(u:ℝ) - (t i:ℝ)) ∈ B
  B₀ : o + (-(u:ℝ)) ∈ B
  C₀ : o + 0 ∈ B
  E₀ : o + (u:ℝ) ∈ B
  E : ∀ i, o + ((u:ℝ) + (s i:ℝ)) ∈ B

def table (M : Reservoir P G c B) (hc : (c:ℝ) = Jump.capacity V Scale.lam)
    (hp : 0 < (c:ℝ)) (S : Set I) (τ : I → ℝ) (o : ℝ)
    (hτ : ∀ i, τ (M.index i) = time B i - o) (hS : ∀ i, M.index i ∉ S)
    (u : ℝ≥0) (w : ℝ) (hw : 0 ≤ w) (t s : ℕ → ℝ≥0)
    {m : ℕ} {p : ℝ}
    (before : ∀ i j, i < j → j < m → (t j).val+w ≤ (t i).val)
    (after : ∀ i j, i < j → j < m → (s j).val+w ≤ (s i).val)
    (X : ∀ i, Timeline.Slot P G c p (Timeline.left S τ u (t i) w))
    (Y : ∀ i, Timeline.Slot P G c p (Timeline.right S τ u (s i) w))
    (cuts : Cuts B o u t s) : Timeline.Table P G c p S m where
  τ := τ
  u := u
  w := w
  hw := hw
  t := t
  s := s
  lt := before
  rt := after
  X := X
  Y := Y
  A i := bandPiece M hc hp S τ o _ _ (t i) (cuts.A i) cuts.B₀
    (by change (t i:ℝ) = -(u:ℝ) - (-(u:ℝ) - (t i:ℝ)); ring) hτ hS
  B := bandPiece M hc hp S τ o _ _ u cuts.B₀ cuts.C₀
    (by change (u:ℝ) = 0 - (-(u:ℝ)); ring) hτ hS
  C := bandPiece M hc hp S τ o _ _ u cuts.C₀ cuts.E₀
    (by change (u:ℝ) = (u:ℝ) - 0; ring) hτ hS
  E i := bandPiece M hc hp S τ o _ _ (s i) cuts.E₀ (cuts.E i)
    (by change (s i:ℝ) = (u:ℝ) + (s i:ℝ) - (u:ℝ); ring) hτ hS

/-- Nonempty finite tables can reuse a candidate index outside the scan
range. This avoids introducing extra boundary points for those indices. -/
def reuse {m : ℕ} (hm : 0 < m) (i : ℕ) : Fin m := ⟨i % m, Nat.mod_lt _ hm⟩

theorem reuse_in_range {m i : ℕ} (hm : 0 < m) (hi : i < m) :
    (reuse hm i).val = i := Nat.mod_eq_of_lt hi


def independentGrid (B : Finset ℝ) (G : SimpleGraph V)
    (hc : (c:ℝ) = Jump.capacity V Scale.lam) (hp : 0 < (c:ℝ)) :
    Reservoir (HarrisWindow.gridLaw G (Real.exp_pos _).le (hc ▸ hp) c (cellLen B)) G c B where
  index := Function.Embedding.refl _
  map i A x := x i A
  law i := HarrisWindow.grid_coord_law G hc hp _ i
  reads i A _ _ he := congrFun (he i rfl) A

omit [Fintype V] in
theorem play_words (G : SimpleGraph V) (words : Cell B → List (HarrisWindow.Label V))
    (is : List (Cell B)) (A : Finset V) :
    HarrisWindow.readCells is A (fun i => HarrisWindow.applyWord G (words i)) =
      HarrisWindow.applyWord G (is.flatMap words) A := by
  induction is generalizing A with
  | nil => rfl
  | cons i is ih =>
    change HarrisWindow.readCells is (HarrisWindow.applyWord G (words i) A)
      (fun i => HarrisWindow.applyWord G (words i)) =
        HarrisWindow.applyWord G (words i ++ is.flatMap words) A
    rw [HarrisWindow.word_append, Function.comp_apply]
    exact ih _


/-- Filter a sorted finite mark list without re-sorting or resampling. -/
def between {M : Type*} (τ : M → ℝ) (a b : ℝ) (w : List M) : List M :=
  w.filter fun x => decide (a ≤ τ x ∧ τ x < b)

theorem between_empty {M : Type*} (τ : M → ℝ) (a : ℝ) (w : List M) :
    between τ a a w = [] := by
  rw [between, List.filter_eq_nil_iff]
  intro x _
  simp only [decide_eq_true_eq, not_and]
  exact fun h => not_lt_of_ge h

theorem split_marks {M : Type*} (τ : M → ℝ) (a b c : ℝ)
    (hab : a ≤ b) (hbc : b ≤ c)
    {w : List M} (h : w.Pairwise fun x y => τ x ≤ τ y) :
    between τ a c w = between τ a b w ++ between τ b c w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨hx, hw⟩ := List.pairwise_cons.mp h
    have he := ih hw
    simp [between] at he
    by_cases h₁ : τ x < a
    · simp [between, List.filter_cons, not_le_of_gt h₁, not_le_of_gt (h₁.trans_le hab), he]
    by_cases h₂ : c ≤ τ x
    · simp [between, List.filter_cons, not_lt_of_ge h₂, not_lt_of_ge (hbc.trans h₂), he]
    by_cases h₃ : τ x < b
    · simp [between, List.filter_cons, le_of_not_gt h₁, lt_of_not_ge h₂, h₃,
        not_le_of_gt h₃, he]
    · have hem : between τ a b w = [] := by
        rw [between, List.filter_eq_nil_iff]
        intro y hy
        simp only [decide_eq_true_eq, not_and]
        exact fun _ => not_lt_of_ge ((le_of_not_gt h₃).trans (hx y hy))
      simp only [between, Bool.decide_and] at hem
      simp [between, List.filter_cons, le_of_not_gt h₁, lt_of_not_ge h₂,
        h₃, le_of_not_gt h₃, he, hem]

theorem cells_singleton {B : Finset ℝ} {p q : Cell B} (h : p.val+1 = q.val) :
    cells B p q = [p] := by
  apply List.ext_getElem
  · simp [cells]
    omega
  · intro i hi hj
    have hzero : i = 0 := by simpa using hj
    subst i
    simp only [cells, List.getElem_ofFn, List.getElem_singleton]
    apply Fin.ext
    simp [loc]

/-- Exact decomposition on a single ordered mark list. No fresh random
objects are introduced: each elementary word is filtered from that list. -/
theorem marks_refine {M : Type*} (τ : M → ℝ) {w : List M}
    (hw : w.Pairwise fun x y => τ x ≤ τ y)
    {B : Finset ℝ} {p q : Cell B} (hpq : p ≤ q) :
    between τ (time B p) (time B q) w =
      (cells B p q).flatMap (fun i => between τ (time B i) (atNat B (i.val+1)) w) := by
  let goal (x : Cell B) := between τ (time B x) (time B q) w =
    (cells B x q).flatMap (fun i => between τ (time B i) (atNat B (i.val+1)) w)
  have aux : ∀ n (x : Cell B), x ≤ q → q.val-x.val = n → goal x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx he
      by_cases ht : x = q
      · subst x
        simp [goal, between_empty, cells, List.ofFn_zero]
      have hxx : x.val < q.val := lt_of_le_of_ne hx (fun he => ht (Fin.ext he))
      have hk : x.val+1 < B.card := Nat.lt_of_le_of_lt hxx q.isLt
      let k : Cell B := ⟨x.val+1,hk⟩
      have hxk : x ≤ k := Nat.le_succ _
      have hkq : k ≤ q := hxx
      have hn : q.val-k.val < n := by change q.val-(x.val+1) < n; omega
      have hstep := ih (q.val-k.val) hn k hkq rfl
      change between τ (time B k) (time B q) w = _ at hstep
      dsimp only [goal]
      rw [cells_append hxk hkq, List.flatMap_append, cells_singleton (q:=k) rfl]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [show atNat B (x.val+1) = time B k from atNat_cell _ k, ← hstep]
      exact split_marks τ _ _ _ ((time_strict B).monotone hxk) ((time_strict B).monotone hkq) hw
  exact aux _ p hpq rfl

omit [Fintype V] in
theorem play_timed_words (G : SimpleGraph V) {M : Type*} (τ : M → ℝ)
    (label : M → HarrisWindow.Label V) {w : List M} (hw : w.Pairwise fun x y => τ x ≤ τ y)
    {p q : Cell B} (hpq : p ≤ q) (A : Finset V) :
    HarrisWindow.readCells (cells B p q) A
      (fun i => HarrisWindow.applyWord G ((between τ (time B i) (atNat B (i.val+1)) w).map label)) =
      HarrisWindow.applyWord G ((between τ (time B p) (time B q) w).map label) A := by
  rw [play_words, marks_refine τ hw hpq, List.map_flatMap]


theorem reverse_words {A J : Type*} (flip : A → A) (f : J → List A) (is : List J) :
    (is.flatMap f).reverse.map flip =
      is.reverse.flatMap (fun j => (f j).reverse.map flip) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp [List.reverse_cons, List.flatMap_append, List.reverse_append, List.map_append, ih]

omit [Fintype V] in
theorem play_timed_backwards (G : SimpleGraph V) {M : Type*} (τ : M → ℝ)
    (label : M → HarrisWindow.Label V) {w : List M} (hw : w.Pairwise fun x y => τ x ≤ τ y)
    {p q : Cell B} (hpq : p ≤ q) (A : Finset V) :
    HarrisWindow.readCells (cells B p q).reverse A
      (fun i => HarrisWindow.applyWord G
        (((between τ (time B i) (atNat B (i.val+1)) w).map label).reverse.map
          HarrisWindow.backwards)) =
    HarrisWindow.applyWord G
      (((between τ (time B p) (time B q) w).map label).reverse.map HarrisWindow.backwards) A := by
  rw [play_words, marks_refine τ hw hpq, List.map_flatMap, reverse_words]

/-- Three central endpoints plus the two lists of trial endpoints. Additional
cuts needed by the gates can be pooled with these in any common superset. -/
def schedulePoints {m : ℕ} (o : ℝ) (u : ℝ≥0) (t s : Fin m → ℝ≥0) : Finset ℝ :=
  {o + (-(u:ℝ)), o + 0, o + (u:ℝ)} ∪
    (univ.image fun i => o + (-(u:ℝ) - (t i:ℝ))) ∪
    (univ.image fun i => o + ((u:ℝ) + (s i:ℝ)))

theorem finite_cuts {m : ℕ} (hm : 0 < m) (o : ℝ) (u : ℝ≥0) (t s : Fin m → ℝ≥0)
    {B : Finset ℝ} (hB : schedulePoints o u t s ⊆ B) :
    Cuts B o u (t ∘ reuse hm) (s ∘ reuse hm) where
  A i := hB (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
    (mem_image.mpr ⟨reuse hm i, mem_univ _, rfl⟩)))))
  B₀ := hB (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (by simp)))))
  C₀ := hB (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (by simp)))))
  E₀ := hB (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (by simp)))))
  E i := hB (mem_union.mpr (Or.inr (mem_image.mpr ⟨reuse hm i, mem_univ _, rfl⟩)))

theorem candidate_cuts {A : Type} [Fintype A] {m : ℕ} (hm : 0 < m)
    (o : A → ℝ) (u : A → ℝ≥0) (t s : A → Fin m → ℝ≥0) (a : A) :
    Cuts (boundaries (fun b => schedulePoints (o b) (u b) (t b) (s b))) (o a) (u a)
      (t a ∘ reuse hm) (s a ∘ reuse hm) :=
  finite_cuts hm _ _ _ _ (fun _ hx => boundary_mem _ a hx)

end PS.TimelineGrid
