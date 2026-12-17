import PS.Timeline
import Mathlib.Data.Fintype.Sum

/-! A finite state encodes a map on *all* initial configurations. The
same ordered word acts on all of them. Its Poissonized distribution has
the existing contact-process kernel as every one-point marginal. -/
open Finset ProbabilityTheory
open scoped Classical NNReal
noncomputable section

namespace PS.HarrisWindow

abbrev Label (V : Type) := V ⊕ (V × V)
abbrev Configuration (V : Type) := Finset V
abbrev SharedMap (V : Type) := Configuration V → Configuration V

variable {V : Type} [Fintype V] [DecidableEq V]

def applyLabel (G : SimpleGraph V) : Label V → Configuration V → Configuration V
  | .inl x, S => S.erase x
  | .inr e, S => Jump.arrow G S e

def backwards : Label V → Label V
  | .inl x => .inl x
  | .inr (x,y) => .inr (y,x)

def applyWord (G : SimpleGraph V) (w : List (Label V)) : SharedMap V :=
  w.foldl (fun M a => applyLabel G a ∘ M) id

omit [Fintype V] in
theorem word_eval (G : SimpleGraph V) (w : List (Label V)) (M : SharedMap V) (S : Finset V) :
    w.foldl (fun N a => applyLabel G a ∘ N) M S =
      w.foldl (fun A a => applyLabel G a A) (M S) := by
  induction w generalizing M with
  | nil => rfl
  | cons a w ih => exact ih (applyLabel G a ∘ M)

omit [Fintype V] in
theorem word_append (G : SimpleGraph V) (w v : List (Label V)) :
    applyWord G (w ++ v) = applyWord G v ∘ applyWord G w := by
  funext S
  simp only [applyWord, List.foldl_append, word_eval, Function.comp_apply, id_eq]

omit [Fintype V] in
theorem label_dual (G : SimpleGraph V) (a : Label V) (S T : Finset V) :
    Dual.miss (applyLabel G a S) T = Dual.miss S (applyLabel G (backwards a) T) := by
  rcases a with x | ⟨x,y⟩
  · exact Dual.miss_recover S T x
  · exact Dual.miss_arrow G S T x y

omit [Fintype V] in
theorem word_dual (G : SimpleGraph V) (w : List (Label V)) (S T : Finset V) :
    Dual.miss (applyWord G w S) T =
      Dual.miss S (applyWord G (w.reverse.map backwards) T) := by
  induction w generalizing S T with
  | nil => rfl
  | cons a w ih =>
    rw [show a :: w = [a] ++ w by rfl, word_append, Function.comp_apply, ih]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.map_append, List.map_cons, List.map_nil]
    rw [word_append, Function.comp_apply]
    exact label_dual G a S (applyWord G (w.reverse.map backwards) T)

def weight (r : ℝ) (a : Label V) : ℝ :=
  (match a with | .inl _ => 1 | .inr _ => r) / Jump.capacity V r

omit [DecidableEq V] in
theorem weight_nonneg (hr : 0 ≤ r) (hc : 0 < Jump.capacity V r) (a : Label V) :
    0 ≤ weight r a := by
  cases a <;> simp [weight, div_nonneg, hr, hc.le]

theorem weight_average (G : SimpleGraph V) (r : ℝ) (f : Finset V → ℝ) (S : Finset V) :
    (∑ a : Label V, weight r a * f (applyLabel G a S)) =
      Jump.tick G r (Jump.capacity V r) f S := by
  rw [Jump.tick_full, Fintype.sum_sum_type]
  simp only [weight, applyLabel, div_eq_mul_inv, one_mul, ← mul_assoc, ← mul_sum,
    ← sum_mul]
  ring

theorem weight_sum (G : SimpleGraph V) (r : ℝ) (hc : 0 < Jump.capacity V r) :
    (∑ a : Label V, weight r a) = 1 := by
  simpa only [mul_one, Jump.tick_const hc] using weight_average G r (fun _ => 1) ∅

def sharedAvg (G : SimpleGraph V) (r : ℝ) (f : SharedMap V → ℝ) :
    ℕ → SharedMap V → ℝ
  | 0, M => f M
  | n+1, M => ∑ a : Label V, weight r a * sharedAvg G r f n (applyLabel G a ∘ M)

theorem sharedAvg_eval (G : SimpleGraph V) (r : ℝ) (f : Finset V → ℝ) (S : Finset V)
    (n : ℕ) (M : SharedMap V) :
    sharedAvg G r (fun N => f (N S)) n M =
      Middle.evolve G r (Jump.capacity V r) f n (M S) := by
  induction n generalizing M with
  | zero => rfl
  | succ n ih =>
    simp only [sharedAvg, Middle.evolve, ih, Function.comp_apply, weight_average]

theorem sharedAvg_bounds (G : SimpleGraph V) (hr : 0 ≤ r) (hc : 0 < Jump.capacity V r)
    (f : SharedMap V → ℝ) (hf : ∀ M, 0 ≤ f M ∧ f M ≤ 1) (n : ℕ) (M : SharedMap V) :
    0 ≤ sharedAvg G r f n M ∧ sharedAvg G r f n M ≤ 1 := by
  induction n generalizing M with
  | zero => exact hf M
  | succ n ih =>
    rw [sharedAvg]
    constructor
    · exact sum_nonneg fun a _ => mul_nonneg (weight_nonneg hr hc a) (ih _).1
    · rw [← weight_sum G r hc]
      exact sum_le_sum fun a _ => mul_le_of_le_one_right (weight_nonneg hr hc a) (ih _).2

theorem sharedAvg_sum (G : SimpleGraph V) (r : ℝ) {X : Type} [Fintype X]
    (f : X → SharedMap V → ℝ) (n : ℕ) (M : SharedMap V) :
    sharedAvg G r (fun N => ∑ x, f x N) n M = ∑ x, sharedAvg G r (f x) n M := by
  induction n generalizing M with
  | zero => rfl
  | succ n ih => simp only [sharedAvg, ih, mul_sum]; exact sum_comm

theorem sharedAvg_smul (G : SimpleGraph V) (r k : ℝ) (f : SharedMap V → ℝ)
    (n : ℕ) (M : SharedMap V) :
    sharedAvg G r (fun N => f N * k) n M = sharedAvg G r f n M * k := by
  induction n generalizing M with
  | zero => rfl
  | succ n ih => simp only [sharedAvg, ih, sum_mul, mul_assoc]

theorem sharedAvg_one (G : SimpleGraph V) (r : ℝ) (hc : 0 < Jump.capacity V r)
    (n : ℕ) (M : SharedMap V) :
    sharedAvg G r (fun _ => 1) n M = 1 := by
  induction n generalizing M with
  | zero => rfl
  | succ n ih => simpa only [sharedAvg, ih, mul_one] using weight_sum G r hc

def mapMass (G : SimpleGraph V) (r : ℝ) (c t : ℝ≥0) (M : SharedMap V) : ℝ :=
  Clock.mix (c*t) (fun n => sharedAvg G r (fun N => if N = M then 1 else 0) n id)

theorem mapMass_nonneg (G : SimpleGraph V) (hr : 0 ≤ r) (hc : 0 < Jump.capacity V r)
    (c t : ℝ≥0) (M : SharedMap V) :
    0 ≤ mapMass G r c t M := by
  apply tsum_nonneg
  intro n
  exact mul_nonneg poissonPMFReal_nonneg
    (sharedAvg_bounds G hr hc _ (fun N => by split <;> simp) n id).1

/-- Push the mass of the shared map through any real-valued test on maps. -/
theorem mapMass_average (G : SimpleGraph V) (hr : 0 ≤ r) (hc : 0 < Jump.capacity V r)
    (c t : ℝ≥0) (f : SharedMap V → ℝ) :
    (∑ M : SharedMap V, mapMass G r c t M * f M) =
      Clock.mix (c*t) (fun n => sharedAvg G r f n id) := by
  classical
  let p (M : SharedMap V) (N : SharedMap V) : ℝ := if N = M then 1 else 0
  let g (M : SharedMap V) (n : ℕ) :=
    poissonPMFReal (c*t) n * sharedAvg G r (p M) n id * f M
  have hs (M : SharedMap V) : Summable (g M) :=
    (Clock.mix_summable (c*t) (fun n =>
      sharedAvg_bounds G hr hc (p M) (fun N => by simp only [p]; split <;> simp) n id)).mul_right _
  calc
    _ = ∑ M : SharedMap V, ∑' n, g M n := by
      apply sum_congr rfl
      intro M _
      exact (tsum_mul_right).symm
    _ = ∑' n, ∑ M : SharedMap V, g M n := (Summable.tsum_finsetSum fun M _ => hs M).symm
    _ = _ := by
      apply tsum_congr
      intro n
      simp only [g, mul_assoc, ← mul_sum, ← sharedAvg_smul, ← sharedAvg_sum]
      congr 2
      funext N
      simp [p, ite_mul]

theorem mapMass_total (G : SimpleGraph V) (hr : 0 ≤ r) (hc : 0 < Jump.capacity V r)
    (c t : ℝ≥0) :
    (∑ M : SharedMap V, mapMass G r c t M) = 1 := by
  simpa only [mul_one, sharedAvg_one G r hc, Clock.mix, (poissonPMFRealSum (c*t)).tsum_eq]
    using mapMass_average G hr hc c t (fun _ => 1)

theorem mapMass_eval (G : SimpleGraph V) (hr : 0 ≤ r) {c : ℝ≥0}
    (hc : (c : ℝ) = Jump.capacity V r) (hp : 0 < (c:ℝ)) (t : ℝ≥0)
    (f : Finset V → ℝ) (S : Finset V) :
    (∑ M : SharedMap V, mapMass G r c t M * f (M S)) = Middle.window G r c t f S := by
  rw [mapMass_average G hr (hc ▸ hp), Middle.window]
  apply tsum_congr
  intro n
  simp only []
  rw [sharedAvg_eval, hc, id_eq]

theorem sharedAvg_add (G : SimpleGraph V) (r : ℝ) (f : SharedMap V → ℝ)
    (n m : ℕ) (M : SharedMap V) :
    sharedAvg G r (fun N => sharedAvg G r f m N) n M =
      sharedAvg G r f (m+n) M := by
  induction n generalizing M with
  | zero => rfl
  | succ n ih =>
    change (∑ a : Label V, weight r a * sharedAvg G r (fun N => sharedAvg G r f m N) n
      (applyLabel G a ∘ M)) = ∑ a : Label V, weight r a * sharedAvg G r f (m+n)
      (applyLabel G a ∘ M)
    simp_rw [ih]


variable {I : Type} [Fintype I]

/-- Independent maps for elementary time cells. One coordinate is shared
by all tests that inspect that elementary cell. -/
def gridLaw (G : SimpleGraph V) (hr : 0 ≤ r) (hc : 0 < Jump.capacity V r)
    (c : ℝ≥0) (len : I → ℝ≥0) : Fresh.Law (fun _ : I => SharedMap V) where
  p i := mapMass G r c (len i)
  pos i := mapMass_nonneg G hr hc c (len i)
  norm i := mapMass_total G hr hc c (len i)

theorem coordinate_average (P : Fresh.Law (fun _ : I => SharedMap V))
    (i : I) (f : SharedMap V → ℝ) :
    Fresh.avg P (fun x => f (x i)) = ∑ M : SharedMap V, P.p i M * f M := by
  classical
  unfold Fresh.avg Fresh.wt
  let q (j : I) (M : SharedMap V) := P.p j M * (if j = i then f M else 1)
  have hp (x : I → SharedMap V) :
      (∏ j, P.p j (x j)) * f (x i) = ∏ j, q j (x j) := by
    unfold q
    rw [prod_mul_distrib]
    simp
  simp_rw [hp]
  rw [← Fintype.prod_sum]
  simp [q, P.norm]

theorem grid_coord_law (G : SimpleGraph V) {c : ℝ≥0}
    (hc : (c : ℝ) = Jump.capacity V Scale.lam) (hp : 0 < (c : ℝ))
    (len : I → ℝ≥0) (i : I) :
    Fresh.Marginal (gridLaw G (Real.exp_pos _).le (hc ▸ hp) c len)
      G c (len i) (fun S x => x i S) := by
  intro S Z
  rw [show Fresh.flag (fun x : I → SharedMap V => x i S) Z =
    (fun x => Dual.point Z (x i S)) by
      funext x
      simp [Fresh.flag, Dual.point, eq_comm]]
  exact (coordinate_average _ i (fun M => Dual.point Z (M S))).trans
    (mapMass_eval G (Real.exp_pos _).le hc hp (len i) (Dual.point Z) S)

def gridPiece (G : SimpleGraph V) {c : ℝ≥0}
    (hc : (c : ℝ) = Jump.capacity V Scale.lam) (hp : 0 < (c : ℝ))
    (len : I → ℝ≥0) {R : Set I} (i : I) (hi : i ∈ R) :
    Timeline.Piece (gridLaw G (Real.exp_pos _).le (hc ▸ hp) c len)
      G c (len i) R where
  map S x := x i S
  law := grid_coord_law G hc hp len i
  locality S _ _ h := congrFun (h i hi) S

theorem poisson_convolution (x y : ℝ≥0) (n : ℕ) :
    (∑ ij ∈ antidiagonal n, poissonPMFReal x ij.1 * poissonPMFReal y ij.2) =
      poissonPMFReal (x+y) n := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => poissonPMFReal x i * poissonPMFReal y j)]
  simp only [poissonPMFReal, NNReal.coe_add, neg_add, Real.exp_add, add_pow]
  rw [div_eq_mul_inv, mul_sum, sum_mul]
  apply sum_congr rfl
  intro i hi
  have hin := Nat.le_of_lt_succ (mem_range.mp hi)
  have h : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n-i).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  rw [← h]
  have ha : (i.factorial : ℝ) ≠ 0 := by positivity
  have hb : (((n-i).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hk : (n.choose i : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hin).ne'
  field_simp [ha,hb,hk]
  ring

set_option maxHeartbeats 1500000 in
theorem poisson_mix_add (x y : ℝ≥0) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
    Clock.mix x (fun i => Clock.mix y (fun j => f (i+j))) = Clock.mix (x+y) f := by
  let g (ij : ℕ × ℕ) :=
    poissonPMFReal x ij.1 * (poissonPMFReal y ij.2 * f (ij.1+ij.2))
  have hnn : 0 ≤ g := by
    intro ij
    exact mul_nonneg poissonPMFReal_nonneg
      (mul_nonneg poissonPMFReal_nonneg (hf (ij.1+ij.2)).1)
  have hs : Summable g := by
    apply (summable_prod_of_nonneg hnn).2
    constructor
    · intro i
      exact (Clock.mix_summable y (fun j => hf (i+j))).mul_left (poissonPMFReal x i)
    · simp_rw [g, tsum_mul_left]
      exact Clock.mix_summable x (fun i =>
        ⟨tsum_nonneg (fun j => mul_nonneg poissonPMFReal_nonneg (hf (i+j)).1),
          Clock.mix_le y (fun j => hf (i+j)) (fun j => (hf (i+j)).2)⟩)
  unfold Clock.mix
  simp_rw [← tsum_mul_left]
  change (∑' i, ∑' j, g (i,j)) = _
  rw [← hs.tsum_prod' (fun i => hs.prod_factor i),
    ← Finset.sigmaAntidiagonalEquivProd.tsum_eq g]
  have H : Summable (g ∘ Finset.sigmaAntidiagonalEquivProd) :=
    Finset.sigmaAntidiagonalEquivProd.summable_iff.mpr hs
  change (∑' p, (g ∘ Finset.sigmaAntidiagonalEquivProd) p) = _
  rw [H.tsum_sigma]
  apply tsum_congr
  intro n
  rw [tsum_fintype]
  change (∑ ij : ↥(antidiagonal n), g (ij : ℕ × ℕ)) = _
  refine (Finset.sum_finset_coe g (antidiagonal n)).trans ?_
  rw [← poisson_convolution, sum_mul]
  apply sum_congr rfl
  intro ij h
  simp only [g, mem_antidiagonal.mp h, mul_assoc]


theorem evolve_add (G : SimpleGraph V) (r C : ℝ) (f : Finset V → ℝ)
    (n m : ℕ) (S : Finset V) :
    Middle.evolve G r C (Middle.evolve G r C f m) n S =
      Middle.evolve G r C f (m+n) S := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih => rw [Middle.evolve, funext ih, Nat.add_succ, Middle.evolve]

/-- Two consecutive intervals for the same reservoir. The proof uses the
actual tick kernel and Poisson convolution, not a semigroup hypothesis. -/
theorem window_add (G : SimpleGraph V) (hr : 0 ≤ r) {c : ℝ≥0} (hp : 0 < (c:ℝ))
    (hc : Jump.capacity V r ≤ c) (t u : ℝ≥0) {f : Finset V → ℝ}
    (hf : Middle.UnitVal f) (S : Finset V) :
    Middle.window G r c t (Middle.window G r c u f) S =
      Middle.window G r c (t+u) f S := by
  unfold Middle.window
  rw [mul_add, ← poisson_mix_add _ _ _ (fun n => Middle.evolve_unit hr hp hc hf n S)]
  apply tsum_congr
  intro n
  congr 1
  simp only []
  have hx (Z : Finset V) :
      Summable (fun m => Middle.evolve G r c (Dual.point Z) n S *
        (poissonPMFReal (c*u) m * Middle.evolve G r c f m Z)) :=
    (Clock.mix_summable (c*u) (fun m => Middle.evolve_unit (G:=G) hr hp hc hf m Z)).mul_left _
  rw [Dual.evolve_kernel G r hp n]
  simp only [Clock.mix, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun Z _ => hx Z)]
  apply tsum_congr
  intro m
  rw [Nat.add_comm n m, ← evolve_add G r c f n m S, Dual.evolve_kernel G r hp n, mul_sum]
  apply sum_congr rfl
  intro Z _
  ring


def gridSlice (len : I → ℝ≥0) (i : I) : Fresh.Slice (fun _ : I => SharedMap V) V :=
  ⟨len i, fun S x => x i S, {i}⟩

def readCells : List I → Finset V → (I → SharedMap V) → Finset V
  | [], S, _ => S
  | i :: is, S, x => readCells is (x i S) x

omit [Fintype V] [DecidableEq V] [Fintype I] in
theorem readCells_append (a b : List I) (S : Finset V) (x : I → SharedMap V) :
    readCells (a ++ b) S x = readCells b (readCells a S x) x := by
  induction a generalizing S with
  | nil => rfl
  | cons i is ih => exact ih (x i S)

omit [Fintype V] [DecidableEq V] [Fintype I] in
theorem readCells_local {R : Set I} {is : List I} (h : ∀ i ∈ is, i ∈ R) (S : Finset V) :
    Fresh.Reads R (readCells is S) := by
  induction is generalizing S with
  | nil => exact fun _ _ _ => rfl
  | cons i is ih =>
    intro x y he
    simp only [readCells, he i (h i (by simp))]
    exact ih (fun j hj => h j (by simp [hj])) _ x y he

omit [Fintype V] [DecidableEq V] [Fintype I] in
theorem travel_grid (len : I → ℝ≥0) (f : Finset V → ℝ) (is : List I)
    (S : Finset V) (x : I → SharedMap V) :
    Fresh.travel f (is.map (gridSlice len)) S x = f (readCells is S x) := by
  induction is generalizing S with
  | nil => rfl
  | cons i is ih => exact ih (x i S)

theorem window_zero (G : SimpleGraph V) (r : ℝ) (c : ℝ≥0)
    (f : Finset V → ℝ) (S : Finset V) :
    Middle.window G r c 0 f S = f S := by
  unfold Middle.window Clock.mix
  simp only [mul_zero]
  rw [tsum_eq_single 0]
  · simp [poissonPMFReal, Middle.evolve]
  · intro n hn
    simp [poissonPMFReal, zero_pow hn]

omit [Fintype I] in
theorem flow_grid (G : SimpleGraph V) {c : ℝ≥0}
    (hc : (c:ℝ) = Jump.capacity V Scale.lam) (hp : 0 < (c:ℝ))
    (len : I → ℝ≥0) (is : List I) {f : Finset V → ℝ} (hf : Middle.UnitVal f)
    (S : Finset V) :
    Fresh.flow G c f (is.map (gridSlice len)) S =
      Middle.window G Scale.lam c ((is.map len).sum) f S := by
  induction is generalizing S with
  | nil => exact (window_zero G Scale.lam c f S).symm
  | cons i is ih =>
    change Middle.window G Scale.lam c (len i) (Fresh.flow G c f (is.map (gridSlice len))) S =
      Middle.window G Scale.lam c (len i + (is.map len).sum) f S
    rw [funext ih]
    exact window_add G (Real.exp_pos _).le hp hc.ge _ _ hf S

/-- The composed map reads only the chosen cells, and its marginal law is
exactly that of a window of their total length in chronological order. -/
theorem grid_refine (G : SimpleGraph V) {c : ℝ≥0}
    (hc : (c:ℝ) = Jump.capacity V Scale.lam) (hp : 0 < (c:ℝ))
    (len : I → ℝ≥0) (is : List I) (hd : is.Nodup) :
    Fresh.Marginal (gridLaw G (Real.exp_pos _).le (hc ▸ hp) c len)
      G c ((is.map len).sum) (readCells is) := by
  intro S Z
  let P := gridLaw G (Real.exp_pos _).le (hc ▸ hp) c len
  have hv : Fresh.flag (readCells is S) Z =
      Fresh.travel (Dual.point Z) (is.map (gridSlice len)) S := by
    funext x
    rw [travel_grid]
    simp [Fresh.flag, Dual.point, eq_comm]
  rw [hv, Fresh.travel_law P _ hc hp, flow_grid G hc hp len is (Dual.point_unit Z)]
  · intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact grid_coord_law G hc hp len i
  · intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact fun S x y h => congrFun (h i (by simp [gridSlice])) S
  · rw [List.pairwise_map]
    exact hd.imp (fun h => by simpa [gridSlice] using h)

end PS.HarrisWindow
