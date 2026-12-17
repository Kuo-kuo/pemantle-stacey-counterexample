import PS.TimelineGrid
import PS.ClockConcreteReservoir
import PS.ClockAdaptiveAdapter

/-! Actual reservoir cells can be read from a larger, dependent product
of physical observations. The terminal index is an identity map. -/
namespace PS.ClockActualGridPiece
open Set Finset MeasureTheory ProbabilityTheory
open TimelineGrid HarrisWindow Fresh ClockSpace ClockConcreteReservoir ClockActualReservoir
open scoped Classical NNReal ENNReal
noncomputable section

theorem dependent_coordinate_average {I : Type} [Fintype I] {D : I → Type}
    [∀ i, Fintype (D i)] (P : Law D) (i : I) (f : D i → ℝ) :
    avg P (fun x => f (x i)) = ∑ z : D i, P.p i z * f z := by
  unfold avg wt
  let g (j : I) (z : D j) := if h : j = i then f (h ▸ z) else 1
  let q (j : I) (z : D j) := P.p j z * g j z
  have hp (x : World D) : (∏ j, P.p j (x j)) * f (x i) = ∏ j, q j (x j) := by
    unfold q
    rw [prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i]
    · simp [g]
    · intro j _ hj
      simp [g,hj]
    · simp
  simp_rw [hp]
  rw [← Fintype.prod_sum, Finset.prod_eq_single i]
  · simp [q,g]
  · intro j _ hj
    simp [q,g,hj,P.norm]
  · simp

theorem mapMass_zero (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (r : ℝ) (c : ℝ≥0) (M : SharedMap V) :
    mapMass G r c 0 M = if id = M then 1 else 0 := by
  unfold mapMass Clock.mix
  simp only [mul_zero]
  rw [tsum_eq_single 0]
  · simp [poissonPMFReal, sharedAvg]
  · intro n hn
    simp [poissonPMFReal, zero_pow hn]

def cellMap {B : Finset ℝ} (Z j : ℕ) (hj : ExpanderThreshold.start ≤ j)
    (rev : Bool) (i : Cell B) (ω : Sample) : SharedMap (ClockConcreteReservoir.Reservoir j) :=
  if i.val+1 < B.card then
    chosenMap rev Z j hj (time B i) (atNat B (i.val+1)) ω
  else id

theorem cellMap_mass {B : Finset ℝ} (Z j : ℕ) (hj : ExpanderThreshold.start ≤ j)
    (r : ℝ≥0) (rev : Bool) (i : Cell B) (hs : 0 ≤ time B i)
    (M : SharedMap (ClockConcreteReservoir.Reservoir j)) :
    law r {ω | cellMap Z j hj rev i ω = M} =
      ENNReal.ofReal (mapMass (reservoirGraph Z j hj) r
        (capacityNN (embed Z j hj) r) (cellLen B i) M) := by
  by_cases h : i.val+1 < B.card
  · have hlt : time B i < atNat B (i.val+1) := by
      rw [show atNat B (i.val+1) = time B ⟨i.val+1,h⟩ from atNat_cell B ⟨i.val+1,h⟩]
      exact time_strict B (Nat.lt_succ_self _)
    simpa only [cellMap, h, if_true, cellLen, len,
      Real.toNNReal_of_nonneg (sub_nonneg.mpr hlt.le)]
      using concrete_map_mass rev Z j hj r hs hlt M
  · by_cases hm : id = M
    · simp [cellMap,h,cellLen,mapMass_zero,hm]
    · simp [cellMap,h,cellLen,mapMass_zero,hm]

section
variable {I : Type} [Fintype I] {D : I → Type} [∀ i, Fintype (D i)]
variable {B : Finset ℝ} {Z j : ℕ} (hj : ExpanderThreshold.start ≤ j)
variable (P : Law D) (idx : Cell B ↪ I)
variable (read : ∀ i, D (idx i) → SharedMap (ClockConcreteReservoir.Reservoir j))

/-- The finite product need not use the same alphabet at different indices.
It suffices that the readout at each reservoir coordinate has its exact atom
law; unused coordinates, such as gate observations, are integrated out. -/
def reservoirOfMarginals
    (hread : ∀ i M, (∑ z : D (idx i), P.p (idx i) z * (if read i z = M then 1 else 0)) =
      mapMass (reservoirGraph Z j hj) Scale.lam (capacityNN (embed Z j hj) baseRate) (cellLen B i) M) :
    TimelineGrid.Reservoir P (reservoirGraph Z j hj) (capacityNN (embed Z j hj) baseRate) B where
  index := idx
  map i A x := read i (x (idx i)) A
  reads i A x y h := congrArg (fun z => read i z A) (h _ rfl)
  law i := by
    intro A T
    have hp : 0 < (capacityNN (embed Z j hj) baseRate : ℝ) := by
      rw [capacityNN_real]
      exact reservoir_capacity_pos j hj baseRate
    rw [show flag (fun (x : World D) => read i (x (idx i)) A) T =
      (fun x => Dual.point T (read i (x (idx i)) A)) by
        funext x; simp [flag,Dual.point,eq_comm]]
    rw [dependent_coordinate_average P (idx i) (fun z => Dual.point T (read i z A))]
    have he := mapMass_eval (reservoirGraph Z j hj) (r := Scale.lam) (Real.exp_pos _).le
      (capacityNN_real (embed Z j hj) baseRate) hp (cellLen B i) (Dual.point T) A
    rw [← he]
    simp_rw [← hread i, sum_mul]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro z _
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_eq_single (read i z)]
    · simp
    · intro M _ h
      simp [Ne.symm h]
    · simp


end

section
open ClockShiftedWord

theorem window_append_of_schedules {I : Type} [Fintype I] [DecidableEq I]
    {labels : I → Clock} {ω : Sample} {s u t : ℝ}
    {w w₁ w₂ : List (ℝ × I)}
    (hw : IsWindowSchedule labels s t ω w)
    (h₁ : IsWindowSchedule labels s u ω w₁) (h₂ : IsWindowSchedule labels u t ω w₂)
    (hsu : s ≤ u) (hut : u ≤ t) :
    w = w₁ ++ w₂ := by
  let R : (ℝ × I) → (ℝ × I) → Prop := fun p q => p.1 < q.1
  letI : IsAntisymm (ℝ × I) R := ⟨fun _ _ h h' => ((lt_asymm h) h').elim⟩
  letI : IsIrrefl (ℝ × I) R := ⟨fun _ h => (lt_irrefl _) h⟩
  apply List.Sorted.eq_of_mem_iff (r := R) hw.1
  · apply List.pairwise_append.mpr
    exact ⟨h₁.1,h₂.1,fun a ha b hb => (h₁.2.1 a ha).2.trans_lt (h₂.2.1 b hb).1⟩
  · rintro ⟨x,i⟩
    rw [List.mem_append]
    constructor
    · intro hx
      have ht := hw.2.1 _ hx
      have hm := (hw.2.2 x i ht).mp hx
      by_cases h : x ≤ u
      · exact Or.inl ((h₁.2.2 x i ⟨ht.1,h⟩).mpr hm)
      · exact Or.inr ((h₂.2.2 x i ⟨lt_of_not_ge h,ht.2⟩).mpr hm)
    · intro hx
      rcases hx with hx | hx
      · have ht := h₁.2.1 _ hx
        exact (hw.2.2 x i ⟨ht.1,ht.2.trans hut⟩).mpr ((h₁.2.2 x i ht).mp hx)
      · have ht := h₂.2.1 _ hx
        exact (hw.2.2 x i ⟨hsu.trans_lt ht.1,ht.2⟩).mpr ((h₂.2.2 x i ht).mp hx)

theorem physical_cells_word {I : Type} [Fintype I] [DecidableEq I] {B : Finset ℝ}
    (labels : I → Clock) (hinj : Function.Injective labels) (r : ℝ≥0)
    (hs : ∀ i : Cell B, 0 ≤ time B i) :
    ∀ᵐ ω ∂law r, ∀ p q : Cell B, p ≤ q →
      windowWord labels (time B p) (time B q) ω =
        (cells B p q).flatMap (fun i => windowWord labels (time B i) (atNat B (i.val+1)) ω) := by
  have h := ae_all_iff.2 (fun p : Cell B => ae_all_iff.2 (fun q : Cell B =>
    ae_windowWord r labels hinj (t := time B q) (hs p)))
  filter_upwards [h] with ω hω
  intro p q hp
  let goal (x : Cell B) := windowWord labels (time B x) (time B q) ω =
    (cells B x q).flatMap (fun i => windowWord labels (time B i) (atNat B (i.val+1)) ω)
  have aux : ∀ n (x : Cell B), x ≤ q → q.val-x.val = n → goal x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx he
      by_cases ht : x = q
      · subst x
        have hh : windowWord labels (time B q) (time B q) ω = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro a ha
          exact (not_lt_of_ge ((hω q q).2.1 a ha).2) ((hω q q).2.1 a ha).1
        simp [goal, hh, cells, List.ofFn_zero]
      have hxx : x.val < q.val := lt_of_le_of_ne hx (fun he => ht (Fin.ext he))
      let k : Cell B := ⟨x.val+1, Nat.lt_of_le_of_lt hxx q.isLt⟩
      have hxk : x ≤ k := Nat.le_succ _
      have hkq : k ≤ q := hxx
      have hn : q.val-k.val < n := by change q.val-(x.val+1) < n; omega
      have hstep := ih (q.val-k.val) hn k hkq rfl
      change windowWord labels (time B k) (time B q) ω = _ at hstep
      dsimp only [goal]
      rw [cells_append hxk hkq, List.flatMap_append, cells_singleton (q:=k) rfl]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [show atNat B (x.val+1) = time B k from atNat_cell B k, ← hstep]
      exact window_append_of_schedules (hω x q) (hω x k) (hω k q)
        ((time_strict B).monotone hxk) ((time_strict B).monotone hkq)
  exact aux _ p hp rfl

end

section
variable {B : Finset ℝ} (Z j : ℕ) (hj : ExpanderThreshold.start ≤ j)
abbrev Vj := ClockConcreteReservoir.Reservoir j

theorem forward_play (r : ℝ≥0) (hs : ∀ i : Cell B, 0 ≤ time B i) :
    ∀ᵐ ω ∂law r, ∀ p q : Cell B, p ≤ q → ∀ A : Finset (Vj j),
      readCells (cells B p q) A (fun i => cellMap Z j hj false i ω) =
        forwardMap Z j hj (time B p) (time B q) ω A := by
  filter_upwards [physical_cells_word (clockLabels (embed Z j hj))
    (clockLabels_injective _) r hs] with ω hω
  intro p q hp A
  let words i := labelsIn (embed Z j hj) (time B i) (atNat B (i.val+1)) ω
  calc
    _ = readCells (cells B p q) A (fun i => applyWord (reservoirGraph Z j hj) (words i)) := by
      apply readCells_local (R := {i | i ∈ cells B p q}) (fun _ hi => hi) A
      intro i hi
      have h := (mem_cells.mp hi).2
      have hq := q.isLt
      have hn : i.val+1 < B.card := by change i.val < q.val at h; omega
      simp [cellMap,hn,chosenMap,ClockReverseReservoir.orientedMap,forwardMap,actualMap,words]
    _ = applyWord (reservoirGraph Z j hj) ((cells B p q).flatMap words) A :=
      play_words _ _ _ _
    _ = _ := by
      change applyWord _ _ A = applyWord _ ((ClockShiftedWord.windowWord _ _ _ _).map Prod.snd) A
      rw [hω p q hp, List.map_flatMap]
      rfl

theorem backward_play (r : ℝ≥0) (hs : ∀ i : Cell B, 0 ≤ time B i) :
    ∀ᵐ ω ∂law r, ∀ p q : Cell B, p ≤ q → ∀ A : Finset (Vj j),
      readCells (cells B p q).reverse A (fun i => cellMap Z j hj true i ω) =
        backwardMap Z j hj (time B p) (time B q) ω A := by
  filter_upwards [physical_cells_word (clockLabels (embed Z j hj))
    (clockLabels_injective _) r hs] with ω hω
  intro p q hp A
  let words i := labelsIn (embed Z j hj) (time B i) (atNat B (i.val+1)) ω
  calc
    _ = readCells (cells B p q).reverse A
          (fun i => applyWord (reservoirGraph Z j hj) ((words i).reverse.map backwards)) := by
      apply readCells_local (R := {i | i ∈ (cells B p q).reverse}) (fun _ hi => hi) A
      intro i hi
      have h := (mem_cells.mp (List.mem_reverse.mp hi)).2
      have hq := q.isLt
      have hn : i.val+1 < B.card := by change i.val < q.val at h; omega
      simp [cellMap,hn,chosenMap,ClockReverseReservoir.orientedMap,backwardMap,
        ClockReverseReservoir.reverseActualMap,ClockReverseReservoir.reverseLabelsIn,
        ClockReverseReservoir.turn,words]
    _ = applyWord (reservoirGraph Z j hj)
        ((cells B p q).reverse.flatMap (fun i => (words i).reverse.map backwards)) A :=
      play_words _ _ _ _
    _ = _ := by
      change applyWord _ _ A =
        applyWord _ (((ClockShiftedWord.windowWord _ _ _ _).map Prod.snd).reverse.map backwards) A
      rw [hω p q hp, List.map_flatMap, reverse_words]
      rfl

end

theorem read_observation_mass {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    {D : I → Type} [∀ i, Fintype (D i)] [∀ i, MeasurableSpace (D i)]
    [∀ i, MeasurableSingletonClass (D i)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ∀ i, Ω → D i) (hX : ∀ i z, NullMeasurableSet (X i ⁻¹' {z}) μ)
    (i : I) {A : Type} [DecidableEq A] (f : D i → A) (a : A) :
    (∑ z, (ClockAdaptiveAdapter.nullObservationLaw (μ := μ) X hX).p i z *
      (if f z = a then 1 else 0)) = (μ {ω | f (X i ω) = a}).toReal := by
  let E (z : D i) := if f z = a then X i ⁻¹' {z} else ∅
  have hE : {ω | f (X i ω) = a} = ⋃ z, E z := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨X i ω, by simp [E,h]⟩
    · rintro ⟨z,hz⟩
      by_cases h : f z = a
      · simp only [E,h,if_true,Set.mem_preimage,Set.mem_singleton_iff] at hz
        rwa [hz]
      · simp [E,h] at hz
  have hn (z) : NullMeasurableSet (E z) μ := by
    by_cases hz : f z = a
    · simpa [E,hz] using hX i z
    · simp [E,hz]
  have hd : Pairwise (fun z z' => AEDisjoint μ (E z) (E z')) := by
    intro z z' hz
    apply Disjoint.aedisjoint
    by_cases h₁ : f z = a <;> by_cases h₂ : f z' = a <;> simp [E,h₁,h₂]
    exact (Set.disjoint_singleton.mpr hz).preimage (X i)
  rw [hE, measure_iUnion₀ hd hn, tsum_fintype,
    ENNReal.toReal_sum (fun z _ => measure_ne_top μ (E z))]
  apply sum_congr rfl
  intro z _
  by_cases hz : f z = a <;> simp [ClockAdaptiveAdapter.nullObservationLaw,E,hz]

section
variable {I : Type} [Fintype I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, MeasurableSpace (D i)]
  [∀ i, MeasurableSingletonClass (D i)] {B : Finset ℝ} {Z j : ℕ}
variable (hj : ExpanderThreshold.start ≤ j) (idx : Cell B ↪ I)
variable (read : ∀ i, D (idx i) → SharedMap (Vj j))
variable (X : ∀ i, Sample → D i)
variable (hX : ∀ i z, NullMeasurableSet (X i ⁻¹' {z}) (law baseRate))

def reservoirOfPhysicalRead
    (hs : ∀ i, 0 ≤ time B i)
    (hread : ∀ᵐ ω ∂law baseRate, ∀ i, read i (X (idx i) ω) = cellMap Z j hj false i ω) :
    TimelineGrid.Reservoir (ClockAdaptiveAdapter.nullObservationLaw X hX)
      (reservoirGraph Z j hj) (capacityNN (embed Z j hj) baseRate) B :=
  reservoirOfMarginals hj _ idx read (by
    intro i M
    have hmass := read_observation_mass (μ := law baseRate) X hX (idx i) (read i) M
    refine hmass.trans ?_
    have he : {ω | read i (X (idx i) ω) = M} =ᵐ[law baseRate]
        {ω | cellMap Z j hj false i ω = M} :=
      hread.mono (fun ω hw =>
        show (read i (X (idx i) ω) = M) = (cellMap Z j hj false i ω = M) from
          congrArg (fun N => N = M) (hw i))
    rw [measure_congr he, cellMap_mass Z j hj baseRate false i (hs i)]
    exact ENNReal.toReal_ofReal (mapMass_nonneg _ (Real.exp_pos _).le
      (reservoir_capacity_pos j hj baseRate) _ _ _))

/-- A centered band in the larger product evaluates to the real map for
its two absolute endpoints, on the same physical sample. -/
theorem physical_band_piece
    (hs : ∀ i, 0 ≤ time B i)
    (hread : ∀ᵐ ω ∂law baseRate, ∀ i, read i (X (idx i) ω) = cellMap Z j hj false i ω)
    (S : Set I) (τ : I → ℝ) (o a b : ℝ) (t : ℝ≥0)
    (ha : o+a ∈ B) (hb : o+b ∈ B) (ht : (t:ℝ) = b-a)
    (hτ : ∀ i, τ (idx i) = time B i - o) (hS : ∀ i, idx i ∉ S) :
    let P := reservoirOfPhysicalRead hj idx read X hX hs hread
    let T := bandPiece P (capacityNN_real (embed Z j hj) baseRate)
      (show 0 < (capacityNN (embed Z j hj) baseRate : ℝ) by
        rw [capacityNN_real]; exact reservoir_capacity_pos j hj baseRate)
      S τ o a b t ha hb ht hτ hS
    ∀ᵐ ω ∂law baseRate, ∀ A,
      T.map A (fun i => X i ω) = forwardMap Z j hj (o+a) (o+b) ω A := by
  dsimp only
  filter_upwards [hread, forward_play Z j hj baseRate hs] with ω hω hplay
  intro A
  change readCells (cells B (rank ha) (rank hb)) A (fun i => read i (X (idx i) ω)) = _
  have hp : rank ha ≤ rank hb := by
    apply (time_strict B).le_iff_le.mp
    rw [time_rank, time_rank]
    have hp : (0 : ℝ) ≤ (t : ℝ) := t.property
    linarith only [ht,hp]
  simp_rw [hω]
  simpa only [time_rank] using hplay (rank ha) (rank hb) hp A
end

end
end PS.ClockActualGridPiece
