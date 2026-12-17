import PS.ClockWordLaw

/-! Deterministic translated windows on the actual common Harris space.
Only times, not the clock sample or labels, are translated for decoding. -/

namespace PS.ClockShiftedWord
open Set Finset MeasureTheory ProbabilityTheory Filter
open ClockSpace ClockGridLaw ClockSimpleBins ClockDyadicCounts ClockWordApprox
open ClockGridLimit ClockGridDecode ClockActualWord ClockCountSum ClockCountCard
open ClockChronologicalLaw
open scoped NNReal ENNReal Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def IsWindowSchedule (labels : I → Clock) (s t : ℝ) (ω : Sample)
    (w : List (ℝ × I)) : Prop :=
  w.Pairwise (fun p q => p.1 < q.1) ∧ (∀ p ∈ w, p.1 ∈ Ioc s t) ∧
    ∀ x i, x ∈ Ioc s t → ((x,i) ∈ w ↔ x ∈ Set.range (fun k => mark (labels i) k ω))

def windowWord (labels : I → Clock) (s t : ℝ) (ω : Sample) : List (ℝ × I) :=
  (timedWord labels t ω).filter (fun p => decide (s < p.1))

theorem ae_windowWord (r : ℝ≥0) (labels : I → Clock) (hinj : Function.Injective labels)
    {s t : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ ω ∂law r, IsWindowSchedule labels s t ω (windowWord labels s t ω) := by
  filter_upwards [ae_timedWord r labels hinj t] with ω hw
  refine ⟨hw.1.sublist List.filter_sublist, ?_, ?_⟩
  · intro p hp
    obtain ⟨hv,hj⟩ := List.mem_filter.mp hp
    exact ⟨of_decide_eq_true hj,(hw.2.1 _ hv).2⟩
  · intro x i hx
    rw [windowWord,List.mem_filter,decide_eq_true_eq]
    simp only [hx.1,and_true]
    exact hw.2.2 x i ⟨hs.trans_lt hx.1,hx.2⟩

def relativeWord (s : ℝ) (w : List (ℝ × I)) : List (ℝ × I) :=
  w.map (fun p => (p.1-s,p.2))

omit [Fintype I] [DecidableEq I] in
theorem relative_sorted (s : ℝ) (w : List (ℝ × I))
    (hw : w.Pairwise (fun a b => a.1 < b.1)) :
    (relativeWord s w).Pairwise (fun a b => a.1 < b.1) :=
  List.pairwise_map.mpr (hw.imp fun h => sub_lt_sub_right h _)

omit [Fintype I] [DecidableEq I] in
theorem relative_labels (s : ℝ) (w : List (ℝ × I)) :
    (relativeWord s w).map Prod.snd = w.map Prod.snd := by
  rw [relativeWord,List.map_map]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem relative_length (s : ℝ) (w : List (ℝ × I)) :
    (relativeWord s w).length = w.length := by simp [relativeWord]

omit [Fintype I] [DecidableEq I] in
theorem relative_mem (s x : ℝ) (i : I) (w : List (ℝ × I)) :
    (x-s,i) ∈ relativeWord s w ↔ (x,i) ∈ w := by
  rw [relativeWord,List.mem_map]
  constructor
  · rintro ⟨⟨y,j⟩,h,he⟩
    have h1 : y-s = x-s := congrArg Prod.fst he
    have h2 : j = i := congrArg Prod.snd he
    have h3 : y = x := by linarith
    simpa [h2,h3] using h
  · exact fun h => ⟨(x,i),h,rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem relative_in_window {s t : ℝ} (w : List (ℝ × I))
    (hw : ∀ p ∈ w, p.1 ∈ Ioc s t) :
    ∀ p ∈ relativeWord s w, p.1 ∈ Ioc (0:ℝ) (t-s) := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨hl,hu⟩ := hw q hq
  exact ⟨sub_pos.mpr hl,sub_le_sub_right hu s⟩

def leftShift (s t : ℝ) {K : ℕ} (j : Fin K) := s + left (t-s) j
def rightShift (s t : ℝ) {K : ℕ} (j : Fin K) := s + right (t-s) j

theorem shifted_bin_iff (s t : ℝ) {K : ℕ} (j : Fin K) (x : ℝ) :
    x ∈ Ioc (leftShift s t j) (rightShift s t j) ↔ x-s ∈ bin (t-s) j := by
  change (s+left (t-s) j < x ∧ x ≤ s+right (t-s) j) ↔
    (left (t-s) j < x-s ∧ x-s ≤ right (t-s) j)
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem shifted_disjoint {s t : ℝ} (hst : s < t) {K : ℕ} {j k : Fin K} (h : j ≠ k) :
    Disjoint (Ioc (leftShift s t j) (rightShift s t j))
      (Ioc (leftShift s t k) (rightShift s t k)) := by
  apply Set.disjoint_left.mpr
  exact fun x hj hk => Set.disjoint_left.mp (bin_disjoint (t-s) (sub_pos.mpr hst) h)
    ((shifted_bin_iff s t j x).mp hj) ((shifted_bin_iff s t k x).mp hk)

theorem leftShift_ge (s t : ℝ) {K : ℕ} (j : Fin K) (hst : s ≤ t) :
    s ≤ leftShift s t j :=
  le_add_of_nonneg_right (left_nonneg _ (sub_nonneg.mpr hst) j)

theorem leftShift_le_rightShift (s t : ℝ) {K : ℕ} (j : Fin K) (hst : s ≤ t) :
    leftShift s t j ≤ rightShift s t j :=
  add_le_add_left (left_le_right _ (sub_nonneg.mpr hst) j) s

theorem rightShift_le (s t : ℝ) {K : ℕ} (j : Fin K) (hst : s ≤ t) :
    rightShift s t j ≤ t := by
  have h := right_le_horizon (t-s) (sub_nonneg.mpr hst) j
  unfold rightShift
  linarith

set_option maxHeartbeats 2000000 in
theorem grid_card_shifted (r : ℝ≥0) (labels : I → Clock) (hinj : Function.Injective labels)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (N : ℕ) (hN : t ≤ N) (K : ℕ) :
    ∀ᵐ ω ∂law r, ∀ w : List (ℝ × I), IsWindowSchedule labels s t ω w →
      gridRead labels (leftShift s t : Fin K → ℝ) (rightShift s t) N ω =
        listCounts (binStamps (t-s) K (relativeWord s w)) := by
  have hd : ∀ (a b : Fin K × I), a ≠ b → labels a.2 = labels b.2 →
      Disjoint (Ioc (leftShift s t a.1) (rightShift s t a.1))
        (Ioc (leftShift s t b.1) (rightShift s t b.1)) :=
    fun a b hneq hlabel => shifted_disjoint hst (fun h => hneq (Prod.ext h (hinj hlabel)))
  let de : DecidableEq (Fin K × I) := @instDecidableEqProd (Fin K) I
    (Classical.decEq _) (Classical.decEq _)
  have ha := @ae_soundCount_card (Fin K × I) _ de _ _ _ hd r N
    (fun a => hs.trans (leftShift_ge s t a.1 hst.le))
    (fun a => (rightShift_le s t a.1 hst.le).trans hN)
  filter_upwards [ha] with ω hω
  intro w hw
  funext j i
  change @soundCount (Fin K × I) _ de (fun ij : Fin K × I => labels ij.2)
    (leftShift s t ∘ Prod.fst) (rightShift s t ∘ Prod.fst) N (j,i) ω = _
  refine (hω (j,i)).trans ?_
  rw [count_stamp (t-s) (sub_pos.mpr hst) _ (relative_sorted _ _ hw.1)]
  let S := (Set.range (fun k => mark (labels i) k ω)) ∩ Ioc (leftShift s t j) (rightShift s t j)
  change S.ncard = _
  have hS : (fun x => x-s) '' S = {x | (x,i) ∈ relativeWord s w ∧ x ∈ bin (t-s) j} := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,hb⟩,rfl⟩
      have h' : x ∈ Ioc s t := ⟨(leftShift_ge s t j hst.le).trans_lt hb.1,
        hb.2.trans (rightShift_le s t j hst.le)⟩
      exact ⟨(relative_mem s x i w).mpr ((hw.2.2 x i h').mpr hx),
        (shifted_bin_iff s t j x).mp hb⟩
    · rintro ⟨hw',hb⟩
      let x := y+s
      have hx : x-s = y := by dsimp [x]; ring
      rw [← hx] at hw' hb
      have hb' := (shifted_bin_iff s t j x).mpr hb
      have h' : x ∈ Ioc s t := ⟨(leftShift_ge s t j hst.le).trans_lt hb'.1,
        hb'.2.trans (rightShift_le s t j hst.le)⟩
      exact ⟨x,⟨(hw.2.2 x i h').mp ((relative_mem s x i w).mp hw'),hb'⟩,hx⟩
  rw [← hS, Set.ncard_image_of_injective _ (fun x y h => by linarith)]

def approxShiftWordEvent (labels : I → Clock) (s t : ℝ) (N : ℕ) {k : ℕ}
    (w : Fin k → I) (n : ℕ) : Set Sample :=
  gridRead labels (leftShift s t : Fin (2^n) → ℝ) (rightShift s t) N ⁻¹' wordSet w gridOrder

def approxShiftLenEvent (labels : I → Clock) (s t : ℝ) (N k n : ℕ) : Set Sample :=
  gridRead labels (leftShift s t : Fin (2^n) → ℝ) (rightShift s t) N ⁻¹' lenSet (Fin (2^n)) I k

theorem shifted_word_factor (r : ℝ≥0) (labels : I → Clock) (hinj : Function.Injective labels)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (N : ℕ) (hN : t ≤ N)
    (hρ : 0 < total (fun i => rate r (labels i))) {k : ℕ} (w : Fin k → I) :
    law r {ω | (windowWord labels s t ω).map Prod.snd = List.ofFn w} =
      (∏ i, labelWeight (fun a => rate r (labels a)) (w i)) *
      law r {ω | (windowWord labels s t ω).length = k} := by
  let E := approxShiftWordEvent labels s t N w
  let L := approxShiftLenEvent labels s t N k
  have hm (n : ℕ) : Measurable (gridRead labels (leftShift s t : Fin (2^n) → ℝ) (rightShift s t) N) :=
    measurable_gridRead labels (leftShift s t) (rightShift s t) N
      (fun _ _ h => shifted_disjoint hst h) hinj
  have hEm (n : ℕ) : MeasurableSet (E n) :=
    hm n ((wordSet w (gridOrder (J := Fin (2^n)))).to_countable.measurableSet)
  have hLm (n : ℕ) : MeasurableSet (L n) :=
    hm n ((lenSet (Fin (2^n)) I k).to_countable.measurableSet)
  have ha : ∀ᵐ ω ∂law r, ∀ n : ℕ, ∀ v : List (ℝ × I),
      IsWindowSchedule labels s t ω v →
      gridRead labels (leftShift s t : Fin (2^n) → ℝ) (rightShift s t) N ω =
        listCounts (binStamps (t-s) (2^n) (relativeWord s v)) :=
    ae_all_iff.2 (fun n => grid_card_shifted r labels hinj hs hst N hN (2^n))
  have hlim : ∀ᵐ ω ∂law r, ∀ᶠ n : ℕ in atTop,
      (ω ∈ E n ↔ (windowWord labels s t ω).map Prod.snd = List.ofFn w) ∧
      (ω ∈ L n ↔ (windowWord labels s t ω).length = k) := by
    filter_upwards [ha,ae_windowWord r labels hinj (t := t) hs] with ω hω hw
    filter_upwards [eventual_dyadic_memberships (t-s) (sub_pos.mpr hst) _
      (relative_sorted _ _ hw.1) (relative_in_window _ hw.2.1) w] with n hn
    have hg := hω n _ hw
    simpa only [E,L,approxShiftWordEvent,approxShiftLenEvent,Set.mem_preimage,hg,
      relative_labels,relative_length] using And.intro hn.2 hn.1
  have hEeq : stabilized E =ᵐ[law r] {ω | (windowWord labels s t ω).map Prod.snd = List.ofFn w} :=
    hlim.mono fun ω hω => propext (stabilized_iff (hω.mono fun _ => And.left))
  have hLeq : stabilized L =ᵐ[law r] {ω | (windowWord labels s t ω).length = k} :=
    hlim.mono fun ω hω => propext (stabilized_iff (hω.mono fun _ => And.right))
  have hE' : ∀ᵐ ω ∂law r, ∀ᶠ n : ℕ in atTop, ω ∈ E n ↔ ω ∈ stabilized E := by
    filter_upwards [hlim,hEeq] with ω hω he
    exact hω.mono (fun _ h => h.1.trans (iff_of_eq he.symm))
  have hL' : ∀ᵐ ω ∂law r, ∀ᶠ n : ℕ in atTop, ω ∈ L n ↔ ω ∈ stabilized L := by
    filter_upwards [hlim,hLeq] with ω hω hl
    exact hω.mono (fun _ h => h.2.trans (iff_of_eq hl.symm))
  rw [← measure_congr hEeq, ← measure_congr hLeq]
  exact actual_word_factor_limit r labels hinj
    (J := fun n => Fin (2^n)) (fun _ => leftShift s t) (fun _ => rightShift s t) (fun _ => N)
    (fun _ _ _ h => shifted_disjoint hst h) (fun _ j => hs.trans (leftShift_ge s t j hst.le))
    (fun _ j => leftShift_le_rightShift s t j hst.le) (fun _ j => (rightShift_le s t j hst.le).trans hN)
    hρ w (fun _ => gridOrder) _ _ (stabilized_measurable _ hEm) (stabilized_measurable _ hLm) hE' hL'


omit [Fintype I] in
theorem fiberCard (ω : Sample) (labels : I → Clock) (s t : ℝ)
    (w : List (ℝ × I)) (hwin : ∀ p ∈ w, p.1 ∈ Ioc s t)
    (hex : ∀ x i, x ∈ Ioc s t →
      ((x,i) ∈ w ↔ x ∈ Set.range (fun k => mark (labels i) k ω))) (i : I) :
    (w.toFinset.filter fun p => p.2 = i).card =
      ((Set.range fun k => mark (labels i) k ω) ∩ Ioc s t).ncard := by
  let S := w.toFinset.filter fun p => p.2 = i
  have he : ↑(S.image Prod.fst) = ((Set.range fun k => mark (labels i) k ω) ∩ Ioc s t) := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hp,hi⟩ := Finset.mem_filter.mp hp
      have hpw := List.mem_toFinset.mp hp
      have ht := hwin p hpw
      have heq : (p.1,i) = p := Prod.ext rfl hi.symm
      exact ⟨(hex p.1 i ht).1 (by rwa [heq]),ht⟩
    · intro hx
      exact Finset.mem_image.mpr ⟨(x,i),Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((hex x i hx.2).2 hx.1),rfl⟩,rfl⟩
  have hi : Set.InjOn Prod.fst (↑S : Set (ℝ × I)) := by
    intro p hp q hq h
    exact Prod.ext h ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  rw [← he, Set.ncard_coe_Finset, Finset.card_image_of_injOn hi]

theorem schedule_length (ω : Sample) (labels : I → Clock) (s t : ℝ)
    (w : List (ℝ × I)) (hord : w.Pairwise (fun p q => p.1 < q.1))
    (hwin : ∀ p ∈ w, p.1 ∈ Ioc s t)
    (hex : ∀ x i, x ∈ Ioc s t →
      ((x,i) ∈ w ↔ x ∈ Set.range (fun k => mark (labels i) k ω))) :
    w.length = ∑ i, ((Set.range fun k => mark (labels i) k ω) ∩ Ioc s t).ncard := by
  have hn : w.Nodup := hord.imp fun h e => by cases e; exact (lt_irrefl _) h
  rw [← List.toFinset_card_of_nodup hn]
  have h := card_eq_sum_card_fiberwise (s := w.toFinset) (f := Prod.snd)
    (t := (univ : Finset I)) (fun _ _ => mem_univ _)
  rw [h]
  exact Finset.sum_congr rfl (fun i _ => fiberCard ω labels s t w hwin hex i)

omit [Fintype I] [DecidableEq I] in
theorem label_windows_disjoint (labels : I → Clock) (hinj : Function.Injective labels) (s t : ℝ) :
    ∀ j k, j ≠ k → labels j = labels k →
      Disjoint (Ioc s t) (Ioc s t) :=
  fun _ _ h he => (h (hinj he)).elim

theorem length_ae_sum (r : ℝ≥0) (labels : I → Clock) (hinj : Function.Injective labels)
    (s t : ℝ) (hs : 0 ≤ s) (N : ℕ) (hN : t ≤ N) (W : Sample → List (ℝ × I))
    (hW : ∀ᵐ ω ∂law r, (W ω).Pairwise (fun p q => p.1 < q.1) ∧
      (∀ p ∈ W ω, p.1 ∈ Ioc s t) ∧
      ∀ x i, x ∈ Ioc s t →
        ((x,i) ∈ W ω ↔ x ∈ Set.range (fun k => mark (labels i) k ω))) :
    (fun ω => (W ω).length) =ᵐ[law r] fun ω => ∑ i, soundCount labels (fun _ => s) (fun _ => t) N i ω := by
  have hc := ae_soundCount_card (label_windows_disjoint labels hinj s t) r N
    (fun _ => hs) (fun _ => hN)
  filter_upwards [hW,hc] with ω hw hω
  change (W ω).length = ∑ i, soundCount labels (fun _ => s) (fun _ => t) N i ω
  rw [schedule_length ω labels s t _ hw.1 hw.2.1 hw.2.2]
  exact Finset.sum_congr rfl (fun i _ => (hω i).symm)

theorem total_count_map (r : ℝ≥0) (labels : I → Clock) (hinj : Function.Injective labels)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (N : ℕ) (hN : t ≤ N) :
    Measure.map (fun ω : Sample => ∑ i, soundCount labels (fun _ => s) (fun _ => t) N i ω) (law r) =
      poissonMeasure ((∑ i, rate r (labels i))*⟨t-s,sub_nonneg.mpr hst⟩) := by
  have hd := label_windows_disjoint labels hinj s t
  rw [Finset.sum_mul]
  apply independent_finset_sum (X := soundCount labels (fun _ => s) (fun _ => t) N)
    (fun i => measurable_soundCount hd N i)
    (independent_soundCounts hd r N (fun _ => hs) (fun _ => hN)) _
  intro i
  simpa using soundCount_map hd r N i hs hst hN

theorem length_probability (r : ℝ≥0) (labels : I → Clock) (hinj : Function.Injective labels)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (N : ℕ) (hN : t ≤ N) (W : Sample → List (ℝ × I))
    (hW : ∀ᵐ ω ∂law r, (W ω).Pairwise (fun p q => p.1 < q.1) ∧
      (∀ p ∈ W ω, p.1 ∈ Ioc s t) ∧
      ∀ x i, x ∈ Ioc s t →
        ((x,i) ∈ W ω ↔ x ∈ Set.range (fun k => mark (labels i) k ω))) (k : ℕ) :
    law r {ω | (W ω).length = k} =
      ENNReal.ofReal (poissonPMFReal ((∑ i, rate r (labels i))*⟨t-s,sub_nonneg.mpr hst⟩) k) := by
  let X := fun ω : Sample => ∑ i, soundCount labels (fun _ => s) (fun _ => t) N i ω
  have hX : Measurable X := Finset.measurable_sum _ fun i _ =>
    measurable_soundCount (label_windows_disjoint labels hinj s t) N i
  have hAE : {ω | (W ω).length = k} =ᵐ[law r] X ⁻¹' {k} := by
    filter_upwards [length_ae_sum r labels hinj s t hs N hN W hW] with ω hω
    apply propext
    change ((W ω).length = k) ↔ X ω = k
    exact iff_of_eq (congrArg (fun n : ℕ => n = k) hω)
  rw [measure_congr hAE, ← Measure.map_apply hX (measurableSet_singleton _)]
  have he : Measure.map X (law r) = poissonMeasure ((∑ i, rate r (labels i))*⟨t-s,sub_nonneg.mpr hst⟩) :=
    total_count_map r labels hinj s t hs hst N hN
  rw [he,ClockSimpleBins.poisson_singleton]


theorem windowWord_diagonal (r : ℝ≥0) (labels : I → Clock)
    (hinj : Function.Injective labels) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂law r, windowWord labels t t ω = [] := by
  filter_upwards [ae_windowWord r labels hinj (t := t) ht] with ω hw
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  exact (not_lt_of_ge (hw.2.1 p hp).2) (hw.2.1 p hp).1

/-- Exact word atom on the actual deterministic window (s,t], including
the degenerate window. -/
theorem exact_shifted_word (r : ℝ≥0) (labels : I → Clock) (hinj : Function.Injective labels)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hρ : 0 < total (fun i => rate r (labels i))) {k : ℕ} (w : Fin k → I) :
    law r {ω | (windowWord labels s t ω).map Prod.snd = List.ofFn w} =
      poissonPMF ((total (fun i => rate r (labels i)))*⟨t-s,sub_nonneg.mpr hst⟩) k *
        ∏ i, labelWeight (fun a => rate r (labels a)) (w i) := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · have he : {ω | (windowWord labels s s ω).map Prod.snd = List.ofFn w} =ᵐ[law r]
        {ω | ([] : List I) = List.ofFn w} := by
      filter_upwards [windowWord_diagonal r labels hinj hs] with ω hω
      apply propext
      change (windowWord labels s s ω).map Prod.snd = List.ofFn w ↔ [] = List.ofFn w
      rw [hω,List.map_nil]
    rw [measure_congr he]
    change _ = ENNReal.ofReal (poissonPMFReal
      ((total (fun i => rate r (labels i)))*⟨s-s,sub_nonneg.mpr hst⟩) k) * _
    cases k with
    | zero =>
        have h0 : (⟨s-s,sub_nonneg.mpr hst⟩ : ℝ≥0) = 0 := by ext; simp
        simp [h0,poissonPMFReal]
    | succ k =>
        have h0 : (⟨s-s,sub_nonneg.mpr hst⟩ : ℝ≥0) = 0 := by ext; simp
        simp [h0,poissonPMFReal]
  · obtain ⟨N,hN⟩ := exists_nat_ge t
    rw [shifted_word_factor r labels hinj hs hlt N hN hρ w]
    rw [length_probability r labels hinj s t hs hst N hN _ (ae_windowWord r labels hinj hs)]
    rw [mul_comm]
    rfl

theorem nullMeasurable_shifted_wordFiber (r : ℝ≥0) (labels : I → Clock)
    (hinj : Function.Injective labels) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (w : List I) :
    NullMeasurableSet {ω | (windowWord labels s t ω).map Prod.snd = w} (law r) := by
  obtain ⟨N,hN⟩ := exists_nat_ge t
  let E := approxShiftWordEvent labels s t N w.get
  have hEm (n : ℕ) : MeasurableSet (E n) :=
    (measurable_gridRead labels (leftShift s t : Fin (2^n) → ℝ) (rightShift s t) N
      (fun _ _ h => shifted_disjoint hst h) hinj)
      ((wordSet w.get (gridOrder (J := Fin (2^n)))).to_countable.measurableSet)
  have ha : ∀ᵐ ω ∂law r, ∀ n : ℕ, ∀ v : List (ℝ × I),
      IsWindowSchedule labels s t ω v →
      gridRead labels (leftShift s t : Fin (2^n) → ℝ) (rightShift s t) N ω =
        listCounts (binStamps (t-s) (2^n) (relativeWord s v)) :=
    ae_all_iff.2 (fun n => grid_card_shifted r labels hinj hs hst N hN (2^n))
  refine ⟨stabilized E,stabilized_measurable E hEm,?_⟩
  filter_upwards [ha,ae_windowWord r labels hinj (t := t) hs] with ω hω hw
  apply propext
  have hev : ∀ᶠ n : ℕ in atTop, ω ∈ E n ↔ (windowWord labels s t ω).map Prod.snd = w := by
    filter_upwards [eventual_dyadic_memberships (t-s) (sub_pos.mpr hst) _
      (relative_sorted _ _ hw.1) (relative_in_window _ hw.2.1) w.get] with n hn
    have hg := hω n _ hw
    simpa only [E,approxShiftWordEvent,Set.mem_preimage,hg,relative_labels,List.ofFn_get] using hn.2
  exact (stabilized_iff hev).symm

end
end PS.ClockShiftedWord
