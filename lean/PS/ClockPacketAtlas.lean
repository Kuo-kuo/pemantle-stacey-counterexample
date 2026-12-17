import PS.ClockProductPacket
import PS.ClockPacketProjection
import PS.TimelineGrid
import PS.ClockConcreteReservoir

/-! A finite atlas of clock-time observations. Reservoir alphabets vary
from cell to cell; only their declared physical supports are read.
All unused padding clocks are fresh and have no place in the observer. -/
namespace PS.ClockPacketAtlas
open Set Finset MeasureTheory ProbabilityTheory
open ClockSpace ClockShiftedWord ClockProductPacket ClockPacketProjection
open scoped Classical NNReal ENNReal
noncomputable section

variable {W A L : Type} [Fintype W] [Fintype A] [DecidableEq A] [Fintype L]

def cutoff (clocks : A → Clock) (lane : L → Clock) : ℕ :=
  (Finset.univ.sup fun a : A => recoveryIndex (clocks a)) +
    (Finset.univ.sup fun i : L => recoveryIndex (lane i)) + 1

omit [Fintype W] [DecidableEq A] in
theorem clock_below_cutoff (clocks : A → Clock) (lane : L → Clock) (a : A) :
    recoveryIndex (clocks a) < cutoff clocks lane := by
  have h := Finset.le_sup (f := fun a => recoveryIndex (clocks a)) (Finset.mem_univ a)
  change recoveryIndex (clocks a) ≤ _ at h
  unfold cutoff
  omega

omit [Fintype W] [DecidableEq A] in
theorem lane_below_cutoff (clocks : A → Clock) (lane : L → Clock) (i : L) :
    recoveryIndex (lane i) < cutoff clocks lane := by
  have h := Finset.le_sup (f := fun i => recoveryIndex (lane i)) (Finset.mem_univ i)
  change recoveryIndex (lane i) ≤ _ at h
  unfold cutoff
  omega

def activeLabels (clocks : A → Clock) (lane : L → Clock) (support : W → Finset A)
    (w : W) (a : A) : Clock :=
  if a ∈ support w then clocks a
  else .inl (cutoff clocks lane + (Fintype.equivFin (W × A) (w,a)).val)

theorem activeLabels_hits_lane (clocks : A → Clock) (lane : L → Clock) (support : W → Finset A)
    {w : W} {a : A} {l : L} (h : activeLabels clocks lane support w a = lane l) :
    a ∈ support w ∧ clocks a = lane l := by
  by_cases ha : a ∈ support w
  · exact ⟨ha, by simpa [activeLabels,ha] using h⟩
  · have hh := lane_below_cutoff clocks lane l
    rw [← h] at hh
    simp [activeLabels,ha,recoveryIndex] at hh

theorem activeLabels_cases (clocks : A → Clock) (lane : L → Clock) (support : W → Finset A)
    {w v : W} {a b : A}
    (h : activeLabels clocks lane support w a = activeLabels clocks lane support v b) :
    (a ∈ support w ∧ b ∈ support v ∧ clocks a = clocks b) ∨ (w = v ∧ a = b) := by
  have hi := clock_below_cutoff clocks lane a
  have hj := clock_below_cutoff clocks lane b
  by_cases ha : a ∈ support w <;> by_cases hb : b ∈ support v
  · exact Or.inl ⟨ha,hb,by simpa [activeLabels,ha,hb] using h⟩
  · simp only [activeLabels,ha,hb,if_true,if_false] at h
    rw [h] at hi
    simp [recoveryIndex] at hi
  · simp only [activeLabels,ha,hb,if_true,if_false] at h
    rw [← h] at hj
    simp [recoveryIndex] at hj
  · simp only [activeLabels,ha,hb,if_true,if_false,Sum.inl.injEq,Nat.add_left_cancel_iff] at h
    exact Or.inr (Prod.ext_iff.mp ((Fintype.equivFin (W × A)).injective (Fin.ext h)))

theorem activeLabels_inj (clocks : A ↪ Clock) (lane : L → Clock) (support : W → Finset A)
    (w : W) : Function.Injective (activeLabels clocks lane support w) := by
  intro a b h
  rcases activeLabels_cases clocks lane support h with ⟨_,_,h'⟩ | ⟨_,h'⟩
  · exact clocks.injective h'
  · exact h'

def subLabel (support : W → Finset A) (w : W) : (support w : Type) ↪ A :=
  ⟨Subtype.val, Subtype.val_injective⟩

def projectLabels {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : J ↪ I) (xs : List I) : List J :=
  xs.filterMap (prelabel e)

omit [Fintype W] [Fintype A] [DecidableEq A] [Fintype L] in
theorem projectLabels_timed {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : J ↪ I) (xs : List (ℝ × I)) :
    projectLabels e (xs.map Prod.snd) = (project e xs).map Prod.snd := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : prelabel e x.2 <;> simpa [projectLabels,project,h] using ih

variable (D : W → Type)

def atlasRead (support : W → Finset A) (read : ∀ w, List (support w : Type) → D w) :
    ∀ w, List A → D w :=
  fun w l => read w (projectLabels (subLabel support w) l)

def atlasObserve (clocks : A ↪ Clock) (lane : L → Clock) (support : W → Finset A)
    (a₀ : A) (s t : W ⊕ L → ℝ) (read : ∀ w, List (support w : Type) → D w) :
    (p : W ⊕ L) → Sample → Mixed D p :=
  mixedObserve D (activeLabels clocks lane support) lane a₀ s t (atlasRead D support read)

theorem atlas_owner_exact (r : ℝ≥0) (clocks : A ↪ Clock) (lane : L → Clock)
    (support : W → Finset A) (a₀ : A) (s t : W ⊕ L → ℝ)
    (read : ∀ w, List (support w : Type) → D w) (w : W) (hs : 0 ≤ s (.inl w)) :
    ∀ᵐ ω ∂law r, atlasObserve D clocks lane support a₀ s t read (.inl w) ω =
      read w ((windowWord (clocks ∘ subLabel support w) (s (.inl w)) (t (.inl w)) ω).map Prod.snd) := by
  filter_upwards [actual_packet_projection r (activeLabels clocks lane support w)
    (activeLabels_inj clocks lane support w) (subLabel support w) (t := t (.inl w)) hs] with ω h
  have he : activeLabels clocks lane support w ∘ subLabel support w = clocks ∘ subLabel support w := by
    funext a
    have ha : a.val ∈ support w := a.property
    simp only [Function.comp_apply, subLabel, Function.Embedding.coeFn_mk, activeLabels, ha, if_true]
  rw [he] at h
  change atlasRead D support read w
    ((windowWord (activeLabels clocks lane support w) _ _ _).map Prod.snd) = _
  unfold atlasRead
  rw [projectLabels_timed,h]

theorem atlas_lane_exact (r : ℝ≥0) (clocks : A ↪ Clock) (lane : L → Clock)
    (support : W → Finset A) (a₀ : A) (s t : W ⊕ L → ℝ)
    (read : ∀ w, List (support w : Type) → D w) (i : L) (hs : 0 ≤ s (.inr i)) :
    ∀ᵐ ω ∂law r, atlasObserve D clocks lane support a₀ s t read (.inr i) ω = true ↔
      ∃ k, mark (lane i) k ω ∈ Ioc (s (.inr i)) (t (.inr i)) :=
  mixed_lane_exact D r _ lane a₀ s t (atlasRead D support read) i hs

theorem atlas_nominal_disjoint (clocks : A ↪ Clock) (lane : L → Clock)
    (support : W → Finset A) (s t : W ⊕ L → ℝ)
    (hW : ∀ w v, w ≠ v → ∀ a, a ∈ support w → a ∈ support v →
      Disjoint (Ioc (s (.inl w)) (t (.inl w))) (Ioc (s (.inl v)) (t (.inl v))))
    (w v : W) (hne : w ≠ v) (a b : A)
    (he : activeLabels clocks lane support w a = activeLabels clocks lane support v b) :
    Disjoint (Ioc (s (.inl w)) (t (.inl w))) (Ioc (s (.inl v)) (t (.inl v))) := by
  rcases activeLabels_cases clocks lane support he with ⟨ha,hb,hh⟩ | ⟨h,_⟩
  · obtain rfl := clocks.injective hh
    exact hW w v hne a ha hb
  · exact (hne h).elim

variable [∀ p, Fintype (Mixed (L := L) D p)]
variable [∀ p, MeasurableSpace (Mixed (L := L) D p)]
variable [∀ p, DiscreteMeasurableSpace (Mixed (L := L) D p)]

theorem atlas_null (r : ℝ≥0) (clocks : A ↪ Clock) (lane : L → Clock)
    (support : W → Finset A) (a₀ : A) (s t : W ⊕ L → ℝ)
    (hs : ∀ p, 0 ≤ s p) (hst : ∀ p, s p < t p)
    (read : ∀ w, List (support w : Type) → D w) (p : W ⊕ L) (v : Mixed D p) :
    NullMeasurableSet (atlasObserve D clocks lane support a₀ s t read p ⁻¹' {v}) (law r) :=
  mixed_null D r _ (activeLabels_inj clocks lane support) lane a₀ s t hs hst
    (atlasRead D support read) p v

theorem atlas_independent (r : ℝ≥0) (clocks : A ↪ Clock) (lane : L → Clock)
    (support : W → Finset A) (a₀ : A) (s t : W ⊕ L → ℝ)
    (hs : ∀ p, 0 ≤ s p) (hst : ∀ p, s p < t p)
    (hW : ∀ w v, w ≠ v → ∀ a, a ∈ support w → a ∈ support v →
      Disjoint (Ioc (s (.inl w)) (t (.inl w))) (Ioc (s (.inl v)) (t (.inl v))))
    (hL : ∀ i j, i ≠ j → lane i = lane j →
      Disjoint (Ioc (s (.inr i)) (t (.inr i))) (Ioc (s (.inr j)) (t (.inr j))))
    (hWL : ∀ w i a, a ∈ support w → clocks a = lane i →
      Disjoint (Ioc (s (.inl w)) (t (.inl w))) (Ioc (s (.inr i)) (t (.inr i))))
    (read : ∀ w, List (support w : Type) → D w) :
    iIndepFun (atlasObserve D clocks lane support a₀ s t read) (law r) :=
  mixed_independent D r _ (activeLabels_inj clocks lane support) lane a₀ s t hs hst
    (atlas_nominal_disjoint clocks lane support s t hW) hL (fun w i a h =>
      let he := activeLabels_hits_lane clocks lane support h
      hWL w i a he.1 he.2) (atlasRead D support read)


section Concrete
open TimelineGrid ClockConcreteReservoir ClockActualReservoir

/-- A terminal entry has no right boundary and is not a random atom. -/
abbrev ActiveCell (B : Finset ℝ) := {i : TimelineGrid.Cell B // i.val+1 < B.card}

def cellLeft {B : Finset ℝ} (i : ActiveCell B) : ℝ := time B i.val
def cellRight {B : Finset ℝ} (i : ActiveCell B) : ℝ := atNat B (i.val.val+1)

theorem cellRight_eq_time {B : Finset ℝ} (i : ActiveCell B) :
    cellRight i = time B ⟨i.val.val+1,i.property⟩ :=
  atNat_cell B ⟨i.val.val+1,i.property⟩

theorem cellLeft_lt_right {B : Finset ℝ} (i : ActiveCell B) : cellLeft i < cellRight i := by
  rw [cellRight_eq_time]
  exact time_strict B (Nat.lt_succ_self _)

theorem activeCells_disjoint {B : Finset ℝ} {i k : ActiveCell B} (h : i ≠ k) :
    Disjoint (Ioc (cellLeft i) (cellRight i)) (Ioc (cellLeft k) (cellRight k)) := by
  have hne : i.val ≠ k.val := fun h' => h (Subtype.ext h')
  rcases lt_or_gt_of_ne hne with hl | hl
  · have hr : cellRight i ≤ cellLeft k := by
      rw [cellRight_eq_time]
      exact (time_strict B).monotone hl
    exact Set.disjoint_left.mpr (fun _ hx hy => (not_lt_of_ge (hx.2.trans hr)) hy.1)
  · have hr : cellRight k ≤ cellLeft i := by
      rw [cellRight_eq_time]
      exact (time_strict B).monotone hl
    exact Set.disjoint_left.mpr (fun _ hx hy => (not_lt_of_ge (hy.2.trans hr)) hx.1)

theorem reservoir_label_block (Z j : ℕ) (hj : ExpanderThreshold.start ≤ j) (u : Reservoir j) :
    Arms.block (P₀ Z) j (embed Z j hj u) :=
  Arms.trap_block _ (Concrete.trapLabel_mem _ j (relabel Z j hj u))

theorem reservoir_clocks_disjoint (Z : ℕ) {j k : ℕ}
    (hj : ExpanderThreshold.start ≤ j) (hk : ExpanderThreshold.start ≤ k) (hne : j ≠ k)
    (a : HarrisWindow.Label (Reservoir j)) (b : HarrisWindow.Label (Reservoir k)) :
    clockLabels (embed Z j hj) a ≠ clockLabels (embed Z k hk) b := by
  intro he
  have hv (x : Reservoir j) (y : Reservoir k) (h : embed Z j hj x = embed Z k hk y) : False := by
    have h₁ := reservoir_label_block Z j hj x
    have h₂ := reservoir_label_block Z k hk y
    rw [← h] at h₂
    exact hne (Arms.block_unique _ h₁ h₂)
  rcases a with a|⟨a,a'⟩ <;> rcases b with b|⟨b,b'⟩
  · exact hv a b (Sum.inl.inj he)
  · exact Sum.noConfusion he
  · exact Sum.noConfusion he
  · exact hv a b (congrArg Prod.fst (Sum.inr.inj he))

/-- Varying reservoir alphabets have compatible physical time cells:
different layers have disjoint clock supports, and distinct cells of
one layer have disjoint time supports. -/
theorem concrete_reservoir_regions_disjoint {B : Finset ℝ} (Z : ℕ) {j k : ℕ}
    (hj : ExpanderThreshold.start ≤ j) (hk : ExpanderThreshold.start ≤ k)
    {i v : ActiveCell B} (hne : (j,i) ≠ (k,v))
    (a : HarrisWindow.Label (Reservoir j)) (b : HarrisWindow.Label (Reservoir k))
    (he : clockLabels (embed Z j hj) a = clockLabels (embed Z k hk) b) :
    Disjoint (Ioc (cellLeft i) (cellRight i)) (Ioc (cellLeft v) (cellRight v)) := by
  by_cases hk' : j = k
  · exact activeCells_disjoint (fun h => hne (Prod.ext hk' h))
  · exact (reservoir_clocks_disjoint Z hj hk hk' a b he).elim

end Concrete

section Dependent
variable {X : Type} [Fintype X] (I : X → Type) [∀ w, Fintype (I w)]
variable (labels : ∀ w, I w ↪ Clock)

def unionSet : Finset Clock :=
  insert (.inl 0) (Finset.univ.biUnion fun w => Finset.univ.image (labels w))

abbrev Alphabet := (unionSet I labels : Type)

def prime : Alphabet I labels := ⟨.inl 0, Finset.mem_insert_self _ _⟩

def globalClock : Alphabet I labels ↪ Clock := ⟨Subtype.val, Subtype.val_injective⟩

theorem physical_mem_union (w : X) (a : I w) : labels w a ∈ unionSet I labels :=
  Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨w,Finset.mem_univ _,
    Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)

def localToGlobal (w : X) (a : I w) : Alphabet I labels :=
  ⟨labels w a, physical_mem_union I labels w a⟩

def physicalSupport (w : X) : Finset (Alphabet I labels) :=
  Finset.univ.image (localToGlobal I labels w)

def physicalEquiv (w : X) : I w ≃ (physicalSupport I labels w : Type) :=
  Equiv.ofBijective (fun a => ⟨localToGlobal I labels w a,
    Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩) (by
      constructor
      · intro a b h
        exact (labels w).injective (congrArg (fun z => z.val.val) h)
      · rintro ⟨a,ha⟩
        obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
        exact ⟨b,rfl⟩)

theorem physicalEquiv_label (w : X) (a : I w) :
    globalClock I labels (subLabel (physicalSupport I labels) w (physicalEquiv I labels w a)) =
      labels w a := rfl

theorem physicalSupport_mem (w : X) (a : Alphabet I labels) :
    a ∈ physicalSupport I labels w ↔ ∃ b, globalClock I labels a = labels w b := by
  constructor
  · intro ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨b,rfl⟩
  · rintro ⟨b,hb⟩
    exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,Subtype.ext hb.symm⟩

variable [∀ w, DecidableEq (I w)]

theorem atlas_physical_word (r : ℝ≥0) (w : X) (s t : ℝ) (hs : 0 ≤ s) :
    ∀ᵐ ω ∂law r,
      ((windowWord (globalClock I labels ∘ subLabel (physicalSupport I labels) w) s t ω).map Prod.snd).map
        (physicalEquiv I labels w).symm =
      (windowWord (labels w) s t ω).map Prod.snd := by
  let e := (physicalEquiv I labels w).toEmbedding
  let c := globalClock I labels ∘ subLabel (physicalSupport I labels) w
  have he : c ∘ e = labels w := rfl
  filter_upwards [actual_packet_projection r c ((globalClock I labels).injective.comp
    (subLabel (physicalSupport I labels) w).injective) e (t := t) hs] with ω h
  rw [he] at h
  rw [← h, ← projectLabels_timed]
  have hp (a : physicalSupport I labels w) : prelabel e a = some ((physicalEquiv I labels w).symm a) :=
    (prelabel_some_iff e a _).2 ((physicalEquiv I labels w).apply_symm_apply a)
  unfold projectLabels
  change _ = List.filterMap (prelabel e) _
  rw [show prelabel e = fun a => some ((physicalEquiv I labels w).symm a) from funext hp,
    List.filterMap_eq_map']

def physicalRead (D : X → Type) (read : ∀ w, List (I w) → D w) :
    ∀ w, List (physicalSupport I labels w : Type) → D w :=
  fun w l => read w (l.map (physicalEquiv I labels w).symm)

def physicalAtlas {Y : Type} [Fintype Y] (lane : Y → Clock) (s t : X ⊕ Y → ℝ)
    (D : X → Type) (read : ∀ w, List (I w) → D w) :
    (p : X ⊕ Y) → Sample → Mixed D p :=
  atlasObserve D (globalClock I labels) lane (physicalSupport I labels) (prime I labels)
    s t (physicalRead I labels D read)

theorem physicalAtlas_owner {Y : Type} [Fintype Y] (r : ℝ≥0) (lane : Y → Clock)
    (s t : X ⊕ Y → ℝ) (D : X → Type) (read : ∀ w, List (I w) → D w)
    (w : X) (hs : 0 ≤ s (.inl w)) :
    ∀ᵐ ω ∂law r, physicalAtlas I labels lane s t D read (.inl w) ω =
      read w ((windowWord (labels w) (s (.inl w)) (t (.inl w)) ω).map Prod.snd) := by
  filter_upwards [atlas_owner_exact D r (globalClock I labels) lane (physicalSupport I labels)
    (prime I labels) s t (physicalRead I labels D read) w hs,
    atlas_physical_word I labels r w _ _ hs] with ω h₁ h₂
  exact h₁.trans (congrArg (read w) h₂)

omit [∀ w, DecidableEq (I w)] in
theorem physicalAtlas_lane {Y : Type} [Fintype Y] (r : ℝ≥0) (lane : Y → Clock)
    (s t : X ⊕ Y → ℝ) (D : X → Type) (read : ∀ w, List (I w) → D w)
    (i : Y) (hs : 0 ≤ s (.inr i)) :
    ∀ᵐ ω ∂law r, physicalAtlas I labels lane s t D read (.inr i) ω = true ↔
      ∃ k, mark (lane i) k ω ∈ Ioc (s (.inr i)) (t (.inr i)) :=
  atlas_lane_exact D r _ lane _ _ s t (physicalRead I labels D read) i hs

omit [∀ w, DecidableEq (I w)] in
theorem physicalAtlas_independent {Y : Type} [Fintype Y] (r : ℝ≥0) (lane : Y → Clock)
    (s t : X ⊕ Y → ℝ) (D : X → Type)
    [∀ p : X ⊕ Y, Fintype (Mixed D p)] [∀ p : X ⊕ Y, MeasurableSpace (Mixed D p)]
    [∀ p : X ⊕ Y, DiscreteMeasurableSpace (Mixed D p)]
    (hs : ∀ p, 0 ≤ s p) (hst : ∀ p, s p < t p)
    (hW : ∀ w v, w ≠ v → ∀ a b, labels w a = labels v b →
      Disjoint (Ioc (s (.inl w)) (t (.inl w))) (Ioc (s (.inl v)) (t (.inl v))))
    (hL : ∀ i j, i ≠ j → lane i = lane j →
      Disjoint (Ioc (s (.inr i)) (t (.inr i))) (Ioc (s (.inr j)) (t (.inr j))))
    (hWL : ∀ w i a, labels w a = lane i →
      Disjoint (Ioc (s (.inl w)) (t (.inl w))) (Ioc (s (.inr i)) (t (.inr i))))
    (read : ∀ w, List (I w) → D w) :
    iIndepFun (physicalAtlas I labels lane s t D read) (law r) :=
  atlas_independent D r _ lane _ _ s t hs hst (fun w v h a ha hb => by
    obtain ⟨a',ha'⟩ := (physicalSupport_mem I labels w a).mp ha
    obtain ⟨b',hb'⟩ := (physicalSupport_mem I labels v a).mp hb
    exact hW w v h a' b' (ha'.symm.trans hb')) hL (fun w i a ha h => by
    obtain ⟨b,hb⟩ := (physicalSupport_mem I labels w a).mp ha
    exact hWL w i b (hb.symm.trans h)) (physicalRead I labels D read)

omit [∀ w, DecidableEq (I w)] in
theorem physicalAtlas_null {Y : Type} [Fintype Y] (r : ℝ≥0) (lane : Y → Clock)
    (s t : X ⊕ Y → ℝ) (D : X → Type)
    [∀ p : X ⊕ Y, Fintype (Mixed D p)] [∀ p : X ⊕ Y, MeasurableSpace (Mixed D p)]
    [∀ p : X ⊕ Y, DiscreteMeasurableSpace (Mixed D p)]
    (hs : ∀ p, 0 ≤ s p) (hst : ∀ p, s p < t p) (read : ∀ w, List (I w) → D w)
    (p : X ⊕ Y) (v : Mixed D p) :
    NullMeasurableSet (physicalAtlas I labels lane s t D read p ⁻¹' {v}) (law r) :=
  atlas_null D r _ lane _ _ s t hs hst (physicalRead I labels D read) p v

end Dependent

section LayerGrid
open ClockConcreteReservoir ClockActualReservoir HarrisWindow

abbrev ReservoirAtom (Q : Finset ℕ) (B : Finset ℝ) := {j : ℕ // j ∈ Q} × ActiveCell B

def atlasLabels (Z : ℕ) {Q : Finset ℕ} {B : Finset ℝ}
    (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j) (w : ReservoirAtom Q B) :
    Label (Reservoir w.1.val) ↪ Clock :=
  ⟨clockLabels (embed Z _ (hQ _ w.1.property)), clockLabels_injective _⟩

def leftEnd {Q : Finset ℕ} {B : Finset ℝ} {Y : Type} (laneCell : Y → ActiveCell B) :
    ReservoirAtom Q B ⊕ Y → ℝ :=
  Sum.elim (fun w => cellLeft w.2) (cellLeft ∘ laneCell)

def rightEnd {Q : Finset ℕ} {B : Finset ℝ} {Y : Type} (laneCell : Y → ActiveCell B) :
    ReservoirAtom Q B ⊕ Y → ℝ :=
  Sum.elim (fun w => cellRight w.2) (cellRight ∘ laneCell)

theorem leftEnd_nonneg {Q : Finset ℕ} {B : Finset ℝ} {Y : Type} (laneCell : Y → ActiveCell B)
    (hB : ∀ a ∈ B, 0 ≤ a) (p : ReservoirAtom Q B ⊕ Y) : 0 ≤ leftEnd laneCell p := by
  rcases p with w|i
  · exact hB _ (TimelineGrid.time_mem _ w.2.val)
  · exact hB _ (TimelineGrid.time_mem _ (laneCell i).val)

theorem leftEnd_lt_rightEnd {Q : Finset ℕ} {B : Finset ℝ} {Y : Type} (laneCell : Y → ActiveCell B)
    (p : ReservoirAtom Q B ⊕ Y) : leftEnd laneCell p < rightEnd laneCell p := by
  rcases p with w|i
  · exact cellLeft_lt_right w.2
  · exact cellLeft_lt_right (laneCell i)

def reservoirGridObserve {Q : Finset ℕ} {B : Finset ℝ} {Y : Type} [Fintype Y]
    (Z : ℕ) (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j)
    (lane : Y → Clock) (laneCell : Y → ActiveCell B) :
    (p : ReservoirAtom Q B ⊕ Y) → Sample →
      Mixed (fun w : ReservoirAtom Q B => SharedMap (Reservoir w.1.val)) p :=
  physicalAtlas (fun w : ReservoirAtom Q B => Label (Reservoir w.1.val)) (atlasLabels Z hQ)
    lane (leftEnd laneCell) (rightEnd laneCell) _
    (fun w => applyWord (reservoirGraph Z w.1.val (hQ _ w.1.property)))

theorem reservoirGrid_actual {Q : Finset ℕ} {B : Finset ℝ} {Y : Type} [Fintype Y]
    (Z : ℕ) (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j)
    (lane : Y → Clock) (laneCell : Y → ActiveCell B) (w : ReservoirAtom Q B)
    (r : ℝ≥0) (hB : ∀ a ∈ B, 0 ≤ a) :
    ∀ᵐ ω ∂law r, reservoirGridObserve Z hQ lane laneCell (.inl w) ω =
      forwardMap Z w.1.val (hQ _ w.1.property) (cellLeft w.2) (cellRight w.2) ω :=
  physicalAtlas_owner _ _ r lane _ _ _ _ w (leftEnd_nonneg laneCell hB (.inl w))

theorem reservoirGrid_independent {Q : Finset ℕ} {B : Finset ℝ} {Y : Type} [Fintype Y]
    (Z : ℕ) (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j)
    (lane : Y → Clock) (laneCell : Y → ActiveCell B)
    [∀ p : ReservoirAtom Q B ⊕ Y, Fintype
      (Mixed (fun w : ReservoirAtom Q B => SharedMap (Reservoir w.1.val)) p)]
    [∀ p : ReservoirAtom Q B ⊕ Y, MeasurableSpace
      (Mixed (fun w : ReservoirAtom Q B => SharedMap (Reservoir w.1.val)) p)]
    [∀ p : ReservoirAtom Q B ⊕ Y, DiscreteMeasurableSpace
      (Mixed (fun w : ReservoirAtom Q B => SharedMap (Reservoir w.1.val)) p)]
    (r : ℝ≥0) (hB : ∀ a ∈ B, 0 ≤ a)
    (hY : ∀ x y, x ≠ y → lane x = lane y → laneCell x ≠ laneCell y)
    (hcross : ∀ w i a, atlasLabels Z hQ w a = lane i → w.2 ≠ laneCell i) :
    iIndepFun (reservoirGridObserve Z hQ lane laneCell) (law r) := by
  apply physicalAtlas_independent _ _ _ _ _ _ _ (leftEnd_nonneg laneCell hB) (leftEnd_lt_rightEnd laneCell)
  · intro w v hn a b he
    exact concrete_reservoir_regions_disjoint Z (hQ _ w.1.property) (hQ _ v.1.property)
      (fun hh => hn (Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (congrArg (fun p : ℕ × ActiveCell B => p.2) hh))) a b he
  · intro x y h he
    exact activeCells_disjoint (hY x y h he)
  · intro w i a he
    exact activeCells_disjoint (hcross w i a he)

end LayerGrid
end
end PS.ClockPacketAtlas
