import PS.ClockCanonicalAtlas
import PS.ClockHighTable

/-! A sorted boundary list has one formal final index, but no physical
window following it. Complete the atlas by one constant Unit coordinate. -/
namespace PS.ClockAtlasTerminal
open Set Finset MeasureTheory ProbabilityTheory
open ClockSpace ClockCanonicalAtlas ClockPacketAtlas ClockConcreteReservoir ClockActualReservoir
open scoped Classical NNReal ENNReal
noncomputable section

def Extended {I : Type} (D : I → Type) : I ⊕ Unit → Type
  | .inl i => D i
  | .inr _ => Unit

instance extendedFintype {I : Type} (D : I → Type) [∀ i, Fintype (D i)] (p : I ⊕ Unit) :
    Fintype (Extended D p) := by
  cases p with
  | inl i => exact inferInstanceAs (Fintype (D i))
  | inr _ => exact inferInstanceAs (Fintype Unit)

instance extendedMeasurable {I : Type} (D : I → Type)
    [∀ i, MeasurableSpace (D i)] (p : I ⊕ Unit) : MeasurableSpace (Extended D p) := by
  cases p with
  | inl i => exact inferInstanceAs (MeasurableSpace (D i))
  | inr _ => exact inferInstanceAs (MeasurableSpace Unit)

instance extendedSingleton {I : Type} (D : I → Type)
    [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSingletonClass (D i)] (p : I ⊕ Unit) :
    MeasurableSingletonClass (Extended D p) := by
  cases p with
  | inl i => exact inferInstanceAs (MeasurableSingletonClass (D i))
  | inr _ => exact inferInstanceAs (MeasurableSingletonClass Unit)

def extend {Ω I : Type} {D : I → Type} (X : ∀ i, Ω → D i) :
    ∀ p, Ω → Extended D p
  | .inl i => X i
  | .inr _ => fun _ => ()

theorem extend_null {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} {D : I → Type}
    (X : ∀ i, Ω → D i) (hX : ∀ i v, NullMeasurableSet (X i ⁻¹' {v}) μ)
    (p : I ⊕ Unit) (v : Extended D p) :
    NullMeasurableSet (extend X p ⁻¹' {v}) μ := by
  cases p with
  | inl i => exact hX i v
  | inr i =>
    have h : extend X (.inr i) ⁻¹' {v} = Set.univ := by
      ext x
      exact iff_of_true (Subsingleton.elim () v) trivial
    rw [h]
    exact MeasurableSet.univ.nullMeasurableSet

theorem extend_independent {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D : I → Type} [∀ i, MeasurableSpace (D i)]
    (X : ∀ i, Ω → D i) (hi : iIndepFun X μ) : iIndepFun (extend X) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S T hT
  have hp : (∏ i ∈ S.toRight, μ (extend X (.inr i) ⁻¹' T (.inr i))) =
      if .inr () ∈ S then μ (extend X (.inr ()) ⁻¹' T (.inr ())) else 1 := by
    by_cases h : .inr () ∈ S
    · rw [if_pos h, Finset.prod_eq_single ()]
      · intro i _ _
        cases i
        contradiction
      · exact (fun hn => (hn (Finset.mem_toRight.mpr h)).elim)
    · rw [if_neg h]
      have hz : S.toRight = ∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        rintro ⟨⟩ hh
        exact h (Finset.mem_toRight.mp hh)
      simp [hz]
  rw [Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight, hp]
  have hL := hi.measure_inter_preimage_eq_mul S.toLeft
    (sets := fun i => T (.inl i)) (fun i hi => hT (.inl i) (Finset.mem_toLeft.mp hi))
  change μ (⋂ i ∈ S.toLeft, extend X (.inl i) ⁻¹' T (.inl i)) =
    (∏ i ∈ S.toLeft, μ (extend X (.inl i) ⁻¹' T (.inl i))) at hL
  rw [← hL]
  have he : (⋂ p ∈ S, extend X p ⁻¹' T p) =
      (⋂ i ∈ S.toLeft, extend X (.inl i) ⁻¹' T (.inl i)) ∩
      (if .inr () ∈ S then extend X (.inr ()) ⁻¹' T (.inr ()) else Set.univ) := by
    ext ω
    by_cases h : .inr () ∈ S
    · simp only [if_pos h, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_toLeft]
      exact ⟨fun hω => ⟨fun i hi => hω _ hi, hω _ h⟩, fun ⟨hl,hr⟩ i hi => by
        cases i with
        | inl i => exact hl i hi
        | inr i => cases i; exact hr⟩
    · simp only [if_neg h, Set.inter_univ, Set.mem_iInter, Finset.mem_toLeft]
      exact ⟨fun hω i hi => hω _ hi, fun hl i hi => by
        cases i with
        | inl i => exact hl i hi
        | inr i => cases i; exact (h hi).elim⟩
  rw [he]
  by_cases h : .inr () ∈ S
  · rw [if_pos h, if_pos h]
    by_cases h' : () ∈ T (.inr ())
    · have he' : extend X (.inr ()) ⁻¹' T (.inr ()) = Set.univ :=
        Set.eq_univ_of_forall (fun _ => h')
      simp [he']
    · have he' : extend X (.inr ()) ⁻¹' T (.inr ()) = ∅ :=
        by ext ω; exact iff_of_false (fun h => h' h) (Set.not_mem_empty ω)
      simp [he']
  · simp [h]

variable {Z : ℕ} {Q : Finset ℕ} {hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j}
variable {requested : Finset Clock} {B : Finset ℝ}

abbrev FullAtom (Z : ℕ) {Q : Finset ℕ} (hQ : ∀ j ∈ Q, ExpanderThreshold.start ≤ j)
    (requested : Finset Clock) (B : Finset ℝ) := Atom Z hQ requested B ⊕ Unit

abbrev FullOutput (p : FullAtom Z hQ requested B) :=
  Extended (Output (Z := Z) (hQ := hQ) (requested := requested) (B := B)) p

def indexOf (j : {j : ℕ // j ∈ Q}) (i : TimelineGrid.Cell B)
    (d : Decidable (i.val+1 < B.card)) : FullAtom Z hQ requested B :=
  @dite _ _ d (fun h => .inl (.inl (j,⟨i,h⟩))) (fun _ => .inr ())

def fullIndex (j : {j : ℕ // j ∈ Q}) :
    TimelineGrid.Cell B ↪ FullAtom Z hQ requested B where
  toFun i := indexOf j i (inferInstance : Decidable (i.val+1 < B.card))
  inj' := by
    intro i k he
    by_cases hi : i.val+1 < B.card <;> by_cases hk : k.val+1 < B.card
    · exact (by simpa [indexOf,hi,hk] using he)
    · simp [indexOf,hi,hk] at he
    · simp [indexOf,hi,hk] at he
    · apply Fin.ext
      have hi' := i.isLt
      have hk' := k.isLt
      omega

def mapReadAt (rev : Bool) (j : {j : ℕ // j ∈ Q}) (i : TimelineGrid.Cell B)
    (d : Decidable (i.val+1 < B.card)) :
    FullOutput (indexOf (Z := Z) (hQ := hQ) (requested := requested) j i d) →
      HarrisWindow.SharedMap (Reservoir j.val) :=
  match d with
  | .isTrue _ => fun z => if rev then z.2.2 else z.2.1
  | .isFalse _ => fun _ => id

def mapRead (rev : Bool) (j : {j : ℕ // j ∈ Q}) (i : TimelineGrid.Cell B) :
    FullOutput (fullIndex (Z := Z) (hQ := hQ) (requested := requested) j i) →
      HarrisWindow.SharedMap (Reservoir j.val) :=
  mapReadAt rev j i inferInstance

theorem mapRead_eval (rev : Bool) (j : {j : ℕ // j ∈ Q}) (i : TimelineGrid.Cell B)
    (d : Decidable (i.val+1 < B.card)) (ω : Sample) :
    mapReadAt rev j i d (extend (observe Z hQ requested B) (indexOf j i d) ω) =
      @dite _ _ d (fun h =>
        if rev then (observe Z hQ requested B (.inl (j,⟨i,h⟩)) ω).2.2 else
          (observe Z hQ requested B (.inl (j,⟨i,h⟩)) ω).2.1) (fun _ => id) := by
  cases d <;> rfl

theorem mapRead_actual (rev : Bool) (j : {j : ℕ // j ∈ Q}) (hB : ∀ a ∈ B, 0 ≤ a) :
    ∀ᵐ ω ∂law baseRate, ∀ i : TimelineGrid.Cell B,
      mapRead (Z := Z) (hQ := hQ) (requested := requested) rev j i
        (extend (observe Z hQ requested B) (fullIndex j i) ω) =
        ClockActualGridPiece.cellMap Z j.val (hQ _ j.property) rev i ω := by
  have h := ae_all_iff.2 (fun i : ActiveCell B =>
    observe_owner_maps Z hQ requested (j,i) baseRate hB)
  filter_upwards [h] with ω hw
  intro i
  change mapReadAt rev j i _ (extend (observe Z hQ requested B) (indexOf j i _) ω) = _
  rw [mapRead_eval]
  by_cases hi : i.val+1 < B.card
  · have he := hw ⟨i,hi⟩
    cases rev
    · have hf := congrArg Prod.fst he
      simpa [hi,ClockActualGridPiece.cellMap,chosenMap,
        ClockReverseReservoir.orientedMap,cellLeft,cellRight] using hf
    · have hb := congrArg Prod.snd he
      simpa [hi,ClockActualGridPiece.cellMap,chosenMap,
        ClockReverseReservoir.orientedMap,cellLeft,cellRight] using hb
  · simp [hi,ClockActualGridPiece.cellMap]

def highAtlas (j : {j : ℕ // j ∈ Q}) (hB : ∀ a ∈ B, 0 ≤ a) :
    ClockHighTable.Atlas (D := FullOutput (Z := Z) (hQ := hQ) (requested := requested) (B := B))
      (B := B) (Z := Z) (hQ _ j.property) where
  X := extend (observe Z hQ requested B)
  null := extend_null _ (observe_null Z hQ requested B baseRate hB)
  idx := fullIndex j
  forward := mapRead false j
  backward := mapRead true j
  nonneg := hB
  forward_actual := mapRead_actual false j hB
  backward_actual := mapRead_actual true j hB

theorem highAtlas_independent (j : {j : ℕ // j ∈ Q}) (hB : ∀ a ∈ B, 0 ≤ a) :
    iIndepFun (highAtlas (Z := Z) (hQ := hQ) (requested := requested) j hB).X (law baseRate) :=
  extend_independent _ (observe_independent Z hQ requested B baseRate hB)

end
end PS.ClockAtlasTerminal
