import PS.Words

/-! Pathwise finite-modification lemma on unit time cells. No probability is assumed.
The finite row property must separately be justified for a Harris realization. -/
namespace PS.Repairs

abbrev Cell := ℕ × ℕ

def spread {α : Type} (R : α → Set α) (A : Set α) : Set α :=
  {z | ∃ x ∈ A, z ∈ R x}

theorem spread_finite {α : Type} {R : α → Set α} (hf : ∀ z, (R z).Finite)
    {A : Set α} (hA : A.Finite) : (spread R A).Finite := by
  induction A, hA using Set.Finite.induction_on with
  | empty => simp [spread]
  | @insert a s _ _ ih =>
    apply ((hf a).union ih).subset
    rintro z ⟨x,hx,hz⟩
    rcases Set.mem_insert_iff.mp hx with rfl | h
    · exact Or.inl hz
    · exact Or.inr ⟨x,h,hz⟩

/-- A removed recovery stays at the site. An inserted arrow crosses an old edge.
The two coordinates are the vertex and the integer part of the time. -/
def edit (G : Graph) (c : Cell) : Set Cell :=
  (fun v => (v,c.2)) '' (insert c.1 (G.neighborSet c.1))

theorem edit_finite {G : Graph} (hG : LocalFinite G) (c : Cell) :
    (edit G c).Finite :=
  ((hG c.1).insert c.1).image _

/-- An unmodified segment may start at any point within its first time cell. -/
inductive Travel (G : Graph) (R : Cell → Set Cell) (I : Set Cell) : ℕ → Cell → Prop
  | start {u v} : u ∈ I → v ∈ R u → Travel G R I 0 v
  | keep {k v} : Travel G R I k v → Travel G R I (k+1) v
  | change {k v w z} : Travel G R I k v → w ∈ edit G v → z ∈ R w →
      Travel G R I (k+1) z

variable {G : Graph} {R : Cell → Set Cell} {I : Set Cell}

theorem finite_travel (hG : LocalFinite G) (hR : ∀ z, (R z).Finite) (hI : I.Finite)
    (k : ℕ) : {z | Travel G R I k z}.Finite := by
  induction k with
  | zero =>
    apply (spread_finite hR hI).subset
    intro z hz
    cases hz with
    | start hu hv => exact ⟨_,hu,hv⟩
  | succ k ih =>
    apply (ih.union (spread_finite hR (spread_finite (edit_finite hG) ih))).subset
    intro z hz
    cases hz with
    | keep h => exact Or.inl h
    | change h he hr => exact Or.inr ⟨_,⟨_,h,he⟩,hr⟩

theorem bounded_cells {A : Set Cell} (hA : A.Finite) :
    ∃ m : ℕ, ∀ z ∈ A, z.1 < m ∧ z.2 < m := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨0,fun _ h => False.elim h⟩
  | @insert a s _ _ ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨max m (max a.1 a.2 + 1), ?_⟩
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hs
    · omega
    · have hz' := hm z hs
      omega

theorem no_escape (hG : LocalFinite G) (hR : ∀ z, (R z).Finite) (hI : I.Finite)
    (k : ℕ) : ∃ m : ℕ, ∀ z, Travel G R I k z → z.1 < m ∧ z.2 < m :=
  bounded_cells (finite_travel hG hR hI k)

end PS.Repairs
