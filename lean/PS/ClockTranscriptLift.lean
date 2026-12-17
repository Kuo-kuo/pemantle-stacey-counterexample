import PS.ClockLinkTransfer

/-! A finite code for every admissible low transcript. A representative of
each realized low-coordinate fiber yields a total read-local selector; no
conditional probabilities on zero-mass transcripts are needed. -/
namespace PS.ClockTranscriptLift
open Set Finset MeasureTheory ProbabilityTheory
open ClockSpace Hierarchy Recurrence
open scoped Classical NNReal
noncomputable section

abbrev Anch {j r : ℕ} := {k // k ∈ interval j r}
abbrev SafeAnch (j r : ℕ) := {k // k ∈ (interval (j+1) r).filter (fun x => r * L (j+1) < x)}

def encodeSet (A T : Finset ℕ) : Finset {k // k ∈ A} :=
  Finset.univ.filter fun k => k.val ∈ T

def decodeSet (A : Finset ℕ) (T : Finset {k // k ∈ A}) : Finset ℕ :=
  T.image Subtype.val

theorem decodeSet_subset (A : Finset ℕ) (T : Finset {k // k ∈ A}) :
    decodeSet A T ⊆ A := by
  intro k hk
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hk
  exact x.property

theorem encodeSet_roundtrip {A T : Finset ℕ} (h : T ⊆ A) :
    decodeSet A (encodeSet A T) = T := by
  ext k
  constructor
  · intro hk
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk
    exact (Finset.mem_filter.mp hx).2
  · intro hk
    exact Finset.mem_image.mpr
      ⟨⟨k,h hk⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,rfl⟩

abbrev ChildCode (j r : ℕ) :=
  ∀ i : Fin (B (j+1)), Option (Finset (Anch (j := j) (r := childId j r i)))

abbrev Code (j r : ℕ) := ChildCode j r × Finset (SafeAnch j r)

def encode (j r : ℕ) (C : Children j) (s : Finset ℕ) : Code j r :=
  (fun i => (C i).map (encodeSet (interval j (childId j r i))),
    encodeSet ((interval (j+1) r).filter fun x => r * L (j+1) < x) s)

def children {j r : ℕ} (x : Code j r) : Children j :=
  fun i => (x.1 i).map (decodeSet (interval j (childId j r i)))

def safe {j r : ℕ} (x : Code j r) : Finset ℕ :=
  decodeSet ((interval (j+1) r).filter fun k => r * L (j+1) < k) x.2

theorem children_roundtrip {j r : ℕ} (C : Children j) (s : Finset ℕ)
    (h : ∀ i, anchors (C i) ⊆ interval j (childId j r i)) :
    children (encode j r C s) = C := by
  funext i
  have hi := h i
  unfold children encode
  cases hc : C i with
  | none => simp [hc]
  | some T =>
    simp only [hc,anchors,Option.getD_some] at hi
    dsimp only [Prod.fst]
    rw [hc]
    change some (decodeSet _ (encodeSet _ T)) = some T
    rw [encodeSet_roundtrip hi]

theorem safe_roundtrip {j r : ℕ} {s : Finset ℕ} (C : Children j)
    (h : s ⊆ (interval (j+1) r).filter (fun k => r * L (j+1) < k)) :
    safe (encode j r C s) = s := encodeSet_roundtrip h

theorem safe_interior {j r : ℕ} (x : Code j r) {k : ℕ} (hk : k ∈ safe x) :
    k ∈ interval (j+1) r ∧ r * L (j+1) < k :=
  Finset.mem_filter.mp (decodeSet_subset _ _ hk)

theorem actualSafe_code {Z j r : ℕ} (ω : Sample) (C : Children j) :
    safe (encode j r C (ClockAdaptiveCuts.actualSafe Z j r ω)) =
      ClockAdaptiveCuts.actualSafe Z j r ω := by
  apply safe_roundtrip
  intro k hk
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,(Finset.mem_filter.mp hk).2.1⟩

section Reify
variable {Ω I : Type} {D : I → Type} {T : Type} [Inhabited T]

def known (S : Set I) (x : Fresh.World D) : ∀ i : S, D i.val := fun i => x i.val

def selectRead (S : Set I) (Q : Set Ω) (world : Ω → Fresh.World D) (read : Ω → T)
    (x : Fresh.World D) : T :=
  if h : ∃ ω ∈ Q, known S (world ω) = known S x then read h.choose else default

theorem selectRead_reads (S : Set I) (Q : Set Ω) (world : Ω → Fresh.World D)
    (read : Ω → T) : Fresh.Reads S (selectRead S Q world read) := by
  intro x y h
  have he : known S x = known S y := funext (fun i => h i.val i.property)
  unfold selectRead
  rw [he]

theorem selectRead_exact (S : Set I) (Q : Set Ω) (world : Ω → Fresh.World D) (read : Ω → T)
    (h : ∀ ω ∈ Q, ∀ ω' ∈ Q, (∀ i ∈ S, world ω i = world ω' i) → read ω = read ω')
    {ω : Ω} (hω : ω ∈ Q) :
    selectRead S Q world read (world ω) = read ω := by
  unfold selectRead
  let he : ∃ ω' ∈ Q, known S (world ω') = known S (world ω) := ⟨ω,hω,rfl⟩
  rw [dif_pos he]
  exact h he.choose he.choose_spec.1 ω hω
    (fun i hi => congrFun he.choose_spec.2 ⟨i,hi⟩)

theorem selectRead_ae {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : Set I) (Q : Set Ω) (world : Ω → Fresh.World D) (read : Ω → T)
    (hQ : ∀ᵐ ω ∂μ, ω ∈ Q)
    (h : ∀ ω ∈ Q, ∀ ω' ∈ Q, (∀ i ∈ S, world ω i = world ω' i) → read ω = read ω') :
    selectRead S Q world read ∘ world =ᵐ[μ] read :=
  hQ.mono (fun _ hω => selectRead_exact S Q world read h hω)

end Reify
end
end PS.ClockTranscriptLift
