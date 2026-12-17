import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-! Finite graphical words for a graph on a countably infinite enumerated vertex set. -/
namespace PS

abbrev Graph := SimpleGraph ℕ

def ConnectedG (G : Graph) : Prop :=
  ∀ u v, Relation.ReflTransGen G.Adj u v

def LocalFinite (G : Graph) : Prop :=
  ∀ u, (G.neighborSet u).Finite

def insertEdge (G : Graph) (x y : ℕ) (hne : x ≠ y) : Graph where
  Adj u v := G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)
  symm := by
    intro u v h
    rcases h with h | h | h
    · exact Or.inl (G.symm h)
    · exact Or.inr (Or.inr h.symm)
    · exact Or.inr (Or.inl h.symm)
  loopless := by
    intro u h
    rcases h with h | h | h
    · exact G.loopless u h
    · exact hne (h.1.symm.trans h.2)
    · exact hne (h.2.symm.trans h.1)

variable {G H : Graph} {x y : ℕ}

theorem grow (G : Graph) (hne : x ≠ y) : G ≤ insertEdge G x y hne :=
  fun _ _ h => Or.inl h

theorem genuine (hne : x ≠ y) (h : ¬ G.Adj x y) :
    G < insertEdge G x y hne := by
  refine lt_of_le_of_ne (grow G hne) ?_
  intro heq
  have hle : insertEdge G x y hne ≤ G := le_of_eq heq.symm
  exact h (hle (show (insertEdge G x y hne).Adj x y from Or.inr (Or.inl ⟨rfl,rfl⟩)))

theorem connected_insert (hne : x ≠ y) (hc : ConnectedG G) :
    ConnectedG (insertEdge G x y hne) :=
  fun u v => Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) (hc u v)

theorem locallyFinite_insert (hne : x ≠ y) (hf : LocalFinite G) :
    LocalFinite (insertEdge G x y hne) := by
  intro u
  apply ((hf u).union ((Set.finite_singleton x).union (Set.finite_singleton y))).subset
  intro v h
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h.2)
  · exact Or.inr (Or.inl h.2)

/-- b+1 recovery labels, a labels for each potential target. -/
abbrev Letter (n m a b : ℕ) := Fin n × (Fin (b+1) ⊕ (Fin m × Fin a))
abbrev Word (n m a b k : ℕ) := Fin k → Letter n m a b

variable {n m a b k : ℕ}

def step (G : Graph) (A : Set ℕ) (e : Letter n m a b) : Set ℕ :=
  match e.2 with
  | .inl _ => {z | z ∈ A ∧ z ≠ e.1.val}
  | .inr p => {z | z ∈ A ∨ (e.1.val ∈ A ∧ G.Adj e.1.val p.1.val ∧ z = p.1.val)}

theorem step_mono (h : G ≤ H) {A B : Set ℕ} (hs : A ⊆ B) (e : Letter n m a b) :
    step G A e ⊆ step H B e := by
  rcases e with ⟨i, d | p⟩
  · exact fun _ hz => ⟨hs hz.1, hz.2⟩
  · intro z hz
    rcases hz with ha | ⟨hi, hadj, heq⟩
    · exact Or.inl (hs ha)
    · exact Or.inr ⟨hs hi, h hadj, heq⟩

theorem step_empty (G : Graph) (e : Letter n m a b) : step G ∅ e = ∅ := by
  rcases e with ⟨i, d | p⟩ <;> simp [step]

theorem outside_persists (G : Graph) (A : Set ℕ) (e : Letter n m a b)
    {z : ℕ} (hz : n ≤ z) (ha : z ∈ A) : z ∈ step G A e := by
  rcases e with ⟨i, d | p⟩
  · exact ⟨ha, ne_of_gt (lt_of_lt_of_le i.isLt hz)⟩
  · exact Or.inl ha

def run (G : Graph) (A : Set ℕ) : (k : ℕ) → Word n m a b k → Set ℕ
  | 0, _ => A
  | k+1, w => step G (run G A k (fun i => w i.castSucc)) (w (Fin.last k))

theorem run_mono (h : G ≤ H) {A B : Set ℕ} (hs : A ⊆ B)
    (w : Word n m a b k) : run G A k w ⊆ run H B k w := by
  induction k with
  | zero => exact hs
  | succ k ih => exact step_mono h (ih (fun i => w i.castSucc)) (w (Fin.last k))

def Esc (G : Graph) (w : Word n m a b k) : Prop :=
  ∃ z, n ≤ z ∧ z ∈ run G {0} k w

theorem esc_mono (h : G ≤ H) {w : Word n m a b k} (hw : Esc G w) : Esc H w := by
  obtain ⟨z,hz,hmem⟩ := hw
  exact ⟨z,hz,run_mono h (Set.Subset.refl _) w hmem⟩

theorem esc_prefix (G : Graph) (w : Word n m a b (k+1))
    (hw : Esc G (fun i : Fin k => w i.castSucc)) : Esc G w := by
  obtain ⟨z,hz,hmem⟩ := hw
  exact ⟨z,hz,outside_persists G _ (w (Fin.last k)) hz hmem⟩

noncomputable def count {α : Type} [Finite α] (P : α → Prop) : ℕ :=
  @Fintype.card {x // P x} (Fintype.ofFinite _)

theorem count_mono {α : Type} [Finite α] {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    count P ≤ count Q := by
  letI := Fintype.ofFinite {x // P x}
  letI := Fintype.ofFinite {x // Q x}
  exact Fintype.card_le_of_injective (fun z : {x // P x} => (⟨z.val, h z.val z.property⟩ : {x // Q x}))
    (fun _ _ he => Subtype.ext (congrArg (fun t : {x // Q x} => t.val) he))

/-- At least 1/c of the words reach a site outside the box. -/
def Fraction (G : Graph) (n m a b k c : ℕ) : Prop :=
  count (fun _ : Word n m a b k => True) ≤
    c * count (fun w : Word n m a b k => Esc G w)

theorem fraction_mono (h : G ≤ H) {c : ℕ} (p : Fraction G n m a b k c) :
    Fraction H n m a b k c :=
  le_trans p (Nat.mul_le_mul_left c
    (count_mono (fun (_ : Word n m a b k) hw => esc_mono h hw)))

end PS
