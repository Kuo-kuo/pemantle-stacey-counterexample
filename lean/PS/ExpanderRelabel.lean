import PS.ExpanderExist
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex

open Finset
open scoped Classical
noncomputable section
namespace PS.ExpanderRelabel

variable {M : ℕ}

def distance (G : SimpleGraph (Fin M)) (h : G.Connected) (a b : Fin M) : ℕ :=
  Nat.find (show ∃ k : ℕ, ∃ p : G.Walk a b, p.length = k from
    (h a b).elim fun p => ⟨p.length,p,rfl⟩)

theorem exists_shortest (G : SimpleGraph (Fin M)) (h : G.Connected) (a b : Fin M) :
    ∃ p : G.Walk a b, p.length = distance G h a b := by
  unfold distance
  exact Nat.find_spec (show ∃ k : ℕ, ∃ p : G.Walk a b, p.length = k from
    (h a b).elim fun p => ⟨p.length,p,rfl⟩)

theorem distance_le (G : SimpleGraph (Fin M)) (h : G.Connected)
    {a b : Fin M} (p : G.Walk a b) : distance G h a b ≤ p.length :=
  Nat.find_min' _ ⟨p,rfl⟩

theorem distance_self (G : SimpleGraph (Fin M)) (h : G.Connected) (a : Fin M) :
    distance G h a a = 0 :=
  Nat.eq_zero_of_le_zero (distance_le G h SimpleGraph.Walk.nil)

theorem lower_neighbor (G : SimpleGraph (Fin M)) (h : G.Connected) {a b : Fin M} (hne : a ≠ b) :
    ∃ c, G.Adj a c ∧ distance G h c b < distance G h a b := by
  obtain ⟨p,hp⟩ := exists_shortest G h a b
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ c _ hadj q =>
      refine ⟨c,hadj,?_⟩
      rw [← hp, SimpleGraph.Walk.length_cons]
      exact Nat.lt_succ_of_le (distance_le G h q)

def key (G : SimpleGraph (Fin M)) (h : G.Connected) (a v : Fin M) :
    Lex (ℕ × Fin M) := toLex (distance G h v a,v)

theorem key_injective (G : SimpleGraph (Fin M)) (h : G.Connected) (a : Fin M) :
    Function.Injective (key G h a) :=
  fun _ _ e => congrArg (fun x => (ofLex x).2) e

def keys (G : SimpleGraph (Fin M)) (h : G.Connected) (a : Fin M) :
    Finset (Lex (ℕ × Fin M)) :=
  univ.image (key G h a)

theorem card_keys (G : SimpleGraph (Fin M)) (h : G.Connected) (a : Fin M) :
    (keys G h a).card = M := by
  rw [keys, card_image_of_injective _ (key_injective G h a), card_univ, Fintype.card_fin]

def keyEquiv (G : SimpleGraph (Fin M)) (h : G.Connected) (a : Fin M) :
    Fin M ≃ ↥(keys G h a) :=
  Equiv.ofBijective (fun v => ⟨key G h a v, mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun _ _ e => key_injective _ _ _ (congrArg Subtype.val e),
      fun x => by
        obtain ⟨v,_,hv⟩ := mem_image.mp x.property
        exact ⟨v, Subtype.ext hv⟩⟩

def rank (G : SimpleGraph (Fin M)) (h : G.Connected) (a : Fin M) : Equiv.Perm (Fin M) :=
  (keyEquiv G h a).trans ((keys G h a).orderIsoOfFin (card_keys G h a)).toEquiv.symm

theorem rank_lt (G : SimpleGraph (Fin M)) (h : G.Connected) {a u v : Fin M}
    (huv : distance G h u a < distance G h v a) : rank G h a u < rank G h a v := by
  change ((keys G h a).orderIsoOfFin (card_keys G h a)).symm (keyEquiv G h a u) <
    ((keys G h a).orderIsoOfFin (card_keys G h a)).symm (keyEquiv G h a v)
  rw [OrderIso.lt_iff_lt]
  change key G h a u < key G h a v
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl huv)

theorem rank_root (G : SimpleGraph (Fin M)) (h : G.Connected) (a : Fin M) :
    (rank G h a a).val = 0 := by
  by_contra hz
  let z : Fin M := ⟨0, Nat.zero_lt_of_lt a.isLt⟩
  let v := (rank G h a).symm z
  have hv : rank G h a v = z := Equiv.apply_symm_apply _ _
  have hne : v ≠ a := fun ha => hz (congrArg Fin.val (ha ▸ hv))
  obtain ⟨w, _, hw⟩ := lower_neighbor G h hne
  have hlt := rank_lt G h hw
  rw [hv] at hlt
  exact (Nat.not_lt_zero _ hlt)

theorem rank_parent (G : SimpleGraph (Fin M)) (h : G.Connected) (a v : Fin M)
    (hv : 0 < (rank G h a v).val) :
    ∃ w, rank G h a w < rank G h a v ∧ G.Adj w v := by
  have hne : v ≠ a := by
    intro he
    rw [he, rank_root] at hv
    exact Nat.lt_irrefl 0 hv
  obtain ⟨w, hw, hlt⟩ := lower_neighbor G h hne
  exact ⟨w, rank_lt G h hlt, G.symm hw⟩

theorem cut_comap_card (G : SimpleGraph (Fin M)) (f : Equiv.Perm (Fin M))
    (S : Finset (Fin M)) :
    (PS.Jump.cut (G.comap f) S).card = (PS.Jump.cut G (S.map f.toEmbedding)).card := by
  let e := Equiv.prodCongr f f
  have he : (PS.Jump.cut (G.comap f) S).map e.toEmbedding =
      PS.Jump.cut G (S.map f.toEmbedding) := by
    ext a
    obtain ⟨a,rfl⟩ := e.surjective a
    rcases a with ⟨u,v⟩
    simp [PS.Jump.cut, mem_map_equiv, e]
  rw [← he, card_map]

theorem expansion_comap (G : SimpleGraph (Fin M)) (f : Equiv.Perm (Fin M))
    (d : ℝ) (h : PS.Jump.Expansion G d) :
    PS.Jump.Expansion (G.comap f) d := by
  intro S
  rw [cut_comap_card]
  simpa only [card_map] using h (S.map f.toEmbedding)

theorem degree_comap (G : SimpleGraph (Fin M)) (f : Equiv.Perm (Fin M))
    (u : Fin M) :
    (univ.filter ((G.comap f).Adj u)).card = (univ.filter (G.Adj (f u))).card := by
  have he : (univ.filter ((G.comap f).Adj u)).map f.toEmbedding =
      univ.filter (G.Adj (f u)) := by
    ext a
    obtain ⟨a,rfl⟩ := f.surjective a
    simp [mem_map_equiv]
  rw [← he, card_map]

/-- The expanders have an enumeration in which every nonzero vertex has
a neighbor at a strictly smaller index. -/
theorem exists_numbered_expander (M : ℕ)
    (hM : 4*PS.ExpanderExist.degreeParameter.choose 3 < M) :
    ∃ G : SimpleGraph (Fin M), G.Connected ∧
      PS.Jump.Expansion G (PS.ExpanderExist.degreeParameter : ℝ) ∧
      (∀ x, (univ.filter (G.Adj x)).card ≤ 2*PS.ExpanderExist.degreeParameter) ∧
      (∀ v : Fin M, 0 < v.val → ∃ w : Fin M, w < v ∧ G.Adj w v) := by
  obtain ⟨G,hconn,hex,hdeg⟩ := PS.ExpanderExist.exists_fin_expander M hM
  let a : Fin M := ⟨0,by omega⟩
  let f := (rank G hconn a).symm
  refine ⟨G.comap f, ?_, expansion_comap G f _ hex, ?_, ?_⟩
  · exact (SimpleGraph.Iso.comap f G).connected_iff.mpr hconn
  · intro u
    rw [degree_comap]
    exact hdeg (f u)
  · intro v hv
    have h : rank G hconn a (f v) = v := Equiv.apply_symm_apply _ _
    obtain ⟨w,hw,hadj⟩ := rank_parent G hconn a (f v) (by simpa only [h] using hv)
    refine ⟨rank G hconn a w, by simpa only [h] using hw, ?_⟩
    change G.Adj (f (rank G hconn a w)) (f v)
    simpa only [f, Equiv.symm_apply_apply] using hadj

end PS.ExpanderRelabel
