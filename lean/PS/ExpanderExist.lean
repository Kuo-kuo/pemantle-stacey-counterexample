import PS.Expander
import PS.ExpanderCount
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Complex.Exponential

/-! Finite counting of the bad expansion and repeated-pair events. -/
open Finset
open scoped Classical
noncomputable section
namespace PS.ExpanderExist

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Probability for the uniform distribution on a finite sample space. -/
def prob {Ω : Type} [Fintype Ω] (E : Finset Ω) : ℝ :=
  (E.card : ℝ) / (Fintype.card Ω : ℝ)

theorem prob_mono {Ω : Type} [Fintype Ω] {E F : Finset Ω} (h : E ⊆ F) :
    prob E ≤ prob F :=
  div_le_div_of_nonneg_right (by exact_mod_cast card_le_card h) (by positivity)

theorem prob_biUnion_le {Ω I : Type} [Fintype Ω] [DecidableEq Ω] {J : Finset I} (E : I → Finset Ω) :
    prob (J.biUnion E) ≤ ∑ i ∈ J, prob (E i) := by
  unfold prob
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_biUnion_le (s := J) (t := E))) (by positivity)

/-- A witness is a list of distinct positions of the permutation family. -/
def hits (J : Finset (Fin d × V)) (S : Finset V) : Finset (Fin d → Equiv.Perm V) :=
  univ.filter (fun p => ∀ a ∈ J, p a.1 a.2 ∈ S)

def sources (J : Finset (Fin d × V)) (i : Fin d) : Finset V :=
  univ.filter (fun x => (i, x) ∈ J)

theorem sources_sum_card (J : Finset (Fin d × V)) :
    ∑ i, (sources J i).card = J.card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro i _
  let f : V ↪ (Fin d × V) :=
    ⟨fun x => (i,x), fun _ _ h => congrArg Prod.snd h⟩
  have e : (sources J i).map f = J.filter (fun a => a.1 = i) := by
    ext a
    rcases a with ⟨j, x⟩
    simp only [mem_map, mem_filter, mem_univ, true_and, sources,
      f, Function.Embedding.coeFn_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨y, hy, rfl, rfl⟩
      exact ⟨hy, rfl⟩
    · rintro ⟨hx, rfl⟩
      exact ⟨x, hx, rfl, rfl⟩
  rw [← e, card_map]

theorem prob_hits_le (J : Finset (Fin d × V)) (S : Finset V)
    (hM : 0 < Fintype.card V) :
    prob (hits J S) ≤ ((S.card : ℝ) / (Fintype.card V : ℝ)) ^ J.card := by
  have h := PS.ExpanderCount.normalized_familyHits_le (sources J) S hM
  rw [sources_sum_card] at h
  have hcard : Fintype.card {p : Fin d → Equiv.Perm V //
      ∀ i, ∀ a : sources J i, p i a ∈ S} = (hits J S).card := by
    apply Fintype.card_of_subtype
    intro p
    simp only [hits, sources, mem_filter, mem_univ, true_and, Subtype.forall]
    constructor
    · intro hp i x hx
      exact hp _ hx
    · intro hp a ha
      exact hp a.1 a.2 ha
  rw [hcard] at h
  exact h

/-- Pairs with source in S, regardless of the target. -/
def slots (S : Finset V) : Finset (Fin d × V) :=
  univ ×ˢ S

omit [Fintype V] [DecidableEq V] in
theorem card_slots (S : Finset V) : (slots (d := d) S).card = d * S.card := by
  simp [slots, card_product]

/-- A failed outward-cut inequality forces a prescribed number of distinct
positions to have their images remain inside S. -/
theorem exists_witness_of_small_cut (p : Fin d → Equiv.Perm V) (S : Finset V)
    (h : 20 * (PS.Expander.outgoing p S).card < d * S.card) :
    ∃ J ∈ (slots (d := d) S).powersetCard (d*S.card - d*S.card/20), p ∈ hits J S := by
  let I := (slots (d := d) S).filter (fun a => p a.1 a.2 ∈ S)
  have hcompl : (slots (d := d) S).filter (fun a => p a.1 a.2 ∉ S) =
      PS.Expander.outgoing p S := by
    ext
    simp [slots, PS.Expander.outgoing]
  have hc := filter_card_add_filter_neg_card_eq_card
    (s := slots (d := d) S) (fun a => p a.1 a.2 ∈ S)
  change I.card + _ = _ at hc
  rw [hcompl, card_slots] at hc
  have hsize : d*S.card - d*S.card/20 ≤ I.card := by omega
  obtain ⟨J, hJ, hcard⟩ := exists_subset_card_eq hsize
  refine ⟨J, mem_powersetCard.mpr ⟨hJ.trans (filter_subset _ _), hcard⟩, ?_⟩
  exact mem_filter.mpr ⟨mem_univ _, fun a ha => (mem_filter.mp (hJ ha)).2⟩

set_option maxHeartbeats 1000000 in
/-- Uniform failure bound for a single subset prior to union over sizes. -/
theorem prob_small_cut_le (S : Finset V) (hM : 0 < Fintype.card V) :
    prob (univ.filter (fun p : Fin d → Equiv.Perm V =>
      20 * (PS.Expander.outgoing p S).card < d * S.card)) ≤
      ((d*S.card).choose (d*S.card/20) : ℝ) *
        ((S.card : ℝ) / (Fintype.card V : ℝ)) ^ (d*S.card - d*S.card/20) := by
  let W := (slots (d := d) S).powersetCard (d*S.card - d*S.card/20)
  calc
    _ ≤ prob (W.biUnion (fun J => hits J S)) := by
      apply prob_mono
      intro p hp
      obtain ⟨J, hJ, hit⟩ := exists_witness_of_small_cut p S (mem_filter.mp hp).2
      exact mem_biUnion.mpr ⟨J, hJ, hit⟩
    _ ≤ ∑ J ∈ W, prob (hits J S) := prob_biUnion_le (J := W) (fun J => hits J S)
    _ ≤ ∑ _J ∈ W, ((S.card : ℝ) / (Fintype.card V : ℝ)) ^
        (d*S.card - d*S.card/20) := by
      apply sum_le_sum
      intro J hJ
      simpa [(mem_powersetCard.mp hJ).2] using prob_hits_le J S hM
    _ = _ := by
      have hcard : W.card = (d*S.card).choose (d*S.card/20) := by
        dsimp [W]
        rw [card_powersetCard, card_slots, Nat.choose_symm (by omega)]
      simp [sum_const, hcard, nsmul_eq_mul]

theorem binomial_term_le (x : ℝ) (hx : 0 ≤ x) (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℝ) * x^k ≤ (1+x)^n := by
  rw [add_comm (1 : ℝ) x, add_pow]
  simpa [mul_comm] using
    (single_le_sum (f := fun m => x^m * (1 : ℝ)^(n-m) * (n.choose m : ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk)))

theorem small_binomial_le (N r : ℕ) (hr : 20*r ≤ N) :
    (N.choose r : ℝ) ≤ (3/2 : ℝ)^N := by
  have h := binomial_term_le (1/4) (by norm_num) N r (by omega)
  have hf : (N.choose r : ℝ) ≤ (5/4 : ℝ)^N * (4 : ℝ)^r := by
    have e : (1 + 1/4 : ℝ) = 5/4 := by norm_num
    rw [e] at h
    calc
      _ = ((N.choose r : ℝ) * (1/4 : ℝ)^r) * 4^r := by
        rw [mul_assoc, ← mul_pow]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  have hg : (4 : ℝ)^r ≤ (6/5 : ℝ)^N := calc
    _ ≤ ((6/5 : ℝ)^20)^r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (6/5 : ℝ)^(20*r) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hr
  exact hf.trans (by rw [← show (5/4 : ℝ)*(6/5) = 3/2 by norm_num, mul_pow]
                     exact mul_le_mul_of_nonneg_left hg (by positivity))

theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h := Real.exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
  have he : (1 : ℝ) = 1/2 + 1/2 := by norm_num
  have h' : Real.exp (1/2) ≤ 2 := by norm_num at h ⊢; exact h
  rw [he, Real.exp_add]
  nlinarith [Real.exp_pos (1/2)]

theorem size_binomial_le (M s : ℕ) (hs : s ≤ M) (hM : 0 < M) :
    (M.choose s : ℝ) * ((s : ℝ)/M)^s ≤ 4^s := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  calc
    _ ≤ (1 + (s : ℝ)/M)^M := binomial_term_le _ (by positivity) M s hs
    _ ≤ Real.exp ((s : ℝ)/M)^M :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((s : ℝ)/M)]) _
    _ = Real.exp (s : ℝ) := by
      rw [← Real.exp_nat_mul, mul_comm, div_mul_cancel₀ _ hm.ne']
    _ = Real.exp 1 ^ s := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le exp_one_le_four _

theorem weighted_binomial_bound (d M s : ℕ) (hd : 100 ≤ d) (hs : 0 < s)
    (hsm : 2*s ≤ M) :
    (M.choose s : ℝ) * ((d*s).choose (d*s/20) : ℝ) *
      ((s : ℝ)/M)^(d*s - d*s/20) ≤ (1/8 : ℝ)^s := by
  let N := d*s
  let r := N/20
  let x : ℝ := s/M
  have hM : 0 < M := by omega
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hhalf : x ≤ 1/2 := by
    apply (div_le_iff₀ (show (0 : ℝ) < M by exact_mod_cast hM)).mpr
    have hh : (2 : ℝ)*s ≤ M := by exact_mod_cast hsm
    linarith
  have hN : 100*s ≤ N := Nat.mul_le_mul_right _ hd
  have hr : 20*r ≤ N := Nat.mul_div_le N 20
  have hrs : 10*(r+s) ≤ N := by omega
  have hsub : N-r-s+s = N-r := by omega
  have hfac : N-r-s + (r+s) = N := by omega
  have hchoose := size_binomial_le M s (by omega) hM
  have hsmall := small_binomial_le N r hr
  have hstep : (3/2 : ℝ)^N * x^(N-r-s) ≤ (15/16 : ℝ)^N := calc
    _ ≤ (3/2 : ℝ)^N * (1/2 : ℝ)^(N-r-s) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hhalf _) (by positivity)
    _ = (3/4 : ℝ)^N * (2 : ℝ)^(r+s) := by
      have hpow : (1/2 : ℝ)^(r+s)*(2 : ℝ)^(r+s) = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        _ = (3/2 : ℝ)^N * ((1/2 : ℝ)^(N-r-s) * (1/2 : ℝ)^(r+s)) *
            (2 : ℝ)^(r+s) := by
          rw [mul_assoc ((3/2 : ℝ)^N), mul_assoc, hpow, mul_one]
        _ = _ := by
          rw [← pow_add, hfac, ← mul_pow]
          norm_num
    _ ≤ _ := by
      rw [show (15/16 : ℝ) = (3/4)*(5/4) by norm_num, mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ((5/4 : ℝ)^10)^(r+s) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = _ := (pow_mul _ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hrs
  change (M.choose s : ℝ)* (N.choose r : ℝ)* x^(N-r) ≤ _
  rw [← hsub, pow_add]
  calc
    _ = ((M.choose s : ℝ)*x^s) * ((N.choose r : ℝ)*x^(N-r-s)) := by ring
    _ ≤ (4 : ℝ)^s * ((3/2 : ℝ)^N * x^(N-r-s)) := by
      apply mul_le_mul hchoose (mul_le_mul_of_nonneg_right hsmall (by positivity)) <;> positivity
    _ ≤ (4 : ℝ)^s * (15/16 : ℝ)^N := mul_le_mul_of_nonneg_left hstep (by positivity)
    _ ≤ (4 : ℝ)^s * (15/16 : ℝ)^(100*s) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hN)
        (by positivity)
    _ = ((4 : ℝ) * (15/16 : ℝ)^100)^s := by rw [pow_mul, mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) _

def smallCut (S : Finset V) : Finset (Fin d → Equiv.Perm V) :=
  univ.filter (fun p => 20 * (PS.Expander.outgoing p S).card < d * S.card)

def badCutSize (s : ℕ) : Finset (Fin d → Equiv.Perm V) :=
  if 2*s ≤ Fintype.card V then
    ((univ : Finset V).powersetCard s).biUnion (smallCut (d := d))
  else ∅

set_option maxHeartbeats 1000000 in
theorem prob_badCutSize_le (hd : 100 ≤ d) (s : ℕ) (hs : 0 < s) :
    prob (badCutSize (V := V) (d := d) s) ≤ (1/8 : ℝ)^s := by
  by_cases h : 2*s ≤ Fintype.card V
  · rw [badCutSize, if_pos h]
    let B := (univ : Finset V).powersetCard s
    have hM : 0 < Fintype.card V := by omega
    let z : ℝ := ((d*s).choose (d*s/20) : ℝ) *
      ((s : ℝ) / (Fintype.card V : ℝ)) ^ (d*s - d*s/20)
    calc
      _ ≤ ∑ S ∈ B, prob (smallCut (d := d) S) :=
        prob_biUnion_le (J := B) (smallCut (d := d))
      _ ≤ ∑ _S ∈ B, z := by
        apply sum_le_sum
        intro S hS
        have hc := (mem_powersetCard.mp hS).2
        simpa only [smallCut, z, hc] using
          (prob_small_cut_le (d := d) S hM)
      _ = ((Fintype.card V).choose s : ℝ) * z := by
        simp [B, sum_const, nsmul_eq_mul, card_powersetCard]
      _ ≤ _ := by
        rw [show ((Fintype.card V).choose s : ℝ) * z =
          ((Fintype.card V).choose s : ℝ) * ((d*s).choose (d*s/20) : ℝ) *
            ((s : ℝ) / (Fintype.card V : ℝ)) ^ (d*s - d*s/20) by dsimp [z]; ring]
        exact weighted_binomial_bound d _ s hd hs h
  · rw [badCutSize, if_neg h]
    simp [prob]

def badCuts (V : Type) [Fintype V] [DecidableEq V] (d : ℕ) :
    Finset (Fin d → Equiv.Perm V) :=
  (range (Fintype.card V)).biUnion (fun k => badCutSize (k+1))

theorem geom_bound (n : ℕ) : ∑ k ∈ range n, (1/8 : ℝ)^(k+1) ≤ 1/7 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [sum_range_succ', show (1/8 : ℝ)^(0+1) = 1/8 by norm_num]
      simp_rw [show ∀ k : ℕ, (1/8 : ℝ)^(k+1+1) = (1/8 : ℝ)^(k+1)* (1/8) by
        intro k; rw [pow_succ]]
      rw [← sum_mul]
      linarith

theorem prob_badCuts_le (hd : 100 ≤ d) :
    prob (badCuts V d) ≤ 1/7 := by
  apply (prob_biUnion_le (J := range (Fintype.card V))
    (fun k => badCutSize (V := V) (d := d) (k+1))).trans
  exact (sum_le_sum fun k _ => prob_badCutSize_le (V := V) hd (k+1) (by omega)).trans
    (geom_bound _)

/-- Outward expansion holds outside the bad-cut event. -/
theorem good_cuts (p : Fin d → Equiv.Perm V) (hp : p ∉ badCuts V d) :
    ∀ S : Finset V, 2*S.card ≤ Fintype.card V →
      d*S.card ≤ 20 * (PS.Expander.outgoing p S).card := by
  intro S hS
  by_contra h
  have hs : 0 < S.card := by
    by_contra hn
    have hs0 : S.card = 0 := by omega
    exact h (by simp [hs0])
  have hl : S.card-1 < Fintype.card V := by omega
  apply hp
  refine mem_biUnion.mpr ⟨S.card-1, mem_range.mpr hl, ?_⟩
  rw [show S.card-1+1 = S.card by omega, badCutSize, if_pos hS]
  exact mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩,
    mem_filter.mpr ⟨mem_univ _, by omega⟩⟩

def triplePositions (I : Finset (Fin d)) (x : V) : Finset (Fin d × V) :=
  I ×ˢ ({x} : Finset V)

def badPair (x y : V) : Finset (Fin d → Equiv.Perm V) :=
  ((univ : Finset (Fin d)).powersetCard 3).biUnion
    (fun I => hits (triplePositions I x) {y})

theorem prob_badPair_le (x y : V) (hM : 0 < Fintype.card V) :
    prob (badPair (d := d) x y) ≤ (d.choose 3 : ℝ)*(1 / (Fintype.card V : ℝ))^3 := by
  let B := (univ : Finset (Fin d)).powersetCard 3
  calc
    _ ≤ ∑ I ∈ B, prob (hits (triplePositions I x) {y}) := prob_biUnion_le (J := B) _
    _ ≤ ∑ _I ∈ B, (1 / (Fintype.card V : ℝ))^3 := by
      refine sum_le_sum fun I hI => ?_
      have hc := (mem_powersetCard.mp hI).2
      simpa [triplePositions, card_product, hc] using
        (prob_hits_le (triplePositions I x) {y} hM)
    _ = _ := by simp [B, sum_const, nsmul_eq_mul, card_powersetCard]

def badPairs (V : Type) [Fintype V] [DecidableEq V] (d : ℕ) :
    Finset (Fin d → Equiv.Perm V) :=
  (univ : Finset (V × V)).biUnion (fun a => badPair a.1 a.2)

theorem prob_badPairs_le (hM : 0 < Fintype.card V) :
    prob (badPairs V d) ≤ (d.choose 3 : ℝ) / (Fintype.card V : ℝ) := by
  have hm : (0 : ℝ) < Fintype.card V := by exact_mod_cast hM
  calc
    _ ≤ ∑ a ∈ (univ : Finset (V × V)), prob (badPair (d := d) a.1 a.2) :=
      prob_biUnion_le (J := univ) _
    _ ≤ ∑ _a ∈ (univ : Finset (V × V)),
        (d.choose 3 : ℝ)*(1 / (Fintype.card V : ℝ))^3 :=
      sum_le_sum fun a _ => prob_badPair_le a.1 a.2 hM
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_prod, Nat.cast_mul, nsmul_eq_mul]
      field_simp
      ring

theorem good_pairs (p : Fin d → Equiv.Perm V) (hp : p ∉ badPairs V d) :
    PS.Expander.MultiplicityTwo p := by
  intro x y
  by_contra h
  obtain ⟨I, hI, hc⟩ := exists_subset_card_eq (s := univ.filter (fun i => p i x = y))
    (n := 3) (by omega)
  apply hp
  refine mem_biUnion.mpr ⟨(x,y), mem_univ _, ?_⟩
  refine mem_biUnion.mpr ⟨I, mem_powersetCard.mpr ⟨subset_univ _, hc⟩, ?_⟩
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  intro a ha
  obtain ⟨hi, hx⟩ := mem_product.mp ha
  have hx' : a.2 = x := mem_singleton.mp hx
  simpa [hx'] using (mem_filter.mp (hI hi)).2

theorem prob_union_le {Ω : Type} [Fintype Ω] [DecidableEq Ω] (A B : Finset Ω) :
    prob (A ∪ B) ≤ prob A + prob B := by
  rw [prob, prob, prob, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le A B) (by positivity)

set_option maxHeartbeats 1000000 in
theorem exists_expander [Nonempty V] (hd : 100 ≤ d)
    (hs : 4*d.choose 3 < Fintype.card V) :
    ∃ G : SimpleGraph V, G.Connected ∧ PS.Jump.Expansion G (d : ℝ) ∧
      ∀ x, (univ.filter (G.Adj x)).card ≤ 2*d := by
  let A := badCuts V d
  let B := badPairs V d
  have hM : 0 < Fintype.card V := by omega
  have hq : (d.choose 3 : ℝ) / (Fintype.card V : ℝ) < 1/4 := by
    apply (div_lt_iff₀ (show (0 : ℝ) < Fintype.card V by exact_mod_cast hM)).mpr
    have hh : (4 : ℝ) * (d.choose 3 : ℝ) < Fintype.card V := by exact_mod_cast hs
    linarith
  have hbad : prob (A ∪ B) < 1 := by
    have h1 : prob A ≤ 1/7 := prob_badCuts_le hd
    have h2 : prob B < 1/4 := (prob_badPairs_le (d := d) hM).trans_lt hq
    linarith [prob_union_le A B]
  have hout : ∃ p, p ∉ A ∪ B := by
    by_contra hn
    push_neg at hn
    have he : A ∪ B = univ := eq_univ_of_forall hn
    rw [he, prob, card_univ, div_self] at hbad
    · linarith
    · haveI : Nonempty (Fin d → Equiv.Perm V) := ⟨fun _ => Equiv.refl _⟩
      exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos (α := Fin d → Equiv.Perm V)))
  obtain ⟨p, hp⟩ := hout
  have hpA : p ∉ A := fun h => hp (mem_union_left _ h)
  have hpB : p ∉ B := fun h => hp (mem_union_right _ h)
  have he := PS.Expander.expansion_of_outgoing p (good_pairs p hpB) (good_cuts p hpA)
  exact ⟨_, PS.Expander.connected_of_expansion _ _ (by exact_mod_cast (show 0 < d by omega)) he,
    he, PS.Expander.degree_bound p⟩

/-- Degree parameter in the one-arm construction. -/
def degreeParameter : ℕ := ⌈Real.exp 1000⌉₊

theorem degreeParameter_ge_exp : Real.exp 1000 ≤ (degreeParameter : ℝ) :=
  Nat.le_ceil _

theorem degreeParameter_ge_hundred : 100 ≤ degreeParameter := by
  have h : (100 : ℝ) ≤ degreeParameter := by
    linarith [Real.add_one_le_exp 1000, degreeParameter_ge_exp]
  exact_mod_cast h

/-- The same fixed degree bound works at every sufficiently large size. -/
theorem exists_fin_expander (M : ℕ) (hM : 4*degreeParameter.choose 3 < M) :
    ∃ G : SimpleGraph (Fin M), G.Connected ∧
      PS.Jump.Expansion G (degreeParameter : ℝ) ∧
      ∀ x, (univ.filter (G.Adj x)).card ≤ 2*degreeParameter := by
  haveI : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  exact exists_expander degreeParameter_ge_hundred (by simpa using hM)

end PS.ExpanderExist
