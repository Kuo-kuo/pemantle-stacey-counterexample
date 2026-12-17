import PS.Barrier
import Mathlib.Probability.Distributions.Poisson

/-! Exact uniformization of the finite-word escape test. All mark labels,
including null actions, contribute to the clock. -/
open Finset ProbabilityTheory
open scoped NNReal Classical
noncomputable section
namespace PS.Clock
open PS.Barrier
variable {n m a b c k : ℕ} {G : Graph}

def ratio (G : Graph) (n m a b k : ℕ) : ℝ :=
  (∑ w : Word n m a b k, bit (Esc G w)) / Fintype.card (Word n m a b k)

theorem words_pos (hn : 0 < n) (m a b k : ℕ) :
    0 < (Fintype.card (Word n m a b k) : ℝ) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact_mod_cast Fintype.card_pos

theorem ratio_bounds (hn : 0 < n) (G : Graph) (m a b k : ℕ) :
    0 ≤ ratio G n m a b k ∧ ratio G n m a b k ≤ 1 := by
  unfold ratio
  refine ⟨div_nonneg (sum_nonneg fun w _ => ?_) (Nat.cast_nonneg _), ?_⟩
  · unfold bit; split <;> simp
  · rw [div_le_iff₀ (words_pos hn _ _ _ _), one_mul]
    have h : (∑ w : Word n m a b k, bit (Esc G w)) ≤ ∑ _ : Word n m a b k, (1:ℝ) :=
      sum_le_sum fun w _ => by unfold bit; split <;> simp
    simpa using h

theorem ratio_fraction (hn : 0 < n) :
    Fraction G n m a b k c ↔ 1 ≤ (c:ℝ) * ratio G n m a b k := by
  have ht := sum_bit (fun _ : Word n m a b k => True)
  simp only [bit, if_true, sum_const, card_univ, nsmul_eq_mul, mul_one] at ht
  rw [ratio, ← mul_div_assoc, le_div_iff₀ (words_pos hn _ _ _ _), one_mul, ht, sum_bit]
  unfold Fraction
  norm_cast

theorem ratio_mono (hn : 0 < n) (G : Graph) (m a b : ℕ) :
    Monotone (ratio G n m a b) := by
  apply monotone_nat_of_le_succ
  intro k
  have hcard := (Fintype.card_congr
    (Fin.snocEquiv (fun _ : Fin (k+1) => Letter n m a b))).symm
  rw [Fintype.card_prod, Nat.mul_comm] at hcard
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpos : 0 < (Fintype.card (Letter n m a b) : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold ratio
  rw [sum_words, hcard, Nat.cast_mul, mul_comm (Fintype.card (Word n m a b k) : ℝ),
    ← mul_div_mul_left _ _ hpos.ne', div_le_div_iff_of_pos_right (mul_pos hpos (words_pos hn _ _ _ _)),
    mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun e _ => ?_
  by_cases h : Esc G w
  · have he : Esc G (Fin.snoc w e : Word n m a b (k+1)) := by
      apply esc_prefix
      simpa only [Fin.snoc_castSucc] using h
    simp [bit,h,he]
  · rw [bit, if_neg h]
    unfold bit
    split <;> simp

def total (n m a b : ℕ) : ℝ≥0 :=
  (Fintype.card (Letter n m a b) : ℝ≥0) / ((b:ℝ≥0)+1)

theorem total_formula (n m a b : ℕ) :
    total n m a b = (n:ℝ≥0) * (1 + (m:ℝ≥0)*((a:ℝ≥0)/(b+1))) := by
  simp only [total, Letter, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum,
    Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  rw [mul_div_assoc, add_div, div_self (by positivity), mul_div_assoc]

theorem total_pos (hn : 0 < n) (m a b : ℕ) : 0 < total n m a b := by
  rw [total_formula]
  positivity

theorem pmf_step (u : ℝ≥0) (j : ℕ) :
    ((j:ℝ)+1) * poissonPMFReal u (j+1) = (u:ℝ) * poissonPMFReal u j := by
  simp only [poissonPMFReal, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
  ring

theorem left_tail (u : ℝ≥0) (k : ℕ) (hu : 2*(k:ℝ) ≤ (u:ℝ)) :
    ∑ j ∈ range k, poissonPMFReal u j ≤ poissonPMFReal u k := by
  induction k with
  | zero => simpa using (poissonPMFReal_nonneg (r := u) (n := 0))
  | succ j ih =>
    rw [Nat.cast_succ] at hu
    specialize ih (by linarith)
    rw [sum_range_succ]
    have hs := mul_le_mul_of_nonneg_right hu (poissonPMFReal_nonneg (r:=u) (n:=j))
    rw [← pmf_step] at hs
    apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)+1 by positivity)
    refine (mul_le_mul_of_nonneg_left (add_le_add ih (le_refl (poissonPMFReal u j))) (show 0 ≤ (j:ℝ)+1 by positivity)).trans ?_
    linarith

theorem right_tail (u : ℝ≥0) (k : ℕ) (hu : 2*(k:ℝ) ≤ (u:ℝ)) :
    1/2 ≤ ∑' j : ℕ, poissonPMFReal u (j+k) := by
  have h := poissonPMFRealSum u
  have h1 := h.summable.sum_le_tsum (range (k+1)) (fun _ _ => poissonPMFReal_nonneg)
  rw [sum_range_succ,h.tsum_eq] at h1
  have h2 := h.summable.sum_add_tsum_nat_add k
  rw [h.tsum_eq] at h2
  linarith [left_tail u k hu]

def mix (u : ℝ≥0) (f : ℕ → ℝ) := ∑' j, poissonPMFReal u j * f j

theorem mix_summable (u : ℝ≥0) {f : ℕ → ℝ} (hb : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    Summable (fun j => poissonPMFReal u j * f j) :=
  .of_nonneg_of_le (fun j => mul_nonneg poissonPMFReal_nonneg (hb j).1)
    (fun j => mul_le_of_le_one_right poissonPMFReal_nonneg (hb j).2)
    (poissonPMFRealSum u).summable

theorem mix_le (u : ℝ≥0) {f : ℕ → ℝ} (hb : ∀ j, 0 ≤ f j ∧ f j ≤ 1)
    {v : ℝ} (hv : ∀ j, f j ≤ v) : mix u f ≤ v := by
  have h := poissonPMFRealSum u
  have hh := (mix_summable u hb).tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_left (hv j) poissonPMFReal_nonneg) (h.summable.mul_right v)
  rw [tsum_mul_right, h.tsum_eq,one_mul] at hh
  exact hh

theorem mix_ge (u : ℝ≥0) {f : ℕ → ℝ} (hb : ∀ j, 0 ≤ f j ∧ f j ≤ 1)
    (hm : Monotone f) (k : ℕ) (hu : 2*(k:ℝ) ≤ (u:ℝ)) : 1/2 * f k ≤ mix u f := by
  have hs := mix_summable u hb
  have h := (summable_nat_add_iff k).mpr (poissonPMFRealSum u).summable
  have h1 := (h.mul_right (f k)).tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_left (hm (Nat.le_add_left k i)) poissonPMFReal_nonneg)
    ((summable_nat_add_iff k).mpr hs)
  rw [tsum_mul_right] at h1
  unfold mix
  rw [← hs.sum_add_tsum_nat_add k]
  exact (mul_le_mul_of_nonneg_right (right_tail u k hu) (hb k).1).trans
    (h1.trans (le_add_of_nonneg_left (sum_nonneg fun i _ =>
      mul_nonneg poissonPMFReal_nonneg (hb i).1)))

def escapeTime (G : Graph) (n m a b : ℕ) (t : ℝ≥0) :=
  mix (total n m a b * t) (ratio G n m a b)

def clockRates (G : Graph) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    ∃ m₀ : ℕ, n ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∃ (a b : ℕ) (t : ℝ≥0), (a : ℝ) / ((b : ℝ) + 1) ≤ r ∧
        1 ≤ (c:ℝ) * escapeTime G n m a b t}

theorem word_to_time (hn : 0 < n) (h : Fraction G n m a b k c) :
    ∃ t : ℝ≥0, 1 ≤ ((2*c:ℕ):ℝ) * escapeTime G n m a b t := by
  refine ⟨(2*k)/total n m a b,?_⟩
  unfold escapeTime
  rw [mul_div_cancel₀ _ (total_pos hn m a b).ne', Nat.cast_mul, Nat.cast_ofNat]
  have h1 := mix_ge (2*k) (ratio_bounds hn G m a b) (ratio_mono hn G m a b) k (by simp)
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) c)
  linarith [(ratio_fraction hn).mp h]

theorem time_to_word (hn : 0 < n) (hc : 0 < c) {t : ℝ≥0}
    (h : 1 ≤ (c:ℝ) * escapeTime G n m a b t) : ∃ k, Fraction G n m a b k (2*c) := by
  by_contra! hneg
  have hc' : 0 < (2:ℝ) * c := by positivity
  have hup (k : ℕ) : ratio G n m a b k ≤ 1 / (2 * (c:ℝ)) := by
    rw [le_div_iff₀ hc', mul_comm]
    have hh := lt_of_not_ge (mt (ratio_fraction hn).mpr (hneg k))
    rw [Nat.cast_mul, Nat.cast_ofNat] at hh
    exact hh.le
  have hle := mix_le (total n m a b * t) (ratio_bounds hn G m a b) hup
  rw [le_div_iff₀ hc'] at hle
  unfold escapeTime at h
  linarith

theorem clock_eq (G : Graph) : clockRates G = rates G := by
  ext r
  constructor
  · rintro ⟨h,c,hc,H⟩
    refine ⟨h,2*c,by omega,?_⟩
    intro n hn
    obtain ⟨m₀,hm,Hm⟩ := H n hn
    refine ⟨m₀,hm,?_⟩
    intro m hmo
    obtain ⟨a,b,t,hq,ht⟩ := Hm m hmo
    obtain ⟨k,hk⟩ := time_to_word hn hc ht
    exact ⟨a,b,k,hq,hk⟩
  · rintro ⟨h,c,hc,H⟩
    refine ⟨h,2*c,by omega,?_⟩
    intro n hn
    obtain ⟨m₀,hm,Hm⟩ := H n hn
    refine ⟨m₀,hm,?_⟩
    intro m hmo
    obtain ⟨a,b,k,hq,hk⟩ := Hm m hmo
    obtain ⟨t,ht⟩ := word_to_time hn hk
    exact ⟨a,b,t,hq,ht⟩

theorem lower_eq (G : Graph) : lowerBounds (clockRates G) = critical G := by
  rw [clock_eq]; rfl

theorem mean_identity (u : ℝ≥0) :
    HasSum (fun n : ℕ => poissonPMFReal u n * (n:ℝ)) (u:ℝ) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [sum_range_one,Nat.cast_zero,mul_zero,sub_zero,Nat.cast_succ]
  have hs := (poissonPMFRealSum u).mul_left (u:ℝ)
  rw [mul_one] at hs
  simpa only [mul_comm (poissonPMFReal u (_+1)) _, pmf_step] using hs

theorem mix_linear (u : ℝ≥0) {f : ℕ → ℝ} (hb : ∀ j, 0 ≤ f j ∧ f j ≤ 1)
    {v : ℝ} (h : ∀ j, f j ≤ (j:ℝ) * v) :
    mix u f ≤ (u:ℝ) * v := by
  have hs := (mean_identity u).mul_right v
  rw [← hs.tsum_eq]
  apply (mix_summable u hb).tsum_le_tsum _ hs.summable
  intro j
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h j) poissonPMFReal_nonneg

theorem mix_delay (u : ℝ≥0) {f : ℕ → ℝ} (hb : ∀ j, 0 ≤ f j ∧ f j ≤ 1)
    {v : ℝ} (hv : 0 ≤ v) (h : ∀ j : ℕ, ((j:ℝ)+1) * f j ≤ v) :
    (u:ℝ) * mix u f ≤ v := by
  have hs := poissonPMFRealSum u
  have hs1 := (summable_nat_add_iff 1).mpr hs.summable
  have htail : ∑' n, poissonPMFReal u (n+1) ≤ 1 := by
    have hsum := hs.summable.sum_add_tsum_nat_add 1
    rw [hs.tsum_eq, sum_range_one] at hsum
    linarith [poissonPMFReal_nonneg (r:=u) (n:=0)]
  unfold mix
  rw [← tsum_mul_left]
  refine le_trans (b := ∑' n, poissonPMFReal u (n+1) * v) ?_ ?_
  · apply ((mix_summable u hb).mul_left (u:ℝ)).tsum_le_tsum _ (hs1.mul_right v)
    intro n
    rw [← mul_assoc, ← pmf_step, mul_comm ((n:ℝ)+1), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h n) poissonPMFReal_nonneg
  · rw [tsum_mul_right]
    exact mul_le_of_le_one_left hv htail

end PS.Clock
