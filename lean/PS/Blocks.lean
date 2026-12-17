import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Discrete independent blocks. A mark r covers the next r boundaries.
The law is finitely supported because the horizon can be fixed before truncating. -/
namespace PS.Blocks
open Finset
open scoped Classical
noncomputable section

abbrev Samples := ℕ → ℕ
def put (r : ℕ) (z : Samples) : Samples
  | 0 => r
  | i+1 => z i

def dry (z : Samples) (n : ℕ) : Prop := ∀ i < n, z i < n-i
def busy (z : Samples) (m : ℕ) : Prop := ∀ k, 0 < k → k ≤ m → ¬ dry z k
def cut (z : Samples) (j N : ℕ) : Prop :=
  dry z j ∧ busy (fun i => z (j+i)) (N-j)

theorem dry_put (r j : ℕ) (z : Samples) :
    dry (put r z) (j+1) ↔ r < j+1 ∧ dry z j := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.zero_lt_succ _), ?_⟩
    intro i hi
    simpa only [put,Nat.succ_sub_succ_eq_sub] using h (i+1) (Nat.succ_lt_succ hi)
  · rintro ⟨hr,h⟩ (_ | i) hi
    · exact hr
    · simpa only [put,Nat.succ_sub_succ_eq_sub] using h i (Nat.lt_of_succ_lt_succ hi)

theorem cut_put (r j N : ℕ) (z : Samples) :
    cut (put r z) (j+1) (N+1) ↔ r < j+1 ∧ cut z j N := by
  simp only [cut, dry_put, Nat.succ_sub_succ_eq_sub, Nat.succ_add, put, and_assoc]

theorem incompatible {j k N : ℕ} {z : Samples} (hjk : j < k) (hk : k ≤ N)
    (hj : cut z j N) (h : cut z k N) : False := by
  apply hj.2 (k-j) (by omega) (by omega)
  intro i hi
  change z (j+i) < k-j-i
  rw [Nat.sub_sub]
  exact h.1 (j+i) (by omega)

def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases h : p <;> simp [ind, h]

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  by_cases h : p <;> simp [ind,h]

theorem cut_bound (N : ℕ) (z : Samples) :
    (∑ j ∈ range (N+1), ind (cut z j N)) ≤ 1 := by
  by_cases h : ∃ j ∈ range (N+1), cut z j N
  · obtain ⟨j,hj,hcut⟩ := h
    rw [sum_eq_single_of_mem j hj]
    · simp [ind,hcut]
    intro i hi hne
    have hnot : ¬ cut z i N := by
      intro hc
      have hij := mem_range.mp hi
      have hjn := mem_range.mp hj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact incompatible hlt (by omega) hc hcut
      · exact incompatible hgt (by omega) hcut hc
    simp [ind,hnot]
  · apply le_trans (b := (0 : ℝ)) _ zero_le_one
    apply le_of_eq
    apply sum_eq_zero
    intro j hj
    have hn : ¬cut z j N := fun hc => h ⟨j,hj,hc⟩
    simp [ind,hn]

variable (d : ℕ) (p : ℕ → ℝ)
def avg : ℕ → (Samples → ℝ) → ℝ
  | 0, f => f (fun _ => 0)
  | k+1, f => ∑ r ∈ range (d+1), p r * avg k (fun z => f (put r z))

def miss (j : ℕ) := ∑ r ∈ range (d+1), p r * ind (r < j)
def emptyProb : ℕ → ℝ
  | 0 => 1
  | j+1 => miss d p (j+1) * emptyProb j
def busyProb (N : ℕ) := avg d p N (fun z => ind (busy z N))

theorem avg_scale (N : ℕ) (c : ℝ) (f : Samples → ℝ) :
    avg d p N (fun z => c * f z) = c * avg d p N f := by
  induction N generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [avg,avg,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [ih (fun z => f (put i z)),mul_left_comm]

theorem cut_formula (j N : ℕ) (hj : j ≤ N) :
    avg d p N (fun z => ind (cut z j N)) = emptyProb d p j * busyProb d p (N-j) := by
  induction j generalizing N with
  | zero =>
    simp [cut, dry, emptyProb, busyProb]
  | succ j ih =>
    cases N with
    | zero => omega
    | succ k =>
      rw [avg,emptyProb,miss,sum_mul,sum_mul]
      apply sum_congr rfl
      intro i _
      simp only [cut_put,ind_and, Nat.succ_sub_succ_eq_sub]
      rw [avg_scale d p k _ (fun z => ind (cut z j k)),ih k (by omega)]
      simp only [mul_assoc]

theorem avg_sum (N : ℕ) (S : Finset ℕ) (f : ℕ → Samples → ℝ) :
    avg d p N (fun z => ∑ j ∈ S, f j z) = ∑ j ∈ S, avg d p N (f j) := by
  induction N generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [avg]
    rw [sum_comm (s := S)]
    apply sum_congr rfl
    intro i _
    rw [ih (fun j z => f j (put i z)),mul_sum]

variable (hp : ∀ i ∈ range (d+1), 0 ≤ p i) (hn : ∑ i ∈ range (d+1), p i = 1)
include hp hn

theorem avg_le_one (N : ℕ) {f : Samples → ℝ} (h : ∀ z, f z ≤ 1) : avg d p N f ≤ 1 := by
  induction N generalizing f with
  | zero => exact h _
  | succ k ih =>
    rw [avg]
    apply le_trans _ hn.le
    apply sum_le_sum
    intro i hi
    exact mul_le_of_le_one_right (hp i hi) (ih (fun z => h (put i z)))

theorem last_cut (N : ℕ) :
    (∑ j ∈ range (N+1), emptyProb d p j * busyProb d p (N-j)) ≤ 1 := by
  have h := avg_le_one d p hp hn N (cut_bound N)
  rw [avg_sum d p N _ (fun j z => ind (cut z j N))] at h
  apply le_trans _ h
  apply sum_le_sum
  intro j hj
  exact (cut_formula d p j N (Nat.le_of_lt_succ (mem_range.mp hj))).ge

theorem miss_bounds (j : ℕ) : 0 ≤ miss d p j ∧ miss d p j ≤ 1 := by
  constructor
  · exact sum_nonneg (fun i hi => mul_nonneg (hp i hi) (ind_nonneg _))
  · refine le_trans ?_ hn.le
    apply sum_le_sum
    intro i hi
    apply mul_le_of_le_one_right (hp i hi)
    by_cases h : i < j <;> simp [ind,h]

theorem empty_nonneg (j : ℕ) : 0 ≤ emptyProb d p j := by
  induction j with
  | zero => exact zero_le_one
  | succ k ih => exact mul_nonneg (miss_bounds d p hp hn (k+1)).1 ih

theorem empty_anti : Antitone (emptyProb d p) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [emptyProb]
  exact mul_le_of_le_one_left (empty_nonneg d p hp hn k) (miss_bounds d p hp hn (k+1)).2

/-- Finite renewal estimate. The hypothesis on busyProb is stated explicitly. -/
theorem renewal (N : ℕ) (u : ℝ) (hu : 0 ≤ u) (hbusy : ∀ k ≤ N, u ≤ busyProb d p k) :
    ((N+1 : ℕ) : ℝ) * (emptyProb d p N * u) ≤ 1 := by
  apply le_trans _ (last_cut d p hp hn N)
  have hx : ((N+1 : ℕ) : ℝ) * (emptyProb d p N * u) =
      ∑ _j ∈ range (N+1), emptyProb d p N * u := by
    rw [sum_const,card_range,nsmul_eq_mul]
  rw [hx]
  apply sum_le_sum
  intro j hj
  exact mul_le_mul (empty_anti d p hp hn (Nat.le_of_lt_succ (mem_range.mp hj)))
    (hbusy (N-j) (Nat.sub_le _ _)) hu (empty_nonneg d p hp hn j)

end
end PS.Blocks
