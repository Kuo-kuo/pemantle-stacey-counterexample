import PS.ClockWordApprox
import PS.ClockCountCard
import PS.ClockGridLaw

/-! The discretized actual mark list has exactly the count array used by
the finite-grid probability calculation. This is equality on the common
clock space, not a substitution of a distributionally equivalent list. -/
namespace PS.ClockDyadicCounts
open Set Finset Filter MeasureTheory ClockSpace ClockCountSum ClockGridLaw ClockWordApprox ClockCountCard
open scoped NNReal ENNReal Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def left (t : ℝ) {K : ℕ} (j : Fin K) : ℝ := (j.val:ℝ)*(t/K)
def right (t : ℝ) {K : ℕ} (j : Fin K) : ℝ := ((j.val:ℝ)+1)*(t/K)

theorem bin_disjoint (t : ℝ) {K : ℕ} (ht : 0 < t) {j k : Fin K} (h : j ≠ k) :
    Disjoint (Ioc (left t j) (right t j)) (Ioc (left t k) (right t k)) :=
  Set.disjoint_left.mpr fun _ hj hk => h (bin_unique t ht hj hk)

theorem left_nonneg (t : ℝ) {K : ℕ} (ht : 0 ≤ t) (j : Fin K) : 0 ≤ left t j := by
  unfold left
  positivity

theorem left_le_right (t : ℝ) {K : ℕ} (ht : 0 ≤ t) (j : Fin K) : left t j ≤ right t j := by
  unfold left right
  gcongr
  linarith

theorem right_le_horizon (t : ℝ) {K : ℕ} (ht : 0 ≤ t) (j : Fin K) : right t j ≤ t := by
  have hK : (0:ℝ) < K := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hj : (j.val:ℝ)+1 ≤ K := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  unfold right
  calc
    _ ≤ (K:ℝ)*(t/K) := mul_le_mul_of_nonneg_right hj (div_nonneg ht hK.le)
    _ = t := by field_simp

omit [Fintype I] in
theorem count_stamp (t : ℝ) (ht : 0 < t) {K : ℕ} (w : List (ℝ × I))
    (hw : w.Pairwise (fun a b => a.1 < b.1)) (j : Fin K) (i : I) :
    listCounts (binStamps t K w) j i =
      {x | (x,i) ∈ w ∧ x ∈ bin t j}.ncard := by
  classical
  let p (x : ℝ × I) := decide (x.2 = i ∧ x.1 ∈ bin t j)
  let wf := w.filter p
  have hnodup : (wf.map Prod.fst).Nodup := by
    change List.Pairwise (fun a b : ℝ => a ≠ b) (wf.map Prod.fst)
    rw [List.pairwise_map]
    exact (hw.sublist List.filter_sublist).imp (fun h => h.ne)
  have he : (↑((wf.map Prod.fst).toFinset) : Set ℝ) =
      {x | (x,i) ∈ w ∧ x ∈ bin t j} := by
    ext x
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map, wf,List.mem_filter,
      p, decide_eq_true_eq, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨a,b⟩,⟨hw',hbi,hj⟩,rfl⟩
      change b = i at hbi
      subst b
      exact ⟨hw',hj⟩
    · rintro ⟨hw',hj⟩
      exact ⟨(x,i),⟨hw',rfl,hj⟩,rfl⟩
  let B : BEq (Fin K × I) := @instBEqProd (Fin K) I
    (@instBEqOfDecidableEq (Fin K) (@LinearOrder.toDecidableEq (Fin K) inferInstance))
    (@instBEqOfDecidableEq I inferInstance)
  change @List.count _ B (j,i) (binStamps t K w) = _
  unfold binStamps
  rw [@List.count_filterMap _ _ B, List.countP_eq_length_filter, ← he, Set.ncard_coe_Finset,
    List.toFinset_card_of_nodup hnodup,List.length_map]
  congr 1
  apply List.filter_congr
  intro a _
  apply Bool.eq_iff_iff.mpr
  have hp (x y : Fin K × I) : @BEq.beq _ B x y = true ↔ x = y := by
    cases x
    cases y
    simp [B, instBEqProd]
  simp only [hp, p, decide_eq_true_eq]
  cases h : classify t K a.1 with
  | none => simp [show ¬a.1 ∈ bin t j from fun he =>
      Option.noConfusion (h.symm.trans ((classify_some_iff ht).mpr he))]
  | some k =>
    have hbin : a.1 ∈ bin t j ↔ k = j := by rw [← classify_some_iff ht, h, Option.some.injEq]
    simp [hbin,and_comm]

set_option maxHeartbeats 1500000 in
theorem grid_card (r : ℝ≥0) (labels : I → Clock) (hinj : Function.Injective labels)
    (t : ℝ) (ht : 0 < t) (N : ℕ) (hN : t ≤ N) (K : ℕ) :
    ∀ᵐ ω ∂law r, ∀ (w : List (ℝ × I)),
      w.Pairwise (fun a b => a.1 < b.1) →
      (∀ x i, x ∈ Ioc 0 t → ((x,i) ∈ w ↔ x ∈ Set.range (fun k => mark (labels i) k ω))) →
      gridRead labels (left t) (right t) N ω = listCounts (binStamps t K w) := by
  have hd : ∀ (a b : Fin K × I), a ≠ b → labels a.2 = labels b.2 →
      Disjoint (Ioc (left t a.1) (right t a.1)) (Ioc (left t b.1) (right t b.1)) :=
    fun a b hneq hlabel => bin_disjoint t ht (fun h => hneq (Prod.ext h (hinj hlabel)))
  let de : DecidableEq (Fin K × I) := @instDecidableEqProd (Fin K) I
    (Classical.decEq _) (Classical.decEq _)
  have ha := @ae_soundCount_card (Fin K × I) _ de _ _ _ hd r N
    (fun a => left_nonneg t ht.le a.1) (fun a => (right_le_horizon t ht.le a.1).trans hN)
  filter_upwards [ha] with ω hω
  intro w hw hmem
  funext j i
  change @soundCount (Fin K × I) _ de (fun ij : Fin K × I => labels ij.2) (left t ∘ Prod.fst)
    (right t ∘ Prod.fst) N (j,i) ω = _
  refine (hω (j,i)).trans ?_
  rw [count_stamp t ht w hw]
  congr 1
  ext x
  change (x ∈ Set.range (fun k => mark (labels i) k ω) ∧ x ∈ bin t j) ↔
    (x,i) ∈ w ∧ x ∈ bin t j
  constructor <;> intro H
  · exact ⟨(hmem x i ⟨(left_nonneg t ht.le j).trans_lt H.2.1,
        H.2.2.trans (right_le_horizon t ht.le j)⟩).2 H.1,H.2⟩
  · exact ⟨(hmem x i ⟨(left_nonneg t ht.le j).trans_lt H.2.1,
        H.2.2.trans (right_le_horizon t ht.le j)⟩).1 H.1,H.2⟩

end
end PS.ClockDyadicCounts
