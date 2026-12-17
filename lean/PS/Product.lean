import PS.Barrier
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Product barriers. The vertex test does not quantify over infection sets.
The product is over the label box, which may be larger than the source box. -/
open Finset
open scoped Classical
noncomputable section
namespace PS.Product
open Barrier

variable {G : Graph} {n m a b : ℕ} {p : ℕ → ℝ} {A : Set ℕ}
def Valid (p : ℕ → ℝ) : Prop := ∀ x, 0 ≤ p x ∧ p x < 1
def fac (p : ℕ → ℝ) (A : Set ℕ) (x : ℕ) : ℝ := if x ∈ A then 1 - p x else 1
def prodA (m : ℕ) (p : ℕ → ℝ) (A : Set ℕ) : ℝ := ∏ x ∈ range m, fac p A x
def floorP (m : ℕ) (p : ℕ → ℝ) : ℝ := ∏ x ∈ range m, (1-p x)
def loss (p : ℕ → ℝ) (x : ℕ) := p x / (1 - p x)
def cost (m : ℕ) (p : ℕ → ℝ) (A : Set ℕ) := 1 - prodA m p A
def shut (A : Set ℕ) (x : ℕ) := {z | z ∈ A ∧ z ≠ x}
def send (G : Graph) (A : Set ℕ) (x y : ℕ) :=
  {z | z ∈ A ∨ (x ∈ A ∧ G.Adj x y ∧ z = y)}
def gain (G : Graph) (p : ℕ → ℝ) (x y : ℕ) := if G.Adj x y then p y else 0

theorem fac_bounds (hp : Valid p) (A : Set ℕ) (x : ℕ) :
    1 - p x ≤ fac p A x ∧ fac p A x ≤ 1 := by
  have hx := (hp x).1
  by_cases h : x ∈ A <;> simp [fac,h,hx]

theorem prod_bounds (hp : Valid p) (m : ℕ) (A : Set ℕ) :
    0 ≤ floorP m p ∧ floorP m p ≤ prodA m p A ∧ prodA m p A ≤ 1 := by
  have h : ∀ x, 0 ≤ 1-p x := fun x => sub_nonneg.mpr (hp x).2.le
  exact ⟨prod_nonneg fun x _ => h x,
    prod_le_prod (fun x _ => h x) (fun x _ => (fac_bounds hp A x).1),
    prod_le_one (fun x _ => (h x).trans (fac_bounds hp A x).1)
      (fun x _ => (fac_bounds hp A x).2)⟩

theorem prod_split {x : ℕ} (hx : x < m) (p : ℕ → ℝ) (A : Set ℕ) :
    prodA m p A = fac p A x * ∏ y ∈ (range m).erase x, fac p A y :=
  (mul_prod_erase _ _ (mem_range.mpr hx)).symm

theorem prod_insert {x : ℕ} (hx : x < m) (ha : x ∉ A) (p : ℕ → ℝ) :
    prodA m p (insert x A) = (1-p x) * prodA m p A := by
  rw [prod_split hx, prod_split hx p A]
  have h : (∏ y ∈ (range m).erase x, fac p (insert x A) y) =
      ∏ y ∈ (range m).erase x, fac p A y := by
    apply prod_congr rfl
    intro y hy
    simp [fac, (mem_erase.mp hy).1]
  rw [h]
  simp [fac, ha]

theorem recovery (hp : Valid p) (x : ℕ) (hx : x < m) (ha : x ∈ A) :
    cost m p (shut A x) - cost m p A = prodA m p A * (-loss p x) := by
  have hi : insert x (shut A x) = A := by
    ext y
    by_cases h : y = x <;> simp [shut, h, ha]
  have h := prod_insert (A := shut A x) hx (by simp [shut]) p
  rw [hi] at h
  unfold cost loss
  rw [h, mul_comm (1-p x), mul_assoc, mul_neg, mul_div_cancel₀ _ (sub_pos.mpr (hp x).2).ne']
  ring

theorem infection (hp : Valid p) (x y : ℕ) (hy : y < m) (ha : x ∈ A) :
    cost m p (send G A x y) - cost m p A ≤ prodA m p A * gain G p x y := by
  by_cases hadj : G.Adj x y
  · have h : send G A x y = insert y A := by ext z; simp [send, ha, hadj, or_comm]
    rw [h, gain, if_pos hadj]
    by_cases hmem : y ∈ A
    · rw [Set.insert_eq_of_mem hmem, sub_self]
      have hb := prod_bounds hp m A
      exact mul_nonneg (hb.1.trans hb.2.1) (hp y).1
    · unfold cost
      rw [prod_insert hy hmem]
      exact le_of_eq (by ring)
  · have h : send G A x y = A := by ext z; simp [send, hadj]
    simp [h, gain, hadj]

abbrev Label (m a b : ℕ) := Fin (b+1) ⊕ (Fin m × Fin a)
def jump (G : Graph) (A : Set ℕ) (x : ℕ) : Label m a b → Set ℕ
  | .inl _ => shut A x
  | .inr yz => send G A x yz.1

def vertex (G : Graph) (m : ℕ) (r : ℝ) (p : ℕ → ℝ) (x : ℕ) :=
  r * (∑ y : Fin m, gain G p x y) - loss p x

def envelope (l d : ℝ) := max d (l*d)

theorem envelope_bound {l d q : ℝ} (hl : l ≤ q) (hu : q ≤ 1) :
    q*d ≤ envelope l d := by
  rcases le_total 0 d with h|h
  · exact le_max_of_le_left (mul_le_of_le_one_left h hu)
  · exact le_max_of_le_right (mul_le_mul_of_nonpos_right hl h)

theorem jump_inactive (G : Graph) {x : ℕ} (ha : x ∉ A) (e : Label m a b) :
    jump G A x e = A := by
  cases e with
  | inl d =>
    ext z
    by_cases h : z = x <;> simp [jump,shut,h,ha]
  | inr yz => ext z; simp [jump,send,ha]

theorem vertex_step {r : ℝ} (hr : (a:ℝ)/((b:ℝ)+1) ≤ r)
    (hp : Valid p) (x : ℕ) (hx : x < m) (ha : x ∈ A) :
    (∑ e : Label m a b, (cost m p (jump G A x e) - cost m p A)) ≤
      ((b:ℝ)+1) * envelope (floorP m p) (vertex G m r p x) := by
  let q := prodA m p A
  let S := ∑ y : Fin m, gain G p x y
  have hb := prod_bounds hp m A
  have hq : 0 ≤ q := hb.1.trans hb.2.1
  have hs : 0 ≤ S := sum_nonneg fun y _ => by
    unfold gain
    split
    · exact (hp y).1
    · exact le_rfl
  have hb' : 0 < (b:ℝ)+1 := by exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have ha' := (div_le_iff₀ hb').mp hr
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [jump, recovery hp x hx ha, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ((b:ℝ)+1) * (q * -loss p x) +
        ∑ y : Fin m, (a:ℝ) * (q * gain G p x y) := by
      refine add_le_add le_rfl (sum_le_sum fun y _ => ?_)
      exact mul_le_mul_of_nonneg_left (infection hp x y y.isLt ha) (Nat.cast_nonneg a)
    _ = ((b:ℝ)+1) * (q * -loss p x) + a * (q * S) := by
      dsimp only [S]
      rw [← mul_sum, ← mul_sum]
    _ ≤ ((b:ℝ)+1) * (q * -loss p x) + (r * (b+1)) * (q * S) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right ha' (mul_nonneg hq hs))
    _ = ((b:ℝ)+1) * (q * vertex G m r p x) := by unfold vertex; dsimp only [S]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (envelope_bound hb.2.1 hb.2.2) hb'.le

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {f : ι → ℕ → ℝ} {r : ℝ}

def potential (m : ℕ) (w : ι → ℝ) (f : ι → ℕ → ℝ) (A : Set ℕ) :=
  ∑ i, w i * cost m (f i) A

def Test (G : Graph) (n m : ℕ) (r : ℝ) (w : ι → ℝ) (f : ι → ℕ → ℝ) :=
  ∀ x : Fin n, ∑ i, w i * envelope (floorP m (f i)) (vertex G m r (f i) x) ≤ 0

theorem product_drift (hnm : n ≤ m) (hr : (a:ℝ)/((b:ℝ)+1) ≤ r)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, Valid (f i)) (ht : Test G n m r w f) :
    Drift G n m a b (potential m w f) := by
  intro A
  rw [Fintype.sum_prod_type]
  refine sum_nonpos fun x _ => ?_
  change ∑ e : Label m a b, (potential m w f (jump G A x e) - potential m w f A) ≤ 0
  by_cases ha : x.val ∈ A
  · unfold potential
    simp only [← sum_sub_distrib, ← mul_sub]
    rw [sum_comm]
    have hb : 0 ≤ (b:ℝ)+1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
    apply le_trans _ (mul_nonpos_of_nonneg_of_nonpos hb (ht x))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum, mul_left_comm ((b:ℝ)+1)]
    exact mul_le_mul_of_nonneg_left (vertex_step hr (hp i) x (lt_of_lt_of_le x.isLt hnm) ha) (hw i)
  · simp only [jump_inactive G ha, sub_self, sum_const_zero, le_refl]

theorem cost_hit (hp : Valid p) (x : ℕ) (hx : x < m) (ha : x ∈ A) :
    p x ≤ cost m p A := by
  have hb : ∀ y, 0 ≤ fac p A y := fun y =>
    (sub_nonneg.mpr (hp y).2.le).trans (fac_bounds hp A y).1
  unfold cost
  rw [prod_split hx, le_sub_comm]
  have : fac p A x = 1 - p x := if_pos ha
  rw [this]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (hp x).2.le)
    (prod_le_one (fun y _ => hb y) (fun y _ => (fac_bounds hp A y).2))

theorem potential_nonneg (m : ℕ) (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, Valid (f i)) (A : Set ℕ) :
    0 ≤ potential m w f A :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (sub_nonneg.mpr (prod_bounds (hp i) m A).2.2)

theorem potential_start (hm : 0 < m) (w : ι → ℝ) (f : ι → ℕ → ℝ) :
    potential m w f {0} = ∑ i, w i * f i 0 := by
  apply sum_congr rfl
  intro i _
  unfold cost
  have hi := prod_insert (A := ∅) hm (by simp) (f i)
  rw [show (insert 0 (∅ : Set ℕ)) = {0} by ext z; simp] at hi
  rw [hi]
  simp [prodA, fac]

theorem outside_from_source {k : ℕ} (hn : 0 < n) (w : Word n m a b k) {z : ℕ}
    (hz : n ≤ z) (ha : z ∈ run G {0} k w) : z < m ∧ ∃ x : Fin n, G.Adj x z := by
  induction k with
  | zero =>
    have : z = 0 := ha
    omega
  | succ k ih =>
    rw [run] at ha
    let v : Word n m a b k := fun i => w i.castSucc
    change z ∈ step G (run G {0} k v) (w (Fin.last k)) at ha
    generalize w (Fin.last k) = e at ha
    rcases e with ⟨x,d|⟨y,q⟩⟩
    · exact ih v ha.1
    · rcases ha with h|⟨_,h,rfl⟩
      · exact ih v h
      · exact ⟨y.isLt,x,h⟩

def Covers (G : Graph) (n m : ℕ) (w : ι → ℝ) (f : ι → ℕ → ℝ) (B : ℝ) :=
  ∀ (x : Fin n) (y : ℕ), n ≤ y → y < m → G.Adj x y → ∃ i, B ≤ w i * f i y

theorem escape_cost {B : ℝ} {k : ℕ} (hn : 0 < n)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, Valid (f i)) (hc : Covers G n m w f B)
    (v : Word n m a b k) :
    B * bit (Esc G v) ≤ potential m w f (run G {0} k v) := by
  by_cases he : Esc G v
  · rw [bit, if_pos he, mul_one]
    obtain ⟨z,hz,hmem⟩ := he
    obtain ⟨hm,x,hx⟩ := outside_from_source hn v hz hmem
    obtain ⟨i,hi⟩ := hc x z hz hm hx
    refine hi.trans ((mul_le_mul_of_nonneg_left (cost_hit (hp i) z hm hmem) (hw i)).trans ?_)
    exact single_le_sum (f := fun j => w j * cost m (f j) (run G {0} k v))
      (fun j _ => mul_nonneg (hw j) (sub_nonneg.mpr (prod_bounds (hp j) m _).2.2)) (mem_univ i)
  · rw [bit, if_neg he, mul_zero]
    exact potential_nonneg m hw hp _

/-- Explicit inequalities in vertices, weights and products only. The number of
summands and the box are allowed to depend on the proposed lower bound. -/
theorem vertex_criterion
    (cert : ∀ c : ℕ, 0 < c → ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, n ≤ m →
      ∃ (d : ℕ) (w : Fin d → ℝ) (f : Fin d → ℕ → ℝ) (B : ℝ),
        (∀ i, 0 ≤ w i) ∧ (∀ i, Valid (f i)) ∧ 0 ≤ B ∧
        (c:ℝ) * (∑ i, w i * f i 0) < B ∧ Test G n m r w f ∧ Covers G n m w f B) :
    r ∈ critical G := by
  apply critical_barrier
  intro c hc
  obtain ⟨n,hn,H⟩ := cert c hc
  refine ⟨n,hn,?_⟩
  intro m hm a b hr
  obtain ⟨d,w,f,B,hw,hp,hB,hsmall,ht,hcover⟩ := H m hm
  refine ⟨potential m w f,B,hB,?_,product_drift hm hr hw hp ht, fun _ => escape_cost hn hw hp hcover⟩
  rwa [potential_start (lt_of_lt_of_le hn hm)]

end PS.Product
