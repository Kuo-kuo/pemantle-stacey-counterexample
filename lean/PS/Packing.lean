import PS.Scale
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat

/-! Deterministic candidate selection for ONE_ARM §6. Coordinates are
absolute integer times. The safety filter may depend on the anchor list. -/
open Finset
namespace PS.Packing

/-- Select exactly m anchors. Removing the first g integer slots starting
at the minimum consumes at most g candidates, even for sparse lists. -/
theorem pack {S : Finset ℕ} {g m : ℕ} (hg : 0 < g) (hc : m * g ≤ S.card) :
    ∃ T ⊆ S, T.card = m ∧ ∀ x ∈ T, ∀ y ∈ T, x < y → x + g ≤ y := by
  induction m generalizing S with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hc
    have hS : S.Nonempty := card_pos.mp (by omega)
    let a := S.min' hS
    have ha : a ∈ S := min'_mem _ _
    have hcut : m * g ≤ (S \ Ico a (a+g)).card := by
      have h := le_card_sdiff (Ico a (a+g)) S
      rw [Nat.card_Ico] at h
      omega
    obtain ⟨T, hT, ht, hsep⟩ := ih hcut
    have hmin : ∀ x ∈ T, a + g ≤ x := by
      intro x hx
      obtain ⟨h1,h2⟩ := mem_sdiff.mp (hT hx)
      exact le_of_not_gt fun h => h2 (mem_Ico.mpr ⟨min'_le _ _ h1, h⟩)
    have hn : a ∉ T := fun h => by have := hmin a h; omega
    refine ⟨insert a T, insert_subset ha (hT.trans sdiff_subset),
      by rw [card_insert_of_not_mem hn, ht], ?_⟩
    intro x hx y hy hxy
    rcases mem_insert.mp hy with rfl | hy
    · rcases mem_insert.mp hx with rfl | hx
      · omega
      · have := hmin x hx
        omega
    rcases mem_insert.mp hx with rfl | hx
    · exact hmin y hy
    · exact hsep x hx y hy hxy


/-- A rank slice of length s beginning at offset t. For departure take
t = card - s, and for arrival take t = 0. -/
def slice (S : Finset ℕ) (t s : ℕ) : Finset ℕ :=
  Finset.image (S.orderEmbOfFin rfl) (univ.filter fun i : Fin S.card => t ≤ i.val ∧ i.val < t+s)

variable {S bad : Finset ℕ} {a L j s t b g x y : ℕ}

theorem slice_card (h : t + s ≤ S.card) : (slice S t s).card = s := by
  unfold slice
  rw [card_image_of_injective _ (S.orderEmbOfFin rfl).injective]
  calc
    _ = (Ico t (t+s)).card := by
      refine card_bij (fun i _ => i.val) ?_ ?_ ?_
      · exact fun _ hi => mem_Ico.mpr (mem_filter.mp hi).2
      · exact fun _ _ _ _ he => Fin.ext he
      · intro n hn
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
        exact ⟨⟨n, lt_of_lt_of_le h₂ h⟩, mem_filter.mpr ⟨mem_univ _,h₁,h₂⟩, rfl⟩
    _ = s := by rw [Nat.card_Ico]; omega

theorem slice_subset (S : Finset ℕ) (t s : ℕ) : slice S t s ⊆ S := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact orderEmbOfFin_mem _ _ _

theorem slice_order {u v : ℕ} (h : t + s ≤ u)
    (hx : x ∈ slice S t s) (hy : y ∈ slice S u v) : x < y := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
  exact (S.orderEmbOfFin rfl).strictMono
    (show i.val < k.val from lt_of_lt_of_le (mem_filter.mp hi).2.2
      (le_trans h (mem_filter.mp hk).2.1))

/-- Arrival through a first-s anchor and departure through a last-s
anchor are ordered and cost at most 2s entries in all. -/
theorem retain (h : 2*s ≤ S.card) (hx : x ∈ slice S 0 s)
    (hy : y ∈ slice S (S.card-s) s) :
    x < y ∧ S.card - 2*s ≤ (S.filter fun z => x ≤ z ∧ z ≤ y).card := by
  refine ⟨slice_order (by omega) hx hy, ?_⟩
  have hcard := slice_card (S:=S) (t:=s) (s:=S.card-2*s) (by omega)
  rw [← hcard]
  apply card_le_card
  intro z hz
  exact mem_filter.mpr ⟨slice_subset _ _ _ hz, (slice_order (by omega) hx hz).le,
    (slice_order (by omega) hz hy).le⟩

/-- Delete the possibly dependent unsafe set and exactly b integer
slots at each boundary, counted in absolute block coordinates. -/
def usable (S bad : Finset ℕ) (a L b : ℕ) : Finset ℕ :=
  S \ (bad ∪ Ico a (a+b) ∪ Ico (a+L-b) (a+L))

theorem usable_card (S bad : Finset ℕ) (a L b : ℕ) :
    S.card ≤ (usable S bad a L b).card + bad.card + 2*b := by
  unfold usable
  have h₁ := card_union_le bad (Ico a (a+b))
  have h₂ := card_union_le (bad ∪ Ico a (a+b)) (Ico (a+L-b) (a+L))
  have h₃ := le_card_sdiff (bad ∪ Ico a (a+b) ∪ Ico (a+L-b) (a+L)) S
  rw [Nat.card_Ico] at h₁ h₂
  omega

theorem usable_mem (h : S ⊆ Ico a (a+L)) (hx : x ∈ usable S bad a L b) :
    x ∈ S ∧ x ∉ bad ∧ a+b ≤ x ∧ x+b < a+L := by
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp (h hs)
  simp only [mem_union,mem_Ico] at hn
  refine ⟨hs,fun hbad => hn (.inl (.inl hbad)), ?_, ?_⟩
  · exact le_of_not_gt fun hlt => hn (.inl (.inr ⟨h₁,hlt⟩))
  · have : x < a+L-b := lt_of_not_ge fun hge => hn (.inr ⟨hge,h₂⟩)
    omega

/-- Ordered scans are finite functions. Reverse order scans the later
block from its latest chosen anchor toward the common boundary. -/
theorem select (hS : S ⊆ Ico a (a+L)) (hsize : t+s ≤ S.card)
    (hs : 4*(L / j^2) ≤ s) (hbad : bad.card ≤ L / j^2)
    (hb : b ≤ L / j^2) (hg : 0 < g) (reverse : Bool) :
    ∃ f : Fin (L / (j^2*g)) → ℕ,
      (∀ i, f i ∈ slice S t s ∧ f i ∉ bad ∧ a+b ≤ f i ∧ f i+b < a+L) ∧
      (∀ i k, i < k → if reverse then f k+g ≤ f i else f i+g ≤ f k) := by
  let U := usable (slice S t s) bad a L b
  have hu : (L / (j^2*g))*g ≤ U.card := by
    rw [← Nat.div_div_eq_div_mul]
    apply le_trans (Nat.div_mul_le_self _ _)
    have hc := usable_card (slice S t s) bad a L b
    rw [slice_card hsize] at hc
    unfold U
    omega
  obtain ⟨T, ht, hcard, hsep⟩ := pack hg hu
  let r := T.orderEmbOfFin hcard
  have hr : ∀ i, r i ∈ T := orderEmbOfFin_mem _ _
  have hv := fun i => usable_mem ((slice_subset S t s).trans hS) (ht (hr i))
  cases reverse with
  | false =>
    exact ⟨r, hv, fun i k hik => hsep _ (hr i) _ (hr k) (r.strictMono hik)⟩
  | true =>
    exact ⟨fun i => r i.rev, fun i => hv i.rev,
      fun i k hik => hsep _ (hr k.rev) _ (hr i.rev) (r.strictMono (Fin.rev_lt_rev.mpr hik))⟩

/-- A pair of scans for two disjoint ordered blocks of length L.
No independence between their lists, or between either list and its
safety flags, is assumed. -/
theorem pair {S' bad' : Finset ℕ} {a' : ℕ}
    (hS : S ⊆ Ico a (a+L)) (hS' : S' ⊆ Ico a' (a'+L)) (hab : a+L ≤ a')
    (hsize : s ≤ S.card) (hsize' : s ≤ S'.card)
    (hs : 4*(L / j^2) ≤ s) (hbad : bad.card ≤ L / j^2)
    (hbad' : bad'.card ≤ L / j^2) (hb : b ≤ L / j^2) (hg : 0 < g) :
    ∃ f r : Fin (L / (j^2*g)) → ℕ,
      (∀ i, f i ∈ slice S (S.card-s) s ∧ f i ∉ bad ∧ a+b ≤ f i ∧ f i+b < a+L) ∧
      (∀ i, r i ∈ slice S' 0 s ∧ r i ∉ bad' ∧ a'+b ≤ r i ∧ r i+b < a'+L) ∧
      (∀ i k, i < k → f i+g ≤ f k) ∧
      (∀ i k, i < k → r k+g ≤ r i) ∧
      ∀ i k, f i + 2*b < r k := by
  obtain ⟨f,hf,h₁⟩ := select hS (t:=S.card-s) (by omega) hs hbad hb hg false
  obtain ⟨r,hr,h₂⟩ := select hS' (t:=0) (by omega) hs hbad' hb hg true
  refine ⟨f,r,hf,hr,h₁,h₂,?_⟩
  intro i k
  have := (hf i).2.2.2
  have := (hr k).2.2.1
  omega

open Real Scale
noncomputable section

def quota (L j : ℕ) := ⌈4*(L:ℝ)/(j:ℝ)^2⌉₊
def marginSlots (n : ℕ) := ⌈2*exp n + 40*n + 32*mass n + 10⌉₊

/-- The paper's quota is big enough for selection and small enough for
retention and the additive density estimate. -/
theorem quota_bounds (hj : 5 ≤ j) (hL : j^2 ≤ L) (hS : L ≤ 2*S.card) :
    4*(L / j^2) ≤ quota L j ∧ 2*quota L j ≤ S.card ∧
    (2:ℝ)*quota L j ≤ 10*(L:ℝ)/(j:ℝ)^2 := by
  have hj' : (5:ℝ) ≤ j := by exact_mod_cast hj
  have hL' : (j:ℝ)^2 ≤ L := by exact_mod_cast hL
  have hS' : (L:ℝ) ≤ 2*S.card := by exact_mod_cast hS
  have hp : 0 < (j:ℝ)^2 := by nlinarith
  have h₁ : (1:ℝ) ≤ L / (j:ℝ)^2 := (le_div_iff₀ hp).mpr (by linarith)
  have h₂ : (quota L j:ℝ) ≤ 5*((L:ℝ)/(j:ℝ)^2) := by
    unfold quota
    rw [mul_div_assoc]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 4*((L:ℝ)/(j:ℝ)^2) by positivity)]
  refine ⟨?_, ?_, by rw [mul_div_assoc]; linarith⟩
  · have hd := Nat.cast_div_le (α:=ℝ) (m:=L) (n:=j^2)
    rw [Nat.cast_pow] at hd
    have h : (4:ℝ)*(L / j^2 : ℕ) ≤ quota L j := by
      refine le_trans ?_ (Nat.le_ceil _)
      rw [mul_div_assoc]
      linarith
    exact_mod_cast h
  · have h : (L:ℝ)/(j:ℝ)^2 ≤ (S.card:ℝ)/10 := by
      apply (div_le_iff₀ hp).mpr
      nlinarith [mul_le_mul_of_nonneg_left (show (20:ℝ) ≤ (j:ℝ)^2 by nlinarith)
        (Nat.cast_nonneg (α:=ℝ) S.card)]
    exact_mod_cast (show (2:ℝ)*quota L j ≤ S.card by linarith)

/-- The explicit margin, rounded up to integer slots, fits under the
same scale assumptions as the trial count. -/
theorem margin_bounds {n : ℕ} (hj : 10000 ≤ j) (hn : j^2 ≤ 450*n)
    (hL : exp (225*n - 226 - (j:ℝ)) ≤ L) :
    j^2 ≤ L ∧ marginSlots n ≤ L / j^2 := by
  have hj' : (10000:ℝ) ≤ j := by exact_mod_cast hj
  have hn' : (j:ℝ)^2 ≤ 450*n := by exact_mod_cast hn
  have hnj : (j:ℝ) ≤ n := by nlinarith
  have hm : (mass n:ℝ) ≤ n := by exact_mod_cast (show mass n ≤ n by unfold mass; omega)
  have h₁ : (marginSlots n:ℝ) ≤ exp (n + (100:ℝ)) := by
    have h₀ := Nat.ceil_lt_add_one
      (show 0 ≤ 2*exp n + 40*n + 32*mass n + 10 by positivity)
    unfold marginSlots
    rw [exp_add]
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp 100) (exp_pos (n:ℝ)).le,
      add_one_le_exp (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
  have h₂ : (j:ℝ)^2 ≤ exp ((j:ℝ)+j) := by
    rw [exp_add, sq]
    have h : (j:ℝ) ≤ exp j := by linarith [add_one_le_exp (j:ℝ)]
    exact mul_le_mul h h (Nat.cast_nonneg _) (exp_pos _).le
  have h₃ : (marginSlots n:ℝ) * (j:ℝ)^2 ≤ L := by
    refine (mul_le_mul h₁ h₂ (by positivity) (exp_pos _).le).trans (le_trans ?_ hL)
    rw [← exp_add, exp_le_exp]
    linarith
  refine ⟨?_, (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < j) 2)).mpr
    (by exact_mod_cast h₃)⟩
  have h : (j:ℝ)^2 ≤ L := h₂.trans ((exp_le_exp.mpr (by linarith)).trans hL)
  exact_mod_cast h

/-- Both scans with the prescribed quota, spacing and guard. The
hypotheses on n and L match the two elementary scale bounds. -/
theorem scheduled {S' bad' : Finset ℕ} {a' n : ℕ}
    (hj : 10000 ≤ j) (hn : j^2 ≤ 450*n)
    (hL : exp (225*n - 226 - (j:ℝ)) ≤ L)
    (hS : S ⊆ Ico a (a+L)) (hS' : S' ⊆ Ico a' (a'+L)) (hab : a+L ≤ a')
    (hsize : L ≤ 2*S.card) (hsize' : L ≤ 2*S'.card)
    (hbad : bad.card ≤ L / j^2) (hbad' : bad'.card ≤ L / j^2) :
    let q := quota L j
    let b := marginSlots n
    let g := 20*n + 16*mass n + 10
    ∃ f r : Fin (L / (j^2*g)) → ℕ,
      (∀ i, f i ∈ slice S (S.card-q) q ∧ f i ∉ bad ∧ a+b ≤ f i ∧ f i+b < a+L) ∧
      (∀ i, r i ∈ slice S' 0 q ∧ r i ∉ bad' ∧ a'+b ≤ r i ∧ r i+b < a'+L) ∧
      (∀ i k, i < k → f i+g ≤ f k) ∧
      (∀ i k, i < k → r k+g ≤ r i) ∧
      ∀ i k, f i + 2*b < r k := by
  obtain ⟨hl,hb⟩ := margin_bounds hj hn hL
  obtain ⟨hs,ht,_⟩ := quota_bounds (by omega) hl hsize
  have ht' := (quota_bounds (by omega) hl hsize').2.1
  exact pair hS hS' hab (by omega) (by omega) hs hbad hbad' hb (by omega)

end
end PS.Packing
