import PS.Fresh
import PS.Count
open Real Finset
open scoped NNReal Classical
noncomputable section
namespace PS.Timeline
open Fresh Scale Jump Dual Trials Count
variable {I : Type} {D : I → Type} {V : Type}
def band (S : Set I) (τ : I → ℝ) (a b : ℝ) := {i | i ∉ S ∧ a ≤ τ i ∧ τ i < b}
variable {S : Set I} {τ : I → ℝ} {a b e f : ℝ}
theorem apart (h : b ≤ e) : Disjoint (band S τ a b) (band S τ e f) :=
  Set.disjoint_left.mpr fun _ hi hj => (hi.2.2.trans_le (h.trans hj.2.1)).false
theorem away : Disjoint S (band S τ a b) :=
  Set.disjoint_left.mpr fun _ hi hj => hj.1 hi

theorem skip {α : Type} {R T : Set I} {Y : World D → α}
    (h : Reads T Y) (d : Disjoint R T) : Reads Rᶜ Y :=
  fun x y he => h x y (fun i hi => he i (fun hr => Set.disjoint_left.mp d hr hi))

variable [Fintype I] [∀ i, Fintype (D i)] [Fintype V] [DecidableEq V]
variable {P : Law D} {G : SimpleGraph V} {c : ℝ≥0} {p : ℝ}
structure Slot (P : Law D) (G : SimpleGraph V) (c : ℝ≥0) (p : ℝ) (R : Set I) where
  gate : World D → Bool
  map : MapAt D V
  mask : Set I
  early : Reads mask gate
  late : ∀ A, Reads maskᶜ (map A)
  localGate : Reads R gate
  localMap : ∀ A, Reads R (map A)
  prob : avg P (flag gate true) = p
  law : Marginal P G c (8*Fintype.card V) map

theorem local_attempt {R : Set I} (z : Slot P G c p R) (v : V) :
    Reads R (attempt z.gate z.map v) := by
  intro x y h
  unfold attempt
  rw [z.localGate x y h,z.localMap {v} x y h]

structure Piece (P : Law D) (G : SimpleGraph V) (c t : ℝ≥0) (R : Set I) where
  map : MapAt D V
  law : Marginal P G c t map
  locality : ∀ A, Reads R (map A)

def piece {t : ℝ≥0} {R : Set I} (z : Piece P G c t R) : Slice D V := ⟨t,z.map,R⟩

def left (S : Set I) (τ : I → ℝ) (u t : ℝ≥0) (w : ℝ) :=
  band S τ (-u.val-t.val-w) (-u.val-t.val)
def right (S : Set I) (τ : I → ℝ) (u t : ℝ≥0) (w : ℝ) :=
  band S τ (u.val+t.val) (u.val+t.val+w)

structure Table (P : Law D) (G : SimpleGraph V) (c : ℝ≥0) (p : ℝ)
    (S : Set I) (m : ℕ) where
  τ : I → ℝ
  u : ℝ≥0
  w : ℝ
  hw : 0 ≤ w
  t : ℕ → ℝ≥0
  s : ℕ → ℝ≥0
  lt : ∀ i j, i < j → j < m → (t j).val+w ≤ (t i).val
  rt : ∀ i j, i < j → j < m → (s j).val+w ≤ (s i).val
  X : ∀ i, Slot P G c p (left S τ u (t i) w)
  Y : ∀ i, Slot P G c p (right S τ u (s i) w)
  A : ∀ i, Piece P G c (t i) (band S τ (-u.val-(t i).val) (-u.val))
  B : Piece P G c u (band S τ (-u.val) 0)
  C : Piece P G c u (band S τ 0 u.val)
  E : ∀ i, Piece P G c (s i) (band S τ u.val (u.val+(s i).val))

variable {m : ℕ} (T : Table P G c p S m)
def chain (i j : ℕ) := [piece (T.A i),piece T.B,piece T.C,piece (T.E j)]
def test : Mid D V := fun i A j Z => travel (fun K => miss K Z) (chain T i j) A
def front (v : V) (i : ℕ) := attempt (T.X i).gate (T.X i).map v
def back (v : V) (i : ℕ) := attempt (T.Y i).gate (T.Y i).map v

theorem local_test (i j : ℕ) (A Z : Finset V) :
    Reads (band S T.τ (-T.u.val-(T.t i).val) (T.u.val+(T.s j).val)) (test T i A j Z) := by
  have hu := T.u.property
  have ht := (T.t i).property
  have hs := (T.s j).property
  apply travel_reads
  intro r hr U x y h
  simp only [chain,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · apply (T.A i).locality U x y
    exact fun k hk => h k ⟨hk.1,hk.2.1,by linarith [hk.2.2]⟩
  · apply T.B.locality U x y
    exact fun k hk => h k ⟨hk.1,by linarith [hk.2.1],by linarith [hk.2.2]⟩
  · apply T.C.locality U x y
    exact fun k hk => h k ⟨hk.1,by linarith [hk.2.1],by linarith [hk.2.2]⟩
  · apply (T.E j).locality U x y
    exact fun k hk => h k ⟨hk.1,by linarith [hk.2.1],hk.2.2⟩

theorem mean_test (hc : (c:ℝ) = capacity V lam) (hp : 0 < (c:ℝ))
    (i : ℕ) (A : Finset V) (j : ℕ) (Z : Finset V) :
    avg P (test T i A j Z) = kernel G c T.t T.s T.u i A j Z := by
  unfold test
  rw [travel_law P _ hc hp]
  · rfl
  · intro r hr
    simp only [chain,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    exacts [(T.A i).law,T.B.law,T.C.law,(T.E j).law]
  · intro r hr
    simp only [chain,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    exacts [(T.A i).locality,T.B.locality,T.C.locality,(T.E j).locality]
  · simp only [chain,List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil,
      IsEmpty.forall_iff,forall_const,and_true,piece]
    have hu := T.u.property
    repeat' first | apply And.intro | apply apart <;> linarith
    all_goals simp

def plan (v : V) : Plan P m (hit G c v p) S (front T v) (back T v) (test T) where
  L i := left S T.τ T.u (T.t i) T.w
  R i := right S T.τ T.u (T.s i) T.w
  left i _ := local_attempt (T.X i) v
  right i _ := local_attempt (T.Y i) v
  xl i _ := attempt_law P v (T.X i).early ((T.X i).late _) (T.X i).prob (T.X i).law
  yl i _ := attempt_law P v (T.Y i).early ((T.Y i).late _) (T.Y i).prob (T.Y i).law
  xx i j h hj := skip (local_attempt (T.X j) v) (apart (by linarith [T.lt i j h hj]))
  yy i j h hj := skip (local_attempt (T.Y j) v) (apart (by linarith [T.rt i j h hj])).symm
  xy i _ j _ := skip (local_attempt (T.Y j) v) (apart (by
    linarith [T.u.property,(T.t i).property,(T.s j).property]))
  xb k i h hi A j _ Z := skip (local_test T i j A Z) (apart (by
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    · linarith [T.lt k i h hi,T.hw]))
  yb i _ A k j h hj Z := skip (local_test T i j A Z) (apart (by
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    · linarith [T.rt k j h hj,T.hw])).symm
  sx i _ := skip (local_attempt (T.X i) v) away
  sy i _ := skip (local_attempt (T.Y i) v) away
  sb i _ A j _ Z := skip (local_test T i j A Z) away

def fail (v : V) := failure m (front T v) (back T v) (test T)

theorem exact_law (v : V) (hc : (c:ℝ) = capacity V lam) :
    avg P (fail T v) = twoSides G c v m p T.t T.s T.u := by
  have hp : 0 < (c:ℝ) := by
    have h : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v⟩)
    rw [hc,capacity,lam]
    positivity
  have one : avg P (fun _ => 1) = 1 := by simp [avg,norm_wt]
  have h := two_scans P (plan T v) (low:=fun _ => 1) (fun _ _ _ => rfl) (by rw [one]; norm_num)
  simp only [one,one_mul,div_one,mean_test T hc hp] at h
  exact h

/- A low-level observation selects a schedule, or declares this pair
irrelevant. No division by the probability of an observation is needed. -/
variable {α : Type} [Fintype α]
theorem adaptive_bound (P : Law D) {Y : World D → α} (hy : Reads S Y)
    {F : α → World D → ℝ} {r : ℝ} (hf : ∀ a, Reads Sᶜ (F a))
    (hb : ∀ a, avg P (F a) ≤ r) : avg P (fun x => F (Y x) x) ≤ r := by
  have h : (∑ a, avg P (flag Y a)) = 1 := by
    unfold avg
    rw [sum_comm,← norm_wt P]
    apply sum_congr rfl
    intro x _
    simp [flag,mul_ite]
  rw [branch P hy F hf]
  calc
    _ ≤ ∑ a, avg P (flag Y a) * r := by
      apply sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left (hb a)
      apply sum_nonneg
      intro x _
      exact mul_nonneg (prod_nonneg fun i _ => P.pos i _) (by unfold flag; split <;> norm_num)
    _ = r := by rw [← sum_mul,h,one_mul]

def count (j : ℕ) := attempts j (level j) (Recurrence.L (j-1))
abbrev At (P : Law D) (G : SimpleGraph V) (c : ℝ≥0) (S : Set I) (j : ℕ) :=
  Table P G c (lane (shortcut j) (level j)) S (count j)
variable {j : ℕ}
def fits (U : At P G c S j) : Prop :=
  (∀ i < count j, (U.t i:ℝ) ≤ Recurrence.L j) ∧
  (∀ i < count j, (U.s i:ℝ) ≤ Recurrence.L j) ∧ (U.u:ℝ) = exp (level j)
def outcome (v : V) : Option (At P G c S j) → World D → ℝ
  | none => fun _ => 0
  | some U => fail U v

theorem adaptive_bridge {d : ℝ} (hj : 1000000000000 ≤ j)
    (hm : Fintype.card V = mass (level j)) (hex : Expansion G d)
    (hd : exp 1000 ≤ d) (hc : (c:ℝ) = capacity V lam)
    (v : V) {Y : World D → α} (hy : Reads S Y)
    (choose : α → Option (At P G c S j))
    (fit : ∀ a U, choose a = some U → fits U) :
    avg P (fun x => outcome v (choose (Y x)) x) ≤ exp (-(level j:ℝ)/5) := by
  apply adaptive_bound P hy (F:=fun a => outcome v (choose a))
  · intro a
    cases choose a with
    | none => exact fun _ _ _ => rfl
    | some U =>
      let H := plan U v
      exact first_reads H.sx (fun i hi A => first_reads H.sy (H.sb i hi A))
  · intro a
    cases h : choose a with
    | none => simpa [outcome,avg] using (exp_pos (-(level j:ℝ)/5)).le
    | some U =>
      obtain ⟨ht,hs,hu⟩ := fit a U h
      rw [outcome,exact_law U v hc]
      exact concrete_bridge hj hm hex hd hc v ht hs hu
end PS.Timeline
