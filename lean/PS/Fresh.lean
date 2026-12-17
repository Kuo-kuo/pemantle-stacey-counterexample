import PS.Trials

/-! Independent finite clock coordinates. A coordinate can be an entire
random reachability map, with a different alphabet at every index. -/
open Finset Real
open scoped Classical NNReal
noncomputable section
namespace PS.Fresh
open Trials Scale Middle Dual Jump
variable {I : Type} [Fintype I] {D : I → Type} [∀ i, Fintype (D i)]
abbrev World (D : I → Type) := ∀ i, D i
structure Law (D : I → Type) [∀ i, Fintype (D i)] where
  p : ∀ i, D i → ℝ
  pos : ∀ i x, 0 ≤ p i x
  norm : ∀ i, ∑ x, p i x = 1

variable (P : Law D)
def wt (x : World D) := ∏ i, P.p i (x i)
def avg (f : World D → ℝ) := ∑ x, wt P x * f x
def Reads {α : Type} (S : Set I) (f : World D → α) :=
  ∀ x y : World D, (∀ i ∈ S, x i = y i) → f x = f y

theorem norm_wt : ∑ x, wt P x = 1 := by
  unfold wt
  rw [← Fintype.prod_sum]
  simp [P.norm]

def splice (S : Set I) (x y : World D) : World D := fun i => if i ∈ S then x i else y i

def exchange (S : Set I) : World D × World D ≃ World D × World D where
  toFun z := (splice S z.1 z.2, splice S z.2 z.1)
  invFun z := (splice S z.1 z.2, splice S z.2 z.1)
  left_inv z := by ext i <;> by_cases h : i ∈ S <;> simp [splice,h]
  right_inv z := by ext i <;> by_cases h : i ∈ S <;> simp [splice,h]

theorem factor {S : Set I} {f g : World D → ℝ}
    (hf : Reads S f) (hg : Reads Sᶜ g) :
    avg P (fun x => f x * g x) = avg P f * avg P g := by
  let H := fun z : World D × World D => wt P z.1 * f z.1 * (wt P z.2 * g z.2)
  have eq : ∀ z : World D × World D, H (exchange S z) =
      wt P z.1 * (f z.1 * g z.1) * wt P z.2 := by
    rintro ⟨x,y⟩
    have hw : wt P (splice S x y) * wt P (splice S y x) = wt P x * wt P y := by
      unfold wt
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [splice,hi,mul_comm]
    dsimp [H,exchange]
    rw [hf (splice S x y) x (fun i hi => by simp [splice,hi]),
        hg (splice S y x) x (fun i hi => by simp [splice,show i ∉ S from hi])]
    linear_combination f x * g x * hw
  have h := Equiv.sum_comp (exchange (D:=D) S) H
  simp only [eq,Fintype.sum_prod_type] at h
  unfold H at h
  simp only [← mul_sum,norm_wt,mul_one,← sum_mul] at h
  exact h

theorem conditional {S : Set I} {f g : World D → ℝ}
    (hf : Reads S f) (hg : Reads Sᶜ g) (h : 0 < avg P f) :
    avg P (fun x => f x * g x) / avg P f = avg P g := by
  rw [factor P hf hg,mul_comm,mul_div_cancel_right₀ _ h.ne']

variable {V : Type} [Fintype V]
abbrev Probe (D : I → Type) (V : Type) := World D → Option (Finset V)
abbrev Pay (D : I → Type) (V : Type) := ℕ → Finset V → World D → ℝ

def first : ℕ → (ℕ → Probe D V) → Pay D V → World D → ℝ
  | 0, _, _, _ => 1
  | m+1, X, F, x => match X 0 x with
    | none => first m (fun i => X (i+1)) (fun i => F (i+1)) x
    | some A => F 0 A x

variable {m : ℕ} {X : ℕ → Probe D V} {F : Pay D V} {S : Set I}

omit [Fintype I] [∀ i, Fintype (D i)] [Fintype V] in
theorem first_reads (hx : ∀ i < m, Reads S (X i))
    (hf : ∀ i < m, ∀ A, Reads S (F i A)) : Reads S (first m X F) := by
  induction m generalizing X F with
  | zero => exact fun _ _ _ => rfl
  | succ m ih =>
    intro x y h
    simp only [first,hx 0 (by omega) x y h]
    cases X 0 y with
    | none =>
      exact ih (X:=fun i => X (i+1)) (F:=fun i => F (i+1))
        (fun i hi => hx _ (by omega)) (fun i hi => hf _ (by omega)) x y h
    | some A => exact hf 0 (by omega) A x y h

def flag {α : Type} (Y : World D → α) (a : α) (x : World D) : ℝ :=
  if Y x = a then 1 else 0

theorem branch {α : Type} [Fintype α] {Y : World D → α} (hy : Reads S Y)
    (f : α → World D → ℝ) (hf : ∀ a, Reads Sᶜ (f a)) :
    avg P (fun x => f (Y x) x) =
    ∑ a, avg P (flag Y a) * avg P (f a) := by
  have h (a : α) : Reads S (flag Y a) := by
    intro x y he
    unfold flag
    rw [hy x y he]
  simp_rw [← factor P (h _) (hf _)]
  unfold avg
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun a x => wt P x * (flag Y a x * f a x))]
  apply sum_congr rfl
  intro x _
  simp [flag,ite_mul,mul_ite]

theorem reject_law (Y : Probe D V) {w : Finset V → ℝ}
    (hw : ∀ A, avg P (flag Y (some A)) = w A) :
    avg P (flag Y none) = reject w := by
  have h : (∑ a, avg P (flag Y a)) = 1 := by
    unfold avg
    rw [sum_comm,← norm_wt P]
    apply sum_congr rfl
    intro x _
    simp [flag,mul_ite]
  rw [Fintype.sum_option] at h
  simp_rw [hw] at h
  exact eq_sub_of_add_eq h

theorem scan_step (w : Finset V → ℝ) (m : ℕ) (B : ℕ → Finset V → ℝ) :
    scan w (m+1) B = reject w * scan w m (fun i => B (i+1)) + ∑ A, w A * B 0 A := by
  unfold scan
  rw [sum_range_succ',mul_add,mul_sum]
  simp only [pow_succ',pow_zero,one_mul,mul_assoc,add_assoc]
  rw [mul_sum]

/-- The payoff at i may inspect every later probe, even the same random
maps that would be used to decide whether those probes succeed. -/
theorem avg_first {w : Finset V → ℝ} {R : ℕ → Set I}
    (hx : ∀ i < m, Reads (R i) (X i))
    (hl : ∀ i < m, ∀ A, avg P (flag (X i) (some A)) = w A)
    (hnext : ∀ i j, i < j → j < m → Reads (R i)ᶜ (X j))
    (hf : ∀ i j, i ≤ j → j < m → ∀ A, Reads (R i)ᶜ (F j A)) :
    avg P (first m X F) = scan w m (fun i A => avg P (F i A)) := by
  induction m generalizing X F R with
  | zero => simp [avg,first,scan,norm_wt]
  | succ m ih =>
    let T := first m (fun i => X (i+1)) (fun i => F (i+1))
    let f : Option (Finset V) → World D → ℝ := fun a =>
      match a with | none => T | some A => F 0 A
    have hg : ∀ a, Reads (R 0)ᶜ (f a) := by
      rintro (_|A)
      · exact first_reads (m:=m) (X:=fun i => X (i+1)) (F:=fun i => F (i+1))
          (fun i hi => hnext 0 _ (by omega) (by omega))
          (fun i hi => hf 0 _ (by omega) (by omega))
      · exact hf 0 0 le_rfl (by omega) A
    have e : first (m+1) X F = fun x => f (X 0 x) x := by
      funext x
      simp only [first]
      cases X 0 x <;> rfl
    rw [e,branch P (hx 0 (by omega)) f hg,Fintype.sum_option,scan_step,
      reject_law P (X 0) (hl 0 (by omega))]
    simp only [f,T,hl 0 (by omega)]
    rw [ih (X:=fun i => X (i+1)) (F:=fun i => F (i+1)) (R:=fun i => R (i+1))
      (fun i hi => hx _ (by omega)) (fun i hi => hl _ (by omega))
      (fun i j hij hj => hnext _ _ (by omega) (by omega))
      (fun i j hij hj => hf _ _ (by omega) (by omega))]
abbrev Mid (D : I → Type) (V : Type) := ℕ → Finset V → Pay D V
def failure (m : ℕ) (X Y : ℕ → Probe D V) (B : Mid D V) :=
  first m X (fun i A => first m Y (B i A))

/-- All conditions on read sets are deterministic. In particular, B i A j C
only has to avoid the two prefixes ending at i and j. -/
structure Plan (P : Law D) (m : ℕ) (w : Finset V → ℝ) (S : Set I)
    (X Y : ℕ → Probe D V) (B : Mid D V) where
  L : ℕ → Set I
  R : ℕ → Set I
  left : ∀ i < m, Reads (L i) (X i)
  right : ∀ i < m, Reads (R i) (Y i)
  xl : ∀ i < m, ∀ A, avg P (flag (X i) (some A)) = w A
  yl : ∀ i < m, ∀ A, avg P (flag (Y i) (some A)) = w A
  xx : ∀ i j, i < j → j < m → Reads (L i)ᶜ (X j)
  yy : ∀ i j, i < j → j < m → Reads (R i)ᶜ (Y j)
  xy : ∀ i < m, ∀ j < m, Reads (L i)ᶜ (Y j)
  xb : ∀ k i, k ≤ i → i < m → ∀ A j, j < m → ∀ C, Reads (L k)ᶜ (B i A j C)
  yb : ∀ i < m, ∀ A k j, k ≤ j → j < m → ∀ C, Reads (R k)ᶜ (B i A j C)
  sx : ∀ i < m, Reads Sᶜ (X i)
  sy : ∀ i < m, Reads Sᶜ (Y i)
  sb : ∀ i < m, ∀ A j, j < m → ∀ C, Reads Sᶜ (B i A j C)

variable {Y : ℕ → Probe D V} {B : Mid D V} {w : Finset V → ℝ}
theorem scan_congr (w : Finset V → ℝ) {f g : ℕ → Finset V → ℝ}
    (h : ∀ i < m, ∀ A, f i A = g i A) : scan w m f = scan w m g := by
  unfold scan
  congr 1
  apply sum_congr rfl
  intro i hi
  simp_rw [h i (mem_range.mp hi)]

theorem two_scans (H : Plan P m w S X Y B) {low : World D → ℝ}
    (hl : Reads S low) (hp : 0 < avg P low) :
    avg P (fun x => low x * failure m X Y B x) / avg P low =
      scan w m (fun i A => scan w m (fun j C => avg P (B i A j C))) := by
  have hf : Reads Sᶜ (failure m X Y B) :=
    first_reads H.sx (fun i hi A => first_reads H.sy (H.sb i hi A))
  rw [conditional P hl hf hp]
  unfold failure
  rw [avg_first P H.left H.xl H.xx (fun k i hk hi A =>
    first_reads (H.xy k (by omega)) (H.xb k i hk hi A))]
  apply scan_congr
  intro i hi A
  exact avg_first P H.right H.yl H.yy (H.yb i hi A)

variable [DecidableEq V] {G : SimpleGraph V} {c : ℝ≥0} {n : ℕ} {d a : ℝ}
def kernel (G : SimpleGraph V) (c : ℝ≥0) (t s : ℕ → ℝ≥0) (u : ℝ≥0)
    (i : ℕ) (A : Finset V) (j : ℕ) (C : Finset V) :=
  window G lam c (t i) (window G lam c u (window G lam c u
    (window G lam c (s j) (fun Z => miss Z C)))) A

theorem conditional_bridge (hn : 10000 ≤ n) (hm : Fintype.card V = mass n)
    (hex : Expansion G d) (hd : exp 1000 ≤ d) (hc : (c:ℝ) = capacity V lam)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (v : V) {t s : ℕ → ℝ≥0} {u : ℝ≥0}
    (ht : ∀ i < m, (t i:ℝ) ≤ exp (225*n)) (hs : ∀ j < m, (s j:ℝ) ≤ exp (225*n))
    (hu : (u:ℝ) = exp n)
    (hcount : exp (4*n) ≤ (m:ℝ) * (a * exp (-(220+10*lam)*n) / 2))
    (H : Plan P m (hit G c v (lane a n)) S X Y B)
    (hb : ∀ i < m, ∀ A j, j < m → ∀ C, avg P (B i A j C) = kernel G c t s u i A j C)
    {low : World D → ℝ} (hl : Reads S low) (hp : 0 < avg P low) :
    avg P (fun x => low x * failure m X Y B x) / avg P low ≤ exp (-(n:ℝ)/5) := by
  rw [two_scans P H hl hp]
  refine le_trans (le_of_eq ?_) ((trial_bridge hn hm hex hd hc ha ha' v ht hs hu hcount).trans
    (bridge_decay hn))
  apply scan_congr
  intro i hi A
  exact scan_congr _ (hb i hi A)
abbrev MapAt (D : I → Type) (V : Type) := Finset V → World D → Finset V
def Marginal (P : Law D) (G : SimpleGraph V) (c t : ℝ≥0) (T : MapAt D V) :=
  ∀ A Z, avg P (flag (T A) Z) = window G lam c t (point Z) A

def attempt (gate : World D → Bool) (T : MapAt D V) (v : V) : Probe D V :=
  fun x => if gate x = true ∧ high (Fintype.card V) ≤ (T {v} x).card then
    some (T {v} x) else none

theorem attempt_law {gate : World D → Bool} {T : MapAt D V} {p : ℝ}
    (v : V) (hg : Reads S gate) (ht : Reads Sᶜ (T {v}))
    (hp : avg P (flag gate true) = p)
    (hm : Marginal P G c (8*Fintype.card V) T) (A : Finset V) :
    avg P (flag (attempt gate T v) (some A)) = hit G c v p A := by
  have h : ∀ {α : Type} {Y : World D → α} {R : Set I}, Reads R Y → ∀ z, Reads R (flag Y z) := by
    intro α Y R hy z x y he
    unfold flag
    rw [hy x y he]
  unfold hit
  split_ifs with ha
  · rw [← hp,← hm,← factor P (h hg true) (h ht A)]
    apply congrArg (avg P)
    funext x
    by_cases e : T {v} x = A <;> cases b : gate x <;> simp [flag,attempt,b,e,ha]
  · have he : flag (attempt gate T v) (some A) = fun _ => 0 := by
      funext x
      by_cases e : T {v} x = A <;> simp [flag,attempt,e,ha]
    simp [he,avg]

structure Slice (D : I → Type) (V : Type) where
  time : ℝ≥0
  map : MapAt D V
  coords : Set I

def travel (f : Finset V → ℝ) : List (Slice D V) → Finset V → World D → ℝ
  | [], A, _ => f A
  | r :: rs, A, x => travel f rs (r.map A x) x

def flow (G : SimpleGraph V) (c : ℝ≥0) (f : Finset V → ℝ) :
    List (Slice D V) → Finset V → ℝ
  | [] => f
  | r :: rs => window G lam c r.time (flow G c f rs)

omit [Fintype I] [∀ i, Fintype (D i)] [Fintype V] [DecidableEq V] in
theorem travel_reads {rs : List (Slice D V)} (f : Finset V → ℝ)
    (h : ∀ r ∈ rs, ∀ A, Reads S (r.map A)) (A : Finset V) : Reads S (travel f rs A) := by
  induction rs generalizing A with
  | nil => exact fun _ _ _ => rfl
  | cons r rs ih =>
    intro x y he
    simp only [travel,h r (by simp) A x y he]
    exact ih (fun s hs => h s (by simp [hs])) _ x y he

theorem travel_law {rs : List (Slice D V)} (f : Finset V → ℝ)
    (hc : (c:ℝ) = capacity V lam) (hp : 0 < (c:ℝ))
    (hm : ∀ r ∈ rs, Marginal P G c r.time r.map)
    (hr : ∀ r ∈ rs, ∀ A, Reads r.coords (r.map A))
    (hd : rs.Pairwise fun r s => Disjoint r.coords s.coords) (A : Finset V) :
    avg P (travel f rs A) = flow G c f rs A := by
  induction rs generalizing A with
  | nil => simp [avg,travel,flow,← sum_mul,norm_wt]
  | cons r rs ih =>
    rw [List.pairwise_cons] at hd
    have h : ∀ Z, Reads r.coordsᶜ (travel f rs Z) := by
      apply travel_reads
      intro s hs U x y he
      exact hr s (by simp [hs]) U x y (fun i hi => he i
        (fun hri => Set.disjoint_left.mp (hd.1 s hs) hri hi))
    change avg P (fun x => travel f rs (r.map A x) x) = window G lam c r.time (flow G c f rs) A
    rw [branch P (hr r (by simp) A) (travel f rs) h, window_kernel (show 0 ≤ lam from (exp_pos _).le) hp hc.ge]
    apply sum_congr rfl
    intro Z _
    rw [hm r (by simp) A Z,ih (fun s hs => hm s (by simp [hs]))
      (fun s hs => hr s (by simp [hs])) hd.2]
end PS.Fresh
