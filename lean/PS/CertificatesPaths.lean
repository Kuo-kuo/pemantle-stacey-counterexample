import PS.Certificates
import PS.InfinitePath

/-! Deterministic soundness of the marked windows. These constructions use
actual arrows and recoveries of a single realization, not newly sampled paths. -/
open Set
open scoped Classical
noncomputable section

namespace PS.CertificatesPaths
open InfinitePath

variable {G : Graph} {M : Marks}

/-- Recovery windows use (a,b], matching the deterministic path convention.
An arrow at the right boundary is legal; a simultaneous recovery at its
source is ruled out by the clear interval. -/
def HasArrow (M : Marks) (v w : ℕ) (a b : ℝ) :=
  ∃ t ∈ M.arrow v w, a < t ∧ t ≤ b

def starRead {Z : ℕ} (M : Marks) (hub : ℕ) (leaf : Fin Z → ℕ) (t δ : ℝ) :
    Star.Outcome Z :=
  ((decide (Clear M hub t (t+δ)), decide (Clear M hub (t+1-δ) (t+1))),
   fun i => (decide (Clear M (leaf i) t (t+1)),
    decide (HasArrow M hub (leaf i) t (t+δ)),
    decide (HasArrow M (leaf i) hub (t+1-δ) (t+1))))

theorem star_sound {Z hub : ℕ} {leaf : Fin Z → ℕ} {t δ : ℝ}
    (hδ : δ < 1/2) (hedge : ∀ i, G.Adj hub (leaf i))
    (h : Star.Good (starRead M hub leaf t δ)) :
    Reach G M hub t hub (t+1) 2 := by
  obtain ⟨hh, i, hi⟩ := h
  have hh' : Clear M hub t (t+δ) ∧ Clear M hub (t+1-δ) (t+1) := by
    simpa [starRead, Prod.mk.injEq] using hh
  have hi' : Clear M (leaf i) t (t+1) ∧ HasArrow M hub (leaf i) t (t+δ) ∧
      HasArrow M (leaf i) hub (t+1-δ) (t+1) := by
    simpa [starRead, Prod.mk.injEq] using hi
  obtain ⟨a, ha, hta, haδ⟩ := hi'.2.1
  obtain ⟨b, hb, hδb, hbt⟩ := hi'.2.2
  have hab : a < b := by linarith
  exact .send hta (hedge i) ha (clear_sub hh'.1 le_rfl haδ)
    (.send hab (G.symm (hedge i)) hb (clear_sub hi'.1 hta.le hbt)
      (.stay hbt (clear_sub hh'.2 hδb.le le_rfl)))

/-- A unit arm-arrow test is sound for any interval width. -/
theorem edge_sound {u v : ℕ} {a b : ℝ}
    (hadj : G.Adj u v) (ha : HasArrow M u v a b)
    (hu : Clear M u a b) (hv : Clear M v a b) :
    Reach G M u a v b 1 := by
  obtain ⟨r, hr, har, hrb⟩ := ha
  exact .send har hadj hr (clear_sub hu le_rfl hrb) (.stay hrb (clear_sub hv har.le le_rfl))

/-- Consecutive short-route or private-arm windows concatenate using their
common deterministic cut times. A shared vertex can occur in many slots. -/
theorem scheduled_sound (v : ℕ → ℕ) (t : ℕ → ℝ) (n : ℕ)
    (hadj : ∀ i < n, G.Adj (v i) (v (i+1)))
    (ha : ∀ i < n, HasArrow M (v i) (v (i+1)) (t i) (t (i+1)))
    (hc : ∀ i < n, Clear M (v i) (t i) (t (i+1)) ∧
      Clear M (v (i+1)) (t i) (t (i+1))) :
    Reach G M (v 0) (t 0) (v n) (t n) n := by
  induction n with
  | zero => exact stay_now G M _ _
  | succ n ih =>
    have hp := ih (fun i hi => hadj i (by omega)) (fun i hi => ha i (by omega))
      (fun i hi => hc i (by omega))
    have he := edge_sound (hadj n (by omega)) (ha n (by omega))
      (hc n (by omega)).1 (hc n (by omega)).2
    simpa [Nat.add_comm] using reach_comp hp he

/-- In the shortcut, all upstream vertices share the already-exposed safe
interval; only the destination's fresh recovery window must be checked. -/
theorem shortcut_sound (v : ℕ → ℕ) (t : ℕ → ℝ) {n : ℕ}
    {a b : ℝ} (ht : ∀ i ≤ n, a ≤ t i ∧ t i ≤ b)
    (hadj : ∀ i < n, G.Adj (v i) (v (i+1)))
    (ha : ∀ i < n, HasArrow M (v i) (v (i+1)) (t i) (t (i+1)))
    (safe : ∀ i < n, Clear M (v i) a b)
    (last : Clear M (v n) (t 0) (t n))
    (mono : Monotone t) :
    Reach G M (v 0) (t 0) (v n) (t n) n := by
  apply scheduled_sound v t n hadj ha
  intro i hi
  refine ⟨clear_sub (safe i hi) (ht i hi.le).1 (ht (i+1) (by omega)).2, ?_⟩
  rcases (Nat.succ_le_of_lt hi).eq_or_lt with h|h
  · change i+1 = n at h
    rw [h]
    exact clear_sub last (mono (Nat.zero_le i)) le_rfl
  · exact clear_sub (safe (i+1) h) (ht i hi.le).1 (ht (i+1) h.le).2


open PS.Certificates in
theorem star_read_count {Z : ℕ} {N : StarChannel Z → ℕ} {hub : ℕ}
    {leaf : Fin Z → ℕ} {t δ : ℝ}
    (h0 : N (.inl 0) = 0 ↔ Clear M hub t (t+δ))
    (h1 : N (.inl 1) = 0 ↔ Clear M hub (t+1-δ) (t+1))
    (h2 : ∀ i, N (.inr (i,0)) = 0 ↔ Clear M (leaf i) t (t+1))
    (h3 : ∀ i, N (.inr (i,1)) ≠ 0 ↔ HasArrow M hub (leaf i) t (t+δ))
    (h4 : ∀ i, N (.inr (i,2)) ≠ 0 ↔ HasArrow M (leaf i) hub (t+1-δ) (t+1)) :
    starDecode (fun i => bit (starEmpty i) (N i)) = starRead M hub leaf t δ := by
  apply Prod.ext
  · exact Prod.ext (by simp [starDecode, starEmpty, bit, starRead, h0])
      (by simp [starDecode, starEmpty, bit, starRead, h1])
  · funext i
    apply Prod.ext
    · simp [starDecode, starEmpty, bit, starRead, h2 i]
    · have h3' : (N (Sum.inr (i,1)) = 0) ↔ ¬ HasArrow M hub (leaf i) t (t+δ) := by
        simpa using not_congr (h3 i)
      have h4' : (N (Sum.inr (i,2)) = 0) ↔ ¬ HasArrow M (leaf i) hub (t+1-δ) (t+1) := by
        simpa using not_congr (h4 i)
      exact Prod.ext (by simp [starDecode, starEmpty, bit, starRead, h3'])
        (by simp [starDecode, starEmpty, bit, starRead, h4'])

/-- Coherent deterministic alignment of the short route and the private arm. -/
theorem lane_sound (v p : ℕ → ℕ) (t s : ℕ → ℝ) {j n : ℕ} {a b : ℝ}
    (ht : ∀ i ≤ j+2, a ≤ t i ∧ t i ≤ b) (hmono : Monotone t)
    (hv : ∀ i < j+2, G.Adj (v i) (v (i+1)))
    (hp : ∀ i < 10*n, G.Adj (p i) (p (i+1)))
    (halign : v (j+2) = p 0) (halignT : t (j+2) = s 0)
    (hsafe : ∀ i < j+2, Clear M (v i) a b)
    (hlast : Clear M (v (j+2)) (t 0) (t (j+2)))
    (hav : ∀ i < j+2, HasArrow M (v i) (v (i+1)) (t i) (t (i+1)))
    (hap : ∀ i < 10*n, HasArrow M (p i) (p (i+1)) (s i) (s (i+1)))
    (hcp : ∀ i < 10*n, Clear M (p i) (s i) (s (i+1)) ∧
      Clear M (p (i+1)) (s i) (s (i+1))) :
    Reach G M (v 0) (t 0) (p (10*n)) (s (10*n)) (10*n + (j+2)) := by
  have hshort := shortcut_sound v t ht hv hav hsafe hlast hmono
  rw [halign, halignT] at hshort
  exact reach_comp hshort (scheduled_sound p s (10*n) hp hap hcp)


open MeasureTheory ProbabilityTheory PS.Certificates
open scoped NNReal ENNReal

/-- The count array can be extracted from the shared Harris marks with
the empty-count equalities below. Neither exact law of the return event nor
independence of the return events is needed in this certification step. -/
def StarCountOK {Z : ℕ} (M : Marks) (hub : ℕ) (leaf : Fin Z → ℕ)
    (t δ : ℝ) (N : StarChannel Z → ℕ) : Prop :=
  (N (.inl 0) = 0 ↔ Clear M hub t (t+δ)) ∧
  (N (.inl 1) = 0 ↔ Clear M hub (t+1-δ) (t+1)) ∧
  (∀ i, N (.inr (i,0)) = 0 ↔ Clear M (leaf i) t (t+1)) ∧
  (∀ i, N (.inr (i,1)) ≠ 0 ↔ HasArrow M hub (leaf i) t (t+δ)) ∧
  (∀ i, N (.inr (i,2)) ≠ 0 ↔ HasArrow M (leaf i) hub (t+1-δ) (t+1))

theorem base_marks {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z L hub : ℕ} {leaf : Fin Z → ℕ} (t : ℝ)
    (δ : ℝ≥0) (hδ : (δ:ℝ) < 1/2) (hadj : ∀ i, G.Adj hub (leaf i))
    (M : Ω → Marks) (N : Fin (L-1) × StarChannel Z → Ω → ℕ)
    (hN : ∀ i, Measurable (N i)) (hind : iIndepFun N μ)
    (hu : ∀ i, Measure.map (N i) μ = poissonMeasure (starMean δ i.2))
    (hcount : ∀ ω (k : Fin (L-1)), StarCountOK (M ω) hub leaf (t+(k:ℕ)) δ
      (fun c => N (k,c) ω)) :
    Transfer.Base μ L Z δ {ω | ¬ ∀ k : Fin (L-1),
      ∃ l, Reach G (M ω) hub (t+(k:ℕ)) hub (t+(k:ℕ)+1) l} := by
  refine ⟨fun ω k => starDecode (fun c => bit (starEmpty c) (N (k,c) ω)), ?_, ?_⟩
  · exact base_fiber δ N hN hind (fun i => poisson_empty (hN i) _ (hu i))
  · intro ω hω hall
    apply hω
    intro k
    obtain ⟨h0,h1,h2,h3,h4⟩ := hcount ω k
    have he := star_read_count (M := M ω) (N := fun c => N (k,c) ω) (hub := hub)
      (leaf := leaf) (t := t+(k:ℕ)) (δ := (δ:ℝ)) h0 h1 h2 h3 h4
    exact ⟨2, star_sound hδ hadj (he ▸ hall k)⟩


/-- The zero/nonzero counts used by the gate correspond to the designated
arrow windows and recovery windows. Shortcut upstream recovery tests are
handled by safety and are not included in these coordinates. -/
def LaneCountOK {j n : ℕ} (M : Marks) (v p : ℕ → ℕ) (t s : ℕ → ℝ)
    (N : LaneChannel j n → ℕ) : Prop :=
    (N (.inl (.inl ())) = 0 ↔ Clear M (v (j+2)) (t 0) (t (j+2))) ∧
    (∀ i : Fin (j+2), N (.inl (.inr i)) ≠ 0 ↔
      HasArrow M (v i) (v ((i:ℕ)+1)) (t i) (t ((i:ℕ)+1))) ∧
    (∀ i : Fin (10*n), N (.inr (i,2)) ≠ 0 ↔
      HasArrow M (p i) (p ((i:ℕ)+1)) (s i) (s ((i:ℕ)+1))) ∧
    (∀ i : Fin (10*n), N (.inr (i,0)) = 0 ↔ Clear M (p i) (s i) (s ((i:ℕ)+1))) ∧
    (∀ i : Fin (10*n), N (.inr (i,1)) = 0 ↔ Clear M (p ((i:ℕ)+1)) (s i) (s ((i:ℕ)+1)))

theorem lane_count_sound (v p : ℕ → ℕ) (t s : ℕ → ℝ) {j n : ℕ} {a b : ℝ}
    (ht : ∀ i ≤ j+2, a ≤ t i ∧ t i ≤ b) (hmono : Monotone t)
    (hv : ∀ i < j+2, G.Adj (v i) (v (i+1)))
    (hp : ∀ i < 10*n, G.Adj (p i) (p (i+1)))
    (halign : v (j+2) = p 0) (halignT : t (j+2) = s 0)
    (hsafe : ∀ i < j+2, Clear M (v i) a b)
    (N : LaneChannel j n → ℕ) (hcount : LaneCountOK M v p t s N)
    (h : ∀ i, bit (laneEmpty i) (N i) = true) :
    Reach G M (v 0) (t 0) (p (10*n)) (s (10*n)) (10*n + (j+2)) := by
  rcases hcount with ⟨hc, hv', hp', hcl, hcr⟩
  refine lane_sound v p t s ht hmono hv hp halign halignT hsafe ?_ ?_ ?_ ?_
  · exact hc.mp (by simpa [laneEmpty, bit] using h (.inl (.inl ())))
  · intro i hi
    let k : Fin (j+2) := ⟨i, hi⟩
    exact (hv' k).mp (by simpa [laneEmpty, bit] using h (.inl (.inr k)))
  · intro i hi
    let k : Fin (10*n) := ⟨i, hi⟩
    exact (hp' k).mp (by simpa [laneEmpty, bit] using h (.inr (k,2)))
  · intro i hi
    let k : Fin (10*n) := ⟨i, hi⟩
    exact ⟨(hcl k).mp (by simpa [laneEmpty, bit] using h (.inr (k,0))),
           (hcr k).mp (by simpa [laneEmpty, bit] using h (.inr (k,1)))⟩

end PS.CertificatesPaths
