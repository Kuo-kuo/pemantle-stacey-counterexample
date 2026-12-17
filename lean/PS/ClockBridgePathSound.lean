import PS.ClockConcreteReservoir
import PS.ClockBackwardSlot
import PS.Timeline
import PS.ClockConcreteSafety

/-! Deterministic bridge soundness on the common clock sample. First-hit
selection yields physical gates and a nonempty meeting; no independence
or comparison of different samples is used by the path implication. -/
namespace PS.ClockBridgePathSound
open MeasureTheory Concrete Arms ExpanderThreshold InfinitePath ClockSpace
open ClockConcreteReservoir
open scoped NNReal Classical
noncomputable section

theorem first_zero_witness {I V : Type} {D : I → Type}
    (m : ℕ) (X : ℕ → Fresh.Probe D V) (F : Fresh.Pay D V) (x : Fresh.World D)
    (h : Fresh.first m X F x = 0) :
    ∃ i < m, ∃ A, X i x = some A ∧ (∀ l < i, X l x = none) ∧ F i A x = 0 := by
  induction m generalizing X F with
  | zero => norm_num [Fresh.first] at h
  | succ m ih =>
    cases hX : X 0 x with
    | none =>
      rw [Fresh.first, hX] at h
      obtain ⟨i, hi, A, hA, hprev, hF⟩ := ih _ _ h
      refine ⟨i+1, by omega, A, hA, ?_, hF⟩
      intro l hl
      cases l with
      | zero => exact hX
      | succ l => exact hprev l (by omega)
    | some A =>
      rw [Fresh.first, hX] at h
      exact ⟨0, by omega, A, hX, fun l hl => (Nat.not_lt_zero l hl).elim, h⟩

theorem failure_zero_witness {I V : Type} {D : I → Type}
    (m : ℕ) (X Y : ℕ → Fresh.Probe D V) (F : Fresh.Mid D V) (x : Fresh.World D)
    (h : Fresh.failure m X Y F x = 0) :
    ∃ i < m, ∃ l < m, ∃ A B, X i x = some A ∧ Y l x = some B ∧
      (∀ k < i, X k x = none) ∧ (∀ k < l, Y k x = none) ∧ F i A l B x = 0 := by
  obtain ⟨i,hi,A,hA,hX,hF⟩ := first_zero_witness m X _ x h
  obtain ⟨l,hl,B,hB,hY,hZ⟩ := first_zero_witness m Y _ x hF
  exact ⟨i,hi,l,hl,A,B,hA,hB,hX,hY,hZ⟩

theorem first_binary {I V : Type} {D : I → Type}
    (m : ℕ) (X : ℕ → Fresh.Probe D V) (F : Fresh.Pay D V) (x : Fresh.World D)
    (h : ∀ i < m, ∀ A, F i A x = 0 ∨ F i A x = 1) :
    Fresh.first m X F x = 0 ∨ Fresh.first m X F x = 1 := by
  induction m generalizing X F with
  | zero => exact .inr rfl
  | succ m ih =>
    cases hX : X 0 x with
    | none =>
      rw [Fresh.first, hX]
      exact ih _ _ (fun i hi A => h (i+1) (by omega) A)
    | some A =>
      rw [Fresh.first, hX]
      exact h 0 (by omega) A

abbrev M (ω : Sample) := InfiniteMeasurable.marks enumeration ω

def laneExit (j a : ℕ) : ℝ := (a:ℝ)+Certificates.radius (j-1)+((10*Count.level j:ℕ):ℝ)
def laneEntry (j b : ℕ) : ℝ := (b:ℝ)-Certificates.radius (j-1)-((10*Count.level j:ℕ):ℝ)

def leftClear (Z j a : ℕ) (ω : Sample) : Prop :=
  Clear (M ω) 0 a ((a:ℝ)+Certificates.radius (j-1)) ∧
  ∀ k ≤ j, Clear (M ω) (rail (originalPlan Z) k) a ((a:ℝ)+Certificates.radius (j-1))

def rightClear (Z j b : ℕ) (ω : Sample) : Prop :=
  Clear (M ω) 0 ((b:ℝ)-Certificates.radius (j-1)) b ∧
  ∀ k ≤ j, Clear (M ω) (rail (originalPlan Z) k) ((b:ℝ)-Certificates.radius (j-1)) b

theorem clean_implies_clears (Z j a : ℕ) (ω : Sample) (hj : 2 ≤ j)
    (h : ClockConcreteSafety.Clean Z j ω a) :
    leftClear Z j a ω ∧ rightClear Z j a ω := by
  have he : ClockConcreteSafety.radius j = Certificates.radius (j-1) := by
    unfold ClockConcreteSafety.radius Certificates.radius
    rw [Nat.cast_sub (by omega : 1 ≤ j)]
    norm_num
  have hr := Certificates.radius_nonneg (j-1)
  change Clear (M ω) 0 _ _ ∧ _ at h
  rw [he] at h
  exact ⟨⟨clear_sub h.1 (sub_le_self _ hr) le_rfl,
      fun k hk => clear_sub (h.2 k hk) (sub_le_self _ hr) le_rfl⟩,
    ⟨clear_sub h.1 le_rfl (le_add_of_nonneg_right hr),
      fun k hk => clear_sub (h.2 k hk) le_rfl (le_add_of_nonneg_right hr)⟩⟩

variable {Z j : ℕ} (hj : start ≤ j)

abbrev forward (s t : ℝ) (ω : Sample) :=
  forwardMap Z j hj s t ω

abbrev backward (s t : ℝ) (ω : Sample) :=
  backwardMap Z j hj s t ω

abbrev entrySet : Finset (Reservoir j) := {entry j hj}

/-- Forward middle evolution can be split into the four exactly ordered
pieces used by Timeline. -/
def middle (s u o v t : ℝ) (ω : Sample) (A : Finset (Reservoir j)) :
    Finset (Reservoir j) :=
  forward (Z := Z) hj v t ω (forward (Z := Z) hj o v ω
    (forward (Z := Z) hj u o ω (forward (Z := Z) hj s u ω A)))

theorem reverse_reach (r : ℝ≥0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ᵐ ω ∂law r, ∀ T : Finset (Reservoir j), ∀ x ∈ backward (Z := Z) hj s t ω T,
      ∃ y ∈ T, ∃ k, Reach (augmented Z) (M ω) (embed Z j hj x) s (embed Z j hj y) t k :=
  ClockBackwardSlot.reverse_actual_reach r _ _ _ (reservoir_adj Z j hj) hs hst

/-- Successful attempts plus a shared terminal reservoir vertex produce
one real path; all windows use the identical physical clock realisation. -/
theorem actual_bridge_path (a b : ℕ) {s u o v t : ℝ}
    (has : laneExit j a ≤ s) (hsu : s ≤ u) (huo : u ≤ o) (hov : o ≤ v)
    (hvt : v ≤ t) (htb : t ≤ laneEntry j b) :
    ∀ᵐ ω ∂law Certificates.positiveRate,
      ω ∈ ClockConcreteLane.forwardGate Z j a hj →
      ω ∈ ClockBackwardLane.backwardGate Z j b hj →
      leftClear Z j a ω → rightClear Z j b ω →
      (∃ z, z ∈ middle (Z := Z) hj s u o v t ω
        (forward (Z := Z) hj (laneExit j a) s ω (entrySet hj)) ∧
        z ∈ backward (Z := Z) hj t (laneEntry j b) ω (entrySet hj)) →
      ∃ k, Reach (augmented Z) (M ω) 0 a 0 b k := by
  have ha : 0 ≤ laneExit j a := by
    unfold laneExit
    exact add_nonneg (add_nonneg (Nat.cast_nonneg _) (Certificates.radius_nonneg _)) (Nat.cast_nonneg _)
  have hs := ha.trans has
  have hu := hs.trans hsu
  have ho := hu.trans huo
  have hv := ho.trans hov
  have ht := hv.trans hvt
  filter_upwards [
    concrete_reservoir_reach Z j hj _ ha has,
    concrete_reservoir_reach Z j hj _ hs hsu,
    concrete_reservoir_reach Z j hj _ hu huo,
    concrete_reservoir_reach Z j hj _ ho hov,
    concrete_reservoir_reach Z j hj _ hv hvt,
    reverse_reach (Z := Z) hj _ ht htb] with ω h₀ h₁ h₂ h₃ h₄ h₅
  rintro hl hr hcl hcr ⟨z,hz,hzr⟩
  obtain ⟨z₄,hz₄,k₄,p₄⟩ := h₄ _ z hz
  obtain ⟨z₃,hz₃,k₃,p₃⟩ := h₃ _ z₄ hz₄
  obtain ⟨z₂,hz₂,k₂,p₂⟩ := h₂ _ z₃ hz₃
  obtain ⟨z₁,hz₁,k₁,p₁⟩ := h₁ _ z₂ hz₂
  obtain ⟨x,hx,k₀,p₀⟩ := h₀ _ z₁ hz₁
  obtain ⟨y,hy,k₅,p₅⟩ := h₅ _ z hzr
  obtain rfl := Finset.mem_singleton.mp hx
  obtain rfl := Finset.mem_singleton.mp hy
  rw [embed_entry] at p₀ p₅
  have pL := ClockConcreteLane.forwardGate_path Z hj a ω hl hcl
  have pR := ClockBackwardLane.backwardGate_path Z hj b ω hr hcr
  exact ⟨_,reach_comp pL (reach_comp p₀ (reach_comp p₁ (reach_comp p₂
    (reach_comp p₃ (reach_comp p₄ (reach_comp p₅ pR))))))⟩

theorem attempt_some {I V : Type} {D : I → Type} [Fintype V]
    (g : Fresh.World D → Bool) (f : Fresh.MapAt D V) (p : V) (x : Fresh.World D)
    {A : Finset V} (h : Fresh.attempt g f p x = some A) :
    g x = true ∧ f {p} x = A := by
  unfold Fresh.attempt at h
  split at h
  · rename_i h'
    exact ⟨h'.1, Option.some.inj h⟩
  · contradiction

section Timeline
variable {I : Type} [Fintype I] {D : I → Type} [∀ i, Fintype (D i)]
  {P : Fresh.Law D} {c : ℝ≥0} {p : ℝ} {S : Set I} {m : ℕ}
  (T : Timeline.Table P (reservoirGraph Z j hj) c p S m)

structure Cuts (m : ℕ) where
  a : Fin m → ℕ
  b : Fin m → ℕ
  s : Fin m → ℝ
  t : Fin m → ℝ
  u : ℝ
  o : ℝ
  v : ℝ
  leftGateBefore : ∀ i, laneExit j (a i) ≤ s i
  leftMiddle : ∀ i, s i ≤ u
  firstHalf : u ≤ o
  secondHalf : o ≤ v
  rightMiddle : ∀ i, v ≤ t i
  rightGateAfter : ∀ i, t i ≤ laneEntry j (b i)

/-- Pointwise physical interpretation of a table evaluated in a world.
Only gate soundness is needed: a conservative extra rejection is allowed. -/
structure Agreement (K : Cuts (j := j) m) (ω : Sample) (x : Fresh.World D) : Prop where
  leftGate : ∀ i : Fin m, (T.X i).gate x = true →
    ω ∈ ClockConcreteLane.forwardGate Z j (K.a i) hj
  rightGate : ∀ i : Fin m, (T.Y i).gate x = true →
    ω ∈ ClockBackwardLane.backwardGate Z j (K.b i) hj
  leftIgnition : ∀ i : Fin m,
    (T.X i).map (entrySet hj) x = forward (Z := Z) hj (laneExit j (K.a i)) (K.s i) ω (entrySet hj)
  rightIgnition : ∀ i : Fin m,
    (T.Y i).map (entrySet hj) x = backward (Z := Z) hj (K.t i) (laneEntry j (K.b i)) ω (entrySet hj)
  leftTravel : ∀ (i : Fin m) A,
    (T.A i).map A x = forward (Z := Z) hj (K.s i) K.u ω A
  leftBuffer : ∀ A, T.B.map A x = forward (Z := Z) hj K.u K.o ω A
  rightBuffer : ∀ A, T.C.map A x = forward (Z := Z) hj K.o K.v ω A
  rightTravel : ∀ (i : Fin m) A,
    (T.E i).map A x = forward (Z := Z) hj K.v (K.t i) ω A

theorem test_eq_actual (K : Cuts (j := j) m) (ω : Sample) (x : Fresh.World D)
    (h : Agreement hj T K ω x) (i l : Fin m) (A B : Finset (Reservoir j)) :
    Timeline.test T i A l B x = Dual.miss (middle (Z := Z) hj (K.s i) K.u K.o K.v (K.t l) ω A) B := by
  simp only [Timeline.test, Timeline.chain, Fresh.travel, Timeline.piece, middle,
    h.leftTravel, h.leftBuffer, h.rightBuffer, h.rightTravel]

/-- Zero Timeline failure selects corresponding first-hit trials and
supplies an actual hub-to-hub path under the physical table interpretation. -/
theorem timeline_fail_zero_path (K : Cuts (j := j) m) :
    ∀ᵐ ω ∂law Certificates.positiveRate, ∀ x : Fresh.World D,
      Agreement hj T K ω x →
      (∀ i, leftClear Z j (K.a i) ω) → (∀ l, rightClear Z j (K.b l) ω) →
      Timeline.fail T (entry j hj) x = 0 →
      ∃ i l : Fin m, ∃ k, Reach (augmented Z) (M ω) 0 (K.a i) 0 (K.b l) k := by
  have ha := ae_all_iff.2 (fun i : Fin m => ae_all_iff.2 (fun l : Fin m =>
    actual_bridge_path (Z := Z) hj (K.a i) (K.b l) (K.leftGateBefore i)
      (K.leftMiddle i) K.firstHalf K.secondHalf (K.rightMiddle l) (K.rightGateAfter l)))
  filter_upwards [ha] with ω hω
  intro x hag hleft hright hf
  obtain ⟨i,hi,l,hl,A,B,hA,hB,_,_,ht⟩ := failure_zero_witness m
    (Timeline.front T (entry j hj)) (Timeline.back T (entry j hj)) (Timeline.test T) x hf
  let i' : Fin m := ⟨i,hi⟩
  let l' : Fin m := ⟨l,hl⟩
  obtain ⟨gA,eA⟩ := attempt_some _ _ _ _ hA
  obtain ⟨gB,eB⟩ := attempt_some _ _ _ _ hB
  change (T.X i').map (entrySet hj) x = A at eA
  change (T.Y l').map (entrySet hj) x = B at eB
  rw [hag.leftIgnition i'] at eA
  rw [hag.rightIgnition l'] at eB
  change Timeline.test T i' A l' B x = 0 at ht
  rw [test_eq_actual hj T K ω x hag i' l', ← eA, ← eB] at ht
  have hn : ¬ Disjoint
      (middle (Z := Z) hj (K.s i') K.u K.o K.v (K.t l') ω
        (forward (Z := Z) hj (laneExit j (K.a i')) (K.s i') ω (entrySet hj)))
      (backward (Z := Z) hj (K.t l') (laneEntry j (K.b l')) ω (entrySet hj)) := by
    intro hd
    simp [Dual.miss, hd] at ht
  obtain ⟨k,hk⟩ := hω i' l' (hag.leftGate i' gA) (hag.rightGate l' gB)
    (hleft i') (hright l') (Finset.not_disjoint_iff.mp hn)
  exact ⟨i',l',k,hk⟩

theorem timeline_fail_binary (x : Fresh.World D) :
    Timeline.fail T (entry j hj) x = 0 ∨ Timeline.fail T (entry j hj) x = 1 := by
  unfold Timeline.fail Fresh.failure
  apply first_binary
  intro i _ A
  apply first_binary
  intro l _ B
  simp only [Timeline.test, Timeline.chain, Fresh.travel, Timeline.piece, Dual.miss]
  split <;> simp

/-- If every scheduled anchor pair fails to connect, the table records
failure (one). This is the pointwise direction needed for an upper bound
on the physical failure probability. -/
theorem actual_no_path_le_timeline (K : Cuts (j := j) m) :
    ∀ᵐ ω ∂law Certificates.positiveRate, ∀ x : Fresh.World D,
      Agreement hj T K ω x →
      (∀ i, leftClear Z j (K.a i) ω) → (∀ l, rightClear Z j (K.b l) ω) →
      (¬ ∃ i l : Fin m, ∃ k, Reach (augmented Z) (M ω) 0 (K.a i) 0 (K.b l) k) →
      Timeline.fail T (entry j hj) x = 1 := by
  filter_upwards [timeline_fail_zero_path hj T K] with ω hω
  intro x h hc hd hn
  exact (timeline_fail_binary hj T x).resolve_left (fun hf => hn (hω x h hc hd hf))

def connected (K : Cuts (j := j) m) : Set Sample :=
  {ω | ∃ i l : Fin m, ∃ k, Reach (augmented Z) (M ω) 0 (K.a i) 0 (K.b l) k}

theorem connected_measurable (K : Cuts (j := j) m) :
    MeasurableSet (connected (Z := Z) K) := by
  have he : connected (Z := Z) K =
      ⋃ i : Fin m, ⋃ l : Fin m, ⋃ k : ℕ,
        {ω | Reach (augmented Z) (M ω) 0 (K.a i) 0 (K.b l) k} := by
    ext ω
    simp [connected]
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun l =>
    MeasurableSet.iUnion fun k => InfiniteMeasurable.measurable_reach enumeration _ k 0 0
      measurable_const measurable_const

/-- Transfer an upper bound on observed-table failure to real bridge
failure on configurations whose public recovery guards are valid. -/
theorem guarded_failure_mass (K : Cuts (j := j) m) (x : Sample → Fresh.World D)
    (hagree : ∀ᵐ ω ∂law Certificates.positiveRate, Agreement hj T K ω (x ω)) :
    law Certificates.positiveRate {ω | ω ∉ connected (Z := Z) K ∧
      (∀ i, leftClear Z j (K.a i) ω) ∧ (∀ l, rightClear Z j (K.b l) ω)} ≤
    law Certificates.positiveRate {ω | Timeline.fail T (entry j hj) (x ω) = 1} := by
  apply measure_mono_ae
  filter_upwards [hagree, actual_no_path_le_timeline hj T K] with ω hag hpath
  rintro ⟨hn,hL,hR⟩
  exact hpath (x ω) hag hL hR hn

end Timeline
end
end PS.ClockBridgePathSound
