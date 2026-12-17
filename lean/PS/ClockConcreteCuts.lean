import PS.ClockBridgeSchedule
import PS.ClockConcreteSafety
import PS.Timeline
import PS.ClockBridgePathSound

/-! Guarded scans in distinct child blocks supply exact physical endpoints
for the relative Timeline lengths. This module supplies no clock-law assumptions. -/
namespace PS.ClockConcreteCuts
open Recurrence ClockBridgeSchedule ClockConcreteSafety
open scoped NNReal
noncomputable section

def duration (j : ℕ) (h3 : 3 ≤ j) : ℝ≥0 :=
  ⟨radius (j+1) + 10 * (Count.level (j+1):ℝ) + 8 * (Scale.mass (Count.level (j+1)):ℝ),
    add_nonneg (add_nonneg (radius_range (by omega)).1 (by positivity)) (by positivity)⟩

theorem duration_slack (j : ℕ) (h3 : 3 ≤ j) :
    (duration j h3 : ℝ) ≤ (Count.gap (Count.level (j+1)):ℝ) ∧
    Real.exp (Count.level (j+1)) + duration j h3 ≤
      (Packing.marginSlots (Count.level (j+1)):ℝ) := by
  exact physical_slack (Count.level (j+1)) ⟨radius (j+1),(radius_range (by omega)).1⟩
    ((radius_range (by omega)).2.trans (by norm_num))

def St (j r : ℕ) (a : Fin (B (j+1))) := Hierarchy.childId j r a * L j
abbrev M (j : ℕ) := Count.attempts (j+1) (Count.level (j+1)) (L j)
abbrev W (j : ℕ) := Packing.marginSlots (Count.level (j+1))

theorem starts_order {j r : ℕ} {a b : Fin (B (j+1))} (hab : a < b) :
    St j r a + L j ≤ St j r b := by
  have h : Hierarchy.childId j r a + 1 ≤ Hierarchy.childId j r b := by
    unfold Hierarchy.childId
    have : a.val < b.val := hab
    omega
  simpa [St,Nat.add_mul] using Nat.mul_le_mul_right (L j) h

theorem starts_lower (j r : ℕ) (a : Fin (B (j+1))) :
    r * L (j+1) ≤ St j r a := by
  rw [L, ← Nat.mul_assoc, St, Hierarchy.childId]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem ends_upper (j r : ℕ) (a : Fin (B (j+1))) :
    St j r a + L j ≤ (r+1) * L (j+1) := by
  have h : Hierarchy.childId j r a + 1 ≤ (r+1) * B (j+1) := by
    rw [Hierarchy.childId,Nat.add_mul,Nat.one_mul]
    have := a.isLt
    omega
  simpa [St,L,Nat.add_mul,Nat.mul_assoc] using Nat.mul_le_mul_right (L j) h

def concreteCuts {j r : ℕ} (h3 : 3 ≤ j) {a b : Fin (B (j+1))} (hab : a < b)
    (f g : Fin (M j) → ℕ)
    (hf : ∀ i, St j r a + W j ≤ f i ∧ f i + W j < St j r a + L j)
    (hg : ∀ i, St j r b + W j ≤ g i ∧ g i + W j < St j r b + L j)
    (hfg : ∀ i k, i < k → f i + Count.gap (Count.level (j+1)) ≤ f k)
    (hgg : ∀ i k, i < k → g k + Count.gap (Count.level (j+1)) ≤ g i) : Cuts (M j) where
  low := r * L (j+1)
  high := (r+1) * L (j+1)
  center := (St j r a + L j:ℕ)
  width := duration j h3
  buffer := ⟨Real.exp (Count.level (j+1)),Real.exp_nonneg _⟩
  front i := f i
  back i := g i
  front_low i := by exact_mod_cast (starts_lower j r a).trans ((hf i).1.trans' (Nat.le_add_right _ _))
  back_high i := by
    exact_mod_cast ((Nat.le_add_right (g i) (W j)).trans (hg i).2.le).trans (ends_upper j r b)
  front_room i := by
    have h : (f i:ℝ) + W j ≤ (St j r a + L j:ℕ) := by exact_mod_cast (hf i).2.le
    simp only [NNReal.coe_mk]
    linarith [(duration_slack j h3).2]
  back_room i := by
    have h : ((St j r a + L j:ℕ):ℝ) + W j ≤ g i := by
      exact_mod_cast (Nat.add_le_add_right (starts_order hab) (W j)).trans (hg i).1
    simp only [NNReal.coe_mk]
    linarith [(duration_slack j h3).2]
  front_gap i k h := by
    have he : (f i:ℝ) + Count.gap (Count.level (j+1)) ≤ f k := by exact_mod_cast hfg i k h
    linarith [(duration_slack j h3).1]
  back_gap i k h := by
    have he : (g k:ℝ) + Count.gap (Count.level (j+1)) ≤ g i := by exact_mod_cast hgg i k h
    linarith [(duration_slack j h3).1]

/-- Timeline indexes all natural numbers; values outside the actual scan
are inert defaults, and no scan-order claim is made for those values. -/
def timeBefore {m : ℕ} (S : Cuts m) (i : ℕ) : ℝ≥0 :=
  if h : i < m then before S ⟨i,h⟩ else 0

def timeAfter {m : ℕ} (S : Cuts m) (i : ℕ) : ℝ≥0 :=
  if h : i < m then after S ⟨i,h⟩ else 0

theorem timeBefore_lt {m : ℕ} (S : Cuts m) {i k : ℕ} (hik : i < k) (hk : k < m) :
    (timeBefore S k : ℝ) + S.width ≤ timeBefore S i := by
  simp only [timeBefore, dif_pos hk, dif_pos (hik.trans hk)]
  exact before_order S (show (⟨i,hik.trans hk⟩ : Fin m) < ⟨k,hk⟩ from hik)

theorem timeAfter_lt {m : ℕ} (S : Cuts m) {i k : ℕ} (hik : i < k) (hk : k < m) :
    (timeAfter S k : ℝ) + S.width ≤ timeAfter S i := by
  simp only [timeAfter, dif_pos hk, dif_pos (hik.trans hk)]
  exact after_order S (show (⟨i,hik.trans hk⟩ : Fin m) < ⟨k,hk⟩ from hik)

theorem translated_left {m : ℕ} (S : Cuts m) {i : ℕ} (hi : i < m) :
    S.center - S.buffer - timeBefore S i - S.width = S.front ⟨i,hi⟩ := by
  simpa only [timeBefore,dif_pos hi] using exact_left_region S ⟨i,hi⟩

theorem translated_right {m : ℕ} (S : Cuts m) {i : ℕ} (hi : i < m) :
    S.center + S.buffer + timeAfter S i + S.width = S.back ⟨i,hi⟩ := by
  simpa only [timeAfter,dif_pos hi] using exact_right_region S ⟨i,hi⟩

theorem actual_pair_cuts (Z : ℕ) {J j r : ℕ} (hJ : 14000 ≤ J) (hj : J ≤ j)
    (C : Hierarchy.Children j) (ω : ClockSpace.Sample)
    (hsub : ∀ a, Hierarchy.anchors (C a) ⊆ Hierarchy.interval j (Hierarchy.childId j r a))
    (hsize : ∀ a, C a ≠ none → Union.floorCount J j ≤ (Hierarchy.anchors (C a)).card)
    {a b : Fin (B (j+1))} (hab : a < b) (ha : C a ≠ none) (hb : C b ≠ none)
    (hua : ω ∉ HierarchyUniform.hazard (childUnsafe Z) j r a)
    (hub : ω ∉ HierarchyUniform.hazard (childUnsafe Z) j r b) :
    ∃ (f g : Fin (Timeline.count (j+1)) → ℕ) (S : Cuts (Timeline.count (j+1))),
      (∀ i, f i ∈ Packing.slice (Hierarchy.anchors (C a))
          ((Hierarchy.anchors (C a)).card-trim j) (trim j) ∧ Clean Z (j+1) ω (f i)) ∧
      (∀ i, g i ∈ Packing.slice (Hierarchy.anchors (C b)) 0 (trim j) ∧ Clean Z (j+1) ω (g i)) ∧
      S.center = (St j r a + L j:ℕ) ∧
      S.width = duration j (by omega) ∧
      (S.buffer:ℝ) = Real.exp (Count.level (j+1)) ∧
      (∀ i, S.front i = f i ∧ S.back i = g i) ∧
      (∀ i, (before S i:ℝ) ≤ L (j+1) ∧ (after S i:ℝ) ≤ L (j+1)) ∧
      (∀ i, r * L (j+1) < f i ∧ r * L (j+1) < g i) := by
  obtain ⟨f,g,hf,hg,hfg,hgg,_⟩ :=
    actual_guarded_scans Z hJ hj C ω hsub hsize hab ha hb hua hub
  change ∃ (f g : Fin (M j) → ℕ) (S : Cuts (M j)), _
  let S := concreteCuts (show 3 ≤ j by omega) hab f g
    (fun i => (hf i).2.2) (fun i => (hg i).2.2) hfg hgg
  refine ⟨f,g,S,fun i => ⟨(hf i).1,(hf i).2.1⟩,
    fun i => ⟨(hg i).1,(hg i).2.1⟩,rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩,?_,?_⟩
  swap
  · intro i
    have hp : 0 < W j := Nat.ceil_pos.mpr (by positivity)
    have hf0 := (hf i).2.2.1
    have hg0 := (hg i).2.2.1
    have hl := starts_lower j r a
    have hr := starts_lower j r b
    simp only [St] at hl hr
    change 0 < Packing.marginSlots (Count.level (j+1)) at hp
    omega
  have hlow : (r * L (j+1):ℝ) ≤ ((St j r a + L j:ℕ):ℝ) := by
    exact_mod_cast (starts_lower j r a).trans (Nat.le_add_right _ _)
  have hhigh : ((St j r a + L j:ℕ):ℝ) ≤ (r+1) * L (j+1) := by
    exact_mod_cast ends_upper j r a
  intro i
  have h₁ := before_bound S i
  have h₂ := after_bound S i
  change (before S i:ℝ) ≤ ((St j r a + L j:ℕ):ℝ) - r * L (j+1) at h₁
  change (after S i:ℝ) ≤ (r+1) * L (j+1) - ((St j r a + L j:ℕ):ℝ) at h₂
  constructor <;> linarith

theorem radius_agrees (j : ℕ) :
    ClockConcreteSafety.radius (j+1) = Certificates.radius j := by
  simp [ClockConcreteSafety.radius,Certificates.radius]

theorem clean_agrees (Z j : ℕ) (ω : ClockSpace.Sample) (a : ℕ)
    (h : Clean Z (j+1) ω a) :
    ClockBridgePathSound.leftClear Z (j+1) a ω ∧
      ClockBridgePathSound.rightClear Z (j+1) a ω := by
  change _ ∧ _ at h
  simp only [radius_agrees] at h
  have hr := Certificates.radius_nonneg j
  constructor
  · unfold ClockBridgePathSound.leftClear
    simp only [Nat.add_sub_cancel]
    refine ⟨?_,fun k hk => ?_⟩
    · exact fun t ht ht' => h.1 t ht ⟨by linarith [ht'.1], ht'.2⟩
    · exact fun t ht ht' => h.2 k hk t ht ⟨by linarith [ht'.1], ht'.2⟩
  · unfold ClockBridgePathSound.rightClear
    simp only [Nat.add_sub_cancel]
    refine ⟨?_,fun k hk => ?_⟩
    · exact fun t ht ht' => h.1 t ht ⟨ht'.1, by linarith [ht'.2]⟩
    · exact fun t ht ht' => h.2 k hk t ht ⟨ht'.1, by linarith [ht'.2]⟩

theorem ignition_lengths {j m : ℕ} (h3 : 3 ≤ j) (S : Cuts m)
    (hw : S.width = duration j h3) (a b : Fin m → ℕ)
    (ha : ∀ i, S.front i = a i) (hb : ∀ i, S.back i = b i) (i : Fin m) :
    frontEnd S i - ClockBridgePathSound.laneExit (j+1) (a i) =
        8 * (Scale.mass (Count.level (j+1)):ℝ) ∧
    ClockBridgePathSound.laneEntry (j+1) (b i) - backStart S i =
        8 * (Scale.mass (Count.level (j+1)):ℝ) := by
  constructor
  · unfold frontEnd ClockBridgePathSound.laneExit
    rw [hw,ha i]
    simp [duration,radius_agrees]
    ring
  · unfold backStart ClockBridgePathSound.laneEntry
    rw [hw,hb i]
    simp [duration,radius_agrees]
    ring

def pathCuts {j m : ℕ} (h3 : 3 ≤ j) (S : Cuts m)
    (hw : S.width = duration j h3) (a b : Fin m → ℕ)
    (ha : ∀ i, S.front i = a i) (hb : ∀ i, S.back i = b i) :
    ClockBridgePathSound.Cuts (j := j+1) m where
  a := a
  b := b
  s := frontEnd S
  t := backStart S
  u := S.center - S.buffer
  o := S.center
  v := S.center + S.buffer
  leftGateBefore i := by
    have he := (ignition_lengths h3 S hw a b ha hb i).1
    have hn : (0:ℝ) ≤ 8 * (Scale.mass (Count.level (j+1)):ℝ) := by positivity
    linarith
  leftMiddle i := by unfold frontEnd; linarith [S.front_room i]
  firstHalf := by linarith [NNReal.coe_nonneg S.buffer]
  secondHalf := by linarith [NNReal.coe_nonneg S.buffer]
  rightMiddle i := by unfold backStart; linarith [S.back_room i]
  rightGateAfter i := by
    have he := (ignition_lengths h3 S hw a b ha hb i).2
    have hn : (0:ℝ) ≤ 8 * (Scale.mass (Count.level (j+1)):ℝ) := by positivity
    linarith

end
end PS.ClockConcreteCuts
