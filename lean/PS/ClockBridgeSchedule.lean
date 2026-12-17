import PS.Packing
import PS.Count

/-! The relative windows used by Timeline fit the actual order of left
and right anchor scans. The durations are defined using successful-trial
endpoints, not by re-centering or independently resampling marks. -/
namespace PS.ClockBridgeSchedule
open Real Finset
open scoped NNReal Classical
noncomputable section

structure Cuts (m : ℕ) where
  low : ℝ
  high : ℝ
  center : ℝ
  width : ℝ≥0
  buffer : ℝ≥0
  front : Fin m → ℝ
  back : Fin m → ℝ
  front_low : ∀ i, low ≤ front i
  back_high : ∀ i, back i ≤ high
  front_room : ∀ i, front i + width + buffer ≤ center
  back_room : ∀ i, center + buffer + width ≤ back i
  front_gap : ∀ i j, i < j → front i + width ≤ front j
  back_gap : ∀ i j, i < j → back j + width ≤ back i

variable {m : ℕ} (S : Cuts m)

def frontEnd (i : Fin m) : ℝ := S.front i + S.width
def backStart (i : Fin m) : ℝ := S.back i - S.width

def before (i : Fin m) : ℝ≥0 :=
  ⟨S.center - S.buffer - frontEnd S i, by unfold frontEnd; linarith [S.front_room i]⟩

def after (i : Fin m) : ℝ≥0 :=
  ⟨backStart S i - S.center - S.buffer, by unfold backStart; linarith [S.back_room i]⟩

theorem front_end_eq (i : Fin m) :
    S.center - S.buffer - before S i = frontEnd S i := by
  change S.center - (S.buffer:ℝ) - (S.center - S.buffer - frontEnd S i) = _
  ring

theorem back_start_eq (i : Fin m) :
    S.center + S.buffer + after S i = backStart S i := by
  change S.center + (S.buffer:ℝ) + (backStart S i - S.center - S.buffer) = _
  ring

theorem before_order {i j : Fin m} (h : i < j) :
    (before S j : ℝ) + S.width ≤ before S i := by
  change S.center - S.buffer - frontEnd S j + S.width ≤
    S.center - S.buffer - frontEnd S i
  unfold frontEnd
  linarith [S.front_gap i j h]

theorem after_order {i j : Fin m} (h : i < j) :
    (after S j : ℝ) + S.width ≤ after S i := by
  change backStart S j - S.center - S.buffer + S.width ≤
    backStart S i - S.center - S.buffer
  unfold backStart
  linarith [S.back_gap i j h]

theorem before_bound (i : Fin m) :
    (before S i : ℝ) ≤ S.center - S.low := by
  change S.center - S.buffer - frontEnd S i ≤ S.center - S.low
  unfold frontEnd
  linarith [S.front_low i,NNReal.coe_nonneg S.width,NNReal.coe_nonneg S.buffer]

theorem after_bound (i : Fin m) :
    (after S i : ℝ) ≤ S.high - S.center := by
  change backStart S i - S.center - S.buffer ≤ S.high - S.center
  unfold backStart
  linarith [S.back_high i,NNReal.coe_nonneg S.width,NNReal.coe_nonneg S.buffer]

theorem exact_left_region (i : Fin m) :
    (S.center-S.buffer-before S i-(S.width:ℝ)) = S.front i := by
  rw [front_end_eq S]
  unfold frontEnd
  ring

theorem exact_right_region (i : Fin m) :
    (S.center+S.buffer+after S i+(S.width:ℝ)) = S.back i := by
  rw [back_start_eq S]
  unfold backStart
  ring

theorem separated_regions (i j : Fin m) :
    Disjoint (Set.Ioc (S.front i) (frontEnd S i)) (Set.Ioc (backStart S j) (S.back j)) := by
  apply Set.disjoint_left.mpr
  intro z hl hr
  have hd : frontEnd S i ≤ backStart S j := by
    unfold frontEnd backStart
    linarith [S.front_room i,S.back_room j,NNReal.coe_nonneg S.buffer]
  exact (not_lt_of_ge (hl.2.trans hd)) hr.1

/-- The arithmetic needed by an actual trial: the small positive departure
annulus, plus the private arm and ignition, fits the deterministic gap
and leaves one full middle buffer at both ends of a guarded anchor. -/
theorem physical_slack (n : ℕ) (a : ℝ≥0) (ha : (a:ℝ) ≤ 1) :
    let duration := (a:ℝ) + 10*(n:ℝ) + 8*(Scale.mass n:ℝ)
    duration ≤ (Count.gap n:ℝ) ∧
      Real.exp n + duration ≤ (Packing.marginSlots n:ℝ) := by
  dsimp only
  constructor
  · unfold Count.gap
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) n, Nat.cast_nonneg (α:=ℝ) (Scale.mass n)]
  · unfold Packing.marginSlots
    have h := Nat.le_ceil (2*Real.exp n + 40*(n:ℝ) + 32*(Scale.mass n:ℝ) + 10)
    linarith [Real.exp_nonneg (n:ℝ), Nat.cast_nonneg (α:=ℝ) n, Nat.cast_nonneg (α:=ℝ) (Scale.mass n)]

end
end PS.ClockBridgeSchedule
