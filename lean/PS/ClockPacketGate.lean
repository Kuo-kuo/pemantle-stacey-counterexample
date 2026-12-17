import PS.ClockPacketRead
import PS.ClockCountSum

/-! Compile all gate tests into finite observations of the elementary word
packets of one common partition. A coarse gate reads its constituent
packets; overlapping candidate gates share exactly those observations. -/
namespace PS.ClockPacketGate
open Set Finset MeasureTheory ProbabilityTheory
open ClockSpace ClockShiftedWord ClockPacketRead ClockCountSum TimelineGrid
open scoped NNReal ENNReal Classical
noncomputable section

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
variable {B : Finset ℝ} {D : Cell B → Type}

def packetSupport (labels : I → Clock) (B : Finset ℝ) (i : Cell B) (ω : Sample) : Finset I :=
  ((windowWord labels (time B i) (atNat B (i.val+1)) ω).map Prod.snd).toFinset

def hasOn (support : ∀ i : Cell B, D i → Finset I)
    (p q : Cell B) (a : I) (x : Fresh.World D) : Bool :=
  decide (∃ i ∈ cells B p q, a ∈ support i (x i))

def readGate (support : ∀ i : Cell B, D i → Finset I)
    (p q : C → Cell B) (a : C → I) (empty : C → Bool) (x : Fresh.World D) : Bool :=
  decide (∀ v, (!(hasOn support (p v) (q v) (a v) x)) == empty v)

theorem hasOn_reads (support : ∀ i : Cell B, D i → Finset I)
    (p q : Cell B) (a : I) {R : Set (Cell B)}
    (hR : ∀ i ∈ cells B p q, i ∈ R) :
    Fresh.Reads R (hasOn support p q a) := by
  intro x y h
  unfold hasOn
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor <;> rintro ⟨i,hi,ha⟩ <;>
    exact ⟨i,hi,by simp_all only [h i (hR i hi)]⟩

theorem gate_reads (support : ∀ i : Cell B, D i → Finset I)
    (p q : C → Cell B) (a : C → I) (empty : C → Bool) {R : Set (Cell B)}
    (hR : ∀ v i, i ∈ cells B (p v) (q v) → i ∈ R) :
    Fresh.Reads R (readGate support p q a empty) := by
  intro x y h
  unfold readGate
  have he (v : C) := hasOn_reads support (p v) (q v) (a v) (hR v) x y h
  simp_rw [he]

theorem actual_hasOn (r : ℝ≥0) (labels : I → Clock) (hinj : Function.Injective labels)
    (B : Finset ℝ) (hB : ∀ x ∈ B, 0 ≤ x) :
    ∀ᵐ ω ∂law r, ∀ (p q : Cell B) (a : I),
      hasOn (fun _ => id) p q a (fun i => packetSupport labels B i ω) = true ↔
        ∃ k, mark (labels a) k ω ∈ Ioc (time B p) (time B q) := by
  filter_upwards [actual_packet_union r labels hinj B hB] with ω hω
  intro p q a
  rw [hω p q a]
  simp [hasOn, packetSupport, packetHas]

theorem actual_gate (r : ℝ≥0) (labels : I → Clock) (hinj : Function.Injective labels)
    (B : Finset ℝ) (hB : ∀ x ∈ B, 0 ≤ x)
    (p q : C → Cell B) (a : C → I) (empty : C → Bool) (N : ℕ) :
    ∀ᵐ ω ∂law r, readGate (fun _ => id) p q a empty (fun i => packetSupport labels B i ω) = true ↔
      ∀ v, Certificates.bit (empty v)
        (soundCount (labels ∘ a) (time B ∘ p) (time B ∘ q) N v ω) = true := by
  filter_upwards [actual_hasOn r labels hinj B hB] with ω hω
  unfold readGate
  rw [decide_eq_true_eq]
  have hh (v : C) : (!(hasOn (fun _ => id) (p v) (q v) (a v) (fun i => packetSupport labels B i ω))) =
      decide (soundCount (labels ∘ a) (time B ∘ p) (time B ∘ q) N v ω = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true',decide_eq_true_eq,soundCount_zero]
    simp only [Function.comp_apply]
    rw [← hω (p v) (q v) (a v)]
    exact Bool.eq_false_iff
  simp_rw [hh,Certificates.bit]

end
end PS.ClockPacketGate
