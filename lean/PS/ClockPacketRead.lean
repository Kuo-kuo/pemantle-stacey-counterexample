import PS.TimelineGrid
import PS.ClockShiftedWord

/-! Read a physical gate from the same word packets used for reservoir maps.
Each elementary cell has actual path convention (left,right]; its
deterministic index and tag are still those of TimelineGrid.Cell. -/
namespace PS.ClockPacketRead
open Set Finset MeasureTheory Filter ClockSpace ClockShiftedWord TimelineGrid
open scoped NNReal ENNReal Classical
noncomputable section

theorem succ_bounded {B : Finset ℝ} {p q i : Cell B} (hi : i ∈ cells B p q) :
    i.val+1 < B.card := by
  have h := (mem_cells.mp hi).2
  change i.val < q.val at h
  have hq := q.isLt
  omega

theorem cell_end_le {B : Finset ℝ} {p q i : Cell B} (hi : i ∈ cells B p q) :
    atNat B (i.val+1) ≤ time B q := by
  have ht := succ_bounded hi
  rw [show atNat B (i.val+1) = time B ⟨i.val+1,ht⟩ from atNat_cell B (⟨i.val+1,ht⟩ : Cell B)]
  exact (time_strict B).monotone ((mem_cells.mp hi).2)

theorem covers_time_right {B : Finset ℝ} {p q : Cell B} {x : ℝ}
    (hp : time B p < x) (hq : x ≤ time B q) :
    ∃! i : Cell B, i ∈ cells B p q ∧ time B i < x ∧ x ≤ atNat B (i.val+1) := by
  let E : Finset (Cell B) := univ.filter fun i => i ∈ cells B p q ∧ time B i < x
  have hE : E.Nonempty := by
    refine ⟨p,mem_filter.mpr ⟨mem_univ _,mem_cells_time.mpr ⟨le_rfl,hp.trans_le hq⟩,hp⟩⟩
  let i := E.max' hE
  have hi := max'_mem E hE
  have hiC : i ∈ cells B p q := (mem_filter.mp hi).2.1
  have hiL : time B i < x := (mem_filter.mp hi).2.2
  have hiQ := succ_bounded hiC
  let k : Cell B := ⟨i.val+1,hiQ⟩
  have hik : i < k := Nat.lt_succ_self _
  have hR : x ≤ atNat B (i.val+1) := by
    rw [show atNat B (i.val+1) = time B k from atNat_cell _ k]
    by_contra hn
    have hk := lt_of_not_ge hn
    have hkE : k ∈ E := mem_filter.mpr ⟨mem_univ _,
      mem_cells_time.mpr ⟨(mem_cells_time.mp hiC).1.trans ((time_strict B).monotone hik.le),
        hk.trans_le hq⟩,hk⟩
    exact (not_lt_of_ge (le_max' _ _ hkE)) hik
  refine ⟨i,⟨hiC,hiL,hR⟩,?_⟩
  intro j hj
  have hjE : j ∈ E := mem_filter.mpr ⟨mem_univ _,hj.1,hj.2.1⟩
  have hji : j ≤ i := le_max' _ _ hjE
  apply le_antisymm hji
  apply le_of_not_gt
  intro hn
  have hlt : j.val < i.val := hn
  have hj0 : j.val+1 < B.card := by have := i.isLt; omega
  have hle : atNat B (j.val+1) ≤ time B i := by
    rw [show atNat B (j.val+1) = time B ⟨j.val+1,hj0⟩ from atNat_cell B (⟨j.val+1,hj0⟩ : Cell B)]
    exact (time_strict B).monotone hlt
  exact (not_lt_of_ge (hj.2.2.trans hle)) hiL

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The label bit is read from the packet, so the same word can also be
folded to give a reservoir map without adding an independent gate. -/
def packetHas (labels : I → Clock) (s t : ℝ) (a : I) (ω : Sample) : Bool :=
  decide (a ∈ (windowWord labels s t ω).map Prod.snd)

theorem packetHas_iff (r : ℝ≥0) (labels : I → Clock) (hinj : Function.Injective labels)
    {s t : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ ω ∂law r, ∀ a, packetHas labels s t a ω = true ↔
      ∃ k, mark (labels a) k ω ∈ Ioc s t := by
  filter_upwards [ae_windowWord r labels hinj (t := t) hs] with ω hw
  intro a
  simp only [packetHas,decide_eq_true_eq,List.mem_map]
  constructor
  · rintro ⟨⟨x,b⟩,h,he⟩
    change b = a at he
    subst b
    have hx := hw.2.1 _ h
    obtain ⟨k,hk⟩ := (hw.2.2 x a hx).mp h
    change mark (labels a) k ω = x at hk
    exact ⟨k,by rw [hk]; exact hx⟩
  · rintro ⟨k,hk⟩
    refine ⟨(mark (labels a) k ω,a),?_ ,rfl⟩
    exact (hw.2.2 _ a hk).mpr ⟨k,rfl⟩

/-- All count-zero tests over coarser windows can be obtained by reading
label bits of their persistent elementary word packets. -/
theorem actual_packet_union (r : ℝ≥0) (labels : I → Clock) (hinj : Function.Injective labels)
    (B : Finset ℝ) (hB : ∀ x ∈ B, 0 ≤ x) :
    ∀ᵐ ω ∂law r, ∀ (p q : Cell B) (a : I),
      (∃ k, mark (labels a) k ω ∈ Ioc (time B p) (time B q)) ↔
        ∃ i ∈ cells B p q, packetHas labels (time B i) (atNat B (i.val+1)) a ω = true := by
  have ha := ae_all_iff.2 (fun i : Cell B =>
    packetHas_iff r labels hinj (t := atNat B (i.val+1)) (hB _ (time_mem B i)))
  filter_upwards [ha] with ω hω
  intro p q a
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨i,hi,_⟩ := covers_time_right hk.1 hk.2
    exact ⟨i,hi.1,(hω i a).mpr ⟨k,hi.2⟩⟩
  · rintro ⟨i,hi,hm⟩
    obtain ⟨k,hk⟩ := (hω i a).mp hm
    exact ⟨k,⟨(mem_cells_time.mp hi).1.trans_lt hk.1,hk.2.trans (cell_end_le hi)⟩⟩

end
end PS.ClockPacketRead
