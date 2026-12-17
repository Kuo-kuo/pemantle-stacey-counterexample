import PS.ClockCountSum
import PS.ClockNoTies

/-! Counts of actual timed marks, not just indicators of nonempty windows. -/
namespace PS.ClockCountCard
open ClockSpace ClockShortNoArrow ClockCountSum ClockSplitMeasure ClockNoTies
open MeasureTheory Finset Set
open scoped NNReal ENNReal Classical
noncomputable section

def indices (a : Clock) (s t : ℝ) (N : ℕ) (ω : Sample) : Finset ℕ :=
  (range N).biUnion fun j =>
    (hits (sectionSet s t j) (ω (a,j)).1 (ω (a,j)).2).image (Nat.pair j)

theorem indices_card (a : Clock) (s t : ℝ) (N : ℕ) (ω : Sample) :
    (indices a s t N ω).card =
      ∑ j ∈ range N, (hits (sectionSet s t j) (ω (a,j)).1 (ω (a,j)).2).card := by
  rw [indices, Finset.card_biUnion]
  · apply sum_congr rfl
    intro j _
    apply Finset.card_image_of_injective
    intro k l h
    exact congrArg Prod.snd (by simpa only [Nat.unpair_pair] using congrArg Nat.unpair h)
  · intro j _ l _ hne
    apply Finset.disjoint_left.mpr
    intro i hi hl
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨q,_,he⟩ := Finset.mem_image.mp hl
    exact hne (congrArg Prod.fst (by simpa only [Nat.unpair_pair] using congrArg Nat.unpair he)).symm

theorem indices_iff {ω : Sample}
    (hω : ∀ (i : Clock × ℕ) (k : ℕ), (ω i).2 k ∈ Ioo (0:ℝ) 1)
    {a : Clock} {s t : ℝ} (hs : 0 ≤ s) {N : ℕ} (ht : t ≤ N) (i : ℕ) :
    i ∈ indices a s t N ω ↔ mark a i ω ∈ Ioc s t := by
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hk,hwin⟩ := Finset.mem_filter.mp hk
    have hact := Finset.mem_range.mp hk
    rw [show mark a (Nat.pair j k) ω = (j:ℝ)+(ω (a,j)).2 k by simp [mark,Nat.unpair_pair,hact]]
    exact ⟨by linarith [hwin.1], by linarith [hwin.2]⟩
  · intro hi
    have hne : mark a i ω ≠ 0 := ne_of_gt (hs.trans_lt hi.1)
    have hact := nonzero_active (ai := (a,i)) hne
    have he := active_mark_absolute ω (a,i) hact
    change mark a i ω = (i.unpair.1:ℝ)+(ω (a,i.unpair.1)).2 i.unpair.2 at he
    have hlt : i.unpair.1 < N := by
      have hp := (hω (a,i.unpair.1) i.unpair.2).1
      have hl : (i.unpair.1:ℝ) < N := by linarith [hi.2]
      exact_mod_cast hl
    have hwin : (ω (a,i.unpair.1)).2 i.unpair.2 ∈ sectionSet s t i.unpair.1 := by
      exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨i.unpair.1,Finset.mem_range.mpr hlt,Finset.mem_image.mpr
      ⟨i.unpair.2,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hact,hwin⟩,Nat.pair_unpair i⟩⟩

theorem ncard_marks_eq_indices {ω : Sample}
    (hω : ∀ (i : Clock × ℕ) (k : ℕ), (ω i).2 k ∈ Ioo (0:ℝ) 1)
    (hinj : Set.InjOn (fun ai : Clock × ℕ => mark ai.1 ai.2 ω) {ai | active ω ai})
    {a : Clock} {s t : ℝ} (hs : 0 ≤ s) {N : ℕ} (ht : t ≤ N) :
    ((Set.range fun i => mark a i ω) ∩ Ioc s t).ncard =
      (indices a s t N ω).card := by
  have he : ((Set.range fun i => mark a i ω) ∩ Ioc s t) =
      (fun i => mark a i ω) '' (↑(indices a s t N ω) : Set ℕ) := by
    ext z
    constructor
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact ⟨i, (indices_iff hω hs ht i).2 hi,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩, (indices_iff hω hs ht i).1 hi⟩
  have hact (i : ℕ) (hi : i ∈ indices a s t N ω) : active ω (a,i) :=
    nonzero_active (ai := (a,i)) (ne_of_gt (hs.trans_lt ((indices_iff hω hs ht i).1 hi).1))
  have hinj' : Set.InjOn (fun i => mark a i ω) (↑(indices a s t N ω) : Set ℕ) :=
    fun i hi j hj hij => congrArg Prod.snd (hinj (hact i hi) (hact j hj) hij)
  rw [he, Set.ncard_image_of_injOn hinj', Set.ncard_coe_Finset]

section
variable {J : Type} [Fintype J] [DecidableEq J]
variable {c : J → Clock} {s t : J → ℝ}

theorem local_window_card
    (hd : ∀ j k, j ≠ k → c j = c k → Disjoint (Ioc (s j) (t j)) (Ioc (s k) (t k)))
    (j : J) (i : ℕ) (w : Cell) :
    allCounts (windowLabel c s t (c j,i)) w (some j) =
      (hits (sectionSet (s j) (t j) i) w.1 w.2).card := by
  unfold allCounts ClockAssignment.count hits
  apply Finset.card_bij (fun (k : Fin w.1) _ => (k:ℕ))
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt,
      (windowLabel_some hd (c j,i) (w.2 k) j).1 (Finset.mem_filter.mp hk).2 |>.2⟩
  · intro a _ b _ h
    exact Fin.ext h
  · intro k hk
    obtain ⟨hk,hw⟩ := Finset.mem_filter.mp hk
    let i' : Fin w.1 := ⟨k,Finset.mem_range.mp hk⟩
    exact ⟨i',Finset.mem_filter.mpr ⟨mem_univ _,(windowLabel_some hd (c j,i) _ j).2 ⟨rfl,hw⟩⟩,rfl⟩

theorem windowCounts_card
    (hd : ∀ j k, j ≠ k → c j = c k → Disjoint (Ioc (s j) (t j)) (Ioc (s k) (t k)))
    (N : ℕ) (j : J) (hs : 0 ≤ s j) (ht : t j ≤ N) {ω : Sample}
    (hω : ∀ (i : Clock × ℕ) (k : ℕ), (ω i).2 k ∈ Ioo (0:ℝ) 1)
    (hinj : Set.InjOn (fun ai : Clock × ℕ => mark ai.1 ai.2 ω) {ai | active ω ai}) :
    windowCounts c s t N j ω = ((Set.range fun i => mark (c j) i ω) ∩ Ioc (s j) (t j)).ncard := by
  rw [ncard_marks_eq_indices hω hinj hs ht, indices_card]
  unfold windowCounts windowBins
  rw [Finset.sum_image (fun _ _ _ _ h => congrArg (fun z : (Clock × ℕ) × Option J => z.1.2) h)]
  apply Finset.sum_congr rfl
  exact fun i _ => local_window_card hd j i _

theorem ae_soundCount_card
    (hd : ∀ j k, j ≠ k → c j = c k → Disjoint (Ioc (s j) (t j)) (Ioc (s k) (t k)))
    (r : ℝ≥0) (N : ℕ) (hs : ∀ j, 0 ≤ s j) (ht : ∀ j, t j ≤ N) :
    ∀ᵐ ω ∂law r, ∀ j,
      soundCount c s t N j ω = ((Set.range fun i => mark (c j) i ω) ∩ Ioc (s j) (t j)).ncard := by
  have hf : ∀ᵐ ω ∂law r, ∀ j, windowCounts c s t N j ω = soundCount c s t N j ω :=
    ae_all_iff.2 (fun j => soundCount_ae hd r N j (hs j) (ht j))
  filter_upwards [all_locations_inside r, active_marks_injective_ae r, hf] with ω hω hinj h
  intro j
  rw [← h j]
  exact windowCounts_card hd N j (hs j) (ht j) hω hinj

end
end
end PS.ClockCountCard
