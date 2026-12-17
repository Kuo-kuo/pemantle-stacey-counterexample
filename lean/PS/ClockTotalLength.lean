import PS.ClockCountCard

/-! The actual schedule length is the sum of the independent channel counts. -/
namespace PS.ClockTotalLength
open Set Finset MeasureTheory ProbabilityTheory ClockSpace ClockCountSum ClockCountCard
open scoped NNReal ENNReal Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem fiberCard (ω : Sample) (labels : I → Clock) (t : ℝ)
    (w : List (ℝ × I)) (hwin : ∀ p ∈ w, p.1 ∈ Ioc (0:ℝ) t)
    (hex : ∀ x i, x ∈ Ioc (0:ℝ) t →
      ((x,i) ∈ w ↔ x ∈ Set.range (fun k => mark (labels i) k ω))) (i : I) :
    (w.toFinset.filter fun p => p.2 = i).card =
      ((Set.range fun k => mark (labels i) k ω) ∩ Ioc (0:ℝ) t).ncard := by
  let S := w.toFinset.filter fun p => p.2 = i
  have he : ↑(S.image Prod.fst) = ((Set.range fun k => mark (labels i) k ω) ∩ Ioc (0:ℝ) t) := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hp,hi⟩ := Finset.mem_filter.mp hp
      have hpw := List.mem_toFinset.mp hp
      have ht := hwin p hpw
      have heq : (p.1,i) = p := Prod.ext rfl hi.symm
      exact ⟨(hex p.1 i ht).1 (by rwa [heq]),ht⟩
    · intro hx
      exact Finset.mem_image.mpr ⟨(x,i),Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((hex x i hx.2).2 hx.1),rfl⟩,rfl⟩
  have hi : Set.InjOn Prod.fst (↑S : Set (ℝ × I)) := by
    intro p hp q hq h
    exact Prod.ext h ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  rw [← he, Set.ncard_coe_Finset, Finset.card_image_of_injOn hi]

theorem schedule_length (ω : Sample) (labels : I → Clock) (t : ℝ)
    (w : List (ℝ × I)) (hord : w.Pairwise (fun p q => p.1 < q.1))
    (hwin : ∀ p ∈ w, p.1 ∈ Ioc (0:ℝ) t)
    (hex : ∀ x i, x ∈ Ioc (0:ℝ) t →
      ((x,i) ∈ w ↔ x ∈ Set.range (fun k => mark (labels i) k ω))) :
    w.length = ∑ i, ((Set.range fun k => mark (labels i) k ω) ∩ Ioc (0:ℝ) t).ncard := by
  have hn : w.Nodup := hord.imp fun h e => by cases e; exact (lt_irrefl _) h
  rw [← List.toFinset_card_of_nodup hn]
  have h := card_eq_sum_card_fiberwise (s := w.toFinset) (f := Prod.snd)
    (t := (univ : Finset I)) (fun _ _ => mem_univ _)
  rw [h]
  exact Finset.sum_congr rfl (fun i _ => fiberCard ω labels t w hwin hex i)

omit [Fintype I] [DecidableEq I] in
theorem label_windows_disjoint (labels : I → Clock) (hinj : Function.Injective labels) (t : ℝ) :
    ∀ j k, j ≠ k → labels j = labels k →
      Disjoint (Ioc (0:ℝ) t) (Ioc (0:ℝ) t) :=
  fun _ _ h he => (h (hinj he)).elim

theorem length_ae_sum (r : ℝ≥0) (labels : I → Clock) (hinj : Function.Injective labels)
    (t : ℝ) (N : ℕ) (hN : t ≤ N) (W : Sample → List (ℝ × I))
    (hW : ∀ᵐ ω ∂law r, (W ω).Pairwise (fun p q => p.1 < q.1) ∧
      (∀ p ∈ W ω, p.1 ∈ Ioc (0:ℝ) t) ∧
      ∀ x i, x ∈ Ioc (0:ℝ) t →
        ((x,i) ∈ W ω ↔ x ∈ Set.range (fun k => mark (labels i) k ω))) :
    (fun ω => (W ω).length) =ᵐ[law r] fun ω => ∑ i, soundCount labels (fun _ => 0) (fun _ => t) N i ω := by
  have hc := ae_soundCount_card (label_windows_disjoint labels hinj t) r N
    (fun _ => le_rfl) (fun _ => hN)
  filter_upwards [hW,hc] with ω hw hω
  change (W ω).length = ∑ i, soundCount labels (fun _ => 0) (fun _ => t) N i ω
  rw [schedule_length ω labels t _ hw.1 hw.2.1 hw.2.2]
  exact Finset.sum_congr rfl (fun i _ => (hω i).symm)

theorem total_count_map (r : ℝ≥0) (labels : I → Clock) (hinj : Function.Injective labels)
    (t : ℝ≥0) (N : ℕ) (hN : (t:ℝ) ≤ N) :
    Measure.map (fun ω : Sample => ∑ i, soundCount labels (fun _ => 0) (fun _ => t) N i ω) (law r) =
      poissonMeasure ((∑ i, rate r (labels i))*t) := by
  have hd := label_windows_disjoint labels hinj (t:ℝ)
  rw [Finset.sum_mul]
  apply independent_finset_sum (X := soundCount labels (fun _ => 0) (fun _ => t) N)
    (fun i => measurable_soundCount hd N i)
    (independent_soundCounts hd r N (fun _ => le_rfl) (fun _ => hN)) _
  intro i
  simpa using soundCount_map hd r N i le_rfl (NNReal.coe_nonneg _) hN

theorem length_probability (r : ℝ≥0) (labels : I → Clock) (hinj : Function.Injective labels)
    (t : ℝ≥0) (N : ℕ) (hN : (t:ℝ) ≤ N) (W : Sample → List (ℝ × I))
    (hW : ∀ᵐ ω ∂law r, (W ω).Pairwise (fun p q => p.1 < q.1) ∧
      (∀ p ∈ W ω, p.1 ∈ Ioc (0:ℝ) t) ∧
      ∀ x i, x ∈ Ioc (0:ℝ) t →
        ((x,i) ∈ W ω ↔ x ∈ Set.range (fun k => mark (labels i) k ω))) (k : ℕ) :
    law r {ω | (W ω).length = k} =
      ENNReal.ofReal (poissonPMFReal ((∑ i, rate r (labels i))*t) k) := by
  let X := fun ω : Sample => ∑ i, soundCount labels (fun _ => 0) (fun _ => t) N i ω
  have hX : Measurable X := Finset.measurable_sum _ fun i _ =>
    measurable_soundCount (label_windows_disjoint labels hinj _) N i
  have hAE : {ω | (W ω).length = k} =ᵐ[law r] X ⁻¹' {k} := by
    filter_upwards [length_ae_sum r labels hinj t N hN W hW] with ω hω
    apply propext
    change ((W ω).length = k) ↔ X ω = k
    exact iff_of_eq (congrArg (fun n : ℕ => n = k) hω)
  rw [measure_congr hAE, ← Measure.map_apply hX (measurableSet_singleton _)]
  have he : Measure.map X (law r) = poissonMeasure ((∑ i, rate r (labels i))*t) :=
    total_count_map r labels hinj t N hN
  rw [he,poisson_singleton]

end
end PS.ClockTotalLength
