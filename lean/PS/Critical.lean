import PS.Words
import Mathlib.Data.Real.Archimedean

/-!
A countable finite-word test for survival. The identification with continuous-time
Poisson clocks is a paper argument, not an imported Lean hypothesis.
-/
namespace PS

def rates (G : Graph) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    ∃ m₀ : ℕ, n ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∃ a b k : ℕ, (a : ℝ) / ((b : ℝ) + 1) ≤ r ∧ Fraction G n m a b k c}

/-- Real lower bounds of the rate set. All reals when the set is empty. -/
def critical (G : Graph) : Set ℝ := lowerBounds (rates G)

variable {G H : Graph} {r s : ℝ}

theorem rates_mono (h : G ≤ H) : rates G ⊆ rates H := by
  rintro t ⟨ht, c, hc, hbox⟩
  refine ⟨ht, c, hc, ?_⟩
  intro n hn
  obtain ⟨m₀,hm₀,hm⟩ := hbox n hn
  refine ⟨m₀,hm₀,?_⟩
  intro m hle
  obtain ⟨a,b,k,hq,hf⟩ := hm m hle
  exact ⟨a,b,k,hq,fraction_mono h hf⟩

theorem rates_up (hr : r ∈ rates G) (hrs : r ≤ s) : s ∈ rates G := by
  obtain ⟨ht, c, hc, hbox⟩ := hr
  refine ⟨ht.trans hrs, c, hc, ?_⟩
  intro n hn
  obtain ⟨m₀,hm₀,hm⟩ := hbox n hn
  refine ⟨m₀,hm₀,?_⟩
  intro m hle
  obtain ⟨a,b,k,hq,hf⟩ := hm m hle
  exact ⟨a,b,k,hq.trans hrs,hf⟩

theorem easy (h : G ≤ H) : critical H ⊆ critical G :=
  fun _ hb _ hr => hb (rates_mono h hr)

theorem easy_insert (G : Graph) {x y : ℕ} (hne : x ≠ y) :
    critical (insertEdge G x y hne) ⊆ critical G :=
  easy (grow G hne)

theorem lower_zero (G : Graph) : (0 : ℝ) ∈ critical G :=
  fun _ hr => hr.1

theorem cut_real (hn : (rates G).Nonempty) (t : ℝ) :
    t ∈ critical G ↔ t ≤ sInf (rates G) :=
  ⟨fun h => le_csInf hn h, fun h _ ha => h.trans (csInf_le ⟨0, lower_zero G⟩ ha)⟩

theorem real_easy (h : G ≤ H) (hn : (rates G).Nonempty) :
    sInf (rates H) ≤ sInf (rates G) :=
  le_csInf hn (fun _ ha => csInf_le ⟨0, lower_zero H⟩ (rates_mono h ha))

theorem not_rate_lower (hr : r ∉ rates G) : r ∈ critical G := by
  intro s hs
  exact le_of_not_gt fun ht => hr (rates_up hs ht.le)

theorem strict_transfer_iff (h : G ≤ H) :
    critical H = critical G ↔
      ∀ r ∈ rates H, ∀ s : ℝ, r < s → s ∈ rates G := by
  constructor
  · intro he r hr s hrs
    by_contra hs
    have hl := not_rate_lower hs
    rw [← he] at hl
    exact (not_le_of_gt hrs) (hl hr)
  · intro transfer
    refine Set.Subset.antisymm (easy h) ?_
    intro t ht r hr
    apply le_of_not_gt
    intro hrt
    obtain ⟨s,hrs,hst⟩ := exists_between hrt
    exact (not_le_of_gt hst) (ht (transfer r hr s hrs))

theorem epsilon_iff (h : G ≤ H) :
    critical H = critical G ↔
      ∀ r ∈ rates H, ∀ ε : ℝ, 0 < ε → r + ε ∈ rates G := by
  rw [strict_transfer_iff h]
  constructor
  · exact fun tr r hr ε he => tr r hr _ (lt_add_of_pos_right r he)
  · intro tr r hr s hlt
    have hmem := tr r hr (s-r) (sub_pos.mpr hlt)
    rwa [add_sub_cancel] at hmem

theorem below_iff (h : G ≤ H) :
    critical H = critical G ↔
      ∀ r : ℝ, 0 ≤ r → (∃ t ∈ critical G, r < t) → r ∉ rates H := by
  constructor
  · rintro he r _ ⟨t, ht, hlt⟩ hr
    rw [← he] at ht
    exact (not_le_of_gt hlt) (ht hr)
  · intro below
    refine Set.Subset.antisymm (easy h) ?_
    intro t ht r hr
    exact le_of_not_gt fun hlt => below r hr.1 ⟨t,ht,hlt⟩ hr

end PS
