import PS.Words
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max

/-! Deterministic Harris paths for the infinite, countably enumerated graph.
Arrows occur strictly after departure and can occur at the endpoint. Recovery
marks are tested on intervals open on the left and closed on the right. These
results do not assert that the random marks have yet been constructed. -/

namespace PS.InfinitePath

open Set

/-- A fixed realization of arrow and recovery marks. The path constructor
ignores marks on nonedges. The probabilistic construction is separate. -/
structure Marks where
  recover : ℕ → Set ℝ
  arrow : ℕ → ℕ → Set ℝ

def Clear (M : Marks) (x : ℕ) (s t : ℝ) : Prop :=
  ∀ u ∈ M.recover x, ¬ (s < u ∧ u ≤ t)

theorem clear_sub {M : Marks} {x : ℕ} {s u v t : ℝ} (h : Clear M x s t)
    (hs : s ≤ u) (ht : v ≤ t) : Clear M x u v :=
  fun a ha hm => h a ha ⟨hs.trans_lt hm.1, hm.2.trans ht⟩

theorem clear_join {M : Marks} {x : ℕ} {s u t : ℝ}
    (hl : Clear M x s u) (hr : Clear M x u t) : Clear M x s t := by
  intro a ha hm
  by_cases hu : a ≤ u
  · exact hl a ha ⟨hm.1, hu⟩
  · exact hr a ha ⟨lt_of_not_ge hu, hm.2⟩

/-- The count is the exact number of arrows used. The recursive tail starts
at the first arrow's arrival time, so arrow times are strictly increasing. -/
inductive Reach (G : Graph) (M : Marks) : ℕ → ℝ → ℕ → ℝ → ℕ → Prop
  | stay {x s t} : s ≤ t → Clear M x s t → Reach G M x s x t 0
  | send {x s y a z t k} : s < a → G.Adj x y → a ∈ M.arrow x y →
      Clear M x s a → Reach G M y a z t k → Reach G M x s z t (k+1)

variable {G : Graph} {M : Marks} {x y z : ℕ} {s u t : ℝ} {k l : ℕ}

theorem reach_time (h : Reach G M x s y t k) : s ≤ t := by
  induction h with
  | stay h _ => exact h
  | send h _ _ _ _ ih => exact h.le.trans ih

theorem reach_prepend_stay {u : ℝ} (hsu : s ≤ u) (hc : Clear M x s u)
    (h : Reach G M x u y t k) : Reach G M x s y t k := by
  cases h with
  | stay hut ht => exact .stay (hsu.trans hut) (clear_join hc ht)
  | send hua hadj ha ht hr => exact .send (hsu.trans_lt hua) hadj ha (clear_join hc ht) hr

theorem reach_comp (h : Reach G M x s y u k) (hr : Reach G M y u z t l) :
    Reach G M x s z t (l+k) := by
  induction h with
  | stay hle hc => simpa using reach_prepend_stay hle hc hr
  | send hlt hadj ha hc _ ih => exact .send hlt hadj ha hc (ih hr)

/-- A path crossing a time cut can be split at a vertex at that exact time,
including when its first arrow occurs precisely at the cut. -/
theorem reach_cut (h : Reach G M x s z t k) :
    s ≤ u → u ≤ t → ∃ y i j, Reach G M x s y u i ∧ Reach G M y u z t j := by
  induction h with
  | stay _ hc =>
      intro hsu hut
      exact ⟨_, 0, 0, .stay hsu (clear_sub hc le_rfl hut),
        .stay hut (clear_sub hc hsu le_rfl)⟩
  | @send x s y a z t k hsa hadj ha hc ht ih =>
      intro hsu hut
      by_cases hua : u < a
      · exact ⟨x, 0, k+1, .stay hsu (clear_sub hc le_rfl hua.le),
          .send hua hadj ha (clear_sub hc hsu le_rfl) ht⟩
      · obtain ⟨v, i, j, hl, hr⟩ := ih (le_of_not_gt hua) hut
        exact ⟨v, i+1, j, .send hsa hadj ha hc hl, hr⟩

def state (G : Graph) (M : Marks) (A : Set ℕ) (t : ℝ) : Set ℕ :=
  {y | ∃ x ∈ A, ∃ k, Reach G M x 0 y t k}

theorem state_zero (G : Graph) (M : Marks) (A : Set ℕ) : state G M A 0 = A := by
  ext y
  constructor
  · rintro ⟨x, hx, k, h⟩
    cases h with
    | stay => exact hx
    | send hs _ _ _ h => exact ((not_lt_of_ge (reach_time h)) hs).elim
  · intro hy
    exact ⟨y, hy, 0, .stay le_rfl (fun _ _ hh => (not_lt_of_ge hh.2) hh.1)⟩

theorem state_absorbing (G : Graph) (M : Marks) (A : Set ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (he : state G M A s = ∅) :
    state G M A t = ∅ := by
  apply Set.Subset.antisymm ?_ (Set.empty_subset _)
  rintro z ⟨x, hx, k, h⟩
  obtain ⟨y, i, _, hi, _⟩ := reach_cut h hs hst
  have hy : y ∈ state G M A s := ⟨x, hx, i, hi⟩
  simp [he] at hy

theorem state_union (G : Graph) (M : Marks) (A B : Set ℕ) (t : ℝ) :
    state G M (A ∪ B) t = state G M A t ∪ state G M B t := by
  ext y
  constructor
  · rintro ⟨x, hx | hx, k, hr⟩
    · exact Or.inl ⟨x, hx, k, hr⟩
    · exact Or.inr ⟨x, hx, k, hr⟩
  · rintro (⟨x, hx, k, hr⟩ | ⟨x, hx, k, hr⟩)
    · exact ⟨x, Or.inl hx, k, hr⟩
    · exact ⟨x, Or.inr hx, k, hr⟩

/-- Every sufficiently long path has a prefix of any specified shorter arrow
count, ending before the original endpoint. -/
theorem reach_prefix (h : Reach G M x s y t k) :
    ∀ i ≤ k, ∃ z v, v ≤ t ∧ Reach G M x s z v i := by
  induction h with
  | stay hst _ =>
      intro i hi
      have : i = 0 := by omega
      subst i
      exact ⟨_, _, hst, .stay le_rfl (fun _ _ hh => (not_lt_of_ge hh.2) hh.1)⟩
  | send hsa hadj ha hc hr ih =>
      intro i hi
      cases i with
      | zero =>
          exact ⟨_, _, hsa.le.trans (reach_time hr),
            .stay le_rfl (fun _ _ hh => (not_lt_of_ge hh.2) hh.1)⟩
      | succ i =>
          obtain ⟨z, v, hv, hp⟩ := ih i (by omega)
          exact ⟨z, v, hv, .send hsa hadj ha hc hp⟩

/-- All adjacent vertices to a label below the cap lie below this new cap. -/
noncomputable def nextCap (G : Graph) (hG : LocalFinite G) (n : ℕ) : ℕ :=
  (Finset.range n).sup (fun x => (hG x).toFinset.sup id) + 1

theorem adj_lt_nextCap (G : Graph) (hG : LocalFinite G) {n x y : ℕ}
    (hx : x < n) (hadj : G.Adj x y) : y < nextCap G hG n := by
  have hy : y ∈ (hG x).toFinset := ((hG x).mem_toFinset).mpr hadj
  have h := (Finset.le_sup (f := id) hy).trans
      (Finset.le_sup (f := fun u => (hG u).toFinset.sup id) (Finset.mem_range.mpr hx))
  exact Nat.lt_succ_of_le h

noncomputable def walkCap (G : Graph) (hG : LocalFinite G) : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => walkCap G hG k (nextCap G hG n)

theorem reach_lt_walkCap (hG : LocalFinite G) (h : Reach G M x s y t k) :
    ∀ n, x < n → y < walkCap G hG k n := by
  induction h with
  | stay => exact fun _ hx => hx
  | send _ hadj _ _ _ ih =>
      exact fun n hx => ih (nextCap G hG n) (adj_lt_nextCap G hG hx hadj)

/-- A forbidden length bounds the entire region visited by a bounded seed
through the indicated horizon. No restriction on the amount of time between
arrows is used. -/
theorem state_bounded_of_no_long (hG : LocalFinite G) (A : Set ℕ) {n K : ℕ}
    (hn : ∀ x ∈ A, x < n)
    (hK : ¬ ∃ x ∈ A, ∃ y t, t ≤ u ∧ Reach G M x 0 y t K) :
    ∃ b, ∀ t ≤ u, ∀ y ∈ state G M A t, y < b := by
  refine ⟨(Finset.range K).sup (fun k => walkCap G hG k n), ?_⟩
  rintro t ht y ⟨x, hx, k, h⟩
  have hk : k < K := by
    by_contra! hle
    obtain ⟨v, tv, htv, hp⟩ := reach_prefix h K hle
    exact hK ⟨x, hx, v, tv, htv.trans ht, hp⟩
  exact (reach_lt_walkCap hG h n (hn x hx)).trans_le
    (Finset.le_sup (f := fun i => walkCap G hG i n) (Finset.mem_range.mpr hk))

/-- This finite collection of independent-increment conditions suffices to
clear every possible state confined to the first n vertices. Only outgoing
edge arrows from that box and recoveries inside it are inspected. -/
def Flush (G : Graph) (M : Marks) (n : ℕ) (s t : ℝ) : Prop :=
  (∀ x < n, ∃ v ∈ M.recover x, s < v ∧ v ≤ t) ∧
    (∀ x < n, ∀ y, G.Adj x y → ∀ v ∈ M.arrow x y, ¬ (s < v ∧ v ≤ t))

theorem flush_empty (A : Set ℕ) (hs : 0 ≤ s) (hst : s ≤ t)
    (h : Flush G M k s t) (hbox : ∀ x ∈ state G M A s, x < k) :
    state G M A t = ∅ := by
  apply Set.Subset.antisymm ?_ (Set.empty_subset _)
  rintro y ⟨x, hx, i, hi⟩
  obtain ⟨v, j, l, hl, hr⟩ := reach_cut hi hs hst
  have hv := hbox v ⟨x, hx, j, hl⟩
  cases hr with
  | stay _ hc =>
      obtain ⟨a, ha, hh⟩ := h.1 _ hv
      exact (hc a ha hh).elim
  | send hsa hadj ha _ hm =>
      exact (h.2 v hv _ hadj _ ha ⟨hsa, reach_time hm⟩).elim

/-- Agreement of recovery and outgoing arrow marks at all inside-box sources.
Arrow marks need only agree on genuine edges. No conditions are required at
outside sources, even at the landing point of the first exit. -/
def AgreeInside (G : Graph) (M M' : Marks) (n : ℕ) : Prop :=
  (∀ x < n, M.recover x = M'.recover x) ∧
    (∀ x < n, ∀ y, G.Adj x y → M.arrow x y = M'.arrow x y)

theorem agree_symm {M' : Marks} {n : ℕ} (h : AgreeInside G M M' n) :
    AgreeInside G M' M n :=
  ⟨fun x hx => (h.1 x hx).symm, fun x hx y he => (h.2 x hx y he).symm⟩

theorem stay_now (G : Graph) (M : Marks) (x : ℕ) (s : ℝ) :
    Reach G M x s x s 0 :=
  .stay le_rfl (fun _ _ hh => (not_lt_of_ge hh.2) hh.1)

/-- Transfer an exit by time t between two realizations agreeing inside the
box. In particular, trajectories outside the box need not be constructed for
the finite representation to detect this exit. -/
theorem exit_transfer {M' : Marks} {n : ℕ} (hm : AgreeInside G M M' n)
    (h : Reach G M x s y t k) (hy : n ≤ y) :
    ∃ z v j, n ≤ z ∧ v ≤ t ∧ Reach G M' x s z v j := by
  induction h with
  | @stay x s t hst _ => exact ⟨x, s, 0, hy, hst, stay_now G M' x s⟩
  | @send x s y a w t k hsa hadj ha hc ht ih =>
      have hst := hsa.le.trans (reach_time ht)
      by_cases hx : n ≤ x
      · exact ⟨x, s, 0, hx, hst, stay_now G M' x s⟩
      · have hx' := lt_of_not_ge hx
        have ha' : a ∈ M'.arrow x y := hm.2 x hx' y hadj ▸ ha
        have hc' : Clear M' x s a := by
          unfold Clear at *
          rwa [← hm.1 x hx']
        obtain ⟨z, v, j, hz, hv, hr⟩ := ih hy
        exact ⟨z, v, j+1, hz, hv, .send hsa hadj ha' hc' hr⟩

def exitsBy (G : Graph) (M : Marks) (A : Set ℕ) (n : ℕ) (t : ℝ) : Prop :=
  ∃ s, 0 ≤ s ∧ s ≤ t ∧ ∃ y ∈ state G M A s, n ≤ y

theorem exitsBy_congr {M' : Marks} {n : ℕ} (hm : AgreeInside G M M' n) (A : Set ℕ) :
    exitsBy G M A n t ↔ exitsBy G M' A n t := by
  have oneWay : ∀ (P Q : Marks), AgreeInside G P Q n →
      exitsBy G P A n t → exitsBy G Q A n t := by
    rintro P Q hp ⟨s, _, hst, y, ⟨x, hx, k, hr⟩, hy⟩
    obtain ⟨z, v, j, hz, hv, hq⟩ := exit_transfer hp hr hy
    exact ⟨v, reach_time hq, hv.trans hst, z, ⟨x, hx, j, hq⟩, hz⟩
  exact ⟨oneWay M M' hm, oneWay M' M (agree_symm hm)⟩

/-- Local finiteness of the recovery marks gives the right-persistence
property needed to test late returns at rational times. -/
theorem right_persistent (A : Set ℕ) (hx : x ∈ state G M A t)
    (hf : (M.recover x ∩ Set.Ioc t (t+1)).Finite) :
    ∃ u, t < u ∧ ∀ v, t < v → v < u → x ∈ state G M A v := by
  classical
  obtain ⟨y, hy, k, hr⟩ := hx
  let F := hf.toFinset
  have extend : ∀ v, t ≤ v → Clear M x t v → x ∈ state G M A v := by
    intro v hv hc
    exact ⟨y, hy, 0+k, reach_comp hr (.stay hv hc)⟩
  by_cases hF : F.Nonempty
  · let u := F.min' hF
    have hm : u ∈ M.recover x ∩ Set.Ioc t (t+1) :=
      hf.mem_toFinset.mp (Finset.min'_mem F hF)
    refine ⟨u, hm.2.1, fun v htv hvu => extend v htv.le ?_⟩
    intro r hrr hrv
    have hz : r ∈ F := hf.mem_toFinset.mpr ⟨hrr, hrv.1, hrv.2.trans (hvu.le.trans hm.2.2)⟩
    exact (not_lt_of_ge (Finset.min'_le F r hz)) (hrv.2.trans_lt hvu)
  · refine ⟨t+1, lt_add_of_pos_right t zero_lt_one, fun v htv hvu => extend v htv.le ?_⟩
    intro r hrr hrv
    exact hF ⟨r, hf.mem_toFinset.mpr ⟨hrr, hrv.1, hrv.2.trans hvu.le⟩⟩

/-- Remove the final vertical segment. The resulting terminal time is either
the initial time (for a no-arrow path) or an indexed incoming arrow time.
This supplies countable witnesses for continuous-time hitting events. -/
theorem reach_at_mark (h : Reach G M x s y t k) :
    ∃ v, v ≤ t ∧ Reach G M x s y v k ∧
      ((v = s ∧ y = x) ∨ ∃ z, v ∈ M.arrow z y) := by
  induction h with
  | stay hst _ => exact ⟨_, hst, stay_now G M _ _, Or.inl ⟨rfl, rfl⟩⟩
  | send hsa hadj ha hc hr ih =>
      obtain ⟨v, hvt, hp, hwhen⟩ := ih
      refine ⟨v, hvt, .send hsa hadj ha hc hp, Or.inr ?_⟩
      rcases hwhen with ⟨rfl, rfl⟩ | hh
      · exact ⟨_, ha⟩
      · exact hh

end PS.InfinitePath
