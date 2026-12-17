import PS.ClockGridLimit
import PS.ClockWordApprox
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Sort

/-! Decode grid shape and word events on lists whose bin indices strictly
increase. Such lists have at most one mark in every occupied bin. -/

namespace PS.ClockGridDecode
open Set Finset ClockSimpleBins ClockGridLimit ClockWordApprox
open scoped Classical Topology
noncomputable section

variable {I J : Type} [LinearOrder J] [DecidableEq I]

/-- The ordered bin reading used by the finite-grid word law. -/
def gridOrder {k : ℕ} (B : Shapes J k) : (B.1 : Type) ≃ Fin k :=
  (B.1.orderIsoOfFin B.2).symm.toEquiv

/-- List the occupied bins and labels in increasing bin order. -/
def shapeList {k : ℕ} (B : Shapes J k) (f : B.1 → I) : List (J × I) :=
  List.ofFn (fun a => (((B.1.orderIsoOfFin B.2) a).val, f ((B.1.orderIsoOfFin B.2) a)))

omit [DecidableEq I] in
theorem shapeList_length {k : ℕ} (B : Shapes J k) (f : B.1 → I) :
    (shapeList B f).length = k := by simp [shapeList]

omit [DecidableEq I] in
theorem shapeList_labels {k : ℕ} (B : Shapes J k) (f : B.1 → I) :
    (shapeList B f).map Prod.snd = List.ofFn (fun a => f ((B.1.orderIsoOfFin B.2) a)) := by
  simp [shapeList,List.map_ofFn,Function.comp_def]

omit [DecidableEq I] in
theorem shapeList_mem {k : ℕ} (B : Shapes J k) (f : B.1 → I) (p : J × I) :
    p ∈ shapeList B f ↔ ∃ h : p.1 ∈ B.1, f ⟨p.1,h⟩ = p.2 := by
  rw [shapeList,List.mem_ofFn]
  constructor
  · rintro ⟨a, ha⟩
    let x := (B.1.orderIsoOfFin B.2) a
    have h1 : x.val = p.1 := congrArg Prod.fst ha
    have h2 : f x = p.2 := congrArg Prod.snd ha
    exact ⟨h1 ▸ x.property, by convert h2 using 2; exact Subtype.ext h1.symm⟩
  · rintro ⟨h,hf⟩
    obtain ⟨a,ha⟩ := (B.1.orderIsoOfFin B.2).surjective ⟨p.1,h⟩
    exact ⟨a, by rw [ha]; exact Prod.ext rfl hf⟩

theorem shapeList_valid {k : ℕ} (B : Shapes J k) (f : B.1 → I) :
    gridValid (fun j => oneCount (onShape B.1 f j)) (shapeList B f) := by
  constructor
  · rw [shapeList,List.pairwise_ofFn]
    exact fun _ _ h => (B.1.orderIsoOfFin B.2).strictMono h
  · intro p
    rw [shapeList_mem]
    by_cases h : p.1 ∈ B.1
    · by_cases hp : f ⟨p.1,h⟩ = p.2 <;> simp [oneCount,onShape,h,hp]
    · simp [oneCount,onShape,h]

omit [DecidableEq I] in
theorem sorted_bin_functional (v : List (J × I))
    (hv : v.Pairwise (fun a b => a.1 < b.1)) :
    ∀ p ∈ v, ∀ q ∈ v, p.1 = q.1 → p = q := by
  induction v with
  | nil => simp
  | cons a v ih =>
      rw [List.pairwise_cons] at hv
      intro p hp q hq h
      rcases List.mem_cons.mp hp with hp' | hp'
      · subst p
        rcases List.mem_cons.mp hq with hq' | hq'
        · exact hq'.symm
        · exact ((hv.1 q hq').ne h).elim
      · rcases List.mem_cons.mp hq with hq' | hq'
        · subst q
          exact ((hv.1 p hp').ne h.symm).elim
        · exact ih hv.2 p hp' q hq' h

/-- Reconstruct the exact one-mark shape, including every zero count. -/
theorem listCounts_representation (v : List (J × I))
    (hv : v.Pairwise (fun a b => a.1 < b.1)) :
    ∃ (B : Shapes J v.length) (f : B.1 → I),
      listCounts v = fun j => oneCount (onShape B.1 f j) := by
  let D := (v.map Prod.fst).toFinset
  have hd : (v.map Prod.fst).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact hv.imp (fun h => h.ne)
  have hD : D.card = v.length := by
    rw [List.card_toFinset, List.dedup_eq_self.mpr hd, List.length_map]
  let B : Shapes J v.length := ⟨D,hD⟩
  have he (a : B.1) : ∃ b, (a.val,b) ∈ v := by
    obtain ⟨p,hp,hpa⟩ := List.mem_map.mp (List.mem_toFinset.mp a.property)
    exact ⟨p.2, by simpa [← hpa] using hp⟩
  let f : B.1 → I := fun a => Classical.choose (he a)
  have hfn (a : B.1) : (a.val, f a) ∈ v := Classical.choose_spec (he a)
  have hn : v.Nodup := hv.imp fun h heq => h.ne (congrArg Prod.fst heq)
  refine ⟨B,f,?_⟩
  funext j i
  change List.count (j,i) v = _
  have hc : List.count (j,i) v = if (j,i) ∈ v then 1 else 0 := by
    convert List.count_eq_of_nodup (a := (j,i)) hn using 1
    · simp only [List.count_eq_countP]
      apply List.countP_congr
      intro x _
      exact (@beq_iff_eq (J × I) instBEqProd (by infer_instance) x (j,i)).trans
        (@beq_iff_eq (J × I) instBEqOfDecidableEq (by infer_instance) x (j,i)).symm
    · split <;> simp_all
  rw [hc]
  by_cases hj : j ∈ B.1
  · have hb : (j,i) ∈ v ↔ f ⟨j,hj⟩ = i := by
      constructor
      · intro h
        exact congrArg Prod.snd (sorted_bin_functional v hv (j,f ⟨j,hj⟩) (hfn ⟨j,hj⟩) (j,i) h rfl)
      · intro h
        simpa [h] using hfn ⟨j,hj⟩
    simp [oneCount,onShape,hj,hb]
  · have hn : (j,i) ∉ v := fun h => hj (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(j,i),h,rfl⟩))
    simp [oneCount,onShape,hj,hn]

theorem eq_shapeList_of_counts {k : ℕ} {B : Shapes J k} {f : B.1 → I}
    {v : List (J × I)} (hv : v.Pairwise (fun a b => a.1 < b.1))
    (h : listCounts v = fun j => oneCount (onShape B.1 f j)) :
    v = shapeList B f := by
  apply gridValid_unique (c := listCounts v)
  · exact ⟨hv,fun p => List.count_pos_iff.symm⟩
  · rw [h]
    exact shapeList_valid B f

theorem lenSet_listCounts_iff {k : ℕ} (v : List (J × I))
    (hv : v.Pairwise (fun a b => a.1 < b.1)) :
    listCounts v ∈ lenSet J I k ↔ v.length = k := by
  constructor
  · intro h
    obtain ⟨B,f,hf⟩ := Set.mem_iUnion.mp h
    rw [eq_shapeList_of_counts hv hf.symm,shapeList_length]
  · rintro rfl
    obtain ⟨B,f,h⟩ := listCounts_representation v hv
    exact Set.mem_iUnion.mpr ⟨B,f,h.symm⟩

theorem wordSet_listCounts_iff {k : ℕ} (v : List (J × I))
    (hv : v.Pairwise (fun a b => a.1 < b.1)) (w : Fin k → I) :
    listCounts v ∈ wordSet w (gridOrder (J := J)) ↔ v.map Prod.snd = List.ofFn w := by
  constructor
  · intro h
    obtain ⟨B,hB⟩ := Set.mem_iUnion.mp h
    rw [eq_shapeList_of_counts hv (Set.mem_singleton_iff.mp hB),shapeList_labels]
    congr 1
    funext a
    simp [labelOn,gridOrder]
  · intro hw
    have hk : v.length = k := by
      simpa using congrArg List.length hw
    obtain ⟨B,f,hf⟩ := Set.mem_iUnion.mp ((lenSet_listCounts_iff v hv).mpr hk)
    have hg : f = labelOn w B (gridOrder B) := by
      have hh := hw
      rw [eq_shapeList_of_counts hv hf.symm,shapeList_labels,List.ofFn_inj] at hh
      funext x
      obtain ⟨a,rfl⟩ := (B.1.orderIsoOfFin B.2).surjective x
      simpa [labelOn,gridOrder] using congrFun hh a
    apply Set.mem_iUnion.mpr
    refine ⟨B,Set.mem_singleton_iff.mpr ?_⟩
    exact hg ▸ hf.symm

/-- On every sufficiently fine dyadic horizon grid, the simple-grid
length and ordered-word events agree with their chronological versions. -/
theorem eventual_dyadic_memberships {A : Type} [DecidableEq A] (t : ℝ) (ht : 0 < t)
    (v : List (ℝ × A)) (hv : v.Pairwise (fun a b => a.1 < b.1))
    (hin : ∀ p ∈ v, p.1 ∈ Set.Ioc 0 t) {k : ℕ} (w : Fin k → A) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (listCounts (binStamps t (2^n) v) ∈ lenSet (Fin (2^n)) A k ↔ v.length = k) ∧
      (listCounts (binStamps t (2^n) v) ∈ wordSet w (gridOrder (J := Fin (2^n))) ↔
        v.map Prod.snd = List.ofFn w) := by
  obtain ⟨ε,hε,hfine⟩ := sufficiently_fine v hv
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).const_mul t
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually_lt_const hε] with n hn
  have hK : 0 < (2:ℕ)^n := by positivity
  have heq : t / ((↑((2:ℕ)^n)):ℝ) = t * (1/2:ℝ)^n := by
    push_cast
    rw [one_div, inv_pow, div_eq_mul_inv]
  have hs : v.Pairwise (fun p q => index (t / ((↑((2:ℕ)^n)):ℝ)) p.1 <
      index (t / ((↑((2:ℕ)^n)):ℝ)) q.1) := by
    have hde : t / ((↑((2:ℕ)^n)):ℝ) ≤ ε := by rw [heq]; exact hn.le
    simpa only [List.pairwise_map] using hfine _ (by positivity) hde
  let z := binStamps t (2^n) v
  have hsorted : z.Pairwise (fun p q => p.1 < q.1) := binStamps_sorted t ht v hs
  have hlab : z.map Prod.snd = v.map Prod.snd := binStamps_labels t hK ht v hin
  have hlen : z.length = v.length := by simpa using congrArg List.length hlab
  exact ⟨by rw [lenSet_listCounts_iff z hsorted,hlen],
    by rw [wordSet_listCounts_iff z hsorted,hlab]⟩

end
end PS.ClockGridDecode
