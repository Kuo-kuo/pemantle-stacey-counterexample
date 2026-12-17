import PS.ConcreteGeo
import PS.Drift

open Finset
open scoped Classical
noncomputable section
namespace PS.Concrete
open Arms
variable (P : Plan)
open Drift

/-- Static quantities left to the parameter and finite-graph construction.
There are no distance, shell, box or probability obligations in this input. -/
structure TrapData (T : ℕ → ℕ) (q : ℕ → ℝ) : Prop where
  star : 0 < P.len 0
  dormant : ∀ i, P.len i = 0 → P.extra i = 0
  index_le : ∀ i, i ≤ T i
  length_lower : ∀ i, 0 < P.len i → 9*T i ≤ P.len i
  scale_pos : ∀ i, 0 < P.len i → 1 ≤ T i
  log_nonneg : ∀ i, 0 ≤ q i
  size : ∀ i, 0 < P.len i → q i * (trapSet P i).card + 1 ≤ 250 * T i
  degree : ∀ i x, 0 < P.len i → trap P i x →
    ∃ S : Finset ℕ, (∀ y, (graph P).Adj x y → y ∈ S) ∧ mu * S.card + 2 ≤ Real.exp (q i)

def ordinary (s : ℕ) : Set ℕ :=
  {x | x < base P (s+1) ∧ skeleton P x ∧ ∀ i, 0 < P.len i → ¬ trap P i x}

def exitIndex (s : ℕ) : Fin (s+2) := ⟨s+1, by omega⟩
def starIndex (s : ℕ) : Fin (s+2) := ⟨0, by omega⟩

def zone (s : ℕ) (i : Fin (s+2)) : Finset ℕ :=
  if i = exitIndex s then {rail P (s+1)} else trapSet P i.val

def origin (s : ℕ) (i : Fin (s+2)) : ℕ :=
  if i = exitIndex s then rail P (s+1) else base P i.val

def potential (q : ℕ → ℝ) (s : ℕ) (i : Fin (s+2)) : ℕ → ℝ :=
  if i = exitIndex s ∨ 0 < P.len i.val then
    profile (zone P s i) (center (exitIndex s) (fun k => q k.val) i)
      (ordinary P s) (shellIndex P (origin P s i))
  else fun _ => 0

theorem origin_skeleton (s : ℕ) (i : Fin (s+2)) : skeleton P (origin P s i) := by
  unfold origin
  split
  · exact rail_skeleton P _
  · exact entry_skeleton P _

theorem ordinary_not_exit {s x : ℕ} (h : x ∈ ordinary P s) : x ≠ rail P (s+1) := by
  intro e
  exact (not_lt_of_ge (by rw [e]; exact (rail_block P (s+1)).1)) h.1

theorem ordinary_not_zone {s x : ℕ} (hx : x ∈ ordinary P s) (i : Fin (s+2))
    (hi : i = exitIndex s ∨ 0 < P.len i.val) : x ∉ zone P s i := by
  unfold zone
  split_ifs with h
  · simpa using ordinary_not_exit P hx
  · exact fun hm => (hx.2.2 i.val (hi.resolve_left h)) ((mem_trapSet P).mp hm)

theorem origin_mem_zone (s : ℕ) (i : Fin (s+2)) : origin P s i ∈ zone P s i := by
  unfold origin zone
  split_ifs
  · simp
  · exact (mem_trapSet P).mpr (.inl rfl)

theorem potential_valid {T : ℕ → ℕ} {q : ℕ → ℝ} (h : TrapData P T q)
    (s : ℕ) (i : Fin (s+2)) : Product.Valid (potential P q s i) := by
  unfold potential
  split
  · obtain ⟨ha,hb⟩ := center_valid (fun k : Fin (s+2) => h.log_nonneg k.val) (exitIndex s) i
    exact profile_valid ha hb _ _ _
  · intro x
    exact ⟨le_rfl,zero_lt_one⟩

theorem ordinary_or_trap {T : ℕ → ℕ} {q : ℕ → ℝ} (h : TrapData P T q)
    {s x : ℕ} (hx : x < base P (s+1)) :
    x ∈ ordinary P s ∨ ∃ i ≤ s, 0 < P.len i ∧ trap P i x := by
  by_cases hex : ∃ i, 0 < P.len i ∧ trap P i x
  · obtain ⟨i,hi,ht⟩ := hex
    exact .inr ⟨i,(block_cut P (trap_block P ht)).mp hx,hi,ht⟩
  · refine .inl ⟨hx,?_,fun i hi ht => hex ⟨i,hi,ht⟩⟩
    unfold skeleton
    by_contra! hh
    have hk : trap P (blockIndex P x) x := .inr ⟨hh,(blockIndex_spec P x).2⟩
    have hz : P.len (blockIndex P x) = 0 := by
      by_contra hne
      exact hex ⟨blockIndex P x, Nat.pos_of_ne_zero hne, hk⟩
    have he := empty_trap P (h.dormant _ hz) hk
    unfold rail at hh
    omega

theorem trap_foreign_zone {s i x y : ℕ} {k : Fin (s+2)}
    (hx : x < base P (s+1)) (ht : trap P i x) (hl : 0 < P.len i) (hik : k.val ≠ i)
    (he : (graph P).Adj x y) : y ∉ zone P s k := by
  unfold zone
  split_ifs
  · intro hh
    have hy : y = rail P (s+1) := mem_singleton.mp hh
    have hcut : base P (s+1) ≤ y := hy ▸ (rail_block P (s+1)).1
    have hxs := (unique_exit P hx hcut he).1
    have hs := block_unique P (trap_block P ht) (hxs.symm ▸ rail_block P s : block P s x)
    subst s
    rcases ht with ht|ht
    · rw [ht,rail] at hxs
      omega
    · omega
  · intro hmem
    have hb := trap_block P ((mem_trapSet P).mp hmem)
    rcases trap_adj_cases P ht hl he with ⟨hy,_⟩|⟨_,rfl⟩
    · exact hik (block_unique P hb (trap_block P hy))
    · exact hik (block_unique P hb (arm_block P (x:=base P i) (j:=i)
        le_rfl (by unfold rail; omega)).2)

theorem ordinary_neighbor_origin {s x y : ℕ} {k : Fin (s+2)}
    (hD : ∀ i, P.len i = 0 → P.extra i = 0)
    (hx : x ∈ ordinary P s) (_hk : k = exitIndex s ∨ 0 < P.len k.val)
    (he : (graph P).Adj x y) (hy : y ∈ zone P s k) : y = origin P s k := by
  unfold origin zone at *
  split_ifs at hy ⊢ with heq
  · exact mem_singleton.mp hy
  · refine (trap_skeleton_iff P ((mem_trapSet P).mp hy)).mp ?_
    exact ordinary_adj_is_skeleton P
      (fun i hi => hD i (by by_contra h; exact (hx.2.2 i (Nat.pos_of_ne_zero h)) hi)) he

theorem trap_ordinary_neighbor {s i x y : ℕ} (ht : trap P i x) (hl : 0 < P.len i)
    (he : (graph P).Adj x y) (hy : y ∈ ordinary P s) :
    x = base P i ∧ y = base P i + 1 := by
  rcases trap_adj_cases P ht hl he with ⟨ht,_⟩|h
  · exact (hy.2.2 i hl ht).elim
  · exact h

theorem trap_leak_distance {T : ℕ → ℕ} {q : ℕ → ℝ} (h : TrapData P T q)
    {s i x y : ℕ} {k : Fin (s+2)} (hi : i ≤ s) (ht : trap P i x) (hl : 0 < P.len i)
    (hk : k = exitIndex s ∨ 0 < P.len k.val) (hik : k.val ≠ i)
    (he : (graph P).Adj x y) (hy : y ∈ ordinary P s) :
    (if k = exitIndex s then 9*(T i : ℝ) + ((s:ℝ)-i)
     else 9*((T i : ℝ) + T k.val) - 1) ≤ (shellIndex P (origin P s k) y : ℝ) + 1 := by
  have hx := (trap_ordinary_neighbor P ht hl he hy).1
  have hL := (distance_lipschitz P (entry_skeleton P i) hy.2.1
    (hx ▸ he : (graph P).Adj (base P i) y) (blockIndex P (origin P s k))
      (height P (origin P s k))).1
  have hn : y ≠ origin P s k := fun heq =>
    ordinary_not_zone P hy k hk (heq.symm ▸ origin_mem_zone P s k)
  have hd : distFrom P (origin P s k) y ≠ 0 := fun hd =>
    hn (((distance_eq_zero_iff P (origin_skeleton P s k) hy.2.1).mp hd).symm)
  have hidx : shellIndex P (origin P s k) y + 1 = distFrom P (origin P s k) y := by
    unfold shellIndex
    omega
  rw [show (shellIndex P (origin P s k) y : ℝ) + 1 =
    (distFrom P (origin P s k) y : ℝ) by exact_mod_cast hidx]
  have hL' : distFrom P (origin P s k) (base P i) ≤ distFrom P (origin P s k) y + 1 := hL
  by_cases hz : k = exitIndex s
  · rw [if_pos hz]
    have hh : 9*T i + (s+1-i) ≤ distFrom P (origin P s k) (base P i) := by
      simpa [distFrom,origin,hz,rail_height,blockIndex_eq P (rail_block P _)] using
        (exit_separation P hi (h.length_lower i hl))
    have he' : 9*T i + s ≤ distFrom P (origin P s k) y + i := by omega
    exact (by
      have hh' : (9:ℝ)*(T i : ℝ) + s ≤ (distFrom P (origin P s k) y : ℝ) + i := by
        exact_mod_cast he'
      linarith)
  · rw [if_neg hz]
    have hh : 9*(T i+T k.val) ≤ distFrom P (origin P s k) (base P i) := by
      simpa [distFrom,origin,hz,entry_height,blockIndex_eq P (entry_block P _)] using
        (entry_separation P hik.symm (h.length_lower i hl) (h.length_lower k.val (hk.resolve_left hz)))
    have he' : 9*(T i+T k.val) ≤ distFrom P (origin P s k) y + 1 := hh.trans hL'
    have hh' : (9:ℝ)*((T i:ℝ)+T k.val) ≤ (distFrom P (origin P s k) y : ℝ) + 1 := by
      exact_mod_cast he'
    linarith


theorem concrete_site {T : ℕ → ℕ} {q : ℕ → ℝ} (h : TrapData P T q) {s m : ℕ}
    (hm : base P (s+1) ≤ m) (x : Fin (base P (s+1))) :
    Site (graph P) m (fun k : Fin (s+2) => (T k.val : ℝ))
      (exitIndex s) s (potential P q s) x := by
  have hz : (exitIndex s).val = s+1 := rfl
  rcases ordinary_or_trap P h x.isLt with hx|⟨i,hi,hl,ht⟩
  · apply Or.inl
    intro k
    by_cases hk : k = exitIndex s ∨ 0 < P.len k.val
    · rw [potential,if_pos hk]
      obtain ⟨S,hS,hcov⟩ := ordinary_adj P hx.2.1
        (fun i hi => h.dormant i (by by_contra hne; exact (hx.2.2 i (Nat.pos_of_ne_zero hne)) hi))
      refine skeleton_incoming m (center_valid (fun k => h.log_nonneg k.val) _ k).2.le
        hx (ordinary_not_zone P hx k hk) hS hcov ?_ ?_
      · intro y hy hy'
        rw [ordinary_neighbor_origin P h.dormant hx hk hy hy'] at hy
        exact shellIndex_adj_center P (origin_skeleton P s k) hx.2.1 hy
      · exact fun y hy hy' => shellIndex_lipschitz P hx.2.1 hy'.2.1 hy
    · simp [potential,hk,incoming,Product.gain]
  · let k₀ : Fin (s+2) := ⟨i,by omega⟩
    have hval : k₀.val = i := rfl
    have hne : k₀ ≠ exitIndex s := by
      intro heq
      have hh := congrArg Fin.val heq
      omega
    have hpot : potential P q s k₀ = profile (trapSet P i) (1-Real.exp (-q i))
        (ordinary P s) (shellIndex P (origin P s k₀)) := by
      simp [potential,zone,center,hne,hval,hl]
    obtain ⟨S,hcov,hS⟩ := h.degree i x hl ht
    apply Or.inr
    refine ⟨k₀,trapSet P i,q i,i,hne,?_,?_,?_,(mem_trapSet P).mpr ht,
      trapSet_subset P hi hm,?_,?_,?_,?_,?_⟩
    · simp only [hval]
      exact_mod_cast h.scale_pos i hl
    · simp only [hval]
      exact_mod_cast h.index_le i
    · exact_mod_cast hi
    · intro y hy
      simp [hpot,profile,hy]
    · rw [hpot]
      apply profile_tail
      intro k
      apply shellIndex_card P _ _ _ k (origin_skeleton P s k₀)
      intro y hy
      refine ⟨hy.2.1,?_⟩
      intro he
      apply ordinary_not_zone P hy k₀ (Or.inr (by simpa [hval] using hl))
      rw [he]
      exact origin_mem_zone P s k₀
    · exact h.size i hl
    · have hbound := sparse (G:=graph P) (p:=potential P q s k₀) (x:=x) (S:=S)
        m zero_le_one (fun y hy _ => ⟨hcov y hy,(potential_valid P h s k₀ y).2.le⟩)
      rw [mul_one] at hbound
      exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hbound mu_pos.le) _) hS
    · intro k hk
      by_cases ha : k = exitIndex s ∨ 0 < P.len k.val
      · rw [potential, if_pos ha,leakage]
        have hv : k.val ≠ i := fun he => hk (Fin.ext he)
        split_ifs with heq
        all_goals
          simp only [hval]
          refine port_incoming (y:=base P i+1) m
            (fun v he => trap_foreign_zone P x.isLt ht hl hv he)
            (fun v he hr => (trap_ordinary_neighbor P ht hl he hr).2) ?_
          intro he hr
          have hb := trap_leak_distance P h hi ht hl ha hv he hr
          first | rw [if_pos heq] at hb | rw [if_neg heq] at hb
          linarith
      · rw [potential, if_neg ha]
        have hle : 0 ≤ leakage (fun k : Fin (s+2) => (T k.val:ℝ)) (exitIndex s) s (T k₀.val) i k := by
          unfold leakage
          split <;> positivity
        simpa [incoming,Product.gain] using hle

theorem concrete_critical {T : ℕ → ℕ} {q : ℕ → ℝ} (h : TrapData P T q) :
    mu ∈ critical (graph P) := by
  apply critical_of_sites P (T 0)
  intro s _ m hm
  refine ⟨s+2,exitIndex s,starIndex s,fun k => T k.val,potential P q s,
    ?_,rfl,?_,?_,potential_valid P h s,?_,?_,concrete_site P h hm⟩
  · intro he
    have hh := congrArg Fin.val he
    change 0 = s+1 at hh
    omega
  · change ((s+1:ℕ):ℝ) ≤ (s:ℝ)+1
    simp
  · intro k _
    change (k.val:ℝ) ≤ (T k.val:ℝ)
    exact_mod_cast h.index_le k.val
  · intro k hk
    have hn : (0:ℕ) ∉ ordinary P s := fun ho =>
      ho.2.2 0 h.star (.inl rfl)
    by_cases ha : k = exitIndex s ∨ 0 < P.len k.val
    · have hC : (0:ℕ) ∉ zone P s k := by
        unfold zone
        split_ifs with hz
        · simp only [mem_singleton]
          exact Nat.ne_of_lt (lt_of_lt_of_le (Nat.succ_pos s)
            (((base_strict P).id_le (s+1)).trans (rail_block P (s+1)).1))
        · intro hmem
          have hh := block_unique P (trap_block P ((mem_trapSet P).mp hmem))
            (show block P 0 0 from entry_block P 0)
          exact hk (Fin.ext hh)
      simp [potential,ha,profile,hC,hn]
    · simp [potential,ha]
  · rw [potential,if_pos (Or.inl rfl),zone,if_pos rfl]
    simp [profile,center]


theorem trapSet_card (i : ℕ) : (trapSet P i).card = 1 + P.extra i := by
  classical
  have h : trapSet P i = insert (base P i) (Finset.Ico (rail P i+1) (base P (i+1))) := by
    ext x
    simp only [mem_trapSet,mem_insert,Finset.mem_Ico,trap]
    omega
  have hi : base P i ∉ Finset.Ico (rail P i+1) (base P (i+1)) := by
    simp only [Finset.mem_Ico,rail]
    omega
  rw [h,card_insert_of_not_mem hi,Nat.card_Ico]
  simp only [base,rail]
  omega

/-- Candidate neighbors in the graph, produced directly from candidates
in the attached finite graph without any additional degree on the rail. -/
theorem concrete_trap_degree {i x B : ℕ} (hx : trap P i x) (hl : 0 < P.len i)
    (hs : ∃ S : Finset ℕ, S.card ≤ B ∧
      ∀ y, trap P i y → P.inside.Adj x y → y ∈ S) :
    ∃ S : Finset ℕ, S.card ≤ B+1 ∧ ∀ y, (graph P).Adj x y → y ∈ S := by
  obtain ⟨S,hS,hcov⟩ := hs
  refine ⟨insert (base P i+1) S,(card_insert_le _ _).trans (by omega),?_⟩
  intro y hy
  rcases trap_adj_cases P hx hl hy with ⟨hyt,hya⟩|⟨_,rfl⟩
  · exact mem_insert_of_mem (hcov y hyt hya)
  · exact mem_insert_self _ _

def concreteLog (Z : ℕ) (i : ℕ) : ℝ :=
  if i = 0 then 1 + mu*((Z:ℝ)+1) else 982

theorem concreteLog_nonneg (Z i : ℕ) : 0 ≤ concreteLog Z i := by
  unfold concreteLog
  split
  · linarith [mul_nonneg mu_pos.le (show (0:ℝ) ≤ Z+1 by positivity)]
  · norm_num

theorem regular_degree_value {S : Finset ℕ} (hS : S.card ≤ 2 * ⌈Real.exp 1000⌉₊ + 1) :
    mu * S.card + 2 ≤ Real.exp 982 := by
  have hd' : (S.card:ℝ) ≤ 2 * (⌈Real.exp 1000⌉₊:ℝ) + 1 := by exact_mod_cast hS
  have hc : (S.card:ℝ) ≤ 2 * Real.exp 1000 + 3 := by
    linarith [Nat.ceil_lt_add_one (Real.exp_pos 1000).le]
  have hmu : mu * Real.exp 1000 = 1.02 * Real.exp 980 := by
    unfold mu Scale.lam
    rw [mul_assoc,← Real.exp_add,show (-20:ℝ)+1000 = 980 by norm_num]
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp 2) (Real.exp_pos 980).le
  rw [← Real.exp_add,show (2:ℝ)+980 = 982 by norm_num] at he
  linarith [mu_le,Real.add_one_le_exp 980,mul_le_mul_of_nonneg_left hc mu_pos.le]

theorem star_degree_value (Z : ℕ) {S : Finset ℕ} (hS : S.card ≤ Z+1) :
    mu * S.card + 2 ≤ Real.exp (1 + mu*((Z:ℝ)+1)) := by
  have hd' : (S.card:ℝ) ≤ Z+1 := by exact_mod_cast hS
  linarith [mul_le_mul_of_nonneg_left hd' mu_pos.le, Real.add_one_le_exp (1 + mu*((Z:ℝ)+1))]

theorem star_scale_exists (Z : ℕ) :
    ∃ t : ℕ, 1 ≤ t ∧ concreteLog Z 0 * ((Z:ℝ)+1) + 1 ≤ 250*t := by
  obtain ⟨t,ht⟩ := exists_nat_gt (max 1 (concreteLog Z 0 * ((Z:ℝ)+1) + 1))
  have ha := (max_lt_iff.mp ht).1
  have hb := (max_lt_iff.mp ht).2
  have ht' : (1:ℕ) ≤ t := by exact_mod_cast ha.le
  exact ⟨t, ht', by linarith⟩

/-- The finite graph input now has only its cardinality and degree caps.
Expansion is not needed at all on the extinction side. -/
theorem critical_of_planned_caps (T : ℕ → ℕ) (Z : ℕ)
    (hstar : P.len 0 = 9*T 0) (hstar_pos : 1 ≤ T 0) (hZ : P.extra 0 = Z)
    (hstar_size : concreteLog Z 0 * ((Z:ℝ)+1) + 1 ≤ 250*T 0)
    (hdormant : ∀ i, P.len i = 0 → P.extra i = 0)
    (hindex : ∀ i, i ≤ T i)
    (hreg : ∀ i, i ≠ 0 → 0 < P.len i →
      9*T i ≤ P.len i ∧ 10000 ≤ T i ∧ 1 + P.extra i = Scale.mass (T i))
    (hdeg : ∀ i x, 0 < P.len i → trap P i x →
      ∃ S : Finset ℕ, S.card ≤ (if i = 0 then Z else 2*⌈Real.exp 1000⌉₊) ∧
        ∀ y, trap P i y → P.inside.Adj x y → y ∈ S) : mu ∈ critical (graph P) := by
  apply concrete_critical P (T:=T) (q:=concreteLog Z)
  refine ⟨by omega,hdormant,hindex,?_,?_,concreteLog_nonneg Z,?_,?_⟩
  · intro i hi
    by_cases he : i = 0
    · simp [he,hstar]
    · exact (hreg i he hi).1
  · intro i hi
    by_cases he : i = 0
    · simpa [he] using hstar_pos
    · have hh := (hreg i he hi).2.1
      omega
  · intro i hi
    rw [trapSet_card P]
    by_cases he : i = 0
    · simpa [he,hZ,add_comm] using hstar_size
    · rw [(hreg i he hi).2.2,concreteLog,if_neg he]
      exact regular_size (hreg i he hi).2.1
  · intro i x hi hx
    obtain ⟨S,hS,hcov⟩ := concrete_trap_degree P hx hi (hdeg i x hi hx)
    refine ⟨S,hcov,?_⟩
    by_cases he : i = 0
    · rw [concreteLog,if_pos he]
      exact star_degree_value Z (by simpa [he] using hS)
    · rw [concreteLog,if_neg he]
      exact regular_degree_value (by simpa [he] using hS)

end PS.Concrete
