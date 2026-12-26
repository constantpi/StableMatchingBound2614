import StableMatchingBound2614.LocalCosts

namespace StableMatchingBound2614.History

variable {E M W : Type} [PartialOrder E] [Finite E] (P : History M W E)
  {m : M} {e f : E} {v : Weights}

/-- 個人への割当額。 -/
noncomputable def budget (v : Weights) (m : M) := P.account v.h v.b v.R m

/-- 次数2以上の人の二回目の変更を取り出す。 -/
theorem second_event (hd : 2 ≤ P.changes m) :
    ∃ f ∈ P.men m, posBefore (P.men m) f = 1 := by
  let l := P.men m
  let U := prefixEvents ⊤ l
  have hd' : 1 ∈ Finset.range (degree ⊥ ⊤ l) := Finset.mem_range.mpr hd
  have h := sum_positions (fun i => if i = 2 then 1 else 0) ⊤ (P.manChain m)
  by_contra hn
  push Not at hn
  have eq : (∑ e ∈ U, if posBefore l e + 1 = 2 then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun e he => if_neg ?_
    have ht := hn e (((Set.Finite.mem_toFinset _).mp he).2)
    change posBefore l e ≠ 1 at ht
    omega
  change weightSum _ (degree ⊥ ⊤ l) = (∑ e ∈ U, if posBefore l e + 1 = 2 then (1 : ℝ) else 0) at h
  rw [eq, weightSum] at h
  simp only [show ∀ i : ℕ, i + 1 = 2 ↔ i = 1 from fun i => by omega,
    Finset.sum_ite_eq', if_pos hd'] at h
  exact one_ne_zero h

/-- 留保額は非負。 -/
theorem reserve_nonneg (hv : v.Valid) (i s : ℕ) : 0 ≤ reserve v.h i s := by
  have hp := hv.positive 1 (by decide)
  have hq := hv.positive 2 (by decide)
  unfold reserve
  split_ifs <;> positivity

/-- 個人が利用できる額は基礎額以上。 -/
theorem basic_budget (hv : v.Valid) (m : M) : v.H (P.changes m) ≤ P.budget v m := by
  unfold budget account
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => reserve_nonneg hv _ _))
    (Finset.sum_nonneg fun _ _ => hv.credit _ _)

/-- 動かなかった人も含め予算は非負。 -/
theorem budget_nonneg (hv : v.Valid) (m : M) : 0 ≤ P.budget v m := by
  refine le_trans ?_ (P.basic_budget hv m)
  unfold Weights.H baseTotal weightSum
  refine Finset.sum_nonneg fun i _ => add_nonneg ?_ (hv.bonus _ (Nat.succ_pos i))
  exact mul_nonneg (by positivity) (hv.positive _ (Nat.succ_pos i)).le

/-- 第1、第2変更の留保を別々に評価しても二重計上がない。 -/
theorem reserves_le (hv : v.Valid) (hg : m ∈ P.group e)
    (x y : ℝ) (hx : x ≤ reserve v.h 1 (P.support e))
    (hy : ∀ f ∈ P.men m, posBefore (P.men m) f = 1 → y ≤ reserve v.h 2 (P.support f)) :
    x + (if 2 ≤ P.changes m then y else 0) ≤ P.reserves v.h m := by
  classical
  have he := (P.group_iff.mp hg).1
  have he0 := (P.first_iff he).mp hg
  let U := prefixEvents ⊤ (P.men m)
  let cost := fun f => reserve v.h (posBefore (P.men m) f + 1) (P.support f)
  have mem (t : E) (ht : t ∈ P.men m) : t ∈ U :=
    (Set.Finite.mem_toFinset _).mpr ⟨LowerSet.mem_top, ht⟩
  have le (T : Finset E) (ht : T ⊆ U) : ∑ i ∈ T, cost i ≤ P.reserves v.h m :=
    Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => reserve_nonneg hv _ _)
  by_cases h : 2 ≤ P.changes m
  · obtain ⟨f, hf, hf1⟩ := P.second_event h
    have hne : e ≠ f := by rintro rfl; omega
    refine le_trans ?_ (le {e, f} (Finset.insert_subset (mem _ he)
      (Finset.singleton_subset_iff.mpr (mem _ hf))))
    rw [Finset.sum_pair hne, if_pos h]
    unfold cost
    rw [he0, hf1]
    exact add_le_add hx (hy f hf hf1)
  · refine le_trans ?_ (le {e} (Finset.singleton_subset_iff.mpr (mem _ he)))
    rw [Finset.sum_singleton, if_neg h, add_zero]
    unfold cost
    rw [he0]
    exact hx

variable [Finite M] [Finite W]

omit [Finite W] in
/-- 支持が4に達した新規ラベルでは、初回と次回の両方の留保額が使える。 -/
theorem large_budget (hv : v.Valid) (hg : m ∈ P.group e) (hs : 4 ≤ P.support e) :
    branchCost (v.h (P.changes m)) ≤ P.budget v m := by
  have hd : 1 ≤ P.changes m := lt_of_le_of_lt (Nat.zero_le _) (P.pos_lt (P.group_iff.mp hg).1)
  have hr := P.reserves_le hv hg (2*v.h 1) (v.h 2) (by
    rw [reserve, if_pos rfl, show min (P.support e - 2) 2 = 2 by omega]
    norm_num [mul_comm]) (by
    intro f hf _
    have hsf := hs.trans (P.support_mono ((P.group_iff.mp hg).2 hf))
    simp [reserve, show min (P.support f - 3) 1 = 1 by omega])
  refine (hv.ordinary hd).trans ?_
  unfold budget account Weights.H
  rw [add_assoc (baseTotal _ _ _) (2*v.h 1)]
  exact le_add_of_le_of_nonneg (add_le_add le_rfl hr)
    (Finset.sum_nonneg fun _ _ => hv.credit _ _)

/-- 初期交換の後で親にならない人は初期費用を支払える。 -/
theorem nonparent (hv : v.Valid) (hg : m ∈ P.group e) (hs : P.support e = 2)
    (hn : ∀ f, ¬P.ParentAt m f) :
    branchCost (2 * v.h (P.changes m)) ≤ P.budget v m := by
  have he := (P.group_iff.mp hg).1
  have hd := P.pos_lt he
  by_cases hd' : 2 ≤ P.changes m
  · have hres := P.reserves_le hv hg 0 (v.h 2) (by simp [reserve, hs]) (by
      intro f hf hf1
      have hlt := lt_of_le_of_ne ((P.group_iff.mp hg).2 hf) (fun h => by
        subst f
        rw [(P.first_iff he).mp hg] at hf1
        contradiction)
      have hsf : 4 ≤ P.support f := by
        by_contra! h
        exact hn f (P.parent_of_small_second hs hg hlt hf (by omega))
      simp [reserve, show min (P.support f - 3) 1 = 1 by omega])
    rw [if_pos hd'] at hres
    have h := hv.single _ hd'
    unfold Weights.surplus at h
    have hcredit : 0 ≤ P.reverse.credits v.R m := Finset.sum_nonneg fun _ _ => hv.credit _ _
    unfold budget account
    change _ ≤ v.H (P.changes m) + _ + _
    linarith only [h, hres, hcredit]
  · have eq : P.changes m = 1 := by unfold changes at *; omega
    refine le_trans ?_ (P.basic_budget hv m)
    rw [eq]
    exact hv.first_cost

omit [Finite M] [Finite W] in
/-- 支持が3以上なら初回で少なくとも h₁ の留保がある。 -/
theorem group_budget (hv : v.Valid) (hg : m ∈ P.group e) (hs : 3 ≤ P.support e) :
    v.H (P.changes m) + v.h 1 ≤ P.budget v m := by
  have hr := P.reserves_le hv hg (v.h 1) 0 (by
    simp only [reserve]
    exact le_mul_of_one_le_right (hv.positive 1 (by decide)).le
      (by exact_mod_cast (show 1 ≤ min (P.support e - 2) 2 by omega))) (by
    intro f _ _
    exact reserve_nonneg hv _ _)
  simp only [ite_self, add_zero] at hr
  exact le_add_of_le_of_nonneg (add_le_add le_rfl hr)
    (Finset.sum_nonneg fun _ _ => hv.credit _ _)

/-- 子の留保と逆向きの支払いを合わせた額。 -/
theorem child_budget (hv : v.Valid) (hx : P.ParentAt m e) :
    v.child (P.swap.changes (P.newPartner m e)) +
      P.swap.reverse.credits v.R (P.newPartner m e) ≤ P.swap.budget v (P.newPartner m e) := by
  let w := P.newPartner m e
  have hg : w ∈ P.swap.group e := P.exceptional_old_target hx.1 hx.2.1 hx.2.2
  have hr := P.swap.reserves_le hv hg (v.h 1) (v.h 2) (by
    simp [reserve, P.support_swap, hx.1.1]) (by
      intro f hf hf1
      have hlt := lt_of_le_of_ne ((P.swap.group_iff.mp hg).2 hf) (fun h => by
        subst f
        rw [(P.swap.first_iff (P.swap.group_iff.mp hg).1).mp hg] at hf1
        contradiction)
      have hsf := P.child_large hx hf hlt
      rw [P.support_swap]
      simp [reserve, show min (P.support f - 3) 1 = 1 by omega])
  unfold Weights.child budget account
  rw [add_assoc (v.H _) (v.h 1)]
  exact add_le_add (add_le_add le_rfl hr) le_rfl

/-- 親子の残額が二人条件の右辺に届く。 -/
theorem parent_joint (hv : v.Valid) (hx : P.ParentAt m e) (ha : 3 ≤ P.changes m) :
    branchCost (2*v.h (P.changes m)) + v.joint (P.changes m) (P.swap.changes (P.newPartner m e)) ≤
      P.budget v m + P.swap.budget v (P.newPartner m e) := by
  have cr := P.child_credit hv.credit hv.mono hx ha
  have ch := P.child_budget hv hx
  have ma := P.basic_budget hv m
  unfold Weights.joint Weights.surplus
  linarith only [cr, ch, ma]

/-- 次数2の親の費用は子の残額だけで補える。 -/
theorem parent_stops (hv : v.Valid) (hx : P.ParentAt m e) (ha : P.changes m = 2)
    {j : ℕ} (hj : 1 ≤ j) :
    branchCost (2*v.h (P.changes m)) + v.charge (P.changes m) j (P.swap.changes (P.newPartner m e)) ≤
      P.budget v m + P.swap.budget v (P.newPartner m e) := by
  have hc : P.swap.changes (P.newPartner m e) = 1 := (P.stops_iff hx).mp ha
  have hb := P.basic_budget hv m
  have hs := hv.single (P.changes m) ha.ge
  have hw := P.child_budget hv hx
  have hn : 0 ≤ P.swap.reverse.credits v.R (P.newPartner m e) :=
    Finset.sum_nonneg fun _ _ => hv.credit _ _
  rw [hc, Weights.child, hv.H_one, if_neg (by decide : ¬2 ≤ (1 : ℕ))] at hw
  have hl := hv.first_cost
  rw [hv.H_one] at hl
  rw [Weights.charge, hc, ha, Weights.twice]
  rw [ha] at hb hs
  unfold Weights.surplus at hs
  have hh := hv.positive j hj
  have hh' := hv.positive 2 (by decide)
  have h₁ := hv.positive 1 (by decide)
  have hcst := cost_anti (x := 2*v.h 1) (y := v.h (2-1) + v.h 2 + v.h j + v.h 1)
    (by positivity) (by norm_num; linarith)
  linarith only [hb, hs, hw, hn, hl, hcst, hv.decrease 1 2 le_rfl (by decide)]

end StableMatchingBound2614.History
