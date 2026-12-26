import StableMatchingBound2614.PairBudget

namespace StableMatchingBound2614.History

open scoped Classical

variable {E M W : Type} [PartialOrder E] [Fintype E] [Fintype M] [Fintype W]
  (P : History M W E) {m x y : M} {e f : E} {v : Weights}

/-- 初回グループの予算から将来の親としての不足額を差し引いた額。 -/
noncomputable def available (v : Weights) (e : E) : ℝ :=
  ∑ m ∈ P.labels e, (P.budget v m - P.extra v m)

/-- 例外グループだけに計上する交換費用。 -/
noncomputable def specialBill (v : Weights) (e : E) : ℝ :=
  ∑ m, if P.ParentAt m e then branchCost (P.argument v e m) else 0

/-- 例外グループ以外に計上する交換費用。 -/
noncomputable def standardBill (v : Weights) (e : E) : ℝ :=
  if P.Exceptional e then 0 else P.normalBill v e

/-- 新規ラベルの女性の予算を反対側の親へ付け替える。 -/
noncomputable def childPool (v : Weights) (e : E) : ℝ :=
  if P.Exceptional e then ∑ m ∈ P.labels e, P.budget v m else 0

/-- 例外グループでは初期交換からただ一人の親が費用を引き受ける。 -/
theorem special_eq (v : Weights) (hx : P.ParentAt x e) :
    P.specialBill v e = branchCost (P.argument v e x) := by
  obtain ⟨a, _, hu⟩ := P.unique_parent hx.1
  rw [specialBill, Finset.sum_eq_single_of_mem x (Finset.mem_univ _) (by
    intro y _ hn
    exact if_neg fun hy => hn ((hu y hy.2).trans (hu x hx.2).symm)), if_pos hx]

/-- ラベルが一つなら子の予算は交換後の相手への予算である。 -/
theorem childPool_eq (v : Weights) (hx : P.ParentAt x e) :
    P.swap.childPool v e = P.swap.budget v (P.newPartner x e) := by
  have hg := P.exceptional_old_target hx.1 hx.2.1 hx.2.2
  have hc : (P.swap.labels e).card = 1 := by rw [labels_swap, labels_card, hx.1.2]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
  have hw : P.newPartner x e ∈ P.swap.labels e := (Set.Finite.mem_toFinset _).mpr hg
  rw [hz, Finset.mem_singleton] at hw
  rw [childPool, if_pos ((P.exceptional_swap e).mpr hx.1), hz, Finset.sum_singleton, hw]

/-- 例外交換の追加負担と反対側の子の予算を合わせた合計。 -/
theorem extras_total (v : Weights) :
    (∑ m, P.extra v m) = (∑ e, P.specialBill v e) - ∑ e, P.swap.childPool v e := by
  unfold extra
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : P.Exceptional e
  · obtain ⟨x, hx, hu⟩ := P.unique_parent h
    have hp : P.ParentAt x e := ⟨h, hx⟩
    rw [P.special_eq v hp, P.childPool_eq v hp, Finset.sum_eq_single_of_mem x (Finset.mem_univ _)
      (by intro y _ hn; exact if_neg (fun hy => hn (hu _ hy.2))), if_pos hp]
  · have hn : ∀ m, ¬ P.ParentAt m e := fun _ hm => h hm.1
    simp [specialBill, childPool, hn, P.exceptional_swap, h]

/-- 例外・通常の両方で、片側の費用二つにより男女の共通の分岐費用を抑える。 -/
theorem event_split (hv : v.Valid) (e : E) :
    2 * P.eventBill v e ≤ (P.standardBill v e + P.specialBill v e) +
      (P.swap.standardBill v e + P.swap.specialBill v e) := by
  by_cases h : P.Exceptional e
  · have h' := (P.exceptional_swap e).mpr h
    obtain ⟨x, hx, _⟩ := P.unique_parent h
    obtain ⟨y, hy, _⟩ := P.swap.unique_parent h'
    have hp : P.ParentAt x e := ⟨h, hx⟩
    have hq : P.swap.ParentAt y e := ⟨h', hy⟩
    rw [standardBill, standardBill, if_pos h, if_pos h', zero_add, zero_add,
      P.special_eq v hp, P.swap.special_eq v hq]
    exact P.exception_cost hv hp hq
  · have hn : ∀ m, ¬ P.ParentAt m e := fun _ hm => h hm.1
    have hw : ∀ w, ¬ P.swap.ParentAt w e := fun _ hw => h ((P.exceptional_swap _).mp hw.1)
    simpa only [standardBill, specialBill, P.exceptional_swap, if_neg h, if_neg (hn _),
      if_neg (hw _), Finset.sum_const_zero, add_zero] using P.normalBill_le hv e

/-- 例外以外の集計では親がいる可能性は初期交換に限られる。 -/
theorem normal_budget (hv : v.Valid) (hn : ¬P.Exceptional e) :
    P.normalBill v e ≤ P.available v e := by
  by_cases hs : P.support e = 2
  · have hk : (P.labels e).card = 2 := (P.labels_card _).trans (P.initial_pair hs).1
    obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp hk
    have hx : x ∈ P.labels e := by rw [heq]; simp
    have hy : y ∈ P.labels e := by rw [heq]; simp
    have h : P.Initial e x y := ⟨hs, (Set.Finite.mem_toFinset _).mp hx,
      (Set.Finite.mem_toFinset _).mp hy, hxy⟩
    rw [available, Finset.sum_sub_distrib]
    exact le_sub_iff_add_le.mpr (P.pair_budget hv h)
  have zero (x) (hx : x ∈ P.labels e) : P.extra v x = 0 :=
    P.extra_zero v (fun _ hp => hs (P.parent_initial hp ((Set.Finite.mem_toFinset _).mp hx)).1)
  rw [available, Finset.sum_congr rfl (fun x hx => (show P.budget v x - P.extra v x = P.budget v x from by rw [zero x hx, sub_zero]))]
  by_cases hlarge : 4 ≤ P.support e
  · exact P.late_budget hv hlarge
  by_cases hg : 3 ≤ (P.labels e).card
  · exact P.many_budget hv hg
  have hlow : 2 ≤ P.support e := P.two_active (I := LowerSet.Iic e) (e := e) (le_refl e)
  have hthree : P.support e = 3 := by omega
  rw [P.labels_card] at hg
  have h2 := P.no_two_new hthree
  have empty : (P.labels e) = ∅ := Finset.card_eq_zero.mp (by
    rw [labels_card]
    have h1 : (P.group e).ncard ≠ 1 := fun hc => hn ⟨hthree, hc⟩
    rcases Nat.eq_zero_or_pos (P.group e).ncard with hz | hp
    · exact hz
    · exact (h2 (le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hg))
        (Nat.succ_le_of_lt (lt_of_le_of_ne hp (Ne.symm h1))))).elim)
  simp [normalBill, empty]

omit [Fintype W] in
/-- 初期イベントごとに個人をまとめ直す有限和恒等式。 -/
theorem group_sum (a : M → E → ℝ) :
    (∑ e, ∑ x ∈ P.labels e, a x e) =
      ∑ x, ∑ e : E, if x ∈ P.group e then a x e else 0 := by
  rw [Finset.sum_comm (f := fun x e => if x ∈ P.group e then a x e else 0)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_filter]
  have eq : P.labels e = Finset.univ.filter (fun x => x ∈ P.group e) := by
    ext x
    simp [labels]
  rw [eq]

omit [Fintype W] in
/-- 動かなかったラベルを除き、グループ和は各人の和になる。 -/
theorem group_total (a : M → ℝ) (hn : ∀ x ∉ P.active ⊤, 0 ≤ a x) :
    (∑ e, ∑ x ∈ P.labels e, a x) ≤ ∑ x, a x := by
  rw [P.group_sum (fun x _ => a x)]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : x ∈ P.active ⊤
  · obtain ⟨f, hf, hu⟩ := P.exists_group h
    rw [Finset.sum_eq_single_of_mem f (Finset.mem_univ _) (fun g _ hne =>
      if_neg (fun hg => hne (hu g hg))), if_pos hf]
  · have ht : ∀ e, x ∉ P.group e := fun e he => h (P.active_mono le_top he.1)
    simp only [if_neg (ht _), Finset.sum_const_zero]
    exact hn x h

/-- 例外交換の子には将来の親負担を割り当てない。 -/
theorem exceptional_extra (v : Weights) (h : P.Exceptional e) (hx : x ∈ P.group e) :
    P.extra v x = 0 := by
  exact P.extra_zero v fun _ hp => (by
    have := (P.parent_initial hp hx).1
    rw [h.1] at this
    contradiction)

/-- 初回ラベル単位の通常費用と例外の子の予算を合わせる。 -/
theorem standard_total (hv : v.Valid) :
    (∑ e, P.standardBill v e) + (∑ e, P.childPool v e) ≤
      (∑ m, P.budget v m) - (∑ m, P.extra v m) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (P.group_total (fun x => P.budget v x - P.extra v x) ?_)
  · apply Finset.sum_le_sum
    intro e _
    by_cases hx : P.Exceptional e
    · rw [standardBill, childPool, if_pos hx, if_pos hx, zero_add]
      apply Finset.sum_le_sum
      intro x h
      rw [P.exceptional_extra v hx ((Set.Finite.mem_toFinset _).mp h), sub_zero]
    · rw [standardBill, childPool, if_neg hx, if_neg hx, add_zero]
      exact P.normal_budget hv hx
  · intro x hx
    rw [P.extra_zero v (fun e hp => hx (P.active_mono le_top hp.2.2)), sub_zero]
    exact P.budget_nonneg hv x

/-- 一方向における割当額と交換費用の総和比較。 -/
theorem direction_cost (hv : v.Valid) :
    2 * ∑ e, P.eventBill v e ≤ (∑ m, P.budget v m) + ∑ w, P.swap.budget v w := by
  have hs := P.standard_total hv
  have ht := P.swap.standard_total hv
  rw [P.extras_total v] at hs
  rw [P.swap.extras_total v] at ht
  have eq : P.swap.swap.childPool v = P.childPool v := by
    funext t
    have hg : P.swap.swap.labels t = P.labels t := by
      ext x
      simp only [labels, Set.Finite.mem_toFinset]
      exact Iff.rfl
    rw [childPool, childPool, hg, P.swap.exceptional_swap, P.exceptional_swap]
    rfl
  rw [eq] at ht
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun e _ => P.event_split hv e)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hu
  linarith only [hu, hs, ht]

end StableMatchingBound2614.History
