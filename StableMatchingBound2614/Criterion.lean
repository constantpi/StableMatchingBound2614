import StableMatchingBound2614.Groups

namespace StableMatchingBound2614.History

open scoped Classical

variable {M W E : Type} [PartialOrder E] [Fintype E] [Fintype M] [Fintype W]
  (P : History M W E) {v : Weights}

omit [Fintype E] [Fintype M] [Fintype W] in
/-- 一人が動くかどうかを参加列で判定する。 -/
theorem active_top (x : M) : x ∈ P.active ⊤ ↔ (P.men x).Nonempty := by
  rw [active_iff]
  exact ⟨fun ⟨e, _, h⟩ => ⟨e, h⟩, fun ⟨e, h⟩ => ⟨e, LowerSet.mem_top, h⟩⟩

/-- 順方向に分岐できないなら、各初回ラベルで費用の方が大きい。 -/
theorem bills_strict [Nonempty E] (hn : ¬P.HasBranch v.h) :
    (∑ m, (P.potential v.h ⊥ ⊤ - P.potential v.h ⊥ (P.avoid m))) <
      ∑ e, P.eventBill v e := by
  let a (x : M) (e : E) := branchCost (P.pastLoss v.h ⊥ ⊤ e)
  have eq : ∑ e, P.eventBill v e = ∑ e, ∑ x ∈ P.labels e, a x e := by
    simp [a, eventBill]
  rw [eq, P.group_sum a]
  have bound (x : M) (hx : x ∈ P.active ⊤) :
      P.potential v.h ⊥ ⊤ - P.potential v.h ⊥ (P.avoid x) <
        ∑ e : E, if x ∈ P.group e then a x e else 0 := by
    obtain ⟨f, hf, hu⟩ := P.exists_group hx
    rw [Finset.sum_eq_single_of_mem f (Finset.mem_univ _) (fun g _ hne =>
      if_neg (fun hg => hne (hu g hg))), if_pos hf, P.avoid_eq hf]
    exact lt_of_not_ge (fun h => hn ⟨f, h⟩)
  apply Finset.sum_lt_sum
  · intro x _
    by_cases hx : x ∈ P.active ⊤
    · exact (bound x hx).le
    have heq : P.avoid x = ⊤ := top_unique (fun _ _ => fun ha => hx (P.active_mono le_top ha))
    have hn' : ∀ e, x ∉ P.group e := fun e he => hx (P.active_mono le_top he.1)
    simp only [if_neg (hn' _), heq, sub_self, Finset.sum_const_zero, le_refl]
  · obtain ⟨e⟩ := ‹Nonempty E›
    obtain ⟨x, _, _, hx, _⟩ := P.moves e
    exact ⟨x, Finset.mem_univ _, bound x (P.active_iff.mpr ⟨e, LowerSet.mem_top, hx⟩)⟩

/-- どちらの方向にも分岐がないと、割り当てた予算が利用可能な額を超える。 -/
theorem over_budget [Nonempty E] (hv : v.Valid) (hn : ¬P.HasBranch v.h) :
    (∑ m, P.fund v.h v.b v.R m) + (∑ w, P.swap.fund v.h v.b v.R w) <
      (∑ m, P.budget v m) + ∑ w, P.swap.budget v w :=
  (P.support_fund hv.delay hv.first hv.second hv.payments).trans_lt
    ((mul_lt_mul_of_pos_left (P.bills_strict hn) (by norm_num : (0:ℝ) < 2)).trans_le
      (P.direction_cost hv))

/-- 二方向の個人予算を加算すると、支持から得た金額だけが残る。 -/
theorem budget_identity (v : Weights) :
    (∑ m, P.budget v m) + (∑ w, P.swap.budget v w) +
      ((∑ m, P.reverse.budget v m) + ∑ w, P.reverse.swap.budget v w) =
    (∑ m, P.fund v.h v.b v.R m) + (∑ w, P.swap.fund v.h v.b v.R w) +
      ((∑ m, P.reverse.fund v.h v.b v.R m) + ∑ w, P.reverse.swap.fund v.h v.b v.R w) := by
  have hm := Finset.sum_congr (s₁ := Finset.univ) rfl (fun m _ => P.account_add v.h v.b v.R m)
  have hw := Finset.sum_congr (s₁ := Finset.univ) rfl (fun w _ => P.swap.account_add v.h v.b v.R w)
  simp only [Finset.sum_add_distrib] at hm hw
  have hsw : P.reverse.swap = P.swap.reverse := rfl
  rw [hsw]
  unfold budget
  linarith only [hm, hw]

/-- Theorem 4.1 の核。どちらかの向きに分岐できる。 -/
theorem either_branch [Nonempty E] (hv : v.Valid) : P.HasBranch v.h ∨ P.reverse.HasBranch v.h := by
  by_contra! h
  have hle := add_lt_add (P.over_budget hv h.1) (P.reverse.over_budget hv h.2)
  exact hle.ne (P.budget_identity v).symm

/-- 第4節の十分条件を第2節の帰納法へ渡す。 -/
theorem criterion (hv : v.Valid) : BranchCriterion v.h := by
  intro X Y T _ _ _ _ _ Q
  let _ := Fintype.ofFinite T
  exact Q.either_branch hv

end StableMatchingBound2614.History
