import StableMatchingBound2614.EventCost

namespace StableMatchingBound2614.History

open scoped Classical

variable {E M W : Type} [PartialOrder E] [Finite E] [Fintype M] [Fintype W]
  (P : History M W E) {m x y : M} {e f : E} {v : Weights}

/-- 初期交換の両端。 -/
def Initial (f : E) (x y : M) : Prop :=
  P.support f = 2 ∧ x ∈ P.group f ∧ y ∈ P.group f ∧ x ≠ y

/-- 初期交換のラベル集合を二人で表示する。 -/
theorem Initial.labels (h : P.Initial f x y) : P.labels f = {x,y} := by
  have hc : (P.labels f).card = 2 := (P.labels_card _).trans (P.initial_pair h.1).1
  refine Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)
  · exact Finset.insert_subset ((Set.Finite.mem_toFinset _).mpr h.2.1)
      (Finset.singleton_subset_iff.mpr ((Set.Finite.mem_toFinset _).mpr h.2.2.1))
  · rw [Finset.card_pair h.2.2.2, hc]

/-- 親が最初に参加した交換は過去でただ一つの初期交換である。 -/
theorem parent_initial (hp : P.ParentAt m e) (hg : m ∈ P.group f) :
    P.support f = 2 ∧ f < e ∧ P.active (LowerSet.Iio e) = P.group f := by
  obtain ⟨i, hi, hs, _, eq⟩ := P.exceptional_past hp.1
  have hm : m ∈ P.group i := eq ▸ hp.2.2
  have hif := (P.group_iff.mp hm).unique (P.group_iff.mp hg)
  subst i
  exact ⟨hs, hi, eq⟩

/-- 親の初期交換に参加したもう一人。 -/
theorem parent_sibling (hp : P.ParentAt m e) : ∃ f y, P.Initial f m y := by
  obtain ⟨f, _, hs, _, eq⟩ := P.exceptional_past hp.1
  have hm : m ∈ P.group f := eq ▸ hp.2.2
  obtain ⟨y, hy, hne⟩ := Set.exists_ne_of_one_lt_ncard
    (show 1 < (P.group f).ncard from (P.initial_pair hs).1.ge) m
  exact ⟨f, y, hs, hm, hy, hne.symm⟩

/-- 親の最初の相手交換におけるもう一方の相手の重み。 -/
noncomputable def siblingWeight (v : Weights) (m : M) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y => y ≠ m ∧ ∃ f, m ∈ P.group f ∧ y ∈ P.group f), v.h (P.changes y)

/-- 相方の重みを二人グループから読む。 -/
theorem sibling_eq (h : P.Initial f x y) (v : Weights) :
    P.siblingWeight v x = v.h (P.changes y) := by
  have eq : Finset.univ.filter (fun z => z ≠ x ∧ ∃ i, x ∈ P.group i ∧ z ∈ P.group i) = {y} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, i, hx, hz⟩
      have hif := (P.group_iff.mp hx).unique (P.group_iff.mp h.2.1)
      subst i
      have hz' : z ∈ P.labels f := (Set.Finite.mem_toFinset _).mpr hz
      rw [Initial.labels P h, Finset.mem_insert, Finset.mem_singleton] at hz'
      exact hz'.resolve_left hn
    · rintro rfl
      exact ⟨h.2.2.2.symm, f, h.2.1, h.2.2.1⟩
  rw [siblingWeight, eq, Finset.sum_singleton]

/-- 例外交換で旧ラベルから反対側の新ラベルへ寄与を付け替えた後の引数。 -/
noncomputable def argument (v : Weights) (e : E) (m : M) :=
  v.twice (P.changes m) + P.siblingWeight v m + v.h (P.swap.changes (P.newPartner m e))

/-- 親側のポテンシャル減少は初期交換と二度目の親の変更を含む。 -/
theorem old_loss (hv : v.Valid) (hp : P.ParentAt m e) :
    v.twice (P.changes m) + P.siblingWeight v m + P.firstLoss v e ≤ ∑ x, P.loss v.h e x := by
  classical
  obtain ⟨f, y, h⟩ := P.parent_sibling hp
  have hfy := P.parent_initial hp h.2.1
  have hmy := h.2.2.2
  have hyf := (P.group_iff.mp h.2.2.1).1
  have h₂ : degree ⊥ (LowerSet.Iic e) (P.men m) = 2 := by
    rw [degree_through hp.2.1, P.parent_second hp]
  have h₁ : degree ⊥ (LowerSet.Iic e) (P.men y) = 1 := by
    have hyn : e ∉ P.men y := by
      intro he
      obtain ⟨z, _, hu⟩ := P.unique_parent hp.1
      exact hmy ((hu m hp.2).trans (hu y ⟨he, hfy.2.2.symm ▸ h.2.2.1⟩).symm)
    have eq : remaining ⊥ (LowerSet.Iic e) ∩ P.men y = {f} := by
      ext t
      constructor
      · rintro ⟨⟨ht, _⟩, hy⟩
        exact (P.exceptional_past hp.1 |>.choose_spec.2.2.1 t).mp
          ((show t ≤ e from ht).lt_of_ne (fun eq => hyn (eq ▸ hy))) |>.trans
          ((P.only_past (e := e) (by rw [hfy.2.2, (P.initial_pair h.1).1]) hfy.2.1 _
            |>.mp (P.exceptional_past hp.1).choose_spec.1))
      · rintro rfl
        exact ⟨⟨hfy.2.1.le, by simp⟩, hyf⟩
    rw [degree, eq, Set.ncard_singleton]
  have ha : P.changes m = 2 + degree (LowerSet.Iic e) ⊤ (P.men m) := by
    rw [changes, degree_add (show ⊥ ≤ LowerSet.Iic e from bot_le) le_top, h₂]
  have old : v.twice (P.changes m) = P.loss v.h e m := by
    rw [loss_eq, h₂, Weights.twice, ha, Finset.sum_range_succ, Finset.sum_range_succ]
    simp [add_comm, ← add_assoc]
  have young : v.h (P.changes y) ≤ P.loss v.h e y := by
    simpa using P.loss_ge (e := e) (m := y) (d := 1) hv h₁.ge
  have hdis : Disjoint ({m,y} : Finset M) (P.labels e) := by
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    have hpast : t ∈ P.active (LowerSet.Iio e) := by
      rw [hfy.2.2]
      rcases Finset.mem_insert.mp ht with rfl | hy
      · exact h.2.1
      · exact (Finset.mem_singleton.mp hy).symm ▸ h.2.2.1
    exact ((Set.Finite.mem_toFinset _).mp ht').2 hpast
  rw [P.sibling_eq h, old]
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({m,y} ∪ P.labels e)) (f := P.loss v.h e)
    (fun z _ _ => by simpa using P.loss_ge (e := e) (m := z) hv (Nat.zero_le _))
  rw [Finset.sum_union hdis, Finset.sum_pair hmy] at hsum
  exact le_trans (add_le_add (add_le_add le_rfl young)
    (Finset.sum_le_sum (fun _ hz => P.first_loss hv ((Set.Finite.mem_toFinset _).mp hz)))) hsum

/-- 子の性別を入れ替えた二つの引数で一つの例外交換を支払う。 -/
theorem exception_cost (hv : v.Valid) {x : W} (hm : P.ParentAt m e) (hx : P.swap.ParentAt x e) :
    2 * P.eventBill v e ≤ branchCost (P.argument v e m) + branchCost (P.swap.argument v e x) := by
  have arg_pos {X Y : Type} [Fintype X] [Fintype Y] (Q : History X Y E) {z : X}
      (hz : Q.ParentAt z e) : 0 < Q.argument v e z := by
    obtain ⟨t, a, hi⟩ := Q.parent_sibling hz
    have hpa : 0 < Q.changes z := lt_of_le_of_lt (Nat.zero_le _) (Q.pos_lt hz.2.1)
    have hpb : 0 < Q.changes a := lt_of_le_of_lt (Nat.zero_le _) (Q.pos_lt (Q.group_iff.mp hi.2.2.1).1)
    have hpc : 0 < Q.swap.changes (Q.newPartner z e) :=
      lt_of_le_of_lt (Nat.zero_le _) (Q.swap.pos_lt (m := Q.newPartner z e) (Q.new_woman hz.2.1))
    have h₂ : 2 ≤ Q.changes z := by
      have h := Q.pos_lt hz.2.1
      rw [Q.parent_second hz] at h
      exact h
    rw [argument, Q.sibling_eq hi, Weights.twice]
    exact add_pos (add_pos (add_pos (hv.positive _ (by omega)) (hv.positive _ hpa))
      (hv.positive _ hpb)) (hv.positive _ hpc)
  have child_eq {X Y : Type} [Fintype X] [Fintype Y] (Q : History X Y E) {z : X}
      (hz : Q.ParentAt z e) : Q.swap.firstLoss v e = v.h (Q.swap.changes (Q.newPartner z e)) := by
    have hg := Q.exceptional_old_target hz.1 hz.2.1 hz.2.2
    have eq : Q.swap.labels e = {Q.newPartner z e} := by
      exact Finset.card_eq_one.mp (show (Q.swap.labels e).card = 1 by
        rw [labels_swap, labels_card, hz.1.2]) |>.elim fun w hw => by
          have hw' : Q.newPartner z e ∈ Q.swap.labels e := (Set.Finite.mem_toFinset _).mpr hg
          rw [hw, Finset.mem_singleton] at hw'
          rw [hw, hw']
    rw [firstLoss, eq, Finset.sum_singleton]
  rw [eventBill, labels_card, hm.1.2, Nat.cast_one, one_mul]
  refine cost_pair (arg_pos P hm) (arg_pos P.swap hx) ?_
  rw [P.pastLoss_eq]
  have hy := P.old_loss hv hm
  have hz := P.swap.old_loss hv hx
  rw [child_eq P hm] at hz
  have hy' : P.swap.swap.firstLoss v e = P.firstLoss v e := by
    have heq : P.swap.swap.labels e = P.labels e := by
      ext m
      simp only [labels, Set.Finite.mem_toFinset]
      exact Iff.rfl
    rw [firstLoss, heq]
    rfl
  rw [← hy', child_eq P.swap hx] at hy
  unfold argument
  linarith only [hy, hz]

end StableMatchingBound2614.History
