import StableMatchingBound2614.Budget
import Mathlib.Analysis.Convex.Jensen

namespace StableMatchingBound2614.History

variable {E M W : Type} [PartialOrder E] [Finite E] (P : History M W E)
  {m : M} {e f : E} {v : Weights}

/-- 一人の過去消去に伴う減少量。 -/
noncomputable def loss (h : ℕ → ℝ) (e : E) (m : M) : ℝ :=
  weightSum h (P.changes m) - weightSum h (degree (LowerSet.Iic e) ⊤ (P.men m))

/-- 各人の過去費用は取り除く変更の末尾重みの和。 -/
theorem loss_eq (h : ℕ → ℝ) (e : E) (m : M) :
    P.loss h e m =
      ∑ i ∈ Finset.range (degree ⊥ (LowerSet.Iic e) (P.men m)),
        h (degree (LowerSet.Iic e) ⊤ (P.men m) + i + 1) := by
  have hd := degree_add (show (⊥ : LowerSet E) ≤ LowerSet.Iic e from bot_le) le_top (P.men m)
  rw [loss, changes, hd, Nat.add_comm, weightSum_add, add_sub_cancel_left]

/-- 過去に少なくとも一度動いた人の寄与。 -/
theorem loss_ge (hv : v.Valid) {d : ℕ} (hd : d ≤ degree ⊥ (LowerSet.Iic e) (P.men m)) :
    d * v.h (P.changes m) ≤ P.loss v.h e m := by
  have hle := degree_add (show (⊥ : LowerSet E) ≤ LowerSet.Iic e from bot_le) le_top (P.men m)
  rw [loss_eq]
  calc
    _ = ∑ _i ∈ Finset.range d, v.h (P.changes m) := by simp
    _ ≤ ∑ i ∈ Finset.range d, v.h (degree (LowerSet.Iic e) ⊤ (P.men m) + i + 1) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact hv.decrease _ _ (by omega) (by unfold changes; omega)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hd)
      (fun _ _ _ => (hv.positive _ (Nat.succ_pos _)).le)

/-- 新規ラベルの各項を取り出す。 -/
theorem first_loss (hv : v.Valid) (hx : m ∈ P.group e) :
    v.h (P.changes m) ≤ P.loss v.h e m := by
  have h := P.loss_ge (m := m) (e := e) (d := 1) hv (by
    rw [degree_through (P.group_iff.mp hx).1]; omega)
  simpa using h

variable [Fintype M] [Fintype W]

/-- イベントのラベルの集合を有限和で扱う。 -/
noncomputable def labels (e : E) : Finset M := (Set.toFinite (P.group e)).toFinset

/-- 新規ラベルの男女別の費用減少の下界。 -/
noncomputable def firstLoss (v : Weights) (e : E) : ℝ :=
  ∑ m ∈ P.labels e, v.h (P.changes m)

omit [Fintype W] in
/-- 全額は新規ラベルだけの費用減少以上。 -/
theorem firstLoss_le (hv : v.Valid) (e : E) :
    P.firstLoss v e ≤ ∑ m, P.loss v.h e m := by
  refine le_trans (Finset.sum_le_sum (s := P.labels e)
    (fun m hm => P.first_loss hv ((Set.Finite.mem_toFinset _).mp hm))) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
    intro m _ _
    simpa using P.loss_ge (m := m) (e := e) (d := 0) hv (Nat.zero_le _))

omit [Finite E] in
/-- 左右の片側ずつの費用減少を合わせると全体の減少の二倍。 -/
theorem pastLoss_eq (h : ℕ → ℝ) (e : E) :
    2 * P.pastLoss h ⊥ ⊤ e = (∑ m, P.loss h e m) + ∑ w, P.swap.loss h e w := by
  simp only [pastLoss, potential, loss, changes, takeEvent, bot_sup_eq, Finset.sum_sub_distrib]
  rw [show P.swap.men = P.women from rfl]
  ring

omit [Finite E] [Fintype W] in
/-- 新しいラベルの大きさ。 -/
theorem labels_card (e : E) : (P.labels e).card = (P.group e).ncard :=
  (Set.ncard_eq_toFinset_card _).symm

omit [Finite E] in
/-- 方向ごとにした評価でもラベル数は一致。 -/
theorem labels_swap (e : E) : (P.swap.labels e).card = (P.labels e).card := by
  rw [labels_card, labels_card, group_card_swap]

omit [Fintype W] in
/-- 一人以上の初参加があれば片側の減少は正。 -/
theorem firstLoss_pos (hv : v.Valid) (hn : (P.labels e).Nonempty) :
    0 < P.firstLoss v e := by
  apply Finset.sum_pos _ hn
  intro m hm
  have hg : m ∈ P.group e := (Set.Finite.mem_toFinset _).mp hm
  exact hv.positive _ (lt_of_le_of_lt (Nat.zero_le _) (P.pos_lt (P.group_iff.mp hg).1))

/-- あるイベントで動いたラベル数を乗じた費用。 -/
noncomputable def eventBill (v : Weights) (e : E) :=
  (P.labels e).card * branchCost (P.pastLoss v.h ⊥ ⊤ e)

/-- 通常のグループの片側で必要な費用。 -/
noncomputable def normalBill (v : Weights) (e : E) :=
  (P.labels e).card * branchCost (P.firstLoss v e)

/-- 通常グループの男女別減少への凸性の適用。 -/
theorem normalBill_le (hv : v.Valid) (e : E) :
    2 * P.eventBill v e ≤ P.normalBill v e + P.swap.normalBill v e := by
  by_cases hn : (P.labels e).Nonempty
  · have hn' : (P.swap.labels e).Nonempty := by
      rw [← Finset.card_pos, labels_swap]
      exact Finset.card_pos.mpr hn
    have hc := cost_pair (P.firstLoss_pos hv hn) (P.swap.firstLoss_pos hv hn')
      (show P.firstLoss v e + P.swap.firstLoss v e ≤ 2 * P.pastLoss v.h ⊥ ⊤ e by
        rw [pastLoss_eq]
        exact add_le_add (P.firstLoss_le hv e) (P.swap.firstLoss_le hv e))
    rw [eventBill, normalBill, normalBill, labels_swap, ← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  · rw [eventBill, normalBill, normalBill, labels_swap, Finset.not_nonempty_iff_eq_empty.mp hn]
    simp

omit [Fintype W] in
/-- 各新規ラベルに平均を割り当てて凸性を用いる。 -/
theorem normal_jensen (hv : v.Valid) (hn : (P.labels e).Nonempty) :
    P.normalBill v e ≤ ∑ m ∈ P.labels e, branchCost ((P.labels e).card * v.h (P.changes m)) := by
  let k := ((P.labels e).card : ℝ)
  have hk : 0 < k := Nat.cast_pos.mpr (Finset.card_pos.mpr hn)
  have eq : (∑ _ ∈ P.labels e, k⁻¹) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hk.ne'
  have hc := cost_convex.map_sum_le (w := fun _ => k⁻¹)
    (p := fun x => k * v.h (P.changes x)) (fun _ _ => (inv_pos.mpr hk).le) eq (by
      intro m hm
      exact mul_pos hk (hv.positive _ (lt_of_le_of_lt (Nat.zero_le _)
        (P.pos_lt (P.group_iff.mp ((Set.Finite.mem_toFinset _).mp hm)).1))))
  simp only [smul_eq_mul, inv_mul_cancel_left₀ hk.ne', ← Finset.mul_sum] at hc
  exact (le_inv_mul_iff₀ hk).mp hc

omit [Fintype W] in
/-- 例外でない3ラベル以上のグループの評価。 -/
theorem many_budget (hv : v.Valid) (hg : 3 ≤ (P.labels e).card) :
    P.normalBill v e ≤ ∑ m ∈ P.labels e, P.budget v m := by
  refine (P.normal_jensen hv (Finset.card_pos.mp (by omega))).trans ?_
  apply Finset.sum_le_sum
  intro m hm
  have hgm : m ∈ P.group e := (Set.Finite.mem_toFinset _).mp hm
  have hd : 1 ≤ P.changes m := lt_of_le_of_lt (Nat.zero_le _) (P.pos_lt (P.group_iff.mp hgm).1)
  have hs : 3 ≤ P.support e := by
    rw [support_split, ← labels_card]
    omega
  exact (hv.many hd (by omega)).trans (P.group_budget hv hgm hs)

omit [Fintype W] in
/-- 支持が既に4以上の小グループの評価。 -/
theorem late_budget (hv : v.Valid) (hs : 4 ≤ P.support e) :
    P.normalBill v e ≤ ∑ m ∈ P.labels e, P.budget v m := by
  by_cases hn : (P.labels e).Nonempty
  · refine (P.normal_jensen hv hn).trans ?_
    apply Finset.sum_le_sum
    intro m hm
    have hg : m ∈ P.group e := (Set.Finite.mem_toFinset _).mp hm
    have hd : 1 ≤ P.changes m := lt_of_le_of_lt (Nat.zero_le _) (P.pos_lt (P.group_iff.mp hg).1)
    have hle : (1 : ℝ) ≤ (P.labels e).card := by exact_mod_cast Finset.card_pos.mpr hn
    exact (cost_anti (hv.positive _ hd) (le_mul_of_one_le_left (hv.positive _ hd).le hle)).trans
      (P.large_budget hv hg hs)
  · simp [normalBill, Finset.not_nonempty_iff_eq_empty.mp hn]

end StableMatchingBound2614.History
