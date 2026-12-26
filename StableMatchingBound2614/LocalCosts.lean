import StableMatchingBound2614.Costs
import StableMatchingBound2614.Separate

namespace StableMatchingBound2614

open History Real

/-- 第4節で用いる重みと支払条件。添字0は次数と位置の境界用。 -/
structure Weights where
  /-- 分岐の重み。 -/
  h : ℕ → ℝ
  /-- 遅延の重み。 -/
  g : ℕ → ℝ
  /-- 支持から個人に確保する追加額。 -/
  b : ℕ → ℝ
  /-- 逆方向へ回す額。 -/
  R : ℕ → ℕ → ℝ

namespace Weights

variable (v : Weights)

/-- 次数に応じた基礎額。 -/
noncomputable def H (a : ℕ) := baseTotal v.h v.b a

/-- 初期交換からの個人の差し引き残高。 -/
noncomputable def surplus (a : ℕ) := v.H a - branchCost (2 * v.h a)

/-- 親が二度動いたことで生じる分岐減少。 -/
noncomputable def twice (a : ℕ) := v.h (a-1) + v.h a

/-- 親と逆側の子が組むときの費用。 -/
noncomputable def charge (a b c : ℕ) := branchCost (v.twice a + v.h b + v.h c)

/-- 例外交換で子が担う基本額。 -/
noncomputable def child (c : ℕ) := v.H c + v.h 1 + (if 2 ≤ c then v.h 2 else 0)

/-- 第4節の二人条件を満たす親子に必要な額。 -/
noncomputable def joint (a c : ℕ) := v.surplus a + v.child c + transfer v.R a c

/-- 一般の重みに関する Theorem 4.1 の仮定。 -/
structure Valid : Prop where
  positive : ∀ i, 0 < i → 0 < v.h i
  decrease : ∀ i j, 1 ≤ i → i ≤ j → v.h j ≤ v.h i
  delay : ∀ i, 0 ≤ v.g i ∧ v.g i ≤ v.h i
  first : v.g 1 = 0
  second : v.g 2 = 0
  bonus : ∀ i, 1 ≤ i → 0 ≤ v.b i
  early : ∀ i, 1 ≤ i → i ≤ 3 → v.b i = 0
  credit : ∀ i s, 0 ≤ v.R i s
  mono : ∀ i, Monotone (v.R i)
  sorting : ∀ i j s t, 1 ≤ i → i ≤ j → s ≤ t → v.R j t - v.R j s ≤ v.R i t - v.R i s
  payments : Payments v.h v.g v.b v.R
  firstBound : log 2 ≤ 2 * v.h 1
  thirdBound : v.h 3 ≤ 1/10
  single : ∀ d, 2 ≤ d → -v.h 2 ≤ v.surplus d
  double : ∀ a c, 3 ≤ a → 2 ≤ c →
    branchCost (v.twice a + 3/4 * v.h a + v.h c) ≤
      v.surplus a + v.H c + v.h 1 + v.h 2 + transfer v.R a c

namespace Valid

variable {v} (H : Valid v) {a b c d : ℕ}

include H

/-- 最初の変更の基礎額。 -/
theorem H_one : v.H 1 = 2 * v.h 1 := by
  simp [Weights.H, baseTotal, weightSum, H.early 1 le_rfl (by decide)]
  exact .inl (by norm_num)

/-- 次数1で初期交換の個人負担を賄える。 -/
theorem first_cost : branchCost (2*v.h 1) ≤ v.H 1 := by
  rw [H.H_one, branchCost_le_iff (by have := H.positive 1 (by decide); positivity)]
  have he := (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mp H.firstBound
  rw [exp_neg, inv_eq_one_div, ← add_div]
  exact (div_le_one (exp_pos _)).mpr (by linarith)

/-- 次数2以上での重み単調性による基本評価。 -/
theorem two_le (ha : 2 ≤ a) : 2 * v.h a ≤ v.twice a := by
  unfold twice
  linarith only [H.decrease (a-1) a (by omega) (by omega)]

/-- 多人数グループでの一人分の費用。 -/
theorem many (ha : 1 ≤ a) {k : ℕ} (hk : 2 ≤ k) :
    branchCost (k * v.h a) ≤ v.H a + v.h 1 := by
  have hpos := H.positive a ha
  have hle : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have he := cost_anti (by positivity : 0 < 2 * v.h a)
    (mul_le_mul_of_nonneg_right hle hpos.le)
  rcases ha.eq_or_lt with eq | lt
  · subst a
    exact he.trans (H.first_cost.trans (le_add_of_nonneg_right hpos.le))
  · have hd := H.single a lt
    unfold surplus at hd
    linarith only [he, hd, H.decrease 1 2 le_rfl (by decide)]

/-- 孤立した一人分を過去4以上の留保額で支払う。 -/
theorem ordinary (ha : 1 ≤ a) :
    branchCost (v.h a) ≤ v.H a + 2*v.h 1 + (if 2 ≤ a then v.h 2 else 0) := by
  have hd := cost_diff (H.positive a ha)
  by_cases h : 2 ≤ a
  · have he := H.single a h
    rw [if_pos h]
    unfold surplus at he
    linarith only [he, hd, H.firstBound]
  · have eq : a = 1 := by omega
    subst a
    rw [if_neg (by decide : ¬2 ≤ (1 : ℕ))]
    linarith only [hd, H.first_cost, H.firstBound]

/-- 次数の順に子を揃えたときの費用上界。 -/
theorem aligned (ha : 3 ≤ a) (hc : 2 ≤ c) :
    v.charge a a c ≤ v.joint a c := by
  have hpa := H.positive a (by omega)
  have hpc := H.positive c (by omega)
  have hpt := H.positive (a-1) (by omega)
  exact (cost_anti (x := v.twice a + 3/4 * v.h a + v.h c)
    (by unfold twice; positivity) (by linarith)).trans
      (by simpa only [joint, child, if_pos hc, add_assoc] using H.double a c ha hc)

/-- 一人だけ親が残る場合。初期交換の差額を一度だけ使う。 -/
theorem solo (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 2 ≤ c) :
    v.charge a b c ≤ v.joint a c + gain (v.h a) (v.h b) := by
  have hpa := H.positive a (by omega)
  have hpb := H.positive b hb
  have hd := H.double a c ha hc
  have hg := gain_nonneg hpa hpb
  unfold charge joint child
  rw [if_pos hc]
  by_cases hca : a ≤ c
  · have hle := H.decrease a c (by omega) hca
    have he := cost_anti (show 0 < 2 * v.h c by have := H.positive c (by omega); positivity)
      (show 2 * v.h c ≤ v.twice a + v.h b + v.h c by linarith [H.two_le (a := a) (by omega)])
    have h₁ := H.single a (by omega)
    have h₂ := H.single c hc
    unfold surplus at h₁ h₂ ⊢
    unfold transfer
    linarith only [he, hg, h₁, h₂, H.credit (c-1) (a-1), H.credit c (a-1),
      H.decrease 1 2 le_rfl (by decide)]
  by_cases hba : 3/4*v.h a ≤ v.h b
  · have ht := H.two_le (a := a) (by omega)
    have := cost_anti (x := v.twice a + 3/4 * v.h a + v.h c)
      (y := v.twice a + v.h b + v.h c) (by linarith [H.positive c (by omega)]) (by linarith)
    linarith only [this, hd, hg]
  · have hz : 3 * v.h a ≤ v.twice a + v.h c := by
      linarith only [H.two_le (a := a) (by omega), H.decrease c a (by omega) (by omega)]
    have extra := solo_extra hpa hpb
      ((H.decrease 3 a (by decide) ha).trans H.thirdBound) (lt_of_not_ge hba) hz
    rw [show v.twice a + v.h c + v.h b = v.twice a + v.h b + v.h c by ring,
      show v.twice a + v.h c + 3/4*v.h a = v.twice a + 3/4*v.h a + v.h c by ring] at extra
    linarith only [hd, extra]

/-- 子の逆向き費用の増分は子の次数に関して減少する。 -/
theorem transfer_sort (hab : a ≤ b) (hd : 2 ≤ d) (hdc : d ≤ c) :
    transfer v.R a d + transfer v.R b c ≤ transfer v.R a c + transfer v.R b d := by
  have h₁ := H.sorting (d-1) (c-1) (a-1) (b-1) (by omega) (by omega) (by omega)
  have h₂ := H.sorting d c (a-1) (b-1) (by omega) hdc (by omega)
  unfold transfer
  linarith only [h₁, h₂]

/-- 親二人を次数順に並べ、より大きい重みを大きい方の引数に集める。 -/
theorem two_sorted (ha : 3 ≤ a) (hab : a ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) :
    v.charge a b c + v.charge b a d ≤ v.joint a c + v.joint b d := by
  have hb := ha.trans hab
  have hab' := H.decrease a b (by omega) hab
  have ht : v.twice b ≤ v.twice a :=
    add_le_add (H.decrease (a-1) (b-1) (by omega) (by omega)) hab'
  have hx := H.positive (a-1) (by omega)
  have hy := H.positive (b-1) (by omega)
  have ha' := H.positive a (by omega)
  have hb' := H.positive b (by omega)
  have hc' := H.positive c (by omega)
  have hd' := H.positive d (by omega)
  have htx : 0 < v.twice a := add_pos hx ha'
  have hty : 0 < v.twice b := add_pos hy hb'
  unfold charge
  rcases le_total c d with hcd | hdc
  · have hle := H.decrease c d (by omega) hcd
    refine le_trans (cost_spread (a := v.twice b + v.h b + v.h d)
      (b := v.twice a + v.h a + v.h c) (by positivity) (by linarith) (by linarith) (by ring)) ?_
    rw [add_comm]
    exact add_le_add (H.aligned ha hc) (H.aligned hb hd)
  · have hle := H.decrease d c (by omega) hdc
    refine le_trans (cost_spread (a := v.twice b + v.h b + v.h c)
      (b := v.twice a + v.h a + v.h d) (by positivity) (by linarith) (by linarith) (by ring)) ?_
    refine (add_le_add (H.aligned hb hc) (H.aligned ha hd)).trans ?_
    unfold joint
    linarith only [H.transfer_sort hab hd hdc]

/-- 二人の親の費用を子とともに支払う。 -/
theorem two_parents (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) :
    v.charge a b c + v.charge b a d ≤ v.joint a c + v.joint b d := by
  rcases le_total a b with hab | hba
  · exact H.two_sorted ha hab hc hd
  · rw [add_comm, add_comm (v.joint a c)]
    exact H.two_sorted hb hba hd hc

end Valid
end Weights
end StableMatchingBound2614
