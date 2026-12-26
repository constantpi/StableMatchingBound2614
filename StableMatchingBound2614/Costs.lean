import StableMatchingBound2614.Account
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace StableMatchingBound2614

open Real

variable {x y z a b : ℝ}

/-- 正の引数に対する分岐費用は正。 -/
theorem cost_pos (hx : 0 < x) : 0 < branchCost x := by
  have h : 0 < 1 - exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  exact neg_pos.mpr (log_neg h (sub_lt_self _ (exp_pos _)))

/-- 分岐費用は減少する。 -/
theorem cost_anti (hx : 0 < x) (hxy : x ≤ y) : branchCost y ≤ branchCost x := by
  unfold branchCost
  apply neg_le_neg
  exact log_le_log (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx)))
    (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hxy)) _)

/-- 一つの項の引数を半分にしても増加は log 2 以下。 -/
theorem cost_diff (hx : 0 < x) : branchCost x ≤ branchCost (2*x) + log 2 := by
  have hp : 0 < 1 - exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hq : 0 < 1 - exp (-(2*x)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have bound : 1 - exp (-(2*x)) ≤ (1 - exp (-x)) * 2 := by
    rw [show -(2*x) = -x + -x by ring, exp_add]
    nlinarith only [sq_nonneg (1 - exp (-x))]
  have he := log_le_log hq bound
  rw [log_mul hp.ne' (by norm_num)] at he
  unfold branchCost
  linarith only [he]

/-- 分岐費用の凸性。指数の凸性と対数の凹性を順に適用する。 -/
theorem cost_convex : ConvexOn ℝ (Set.Ioi 0) branchCost := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have ex := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
  have Hx : 0 < 1 - exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx'))
  have Hy : 0 < 1 - exp (-y) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hy'))
  have hl := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr Hx) (Set.mem_Ioi.mpr Hy) ha hb hab
  simp only [smul_eq_mul] at ex hl ⊢
  have pos : 0 < a * (1 - exp (-x)) + b * (1 - exp (-y)) :=
    by
      rcases ha.eq_or_lt with heq | hlt
      · rw [← heq, zero_mul, zero_add]
        exact mul_pos (by linarith) Hy
      · exact add_pos_of_pos_of_nonneg (mul_pos hlt Hx) (mul_nonneg hb Hy.le)
  have hle : a * (1 - exp (-x)) + b * (1 - exp (-y)) ≤ 1 - exp (-(a*x + b*y)) := by
    rw [show -(a*x+b*y) = a * -x + b * -y by ring]
    linarith only [hab, ex]
  unfold branchCost
  linarith only [hl.trans (log_le_log pos hle)]

/-- 男女別の減少量の和を保つ任意の二分割で凸性を適用する。 -/
theorem cost_pair (hx : 0 < x) (hy : 0 < y) (he : x+y ≤ 2*z) :
    2 * branchCost z ≤ branchCost x + branchCost y := by
  have hc := cost_convex.2 (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hy)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hc
  have ht := cost_anti (x := (1/2)*x+(1/2)*y) (y := z) (by linarith) (by linarith)
  linarith only [hc, ht]

/-- 和が一定なら、端点を離した二つの費用の和が増える。 -/
theorem cost_spread (ha : 0 < a) (hax : a ≤ x) (hay : a ≤ y) (hs : a + b = x + y) :
    branchCost x + branchCost y ≤ branchCost a + branchCost b := by
  by_cases h : a = b
  · have h₁ : a = x := by linarith
    have h₂ : b = y := by linarith
    rw [h₁, h₂]
  have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (by linarith) h)
  let u := (x - a) / (b - a)
  let v := (y - a) / (b - a)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hax) hpos.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hay) hpos.le
  have huv : u + v = 1 := by
    rw [show u + v = _ from (add_div (x - a) (y - a) (b - a)).symm]
    exact (div_eq_iff hpos.ne').mpr (by linarith)
  have e₁ : u * b + v * a = x := by
    unfold u v
    field_simp
    nlinarith only [congrArg (fun t => t * a) hs]
  have e₂ : v * b + u * a = y := by
    nlinarith only [hs, e₁, congrArg (fun t => t * (a + b)) huv]
  have hb : 0 < b := by linarith
  have h₁ := cost_convex.2 (Set.mem_Ioi.mpr hb) (Set.mem_Ioi.mpr ha) hu hv huv
  have h₂ := cost_convex.2 (Set.mem_Ioi.mpr hb) (Set.mem_Ioi.mpr ha) hv hu ((add_comm _ _).trans huv)
  simp only [smul_eq_mul, e₁, e₂] at h₁ h₂
  linarith only [h₁, h₂, congrArg (fun t => t * (branchCost b + branchCost a)) huv]

/-- 正規化した指数減少量は引数に関して非増加。 -/
theorem one_sub_exp_ratio (hx : 0 < x) (hxy : x ≤ y) :
    x * (1 - exp (-y)) ≤ y * (1 - exp (-x)) := by
  have hy := hx.trans_le hxy
  have c := convexOn_exp.2 (Set.mem_univ (-y)) (Set.mem_univ (0 : ℝ))
    (div_nonneg hx.le hy.le) (sub_nonneg.mpr ((div_le_one hy).mpr hxy))
    (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at c
  rw [show x / y * -y = -x by field_simp] at c
  have h := mul_le_mul_of_nonneg_left c hy.le
  field_simp at h
  linarith

/-- 費用差に対する相対変化の評価。 -/
theorem cost_ratio (hx : 0 < x) (hxy : x ≤ y) :
    branchCost x - branchCost y ≤ log (y / x) := by
  have hy := hx.trans_le hxy
  have hx' := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  have hy' := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hy))
  rw [branchCost, branchCost, neg_sub_neg, ← log_div hy'.ne' hx'.ne']
  exact log_le_log (div_pos hy' hx') ((div_le_div_iff₀ hx' hx).mpr (by
    simpa only [mul_comm] using one_sub_exp_ratio hx hxy))

/-- 第4節の初期交換で生じる差額。 -/
noncomputable def gain (a b : ℝ) : ℝ :=
  branchCost (2*a) + branchCost (2*b) - 2 * branchCost (a+b)

/-- 二つの初期ラベルの差額は非負。 -/
theorem gain_nonneg (ha : 0 < a) (hb : 0 < b) : 0 ≤ gain a b :=
  sub_nonneg.mpr (cost_pair (by linarith) (by linarith) (by linarith))

/-- 差額の対数を指数の差の二乗で下から評価する。 -/
theorem gain_squared (ha : 0 < a) (hb : 0 < b) :
    ((exp (-b) - exp (-a)) / (1 - exp (-(a+b))))^2 ≤ gain a b := by
  have aux (z : ℝ) (hz : 0 < z) : 0 < 1 - exp (-z) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hz))
  have h₁ := aux (2*a) (by linarith)
  have h₂ := aux (2*b) (by linarith)
  have h₃ := aux (a+b) (by linarith)
  have hlt := Real.log_le_sub_one_of_pos (div_pos (mul_pos h₁ h₂) (pow_pos h₃ 2))
  rw [Real.log_div (mul_pos h₁ h₂).ne' (pow_pos h₃ 2).ne',
    Real.log_mul h₁.ne' h₂.ne', Real.log_pow, Nat.cast_ofNat] at hlt
  have eq : ((exp (-b) - exp (-a)) / (1 - exp (-(a+b))))^2 =
      1 - (1 - exp (-(2*a))) * (1 - exp (-(2*b))) / (1 - exp (-(a+b)))^2 := by
    rw [div_pow, eq_sub_iff_add_eq, ← add_div, div_eq_iff (pow_pos h₃ 2).ne',
      show -(2*a) = -a + -a by ring, show -(2*b) = -b + -b by ring,
      neg_add, exp_add, exp_add, exp_add]
    ring
  rw [eq]
  unfold gain branchCost
  linarith only [hlt]

/-- 差額は小さい引数の範囲で次数比に関する二次式を抑える。 -/
theorem gain_small (ha : 0 < a) (hb : 0 < b) (hle : b ≤ a) (hsmall : a ≤ 1/10) :
    4/5 * ((a-b)/(a+b))^2 ≤ gain a b := by
  have hone : 9/10 ≤ exp (-a) := by linarith only [add_one_le_exp (-a), hsmall]
  have hdiff : 9/10 * (a-b) ≤ exp (-b) - exp (-a) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (a-b)) (exp_pos (-a)).le
    rw [← exp_add, show -a + (a - b) = -b by ring] at h
    linarith only [h, mul_le_mul_of_nonneg_right hone (sub_nonneg.mpr hle)]
  have hs : 0 < 1 - exp (-(a+b)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hh : 1 - exp (-(a+b)) ≤ a + b := by linarith only [add_one_le_exp (-(a+b))]
  have ratio : 9/10 * ((a-b)/(a+b)) ≤ (exp (-b) - exp (-a)) / (1 - exp (-(a+b))) := by
    rw [← mul_div_assoc]
    exact div_le_div₀ (by linarith [sub_nonneg.mpr hle] : 0 ≤ exp (-b) - exp (-a)) hdiff hs hh
  have hnn : 0 ≤ (a-b)/(a+b) := div_nonneg (sub_nonneg.mpr hle) (by positivity)
  have hr := pow_le_pow_left₀ (mul_nonneg (by norm_num) hnn) ratio 2
  refine le_trans ?_ (gain_squared ha hb)
  nlinarith only [hr, sq_nonneg ((a-b)/(a+b))]

/-- x が 3/4 より小さいときの一親評価に必要な有理式。 -/
theorem ratio_guard {t : ℝ} (ht : 0 ≤ t) :
    (3/4-t)/(3+t) ≤ 4/5 * ((1-t)/(1+t))^2 := by
  field_simp
  nlinarith only [sq_nonneg (t - 5/8),
    mul_nonneg (sq_nonneg (t - 3/5)) (show 0 ≤ t + 6/5 by linarith),
    sq_nonneg (t - 3/5)]

/-- 一親評価で論文の三分の四の係数を下回った分を差額で吸収する。 -/
theorem solo_extra (ha : 0 < a) (hb : 0 < b) (hsmall : a ≤ 1/10)
    (hba : b < 3/4*a) (hz : 3*a ≤ z) :
    branchCost (z+b) ≤ branchCost (z+3/4*a) + gain a b := by
  have hzb : 0 < z+b := by linarith
  have hcost := cost_ratio hzb (show z+b ≤ z+3/4*a by linarith)
  have hlog := log_le_sub_one_of_pos (div_pos (by linarith : 0 < z+3/4*a) hzb)
  have hg := gain_small ha hb (by linarith) hsmall
  have hrat := ratio_guard (div_nonneg hb.le ha.le)
  have h₁ : (1-b/a)/(1+b/a) = (a-b)/(a+b) := by field_simp
  have h₂ : (3/4-b/a)/(3+b/a) = (3/4*a-b)/(3*a+b) := by field_simp
  rw [h₁, h₂] at hrat
  have inc : (z+3/4*a)/(z+b) - 1 ≤ (3/4*a-b)/(3*a+b) := by
    rw [div_sub_one hzb.ne', show z+3/4*a-(z+b) = 3/4*a-b by ring]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  exact sub_le_iff_le_add'.mp (hcost.trans (hlog.trans (inc.trans (hrat.trans hg))))

end StableMatchingBound2614
