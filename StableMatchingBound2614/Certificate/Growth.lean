import StableMatchingBound2614.Certificate.Payments
import StableMatchingBound2614.Certificate.Checks
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace StableMatchingBound2614.Certificate

open Real History

variable {d a c : ℕ}

/-- 分岐費用の引数を小さくしたときの増加量。 -/
theorem cost_growth (hd : 29 ≤ d) :
    branchCost (2 * data.h (d+1)) - branchCost (2 * data.h d) ≤
      2*(d : ℝ)/((d:ℝ)^2-1) := by
  have hpos : 0 < data.h (d+1) := Rat.cast_pos.mpr (h_pos (Nat.succ_pos d))
  have hle : data.h (d+1) ≤ data.h d := Rat.cast_le.mpr (h_step (by omega))
  have hcost := cost_ratio (mul_pos (by norm_num : (0:ℝ) < 2) hpos)
    (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 2))
  refine hcost.trans ?_
  have hd' : (29:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hm : (0:ℝ) < (d:ℝ) - 1 := by linarith
  have hc : (0:ℝ) < C := Rat.cast_pos.mpr C_pos
  have eq : 2 * data.h d / (2 * data.h (d+1)) = ((d:ℝ)+1)/(d-1) := by
    simp only [data, h_tail hd, h_tail (show 29 ≤ d+1 by omega), Rat.cast_div,
      Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
    push_cast
    rw [add_sub_cancel_right]
    field_simp
  rw [eq]
  have hq : 1 ≤ ((d:ℝ)+1)/(d-1) := (one_le_div hm).mpr (by linarith)
  have hlog := Real.self_le_sinh_iff.mpr (log_nonneg hq)
  rw [sinh_eq, exp_log (by linarith), exp_neg, exp_log (by linarith)] at hlog
  refine hlog.trans (le_of_eq ?_)
  rw [inv_div, show (d:ℝ)^2 - 1 = (d+1)*(d-1) by ring]
  field_simp
  ring

/-- 変更の支払基礎額の尾部の差分公式。 -/
theorem H_step (hd : 29 ≤ d) :
    data.H (d+1) = data.H d + (1+414/1000)*(C:ℝ)/d +
      (1-23/100)*C/(d*((d:ℝ)+1)) := by
  rw [← cast_H, ← cast_H, H, accum, b_tail (by omega), h_tail (by omega)]
  push_cast
  have hp : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [add_sub_cancel_right, H]
  field_simp
  ring

/-- 対数増加評価に必要な定数の余裕。 -/
theorem growth_arithmetic {x : ℝ} (hx : 29 ≤ x) :
    7/100/(x-1) ≤ (1+414/1000)*(C:ℝ)/x + (1-23/100)*C/(x*(x+1)) - 2*x/(x^2-1) := by
  have ht : 2+7/100 ≤ (1+414/1000)*(C:ℝ) := by norm_num [C]
  have hlin : 2+7/100*(x+1) ≤ (1-23/100)*(C:ℝ)*(x-1) := by
    norm_num [C]
    linarith
  have hp : 0 < x := by linarith
  have hm : 0 < x-1 := by linarith
  rw [show x^2-1 = (x+1)*(x-1) by ring]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg hm.le (show 0 ≤ x+1 by linarith)), hlin]

/-- 論文の growth。不足分を回収した後も次数比の対数に比例する余裕がある。 -/
theorem gain_step (hd : 29 ≤ d) :
    7/100 * log ((d:ℝ)/(d-1)) ≤ data.surplus (d+1) - data.surplus d := by
  have hd' : (29:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hm : (0:ℝ) < (d:ℝ) - 1 := by linarith
  have ht := log_le_sub_one_of_pos (div_pos hp hm)
  rw [div_sub_one hm.ne', show (d:ℝ)-(d-1) = 1 by ring] at ht
  unfold Weights.surplus
  rw [H_step hd]
  have hh := growth_arithmetic hd'
  have hk := cost_growth hd
  have h1 : 7/100 * log ((d:ℝ)/(d-1)) ≤ 7/100 / ((d:ℝ)-1) := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 7/100)
  refine (h1.trans hh).trans ?_
  linarith only [hk]

/-- 増分を足し合わせて次数の比の対数に変換する。 -/
theorem gain_between (hc : 29 ≤ c) (ha : c ≤ a) :
    data.surplus c + 7/100 * log (((a:ℝ)-1)/(c-1)) ≤ data.surplus a := by
  have hcp : (0:ℝ) < (c:ℝ) - 1 := by
    have hle : (29:ℝ) ≤ c := by exact_mod_cast hc
    linarith
  induction a, ha using Nat.le_induction with
  | base => simp [hcp.ne']
  | succ a ha ih =>
    have ha' : (29:ℝ) ≤ a := by exact_mod_cast hc.trans ha
    have hp : (0:ℝ) < (a:ℝ) - 1 := by linarith
    have hp' : (0:ℝ) < a := by linarith
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, log_div hp'.ne' hcp.ne']
    rw [log_div hp.ne' hcp.ne'] at ih
    have step := gain_step (hc.trans ha)
    rw [log_div hp'.ne' hp.ne'] at step
    linarith only [step, ih]

/-- 29以上での差し引き残高は単調増加する。 -/
theorem surplus_mono (hc : 29 ≤ c) (ha : c ≤ a) : data.surplus c ≤ data.surplus a := by
  have ht : (29:ℝ) ≤ c := by exact_mod_cast hc
  have ht' : (c:ℝ) ≤ a := by exact_mod_cast ha
  have hm := log_nonneg ((one_le_div (show 0 < (c:ℝ)-1 by linarith)).mpr (by linarith : (c:ℝ)-1 ≤ a-1))
  linarith only [gain_between hc ha, hm]

end StableMatchingBound2614.Certificate
