import StableMatchingBound2614.Certificate.Growth

namespace StableMatchingBound2614.Certificate

open Real History

/-- 最小値の証明書を対数の線形結合へ移す。 -/
theorem minimum_log :
    (1759 : ℝ)/10000 ≤ 7/200 * log (386/7) + log (200/193) := by
  let z : ℚ := -1759/10000
  have hb : 0 < B z := by decide +kernel
  have hb' : 0 < (B z : ℝ) := by exact_mod_cast hb
  have hmin : (1:ℝ) < (200/193 * (B z:ℝ))^200 * (386/7)^7 := by
    have hc := (Rat.cast_lt (K := ℝ)).mpr min_test
    push_cast at hc
    exact hc
  have hl := log_pos hmin
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow,
    log_mul (by positivity) hb'.ne'] at hl
  have hz := log_le_log hb' (B_le z)
  rw [log_exp, show (z:ℝ) = -1759/10000 by unfold z; push_cast; rfl] at hz
  push_cast at hl
  linarith only [hl, hz]

/-- 最小点での重み 193/200 と 7/200 を用いた対数和の下界。 -/
theorem guard_log (x : ℝ) (hx : 0 < x) :
    1759/10000 ≤ 7/100 * log x + log (1+2/x^2) := by
  let u : ℝ := 200/193
  let t : ℝ := 386/7
  have hu : 0 < u := by unfold u; norm_num
  have ht : 0 < t := by unfold t; norm_num
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr hu) (Set.mem_Ioi.mpr (show 0 < u*t/x^2 by positivity))
    (by norm_num : (0:ℝ) ≤ 193/200) (by norm_num : (0:ℝ) ≤ 7/200) (by norm_num)
  have eq : 193/200*u + 7/200*(u*t/x^2) = 1+2/x^2 := by unfold u t; ring
  simp only [smul_eq_mul, eq] at hlog
  rw [log_div (mul_pos hu ht).ne' (by positivity), log_mul hu.ne' ht.ne', log_pow,
    Nat.cast_ofNat] at hlog
  have hmin : 1759/10000 ≤ 7/200 * log t + log u := minimum_log
  linarith only [hmin, hlog]

/-- 次数29の有理数比較を実数の残額評価に変換する。 -/
theorem guard_base :
    log 2 ≤ 2 * data.surplus 29 + data.h 1 + data.h 2 + 1759/10000 := by
  have hg := double_sound guard_test
  push_cast [cast_H] at hg
  unfold Weights.surplus
  change _ ≤ 2 * (data.H 29 - branchCost (2*(h 29 : ℝ))) + (h 1 : ℝ) + (h 2 : ℝ) + _
  linarith only [log_two_bound, hg]

/-- guard の一変数評価。 -/
theorem guard (x : ℝ) (hx : 0 < x) :
    log 2 ≤ 2 * data.surplus 29 + data.h 1 + data.h 2 + 7/100*log x + log (1+2/x^2) := by
  linarith only [guard_base, guard_log x hx]

/-- 全次数の部分和は重みの極限以下である。 -/
theorem partial_weight (d : ℕ) : weightSum data.h d ≤ 10508812597/10937500000 := by
  have upper (a : ℕ) (ha : 28 ≤ a) : accum h a ≤ 10508812597/10937500000 := by
    rw [accum_tail ha, mass]
    exact sub_le_self _ (div_nonneg C_pos.le (by positivity))
  have ht : accum h d ≤ 10508812597/10937500000 := by
    by_cases hd : 28 ≤ d
    · exact upper _ hd
    have mono : Monotone (accum h) := monotone_nat_of_le_succ fun i => by
      rw [accum]
      exact le_add_of_nonneg_right (h_pos (Nat.succ_pos _)).le
    exact (mono (by omega : d ≤ 28)).trans (upper _ le_rfl)
  have hh := (Rat.cast_le (K := ℝ)).mpr ht
  rw [cast_accum] at hh
  push_cast at hh
  exact hh

/-- 2.614 より厳密に小さいという、全次数に共通の指数評価。 -/
theorem exp_weight (d : ℕ) : exp (weightSum data.h d) < 1307/500 := by
  have hl := ((Rat.cast_lt (K := ℝ)).mpr final_test).trans_le (B_le _)
  push_cast at hl
  have hb := hl.trans_le (exp_le_exp.mpr (neg_le_neg (partial_weight d)))
  rw [exp_neg, ← one_div, div_lt_div_iff₀ (by norm_num) (exp_pos _)] at hb
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 500)]
  linarith only [hb]

end StableMatchingBound2614.Certificate
