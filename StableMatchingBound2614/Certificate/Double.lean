import StableMatchingBound2614.Certificate.Guard

namespace StableMatchingBound2614.Certificate

open Real History

variable {a c : ℕ}

/-- 表の重みの正値性を実数で使用する。 -/
theorem positive (i : ℕ) (hi : 0 < i) : 0 < data.h i := Rat.cast_pos.mpr (h_pos hi)

/-- 実重みの単調性。 -/
theorem decrease (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : data.h j ≤ data.h i :=
  Rat.cast_le.mpr (h_decrease hi hij)

/-- 逆向きの支払額は非負である。 -/
theorem credit_pos (i s : ℕ) : 0 ≤ data.R i s := by
  change 0 ≤ (R i s : ℝ)
  unfold R r
  positivity

/-- 支持が大きくなれば逆向きの支払額は増える。 -/
theorem credit_inc (i : ℕ) : Monotone (data.R i) := by
  intro s t hst
  apply Rat.cast_le.mpr
  unfold R r
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le_sub_right hst _)) (by positivity)

/-- 親の次数についての逆向き支払額の単調性。 -/
theorem transfer_inc (c : ℕ) : Monotone (fun a => transfer data.R a c) := by
  intro a b hab
  exact add_le_add (credit_inc _ (Nat.sub_le_sub_right hab _))
    (credit_inc _ (Nat.sub_le_sub_right hab _))

/-- 第4節の一人条件を全次数に拡張する。 -/
theorem single (d : ℕ) (hd : 2 ≤ d) : -data.h 2 ≤ data.surplus d := by
  have finite (i : ℕ) (hi : 2 ≤ i) (hn : i ≤ 29) : -data.h 2 ≤ data.surplus i := by
    have hh := single_sound (single_test i hi hn)
    rw [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, cast_H] at hh
    rw [Weights.surplus]
    change -(h 2 : ℝ) ≤ data.H i - branchCost (2 * (h i : ℝ))
    linarith only [hh]
  by_cases hn : d ≤ 29
  · exact finite d hd hn
  · exact (finite 29 (by decide) le_rfl).trans (surplus_mono le_rfl (by omega))

/-- 二人条件における L の引数。 -/
noncomputable def arg (a c : ℕ) := data.twice a + 3/4*data.h a + data.h c

/-- 検査する結論を個人の残額で対称に表示する。 -/
def Goal (a c : ℕ) : Prop := branchCost (arg a c) ≤
  data.surplus a + data.H c + data.h 1 + data.h 2 + transfer data.R a c

/-- 引数が子の基本重みの二倍ある場合は一人条件で支払える。 -/
theorem easy (ha : 3 ≤ a) (hc : 2 ≤ c) (ht : 2*data.h c ≤ arg a c) : Goal a c := by
  have hc' := positive c (by omega)
  have hh := cost_anti (by positivity : 0 < 2 * data.h c) ht
  have hy := single c hc
  unfold Weights.surplus at hy
  unfold Goal transfer
  linarith only [hh, hy, single a (by omega), decrease 1 2 le_rfl (by decide),
    credit_pos (c-1) (a-1), credit_pos c (a-1)]

/-- 子の次数が親以上のときの簡約。 -/
theorem easy_ordered (ha : 3 ≤ a) (hc : 2 ≤ c) (hac : a ≤ c) : Goal a c := by
  apply easy ha hc
  unfold arg Weights.twice
  linarith only [decrease a c (by omega) hac, positive a (by omega), positive (a-1) (by omega)]

/-- 表に基づく比較結果を分岐費用に戻す。 -/
theorem sample_bound (ha : 3 ≤ a) (ha' : a ≤ 110) (hc : 2 ≤ c)
    (hc' : c ≤ 28) (hca : c < a) :
    branchCost (if a < 110 then arg a c else data.h c) ≤
      data.surplus a + data.H c + data.h 1 + data.h 2 + transfer data.R a c := by
  have ht := double_test a c ha ha' hc hc' hca
  unfold sample D at ht
  have hu := double_sound ht
  push_cast [cast_H] at hu
  unfold Weights.surplus
  change _ ≤ data.H a - branchCost (2*(h a:ℝ)) + data.H c + (h 1:ℝ) + (h 2:ℝ) +
    ((R (c-1) (a-1) : ℝ) + (R c (a-1) : ℝ))
  have eq : (if a < 110 then arg a c else data.h c) =
      (h c : ℝ) + ((if a < 110 then h (a-1) + h a + 3/4 * h a else 0 : ℚ) : ℝ) := by
    split <;> simp [arg, Weights.twice, data, add_comm]
  rw [eq]
  linarith only [hu]

/-- c が有限表内のすべての次数対を扱う。 -/
theorem head_double (ha : 3 ≤ a) (hc : 2 ≤ c) (hc' : c ≤ 28) (hca : c < a) :
    Goal a c := by
  by_cases hn : a < 110
  · have ht := sample_bound ha hn.le hc hc' hca
    rwa [if_pos hn] at ht
  have ht := sample_bound (a := 110) (by decide) le_rfl hc hc' (by omega)
  rw [if_neg (lt_irrefl _)] at ht
  have hle : data.h c ≤ arg a c := by
    unfold arg Weights.twice
    linarith only [positive (a-1) (by omega), positive a (by omega)]
  unfold Goal
  have hl : 110 ≤ a := by omega
  exact (cost_anti (positive c (by omega)) hle).trans (ht.trans
    (add_le_add (add_le_add (add_le_add (add_le_add (surplus_mono (by decide) hl)
      le_rfl) le_rfl) le_rfl) (transfer_inc c hl)))

/-- 尾部では親の基本重みを子の基本重みの次数比で抑える。 -/
theorem tail_ratio (hc : 29 ≤ c) (hca : c < a) :
    data.h c / (((a:ℝ)-1)/(c-1))^2 ≤ data.h a := by
  have hc' : (29:ℝ) ≤ c := by exact_mod_cast hc
  have hlt : (c:ℝ) < a := by exact_mod_cast hca
  have hc₁ : (0:ℝ) < c := by linarith
  have ha₁ : (0:ℝ) < a := by linarith
  have hc₂ : (0:ℝ) < (c:ℝ) - 1 := by linarith
  have ha₂ : (0:ℝ) < (a:ℝ) - 1 := by linarith
  have ht : (0:ℝ) < C := Rat.cast_pos.mpr C_pos
  simp only [data, h_tail hc, h_tail (hc.trans hca.le)]
  push_cast
  field_simp
  linarith

/-- 両方の次数が表を超える場合に対数の余裕で費用を賄う。 -/
theorem tail_double (hc : 29 ≤ c) (hca : c < a) : Goal a c := by
  have ha : 3 ≤ a := by omega
  by_cases he : 2*data.h c ≤ arg a c
  · exact easy ha (by omega) he
  let x := ((a:ℝ)-1)/(c-1)
  have hc' : (29:ℝ) ≤ c := by exact_mod_cast hc
  have hlt : (c:ℝ) < a := by exact_mod_cast hca
  have hx : 0 < x := div_pos (by linarith) (by linarith)
  have hweight := positive c (by omega)
  have hsum : (1+2/x^2)*data.h c ≤ arg a c := by
    have hrat : data.h c / x^2 ≤ data.h a := tail_ratio hc hca
    rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc]
    unfold arg Weights.twice
    linarith only [hrat, decrease (a-1) a (by omega) (by omega), positive a (by omega)]
  have hx' : 0 < 1 + 2/x^2 := by positivity
  have hratio := cost_ratio ((mul_pos hx' hweight).trans_le hsum) (not_le.mp he).le
  have bound : 2*data.h c / arg a c ≤ 2 / (1+2/x^2) := by
    rw [div_le_div_iff₀ ((mul_pos hx' hweight).trans_le hsum) hx']
    linarith only [hsum]
  have hlog := log_le_log (div_pos (mul_pos (by norm_num) hweight)
    ((mul_pos hx' hweight).trans_le hsum)) bound
  rw [log_div (by norm_num) hx'.ne'] at hlog
  have hg := gain_between hc hca.le
  change data.surplus c + 7/100 * log x ≤ data.surplus a at hg
  have hc0 := surplus_mono (c := 29) le_rfl hc
  have guard' := guard x hx
  unfold Goal transfer
  unfold Weights.surplus at hg hc0 guard' ⊢
  linarith only [hratio, hlog, hg, hc0, guard', credit_pos (c-1) (a-1), credit_pos c (a-1)]

/-- 全次数の二人条件。 -/
theorem double (a c : ℕ) (ha : 3 ≤ a) (hc : 2 ≤ c) : Goal a c := by
  rcases le_or_gt a c with hle | hgt
  · exact easy_ordered ha hc hle
  · by_cases hn : c ≤ 28
    · exact head_double ha hc hn hgt
    · exact tail_double (by omega) hgt

end StableMatchingBound2614.Certificate
