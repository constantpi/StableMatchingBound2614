import StableMatchingBound2614.Certificate.Table

namespace StableMatchingBound2614.Certificate

open History

variable {i j : ℕ}

/-- 接頭部以降の基本重みの式。 -/
theorem h_tail (hi : 29 ≤ i) : h i = C / (i * ((i : ℚ) - 1)) :=
  if_neg (by omega)

/-- 接頭部以降の遅延重みの式。 -/
theorem g_tail (hi : 29 ≤ i) : g i = h i / 2 := if_neg (by omega)

/-- 接頭部以降の追加額の式。 -/
theorem b_tail (hi : 29 ≤ i) : b i = (414/1000 * i - 23/100) * h i := if_neg (by omega)

/-- 29行目以降には表の値を使わない。 -/
theorem row_tail (hi : 29 ≤ i) : row i = (0,0,0,0,0) := by
  unfold row
  split <;> first | rfl | omega

/-- 係数は正。 -/
theorem C_pos : 0 < C := by decide +kernel

/-- すべての項の正値性。 -/
theorem h_pos (hi : 1 ≤ i) : 0 < h i := by
  by_cases hn : i ≤ 28
  · exact (table_ok i hi hn).1
  rw [h_tail (by omega)]
  have gt : (1 : ℚ) < i := by exact_mod_cast (by omega : 1 < i)
  exact div_pos C_pos (mul_pos (by positivity) (sub_pos.mpr gt))

/-- 尾部での基本重みの単調性。 -/
theorem h_step (hi : 1 ≤ i) : h (i+1) ≤ h i := by
  by_cases hn : i ≤ 28
  · exact (table_ok i hi hn).2.1
  rw [h_tail (by omega), h_tail (by omega)]
  have gt : (1 : ℚ) < i := by exact_mod_cast (by omega : 1 < i)
  refine div_le_div_of_nonneg_left C_pos.le (mul_pos (by positivity) (sub_pos.mpr gt)) ?_
  push_cast
  linarith

/-- 基本重みの減少性。 -/
theorem h_decrease (hi : 1 ≤ i) (hij : i ≤ j) : h j ≤ h i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (h_step (hi.trans hj)).trans ih

/-- 遅延額は基本重みの範囲に収まる。 -/
theorem g_valid (i : ℕ) : 0 ≤ g i ∧ g i ≤ h i := by
  by_cases hn : i ≤ 28
  · by_cases hz : i = 0
    · subst i; decide +kernel
    have ht := table_ok i (by omega) hn
    exact ⟨ht.2.2.1, ht.2.2.2.1⟩
  rw [g_tail (by omega)]
  constructor <;> linarith [h_pos (i := i) (by omega)]

/-- 遅延額は3以降で減少。 -/
theorem g_decrease (hi : 3 ≤ i) (hij : i ≤ j) : g j ≤ g i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    refine le_trans ?_ ih
    by_cases hn : j ≤ 28
    · exact (table_ok j (by omega) hn).2.2.2.2.2.2.1 (by omega)
    rw [g_tail (by omega), g_tail (by omega)]
    exact div_le_div_of_nonneg_right (h_step (by omega)) (by norm_num)

/-- 追加額は非負。 -/
theorem b_nonneg (hi : 1 ≤ i) : 0 ≤ b i := by
  by_cases hn : i ≤ 28
  · exact (table_ok i hi hn).2.2.2.2.1
  rw [b_tail (by omega)]
  have ge : (1 : ℚ) ≤ i := by exact_mod_cast hi
  exact mul_nonneg (by linarith) (h_pos hi).le

/-- 頭3項には追加額を置かない。 -/
theorem b_zero (hi : 1 ≤ i) (hu : i ≤ 3) : b i = 0 :=
  (table_ok i hi (by omega)).2.2.2.2.2.1 hu

/-- 逆向きの係数と閾値の同時単調性。 -/
theorem credit_step (hi : 1 ≤ i) : r (i+1) ≤ r i ∧ 4 ≤ k i ∧ k i ≤ k (i+1) := by
  by_cases hn : i ≤ 28
  · have ht := (table_ok i hi hn).2.2.2.2.2.2.2.2
    exact ⟨ht.1, ht.2.1, ht.2.2.1⟩
  rw [r, r, row_tail (show 29 ≤ i by omega), row_tail (show 29 ≤ i+1 by omega),
    k, k, Nat.min_eq_right (by omega : 28 ≤ i), Nat.min_eq_right (by omega : 28 ≤ i+1)]
  decide +kernel

/-- 逆向き係数は次数に沿って減り、閾値は増える。 -/
theorem credit_mono (hi : 1 ≤ i) (hij : i ≤ j) : r j ≤ r i ∧ k i ≤ k j := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ j hj ih =>
    have hh := credit_step (hi.trans hj)
    exact ⟨hh.1.trans ih.1, ih.2.trans hh.2.2⟩

/-- 支持差について必要となる Monge 型評価。 -/
theorem credit_sort (hi : 1 ≤ i) (hij : i ≤ j) {s t : ℕ} (hst : s ≤ t) :
    R j t - R j s ≤ R i t - R i s := by
  have hc := credit_mono hi hij
  unfold R
  rw [← mul_sub, ← mul_sub]
  have hk := hc.2
  have aux : t - k j - (s - k j) ≤ t - k i - (s - k i) := by omega
  have hn : 0 ≤ r i := by unfold r; positivity
  refine mul_le_mul hc.1 ?_ (sub_nonneg.mpr ?_) hn
  · rw [← Nat.cast_sub (by omega), ← Nat.cast_sub (by omega)]
    exact_mod_cast aux
  · exact_mod_cast Nat.sub_le_sub_right hst (k j)

/-- 望遠和の公式。 -/
theorem accum_tail (hi : 28 ≤ i) : accum h i = accum h 28 + C/28 - C/i := by
  induction i, hi using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    rw [accum, ih, h_tail (by omega)]
    push_cast
    have h0 : (0:ℚ) < i := by exact_mod_cast (by omega : 0 < i)
    rw [add_sub_cancel_right]
    field_simp
    ring

/-- 遅延累積和の尾部も望遠和である。 -/
theorem delay_tail (hi : 28 ≤ i) : accum g i = accum g 28 + C/(2*28) - C/(2*i) := by
  induction i, hi using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    rw [accum, ih, g_tail (by omega), h_tail (by omega)]
    push_cast
    have h0 : (0:ℚ) < i := by exact_mod_cast (by omega : 0 < i)
    rw [add_sub_cancel_right]
    field_simp
    ring

end StableMatchingBound2614.Certificate
