import StableMatchingBound2614.Certificate.Table

namespace StableMatchingBound2614.Certificate

open Real

/-- 固定小数点の分母。 -/
def scale : ℕ := 10^36

/-- 負値を0に切り上げた後、非負の実数を下側から近似する初期整数。 -/
def seed (x : ℚ) : ℕ := ⌊(1 + x) * scale⌋₊

/-- 切り下げながら n 回平方する。 -/
def squareDown (q : ℕ) : ℕ → ℕ
  | 0 => q
  | n+1 => let u := squareDown q n; u*u / scale

/-- 正負両方に使う指数下界。小さい引数で接線評価を行い、52回二乗する。 -/
def B (x : ℚ) : ℚ := (squareDown (seed (x / 2^52)) 52 : ℚ) / scale

/-- 分母の正値性。 -/
theorem scale_pos : 0 < scale := by decide +kernel

/-- 整数部は丸め前の指数関数の値を超えない。 -/
theorem seed_le (x : ℚ) : (seed x : ℝ) / scale ≤ exp x := by
  have hp : (0:ℝ) < scale := Nat.cast_pos.mpr scale_pos
  by_cases hn : 0 ≤ (1+x)*scale
  · have hh := Nat.floor_le hn
    have hh' := Rat.cast_le (K := ℝ) |>.mpr hh
    push_cast at hh'
    exact ((div_le_iff₀ hp).mpr hh').trans (by linarith only [Real.add_one_le_exp x])
  · rw [seed, Nat.floor_of_nonpos (not_le.mp hn).le, Nat.cast_zero, zero_div]
    exact (exp_pos _).le

/-- 一回の整数切り下げは平方した上界より小さい。 -/
theorem step_square (a : ℕ) :
    ((a*a/scale : ℕ) : ℝ) / scale ≤ ((a:ℝ)/scale)^2 := by
  have hs : (0 : ℝ) < scale := Nat.cast_pos.mpr scale_pos
  have hn := Nat.div_mul_le_self (a*a) scale
  have hc : ((a*a/scale : ℕ) : ℝ) * scale ≤ (a:ℝ)*a := by exact_mod_cast hn
  rw [div_pow, sq, sq, div_le_div_iff₀ hs (by positivity)]
  simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right hc hs.le

/-- 平方回数について帰納して指数関数との大小を保証する。 -/
theorem squareDown_le (x : ℚ) (n : ℕ) :
    (squareDown (seed x) n : ℝ) / scale ≤ exp ((2:ℝ)^n * x) := by
  induction n with
  | zero => simpa [squareDown] using seed_le x
  | succ n ih =>
    rw [squareDown, pow_succ, mul_right_comm, mul_two, exp_add, ← sq (exp _)]
    exact (step_square _).trans (pow_le_pow_left₀ (by positivity) ih _)

/-- 有理数証明書から指数下界を取り出す。 -/
theorem B_le (x : ℚ) : (B x : ℝ) ≤ exp x := by
  have h := squareDown_le (x / 2^52) 52
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2:ℝ)^52 ≠ 0)] at h
  simpa only [B, Rat.cast_div, Rat.cast_natCast] using h

/-- 一つの費用を検証する有理数比較。 -/
def SingleTest (x z : ℚ) : Prop := 1 < B x ∧ 1 < B z ∧ 1 ≤ (B x-1)*(B z-1)

instance (x z : ℚ) : Decidable (SingleTest x z) := by unfold SingleTest; infer_instance

/-- 二つの費用を同時に検証する有理数比較。 -/
def DoubleTest (x y z : ℚ) : Prop :=
  1 < B x ∧ 1 < B y ∧ 0 < B z ∧ 1 ≤ (1 - 1/B x) * (1 - 1/B y) * B z

instance (x y z : ℚ) : Decidable (DoubleTest x y z) := by unfold DoubleTest; infer_instance

/-- 逆数を通して比較を指数関数上に移す。 -/
theorem factor (x : ℚ) (hx : 1 < B x) :
    0 < 1 - 1 / (B x : ℝ) ∧ 1 - 1 / (B x : ℝ) ≤ 1 - exp (-(x:ℝ)) := by
  have ht : (1:ℝ) < B x := by exact_mod_cast hx
  have hp : (0:ℝ) < B x := by linarith
  rw [exp_neg, one_div]
  exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ ht), sub_le_sub_left
    (inv_anti₀ hp (B_le x)) _⟩

/-- 一変数の計算結果から費用の評価を得る。 -/
theorem single_sound {x z : ℚ} (h : SingleTest x z) : branchCost x ≤ z := by
  obtain ⟨hx, hz, hh⟩ := h
  have hx' : (1:ℝ) < B x := by exact_mod_cast hx
  have hz' : (1:ℝ) < B z := by exact_mod_cast hz
  have ht : (1:ℝ) ≤ ((B x:ℝ)-1)*((B z:ℝ)-1) := by exact_mod_cast hh
  have hle := ht.trans (mul_le_mul (sub_le_sub_right (B_le x) _)
    (sub_le_sub_right (B_le z) _) (by linarith) (by linarith [B_le x]))
  rw [branchCost_le_iff (exp_lt_exp.mp ((exp_zero ▸ hx').trans_le (B_le x))), exp_neg, exp_neg,
    ← one_div, ← one_div]
  have hx0 := exp_pos x
  have hz0 := exp_pos z
  field_simp
  linarith only [hle]

/-- 二変数の計算結果から費用の和の評価を得る。 -/
theorem double_sound {x y z : ℚ} (h : DoubleTest x y z) :
    branchCost x + branchCost y ≤ z := by
  obtain ⟨hx, hy, hz, ht⟩ := h
  have h₁ := factor x hx
  have h₂ := factor y hy
  have hz' : (0:ℝ) < B z := by exact_mod_cast hz
  have ht' : (1:ℝ) ≤ (1-1/(B x:ℝ))*(1-1/(B y:ℝ))*(B z:ℝ) := by exact_mod_cast ht
  have final := ht'.trans (mul_le_mul
    (mul_le_mul h₁.2 h₂.2 h₂.1.le (h₁.1.le.trans h₁.2)) (B_le z) hz'.le
      (mul_nonneg (h₁.1.le.trans h₁.2) (h₂.1.le.trans h₂.2)))
  have pos := mul_pos (h₁.1.trans_le h₁.2) (h₂.1.trans_le h₂.2)
  rw [branchCost, branchCost, ← neg_add, ← log_mul
    (h₁.1.trans_le h₁.2).ne' (h₂.1.trans_le h₂.2).ne', neg_le, le_log_iff_exp_le pos,
    exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
  exact final

end StableMatchingBound2614.Certificate
