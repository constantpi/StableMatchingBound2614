import StableMatchingBound2614.Certificate.Tail

namespace StableMatchingBound2614.Certificate

open History

variable {i j s : ℕ}

/-- 両端または均等化した G の最大値。 -/
def Q (s : ℕ) : ℚ := max (accum g (s-2))
  (accum g (s/2-1) + accum g ((s+1)/2-1))

/-- 個別支払条件を有理数上で判定する。 -/
def Sep (i s : ℕ) : Prop := b i + R i s + Q s / 2 ≤
    (h i - g i) * (s - max 4 (i+1) : ℕ) + accum g (i-1)

instance (i s : ℕ) : Decidable (Sep i s) := by unfold Sep; infer_instance

/-- 偶数サイズに対する尾部の不等式。小さい偶数も扱うので実数減算を用いる。 -/
def Balanced (i j : ℕ) : Prop :=
  b i + accum g (j-1) ≤ (2*(j : ℚ) - i - 1) * (h i / 2) + accum g (i-1)

instance (i j : ℕ) : Decidable (Balanced i j) := by unfold Balanced; infer_instance

/-- 28行までの支持不等式の有限検査。 -/
theorem sep_prefix (hi : 1 ≤ i) (hi' : i ≤ 28) (hs : max 4 (i+1) ≤ s) (hs' : s ≤ 58) :
    Sep i s := by
  have cert : ∀ a : Fin 28, ∀ t : Fin 59,
      max 4 (a.val+1+1) ≤ t.val → Sep (a.val+1) t.val := by decide +kernel
  simpa only [Nat.sub_add_cancel hi] using cert ⟨i-1, by omega⟩ ⟨s, by omega⟩
    (by simp only [Nat.sub_add_cancel hi]; exact hs)

/-- 二変数の尾部と表が交わる範囲。 -/
theorem balanced_prefix (hi : 29 ≤ i) (hi' : i ≤ 56) (hj : 3 ≤ j) (hj' : j ≤ 28) :
    Balanced i j := by
  have cert : ∀ a : Fin 28, ∀ t : Fin 26, Balanced (a.val+29) (t.val+3) := by decide +kernel
  simpa only [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] using
    cert ⟨i-29, by omega⟩ ⟨j-3, by omega⟩

/-- 支持サイズが58以上ではどちらの控除候補も一歩で g₂₉ しか増えない。 -/
theorem Q_step (hs : 58 ≤ s) : Q (s+1) ≤ Q s + g 29 := by
  unfold Q
  rw [← max_add_add_right]
  apply max_le_max
  · rw [show s+1-2 = s-2+1 by omega, accum]
    exact add_le_add le_rfl (g_decrease (by decide) (by omega))
  · rcases Nat.even_or_odd s with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [show (s+1)/2 - 1 = s/2 - 1 by omega,
        show (s+1+1)/2-1 = (s/2-1)+1 by omega, accum, add_assoc]
      exact add_le_add le_rfl (add_le_add le_rfl (g_decrease (by decide) (by omega)))
    · rw [show (s+1+1)/2-1 = (s+1)/2-1 by omega, show (s+1)/2-1 = s/2-1+1 by omega]
      rw [show accum g (s/2-1+1) = accum g (s/2-1) + g (s/2-1+1) from rfl]
      linarith only [g_decrease (i := 29) (j := s/2-1+1) (by decide) (by omega)]

/-- 有限検査後の個人支払い条件は傾きの比較で継続する。 -/
theorem head_sep (hi : 1 ≤ i) (hi' : i ≤ 28) (hs : max 4 (i+1) ≤ s) : Sep i s := by
  by_cases h58 : s ≤ 58
  · exact sep_prefix hi hi' hs h58
  have hbase := sep_prefix (s := 58) hi hi' (by omega) le_rfl
  have hlower : 58 ≤ s := by omega
  clear hs h58
  induction s, hlower using Nat.le_induction with
  | base => exact hbase
  | succ s hs ih =>
    have ht := (table_ok i hi hi').2.2.2.2.2.2.2
    have hr := ht.1
    have hsl := ht.2.2.2.2
    have hk : R i (s+1) ≤ R i s + r i := by
      unfold R
      have hn : s+1-k i ≤ s-k i + 1 := by omega
      exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hr)
        (by push_cast; linarith)
    unfold Sep at ih ⊢
    rw [show s+1-max 4 (i+1) = s-max 4 (i+1)+1 by omega, Nat.cast_add, Nat.cast_one]
    linarith only [ih, hsl, hk, Q_step hs]

/-- 尾部での平方完成に用いる二次式。 -/
theorem quadratic_bound (x y : ℚ) (hx : 28 ≤ x) :
    0 ≤ 2 * y^2 - 2*y*((1+414/1000)*x-1/2-23/100) + x*(x-1) := by
  have hpoly : 0 ≤ 2*x*(x-1) - ((1+414/1000)*x-1/2-23/100)^2 := by
    nlinarith only [sq_nonneg (x-28), hx]
  nlinarith only [hpoly, sq_nonneg (2*y-((1+414/1000)*x-1/2-23/100))]

/-- 両方の次数が尾部にある場合は望遠和を代入して平方完成。 -/
theorem balanced_tail (hi : 29 ≤ i) (hj : 29 ≤ j) : Balanced i j := by
  have hi' : (28 : ℚ) ≤ i := by exact_mod_cast (by omega : 28 ≤ i)
  have hj' : (28 : ℚ) ≤ j := by exact_mod_cast (by omega : 28 ≤ j)
  have ha : (0:ℚ) < i := by linarith
  have hb : (0:ℚ) < (i:ℚ) - 1 := by linarith
  have hc : (0:ℚ) < (j:ℚ) - 1 := by linarith
  have hq := quadratic_bound i (j-1) hi'
  have hC := C_pos
  unfold Balanced
  rw [b_tail hi, h_tail hi, delay_tail (by omega : 28 ≤ j - 1), delay_tail (by omega : 28 ≤ i-1),
    Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_sub (by omega : 1 ≤ i)]
  push_cast
  field_simp
  nlinarith only [mul_nonneg hC.le hq]

/-- 57以降は G の差により境界 j=29 まで帰着できる。 -/
theorem balanced_all (hi : 29 ≤ i) (hj : 3 ≤ j) : Balanced i j := by
  by_cases hm : 29 ≤ j
  · exact balanced_tail hi hm
  by_cases hn : i ≤ 56
  · exact balanced_prefix hi hn hj (by omega)
  have hle : h i ≤ g 28 := (h_decrease (i := 57) (by decide) (by omega)).trans
    (by decide +kernel : h 57 ≤ g 28)
  suffices aux : ∀ t, 3 ≤ t → t ≤ 29 → Balanced i t from aux j hj (by omega)
  intro t ht ht'
  induction ht' using Nat.decreasingInduction with
  | self => exact balanced_tail hi le_rfl
  | of_succ t ht' ih =>
    specialize ih (by omega)
    unfold Balanced at ih ⊢
    rw [Nat.add_sub_cancel, show accum g t = accum g (t-1) + g t by
      simpa [Nat.sub_add_cancel (show 1 ≤ t by omega)] using
        (show accum g (t-1+1) = accum g (t-1) + g (t-1+1) from rfl)] at ih
    push_cast at ih
    linarith only [ih, hle, g_decrease ht (show t ≤ 28 by omega)]

/-- 尾部の追加額は次数が増えるほど減少する。 -/
theorem b_decrease (hi : 29 ≤ i) : b i ≤ b 29 := by
  induction i, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    refine le_trans ?_ ih
    rw [b_tail (by omega), b_tail hi, h_tail (by omega), h_tail hi]
    push_cast
    rw [add_sub_cancel_right]
    have ht : (29:ℚ) ≤ i := by exact_mod_cast hi
    have hi' : (0:ℚ) < i := by linarith
    have hm : (0:ℚ) < (i:ℚ) - 1 := by linarith
    have hc := C_pos
    field_simp
    linarith

/-- 尾部では両端項を累積和の極限で一括して評価する。 -/
theorem endpoint (hi : 29 ≤ i) (hs : i+1 ≤ s) :
    b i + accum g (s-2)/2 ≤ accum g (i-1) := by
  have hbase : 2*b 29 + C/(2*28) ≤ accum g 28 := by decide +kernel
  have mono : Monotone (accum g) := by
    apply monotone_nat_of_le_succ
    intro t
    rw [accum]
    exact le_add_of_nonneg_right (g_valid _).1
  have hu : accum g (s-2) ≤ accum g 28 + C/(2*28) := by
    rw [delay_tail (by omega)]
    exact sub_le_self _ (div_nonneg C_pos.le (by positivity))
  linarith only [hbase, hu, b_decrease hi, mono (by omega : 28 ≤ i-1)]

/-- 表の後の支払いを両端項と均等項に分割して検証する。 -/
theorem tail_sep (hi : 29 ≤ i) (hs : max 4 (i+1) ≤ s) : Sep i s := by
  have hr : R i s = 0 := by simp [R, r, row_tail hi]
  rw [Sep, hr, add_zero, g_tail hi, max_eq_right (by omega : 4 ≤ i+1),
    Nat.cast_sub (by omega : i+1 ≤ s), Nat.cast_add, Nat.cast_one, Q]
  have h₁ := balanced_all hi (show 3 ≤ s/2 by omega)
  have h₂ := balanced_all hi (show 3 ≤ (s+1)/2 by omega)
  have eq : ((s/2 : ℕ) : ℚ) + (((s+1)/2 : ℕ) : ℚ) = s := by
    exact_mod_cast (show s/2 + (s+1)/2 = s by omega)
  have bound := congrArg (fun z => z * h i) eq
  unfold Balanced at h₁ h₂
  rcases max_choice (accum g (s-2)) (accum g (s/2-1) + accum g ((s+1)/2-1)) with h | h
  · rw [h]
    have hp := mul_nonneg (h_pos (i := i) (by omega)).le
      (show (0 : ℚ) ≤ s - ((i : ℚ) + 1) from sub_nonneg.mpr
        (by exact_mod_cast (by omega : i + 1 ≤ s)))
    linarith only [endpoint hi (by omega : i+1 ≤ s), hp]
  · rw [h]
    linarith only [h₁, h₂, bound]

/-- すべての支持サイズと位置で個人支払条件が成り立つ。 -/
theorem separate : Separate data.h data.g data.b data.R := by
  intro i s hi hs
  have hq := (show Sep i s by
    by_cases hn : i ≤ 28
    · exact head_sep hi hn hs
    · exact tail_sep (by omega) hs)
  unfold Sep Q at hq
  have he := Rat.cast_le (K := ℝ) |>.mpr hq
  push_cast [cast_accum] at he
  exact he

/-- 組み合わせ論の支払い条件を全位置で検証した結果。 -/
theorem payments : Payments data.h data.g data.b data.R := by
  refine payments_of_separate ?_ ?_ ?_ ?_ ?_ ?_ separate
  · intro i
    change 0 ≤ (g i : ℝ) ∧ (g i : ℝ) ≤ (h i : ℝ)
    exact_mod_cast g_valid i
  · change (g 1 : ℝ) = 0
    exact_mod_cast (by decide +kernel : g 1 = 0)
  · change (g 2 : ℝ) = 0
    exact_mod_cast (by decide +kernel : g 2 = 0)
  · intro i j hi hij
    exact Rat.cast_le.mpr (g_decrease hi hij)
  · intro i hi hu
    change (b i : ℝ) = 0
    rw [b_zero hi hu, Rat.cast_zero]
  · intro i s hs
    by_cases hz : i = 0
    · subst i
      change (R 0 s : ℝ) = 0
      simp [R, r, row]
    have hk := (credit_step (i := i) (by omega)).2.1
    change (R i s : ℝ) = 0
    simp [R, Nat.sub_eq_zero_of_le (by omega : s ≤ k i)]

end StableMatchingBound2614.Certificate
