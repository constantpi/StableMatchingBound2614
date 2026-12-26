import StableMatchingBound2614.Certificate.Exp

namespace StableMatchingBound2614.Certificate

open Real History

/-- 表の次数2から29までの一人条件の証明書。 -/
theorem single_test (i : ℕ) (hi : 2 ≤ i) (hn : i ≤ 29) :
    SingleTest (2*h i) (H i + h 2) := by
  have htest : ∀ a : Fin 28, SingleTest (2*h (a.val+2)) (H (a.val+2) + h 2) := by
    decide +kernel
  simpa only [Nat.sub_add_cancel hi] using htest ⟨i-2, by omega⟩

/-- 逆向きの二項の有理数版。 -/
def D (a c : ℕ) := R (c-1) (a-1) + R c (a-1)

/-- 第110行では親の項を落とすことで、より強い不等式を検証する。 -/
def sample (a c : ℕ) : Prop :=
  DoubleTest (2*h a) (h c + if a < 110 then h (a-1) + h a + 3/4*h a else 0)
    (H a + H c + h 1 + h 2 + D a c)

instance (a c : ℕ) : Decidable (sample a c) := by unfold sample; infer_instance

/-- 2,565個の比較を有限な積型に還元する。 -/
theorem double_test (a c : ℕ) (ha : 3 ≤ a) (ha' : a ≤ 110) (hc : 2 ≤ c)
    (hc' : c ≤ 28) (hca : c < a) : sample a c := by
  have htest : ∀ i : Fin 108, ∀ j : Fin 27, j.val+2 < i.val+3 → sample (i.val+3) (j.val+2) := by
    decide +kernel
  simpa only [Nat.sub_add_cancel ha, Nat.sub_add_cancel hc] using
    htest ⟨a-3, by omega⟩ ⟨c-2, by omega⟩ (by simp only [Nat.sub_add_cancel ha, Nat.sub_add_cancel hc]; exact hca)

/-- 最初の分岐に必要な log 2 の評価。 -/
theorem first_bound : log 2 ≤ 2*data.h 1 := by
  have hc : 2 ≤ B (2*h 1) := by decide +kernel
  refine (log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mpr ?_
  have ht := (Rat.cast_le (K := ℝ)).mpr hc
  push_cast at ht
  apply ht.trans
  simpa only [Rat.cast_mul, Rat.cast_ofNat, data] using B_le (2*h 1)

/-- log 2 の有理上界。 -/
theorem log_two_bound : log 2 ≤ 693148/1000000 := by
  have hc : 2 ≤ B (693148/1000000) := by decide +kernel
  have h := ((Rat.cast_le (K := ℝ)).mpr hc).trans (B_le _)
  apply (log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mpr
  push_cast at h
  exact h

/-- 尾部二変数の評価に必要な29の境界値。 -/
theorem guard_test : DoubleTest (2*h 29) (2*h 29)
    (2*H 29 + h 1 + h 2 + 1759/10000 - 693148/1000000) := by decide +kernel

/-- 最小値に関する対数不等式の一つの有限比較。 -/
theorem min_test : (1 : ℚ) < (200/193 * B (-1759/10000))^200 * (386/7)^7 := by
  decide +kernel

/-- 全累積重みに対する厳密な指数上界の検査。 -/
theorem final_test : 500/1307 < B (-(10508812597/10937500000)) := by decide +kernel

end StableMatchingBound2614.Certificate
