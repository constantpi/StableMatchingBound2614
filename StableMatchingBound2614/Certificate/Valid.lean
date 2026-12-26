import StableMatchingBound2614.Criterion
import StableMatchingBound2614.Certificate.Double

namespace StableMatchingBound2614.Certificate

open History

/-- 同じ側の逆向き寄与の差は二つの次数の大小に対して整列できる。 -/
theorem sorting (i j s t : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hst : s ≤ t) :
    data.R j t - data.R j s ≤ data.R i t - data.R i s := by
  have hh := Rat.cast_le (K := ℝ) |>.mpr (credit_sort hi hij hst)
  rw [Rat.cast_sub, Rat.cast_sub] at hh
  exact hh

/-- 第5節のデータは第4節の全条件を満たす。 -/
theorem valid : data.Valid where
  positive := positive
  decrease := decrease
  delay i := by
    change 0 ≤ (g i : ℝ) ∧ (g i : ℝ) ≤ (h i : ℝ)
    exact_mod_cast g_valid i
  first := by
    change (g 1 : ℝ) = 0
    exact_mod_cast (by decide +kernel : g 1 = 0)
  second := by
    change (g 2 : ℝ) = 0
    exact_mod_cast (by decide +kernel : g 2 = 0)
  bonus _ hi := Rat.cast_nonneg.mpr (b_nonneg hi)
  early i hi hu := by
    change (b i : ℝ) = 0
    rw [b_zero hi hu, Rat.cast_zero]
  credit := credit_pos
  mono := credit_inc
  sorting := sorting
  payments := payments
  firstBound := first_bound
  thirdBound := by
    change (h 3 : ℝ) ≤ 1/10
    have ht := (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : h 3 ≤ 1/10)
    push_cast at ht
    exact ht
  single := single
  double := double

/-- 具体的な表からすべての有限履歴に分岐を得る。 -/
theorem branching : BranchCriterion data.h := criterion valid

end StableMatchingBound2614.Certificate
