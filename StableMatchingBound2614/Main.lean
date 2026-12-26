import StableMatchingBound2614.UpperBound
import StableMatchingBound2614.Certificate.Valid

open StableMatching StableMatching.SMP

namespace StableMatchingBound2614

variable {n : ℕ} (p : SMP n)

/-- 第5節で指定した変更重みの部分和 W(d)。 -/
noncomputable def W (d : ℕ) : ℝ := weightSum Certificate.data.h d

/-- 第1節の主定理。各人の安定相手数による評価と人数だけによる評価。 -/
theorem profile_bound :
    Real.log (Nat.card p.StableMatching) ≤ profileBound p Certificate.data.h ∧
      profileBound p Certificate.data.h ≤ n * W (n-1) :=
  ⟨log_count_le p Certificate.positive Certificate.branching,
    profileBound_le p Certificate.positive⟩

/-- 正の市場規模に対する各選好プロファイルの上界。 -/
theorem stableMatching_card_lt (hn : 1 ≤ n) :
    (Nat.card p.StableMatching : ℝ) < (1307/500 : ℝ)^n :=
  card_lt_of_criterion p hn Certificate.positive Certificate.branching Certificate.exp_weight

/-- 各プロファイルでの 2.614ⁿ 上界を自然数だけで表したもの。 -/
theorem stableMatching_card_mul_pow_lt (hn : 1 ≤ n) :
    Fintype.card p.StableMatching * 500^n < 1307^n := by
  rw [← Nat.card_eq_fintype_card]
  exact card_mul_pow_lt_of_criterion p hn Certificate.positive Certificate.branching
    Certificate.exp_weight

/-- 論文の M(n) はすべての n ≥ 1 で厳密に 2.614ⁿ を下回る。 -/
theorem maxStable_lt (hn : 1 ≤ n) : (maxStable n : ℝ) < (1307/500 : ℝ)^n :=
  maxStable_lt_of_criterion hn Certificate.positive Certificate.branching Certificate.exp_weight

/-- 最大安定マッチング数に対する整数形式の厳密上界。 -/
theorem maxStable_mul_pow_lt (hn : 1 ≤ n) : maxStable n * 500^n < 1307^n := by
  have h := maxStable_lt hn
  rw [div_pow, lt_div_iff₀ (by positivity)] at h
  exact_mod_cast h

end StableMatchingBound2614
