import StableMatchingBound2614.Reduction
import StableMatchingBound2614.History.Interval

open StableMatching StableMatching.SMP

namespace StableMatchingBound2614

variable {n : ℕ} (p : SMP n)

/-- 個人ごとの安定相手数から得られる上限。 -/
noncomputable def profileBound (h : ℕ → ℝ) : ℝ :=
  ((∑ m : p.Man, weightSum h ({w | p.IsStablePair m w}.ncard - 1)) +
    ∑ w : p.Woman, weightSum h ({m | p.IsStablePair m w}.ncard - 1)) / 2

/-- プロファイル p の上限は市場から作った履歴の全ポテンシャルに一致する。 -/
theorem profileBound_eq (h : ℕ → ℝ) :
    profileBound p h = (Event.history p).potential h ⊥ ⊤ := by
  simp only [profileBound, History.potential, ← Event.degree_man, ← Event.degree_woman,
    Nat.add_sub_cancel]

/-- 分岐判定を満たす重みに対する対数安定マッチング数の上界。 -/
theorem log_count_le {h : ℕ → ℝ} (hp : ∀ i, 0 < i → 0 < h i)
    (hc : History.BranchCriterion h) :
    Real.log (Nat.card p.StableMatching) ≤ profileBound p h := by
  rw [profileBound_eq]
  have pos : 0 < Nat.card p.StableMatching := Nat.card_pos
  exact (Real.log_le_log (by exact_mod_cast pos) (Nat.cast_le.mpr (Event.card_le_idealCount p))).trans
    ((Event.history p).log_bound h hp hc bot_le)

/-- 個々の安定相手数を市場の大きさで置き換える。 -/
theorem profileBound_le {h : ℕ → ℝ} (hp : ∀ i, 0 < i → 0 < h i) :
    profileBound p h ≤ n * weightSum h (n - 1) := by
  have aux {X Y : Type} [Fintype X] [Fintype Y] (hx : Fintype.card X = n)
      (hy : Fintype.card Y = n) (S : X → Set Y) :
      (∑ x, weightSum h ((S x).ncard - 1)) ≤ n * weightSum h (n - 1) := by
    calc
      _ ≤ ∑ _x : X, weightSum h (n - 1) := by
        refine Finset.sum_le_sum fun x _ => (weightSum_strictMono hp).monotone
          (Nat.sub_le_sub_right ?_ _)
        simpa [hy] using Set.ncard_le_ncard (Set.subset_univ (S x))
      _ = _ := by simp [hx]
  have men := aux p.card_man p.card_woman (fun m => {w | p.IsStablePair m w})
  have women := aux p.card_woman p.card_man (fun w => {m | p.IsStablePair m w})
  unfold profileBound
  linarith only [men, women]

/-- 分岐条件と一様な累積重みの評価から厳密な上界を得る。 -/
theorem card_lt_of_criterion (hn : 1 ≤ n) {h : ℕ → ℝ} (hp : ∀ i, 0 < i → 0 < h i)
    (hc : History.BranchCriterion h) (hw : ∀ d, Real.exp (weightSum h d) < 1307 / 500) :
    (Nat.card p.StableMatching : ℝ) < (1307 / 500 : ℝ) ^ n := by
  have pos : 0 < Nat.card p.StableMatching := Nat.card_pos
  have bound := (log_count_le p hp hc).trans (profileBound_le p hp)
  have le := (Real.log_le_iff_le_exp (show 0 < (Nat.card p.StableMatching : ℝ)
    by exact_mod_cast pos)).mp bound
  rw [Real.exp_nat_mul] at le
  exact le.trans_lt (pow_lt_pow_left₀ (hw _) (Real.exp_pos _).le (by omega))

/-- 浮動小数点を用いずに述べた同じ厳密上界。 -/
theorem card_mul_pow_lt_of_criterion (hn : 1 ≤ n) {h : ℕ → ℝ}
    (hp : ∀ i, 0 < i → 0 < h i) (hc : History.BranchCriterion h)
    (hw : ∀ d, Real.exp (weightSum h d) < 1307 / 500) :
    Nat.card p.StableMatching * 500 ^ n < 1307 ^ n := by
  have bound := card_lt_of_criterion p hn hp hc hw
  rw [div_pow, lt_div_iff₀ (by positivity)] at bound
  exact_mod_cast bound

/-- n 組の全プロファイルにわたる安定マッチング数の最大値。 -/
noncomputable def maxStable (n : ℕ) : ℕ :=
  sSup (Set.range (fun q : SMP n => Nat.card q.StableMatching))

/-- 各市場の厳密な整数上界を最大値に移す。 -/
theorem maxStable_lt_of_criterion (hn : 1 ≤ n) {h : ℕ → ℝ}
    (hp : ∀ i, 0 < i → 0 < h i) (hc : History.BranchCriterion h)
    (hw : ∀ d, Real.exp (weightSum h d) < 1307 / 500) :
    (maxStable n : ℝ) < (1307 / 500 : ℝ) ^ n := by
  let S := Set.range (fun q : SMP n => Nat.card q.StableMatching)
  have hb : BddAbove S := by
    refine ⟨1307 ^ n, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact le_trans (Nat.le_mul_of_pos_right _ (by positivity))
      (card_mul_pow_lt_of_criterion q hn hp hc hw).le
  have hs : S.Nonempty := ⟨_, SMP.ofRanks (fun _ => Equiv.refl _) (fun _ => Equiv.refl _), rfl⟩
  obtain ⟨q, hq⟩ := Nat.sSup_mem hs hb
  unfold maxStable
  rw [← hq]
  exact card_lt_of_criterion q hn hp hc hw

end StableMatchingBound2614
