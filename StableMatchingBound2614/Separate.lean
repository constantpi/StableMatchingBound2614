import Mathlib.Tactic.IntervalCases
import StableMatchingBound2614.Payments

namespace StableMatchingBound2614.History

variable {h g b : ℕ → ℝ} {R : ℕ → ℕ → ℝ}

/-- 支持サイズ s で二つの累積控除が取り得る上限。 -/
noncomputable def allowance (g : ℕ → ℝ) (s : ℕ) : ℝ :=
  max (weightSum g (s - 2))
    (weightSum g (s / 2 - 1) + weightSum g ((s + 1) / 2 - 1))

/-- 先頭2項を除く範囲で、位置の和を保ちつつ差を縮めると累積和は増える。 -/
theorem balance_transfer (anti : ∀ i j, 3 ≤ i → i ≤ j → g j ≤ g i)
    (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    weightSum g a + weightSum g b ≤
      weightSum g ((a + b) / 2) + weightSum g ((a + b + 1) / 2) := by
  by_cases h : b ≤ a + 1
  · rw [show (a + b) / 2 = a by omega, show (a + b + 1) / 2 = b by omega]
  have ih := balance_transfer anti (a + 1) (b - 1) (by omega) (by omega)
  rw [show a + 1 + (b - 1) = a + b by omega] at ih
  refine le_trans ?_ ih
  have aux (k : ℕ) : weightSum g (k + 1) = weightSum g k + g (k + 1) := by
    simp [weightSum, Finset.sum_range_succ]
  have eb : weightSum g b = weightSum g (b - 1) + g b := by
    simpa [Nat.sub_add_cancel (show 1 ≤ b by omega)] using aux (b - 1)
  rw [eb, aux]
  linarith only [anti (a + 1) b (by omega) (by omega)]
termination_by b
decreasing_by omega

/-- 初出位置の控除は、早期の端点または中央の二項で抑えられる。 -/
theorem allowance_bound (hg : ∀ i, 0 ≤ g i) (g1 : g 1 = 0)
    (anti : ∀ i j, 3 ≤ i → i ≤ j → g j ≤ g i)
    {a b s : ℕ} (hs : a + 1 + (b + 1) ≤ s) :
    weightSum g a + weightSum g b ≤ allowance g s := by
  have mono : Monotone (weightSum g) := by
    apply monotone_nat_of_le_succ
    intro i
    simp [weightSum, Finset.sum_range_succ, hg]
  have small (j : ℕ) (hj : j < 2) : weightSum g j = 0 := by
    interval_cases j <;> simp [weightSum, g1]
  unfold allowance
  by_cases ha : a < 2
  · rw [small a ha, zero_add]
    exact le_max_of_le_left (mono (by omega))
  by_cases hb : b < 2
  · rw [small b hb, add_zero]
    exact le_max_of_le_left (mono (by omega))
  apply le_max_of_le_right
  suffices weightSum g a + weightSum g b ≤
      weightSum g ((a + b) / 2) + weightSum g ((a + b + 1) / 2) from
    this.trans (add_le_add (mono (by omega)) (mono (by omega)))
  rcases le_total a b with hab | hba
  · exact balance_transfer anti a b (by omega) hab
  · rw [add_comm (weightSum g a), Nat.add_comm a b]
    exact balance_transfer anti b a (by omega) hba

/-- 第5節で検査する一人分の条件。 -/
def Separate (h g b : ℕ → ℝ) (R : ℕ → ℕ → ℝ) : Prop :=
  ∀ i s : ℕ, 1 ≤ i → max 4 (i + 1) ≤ s →
    b i + R i s + allowance g s / 2 ≤
      (h i - g i) * (s - max 4 (i + 1) : ℕ) + weightSum g (i - 1)

/-- Lemma 3.3。個人ごとの不等式をペアの支払条件に変換する。 -/
theorem payments_of_separate (hg : ∀ i, 0 ≤ g i ∧ g i ≤ h i)
    (g1 : g 1 = 0) (g2 : g 2 = 0) (anti : ∀ i j, 3 ≤ i → i ≤ j → g j ≤ g i)
    (hb : ∀ i, 1 ≤ i → i ≤ 3 → b i = 0) (hr : ∀ i s, s < 4 → R i s = 0)
    (sep : Separate h g b R) : Payments h g b R := by
  intro i j u v s hui hvj hi hj hs
  unfold payment
  by_cases h4 : 4 ≤ s
  · have h₁ := sep i s (by omega) (by omega)
    have h₂ := sep j s (by omega) (by omega)
    have bound := allowance_bound (fun k => (hg k).1) g1 anti hs
    linarith only [h₁, h₂, bound]
  · have small (k : ℕ) (hk : k ≤ 2) : weightSum g k = 0 := by
      interval_cases k <;> simp [weightSum, Finset.sum_range_succ, g1, g2]
    rw [hb i (by omega) (by omega), hb j (by omega) (by omega), hr i s (by omega),
      hr j s (by omega), small u (by omega), small v (by omega),
      small (i - 1) (by omega), small (j - 1) (by omega),
      Nat.sub_eq_zero_of_le (show s ≤ max 4 (i + 1) by omega),
      Nat.sub_eq_zero_of_le (show s ≤ max 4 (j + 1) by omega)]
    simp

end StableMatchingBound2614.History
