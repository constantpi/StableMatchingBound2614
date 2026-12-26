import StableMatchingBound2614.History.Branch
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace StableMatchingBound2614

variable {M W E : Type} [PartialOrder E] [Finite E] [Fintype M] [Fintype W]

/-- 論文の重みの部分和。位置は 1 から数える。 -/
noncomputable def weightSum (h : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ i ∈ Finset.range d, h (i + 1)

/-- 一つの列の次数が縮むときの費用の差。 -/
theorem weightSum_add (h : ℕ → ℝ) (a b : ℕ) :
    weightSum h (a + b) = weightSum h a + ∑ i ∈ Finset.range b, h (a + i + 1) :=
  Finset.sum_range_add _ a b

/-- 正の重みによる部分和は狭義単調。 -/
theorem weightSum_strictMono {h : ℕ → ℝ} (hp : ∀ i, 0 < i → 0 < h i) :
    StrictMono (weightSum h) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [weightSum_add]
  simpa using hp (i + 1) (Nat.succ_pos i)

namespace History

variable (P : History M W E) (h : ℕ → ℝ) (A B : LowerSet E)

/-- 第2節の次数ポテンシャルを二つの切断で挟んだ区間に適用する。 -/
noncomputable def potential : ℝ :=
  ((∑ m : M, weightSum h (degree A B (P.men m))) +
   (∑ w : W, weightSum h (degree A B (P.women w)))) / 2

/-- 過去を実行済みにしたときのポテンシャルの減少。 -/
noncomputable def pastLoss (e : E) : ℝ :=
  P.potential h A B - P.potential h (takeEvent A e) B

/-- 未来を除外したときのポテンシャルの減少。 -/
noncomputable def futureLoss (e : E) : ℝ :=
  P.potential h A B - P.potential h A (skipEvent B e)

omit [Finite E] in
/-- 残りが空ならポテンシャルはゼロ。 -/
theorem potential_self : P.potential h A A = 0 := by
  simp [potential, degree, remaining, weightSum]

variable {A B} {e : E} {h : ℕ → ℝ}

/-- 参加者の変更を含む区間を取り除くと、ポテンシャルは狭義に減少する。 -/
theorem potential_lt {C D : LowerSet E} (hp : ∀ i, 0 < i → 0 < h i)
    (hAC : A ≤ C) (hDB : D ≤ B)
    (he : e ∈ remaining A B) (hout : e ∉ remaining C D) :
    P.potential h C D < P.potential h A B := by
  have sub (l : Line E) : remaining C D ∩ l ⊆ remaining A B ∩ l :=
    fun _ hx => ⟨⟨hDB hx.1.1, fun ha => hx.1.2 (hAC ha)⟩, hx.2⟩
  have mono (l : Line E) :
      weightSum h (degree C D l) ≤ weightSum h (degree A B l) :=
    (weightSum_strictMono hp).monotone (Set.ncard_le_ncard (sub l))
  obtain ⟨m, _, _, hm, _⟩ := P.moves e
  unfold potential
  apply div_lt_div_of_pos_right _ (by norm_num)
  apply add_lt_add_of_lt_of_le _ (Finset.sum_le_sum fun w _ => mono (P.women w))
  apply Finset.sum_lt_sum (fun x _ => mono (P.men x))
  refine ⟨m, Finset.mem_univ _, weightSum_strictMono hp ?_⟩
  exact Set.ncard_lt_ncard ⟨sub _, fun hsub => hout (hsub ⟨he, hm⟩).1⟩

/-- いずれかの方向で費用判定を通れば第2節の個数上界を得る。 -/
theorem log_idealCount_le (hp : ∀ i, 0 < i → 0 < h i)
    (branch : ∀ A B : LowerSet E, A < B → ∃ e ∈ remaining A B,
      branchCost (P.pastLoss h A B e) ≤ P.futureLoss h A B e ∨
      branchCost (P.futureLoss h A B e) ≤ P.pastLoss h A B e)
    (hab : A ≤ B) : Real.log (idealCount A B) ≤ P.potential h A B := by
  have pos : 0 < (idealCount A B : ℝ) := by
    have hn : 0 < idealCount A B := by
      let _ : Finite (LowerSet E) := Finite.of_injective
        (fun I : LowerSet E => (I : Set E)) SetLike.coe_injective
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨A, le_rfl, hab⟩
    exact_mod_cast hn
  apply (Real.log_le_iff_le_exp pos).mpr
  apply idealCount_le_exp (P.potential h) (fun I => (P.potential_self h I).ge) _ hab
  intro I J hIJ
  obtain ⟨e, he, cost⟩ := branch I J hIJ
  refine ⟨e, he, ?_⟩
  have hpast : 0 < P.pastLoss h I J e := sub_pos.mpr
    (P.potential_lt hp (show I ≤ takeEvent I e from le_sup_left)
      le_rfl he (fun hx => hx.2 (.inr le_rfl)))
  have hf : 0 < P.futureLoss h I J e := sub_pos.mpr
    (P.potential_lt hp le_rfl (D := skipEvent J e)
      inf_le_left he (fun hx => hx.1.2 le_rfl))
  rcases cost with h₁ | h₂
  · simpa only [pastLoss, futureLoss, neg_sub] using (branchCost_le_iff hpast).mp h₁
  · rw [add_comm]
    simpa only [pastLoss, futureLoss, neg_sub] using (branchCost_le_iff hf).mp h₂

end History
end StableMatchingBound2614
