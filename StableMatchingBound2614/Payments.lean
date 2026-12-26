import StableMatchingBound2614.Delay

namespace StableMatchingBound2614.History

variable {E M W : Type} [PartialOrder E] [Finite E] [Fintype M] [Fintype W]
  (P : History M W E)

/-- 男女それぞれの変更についての総和を、新しく成立するペアの和に直す。 -/
theorem pair_sum (a : M → E → ℝ) (b : W → E → ℝ) :
    (∑ m, ∑ e ∈ prefixEvents ⊤ (P.men m), a m e) +
      (∑ w, ∑ e ∈ prefixEvents ⊤ (P.women w), b w e) =
    ∑ m, ∑ e ∈ prefixEvents ⊤ (P.men m), (a m e + b (P.newPartner m e) e) := by
  classical
  simp only [Finset.sum_add_distrib]
  congr 1
  let _ := Fintype.ofFinite E
  have reorder {X : Type} [Fintype X] (l : X → Line E) (f : X → E → ℝ) :
      (∑ x, ∑ e ∈ prefixEvents ⊤ (l x), f x e) =
        ∑ e : E, ∑ x, if e ∈ l x then f x e else 0 := by
    rw [Finset.sum_comm (f := fun e x => if e ∈ l x then f x e else 0)]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_filter]
    have eq : prefixEvents ⊤ (l x) = Finset.univ.filter (fun e => e ∈ l x) := by
      ext e
      simp [prefixEvents]
    rw [eq]
  rw [reorder P.women b, reorder P.men (fun m e => b (P.newPartner m e) e)]
  apply Finset.sum_congr rfl
  intro e _
  let X := P.atCut (LowerSet.Iic e)
  refine (Equiv.sum_comp X (fun w => if e ∈ P.women w then b w e else 0)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro m _
  have iff : e ∈ P.women (X m) ↔ e ∈ P.men m := by
    refine ⟨fun h => ?_, fun hm => P.new_woman hm⟩
    have ht : e ∈ P.men (X.symm (X m)) := P.swap.new_woman h
    rwa [Equiv.symm_apply_apply] at ht
  rw [iff]
  rfl

/-- 人ごとの H と E, R の総額。 -/
noncomputable def fund (h b : ℕ → ℝ) (R : ℕ → ℕ → ℝ) (m : M) : ℝ :=
  ∑ e ∈ prefixEvents ⊤ (P.men m),
    let i := posBefore (P.men m) e + 1
    let s := (P.swap.active (LowerSet.Iic e)).ncard
    ((i + 1 : ℕ) : ℝ) * h i + b i + (reserve h i s + R i s)

/-- 二人の初出位置と次数に対して検証する支払い条件。 -/
def Payments (h g b : ℕ → ℝ) (R : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j u v s : ℕ, u < i → v < j → i + 1 ≤ s → j + 1 ≤ s → u + 1 + (v + 1) ≤ s →
    b i + b j + R i s + R j s ≤ payment h g i s u + payment h g j s v

/-- 新たなペアの両端を合わせると、基礎額と追加費用の合計を確保できる。 -/
theorem fund_le_paid {h g b : ℕ → ℝ} {R : ℕ → ℕ → ℝ} (pay : Payments h g b R) :
    (∑ m, P.fund h b R m) + (∑ w, P.swap.fund h b R w) ≤
      (∑ m, P.paid h g m) + (∑ w, P.swap.paid h g w) := by
  unfold fund paid
  have hwomen : P.swap.men = P.women := rfl
  simp only [hwomen]
  rw [P.pair_sum, P.pair_sum]
  apply Finset.sum_le_sum
  intro m _
  apply Finset.sum_le_sum
  intro e he
  have hm : e ∈ P.men m := ((Set.Finite.mem_toFinset _).mp he).2
  have hw : e ∈ P.swap.men (P.newPartner m e) := P.new_woman hm
  have h₁ := P.support_min hm
  have h₂ := P.swap.support_min hw
  have heq : P.swap.swap.active (LowerSet.Iic e) = P.active (LowerSet.Iic e) := rfl
  rw [heq, P.active_card] at h₂
  have bound := pay _ _ _ _ _ (Nat.lt_succ_of_le (P.delayStart_le hm))
    (Nat.lt_succ_of_le (P.swap.delayStart_le hw)) h₁ h₂ (P.meeting_indices hm)
  rw [heq, P.active_card]
  simp only [hwomen] at bound
  linarith only [bound]

/-- 第3節の資金不等式。 -/
theorem support_fund {h g b : ℕ → ℝ} {R : ℕ → ℕ → ℝ}
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ h i) (g1 : g 1 = 0) (g2 : g 2 = 0)
    (pay : Payments h g b R) :
    (∑ m, P.fund h b R m) + (∑ w, P.swap.fund h b R w) ≤
      2 * ∑ x, (P.potential h ⊥ ⊤ - P.potential h ⊥ (P.avoid x)) := by
  rw [P.support_identity]
  refine (P.fund_le_paid pay).trans (add_le_add ?_ ?_)
  · apply Finset.sum_le_sum
    intro m _
    have eq : P.swap.supportSum h (P.men m) = P.supportSum h (P.men m) := by
      unfold supportSum
      simp_rw [P.active_card]
    exact (P.delay hg g1 g2 m).trans_eq eq
  · exact Finset.sum_le_sum fun w _ => P.swap.delay hg g1 g2 w

end StableMatchingBound2614.History
