import StableMatchingBound2614.History.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.UpperLower.CompleteLattice

namespace StableMatchingBound2614

variable {E : Type} [PartialOrder E] {A B : LowerSet E} {e : E}

/-- e を含める分岐の新しい左端。 -/
def takeEvent (A : LowerSet E) (e : E) : LowerSet E := A ⊔ LowerSet.Iic e

/-- e を含めない分岐の新しい右端。 -/
def skipEvent (B : LowerSet E) (e : E) : LowerSet E :=
  B ⊓ (UpperSet.Ici e).compl

/-- 区間内の下方閉集合の個数。 -/
noncomputable def idealCount (A B : LowerSet E) : ℕ := (Set.Icc A B).ncard

/-- e を含めることはその過去すべてを実行することと同値。 -/
theorem takeEvent_le {I : LowerSet E} :
    takeEvent A e ≤ I ↔ A ≤ I ∧ e ∈ I := by
  rw [takeEvent, sup_le_iff]
  exact and_congr_right' ⟨fun h => h (show e ∈ LowerSet.Iic e from le_rfl),
    fun h _ hx => I.lower hx h⟩

/-- e を除外することはその未来すべてを除外することと同値。 -/
theorem le_skipEvent {I : LowerSet E} :
    I ≤ skipEvent B e ↔ I ≤ B ∧ e ∉ I := by
  rw [skipEvent, le_inf_iff]
  exact and_congr_right' ⟨fun h he => h he le_rfl,
    fun h _ hx he => h (I.lower he hx)⟩

/-- 許容される切断を e を含むものと含まないものに分割する。 -/
theorem split_cuts (A B : LowerSet E) (e : E) :
    Set.Icc A B = Set.Icc (takeEvent A e) B ∪ Set.Icc A (skipEvent B e) := by
  ext I
  simp only [Set.mem_Icc, Set.mem_union, takeEvent_le, le_skipEvent]
  tauto

variable [Finite E]

/-- 第2節の分岐漸化式。 -/
theorem idealCount_split (A B : LowerSet E) (e : E) :
    idealCount A B = idealCount (takeEvent A e) B + idealCount A (skipEvent B e) := by
  let _ : Finite (LowerSet E) := Finite.of_injective
    (fun I : LowerSet E => (I : Set E)) SetLike.coe_injective
  unfold idealCount
  rw [split_cuts A B e, Set.ncard_union_eq]
  exact Set.disjoint_left.mpr fun _ h k =>
    (le_skipEvent.mp k.2).2 (takeEvent_le.mp h.1).2

/-- どちらの分岐でも残りイベント数は厳密に減る。 -/
theorem branch_smaller (he : e ∈ remaining A B) :
    (remaining (takeEvent A e) B).ncard < (remaining A B).ncard ∧
    (remaining A (skipEvent B e)).ncard < (remaining A B).ncard := by
  constructor
  · refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
    exact ⟨fun _ hx => ⟨hx.1, fun h => hx.2 (.inl h)⟩,
      fun h => (h he).2 (.inr le_rfl)⟩
  · refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
    exact ⟨fun _ hx => ⟨hx.1.1, hx.2⟩, fun h => (h he).1.2 le_rfl⟩

/-- 条件を満たすイベントが毎回存在するなら、ポテンシャルの指数で個数を抑えられる。 -/
theorem idealCount_le_exp {E : Type} [PartialOrder E] [Finite E] (F : LowerSet E → LowerSet E → ℝ)
    (base : ∀ I, 0 ≤ F I I)
    (branch : ∀ A B, A < B → ∃ e ∈ remaining A B,
      Real.exp (F (takeEvent A e) B - F A B) +
        Real.exp (F A (skipEvent B e) - F A B) ≤ 1)
    {A B : LowerSet E} (hab : A ≤ B) : (idealCount A B : ℝ) ≤ Real.exp (F A B) := by
  by_cases eq : A = B
  · subst B
    simpa [idealCount, Set.Icc_self] using Real.one_le_exp (base A)
  obtain ⟨e, he, hcost⟩ := branch A B (lt_of_le_of_ne hab eq)
  have h₁ := idealCount_le_exp F base branch
    (show takeEvent A e ≤ B from takeEvent_le.mpr ⟨hab, he.1⟩)
  have h₂ := idealCount_le_exp F base branch
    (show A ≤ skipEvent B e from le_skipEvent.mpr ⟨hab, he.2⟩)
  rw [idealCount_split A B e, Nat.cast_add]
  refine (add_le_add h₁ h₂).trans ?_
  rw [Real.exp_sub, Real.exp_sub, ← add_div, div_le_iff₀ (Real.exp_pos _), one_mul] at hcost
  exact hcost
termination_by (remaining A B).ncard
decreasing_by
  · exact (branch_smaller he).1
  · exact (branch_smaller he).2

/-- 論文第2節の分岐判定関数。 -/
noncomputable def branchCost (z : ℝ) : ℝ := -Real.log (1 - Real.exp (-z))

/-- 分岐費用と指数和判定の同値性。 -/
theorem branchCost_le_iff {p q : ℝ} (hp : 0 < p) :
    branchCost p ≤ q ↔ Real.exp (-p) + Real.exp (-q) ≤ 1 := by
  have h : 0 < 1 - Real.exp (-p) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hp))
  rw [branchCost, neg_le, Real.le_log_iff_exp_le h, le_sub_iff_add_le', add_comm]

end StableMatchingBound2614
