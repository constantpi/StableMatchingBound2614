import StableMatchingBound2614.Meeting
import StableMatchingBound2614.Potential
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace StableMatchingBound2614

variable {E M W : Type} [PartialOrder E] [Finite E]

/-- 全列上の e より前の変更回数。 -/
noncomputable def posBefore (l : Line E) (e : E) : ℕ := degree ⊥ (LowerSet.Iio e) l

/-- ある切断で実行された個人のイベント。 -/
noncomputable def prefixEvents (I : LowerSet E) (l : Line E) : Finset E :=
  (Set.toFinite ((I : Set E) ∩ l)).toFinset

/-- 接頭列の長さと次数は一致する。 -/
theorem card_prefixEvents (I : LowerSet E) (l : Line E) :
    (prefixEvents I l).card = degree ⊥ I l := by
  simp [prefixEvents, degree, remaining]
  exact (Set.ncard_eq_toFinset_card _).symm

/-- 個人列に沿って位置が狭義に増える。 -/
theorem posBefore_lt {l : Line E} {e f : E} (he : e ∈ l) (hef : e < f) :
    posBefore l e < posBefore l f := by
  unfold posBefore degree
  apply Set.ncard_lt_ncard
  · exact ⟨fun x hx => ⟨⟨lt_trans (show x < e from hx.1.1) hef, hx.1.2⟩, hx.2⟩,
      fun h => (show e < e from (h ⟨⟨hef, by simp⟩, he⟩).1.1).false⟩
  · exact Set.toFinite _

/-- 実行済みの添字は接頭列の長さ未満である。 -/
theorem posBefore_lt_degree {l : Line E} {I : LowerSet E} {e : E} (he : e ∈ l) (hi : e ∈ I) :
    posBefore l e < degree ⊥ I l := by
  unfold posBefore degree
  refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
  exact ⟨fun x hx => ⟨⟨I.lower (show x < e from hx.1.1).le hi, hx.1.2⟩, hx.2⟩,
    fun h => (lt_irrefl e) (h ⟨⟨hi, by simp⟩, he⟩).1.1⟩

/-- 変更の位置を使って各人の重み和を書き換える。 -/
theorem sum_positions (h : ℕ → ℝ) (I : LowerSet E) {l : Line E} (hc : IsChain (· ≤ ·) l) :
    weightSum h (degree ⊥ I l) = ∑ e ∈ prefixEvents I l, h (posBefore l e + 1) := by
  classical
  have hinj : Set.InjOn (posBefore l) (prefixEvents I l) := by
    intro e he f hf eq
    simp only [prefixEvents, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_inter_iff] at he hf
    by_contra hn
    rcases hc he.2 hf.2 hn with hef | hfe
    · exact (posBefore_lt he.2 (lt_of_le_of_ne hef hn)).ne eq
    · exact (posBefore_lt hf.2 (lt_of_le_of_ne hfe (Ne.symm hn))).ne eq.symm
  have eq : (prefixEvents I l).image (posBefore l) = Finset.range (degree ⊥ I l) := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
      simp only [prefixEvents, Set.Finite.mem_toFinset, Set.mem_inter_iff] at he
      exact Finset.mem_range.mpr (posBefore_lt_degree he.2 he.1)
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range, card_prefixEvents]
  rw [weightSum, ← eq, Finset.sum_image hinj]

namespace History

variable (P : History M W E)

/-- 初期ラベル x を一度も動かさずに実行できる最大の切断。 -/
def avoid (x : M) : LowerSet E :=
  ⟨{e | x ∉ P.active (LowerSet.Iic e)}, fun _ _ h hn hx =>
    hn (P.active_mono (show LowerSet.Iic _ ≤ LowerSet.Iic _ from
      fun _ hf => le_trans hf h) hx)⟩

/-- ある列の重みのうち、ラベル x の最初の変更以降に失われる総額。 -/
noncomputable def tailCharge (h : ℕ → ℝ) (l : Line E) (x : M) : ℝ :=
  weightSum h (degree ⊥ ⊤ l) - weightSum h (degree ⊥ (P.avoid x) l)

/-- 各イベントをそれ以前に動いた全ラベルに一度ずつ課金した和。 -/
noncomputable def supportSum (h : ℕ → ℝ) (l : Line E) : ℝ :=
  ∑ e ∈ prefixEvents ⊤ l, ((P.active (LowerSet.Iic e)).ncard : ℝ) * h (posBefore l e + 1)

variable [Fintype M]

/-- 一人の変更列についてラベルと位置の二重和を交換する。 -/
theorem sum_tailCharge (h : ℕ → ℝ) {l : Line E} (hc : IsChain (· ≤ ·) l) :
    ∑ x, P.tailCharge h l x = P.supportSum h l := by
  classical
  have single (x : M) :
      P.tailCharge h l x = ∑ e ∈ prefixEvents ⊤ l,
        if x ∈ P.active (LowerSet.Iic e) then h (posBefore l e + 1) else 0 := by
    have aux : prefixEvents (P.avoid x) l = (prefixEvents ⊤ l).filter
        (fun e => x ∉ P.active (LowerSet.Iic e)) := by
      ext e
      simp [prefixEvents, and_comm]
      exact fun _ => Iff.rfl
    rw [tailCharge, sum_positions h _ hc, sum_positions h _ hc, aux,
      Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hh : x ∈ P.active (LowerSet.Iic e) <;> simp [hh]
  simp_rw [single]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have eq : Finset.univ.filter (fun x => x ∈ P.active (LowerSet.Iic e)) =
      (Set.toFinite (P.active (LowerSet.Iic e))).toFinset := by ext; simp
  rw [eq, ← Set.ncard_eq_toFinset_card]

/-- 第3節の支持恒等式。動かないラベルの項はゼロになる。 -/
theorem support_identity [Fintype W] (h : ℕ → ℝ) :
    2 * ∑ x, (P.potential h ⊥ ⊤ - P.potential h ⊥ (P.avoid x)) =
      (∑ m, P.supportSum h (P.men m)) + ∑ w, P.supportSum h (P.women w) := by
  have aux (x : M) :
      2 * (P.potential h ⊥ ⊤ - P.potential h ⊥ (P.avoid x)) =
      (∑ m, P.tailCharge h (P.men m) x) + ∑ w, P.tailCharge h (P.women w) x := by
    simp only [potential, tailCharge, Finset.sum_sub_distrib]
    ring
  rw [Finset.mul_sum]
  simp_rw [aux, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => P.sum_tailCharge h (P.manChain m)
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => P.sum_tailCharge h (P.womanChain w)

end History
end StableMatchingBound2614
