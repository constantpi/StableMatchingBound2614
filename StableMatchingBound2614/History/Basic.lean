import Mathlib.Order.UpperLower.Principal
import Mathlib.Order.Preorder.Chain
import Mathlib.Data.Set.Card
import Mathlib.Order.Cover

namespace StableMatchingBound2614

variable {E : Type} [PartialOrder E]

/-- 両端の間で実行できるイベントの集合。 -/
def remaining (A B : LowerSet E) : Set E := (B : Set E) \ (A : Set E)

/-- 各参加者が関与するイベントを表す。 -/
abbrev Line (E : Type) := Set E

/-- 二つの切断の間での個人の相手変更回数。 -/
noncomputable def degree (A B : LowerSet E) (line : Line E) : ℕ :=
  (remaining A B ∩ line).ncard

/-- 各時点のペアと、個人の変更列を備えた有限の交換履歴。 -/
structure History (M W E : Type) [PartialOrder E] where
  men : M → Line E
  women : W → Line E
  atCut : LowerSet E → M ≃ W
  manChain : ∀ m, IsChain (· ≤ ·) (men m)
  womanChain : ∀ w, IsChain (· ≤ ·) (women w)
  moves : ∀ e, ∃ m m', m ≠ m' ∧ e ∈ men m ∧ e ∈ men m'
  shared : ∀ e f, e ⋖ f → ∃ m, e ∈ men m ∧ f ∈ men m
  change : ∀ A B : LowerSet E, A ≤ B → ∀ m,
    atCut A m ≠ atCut B m ↔ ∃ e ∈ remaining A B, e ∈ men m
  changeInv : ∀ A B : LowerSet E, A ≤ B → ∀ w,
    (atCut A).symm w ≠ (atCut B).symm w ↔ ∃ e ∈ remaining A B, e ∈ women w

variable {M W : Type} (P : History M W E) {A B C : LowerSet E}

/-- 実行区間を中間時点で分けると、個人の変更回数は加法的である。 -/
theorem degree_add [Finite E] (h : A ≤ B) (k : B ≤ C) (l : Line E) :
    degree A C l = degree A B l + degree B C l := by
  have eq : remaining A C ∩ l = (remaining A B ∩ l) ∪ (remaining B C ∩ l) := by
    ext x
    simp only [remaining, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union]
    have ab : x ∈ A → x ∈ B := fun hx => h hx
    have bc : x ∈ B → x ∈ C := fun hx => k hx
    tauto
  unfold degree
  rw [eq, Set.ncard_union_eq]
  exact Set.disjoint_left.mpr fun _ hx hy => hy.1.2 hx.1.1

/-- 初期から切断までに会った相手の集合。 -/
def History.met (I : LowerSet E) (m : M) : Set W :=
  {w | ∃ J : LowerSet E, J ≤ I ∧ P.atCut J m = w}

/-- ある男性の列で I に入る部分が J のものに含まれれば、共通部分での相手は I と同じ。 -/
theorem History.atCut_inf (m : M) (h : ∀ e ∈ P.men m, e ∈ A → e ∈ B) :
    P.atCut (A ⊓ B) m = P.atCut A m := by
  by_contra hn
  obtain ⟨e, he, hm⟩ := (P.change _ _ inf_le_left m).mp hn
  exact he.2 ⟨he.1, h e hm he.1⟩

/-- 一人の参加列に対する二つの切断の制限は包含関係にある。 -/
theorem line_total {l : Line E} (hc : IsChain (· ≤ ·) l) (I J : LowerSet E) :
    (∀ e ∈ l, e ∈ I → e ∈ J) ∨ (∀ e ∈ l, e ∈ J → e ∈ I) := by
  by_cases h : ∀ e ∈ l, e ∈ I → e ∈ J
  · exact .inl h
  push Not at h
  obtain ⟨e, he, hi, hj⟩ := h
  right
  intro f hf hfj
  exact I.lower (show f ≤ e from
    (hc.total hf he).resolve_right fun hef => hj (J.lower hef hfj)) hi

/-- 同じ相手を持つ二つの切断は、その人の変更列上で同じ位置にある。 -/
theorem History.same_prefix (m : M) (h : P.atCut A m = P.atCut B m) :
    ∀ e ∈ P.men m, e ∈ A ↔ e ∈ B := by
  have eq : P.atCut (A ⊓ B) m = P.atCut A m := by
    rcases line_total (P.manChain m) A B with ha | hb
    · exact P.atCut_inf m ha
    · rw [inf_comm, P.atCut_inf m hb, h]
  intro e he
  constructor
  · exact fun ha => by
      by_contra hb
      exact (P.change _ _ inf_le_left m).mpr
        ⟨e, ⟨ha, fun hx => hb hx.2⟩, he⟩ eq
  · exact fun hb => by
      by_contra ha
      exact (P.change _ _ inf_le_right m).mpr
        ⟨e, ⟨hb, fun hx => ha hx.1⟩, he⟩ (eq.trans h)

end StableMatchingBound2614
