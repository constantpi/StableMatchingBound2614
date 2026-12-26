import StableMatching.Rotation.Birkhoff
import StableMatchingBound2614.History.Branch

open StableMatching StableMatching.SMP

namespace StableMatchingBound2614

/-- 同じ男性の変更列で生成した順序を載せるための回転のコピー。 -/
structure Event {n : ℕ} (p : SMP n) where
  rot : Rotation p

namespace Event

variable {n : ℕ} {p : SMP n}

/-- 共通の男性を持つ二つの回転の厳密な前後関係。 -/
def step (e f : Event p) : Prop :=
  e.rot < f.rot ∧ ∃ m : p.Man, e.rot.ContainsMan m ∧ f.rot.ContainsMan m

/-- 生成した順序の各経路は元の回転順序で単調である。 -/
theorem path_le {e f : Event p} (h : Relation.ReflTransGen step e f) : e.rot ≤ f.rot := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans hstep.1.le

instance : PartialOrder (Event p) where
  le := Relation.ReflTransGen step
  le_refl _ := .refl
  le_trans _ _ _ h k := h.trans k
  le_antisymm e f h k := by
    obtain ⟨x⟩ := e
    obtain ⟨y⟩ := f
    exact congrArg Event.mk (le_antisymm (path_le h) (path_le k))

instance : Finite (Event p) := Finite.of_surjective Event.mk fun ⟨r⟩ => ⟨r, rfl⟩

/-- 男性の参加イベントの集合。 -/
def line (m : p.Man) : Line (Event p) := {e | e.rot.ContainsMan m}

/-- 同じ男性の参加列内では回転順序をすべて保存する。 -/
theorem line_le {m : p.Man} {e f : Event p} (he : e ∈ line m) (hf : f ∈ line m)
    (h : e.rot ≤ f.rot) : e ≤ f := by
  rcases h.eq_or_lt with eq | lt
  · cases e
    cases f
    exact le_of_eq (congrArg Event.mk eq)
  · exact Relation.ReflTransGen.single ⟨lt, m, he, hf⟩

/-- 男性の変更列は生成順序でも鎖をなす。 -/
theorem line_chain (m : p.Man) : IsChain (· ≤ ·) (line m) := by
  intro e he f hf _
  exact (Rotation.le_total_of_containsMan m he hf).imp (line_le he hf) (line_le hf he)

/-- 被覆関係には必ず両端に参加する男性がいる。 -/
theorem shared (e f : Event p) (h : e ⋖ f) : ∃ m, e ∈ line m ∧ f ∈ line m := by
  have path : Relation.ReflTransGen step e f := h.le
  cases path with
  | refl => exact (lt_irrefl _ h.lt).elim
  | @tail g _ hpath hs =>
    have hgf : g < f := lt_of_le_of_ne (Relation.ReflTransGen.single hs)
      (fun he => hs.1.ne (congrArg rot he))
    have eq : e = g := (show e ≤ g from hpath).eq_or_lt.resolve_right fun hlt => h.2 hlt hgf
    subst g
    exact hs.2

/-- 元の回転順序の切断を同じイベント集合に写す。 -/
def relax (D : LowerSet (Rotation p)) : LowerSet (Event p) :=
  ⟨{e | e.rot ∈ D}, fun _ _ h hx => D.lower (path_le h) hx⟩

/-- 比較を減らしても異なる切断は区別できる。 -/
theorem relax_injective : Function.Injective (relax (p := p)) := by
  intro D D' h
  ext r
  change Event.mk r ∈ relax D ↔ Event.mk r ∈ relax D'
  rw [h]

/-- 安定マッチングを男性列から生成した順序の下方閉集合へ埋め込む。 -/
noncomputable def encode (p : SMP n) : p.StableMatching ↪ LowerSet (Event p) where
  toFun S := relax (Rotation.stableMatchingOrderIsoLowerSet S)
  inj' := relax_injective.comp Rotation.stableMatchingOrderIsoLowerSet.injective

/-- Proposition 2.1 の個数評価。 -/
theorem card_le_idealCount (p : SMP n) :
    Nat.card p.StableMatching ≤ idealCount (⊥ : LowerSet (Event p)) ⊤ := by
  let _ : Finite (LowerSet (Event p)) := Finite.of_injective
    (fun I : LowerSet (Event p) => (I : Set (Event p))) SetLike.coe_injective
  simpa [idealCount, Set.Icc_bot_top] using Nat.card_le_card_of_injective _ (encode p).injective

end Event
end StableMatchingBound2614
