import StableMatchingBound2614.History.Basic
import Mathlib.Data.Finset.Max

namespace StableMatchingBound2614

variable {M W E : Type} [PartialOrder E] (P : History M W E)
  {A B I : LowerSet E}

/-- 個人列に直前の変更が存在すれば、それまでの過去だけで現在の相手を復元できる。 -/
theorem History.last_change [Finite E] (m : M) (I : LowerSet E)
    (h : ∃ e ∈ I, e ∈ P.men m) :
    ∃ e ∈ I, e ∈ P.men m ∧ P.atCut (LowerSet.Iic e) m = P.atCut I m := by
  classical
  let S : Set E := (I : Set E) ∩ P.men m
  obtain ⟨e, he, hmax⟩ := (Set.toFinite S).exists_maximal
    (by obtain ⟨e, hi, hm⟩ := h; exact ⟨e, hi, hm⟩)
  refine ⟨e, he.1, he.2, ?_⟩
  have hle : LowerSet.Iic e ≤ I := fun _ hx => I.lower hx he.1
  by_contra hn
  obtain ⟨f, hf, hm⟩ := (P.change _ _ hle m).mp hn
  rcases (P.manChain m).total he.2 hm with hef | hfe
  · exact hf.2 (hmax (show f ∈ S from ⟨hf.1, hm⟩) hef)
  · exact hf.2 hfe

/-- 会った相手は初期の相手か、列上のある変更直後の相手である。 -/
theorem History.met_eq [Finite E] (I : LowerSet E) (m : M) :
    P.met I m = insert (P.atCut ⊥ m)
      ((fun e => P.atCut (LowerSet.Iic e) m) '' ((I : Set E) ∩ P.men m)) := by
  ext w
  constructor
  · rintro ⟨J, hJ, rfl⟩
    by_cases h : P.atCut ⊥ m = P.atCut J m
    · exact .inl h.symm
    obtain ⟨e, he, hm⟩ := (P.change _ _ bot_le m).mp h
    obtain ⟨f, hf, hfm, eq⟩ := P.last_change m J ⟨e, he.1, hm⟩
    exact .inr ⟨f, ⟨hJ hf, hfm⟩, eq⟩
  · rintro (rfl | ⟨e, ⟨he, _⟩, rfl⟩)
    · exact ⟨⊥, bot_le, rfl⟩
    · exact ⟨LowerSet.Iic e, fun _ hx => I.lower hx he, rfl⟩

/-- 会った人数は列の変更回数より一つ多い。 -/
theorem History.met_card [Finite E] (I : LowerSet E) (m : M) :
    (P.met I m).ncard = degree ⊥ I (P.men m) + 1 := by
  rw [P.met_eq, Set.ncard_insert_of_notMem, Set.InjOn.ncard_image]
  · simp [degree, remaining]
  · intro e he f hf h
    have eq := P.same_prefix m (A := LowerSet.Iic e) (B := LowerSet.Iic f) h
    exact le_antisymm ((eq e he.2).mp le_rfl) ((eq f hf.2).mpr le_rfl)
  · rintro ⟨e, he, h⟩
    exact (P.change ⊥ (LowerSet.Iic e) bot_le m).mpr
      ⟨e, ⟨le_rfl, by simp⟩, he.2⟩ h.symm

/-- 直前と直後を比較したときの変更者はイベントの参加者そのもの。 -/
theorem History.changes_at (e : E) (m : M) :
    P.atCut (LowerSet.Iio e) m ≠ P.atCut (LowerSet.Iic e) m ↔ e ∈ P.men m := by
  rw [P.change _ _ (show LowerSet.Iio e ≤ LowerSet.Iic e from fun _ h => le_of_lt h)]
  constructor
  · rintro ⟨f, ⟨h, k⟩, hf⟩
    exact (show f = e from (show f ≤ e from h).eq_or_lt.resolve_right k) ▸ hf
  · exact fun h => ⟨e, ⟨le_rfl, lt_irrefl _⟩, h⟩

/-- 変更時に新しく組んだ相手もそのイベントに参加している。 -/
theorem History.new_woman {m : M} {e : E} (h : e ∈ P.men m) :
    e ∈ P.women (P.atCut (LowerSet.Iic e) m) := by
  have ne := (P.changes_at e m).mpr h
  let w := P.atCut (LowerSet.Iic e) m
  have hw : (P.atCut (LowerSet.Iio e)).symm w ≠ (P.atCut (LowerSet.Iic e)).symm w := by
    rw [show w = P.atCut (LowerSet.Iic e) m from rfl, Equiv.symm_apply_apply]
    exact fun he => ne (he ▸ (P.atCut (LowerSet.Iio e)).apply_symm_apply w : P.atCut (LowerSet.Iio e) m = w)
  obtain ⟨f, ⟨hf, hn⟩, hm⟩ := (P.changeInv _ _
    (show LowerSet.Iio e ≤ LowerSet.Iic e from fun _ ha => le_of_lt ha) w).mp hw
  have ef : f = e := (show f ≤ e from hf).eq_or_lt.resolve_right hn
  subst f
  exact hm

/-- 被覆辺を共有する男性の中間の相手は、両イベントを共有する。 -/
theorem History.shared_woman (e f : E) (h : e ⋖ f) :
    ∃ w, e ∈ P.women w ∧ f ∈ P.women w := by
  obtain ⟨m, he, hf⟩ := P.shared e f h
  let w := P.atCut (LowerSet.Iic e) m
  have eq : P.atCut (LowerSet.Iio f) m = w := by
    by_contra hn
    obtain ⟨g, ⟨hg, hng⟩, hm⟩ := (P.change _ _
      (show LowerSet.Iic e ≤ LowerSet.Iio f from fun _ hx => lt_of_le_of_lt hx h.lt)
      m).mp (Ne.symm hn)
    exact h.2 (((P.manChain m).total he hm).resolve_right hng |>.lt_of_not_ge hng) hg
  refine ⟨w, P.new_woman he, ?_⟩
  have ne : (P.atCut (LowerSet.Iio f)).symm w ≠ (P.atCut (LowerSet.Iic f)).symm w := by
    rw [← eq, Equiv.symm_apply_apply]
    intro hh
    apply (P.changes_at f m).mpr hf
    apply (P.atCut (LowerSet.Iic f)).symm.injective
    rw [Equiv.symm_apply_apply]
    exact hh.symm
  obtain ⟨g, ⟨hg, hn⟩, hw⟩ := (P.changeInv _ _
    (show LowerSet.Iio f ≤ LowerSet.Iic f from fun _ ha => le_of_lt ha) w).mp ne
  exact (show g = f from (show g ≤ f from hg).eq_or_lt.resolve_right hn) ▸ hw

/-- 男女を入れ替え、女性の列にも男性側と共通の補題を適用する。 -/
def History.swap : History W M E where
  men := P.women
  women := P.men
  atCut I := (P.atCut I).symm
  manChain := P.womanChain
  womanChain := P.manChain
  moves e := by
    obtain ⟨m, m', h, hm, hm'⟩ := P.moves e
    exact ⟨_, _, (P.atCut (LowerSet.Iic e)).injective.ne h, P.new_woman hm, P.new_woman hm'⟩
  shared := P.shared_woman
  change := P.changeInv
  changeInv := P.change

/-- 二つの切断を合併したときの個人の相手は片方の切断での相手に一致する。 -/
theorem History.atCut_sup (m : M) (A B : LowerSet E) :
    P.atCut (A ⊔ B) m = P.atCut A m ∨ P.atCut (A ⊔ B) m = P.atCut B m := by
  rcases line_total (P.manChain m) A B with ha | hb
  · right
    by_contra hn
    obtain ⟨e, he, hm⟩ := (P.change _ _ le_sup_right m).mp (Ne.symm hn)
    exact he.2 (he.1.elim (ha e hm) id)
  · left
    by_contra hn
    obtain ⟨e, he, hm⟩ := (P.change _ _ le_sup_left m).mp (Ne.symm hn)
    exact he.2 (he.1.elim id (hb e hm))

/-- 共通部分の時点で組んでいれば、両方で会った相手は共通部分でも既に訪れている。 -/
theorem History.met_inf {m : M} {w : W} (ha : w ∈ P.met A m) (hb : w ∈ P.met B m) :
    w ∈ P.met (A ⊓ B) m := by
  obtain ⟨I, hi, rfl⟩ := ha
  obtain ⟨J, hj, he⟩ := hb
  exact ⟨I ⊓ J, inf_le_inf hi hj, P.atCut_inf m (fun e hm => (P.same_prefix m he.symm e hm).mp)⟩

end StableMatchingBound2614
