import StableMatchingBound2614.Projection
import StableMatchingBound2614.History.Cut

open StableMatching StableMatching.SMP

namespace StableMatchingBound2614.Event

variable {n : ℕ} {p : SMP n} {A B : LowerSet (Event p)} {e : Event p}

/-- 個人列を同時に読み取ると完全マッチングを得る。 -/
noncomputable def pairing (A : LowerSet (Event p)) : p.Man ≃ p.Woman :=
  Equiv.ofBijective (partner A)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨partner_injective A, by rw [p.card_man, p.card_woman]⟩)

/-- 直前の相手の男性が参加するイベントを女性の列とする。 -/
def female (w : p.Woman) : Line (Event p) :=
  {e | e ∈ line ((pairing (LowerSet.Iio e)).symm w)}

/-- 直前の切断で参加男性の列が揃うと、女性の変更もその男性で判定できる。 -/
theorem female_iff {w : p.Woman} (ha : LowerSet.Iio e ≤ A) (hn : e ∉ A) :
    e ∈ female w ↔ e ∈ line ((pairing A).symm w) := by
  have eq (m : p.Man) (hm : e ∈ line m) :
      pairing A m = pairing (LowerSet.Iio e) m := by
    change partner A m = partner (LowerSet.Iio e) m
    apply partner_congr
    intro f hf
    constructor
    · intro hfA
      have hne : ¬e ≤ f := fun h => hn (A.lower h hfA)
      exact lt_of_le_not_ge (((line_chain m).total hf hm).resolve_right hne) hne
    · exact fun h => ha h
  constructor
  · intro h
    have hx : (pairing (LowerSet.Iio e)).symm w = (pairing A).symm w := by
      apply (pairing A).injective
      rw [eq _ h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [← hx]
    exact h
  · intro h
    have hx : (pairing A).symm w = (pairing (LowerSet.Iio e)).symm w := by
      apply (pairing (LowerSet.Iio e)).injective
      rw [← eq _ h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    unfold female
    simp only [Set.mem_ofPred_eq, ← hx]
    exact h

/-- 比較できない二つのイベントが同じ女性を変更すると、両方の直前で同じ男性を共有する。 -/
theorem female_chain (w : p.Woman) : IsChain (· ≤ ·) (female w) := by
  intro e he f hf _
  by_contra! hn
  let D := LowerSet.Iio e ⊔ LowerSet.Iio f
  have h₁ : e ∉ D := fun h => h.elim (lt_irrefl e) (fun hlt => hn.1 (le_of_lt hlt))
  have h₂ : f ∉ D := fun h => h.elim (fun hlt => hn.2 (le_of_lt hlt)) (lt_irrefl f)
  have hm := (female_iff (A := D) le_sup_left h₁).mp he
  have hm' := (female_iff (A := D) le_sup_right h₂).mp hf
  exact ((line_chain _).total hm hm').elim hn.1 hn.2

/-- 区間の開始時の相手が動く最初のイベントで、女性本人も動く。 -/
theorem female_change (hab : A ≤ B) (w : p.Woman) :
    (pairing A).symm w ≠ (pairing B).symm w ↔ ∃ e ∈ remaining A B, e ∈ female w := by
  let m := (pairing A).symm w
  have eq : partner A m = w := (pairing A).apply_symm_apply w
  have aux : (pairing A).symm w ≠ (pairing B).symm w ↔ partner A m ≠ partner B m := by
    apply not_congr
    rw [eq]
    exact ⟨fun h => by change w = pairing B ((pairing A).symm w)
                       rw [h, Equiv.apply_symm_apply],
      fun h => (pairing B).injective (show partner B m = _ from
        h.symm.trans ((pairing B).apply_symm_apply w).symm)⟩
  rw [aux, partner_change hab]
  constructor
  · intro h
    obtain ⟨e, he, hmin⟩ := (Set.toFinite (remaining A B ∩ line m)).exists_minimal
      (by obtain ⟨f, hf, hm⟩ := h; exact ⟨f, hf, hm⟩)
    refine ⟨e, he.1, ?_⟩
    have hx : partner (LowerSet.Iio e) m = w := by
      refine Eq.trans (partner_congr ?_) eq
      intro f hf
      constructor
      · intro hfe
        by_contra hn
        exact (show f < e from hfe).not_ge
          (hmin (show f ∈ remaining A B ∩ line m from
            ⟨⟨B.lower (le_of_lt hfe) he.1.1, hn⟩, hf⟩) (le_of_lt hfe))
      · intro hfa
        have hn : ¬e ≤ f := fun hle => he.1.2 (A.lower hle hfa)
        exact lt_of_le_not_ge (((line_chain m).total hf he.2).resolve_right hn) hn
    have hy : (pairing (LowerSet.Iio e)).symm w = m := by
      apply (pairing (LowerSet.Iio e)).injective
      exact ((pairing _).apply_symm_apply w).trans hx.symm
    change e ∈ line ((pairing (LowerSet.Iio e)).symm w)
    rw [hy]
    exact he.2
  · rintro ⟨e, he, hw⟩
    by_contra hn
    have hu : partner (A ⊔ LowerSet.Iio e) m = partner A m := by
      by_contra h
      obtain ⟨f, hf, hm⟩ := (partner_change (show A ≤ A ⊔ LowerSet.Iio e from le_sup_left) m).mp (Ne.symm h)
      exact hn ⟨f, ⟨hf.1.elim (fun ha => hab ha) (fun hlt => B.lower (show f < e from hlt).le he.1), hf.2⟩, hm⟩
    have hne : e ∉ A ⊔ LowerSet.Iio e := fun h => h.elim he.2 (lt_irrefl e)
    have hm := (female_iff (A := A ⊔ LowerSet.Iio e) le_sup_right hne).mp hw
    have hm' : (pairing (A ⊔ LowerSet.Iio e)).symm w = m := by
      apply (pairing _).injective
      exact ((pairing _).apply_symm_apply w).trans (hu.trans eq).symm
    rw [hm'] at hm
    exact hn ⟨e, he, hm⟩

/-- Proposition 2.1 の交換履歴。各切断での相手は個人列の射影で計算する。 -/
noncomputable def history (p : SMP n) : History p.Man p.Woman (Event p) where
  men := line
  women := female
  atCut := pairing
  manChain := line_chain
  womanChain := female_chain
  moves e := by
    obtain ⟨m, m', hm, hm', hn⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp
      (Rotation.two_le_ncard_containsMan e.rot)
    exact ⟨m, m', hn, hm, hm'⟩
  shared := shared
  change _ _ := partner_change
  changeInv _ _ := female_change

/-- 履歴で出会う女性はちょうど安定相手である。 -/
theorem met_men (m : p.Man) :
    (history p).met ⊤ m = {w | p.IsStablePair m w} := by
  rw [← range_partner]
  ext w
  exact ⟨fun ⟨J, _, h⟩ => ⟨J, h⟩, fun ⟨J, h⟩ => ⟨J, le_top, h⟩⟩

/-- 履歴で出会う男性も同じ安定ペアの集合から得られる。 -/
theorem met_women (w : p.Woman) :
    (history p).swap.met ⊤ w = {m | p.IsStablePair m w} := by
  ext m
  change (∃ J : LowerSet (Event p), J ≤ ⊤ ∧ (pairing J).symm w = m) ↔ w ∈ {y | p.IsStablePair m y}
  rw [← met_men]
  constructor
  · rintro ⟨J, hj, h⟩
    refine ⟨J, hj, ?_⟩
    change pairing J m = w
    rw [← h, Equiv.apply_symm_apply]
  · rintro ⟨J, hj, h⟩
    change pairing J m = w at h
    exact ⟨J, hj, by rw [← h, Equiv.symm_apply_apply]⟩

/-- 男性の次数はその安定相手数から一つ引いた値。 -/
theorem degree_man (m : p.Man) :
    degree ⊥ ⊤ ((history p).men m) + 1 = {w | p.IsStablePair m w}.ncard := by
  rw [← met_men, History.met_card]

/-- 女性の次数はその安定相手数から一つ引いた値。 -/
theorem degree_woman (w : p.Woman) :
    degree ⊥ ⊤ ((history p).women w) + 1 = {m | p.IsStablePair m w}.ncard := by
  rw [← met_women, History.met_card]
  rfl

end StableMatchingBound2614.Event
