import StableMatchingBound2614.ManOrder
import StableMatching.Rotation.StablePairs

open StableMatching StableMatching.SMP

namespace StableMatchingBound2614.Event

variable {n : ℕ} {p : SMP n} {A B : LowerSet (Event p)}

/-- 男性一人に注目し、切断に含まれるその人の参加回転の下方閉包を元の順序で取る。 -/
def project (A : LowerSet (Event p)) (m : p.Man) : LowerSet (Rotation p) :=
  ⟨{r | ∃ e ∈ A, e ∈ line m ∧ r ≤ e.rot}, by
    rintro _ _ h ⟨e, he, hm, hr⟩
    exact ⟨e, he, hm, h.trans hr⟩⟩

/-- 射影は当人の列を正確に保存する。 -/
theorem mem_project {m : p.Man} {e : Event p} (he : e ∈ line m) :
    e.rot ∈ project A m ↔ e ∈ A := by
  constructor
  · rintro ⟨f, hf, hm, h⟩
    exact A.lower (line_le he hm h) hf
  · exact fun h => ⟨e, h, he, le_rfl⟩

/-- 個人の列を元の回転順序で再生したときの相手。 -/
noncomputable def partner (A : LowerSet (Event p)) (m : p.Man) : p.Woman :=
  (SMP.StableMatching.ofRotationLowerSet (project A m)).matching.partnerOfMan m

/-- 射影と個人列上で一致する任意の元の切断で相手を計算できる。 -/
theorem partner_eq {D : LowerSet (Rotation p)} {m : p.Man}
    (h : ∀ e ∈ line m, e ∈ A ↔ e.rot ∈ D) :
    partner A m = (SMP.StableMatching.ofRotationLowerSet D).matching.partnerOfMan m := by
  have aux (J K : LowerSet (Rotation p))
      (hk : ∀ r : Rotation p, r.ContainsMan m → r ∈ J → r ∈ K) :
      (SMP.StableMatching.ofRotationLowerSet (J ⊓ K)).matching.partnerOfMan m =
        (SMP.StableMatching.ofRotationLowerSet J).matching.partnerOfMan m := by
    by_contra hn
    obtain ⟨r, ⟨hr, hnr⟩, hm⟩ := (Rotation.partnerOfMan_ne_iff_exists_mem_diff
      (show J ⊓ K ≤ J from inf_le_left) m).mp hn
    exact hnr ⟨hr, hk r hm hr⟩
  have eq (r : Rotation p) (hr : r.ContainsMan m) : r ∈ project A m ↔ r ∈ D :=
    (mem_project (A := A) (e := ⟨r⟩) (m := m) hr).trans (h ⟨r⟩ hr)
  unfold partner
  rw [← aux (project A m) D (fun r hr => (eq r hr).mp), inf_comm,
    aux D (project A m) (fun r hr => (eq r hr).mpr)]

/-- 元の下方閉集合では対応する安定マッチングを復元する。 -/
theorem partner_relax (D : LowerSet (Rotation p)) (m : p.Man) :
    partner (relax D) m = (SMP.StableMatching.ofRotationLowerSet D).matching.partnerOfMan m :=
  partner_eq (fun _ _ => Iff.rfl)

/-- 個人の相手の変化はその人の参加イベントで判定できる。 -/
theorem partner_change (hab : A ≤ B) (m : p.Man) :
    partner A m ≠ partner B m ↔ ∃ e ∈ remaining A B, e ∈ line m := by
  have hle : project A m ≤ project B m := by
    rintro _ ⟨e, he, hm, hr⟩
    exact ⟨e, hab he, hm, hr⟩
  rw [partner, partner, Rotation.partnerOfMan_ne_iff_exists_mem_diff hle m]
  constructor
  · rintro ⟨r, ⟨hr, hn⟩, hm⟩
    have he : (mk r : Event p) ∈ line m := hm
    exact ⟨mk r, ⟨(mem_project he).mp hr, mt (mem_project he).mpr hn⟩, he⟩
  · rintro ⟨e, ⟨he, hn⟩, hm⟩
    exact ⟨e.rot, ⟨(mem_project hm).mpr he, mt (mem_project hm).mp hn⟩, hm⟩

/-- 射影によって得られる相手全体が安定相手全体に一致する。 -/
theorem range_partner (m : p.Man) :
    Set.range (fun A => partner A m) = {w | p.IsStablePair m w} := by
  ext w
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨SMP.StableMatching.ofRotationLowerSet (project A m), rfl⟩
  · rintro ⟨S, rfl⟩
    exact ⟨relax S.toRotationLowerSet, by dsimp only; rw [partner_relax,
      SMP.StableMatching.ofRotationLowerSet_toRotationLowerSet]⟩

/-- 参加者の直前・直後の相手は、元の順序での同じ回転の両端に一致する。 -/
theorem principal_partner (e : Event p) {m : p.Man} (hm : e ∈ line m) :
    partner (LowerSet.Iio e) m =
      (SMP.StableMatching.ofRotationLowerSet (LowerSet.Iio e.rot)).matching.partnerOfMan m ∧
    partner (LowerSet.Iic e) m =
      (SMP.StableMatching.ofRotationLowerSet (LowerSet.Iic e.rot)).matching.partnerOfMan m := by
  constructor
  · apply partner_eq
    intro f hf
    change f < e ↔ f.rot < e.rot
    constructor
    · exact fun h => lt_of_le_not_ge (path_le h.le)
        (fun k => h.not_ge (line_le hm hf k))
    · exact fun h => lt_of_le_not_ge (line_le hf hm h.le)
        (fun k => h.not_ge (path_le k))
  · exact partner_eq (fun _ hf => ⟨path_le, line_le hf hm⟩)

/-- イベントによって移動した女性の直前の相手もそのイベントに参加する。 -/
theorem old_owner (e : Event p) {m : p.Man} (hm : e ∈ line m) :
    ∃ x : p.Man, x ≠ m ∧ e ∈ line x ∧
      partner (LowerSet.Iio e) x = partner (LowerSet.Iic e) m := by
  let D := LowerSet.Iio e.rot
  let D' := LowerSet.Iic e.rot
  let X := (SMP.StableMatching.ofRotationLowerSet D).matching.equiv
  let x := X.symm (partner (LowerSet.Iic e) m)
  have eq : X x = partner (LowerSet.Iic e) m := X.apply_symm_apply _
  have ne : x ≠ m := by
    intro h
    have hn := (partner_change
      (show LowerSet.Iio e ≤ LowerSet.Iic e from fun r ha => (show r < e from ha).le) m).mpr
        ⟨e, ⟨le_refl e, lt_irrefl e⟩, hm⟩
    exact hn ((principal_partner e hm).1.trans ((congrArg X h.symm).trans eq))
  have hx : e ∈ line x := by
    have hn : X x ≠ (SMP.StableMatching.ofRotationLowerSet D').matching.partnerOfMan x := by
      rw [eq, (principal_partner e hm).2]
      exact (SMP.StableMatching.ofRotationLowerSet D').matching.equiv.injective.ne ne.symm
    obtain ⟨r, ⟨hr, hnr⟩, hx⟩ := (Rotation.partnerOfMan_ne_iff_exists_mem_diff
      (show D ≤ D' from fun r ha => (show r < e.rot from ha).le) x).mp hn
    have er : r = e.rot := (show r ≤ e.rot from hr).eq_or_lt.resolve_right hnr
    rw [er] at hx
    exact hx
  exact ⟨x, ne, hx, (principal_partner e hx).1.trans eq⟩


/-- 参加列上の実行済み部分が等しければ相手が等しい。 -/
theorem partner_congr {m : p.Man} (h : ∀ e ∈ line m, e ∈ A ↔ e ∈ B) :
    partner A m = partner B m :=
  partner_eq (D := project B m) fun e he => (h e he).trans (mem_project he).symm

/-- 一つのイベントを挟む区間。 -/
def Single (A B : LowerSet (Event p)) (e : Event p) : Prop :=
  A ≤ B ∧ ∀ f, f ∈ remaining A B ↔ f = e

/-- 変更者の前後の相手は、無関係なイベントをどちらに置いても変わらない。 -/
theorem Single.ends {e : Event p} (h : Single A B e) {m : p.Man} (hm : e ∈ line m) :
    partner A m = partner (LowerSet.Iio e) m ∧ partner B m = partner (LowerSet.Iic e) m := by
  have he := (h.2 e).mpr rfl
  constructor
  · apply partner_congr
    intro f hf
    constructor
    · intro ha
      exact lt_of_le_not_ge (((line_chain m).total hf hm).resolve_right
        (fun hl => he.2 (A.lower hl ha))) (fun hl => he.2 (A.lower hl ha))
    · intro hf'
      by_contra hn
      exact (show f < e from hf').ne ((h.2 f).mp ⟨B.lower (le_of_lt hf') he.1, hn⟩)
  · apply partner_congr
    intro f hf
    constructor
    · intro hb
      rcases (line_chain m).total hf hm with hle | hle
      · exact hle
      · have eq := (h.2 f).mp ⟨hb, fun ha => he.2 (A.lower hle ha)⟩
        exact eq.le
    · exact fun hf' => B.lower hf' he.1

/-- 単一の変更で得た相手は、直前に同じ回転の別の参加者と組んでいた。 -/
theorem Single.old {e : Event p} (h : Single A B e) {m : p.Man} (hm : e ∈ line m) :
    ∃ x, x ≠ m ∧ e ∈ line x ∧ partner A x = partner B m := by
  obtain ⟨x, hn, hx, heq⟩ := old_owner e hm
  exact ⟨x, hn, hx, (h.ends hx).1.trans (heq.trans (h.ends hm).2.symm)⟩

/-- 最大イベントを外すと一つ前の切断が得られる。 -/
theorem remove_max {e : Event p} (he : Maximal (· ∈ B) e) : Single (skipEvent B e) B e := by
  refine ⟨inf_le_left, fun f => ?_⟩
  constructor
  · rintro ⟨hf, hn⟩
    have hle : e ≤ f := by
      by_contra h
      exact hn ⟨hf, h⟩
    exact le_antisymm (he.2 hf hle) hle
  · rintro rfl
    exact ⟨he.1, fun h => h.2 (le_refl f)⟩

/-- 弱めた順序の切断でも、各男性の相手は互いに異なる。 -/
theorem partner_injective (B : LowerSet (Event p)) : Function.Injective (partner B) := by
  by_cases h : (B : Set (Event p)).Nonempty
  · obtain ⟨e, he⟩ := (Set.toFinite _).exists_maximal h
    have hs := remove_max (B := B) he
    have ih := partner_injective (skipEvent B e)
    have same (m : p.Man) (hn : e ∉ line m) : partner (skipEvent B e) m = partner B m := by
      by_contra hne
      obtain ⟨f, hf, hm⟩ := (partner_change hs.1 m).mp hne
      exact hn ((hs.2 f).mp hf ▸ hm)
    intro x y eq
    by_cases hx : e ∈ line x
    · by_cases hy : e ∈ line y
      · have hxy := ((hs.ends hx).2.symm.trans eq).trans (hs.ends hy).2
        rw [(principal_partner e hx).2, (principal_partner e hy).2] at hxy
        exact (SMP.StableMatching.ofRotationLowerSet (LowerSet.Iic e.rot)).matching.equiv.injective hxy
      · obtain ⟨z, _, hz, hz'⟩ := hs.old hx
        exact (hy ((ih (hz'.trans (eq.trans (same y hy).symm))) ▸ hz)).elim
    · by_cases hy : e ∈ line y
      · obtain ⟨z, _, hz, hz'⟩ := hs.old hy
        exact (hx ((ih (hz'.trans (eq.symm.trans (same x hx).symm))) ▸ hz)).elim
      · exact ih ((same x hx).trans (eq.trans (same y hy).symm))
  · have eq : B = relax ⊥ := by
      ext e
      exact iff_of_false (fun he => h ⟨e, he⟩) (by change e.rot ∉ (⊥ : LowerSet (Rotation p)); simp)
    rw [eq]
    intro x y heq
    rw [partner_relax, partner_relax] at heq
    exact (SMP.StableMatching.ofRotationLowerSet (⊥ : LowerSet (Rotation p))).matching.equiv.injective heq
termination_by (B : Set (Event p)).ncard
decreasing_by
  exact Set.ncard_lt_ncard ⟨fun _ hx => hx.1, fun h => (h he.1).2 (le_refl e)⟩

end StableMatchingBound2614.Event
