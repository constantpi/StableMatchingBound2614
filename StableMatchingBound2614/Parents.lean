import StableMatchingBound2614.FirstGroups

namespace StableMatchingBound2614.History

variable {E M W : Type} [PartialOrder E] (P : History M W E)
  {e f g : E} {m : M}

/-- 初期交換の直後の例外変更に参加する親。 -/
def ParentAt (m : M) (e : E) : Prop :=
  P.Exceptional e ∧ e ∈ P.men m ∧ m ∈ P.active (LowerSet.Iio e)

/-- 支持は過去の包含に従って増加する。 -/
theorem support_mono [Finite M] (hef : e ≤ f) : P.support e ≤ P.support f :=
  Set.ncard_le_ncard (P.active_mono (show LowerSet.Iic e ≤ LowerSet.Iic f from
    fun _ h => le_trans h hef))

/-- 列上の後続イベントを含む切断に対しての位置の上界。 -/
theorem pos_lt [Finite E] (he : e ∈ P.men m) :
    posBefore (P.men m) e < degree ⊥ ⊤ (P.men m) :=
  posBefore_lt_degree he LowerSet.mem_top

/-- 変更時点の個人位置がゼロであることと初回参加が一致する。 -/
theorem first_iff [Finite E] (he : e ∈ P.men m) :
    m ∈ P.group e ↔ posBefore (P.men m) e = 0 := by
  rw [group, Set.mem_sdiff, and_iff_right (P.active_iff.mpr ⟨e, le_refl e, he⟩)]
  rw [active_iff]
  simp [posBefore, degree, remaining, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]

variable [Finite E] [Finite M] [Finite W]

/-- 親は例外交換でちょうど二回目の変更を行う。 -/
theorem parent_second (hx : P.ParentAt m e) : posBefore (P.men m) e = 1 := by
  have h := P.degree_active hx.2.2
  have ht := P.support_split e
  rw [hx.1.1, hx.1.2] at ht
  have hn : posBefore (P.men m) e ≠ 0 :=
    fun hzero => ((P.first_iff hx.2.1).mpr hzero).2 hx.2.2
  unfold posBefore at hn ⊢
  omega

/-- 同一人物は二回親にはなれない。 -/
theorem parent_unique (he : P.ParentAt m e) (hf : P.ParentAt m f) : e = f := by
  by_contra hn
  rcases P.manChain m he.2.1 hf.2.1 hn with h | h
  · have lt := posBefore_lt he.2.1 (lt_of_le_of_ne h hn)
    rw [P.parent_second he, P.parent_second hf] at lt
    exact lt_irrefl _ lt
  · have lt := posBefore_lt hf.2.1 (lt_of_le_of_ne h (Ne.symm hn))
    rw [P.parent_second he, P.parent_second hf] at lt
    exact lt_irrefl _ lt

omit [Finite M] in
/-- ある時点で動いた人が全支持の相手と会っていれば、その後同じ支持では動けない。 -/
theorem exhausted {I : LowerSet E} (hs : P.support f ≤ 3) (hi : I ≤ LowerSet.Iio f)
    (hd : 2 ≤ degree ⊥ I (P.men m)) (hf : f ∈ P.men m) : False := by
  have hc : 2 ≤ posBefore (P.men m) f := by
    refine hd.trans ?_
    unfold posBefore
    rw [degree_add (bot_le : (⊥ : LowerSet E) ≤ I) hi]
    exact Nat.le_add_right _ _
  have hm : m ∈ P.active (LowerSet.Iic f) := P.active_iff.mpr ⟨f, le_refl f, hf⟩
  have ht := P.degree_active hm
  rw [degree_through hf] at ht
  unfold support at hs
  omega

omit [Finite M] in
/-- 初期交換を含んだ小さい切断で後から動いた人は、初期交換の外のラベルを得る。 -/
theorem outside_pair (hs : P.support e = 2) (he : m ∈ P.group e)
    (hef : e < f) (hf : f ∈ P.men m) :
    P.newPartner m f ∉ P.swap.active (LowerSet.Iic e) := by
  have he' := (P.group_iff.mp he).1
  have hlow : 2 ≤ (P.met (LowerSet.Iic e) m).ncard := by
    rw [P.met_card, degree_through he']
    omega
  have eq := Set.eq_of_subset_of_ncard_le (P.met_active he.1) (by
    rw [← P.active_card]; exact hs.le.trans hlow)
  exact fun hx => P.new_not_met hf (P.met_mono m
    (show LowerSet.Iic e ≤ LowerSet.Iio f from fun _ h => lt_of_le_of_lt h hef) (eq.symm ▸ hx))

/-- 初期交換の参加者が支持3で再び動くとき、その新しい相手はこの時点まで動いていない。 -/
theorem fresh_after_pair (hs : P.support e = 2) (he : m ∈ P.group e)
    (hef : e < f) (hf : f ∈ P.men m) (hsize : P.support f ≤ 3) :
    P.newPartner m f ∈ P.swap.group f := by
  let I := LowerSet.Iio f
  let J := LowerSet.Iic e
  let K := LowerSet.Iic f
  let w := P.newPartner m f
  let x := (P.atCut I).symm w
  have hji : J ≤ I := fun _ h => lt_of_le_of_lt h hef
  have hik : I ≤ K := fun t h => (show t < f from h).le
  have hx : P.atCut I x = w := (P.atCut I).apply_symm_apply _
  have hwj : w ∉ P.swap.active J := P.outside_pair hs he hef hf
  refine ⟨(P.active_partner K m).mpr (P.active_iff.mpr ⟨f, le_refl f, hf⟩), ?_⟩
  intro hw
  have hxi : x ∈ P.active I := (P.active_partner I x).mp (by rw [hx]; exact hw)
  have hxj : x ∈ P.active J := by
    by_contra hn
    let z := (P.atCut ⊥).symm w
    have hz : P.atCut ⊥ z = w := (P.atCut ⊥).apply_symm_apply _
    have hzj : z ∉ P.active J := fun h => hwj (hz ▸ (P.active_initial J z).mpr h)
    have hzi : z ∈ P.active I := (P.active_initial I z).mp (by rw [hz]; exact hw)
    have hne : x ≠ z := fun eq => hxi (hx.trans (by rw [eq, hz]))
    have hsub : {x, z} ⊆ P.active I \ P.active J :=
      Set.insert_subset ⟨hxi, hn⟩ (Set.singleton_subset_iff.mpr ⟨hzi, hzj⟩)
    have hu := Set.ncard_le_ncard hsub
    have hi := (Set.ncard_le_ncard (P.active_mono hik)).trans hsize
    rw [Set.ncard_pair hne, Set.ncard_sdiff (P.active_mono hji)] at hu
    change (P.active J).ncard = 2 at hs
    omega
  have hne : P.atCut J x ≠ P.atCut I x :=
    fun h => hwj ((h.trans hx) ▸ (P.active_partner J x).mpr hxj)
  obtain ⟨g, hg, hgm⟩ := (P.change _ _ hji x).mp hne
  have hd : 2 ≤ degree ⊥ I (P.men x) := by
    obtain ⟨a, ha, hax⟩ := P.active_iff.mp hxj
    exact (Set.one_lt_ncard_iff (Set.toFinite _)).mpr
      ⟨a, g, ⟨⟨hji ha, by simp⟩, hax⟩, ⟨⟨hg.1, by simp⟩, hgm⟩, fun h => hg.2 (h ▸ ha)⟩
  have hxm : x ≠ m := fun eq => P.new_not_met hf ⟨I, le_refl I, (congrArg (P.atCut I) eq.symm).trans hx⟩
  have hn : P.atCut I x ≠ P.atCut K x := by
    rw [hx]
    exact fun eq => hxm ((P.atCut K).injective eq.symm)
  obtain ⟨t, ht, htx⟩ := (P.change I K hik x).mp hn
  have htf : t = f := (show t ≤ f from ht.1).eq_or_lt.resolve_right ht.2
  exact P.exhausted hsize le_rfl hd (htf ▸ htx)

/-- 支持が小さい初期参加者の二回目は例外交換に限られる。 -/
theorem parent_of_small_second (hs : P.support e = 2) (hg : m ∈ P.group e)
    (hlt : e < f) (hf : f ∈ P.men m) (hsize : P.support f ≤ 3) :
    P.ParentAt m f := by
  have hnew := P.fresh_after_pair hs hg hlt hf hsize
  have hp : 0 < (P.swap.group f).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, hnew⟩
  rw [P.group_card_swap] at hp
  have hsize' := P.two_active (e := e) (I := LowerSet.Iio f) hlt
  have ht := P.support_split f
  exact ⟨⟨by omega, by omega⟩, hf, P.active_iff.mpr ⟨e, hlt, (P.group_iff.mp hg).1⟩⟩

omit [Finite M] [Finite W] [Finite E] in
/-- 交換直後のペアは次の変更を共有する。 -/
theorem next_together (he : e ∈ P.men m) (hef : e < f)
    (hn : ∀ g ∈ P.men m, e < g → g < f → False) :
    f ∈ P.men m ↔ f ∈ P.women (P.newPartner m e) := by
  have eq : P.atCut (LowerSet.Iio f) m = P.newPartner m e := by
    by_contra h
    obtain ⟨g, hg, hm⟩ := (P.change (LowerSet.Iic e) (LowerSet.Iio f)
      (fun _ h => lt_of_le_of_lt h hef) m).mp (Ne.symm h)
    have hne : ¬g ≤ e := hg.2
    exact hn g hm (lt_of_le_not_ge (((P.manChain m).total he hm).resolve_right hne) hne) hg.1
  have hw : (P.atCut (LowerSet.Iio f)).symm (P.newPartner m e) = m := by
    rw [← eq, Equiv.symm_apply_apply]
  change _ ↔ f ∈ P.swap.men (P.newPartner m e)
  rw [← P.changes_at, ← P.swap.changes_at]
  change _ ↔ (P.atCut (LowerSet.Iio f)).symm (P.newPartner m e) ≠
    (P.atCut (LowerSet.Iic f)).symm (P.newPartner m e)
  rw [eq, hw]
  exact not_congr ⟨fun h => by rw [h, Equiv.symm_apply_apply],
    fun h => (congrArg (P.atCut (LowerSet.Iic f)) h).trans
      ((P.atCut (LowerSet.Iic f)).apply_symm_apply _ ) |>.symm⟩

/-- 親の新しい相手（反対側の子）が再度動くなら支持は4以上。 -/
theorem child_large (hx : P.ParentAt m e) (hf : f ∈ P.women (P.newPartner m e))
    (hef : e < f) : 4 ≤ P.support f := by
  by_contra! hs
  let S := {t | t ∈ P.women (P.newPartner m e) ∧ e < t ∧ t ≤ f}
  obtain ⟨g, hg⟩ := (Set.toFinite S).exists_minimal ⟨f, hf, hef, le_rfl⟩
  have hn : ∀ t ∈ P.swap.men (P.newPartner m e), e < t → t < g → False := by
    intro t ht het htg
    exact htg.not_ge (hg.2 (show t ∈ S from ⟨ht, het, htg.le.trans hg.1.2.2⟩) htg.le)
  have hm := (P.swap.next_together (P.new_woman hx.2.1) hg.1.2.1 hn).mp hg.1.1
  have eq : P.swap.newPartner (P.newPartner m e) e = m :=
    (P.atCut (LowerSet.Iic e)).symm_apply_apply m
  change g ∈ P.men (P.swap.newPartner (P.newPartner m e) e) at hm
  rw [eq] at hm
  have hd : 2 ≤ degree ⊥ (LowerSet.Iic e) (P.men m) := by
    rw [degree_through hx.2.1, P.parent_second hx]
  exact P.exhausted (f := g) (le_trans (P.support_mono hg.1.2.2) (by omega))
    (I := LowerSet.Iic e) (fun _ h => lt_of_le_of_lt h hg.1.2.1) hd hm

end StableMatchingBound2614.History
