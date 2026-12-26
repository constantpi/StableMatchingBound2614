import StableMatchingBound2614.Parents

namespace StableMatchingBound2614

variable {E M W : Type} [PartialOrder E] {e f : E} {l : Line E}

/-- 逆向きの変更の前の位置は、順向きでその変更の後に残る回数。 -/
theorem reverse_pos [Finite E] (hc : IsChain (· ≤ ·) l) (he : e ∈ l) :
    posBefore l e + 1 + posBefore (OrderDual.ofDual ⁻¹' l) (OrderDual.toDual e) =
      degree ⊥ ⊤ l := by
  rw [← degree_through he, degree_add (show (⊥ : LowerSet E) ≤ LowerSet.Iic e from bot_le)
    (show LowerSet.Iic e ≤ ⊤ from le_top)]
  apply congrArg (_ + ·)
  unfold posBefore
  rw [degree_reverse]
  apply congrArg Set.ncard
  ext f
  simp [remaining, flipCut]
  intro hf
  exact ⟨fun h => (show e < f from h).not_ge, fun h => lt_of_le_not_ge
    ((hc.total he hf).resolve_right h) h⟩

namespace History

variable (P : History M W E) {m : M}

/-- 列のイベント以後にもう一度動くかどうかは、最終相手で判定できる。 -/
theorem continues (he : e ∈ P.men m) :
    (∃ f ∈ P.men m, e < f) ↔ P.atCut (LowerSet.Iic e) m ≠ P.atCut ⊤ m := by
  rw [P.change _ _ le_top]
  constructor
  · rintro ⟨f, hm, hf⟩
    exact ⟨f, ⟨LowerSet.mem_top, hf.not_ge⟩, hm⟩
  · rintro ⟨f, hf, hm⟩
    exact ⟨f, hm, lt_of_le_not_ge (((P.manChain m).total he hm).resolve_right hf.2) hf.2⟩

/-- 新たに組んだ男女が再度動くかどうかは同じ。 -/
theorem pair_continues (he : e ∈ P.men m) :
    (∃ f ∈ P.men m, e < f) ↔ (∃ f ∈ P.women (P.newPartner m e), e < f) := by
  rw [P.continues he]
  have hw : e ∈ P.swap.men (P.newPartner m e) := P.new_woman he
  refine Iff.trans ?_ (P.swap.continues hw).symm
  change _ ↔ (P.atCut (LowerSet.Iic e)).symm (P.atCut (LowerSet.Iic e) m) ≠
    (P.atCut ⊤).symm (P.atCut (LowerSet.Iic e) m)
  rw [Equiv.symm_apply_apply]
  exact not_congr ⟨fun h => by rw [h, Equiv.symm_apply_apply],
    fun h => ((congrArg (P.atCut ⊤) h).trans ((P.atCut ⊤).apply_symm_apply _)).symm⟩

/-- 親に次のイベントがなければ反対側の子もそこで止まる。 -/
theorem continues_iff [Finite E] (he : e ∈ P.men m) :
    (∃ f ∈ P.men m, e < f) ↔ posBefore (P.men m) e + 1 < degree ⊥ ⊤ (P.men m) := by
  rw [P.continues he, P.change _ _ le_top, degree_add
    (bot_le : (⊥ : LowerSet E) ≤ LowerSet.Iic e) le_top, degree_through he,
    lt_add_iff_pos_right, degree, Set.ncard_pos (Set.toFinite _)]
  exact ⟨fun ⟨f, hf, hm⟩ => ⟨f, hf, hm⟩, fun ⟨f, hf, hm⟩ => ⟨f, hf, hm⟩⟩

variable [Finite E] [Finite M] [Finite W]

/-- 親の次数が2であることと子の次数が1であることの同値性。 -/
theorem stops_iff (hx : P.ParentAt m e) :
    degree ⊥ ⊤ (P.men m) = 2 ↔ degree ⊥ ⊤ (P.women (P.newPartner m e)) = 1 := by
  have hw : P.newPartner m e ∈ P.swap.group e := P.exceptional_old_target hx.1 hx.2.1 hx.2.2
  have hew := (P.swap.group_iff.mp hw).1
  have eq := P.pair_continues hx.2.1
  change _ ↔ ∃ f ∈ P.swap.men (P.newPartner m e), e < f at eq
  rw [P.continues_iff hx.2.1, P.swap.continues_iff hew, P.parent_second hx,
    (P.swap.first_iff hew).mp hw] at eq
  have ha := P.pos_lt hx.2.1
  have hc := P.swap.pos_lt hew
  rw [P.parent_second hx] at ha
  rw [(P.swap.first_iff hew).mp hw] at hc
  change _ ↔ degree ⊥ ⊤ (P.swap.men (P.newPartner m e)) = 1
  omega

/-- 親が動く最後のイベントまで共有ペアが続く場合を含め、次のイベントを個人列から選ぶ。 -/
theorem child_next (hx : P.ParentAt m e) (ha : 3 ≤ degree ⊥ ⊤ (P.men m)) :
    ∃ f, e < f ∧ f ∈ P.men m ∧ f ∈ P.women (P.newPartner m e) ∧
      posBefore (P.men m) f = 2 ∧
      posBefore (P.women (P.newPartner m e)) f = 1 := by
  let w := P.newPartner m e
  have hm := hx.2.1
  have hw : w ∈ P.swap.group e := P.exceptional_old_target hx.1 hm hx.2.2
  have hew : e ∈ P.women w := P.new_woman hm
  have hex : {t | t ∈ P.men m ∧ e < t}.Nonempty :=
    (P.continues_iff hm).mpr (by rw [P.parent_second hx]; exact ha)
  obtain ⟨f, hf⟩ := (Set.toFinite _).exists_minimal hex
  have hlt := hf.1.2
  have hfm := hf.1.1
  have hn : ∀ t ∈ P.men m, e < t → t < f → False := fun t ht het htf =>
    htf.not_ge (hf.2 (show t ∈ {x | x ∈ P.men m ∧ e < x} from ⟨ht, het⟩) htf.le)
  have hfw : f ∈ P.women w := (P.next_together hm hlt hn).mp hfm
  have hn' : ∀ t ∈ P.women w, e < t → t < f → False := by
    intro t ht het htf
    let S := {g | g ∈ P.women w ∧ e < g ∧ g ≤ t}
    obtain ⟨g, hg⟩ := (Set.toFinite S).exists_minimal ⟨t, ht, het, le_rfl⟩
    have hg' : ∀ u ∈ P.swap.men w, e < u → u < g → False := fun u hu heu hug =>
      hug.not_ge (hg.2 (show u ∈ S from ⟨hu, heu, hug.le.trans hg.1.2.2⟩) hug.le)
    have hgm := (P.swap.next_together (m := w) (e := e) hew hg.1.2.1 hg').mp hg.1.1
    have eq : P.swap.newPartner w e = m := (P.atCut (LowerSet.Iic e)).symm_apply_apply m
    rw [eq] at hgm
    exact hn g hgm hg.1.2.1 (lt_of_le_of_lt hg.1.2.2 htf)
  have aux (l : Line E) (hc : IsChain (· ≤ ·) l) (hnl : ∀ t ∈ l, e < t → t < f → False) (hel : e ∈ l) :
      posBefore l f = posBefore l e + 1 := by
    rw [← degree_through hel]
    unfold posBefore degree
    congr 1
    ext g
    simp only [remaining, LowerSet.coe_bot, Set.sdiff_empty, Set.mem_inter_iff,
      LowerSet.coe_Iio, LowerSet.coe_Iic, Set.mem_Iio, Set.mem_Iic]
    exact ⟨fun h => ⟨(by
      by_contra hne
      exact hnl g h.2 (lt_of_le_not_ge ((hc.total hel h.2).resolve_right hne) hne) h.1), h.2⟩, fun h => ⟨lt_of_le_of_lt h.1 hlt, h.2⟩⟩
  refine ⟨f, hlt, hfm, hfw, ?_, ?_⟩
  · rw [aux _ (P.manChain m) hn hm, P.parent_second hx]
  · have hz : posBefore (P.women w) e = 0 := (P.swap.first_iff hew).mp hw
    rw [aux _ (P.womanChain w) hn' hew, hz]

/-- Lemma 4.3 の二つの逆位置を指定し、それぞれの支持を下から抑える。 -/
theorem reverse_positions (hx : P.ParentAt m e) (ha : 3 ≤ degree ⊥ ⊤ (P.men m)) :
    ∃ f, e < f ∧ f ∈ P.women (P.newPartner m e) ∧
      posBefore (P.reverse.women (P.newPartner m e)) (OrderDual.toDual f) + 2 =
        degree ⊥ ⊤ (P.women (P.newPartner m e)) ∧
      posBefore (P.reverse.women (P.newPartner m e)) (OrderDual.toDual e) + 1 =
        degree ⊥ ⊤ (P.women (P.newPartner m e)) ∧
      degree ⊥ ⊤ (P.men m) - 1 ≤ P.reverse.support (OrderDual.toDual f) ∧
      P.reverse.support (OrderDual.toDual f) ≤ P.reverse.support (OrderDual.toDual e) := by
  obtain ⟨f, hef, hfm, hfw, hp, hc⟩ := P.child_next hx ha
  have hew : e ∈ P.women (P.newPartner m e) := P.new_woman hx.2.1
  have hcw : posBefore (P.women (P.newPartner m e)) e = 0 :=
    (P.swap.first_iff (m := P.newPartner m e) hew).mp
      (P.exceptional_old_target hx.1 hx.2.1 hx.2.2)
  have h₁ := reverse_pos (P.womanChain _) hfw
  have h₂ := reverse_pos (P.womanChain _) hew
  have h₃ := reverse_pos (P.manChain _) hfm
  rw [hc] at h₁
  rw [hcw] at h₂
  rw [hp] at h₃
  have hi := P.reverse.support_min (m := m) (e := OrderDual.toDual f) hfm
  refine ⟨f, hef, hfw, ?_, ?_, ?_, P.reverse.support_mono
    (show OrderDual.toDual f ≤ OrderDual.toDual e from hef.le)⟩
  · exact (Nat.add_comm _ 2).trans h₁
  · exact (Nat.add_comm _ 1).trans h₂
  · rw [support, P.reverse.active_card]
    change 2 + 1 + posBefore (P.reverse.men m) (OrderDual.toDual f) = _ at h₃
    omega

end History
end StableMatchingBound2614
