import StableMatchingBound2614.Payments
import StableMatchingBound2614.History.Interval

namespace StableMatchingBound2614.History

variable {M W E : Type} [PartialOrder E] (P : History M W E)
  {I J : LowerSet E} {m : M} {e f : E}

/-- イベント e を最初の変更とするラベル。 -/
def group (e : E) : Set M := P.active (LowerSet.Iic e) \ P.active (LowerSet.Iio e)

/-- イベントで実際に相手を変更する男性。 -/
def participants (e : E) : Set M := {m | e ∈ P.men m}

/-- 支持集合のラベル数。 -/
noncomputable def support (e : E) : ℕ := (P.active (LowerSet.Iic e)).ncard

/-- 切断 I で動いた人には実行済みイベントがある。 -/
theorem active_iff : m ∈ P.active I ↔ ∃ e ∈ I, e ∈ P.men m := by
  change P.atCut I m ≠ P.atCut ⊥ m ↔ _
  rw [ne_comm, P.change _ _ bot_le]
  simp [remaining]

/-- 初期グループに属することは参加列の最小元で判定できる。 -/
theorem group_iff : m ∈ P.group e ↔ IsLeast (P.men m) e := by
  constructor
  · rintro ⟨h, hn⟩
    obtain ⟨f, hf, hm⟩ := P.active_iff.mp h
    have heq : f = e := (show f ≤ e from hf).eq_or_lt.resolve_right
      (fun hlt => hn (P.active_iff.mpr ⟨f, hlt, hm⟩))
    subst f
    refine ⟨hm, fun g hg => ?_⟩
    by_contra h
    exact hn (P.active_iff.mpr ⟨g, lt_of_le_not_ge
      (((P.manChain m).total hg hm).resolve_right h) h, hg⟩)
  · intro h
    exact ⟨P.active_iff.mpr ⟨e, le_refl e, h.1⟩, fun ha => by
      obtain ⟨f, hf, hm⟩ := P.active_iff.mp ha
      exact (show f < e from hf).not_ge (h.2 hm)⟩

/-- 初期ペア単位で最初のイベントが一致する。 -/
theorem active_initial (I : LowerSet E) (m : M) :
    P.atCut ⊥ m ∈ P.swap.active I ↔ m ∈ P.active I := by
  change (P.atCut I).symm (P.atCut ⊥ m) ≠ (P.atCut ⊥).symm (P.atCut ⊥ m) ↔
    P.atCut I m ≠ P.atCut ⊥ m
  rw [Equiv.symm_apply_apply]
  exact not_congr ⟨fun h => (congrArg (P.atCut I) h.symm).trans
    ((P.atCut I).apply_symm_apply _), fun h => by rw [← h, Equiv.symm_apply_apply]⟩

/-- ラベルが初めて変わるイベントは男女で同じ。 -/
theorem group_initial (e : E) (m : M) :
    P.atCut ⊥ m ∈ P.swap.group e ↔ m ∈ P.group e :=
  and_congr (P.active_initial _ m) (not_congr (P.active_initial _ m))

/-- 最初のイベントの未来を除く切断はラベルを回避する最大切断である。 -/
theorem avoid_eq (hm : m ∈ P.group e) : P.avoid m = skipEvent ⊤ e := by
  have h := P.group_iff.mp hm
  ext f
  change m ∉ P.active (LowerSet.Iic f) ↔ f ∈ skipEvent ⊤ e
  rw [P.active_iff]
  constructor
  · exact fun hn => ⟨LowerSet.mem_top, fun hef => hn ⟨e, hef, h.1⟩⟩
  · rintro hf ⟨g, hg, hm'⟩
    exact hf.2 ((h.2 hm').trans hg)

variable [Finite E]

/-- 初回イベントは動いた全ラベルに対して一意に決まる。 -/
theorem exists_group (hm : m ∈ P.active ⊤) : ∃! e, m ∈ P.group e := by
  obtain ⟨f, _, hf⟩ := P.active_iff.mp hm
  obtain ⟨e, he⟩ := (Set.toFinite (P.men m)).exists_minimal ⟨f, hf⟩
  have hl : IsLeast (P.men m) e := ⟨he.1, fun g hg =>
    ((P.manChain m).total he.1 hg).elim id (he.2 hg)⟩
  exact ⟨e, P.group_iff.mpr hl, fun _ h => (P.group_iff.mp h).unique hl⟩

variable [Finite M]

omit [Finite E] in
/-- 支持は新規ラベルとその直前に動いていたラベルの直和。 -/
theorem support_split (e : E) :
    P.support e = (P.group e).ncard + (P.active (LowerSet.Iio e)).ncard := by
  have hs := P.active_mono (show LowerSet.Iio e ≤ LowerSet.Iic e from
    fun x hx => (show x < e from hx).le)
  rw [support, group, Set.ncard_sdiff hs, Nat.sub_add_cancel (Set.ncard_le_ncard hs)]

omit [Finite E] in
/-- 各イベントには少なくとも二人の動いた男性がいる。 -/
theorem two_active (he : e ∈ I) : 2 ≤ (P.active I).ncard := by
  obtain ⟨x, y, hne, hx, hy⟩ := P.moves e
  exact (Set.one_lt_ncard_iff (Set.toFinite _)).mpr
    ⟨x, y, P.active_iff.mpr ⟨e, he, hx⟩, P.active_iff.mpr ⟨e, he, hy⟩, hne⟩

omit [Finite M] in
/-- 動いた集合で各人の変更回数を抑える。 -/
theorem degree_active [Finite W] (hm : m ∈ P.active I) :
    degree ⊥ I (P.men m) + 1 ≤ (P.active I).ncard := by
  rw [← P.met_card, P.active_card]
  exact Set.ncard_le_ncard (P.met_active hm)

omit [Finite M] in
/-- 二つ以下のラベルしか動いていない切断では二度動いた人はいない。 -/
theorem small_once [Finite W] (hs : (P.active I).ncard ≤ 2) (he : e ∈ I)
    (hme : e ∈ P.men m) (hf : f ∈ I) (hmf : f ∈ P.men m) : e = f := by
  by_contra hn
  have hd := P.degree_active (P.active_iff.mpr ⟨e, he, hme⟩)
  have ht : 1 < degree ⊥ I (P.men m) :=
    (Set.one_lt_ncard_iff (Set.toFinite _)).mpr
      ⟨e, f, ⟨⟨he, by simp⟩, hme⟩, ⟨⟨hf, by simp⟩, hmf⟩, hn⟩
  omega

omit [Finite M] in
/-- 支持の小さい切断に含まれるイベントはすべて最小である。 -/
theorem small_minimal [Finite W] (hs : (P.active I).ncard ≤ 2) (he : e ∈ I) :
    IsMin e := by
  intro f hfe
  by_contra hn
  have hex : {g | f ≤ g ∧ g < e}.Nonempty := ⟨f, le_refl _, lt_of_le_not_ge hfe hn⟩
  obtain ⟨g, hg⟩ := (Set.toFinite _).exists_maximal hex
  have hge : g ⋖ e := ⟨hg.1.2, fun x hx hxe => hx.ne'
    (le_antisymm (hg.2 (show x ∈ {z | f ≤ z ∧ z < e} from ⟨hg.1.1.trans hx.le, hxe⟩) hx.le) hx.le)⟩
  obtain ⟨x, hx, hy⟩ := P.shared _ _ hge
  exact hge.lt.ne (P.small_once hs (I.lower hge.le he) hx he hy)

/-- 支持が2以下のとき、すべての参加者は同一の最初の交換に参加している。 -/
theorem small_group [Finite W] (hs : (P.active I).ncard ≤ 2) (he : e ∈ I) :
    P.active I = P.group e := by
  have sub : P.participants e ⊆ P.active I := fun _ hx => P.active_iff.mpr ⟨e, he, hx⟩
  have eq : P.participants e = P.active I := by
    obtain ⟨x, y, hn, hx, hy⟩ := P.moves e
    exact Set.eq_of_subset_of_ncard_le sub (hs.trans
      ((Set.one_lt_ncard_iff (Set.toFinite _)).mpr ⟨x, y, hx, hy, hn⟩))
  refine Set.Subset.antisymm ?_ (fun _ hx => P.active_mono
    (show LowerSet.Iic e ≤ I from fun _ hi => I.lower hi he) hx.1)
  intro x hx
  have hm : e ∈ P.men x := (show x ∈ P.participants e from eq.symm ▸ hx)
  apply P.group_iff.mpr
  exact ⟨hm, fun f hf => ((P.manChain x).total hm hf).elim id (fun h => P.small_minimal hs he h)⟩

omit [Finite E] in
/-- 支持が3以下で二人以上が初めて動くとき、過去は空である。 -/
theorem first_large (hs : P.support e ≤ 3) (hg : 2 ≤ (P.group e).ncard) : IsMin e := by
  intro f hf
  by_contra hn
  have ha := P.two_active (I := LowerSet.Iio e) (e := f) (lt_of_le_not_ge hf hn)
  have he := P.support_split e
  omega

/-- 直前のイベントが一つしかないことを、初期交換からの親子構造に使う。 -/
theorem only_past [Finite W] (hs : (P.active (LowerSet.Iio e)).ncard ≤ 2) (hf : f < e) :
    ∀ g, g < e ↔ g = f := by
  intro g
  refine ⟨fun hg => ?_, fun h => h.symm ▸ hf⟩
  have eq := (P.small_group hs (e := f) hf).symm.trans (P.small_group hs (e := g) hg)
  obtain ⟨x, _, _, hx, _⟩ := P.moves f
  have hxf : x ∈ P.group f := by
    rw [← P.small_group hs (e := f) hf]
    exact P.active_iff.mpr ⟨f, hf, hx⟩
  exact (P.group_iff.mp (eq ▸ hxf : x ∈ P.group g)).unique (P.group_iff.mp hxf)

/-- 最初の支持が2なら新規ラベルはちょうど二つ。 -/
theorem initial_pair [Finite W] (hs : P.support e = 2) :
    (P.group e).ncard = 2 ∧ IsMin e := by
  have hle : (P.active (LowerSet.Iic e)).ncard ≤ 2 := hs.le
  have he : e ∈ LowerSet.Iic e := le_refl e
  exact ⟨by rw [← P.small_group hle he]; exact hs, P.small_minimal hle he⟩

/-- 新規ラベル一つで支持が三つとなる例外イベント。 -/
def Exceptional (e : E) : Prop := P.support e = 3 ∧ (P.group e).ncard = 1

/-- 例外イベントの厳密な過去は一つの初期交換のみである。 -/
theorem exceptional_past [Finite W] (h : P.Exceptional e) :
    ∃ f, f < e ∧ P.support f = 2 ∧ (∀ g, g < e ↔ g = f) ∧
      P.active (LowerSet.Iio e) = P.group f := by
  have hsize : (P.active (LowerSet.Iio e)).ncard = 2 := by
    have ht := P.support_split e
    rw [h.1, h.2] at ht
    omega
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hsize]; decide)
  obtain ⟨f, hf, _⟩ := P.active_iff.mp hx
  have uniq := P.only_past hsize.le hf
  have eq : LowerSet.Iio e = LowerSet.Iic f := by
    ext g
    exact ⟨fun hge => (uniq g |>.mp hge).le, fun hgf => lt_of_le_of_lt hgf hf⟩
  exact ⟨f, hf, by rw [support, ← eq, hsize], uniq, P.small_group hsize.le hf⟩

omit [Finite E] in
/-- 支持3に新しいラベル二つだけが加わることはない。 -/
theorem no_two_new (hs : P.support e = 3) (hg : (P.group e).ncard = 2) : False := by
  have hmin := P.first_large hs.le hg.ge
  have eq : LowerSet.Iio e = ⊥ := by
    ext f
    exact iff_of_false (fun h => (show f < e from h).not_ge (hmin (le_of_lt h))) (by simp)
  have h := P.support_split e
  have bot : P.active ⊥ = ∅ := by ext x; simp [active]
  rw [eq, bot, Set.ncard_empty, hg, hs] at h
  contradiction

/-- 例外時に両方の古い男性が動くと、いずれかが初期の相手に戻る。 -/
theorem exceptional_old_target [Finite W] (h : P.Exceptional e)
    (hm : e ∈ P.men m) (hold : m ∈ P.active (LowerSet.Iio e)) :
    P.newPartner m e ∈ P.swap.group e := by
  have hact : m ∈ P.active (LowerSet.Iic e) := P.active_iff.mpr ⟨e, le_refl e, hm⟩
  refine ⟨(P.active_partner _ _).mpr hact, ?_⟩
  intro hw
  have hs : (P.active (LowerSet.Iio e)).ncard = 2 := by
    have ht := P.support_split e
    rw [h.1, h.2] at ht
    omega
  have sub := P.met_active hold
  have hc : 2 ≤ (P.met (LowerSet.Iio e) m).ncard := by
    rw [P.met_card]
    obtain ⟨f, hf, hm'⟩ := P.active_iff.mp hold
    have hp : 0 < degree ⊥ (LowerSet.Iio e) (P.men m) :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨f, ⟨hf, by simp⟩, hm'⟩
    omega
  have eq := Set.eq_of_subset_of_ncard_le sub (by rw [← P.active_card, hs]; exact hc)
  exact P.new_not_met hm (eq.symm ▸ hw)

omit [Finite M] [Finite E] in
/-- 男女の支持は同じラベルを数える。 -/
theorem support_swap (e : E) : P.swap.support e = P.support e := (P.active_card _).symm

omit [Finite M] [Finite E] in
/-- 新規ラベル数も男女で等しい。 -/
theorem group_card_swap (e : E) : (P.swap.group e).ncard = (P.group e).ncard := by
  have eq : P.atCut ⊥ '' P.group e = P.swap.group e := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (P.group_initial e x).mpr hx
    · intro h
      refine ⟨(P.atCut ⊥).symm w, (P.group_initial _ _).mp ?_, (P.atCut ⊥).apply_symm_apply w⟩
      rwa [Equiv.apply_symm_apply]
  rw [← eq, (P.atCut ⊥).injective.injOn.ncard_image]

omit [Finite M] [Finite E] in
/-- 例外交換の判定は男女で変わらない。 -/
theorem exceptional_swap (e : E) : P.swap.Exceptional e ↔ P.Exceptional e := by
  rw [Exceptional, Exceptional, P.group_card_swap, P.support_swap]

/-- 例外交換で動く古い参加者はただ一人。 -/
theorem unique_parent [Finite W] (h : P.Exceptional e) :
    ∃! x, e ∈ P.men x ∧ x ∈ P.active (LowerSet.Iio e) := by
  have unique (x y : M) (hx : e ∈ P.men x) (hy : e ∈ P.men y)
      (hxo : x ∈ P.active (LowerSet.Iio e)) (hyo : y ∈ P.active (LowerSet.Iio e)) :
      x = y := by
    apply (P.atCut (LowerSet.Iic e)).injective
    exact (Set.ncard_eq_one.mp (by rw [P.group_card_swap]; exact h.2) |>.elim
      fun z hz => by
        have hx' := P.exceptional_old_target h hx hxo
        have hy' := P.exceptional_old_target h hy hyo
        rw [hz, Set.mem_singleton_iff] at hx' hy'
        exact hx'.trans hy'.symm)
  obtain ⟨x, y, hne, hx, hy⟩ := P.moves e
  by_cases hxo : x ∈ P.active (LowerSet.Iio e)
  · exact ⟨x, ⟨hx, hxo⟩, fun z hz => unique z x hz.1 hx hz.2 hxo⟩
  have hyo : y ∈ P.active (LowerSet.Iio e) := by
    by_contra hn
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp h.2
    have groupOf (t : M) (ht : e ∈ P.men t) (ho : t ∉ P.active (LowerSet.Iio e)) : t = z :=
      Set.mem_singleton_iff.mp (hz ▸ (show t ∈ P.group e from
        ⟨P.active_iff.mpr ⟨e, le_refl e, ht⟩, ho⟩))
    exact hne ((groupOf x hx hxo).trans (groupOf y hy hn).symm)
  exact ⟨y, ⟨hy, hyo⟩, fun z hz => unique z y hz.1 hy hz.2 hyo⟩

end StableMatchingBound2614.History
