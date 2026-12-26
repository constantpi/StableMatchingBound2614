import StableMatchingBound2614.Support

namespace StableMatchingBound2614

variable {E M W : Type} [PartialOrder E] [Finite E] (P : History M W E)
  {m : M} {w : W} {e f : E} {I : LowerSet E}

/-- 現在までの変更回数。 -/
theorem degree_through {l : Line E} (he : e ∈ l) :
    degree ⊥ (LowerSet.Iic e) l = posBefore l e + 1 := by
  have eq : ((LowerSet.Iic e : LowerSet E) : Set E) ∩ l =
      insert e (((LowerSet.Iio e : LowerSet E) : Set E) ∩ l) := by
    ext x
    change x ≤ e ∧ x ∈ l ↔ x = e ∨ x < e ∧ x ∈ l
    rw [le_iff_eq_or_lt]
    by_cases hx : x = e
    · subst x
      simp [he]
    · simp [hx]
  simp only [degree, posBefore, remaining, LowerSet.coe_bot, Set.sdiff_empty]
  rw [eq, Set.ncard_insert_of_notMem]
  exact fun h => (lt_irrefl e) h.1

namespace History

/-- 新たに得た相手。 -/
def newPartner (m : M) (e : E) := P.atCut (LowerSet.Iic e) m

/-- 現在の相手のラベルが支持に現れる前の最後の個人位置。 -/
noncomputable def delayStart (m : M) (e : E) :=
  degree ⊥ (P.swap.avoid (P.newPartner m e)) (P.men m)

/-- 支持にラベルがあることは、そのラベルの回避切断を過ぎたことと同値。 -/
theorem in_support {l : Line E} (hc : IsChain (· ≤ ·) l) (he : e ∈ l) (w : W) :
    w ∈ P.swap.active (LowerSet.Iic e) ↔
      degree ⊥ (P.swap.avoid w) l ≤ posBefore l e := by
  constructor
  · intro hw
    suffices (P.swap.avoid w : Set E) ∩ l ⊆ (LowerSet.Iio e : Set E) ∩ l by
      simp only [posBefore, degree, remaining, LowerSet.coe_bot, Set.sdiff_empty]
      exact Set.ncard_le_ncard this
    rintro f ⟨hf, hfl⟩
    have hn : ¬e ≤ f := fun h => (show e ∉ P.swap.avoid w from fun k => k hw)
      ((P.swap.avoid w).lower h hf)
    exact ⟨lt_of_le_not_ge ((hc.total hfl he).resolve_right hn) hn, hfl⟩
  · intro hle
    by_contra hw
    exact (posBefore_lt_degree he (show e ∈ P.swap.avoid w from hw)).not_ge hle

omit [Finite E] in
/-- 新しい相手は変更前には一度も訪れていない。 -/
theorem new_not_met (he : e ∈ P.men m) : P.newPartner m e ∉ P.met (LowerSet.Iio e) m := by
  rintro ⟨J, hj, eq⟩
  have hn := (P.same_prefix m (A := J) (B := LowerSet.Iic e) eq e he).mpr (le_refl e)
  exact (lt_irrefl e) (hj hn)

/-- 変更直後までに会った人数から、支持の最小サイズを得る。 -/
theorem support_min [Finite W] (he : e ∈ P.men m) :
    posBefore (P.men m) e + 2 ≤ (P.swap.active (LowerSet.Iic e)).ncard := by
  have hm : m ∈ P.active (LowerSet.Iic e) :=
    Ne.symm ((P.change _ _ bot_le m).mpr ⟨e, ⟨le_refl e, by simp⟩, he⟩)
  have h := Set.ncard_le_ncard (P.met_active hm)
  rw [P.met_card, degree_through he] at h
  exact h

/-- 初出位置の一つ前は出会いの一つ前以下である。 -/
theorem delayStart_le (he : e ∈ P.men m) : P.delayStart m e ≤ posBefore (P.men m) e := by
  apply (P.in_support (P.manChain m) he _).mp
  apply (P.active_partner _ m).mpr
  exact Ne.symm ((P.change _ _ bot_le m).mpr ⟨e, ⟨le_refl e, by simp⟩, he⟩)

omit [Finite E] in
/-- 各イベントで得た相手は列に沿って相異なる。 -/
theorem new_inj (m : M) : Set.InjOn (P.newPartner m) (P.men m) := by
  intro e he f hf h
  have eq := P.same_prefix (A := LowerSet.Iic e) (B := LowerSet.Iic f) m h
  exact le_antisymm ((eq e he).mp (le_refl e)) ((eq f hf).mpr (le_refl f))

/-- ある位置で遅延費用を蓄える、後続の出会いの集合。 -/
noncomputable def waiting (m : M) (e : E) : Finset E :=
  (prefixEvents ⊤ (P.men m)).filter fun f =>
    P.delayStart m f ≤ posBefore (P.men m) e ∧
      posBefore (P.men m) e < posBefore (P.men m) f

/-- 既知の相手と未遭遇の支払先は同じ支持集合の互いに素な部分である。 -/
theorem waiting_card [Finite W] (he : e ∈ P.men m) :
    posBefore (P.men m) e + 2 + (P.waiting m e).card ≤
      (P.swap.active (LowerSet.Iic e)).ncard := by
  let I := LowerSet.Iic e
  have hm : m ∈ P.active I := Ne.symm
    ((P.change ⊥ I bot_le m).mpr ⟨e, ⟨le_refl e, by simp⟩, he⟩)
  have spec (f : E) (hf : f ∈ P.waiting m e) :
      f ∈ P.men m ∧ P.newPartner m f ∈ P.swap.active I ∧ e < f := by
    obtain ⟨hl, hd, hp⟩ := Finset.mem_filter.mp hf
    have hf' : f ∈ P.men m := ((Set.Finite.mem_toFinset _).mp hl).2
    refine ⟨hf', (P.in_support (P.manChain m) he _).mpr hd, ?_⟩
    by_contra! hn
    have hne : e ≠ f := fun h => hp.ne (congrArg (posBefore (P.men m)) h)
    have hfe := ((P.manChain m).total hf' he).resolve_right
      (fun h => hn (lt_of_le_of_ne h hne))
    exact (posBefore_lt hf' (lt_of_le_of_ne hfe hne.symm)).not_ge hp.le
  have hs : (P.waiting m e : Set E) ⊆ P.men m := fun f hf => (spec f hf).1
  have hd : Disjoint (P.met I m) (P.newPartner m '' (P.waiting m e : Set E)) := by
    apply Set.disjoint_left.mpr
    rintro _ hy ⟨f, hf, rfl⟩
    have hh := spec f hf
    exact P.new_not_met hh.1 (P.met_mono m
      (show I ≤ LowerSet.Iio f from fun g hg => lt_of_le_of_lt hg hh.2.2) hy)
  have hsub : P.met I m ∪ P.newPartner m '' (P.waiting m e : Set E) ⊆ P.swap.active I :=
    Set.union_subset (P.met_active hm) (by
      rintro _ ⟨f, hf, rfl⟩
      exact (spec f hf).2.1)
  have hc := Set.ncard_le_ncard hsub
  rw [Set.ncard_union_eq hd, ((P.new_inj m).mono hs).ncard_image,
    Set.ncard_coe_finset, P.met_card, degree_through he] at hc
  exact hc

/-- 遅延区間の累積和を各位置での未遭遇相手への支払いに展開する。 -/
theorem delay_expand (g : ℕ → ℝ) (m : M) :
    (∑ f ∈ prefixEvents ⊤ (P.men m),
      (weightSum g (posBefore (P.men m) f) - weightSum g (P.delayStart m f))) =
      ∑ e ∈ prefixEvents ⊤ (P.men m),
        ((P.waiting m e).card : ℝ) * g (posBefore (P.men m) e + 1) := by
  classical
  let L := P.men m
  let U := prefixEvents ⊤ L
  have filt (I : LowerSet E) :
      weightSum g (degree ⊥ I L) = ∑ e ∈ U,
        if e ∈ I then g (posBefore L e + 1) else 0 := by
    have eq : prefixEvents I L = U.filter (fun e => e ∈ I) := by
      ext e
      simp [U, prefixEvents, and_comm]
    rw [sum_positions g I (P.manChain m), eq, Finset.sum_filter]
  have expand (f : E) (hf : f ∈ U) :
      weightSum g (posBefore L f) - weightSum g (P.delayStart m f) =
        ∑ e ∈ U, if P.delayStart m f ≤ posBefore L e ∧ posBefore L e < posBefore L f
          then g (posBefore L e + 1) else 0 := by
    have hm : f ∈ L := ((Set.Finite.mem_toFinset _).mp hf).2
    rw [posBefore, delayStart, filt, filt, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e he
    have hem : e ∈ L := ((Set.Finite.mem_toFinset _).mp he).2
    have pre (I : LowerSet E) : e ∈ I ↔ posBefore L e < degree ⊥ I L := by
      refine ⟨fun h => posBefore_lt_degree hem h, ?_⟩
      intro h
      by_contra hn
      have sub : (I : Set E) ∩ L ⊆ (LowerSet.Iio e : Set E) ∩ L := by
        rintro t ⟨ht, htl⟩
        have hn' : ¬e ≤ t := fun hle => hn (I.lower hle ht)
        exact ⟨lt_of_le_not_ge (((P.manChain m).total htl hem).resolve_right hn') hn', htl⟩
      apply h.not_ge
      simp only [degree, posBefore, remaining, LowerSet.coe_bot, Set.sdiff_empty]
      exact Set.ncard_le_ncard sub
    rw [pre, pre]
    have hs : degree ⊥ (P.swap.avoid (P.newPartner m f)) L ≤ degree ⊥ (LowerSet.Iio f) L :=
      P.delayStart_le hm
    change degree ⊥ (P.swap.avoid (P.newPartner m f)) (P.men m) ≤ _ at hs
    unfold L at hs ⊢
    split_ifs <;> first | omega | simp
  change (∑ f ∈ U, (weightSum g (posBefore L f) - weightSum g (P.delayStart m f))) = _
  rw [Finset.sum_congr rfl expand, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- 第1・第2変更での留保額。 -/
noncomputable def reserve (h : ℕ → ℝ) (i s : ℕ) : ℝ :=
  if i = 1 then h 1 * (min (s - 2) 2 : ℕ)
  else if i = 2 then h 2 * (min (s - 3) 1 : ℕ)
  else 0

/-- 支持の余裕と遭遇までの遅延から得る額。u は初出直前の位置。 -/
noncomputable def payment (h g : ℕ → ℝ) (i s u : ℕ) : ℝ :=
  (h i - g i) * (s - max 4 (i + 1) : ℕ) + weightSum g (i - 1) - weightSum g u

/-- 位置ごとの余裕を留保額・即時支払い・将来の支払いに配分する。 -/
theorem reserve_split {h g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i ∧ g i ≤ h i)
    (g1 : g 1 = 0) (g2 : g 2 = 0) {i s k : ℕ} (hi : 0 < i) (hk : i + 1 + k ≤ s) :
    ((i + 1 : ℕ) : ℝ) * h i + reserve h i s +
      (h i - g i) * (s - max 4 (i + 1) : ℕ) + k * g i ≤ (s : ℝ) * h i := by
  have eq : i + 1 + (s - (i + 1)) = s := by omega
  have split : (s : ℝ) * h i = ((i + 1 : ℕ) : ℝ) * h i + ((s - (i + 1) : ℕ) : ℝ) * h i := by
    rw [← add_mul, ← Nat.cast_add, eq]
  rw [split]
  by_cases hi1 : i = 1
  · subst i
    have hs : min (s - 2) 2 + (s - 4) = s - 2 := by omega
    simp only [reserve, if_pos, g1, sub_zero, mul_zero, add_zero]
    rw [show max 4 (1 + 1 : ℕ) = 4 by decide, add_assoc, ← mul_add, ← Nat.cast_add, hs, mul_comm (h 1)]
  by_cases hi2 : i = 2
  · subst i
    have hs : min (s - 3) 1 + (s - 4) = s - 3 := by omega
    simp only [reserve, if_neg (show 2 ≠ 1 by decide), if_pos, g2, sub_zero, mul_zero, add_zero]
    rw [show max 4 (2 + 1 : ℕ) = 4 by decide, add_assoc, ← mul_add, ← Nat.cast_add, hs, mul_comm (h 2)]
  · have hmax : max 4 (i + 1) = i + 1 := by omega
    rw [reserve, if_neg hi1, if_neg hi2, add_zero, hmax]
    have hk' : (k : ℝ) ≤ ((s - (i + 1) : ℕ) : ℝ) := by exact_mod_cast (show k ≤ s - (i + 1) by omega)
    have hmul := mul_le_mul_of_nonneg_right hk' (hg i).1
    linarith only [hmul]

/-- 一人の列全体での基礎額、留保額、支払いの合計。 -/
noncomputable def paid (h g : ℕ → ℝ) (m : M) : ℝ :=
  ∑ e ∈ prefixEvents ⊤ (P.men m),
    let i := posBefore (P.men m) e + 1
    let s := (P.swap.active (LowerSet.Iic e)).ncard
    ((i + 1 : ℕ) : ℝ) * h i + reserve h i s + payment h g i s (P.delayStart m e)

/-- Lemma 3.2。会うまでの遅延に充てた重みを含めて列全体で支払える。 -/
theorem delay [Finite W] {h g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i ∧ g i ≤ h i)
    (g1 : g 1 = 0) (g2 : g 2 = 0) (m : M) :
    P.paid h g m ≤ P.swap.supportSum h (P.men m) := by
  unfold paid payment supportSum
  simp only [Nat.add_sub_cancel, add_sub_assoc, ← add_assoc]
  have hx := P.delay_expand g m
  rw [Finset.sum_add_distrib, hx, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  have hm : e ∈ P.men m := ((Set.Finite.mem_toFinset _).mp he).2
  exact reserve_split hg g1 g2 (Nat.succ_pos _) (P.waiting_card hm)

omit [Finite E] in
/-- 回避切断では本人は未変更である。 -/
theorem avoid_fixed (x : M) : P.atCut (P.avoid x) x = P.atCut ⊥ x := by
  by_contra hn
  obtain ⟨f, hf, hm⟩ := (P.change _ _ bot_le x).mp (Ne.symm hn)
  exact hf.1 (Ne.symm ((P.change _ _ bot_le x).mpr ⟨f, ⟨le_refl f, by simp⟩, hm⟩))

omit [Finite E] in
/-- ラベル初出前の位置は出会いの過去と交差しても変わらない。 -/
theorem delayStart_eq (he : e ∈ P.men m) :
    P.delayStart m e =
      degree ⊥ (P.swap.avoid (P.newPartner m e) ⊓ LowerSet.Iic e) (P.men m) := by
  let J := P.swap.avoid (P.newPartner m e)
  have hn : e ∉ J := by
    intro h
    exact h ((P.active_partner _ m).mpr
      (Ne.symm ((P.change _ _ bot_le m).mpr ⟨e, ⟨le_refl e, by simp⟩, he⟩)))
  have eq : (J : Set E) ∩ P.men m = ((J ⊓ LowerSet.Iic e : LowerSet E) : Set E) ∩ P.men m := by
    ext f
    refine ⟨fun h => ⟨⟨h.1, ((P.manChain m).total h.2 he).resolve_right
      (fun hle => hn (J.lower hle h.1))⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  unfold delayStart degree
  simp only [remaining, LowerSet.coe_bot, Set.sdiff_empty]
  exact congrArg Set.ncard eq

omit [Finite E] in
/-- 男女の動いたラベル数は等しい。 -/
theorem active_card (I : LowerSet E) :
    (P.active I).ncard = (P.swap.active I).ncard := by
  have eq : P.atCut I '' P.active I = P.swap.active I := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (P.active_partner I x).mpr hx
    · intro h
      refine ⟨(P.atCut I).symm w, (P.active_partner I _).mp ?_, (P.atCut I).apply_symm_apply _⟩
      rw [Equiv.apply_symm_apply]
      exact h
  exact ((P.atCut I).injective.injOn.ncard_image).symm.trans (congrArg Set.ncard eq)

/-- Lemma 3.1。実際に成立した新しいペアでの両側の初出位置の和。 -/
theorem meeting_indices [Finite W] (he : e ∈ P.men m) :
    P.delayStart m e + 1 + (P.swap.delayStart (P.newPartner m e) e + 1) ≤
      (P.swap.active (LowerSet.Iic e)).ncard := by
  let I := LowerSet.Iic e
  let w := P.newPartner m e
  have hw : e ∈ P.swap.men w := P.new_woman he
  have eq : P.swap.newPartner w e = m := (P.atCut I).symm_apply_apply m
  have hm : m ∈ P.active I :=
    Ne.symm ((P.change _ _ bot_le m).mpr ⟨e, ⟨le_refl e, by simp⟩, he⟩)
  have hw' : w ∈ P.swap.active I := (P.active_partner I m).mpr hm
  rw [P.delayStart_eq he, P.swap.delayStart_eq hw, eq]
  apply P.meeting_time inf_le_right inf_le_right hm hw'
  · exact (P.swap.untouched (A := P.swap.avoid w) (P.swap.avoid_fixed w)
      ⟨_, inf_le_left, rfl⟩).symm.trans (P.swap.avoid_fixed w)
  · exact (P.untouched (A := P.avoid m) (P.avoid_fixed m)
      ⟨_, inf_le_left, rfl⟩).symm.trans (P.avoid_fixed m)
  · exact Ne.symm hm

end History
end StableMatchingBound2614
