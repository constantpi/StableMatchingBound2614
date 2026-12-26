import StableMatchingBound2614.Potential

namespace StableMatchingBound2614

variable {E M W : Type} [PartialOrder E] {A B : LowerSet E}

/-- 区間の切断に除去済みの過去を復元する。 -/
def liftCut (A B : LowerSet E) (I : LowerSet (remaining A B)) : LowerSet E :=
  ⟨{e | e ∈ A ∨ ∃ he : e ∈ remaining A B, (⟨e, he⟩ : remaining A B) ∈ I}, by
    rintro e f h (ha | ⟨he, hi⟩)
    · exact .inl (A.lower h ha)
    by_cases hf : f ∈ A
    · exact .inl hf
    exact .inr ⟨⟨B.lower h he.1, hf⟩, I.lower (show (⟨f, ⟨B.lower h he.1, hf⟩⟩ : remaining A B)
      ≤ ⟨e, he⟩ from h) hi⟩⟩

/-- 残ったイベントの所属は復元操作で変わらない。 -/
theorem mem_liftCut (I : LowerSet (remaining A B)) (e : remaining A B) :
    e.val ∈ liftCut A B I ↔ e ∈ I := by
  exact ⟨fun h => h.elim (fun ha => (e.property.2 ha).elim) (fun h' => h'.choose_spec),
    fun h => .inr ⟨e.property, h⟩⟩

/-- 復元は切断順序を保つ。 -/
theorem liftCut_mono : Monotone (liftCut A B) := by
  rintro I J h e (ha | ⟨he, hi⟩)
  · exact .inl ha
  · exact .inr ⟨he, h hi⟩

/-- 区間の個人列は元の個人列の制限。 -/
def trim (A B : LowerSet E) (l : Line E) : Line (remaining A B) :=
  {e | e.val ∈ l}

/-- 実行した列の差は、復元してから差を取ったものに一致する。 -/
theorem lift_remaining {I J : LowerSet (remaining A B)} (l : Line E) :
    (∃ e ∈ remaining (liftCut A B I) (liftCut A B J), e ∈ l) ↔
      ∃ e ∈ remaining I J, e ∈ trim A B l := by
  constructor
  · rintro ⟨e, ⟨ha | ⟨he, hj⟩, hn⟩, hm⟩
    · exact (hn (.inl ha)).elim
    · exact ⟨⟨e, he⟩, ⟨hj, fun hi => hn (.inr ⟨he, hi⟩)⟩, hm⟩
  · rintro ⟨e, ⟨hj, hn⟩, hm⟩
    exact ⟨e.val, ⟨(mem_liftCut J e).mpr hj, mt (mem_liftCut I e).mp hn⟩, hm⟩

/-- 履歴の区間を独立な履歴として扱う。 -/
def History.interval (P : History M W E) (A B : LowerSet E) :
    History M W (remaining A B) where
  men m := trim A B (P.men m)
  women w := trim A B (P.women w)
  atCut I := P.atCut (liftCut A B I)
  manChain m := fun _ he _ hf _ => (P.manChain m).total he hf
  womanChain w := fun _ he _ hf _ => (P.womanChain w).total he hf
  moves e := P.moves e.val
  shared e f h := by
    apply P.shared e.val f.val
    refine ⟨h.lt, ?_⟩
    intro g heg hgf
    have hg : g ∈ remaining A B :=
      ⟨B.lower hgf.le f.property.1, fun ha => e.property.2 (A.lower heg.le ha)⟩
    exact h.2 (show e < ⟨g, hg⟩ from heg) hgf
  change I J h m := (P.change _ _ (liftCut_mono h) m).trans (lift_remaining _)
  changeInv I J h w := (P.changeInv _ _ (liftCut_mono h) w).trans (lift_remaining _)

/-- 逆順の切断は元の履歴では補集合に対応する。 -/
def flipCut (I : LowerSet Eᵒᵈ) : LowerSet E :=
  ⟨{e | OrderDual.toDual e ∉ I}, fun _ _ h hn hx => hn (I.lower h hx)⟩

/-- 終端のペアから交換を逆にたどる履歴。 -/
def History.reverse (P : History M W E) : History M W Eᵒᵈ where
  men m := OrderDual.ofDual ⁻¹' P.men m
  women w := OrderDual.ofDual ⁻¹' P.women w
  atCut I := P.atCut (flipCut I)
  manChain m := fun _ he _ hf _ => (P.manChain m).total hf he
  womanChain w := fun _ he _ hf _ => (P.womanChain w).total hf he
  moves e := P.moves (OrderDual.ofDual e)
  shared e f h := by
    obtain ⟨m, hf, he⟩ := P.shared (OrderDual.ofDual f) (OrderDual.ofDual e)
      ⟨h.lt, fun g hfg hge => h.2 (show e < OrderDual.toDual g from hge) hfg⟩
    exact ⟨m, he, hf⟩
  change I J h m := by
    rw [ne_comm, P.change _ _ (show flipCut J ≤ flipCut I from fun _ hn hx => hn (h hx))]
    constructor
    · rintro ⟨e, ⟨hn, hy⟩, hm⟩
      exact ⟨OrderDual.toDual e, ⟨not_not.mp hy, hn⟩, hm⟩
    · rintro ⟨e, ⟨hy, hn⟩, hm⟩
      exact ⟨OrderDual.ofDual e, ⟨hn, not_not.mpr hy⟩, hm⟩
  changeInv I J h w := by
    rw [ne_comm, P.changeInv _ _ (show flipCut J ≤ flipCut I from fun _ hn hx => hn (h hx))]
    constructor
    · rintro ⟨e, ⟨hn, hy⟩, hw⟩
      exact ⟨OrderDual.toDual e, ⟨not_not.mp hy, hn⟩, hw⟩
    · rintro ⟨e, ⟨hy, hn⟩, hw⟩
      exact ⟨OrderDual.ofDual e, ⟨hn, not_not.mpr hy⟩, hw⟩

/-- 区間の空切断は元の左端に戻る。 -/
theorem lift_bot (A B : LowerSet E) : liftCut A B ⊥ = A := by
  ext e
  change e ∈ A ∨ (∃ he : e ∈ remaining A B, (⟨e, he⟩ : remaining A B) ∈
    (⊥ : LowerSet (remaining A B))) ↔ _
  simp

/-- 区間の全切断は元の右端に戻る。 -/
theorem lift_top (hab : A ≤ B) : liftCut A B ⊤ = B := by
  ext e
  refine ⟨fun h => h.elim (fun ha => hab ha) (fun h' => h'.choose.1), fun he => ?_⟩
  by_cases ha : e ∈ A
  · exact .inl ha
  · exact .inr ⟨⟨he, ha⟩, LowerSet.mem_top⟩

/-- 区間の過去を除く操作と切断の復元は可換。 -/
theorem lift_take (e : remaining A B) :
    liftCut A B (takeEvent ⊥ e) = takeEvent A e.val := by
  ext f
  constructor
  · rintro (h | ⟨hf, h⟩)
    · exact .inl h
    · exact h.elim (fun hn => (LowerSet.notMem_bot hn).elim) (fun hle => .inr hle)
  · rintro (h | h)
    · exact .inl h
    · by_cases ha : f ∈ A
      · exact .inl ha
      · exact .inr ⟨⟨B.lower h e.property.1, ha⟩, .inr h⟩

/-- 区間の未来を除く操作と切断の復元は可換。 -/
theorem lift_skip (e : remaining A B) (hab : A ≤ B) :
    liftCut A B (skipEvent ⊤ e) = skipEvent B e.val := by
  ext f
  constructor
  · rintro (h | ⟨hf, h⟩)
    · exact ⟨hab h, fun hle => e.property.2 (A.lower hle h)⟩
    · exact ⟨hf.1, h.2⟩
  · intro h
    by_cases ha : f ∈ A
    · exact .inl ha
    · exact .inr ⟨⟨h.1, ha⟩, ⟨LowerSet.mem_top, h.2⟩⟩



/-- 区間内の任意の切断に対する次数は元の対応区間の次数に等しい。 -/
theorem degree_trim (I J : LowerSet (remaining A B)) (l : Line E) :
    degree I J (trim A B l) = degree (liftCut A B I) (liftCut A B J) l := by
  let S := remaining I J ∩ trim A B l
  have eq : Subtype.val '' S = remaining (liftCut A B I) (liftCut A B J) ∩ l := by
    ext e
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨⟨(mem_liftCut J f).mpr hf.1.1, mt (mem_liftCut I f).mp hf.1.2⟩, hf.2⟩
    · rintro ⟨⟨ha | ⟨he, hj⟩, hn⟩, hm⟩
      · exact (hn (.inl ha)).elim
      · exact ⟨⟨e, he⟩, ⟨⟨hj, fun hi => hn (.inr ⟨he, hi⟩)⟩, hm⟩, rfl⟩
  exact (Subtype.val_injective.injOn.ncard_image (s := S)).symm.trans (congrArg Set.ncard eq)

/-- 順序を双対にした区間では両端が逆になる。 -/
theorem degree_reverse (I J : LowerSet Eᵒᵈ) (l : Line E) :
    degree I J (OrderDual.ofDual ⁻¹' l) = degree (flipCut J) (flipCut I) l := by
  have eq : OrderDual.ofDual '' (remaining I J ∩ (OrderDual.ofDual ⁻¹' l)) =
      remaining (flipCut J) (flipCut I) ∩ l := by
    ext e
    constructor
    · rintro ⟨f, ⟨⟨hf, hn⟩, hm⟩, rfl⟩
      exact ⟨⟨hn, not_not.mpr hf⟩, hm⟩
    · rintro ⟨⟨hn, hf⟩, hm⟩
      exact ⟨OrderDual.toDual e, ⟨⟨not_not.mp hf, hn⟩, hm⟩, rfl⟩
  unfold degree
  rw [← eq, OrderDual.ofDual.injective.injOn.ncard_image]

namespace History

variable [Fintype M] [Fintype W] (P : History M W E) (h : ℕ → ℝ)

/-- 区間のポテンシャルの計算を、元の履歴へ移す。 -/
theorem potential_interval (I J : LowerSet (remaining A B)) :
    (P.interval A B).potential h I J = P.potential h (liftCut A B I) (liftCut A B J) := by
  change ((∑ m, weightSum h (degree I J (trim A B (P.men m)))) +
    ∑ w, weightSum h (degree I J (trim A B (P.women w)))) / 2 = _
  simp only [degree_trim, potential]

/-- 双対履歴のポテンシャルの向きの変換。 -/
theorem potential_reverse (I J : LowerSet Eᵒᵈ) :
    P.reverse.potential h I J = P.potential h (flipCut J) (flipCut I) := by
  change ((∑ m, weightSum h (degree I J (OrderDual.ofDual ⁻¹' P.men m))) +
    ∑ w, weightSum h (degree I J (OrderDual.ofDual ⁻¹' P.women w))) / 2 = _
  simp only [degree_reverse, potential]

/-- 全履歴上での分岐の存在。 -/
def HasBranch : Prop :=
  ∃ e : E, branchCost (P.pastLoss h ⊥ ⊤ e) ≤ P.futureLoss h ⊥ ⊤ e

/-- 順方向か逆方向のどちらかに分岐を構成するという組合せ論的な目標。 -/
def BranchCriterion (h : ℕ → ℝ) : Prop :=
  ∀ {X Y T : Type} [PartialOrder T] [Finite T] [Fintype X] [Fintype Y] [Nonempty T]
    (Q : History X Y T), Q.HasBranch h ∨ Q.reverse.HasBranch h

variable [Finite E]

/-- 空でない履歴での二方向の分岐から、任意の区間での上界を導く。 -/
theorem log_bound (hp : ∀ i, 0 < i → 0 < h i) (hc : BranchCriterion h)
    (hab : A ≤ B) : Real.log (idealCount A B) ≤ P.potential h A B := by
  apply P.log_idealCount_le hp _ hab
  intro I J hij
  have hn : Nonempty (remaining I J) := by
    by_contra hem
    exact hij.not_ge (show J ≤ I from fun e he => by
      by_contra hne
      exact hem ⟨⟨e, he, hne⟩⟩)
  let Q := P.interval I J
  rcases hc Q with ⟨e, he⟩ | ⟨f, hf⟩
  · refine ⟨e.val, e.property, Or.inl ?_⟩
    simp only [pastLoss, futureLoss, Q, potential_interval, lift_bot, lift_top hij.le,
      lift_take, lift_skip _ hij.le] at he
    exact he
  · let e := OrderDual.ofDual f
    refine ⟨e.val, e.property, Or.inr ?_⟩
    have eq₀ : flipCut (⊥ : LowerSet (remaining I J)ᵒᵈ) = ⊤ := by ext; simp [flipCut]
    have eq₁ : flipCut (⊤ : LowerSet (remaining I J)ᵒᵈ) = ⊥ := by ext; simp [flipCut]
    have eq₂ : flipCut (takeEvent ⊥ f) = skipEvent ⊤ e := by
      ext x
      change OrderDual.toDual x ∉ takeEvent ⊥ f ↔ _
      simp [takeEvent, skipEvent, e]
    have eq₃ : flipCut (skipEvent ⊤ f) = takeEvent ⊥ e := by
      ext x
      change OrderDual.toDual x ∉ skipEvent ⊤ f ↔ _
      simp [takeEvent, skipEvent, e]
    simp only [pastLoss, futureLoss, potential_reverse, eq₀, eq₁, eq₂, eq₃,
      Q, potential_interval, lift_bot, lift_top hij.le, lift_take, lift_skip _ hij.le] at hf
    exact hf

end History
end StableMatchingBound2614
