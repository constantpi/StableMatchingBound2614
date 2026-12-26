import StableMatchingBound2614.ReverseCredit

namespace StableMatchingBound2614.History

variable {E M W : Type} [PartialOrder E] [Finite E] (P : History M W E)

/-- 一人の全変更の H 項。 -/
noncomputable def baseTotal (h b : ℕ → ℝ) (d : ℕ) : ℝ :=
  weightSum (fun i => (i + 1 : ℝ) * h i + b i) d

/-- 一人の順方向で使う E 項。 -/
noncomputable def reserves (h : ℕ → ℝ) (m : M) : ℝ :=
  ∑ e ∈ prefixEvents ⊤ (P.men m), reserve h (posBefore (P.men m) e + 1) (P.support e)

/-- 一人の R 項の総額。逆方向で子として使う。 -/
noncomputable def credits (R : ℕ → ℕ → ℝ) (m : M) : ℝ :=
  ∑ e ∈ prefixEvents ⊤ (P.men m), R (posBefore (P.men m) e + 1) (P.support e)

/-- 変更の全回数。 -/
noncomputable def changes (m : M) : ℕ := degree ⊥ ⊤ (P.men m)

/-- 方向ごとに利用する一人当たりの総額。 -/
noncomputable def account (h b : ℕ → ℝ) (R : ℕ → ℕ → ℝ) (m : M) : ℝ :=
  baseTotal h b (P.changes m) + P.reserves h m + P.reverse.credits R m



/-- 支持から得た資金を基礎額・留保額・逆向け資金へ分ける。 -/
theorem fund_eq (h b : ℕ → ℝ) (R : ℕ → ℕ → ℝ) (m : M) :
    P.fund h b R m = baseTotal h b (P.changes m) + P.reserves h m + P.credits R m := by
  rw [baseTotal, changes, sum_positions _ _ (P.manChain m)]
  unfold fund reserves credits
  simp only [Finset.sum_add_distrib, Nat.cast_add, Nat.cast_one, support, P.active_card, add_assoc]

omit [Finite E] in
/-- 双対の双対の支持は元の支持に等しい。 -/
theorem reverse_reverse_support (e : E) :
    P.reverse.reverse.support (OrderDual.toDual (OrderDual.toDual e)) = P.support e := by
  have eq (I : LowerSet E) :
      flipCut (flipCut (E := Eᵒᵈ) (show LowerSet Eᵒᵈᵒᵈ from I)) = I := by
    ext x
    exact not_not
  unfold support active
  change {m | P.atCut (flipCut (flipCut (E := Eᵒᵈ)
    (LowerSet.Iic (OrderDual.toDual (OrderDual.toDual e))))) m ≠
    P.atCut (flipCut (flipCut (E := Eᵒᵈ) ⊥)) m}.ncard = _
  exact congrArg₂ (fun A B : LowerSet E => {x | P.atCut A x ≠ P.atCut B x}.ncard)
    (eq (LowerSet.Iic e)) (eq ⊥)

/-- 逆向きに2回たどれば利用できる支払い位置は元通りになる。 -/
theorem credit_involutive (R : ℕ → ℕ → ℝ) (m : M) :
    P.reverse.reverse.credits R m = P.credits R m := by
  unfold credits
  apply Finset.sum_congr (show prefixEvents ⊤ (P.reverse.reverse.men m) =
      prefixEvents ⊤ (P.men m) from rfl)
  intro e _
  exact congrArg (R _) (P.reverse_reverse_support e)

/-- 方向を交換しても二方向分の資金の総額は保存される。 -/
theorem account_add (h b : ℕ → ℝ) (R : ℕ → ℕ → ℝ) (m : M) :
    P.account h b R m + P.reverse.account h b R m =
      P.fund h b R m + P.reverse.fund h b R m := by
  rw [P.fund_eq, P.reverse.fund_eq, account, account, credit_involutive]
  ring

variable [Finite M] [Finite W]

/-- 反対側の子が提供する二つの支払いの下界。 -/
noncomputable def transfer (R : ℕ → ℕ → ℝ) (a c : ℕ) :=
  R (c - 1) (a - 1) + R c (a - 1)

/-- Lemma 4.3。親子の次数に対する逆向き資金の評価。 -/
theorem child_credit {m : M} {e : E} {R : ℕ → ℕ → ℝ} (hn : ∀ i s, 0 ≤ R i s)
    (hmono : ∀ i, Monotone (R i)) (hx : P.ParentAt m e) (ha : 3 ≤ P.changes m) :
    transfer R (P.changes m) (P.swap.changes (P.newPartner m e)) ≤
      P.swap.reverse.credits R (P.newPartner m e) := by
  classical
  obtain ⟨f, hef, hf, hfpos, hepos, hsize, hle⟩ := P.reverse_positions hx ha
  let w := P.newPartner m e
  let J := P.swap.reverse
  let U := prefixEvents ⊤ (J.men w)
  let T : Finset Eᵒᵈ := {OrderDual.toDual f, OrderDual.toDual e}
  have hsub : T ⊆ U := by
    have he' : e ∈ P.women w := P.new_woman hx.2.1
    refine Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_)
    · exact (Set.Finite.mem_toFinset _).mpr ⟨LowerSet.mem_top, hf⟩
    · exact (Set.Finite.mem_toFinset _).mpr ⟨LowerSet.mem_top, he'⟩
  let term (z : Eᵒᵈ) := R (posBefore (J.men w) z + 1) (J.support z)
  have ub : ∑ z ∈ T, term z ≤ J.credits R w :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hn _ _)
  refine le_trans ?_ ub
  have hne : OrderDual.toDual f ≠ OrderDual.toDual e := fun h => hef.ne (congrArg OrderDual.ofDual h.symm)
  unfold T
  rw [Finset.sum_pair hne]
  have eq : ∀ z, J.support z = P.reverse.support z := fun z => P.reverse.support_swap z
  unfold term transfer
  rw [eq, eq, show P.swap.changes w = posBefore (J.men w) (OrderDual.toDual e) + 1 from hepos.symm]
  have hd : posBefore (J.men w) (OrderDual.toDual e) =
      posBefore (J.men w) (OrderDual.toDual f) + 1 :=
    Nat.add_right_cancel (hepos.trans hfpos.symm)
  rw [Nat.add_sub_cancel, hd]
  exact add_le_add (hmono _ hsize) (hmono _ (hsize.trans hle))

end StableMatchingBound2614.History
