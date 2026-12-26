import StableMatchingBound2614.Exceptional

namespace StableMatchingBound2614.History

open scoped Classical

variable {E M W : Type} [PartialOrder E] [Fintype E] [Fintype M] [Fintype W]
  (P : History M W E) {m x y : M} {e f : E} {v : Weights}

/-- 親に割り当てた子の費用からその子自身の予算を引いた追加負担。 -/
noncomputable def extra (v : Weights) (m : M) : ℝ :=
  ∑ e : E, if P.ParentAt m e then
    branchCost (P.argument v e m) - P.swap.budget v (P.newPartner m e) else 0

omit [Fintype W] in
/-- 非親は追加負担を持たない。 -/
theorem extra_zero (v : Weights) (hn : ∀ e, ¬ P.ParentAt m e) : P.extra v m = 0 := by
  simp [extra, hn]

/-- 親は一つの例外交換にだけ負担する。 -/
theorem extra_eq (v : Weights) (hx : P.ParentAt m e) :
    P.extra v m = branchCost (P.argument v e m) - P.swap.budget v (P.newPartner m e) := by
  rw [extra, Finset.sum_eq_single_of_mem e (Finset.mem_univ _) (by
    intro f _ hne
    exact if_neg (fun hf => hne (P.parent_unique hf hx))), if_pos hx]

/-- 子の次数を読む。 -/
noncomputable def childDegree (m : M) (e : E) := P.swap.changes (P.newPartner m e)

/-- 親の引数は対になった初期参加者の次数から得られる。 -/
theorem argument_eq (v : Weights) (h : P.Initial f x y) (e : E) :
    branchCost (P.argument v e x) = v.charge (P.changes x) (P.changes y) (P.childDegree x e) := by
  rw [argument, P.sibling_eq h]
  rfl

/-- その時点以後も動く親。 -/
def LongParent (x : M) : Prop := 3 ≤ P.changes x ∧ ∃ e, P.ParentAt x e

/-- 単独で支払った後に残る額。 -/
noncomputable def margin (v : Weights) (x : M) :=
  P.budget v x - (branchCost (2*v.h (P.changes x)) + P.extra v x)

/-- 次数の小さい親、または親にならない人に不足は生じない。 -/
theorem short_margin (hv : v.Valid) (h : P.Initial f x y) (hn : ¬P.LongParent x) :
    0 ≤ P.margin v x := by
  rw [margin, sub_nonneg]
  by_cases hpar : ∃ e, P.ParentAt x e
  · obtain ⟨e, hp⟩ := hpar
    have ha : P.changes x = 2 := by
      have hd := P.pos_lt hp.2.1
      rw [P.parent_second hp] at hd
      have hn' : ¬3 ≤ P.changes x := fun hle => hn ⟨hle, e, hp⟩
      unfold changes at *
      omega
    have hd : 1 ≤ P.changes y :=
      lt_of_le_of_lt (Nat.zero_le _) (P.pos_lt (P.group_iff.mp h.2.2.1).1)
    rw [P.extra_eq v hp, P.argument_eq v h e]
    unfold childDegree
    linarith only [P.parent_stops hv hp ha hd]
  · push Not at hpar
    rw [P.extra_zero v hpar, add_zero]
    exact P.nonparent hv h.2.1 h.1 hpar

/-- 一人だけ長く動く親に初期交換差額を割り当てる。 -/
theorem solo_margin (hv : v.Valid) (h : P.Initial f x y) (hx : P.LongParent x) :
    -gain (v.h (P.changes x)) (v.h (P.changes y)) ≤ P.margin v x := by
  obtain ⟨ha, e, hp⟩ := hx
  have hc : 2 ≤ P.childDegree x e := by
    have hs : P.changes x = 2 ↔ P.childDegree x e = 1 := P.stops_iff hp
    have hd : 0 < P.childDegree x e := lt_of_le_of_lt (Nat.zero_le _)
      (P.swap.pos_lt (m := P.newPartner x e) (P.new_woman hp.2.1))
    omega
  have hb : 1 ≤ P.changes y := lt_of_le_of_lt (Nat.zero_le _) (P.pos_lt (P.group_iff.mp h.2.2.1).1)
  have hj := P.parent_joint hv hp ha
  change _ + v.joint _ (P.childDegree x e) ≤ _ at hj
  rw [margin, P.extra_eq v hp, P.argument_eq v h e]
  linarith only [hj, hv.solo ha hb hc]

/-- 両方が長く動く親なら子の次数を整列させて支払う。 -/
theorem combined_margin (hv : v.Valid) (h : P.Initial f x y) (hx : P.LongParent x)
    (hy : P.LongParent y) : 0 ≤ P.margin v x + P.margin v y := by
  obtain ⟨ha, e, hp⟩ := hx
  obtain ⟨hb, g, hq⟩ := hy
  have aux {z t} (hz : P.ParentAt z t) (hd : 3 ≤ P.changes z) : 2 ≤ P.childDegree z t := by
    have hs : P.changes z = 2 ↔ P.childDegree z t = 1 := P.stops_iff hz
    have ht : 0 < P.childDegree z t := lt_of_le_of_lt (Nat.zero_le _)
      (P.swap.pos_lt (m := P.newPartner z t) (P.new_woman hz.2.1))
    omega
  have h' : P.Initial f y x := ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.symm⟩
  have hs := hv.two_parents ha hb (aux hp ha) (aux hq hb)
  have hj := P.parent_joint hv hp ha
  have hk := P.parent_joint hv hq hb
  change _ + v.joint _ (P.childDegree x e) ≤ _ at hj
  change _ + v.joint _ (P.childDegree y g) ≤ _ at hk
  rw [margin, margin, P.extra_eq v hp, P.extra_eq v hq, P.argument_eq v h e, P.argument_eq v h' g]
  linarith only [hj, hk, hs]

/-- 初期交換の費用に親の負担を足し、差額を一度だけ使う。 -/
theorem pair_budget (hv : v.Valid) (h : P.Initial f x y) :
    P.normalBill v f + ∑ m ∈ P.labels f, P.extra v m ≤ ∑ m ∈ P.labels f, P.budget v m := by
  have h' : P.Initial f y x := ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.symm⟩
  have hn := h.2.2.2
  have hx : 1 ≤ P.changes x := lt_of_le_of_lt (Nat.zero_le _) (P.pos_lt (P.group_iff.mp h.2.1).1)
  have hy : 1 ≤ P.changes y := lt_of_le_of_lt (Nat.zero_le _) (P.pos_lt (P.group_iff.mp h.2.2.1).1)
  have hh : 0 ≤ gain (v.h (P.changes x)) (v.h (P.changes y)) + P.margin v x + P.margin v y := by
    by_cases ha : P.LongParent x
    · by_cases hb : P.LongParent y
      · rw [add_assoc]
        exact add_nonneg (gain_nonneg (hv.positive _ hx) (hv.positive _ hy)) (P.combined_margin hv h ha hb)
      · linarith only [P.solo_margin hv h ha, P.short_margin hv h' hb]
    · by_cases hb : P.LongParent y
      · have hg := P.solo_margin hv h' hb
        rw [gain, add_comm (branchCost _), add_comm (v.h (P.changes y))] at hg
        unfold gain
        linarith only [hg, P.short_margin hv h ha]
      · exact add_nonneg (add_nonneg (gain_nonneg (hv.positive _ hx) (hv.positive _ hy))
          (P.short_margin hv h ha)) (P.short_margin hv h' hb)
  rw [normalBill, firstLoss, Initial.labels P h, Finset.card_pair hn, Nat.cast_ofNat,
    Finset.sum_pair hn, Finset.sum_pair hn, Finset.sum_pair hn]
  unfold gain margin at hh
  linarith only [hh]

end StableMatchingBound2614.History
