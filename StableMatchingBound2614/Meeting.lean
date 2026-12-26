import StableMatchingBound2614.History.Cut

namespace StableMatchingBound2614

variable {M W E : Type} [PartialOrder E] (P : History M W E)
  {A B I : LowerSet E} {m : M} {w : W}

/-- 一度会った相手は、それ以降の時点でも既知である。 -/
theorem History.met_mono (m : M) (h : A ≤ B) : P.met A m ⊆ P.met B m := by
  rintro _ ⟨J, hj, rfl⟩
  exact ⟨J, hj.trans h, rfl⟩

/-- 片方の時点だけで既知の相手がいるとき、その方が個人列上で先まで進んでいる。 -/
theorem History.later (ha : w ∈ P.met A m) (hb : w ∉ P.met B m) :
    ∀ e ∈ P.men m, e ∈ B → e ∈ A := by
  obtain ⟨J, hj, rfl⟩ := ha
  rcases line_total (P.manChain m) J B with h | h
  · exact (hb ⟨J ⊓ B, inf_le_right, P.atCut_inf m h⟩).elim
  · exact fun e he hB => hj (h e he hB)

/-- 合併した切断では、より先まで進んだ側の相手を持つ。 -/
theorem History.later_partner (ha : w ∈ P.met A m) (hb : w ∉ P.met B m) :
    P.atCut (A ⊔ B) m = P.atCut A m := by
  by_contra hn
  obtain ⟨e, he, hm⟩ := (P.change _ _ le_sup_left m).mp (Ne.symm hn)
  exact he.2 (he.1.elim id (P.later ha hb e hm))

/-- 個人列上で同じ位置なら過去に会った相手を引き戻せる。 -/
theorem History.met_pull (h : P.atCut (A ⊔ B) m = P.atCut A m)
    (hb : w ∈ P.met B m) : w ∈ P.met A m := by
  obtain ⟨J, hj, rfl⟩ := hb
  exact ⟨J ⊓ A, inf_le_right, P.atCut_inf m (fun e he hx =>
    (P.same_prefix m h e he).mp (.inr (hj hx)))⟩

/-- まだ初期ペアのままなら、それ以前にも同じ相手しかいない。 -/
theorem History.untouched (ha : P.atCut A m = P.atCut ⊥ m) (hw : w ∈ P.met A m) :
    P.atCut A m = w := by
  obtain ⟨J, hj, rfl⟩ := hw
  by_contra hn
  obtain ⟨e, he, hm⟩ := (P.change _ _ hj m).mp (Ne.symm hn)
  exact he.2 ((show (⊥ : LowerSet E) ≤ J from bot_le) ((P.same_prefix m ha e hm).mp he.1) : e ∈ J)

/-- 初期ペアが動かなければ、そのラベルの参加者と会った人は初期の相手に限る。 -/
theorem History.fixed_partner (ha : (P.atCut A).symm w = (P.atCut ⊥).symm w)
    (hw : w ∈ P.met A m) : P.atCut A m = w := by
  obtain ⟨J, hj, rfl⟩ := hw
  have eq : (P.atCut A).symm (P.atCut J m) = m :=
    P.swap.untouched (m := P.atCut J m) (A := A) ha
      ⟨J, hj, (P.atCut J).symm_apply_apply m⟩
  exact (congrArg (P.atCut A) eq.symm).trans ((P.atCut A).apply_symm_apply _)

/-- Lemma 3.1。過去に会った両集団を、合併した切断でのペアが結ぶことはない。 -/
theorem History.meeting_disjoint
    (ha : (P.atCut A).symm w = (P.atCut ⊥).symm w)
    (hb : P.atCut B m = P.atCut ⊥ m) (hne : P.atCut ⊥ m ≠ w) :
    Disjoint (P.met A m) (P.atCut (A ⊔ B) '' P.swap.met B w) := by
  apply Set.disjoint_left.mpr
  rintro y hy ⟨x, hx, hxy⟩
  have hy' : m ∈ P.swap.met A y := by
    obtain ⟨J, hj, rfl⟩ := hy
    exact ⟨J, hj, (P.atCut J).symm_apply_apply m⟩
  have hx' : w ∈ P.met B x := by
    obtain ⟨J, hj, rfl⟩ := hx
    exact ⟨J, hj, (P.atCut J).apply_symm_apply w⟩
  rcases P.atCut_sup x A B with h | h
  · have hw := P.fixed_partner ha (P.met_pull h hx')
    have ey := hw.symm.trans (h.symm.trans hxy)
    rw [← ey] at hy
    have eq := P.fixed_partner ha hy
    apply hne
    apply (P.atCut ⊥).symm.injective
    rw [Equiv.symm_apply_apply, ← ha, ← eq, Equiv.symm_apply_apply]
  · have h' : (P.atCut (B ⊔ A)).symm y = (P.atCut B).symm y := by
      rw [sup_comm, ← hxy, Equiv.symm_apply_apply, h, Equiv.symm_apply_apply]
    have hm : (P.atCut B).symm y = m :=
      P.swap.fixed_partner (A := B) (w := m) hb (P.swap.met_pull (m := y) h' hy')
    have he : P.atCut B m = y := by rw [← hm, Equiv.apply_symm_apply]
    have ex : x = m := (P.atCut B).injective ((h.symm.trans hxy).trans he.symm)
    subst x
    exact hne (hb.symm.trans (P.untouched hb hx'))

/-- 初期ラベルに対応する男性のうち、切断 I までに動いた人の集合。 -/
def History.active (I : LowerSet E) : Set M := {x | P.atCut I x ≠ P.atCut ⊥ x}

/-- 動いた人の相手は、同じく動いたラベルの女性である。 -/
theorem History.active_partner (I : LowerSet E) (x : M) :
    P.atCut I x ∈ P.swap.active I ↔ x ∈ P.active I := by
  change (P.atCut I).symm (P.atCut I x) ≠ (P.atCut ⊥).symm (P.atCut I x) ↔
    P.atCut I x ≠ P.atCut ⊥ x
  rw [Equiv.symm_apply_apply]
  exact not_congr (by
    constructor
    · intro h
      exact ((congrArg (P.atCut ⊥) h).trans ((P.atCut ⊥).apply_symm_apply _)).symm
    · intro h
      rw [h, Equiv.symm_apply_apply])

/-- 既に出会った相手のうち自分の初期相手以外は、必ず動いた人である。 -/
theorem History.met_active (hm : m ∈ P.active I) :
    P.met I m ⊆ P.swap.active I := by
  intro y hy
  by_contra h
  have eq := P.fixed_partner (A := I) (w := y) (m := m) (not_ne_iff.mp h) hy
  rw [← eq] at h
  exact h ((P.active_partner I m).mpr hm)

/-- 動いた人の集合は切断について単調。 -/
theorem History.active_mono (h : A ≤ B) : P.active A ⊆ P.active B := by
  intro x hx
  obtain ⟨e, he, hm⟩ := (P.change ⊥ A bot_le x).mp (Ne.symm hx)
  exact Ne.symm ((P.change ⊥ B bot_le x).mpr ⟨e, ⟨h he.1, he.2⟩, hm⟩)

/-- Lemma 3.1 の切断表示。初期相手を含めた二人の遭遇人数の和を支持サイズで抑える。 -/
theorem History.meeting_time [Finite E] [Finite W] (hA : A ≤ I) (hB : B ≤ I)
    (hm : m ∈ P.active I) (hw : w ∈ P.swap.active I)
    (ha : (P.atCut A).symm w = (P.atCut ⊥).symm w)
    (hb : P.atCut B m = P.atCut ⊥ m) (hne : P.atCut ⊥ m ≠ w) :
    degree ⊥ A (P.men m) + 1 + (degree ⊥ B (P.women w) + 1) ≤
      (P.swap.active I).ncard := by
  have hsub : P.met A m ∪ P.atCut (A ⊔ B) '' P.swap.met B w ⊆ P.swap.active I := by
    apply Set.union_subset ((P.met_mono m hA).trans (P.met_active hm))
    rintro _ ⟨x, hx, rfl⟩
    have hxi : x ∈ P.active I := P.swap.met_active hw (P.swap.met_mono w hB hx)
    rcases P.atCut_sup x A B with h | h
    · rw [h]
      exact P.met_active hxi ⟨A, hA, rfl⟩
    · rw [h]
      exact P.met_active hxi ⟨B, hB, rfl⟩
  have bound := Set.ncard_le_ncard hsub
  rw [Set.ncard_union_eq (P.meeting_disjoint ha hb hne),
    (P.atCut (A ⊔ B)).injective.injOn.ncard_image, P.met_card, P.swap.met_card] at bound
  exact bound

end StableMatchingBound2614
