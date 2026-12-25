-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongExchangeTJ.Defs.All

/-! # Discrete Torus Edge-Isoperimetric Inequality, `b_min` Upper Bound, and Cluster Combinatorics -/

@[expose] public section

noncomputable section

namespace StrongExchangeTJ

open scoped BigOperators

/-! ### Basic counting -/

private lemma card_site (d L : ℕ) [NeZero L] : Fintype.card (Site d L) = L ^ d := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Boundary symmetry: `b(Sᶜ) = b(S)`. -/
theorem bondBoundary_compl (d L : ℕ) [NeZero L] (S : Finset (Site d L)) :
    bondBoundary d L Sᶜ = bondBoundary d L S := by
  unfold bondBoundary
  refine Finset.card_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, not_not] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, not_not] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p _
    rfl
  · intro p _
    rfl

/-- `b_min(N - h) = b_min(h)` for `h ≤ L^d`. -/
theorem bMin_compl (d L h : ℕ) [NeZero L] (hh : h ≤ L ^ d) :
    bMin d L (L ^ d - h) = bMin d L h := by
  unfold bMin
  congr 1
  ext k
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨Sᶜ, ?_, (bondBoundary_compl d L S).symm⟩
    rw [Finset.card_compl, hS, card_site]
    exact Nat.sub_sub_self hh
  · rintro ⟨S, hS, rfl⟩
    refine ⟨Sᶜ, ?_, (bondBoundary_compl d L S).symm⟩
    rw [Finset.card_compl, hS, card_site]

/-! ### Unit steps and exit counts -/

/-- The unit vector in direction `j`. -/
private def uv (d L : ℕ) (j : Fin d) : Site d L := Pi.single j 1

/-- The signed unit steps. -/
private def stp (d L : ℕ) (σ : Fin d × Bool) : Site d L :=
  if σ.2 = true then uv d L σ.1 else -uv d L σ.1

/-- Number of sites of `S` that leave `S` under translation by `v`. -/
private def outc (d L : ℕ) [NeZero L] (S : Finset (Site d L)) (v : Site d L) : ℕ :=
  (Finset.univ.filter fun x : Site d L => x ∈ S ∧ x + v ∉ S).card

private lemma three_le {L : ℕ} [NeZero L] (hL : 4 ∣ L) : 3 ≤ L := by
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) hL
  omega

private lemma one_ne_zero' {L : ℕ} (hL : 3 ≤ L) : (1 : ZMod L) ≠ 0 := by
  intro h
  have h1 : ((1 : ℕ) : ZMod L) = 0 := by rw [Nat.cast_one]; exact h
  rw [ZMod.natCast_eq_zero_iff] at h1
  have := Nat.le_of_dvd Nat.one_pos h1
  omega

private lemma one_ne_neg_one {L : ℕ} (hL : 3 ≤ L) : (1 : ZMod L) ≠ -1 := by
  intro h
  have h1 : ((2 : ℕ) : ZMod L) = 0 := by
    have h2 : (1 : ZMod L) + 1 = 0 := by
      nth_rewrite 1 [h]
      exact neg_add_cancel 1
    rw [← h2]
    push_cast
    exact one_add_one_eq_two.symm
  rw [ZMod.natCast_eq_zero_iff] at h1
  have := Nat.le_of_dvd Nat.two_pos h1
  omega

private lemma uv_self (d L : ℕ) (j : Fin d) : uv d L j j = 1 := by
  unfold uv
  exact Pi.single_eq_same j 1

private lemma uv_ne (d L : ℕ) {i j : Fin d} (h : i ≠ j) : uv d L j i = 0 := by
  unfold uv
  exact Pi.single_eq_of_ne h 1

private lemma stp_true (d L : ℕ) (j : Fin d) : stp d L (j, true) = uv d L j := by
  simp [stp]

private lemma stp_false (d L : ℕ) (j : Fin d) : stp d L (j, false) = -uv d L j := by
  simp [stp]

private lemma stp_ne_zero (d L : ℕ) (hL : 3 ≤ L) (σ : Fin d × Bool) : stp d L σ σ.1 ≠ 0 := by
  obtain ⟨j, s⟩ := σ
  cases s
  · rw [stp_false, Pi.neg_apply, uv_self]
    exact neg_ne_zero.2 (one_ne_zero' hL)
  · rw [stp_true, uv_self]
    exact one_ne_zero' hL

private lemma stp_injective (d L : ℕ) (hL : 3 ≤ L) : Function.Injective (stp d L) := by
  intro σ τ h
  have h1 := stp_ne_zero d L hL σ
  have hne := one_ne_neg_one hL
  obtain ⟨i, s⟩ := σ
  obtain ⟨j, t⟩ := τ
  have hij : i = j := by
    by_contra hij
    apply h1
    rw [h]
    cases t
    · rw [stp_false, Pi.neg_apply]
      show -(uv d L j i) = 0
      rw [uv_ne d L hij, neg_zero]
    · rw [stp_true]
      exact uv_ne d L hij
  subst hij
  have h2 := congrFun h i
  cases s <;> cases t
  · rfl
  · rw [stp_false, stp_true, Pi.neg_apply, uv_self] at h2
    exact absurd h2.symm hne
  · rw [stp_false, stp_true, Pi.neg_apply, uv_self] at h2
    exact absurd h2 hne
  · rfl

private lemma adj_iff_stp (d L : ℕ) (hL : 3 ≤ L) (x y : Site d L) :
    (torusGraph d L).Adj x y ↔ ∃ σ, y = x + stp d L σ := by
  constructor
  · rintro ⟨_, j, h | h⟩
    · refine ⟨(j, true), ?_⟩
      rw [stp_true]
      exact h
    · refine ⟨(j, false), ?_⟩
      rw [stp_false]
      have h' : x = y + uv d L j := h
      rw [h', add_neg_cancel_right]
  · rintro ⟨⟨j, s⟩, h⟩
    refine ⟨?_, j, ?_⟩
    · intro hxy
      apply stp_ne_zero d L hL (j, s)
      have h0 : stp d L (j, s) = 0 := by
        rw [← hxy] at h
        exact left_eq_add.1 h
      rw [h0]
      rfl
    · cases s
      · right
        rw [stp_false] at h
        show x = y + uv d L j
        rw [h, neg_add_cancel_right]
      · left
        rw [stp_true] at h
        exact h

private lemma bb_eq_sum (d L : ℕ) [NeZero L] (hL : 3 ≤ L) (S : Finset (Site d L)) :
    bondBoundary d L S = ∑ σ : Fin d × Bool, outc d L S (stp d L σ) := by
  unfold outc
  rw [← Finset.card_sigma]
  symm
  unfold bondBoundary
  refine Finset.card_bij
    (fun (q : Σ _ : Fin d × Bool, Site d L) _ => (q.2, q.2 + stp d L q.1)) ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_filter] at hq
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
    exact ⟨⟨hq.2.2.1, hq.2.2.2⟩, (adj_iff_stp d L hL _ _).2 ⟨q.1, rfl⟩⟩
  · rintro ⟨σ, x⟩ _ ⟨τ, y⟩ _ h
    have h1 : x = y := congrArg Prod.fst h
    have h2 : x + stp d L σ = y + stp d L τ := congrArg Prod.snd h
    subst h1
    have h3 := stp_injective d L hL (add_left_cancel h2)
    subst h3
    rfl
  · rintro ⟨x, y⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
    obtain ⟨σ, hσ⟩ := (adj_iff_stp d L hL _ _).1 hp.2
    have hσ' : y = x + stp d L σ := hσ
    refine ⟨⟨σ, x⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, hp.1.1, ?_⟩
      show x + stp d L σ ∉ S
      rw [← hσ']
      exact hp.1.2
    · show (x, x + stp d L σ) = (x, y)
      rw [hσ']

private lemma outc_neg (d L : ℕ) [NeZero L] (S : Finset (Site d L)) (v : Site d L) :
    outc d L S (-v) = outc d L S v := by
  have key : ∀ w : Site d L,
      (S.filter fun x => x + w ∈ S).card + outc d L S w = S.card := by
    intro w
    rw [← Finset.card_filter_add_card_filter_not (s := S) (fun x => x + w ∈ S)]
    congr 1
    unfold outc
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 := key v
  have h2 := key (-v)
  have h3 : (S.filter fun x => x + v ∈ S).card = (S.filter fun x => x + -v ∈ S).card := by
    refine Finset.card_bij' (fun x _ => x + v) (fun x _ => x + -v) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨hx.2, ?_⟩
      rw [add_neg_cancel_right]
      exact hx.1
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨hx.2, ?_⟩
      rw [neg_add_cancel_right]
      exact hx.1
    · intro x _
      exact add_neg_cancel_right x v
    · intro x _
      exact neg_add_cancel_right x v
  omega

private lemma bb_eq (d L : ℕ) [NeZero L] (hL : 3 ≤ L) (S : Finset (Site d L)) :
    bondBoundary d L S = 2 * ∑ j : Fin d, outc d L S (uv d L j) := by
  rw [bb_eq_sum d L hL, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, stp_true, stp_false, outc_neg]
  omega

/-! ### Slices -/

/-- Site of the `(d+1)`-torus with first coordinate `t` and the others `y`. -/
private def cs (d L : ℕ) (t : ZMod L) (y : Site d L) : Site (d + 1) L :=
  Fin.cons (α := fun _ => ZMod L) t y

private lemma cs_zero (d L : ℕ) (t : ZMod L) (y : Site d L) : cs d L t y 0 = t := rfl

private lemma cs_succ (d L : ℕ) (t : ZMod L) (y : Site d L) (i : Fin d) :
    cs d L t y i.succ = y i := rfl

private lemma cs_eta (d L : ℕ) (x : Site (d + 1) L) :
    cs d L (x 0) (fun i => x i.succ) = x := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · rfl
  · rfl

private lemma cs_inj (d L : ℕ) {t t' : ZMod L} {y y' : Site d L}
    (h : cs d L t y = cs d L t' y') : t = t' ∧ y = y' :=
  ⟨congrFun h 0, funext fun i => congrFun h i.succ⟩

private lemma cs_add_zero (d L : ℕ) (t : ZMod L) (y : Site d L) :
    cs d L t y + uv (d + 1) L 0 = cs d L (t + 1) y := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [Pi.add_apply, uv_self]
    rfl
  · rw [Pi.add_apply, uv_ne (d + 1) L (Fin.succ_ne_zero k), add_zero]
    rfl

private lemma cs_add_succ (d L : ℕ) (t : ZMod L) (y : Site d L) (j : Fin d) :
    cs d L t y + uv (d + 1) L j.succ = cs d L t (y + uv d L j) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [Pi.add_apply, uv_ne (d + 1) L (Fin.succ_ne_zero j).symm, add_zero]
    rfl
  · rw [Pi.add_apply, cs_succ, cs_succ, Pi.add_apply]
    congr 1
    by_cases hkj : k = j
    · subst hkj
      rw [uv_self, uv_self]
    · rw [uv_ne d L hkj, uv_ne (d + 1) L (fun h => hkj (Fin.succ_injective _ h))]

private lemma card_slices (d L : ℕ) [NeZero L] (P : Site (d + 1) L → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ t : ZMod L, (Finset.univ.filter fun y : Site d L => P (cs d L t y)).card := by
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun (q : Σ _ : ZMod L, Site d L) _ => cs d L q.1 q.2) ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_filter] at hq
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hq.2.2⟩
  · rintro ⟨t, y⟩ _ ⟨t', y'⟩ _ h
    obtain ⟨h1, h2⟩ := cs_inj d L h
    have h1' : t = t' := h1
    have h2' : y = y' := h2
    subst h1' h2'
    rfl
  · intro x hx
    rw [Finset.mem_filter] at hx
    refine ⟨⟨x 0, fun i => x i.succ⟩, ?_, cs_eta d L x⟩
    rw [Finset.mem_sigma, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
    show P (cs d L (x 0) fun i => x i.succ)
    rw [cs_eta]
    exact hx.2

/-- Slice of `S` at first coordinate `t`. -/
private def sl (d L : ℕ) [NeZero L] (S : Finset (Site (d + 1) L)) (t : ZMod L) :
    Finset (Site d L) :=
  Finset.univ.filter fun y => cs d L t y ∈ S

private lemma mem_sl (d L : ℕ) [NeZero L] (S : Finset (Site (d + 1) L)) (t : ZMod L)
    (y : Site d L) : y ∈ sl d L S t ↔ cs d L t y ∈ S := by
  unfold sl
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

private lemma card_eq_sum_sl (d L : ℕ) [NeZero L] (S : Finset (Site (d + 1) L)) :
    S.card = ∑ t : ZMod L, (sl d L S t).card := by
  have h := card_slices d L (fun x => x ∈ S)
  rw [Finset.filter_univ_mem] at h
  exact h

private lemma outc_succ (d L : ℕ) [NeZero L] (S : Finset (Site (d + 1) L)) (j : Fin d) :
    outc (d + 1) L S (uv (d + 1) L j.succ) = ∑ t : ZMod L, outc d L (sl d L S t) (uv d L j) := by
  unfold outc
  rw [card_slices d L]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_sl, cs_add_succ]

/-- On the cycle, a property that holds somewhere and fails somewhere has an exit. -/
private lemma cyc_exit (L : ℕ) [NeZero L] (Q : ZMod L → Prop) (a b : ZMod L) (ha : Q a)
    (hb : ¬ Q b) : ∃ t, Q t ∧ ¬ Q (t + 1) := by
  by_contra hcon
  have hstep : ∀ t, Q t → Q (t + 1) := by
    intro t ht
    by_contra h
    exact hcon ⟨t, ht, h⟩
  have hall : ∀ n : ℕ, Q (a + (n : ZMod L)) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact ha
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact hstep _ ih
  apply hb
  have h := hall (b - a).val
  rw [ZMod.natCast_zmod_val, add_sub_cancel] at h
  exact h

private lemma sl_sub_le (d L : ℕ) [NeZero L] (S : Finset (Site (d + 1) L)) (a b : ZMod L) :
    (sl d L S a).card ≤ (sl d L S b).card + outc (d + 1) L S (uv (d + 1) L 0) := by
  have hex : ∀ y : Site d L, ∃ t : ZMod L, y ∈ sl d L S a \ sl d L S b →
      cs d L t y ∈ S ∧ cs d L (t + 1) y ∉ S := by
    intro y
    by_cases hy : y ∈ sl d L S a \ sl d L S b
    · rw [Finset.mem_sdiff, mem_sl, mem_sl] at hy
      obtain ⟨t, ht⟩ := cyc_exit L (fun t => cs d L t y ∈ S) a b hy.1 hy.2
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose T hT using hex
  have h1 : (sl d L S a \ sl d L S b).card ≤ outc (d + 1) L S (uv (d + 1) L 0) := by
    unfold outc
    refine Finset.card_le_card_of_injOn (fun y => cs d L (T y) y) ?_ ?_
    · intro y hy
      have hy' := hT y (Finset.mem_coe.1 hy)
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy'.1, ?_⟩)
      show cs d L (T y) y + uv (d + 1) L 0 ∉ S
      rw [cs_add_zero]
      exact hy'.2
    · intro y _ y' _ h
      exact (cs_inj d L h).2
  have h2 := Finset.card_sdiff_add_card_inter (sl d L S a) (sl d L S b)
  have h3 := Finset.card_le_card (Finset.inter_subset_right (s₁ := sl d L S a) (s₂ := sl d L S b))
  omega

private lemma bb_succ (d L : ℕ) [NeZero L] (hL : 3 ≤ L) (S : Finset (Site (d + 1) L)) :
    bondBoundary (d + 1) L S =
      ∑ t : ZMod L, bondBoundary d L (sl d L S t) + 2 * outc (d + 1) L S (uv (d + 1) L 0) := by
  rw [bb_eq (d + 1) L hL, Fin.sum_univ_succ]
  have h : ∑ j : Fin d, outc (d + 1) L S (uv (d + 1) L j.succ) =
      ∑ t : ZMod L, ∑ j : Fin d, outc d L (sl d L S t) (uv d L j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => outc_succ d L S j
  have h' : ∑ t : ZMod L, bondBoundary d L (sl d L S t) =
      2 * ∑ t : ZMod L, ∑ j : Fin d, outc d L (sl d L S t) (uv d L j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => bb_eq d L hL _
  rw [h, h']
  omega

/-! ### Clusters -/

open Classical in
/-- The sites of the component `c` of `U`, as a finset of sites. -/
private def compFin (d L : ℕ) [NeZero L] (U : Finset (Site d L))
    (c : ((torusGraph d L).induce (U : Set (Site d L))).ConnectedComponent) :
    Finset (Site d L) :=
  Finset.univ.filter fun x => ∃ h : x ∈ (U : Set (Site d L)),
    ((torusGraph d L).induce (U : Set (Site d L))).connectedComponentMk ⟨x, h⟩ = c

private lemma mem_compFin (d L : ℕ) [NeZero L] (U : Finset (Site d L))
    (c : ((torusGraph d L).induce (U : Set (Site d L))).ConnectedComponent) (x : Site d L) :
    x ∈ compFin d L U c ↔ ∃ h : x ∈ (U : Set (Site d L)),
      ((torusGraph d L).induce (U : Set (Site d L))).connectedComponentMk ⟨x, h⟩ = c := by
  classical
  unfold compFin
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

private lemma compSize_eq (d L : ℕ) [NeZero L] (U : Finset (Site d L))
    (c : ((torusGraph d L).induce (U : Set (Site d L))).ConnectedComponent) :
    compSize d L U c = (compFin d L U c).card := by
  classical
  unfold compSize
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx
    rw [mem_compFin]
    exact ⟨Finset.mem_coe.2 x.2, (Finset.mem_filter.1 hx).2⟩
  · intro x _ y _ h
    exact Subtype.ext h
  · intro y hy
    rw [mem_compFin] at hy
    obtain ⟨h, hc⟩ := hy
    exact ⟨⟨y, Finset.mem_coe.1 h⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, rfl⟩

private lemma compFin_subset (d L : ℕ) [NeZero L] (U : Finset (Site d L))
    (c : ((torusGraph d L).induce (U : Set (Site d L))).ConnectedComponent) :
    compFin d L U c ⊆ U := by
  intro x hx
  rw [mem_compFin] at hx
  exact Finset.mem_coe.1 hx.1

private lemma compFin_pos (d L : ℕ) [NeZero L] (U : Finset (Site d L))
    (c : ((torusGraph d L).induce (U : Set (Site d L))).ConnectedComponent) :
    0 < (compFin d L U c).card := by
  obtain ⟨x, hx⟩ := c.exists_rep
  refine Finset.card_pos.2 ⟨x.1, ?_⟩
  rw [mem_compFin]
  exact ⟨x.2, hx⟩

private lemma compFin_disj (d L : ℕ) [NeZero L] (U : Finset (Site d L))
    {c c' : ((torusGraph d L).induce (U : Set (Site d L))).ConnectedComponent} (hne : c ≠ c')
    {x : Site d L} (h : x ∈ compFin d L U c) (h' : x ∈ compFin d L U c') : False := by
  rw [mem_compFin] at h h'
  obtain ⟨_, h2⟩ := h
  obtain ⟨_, h4⟩ := h'
  exact hne (h2.symm.trans h4)

private lemma sum_compFin_le (d L : ℕ) [NeZero L] (U : Finset (Site d L)) :
    ∑ c : ((torusGraph d L).induce (U : Set (Site d L))).ConnectedComponent,
      (compFin d L U c).card ≤ U.card := by
  classical
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨c, _, hx⟩ := hx
    exact compFin_subset d L U c hx
  · intro c _ c' _ hne
    show Disjoint (compFin d L U c) (compFin d L U c')
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact compFin_disj d L U hne hx hx'

private lemma sum_boundary_le (d L : ℕ) [NeZero L] (U : Finset (Site d L)) :
    ∑ c : ((torusGraph d L).induce (U : Set (Site d L))).ConnectedComponent,
      bondBoundary d L (compFin d L U c) ≤ bondBoundary d L U := by
  classical
  unfold bondBoundary
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨c, _, hp⟩ := hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    refine ⟨⟨compFin_subset d L U c h1, fun h => h2 ?_⟩, h3⟩
    rw [mem_compFin] at h1 ⊢
    obtain ⟨hU, hc⟩ := h1
    refine ⟨Finset.mem_coe.2 h, ?_⟩
    rw [← hc]
    apply SimpleGraph.ConnectedComponent.sound
    apply SimpleGraph.Adj.reachable
    exact h3.symm
  · intro c _ c' _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp hp'
    rw [Finset.mem_filter, Finset.mem_product] at hp hp'
    exact compFin_disj d L U hne hp.1.1 hp'.1.1

/-! ### Lexicographic boxes -/

/-- Embedding of the integer box into the torus. -/
private def em (d L k : ℕ) (f : Fin d → Fin k) : Site d L := fun i => ((f i : ℕ) : ZMod L)

private lemma em_injective (d L k : ℕ) [NeZero L] (hk : k ≤ L) :
    Function.Injective (em d L k) := by
  intro f g h
  funext i
  have h1 : ((f i : ℕ) : ZMod L) = ((g i : ℕ) : ZMod L) := congrFun h i
  have h2 := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (f i).2 hk),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (g i).2 hk)] at h2
  exact Fin.ext h2

private lemma exists_box (m L k n : ℕ) [NeZero L] (hk : k ≤ L) (hn : n ≤ k ^ (m + 1)) :
    ∃ S : Finset (Site (m + 1) L), S.card = n ∧
      ∀ j : Fin (m + 1), outc (m + 1) L S (uv (m + 1) L j) ≤ k ^ m := by
  classical
  set A : Finset (Fin (m + 1) → Fin k) :=
    Finset.univ.filter fun f => (finFunctionFinEquiv f : ℕ) < n with hA
  have memA : ∀ f, f ∈ A ↔ (finFunctionFinEquiv f : ℕ) < n := by
    intro f
    rw [hA, Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  have cardA : A.card = n := by
    have h : A.card = (Finset.range n).card := by
      refine Finset.card_bij (fun f _ => (finFunctionFinEquiv f : ℕ)) ?_ ?_ ?_
      · intro f hf
        exact Finset.mem_range.2 ((memA f).1 hf)
      · intro f _ g _ h
        exact finFunctionFinEquiv.injective (Fin.ext h)
      · intro b hb
        have hb' := Finset.mem_range.1 hb
        refine ⟨finFunctionFinEquiv.symm ⟨b, lt_of_lt_of_le hb' hn⟩, ?_, ?_⟩
        · rw [memA, Equiv.apply_symm_apply]
          exact hb'
        · rw [Equiv.apply_symm_apply]
    rw [h, Finset.card_range]
  refine ⟨A.image (em (m + 1) L k), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (em_injective (m + 1) L k hk), cardA]
  intro j
  -- the exits come from the box
  have key : ∀ f g : Fin (m + 1) → Fin k,
      em (m + 1) L k f + uv (m + 1) L j ∉ A.image (em (m + 1) L k) → g ∈ A →
      (∀ i, i ≠ j → f i = g i) → (g j : ℕ) ≤ (f j : ℕ) := by
    intro f g hf hg hfg
    by_contra hlt
    rw [not_le] at hlt
    apply hf
    rw [Finset.mem_image]
    refine ⟨Function.update f j ⟨(f j : ℕ) + 1, lt_of_le_of_lt hlt (g j).2⟩, ?_, ?_⟩
    · rw [memA] at hg ⊢
      refine lt_of_le_of_lt ?_ hg
      rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
      refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ ?_
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self]
        exact hlt
      · rw [Function.update_of_ne hij, hfg i hij]
    · funext i
      rw [Pi.add_apply]
      by_cases hij : i = j
      · subst hij
        rw [uv_self]
        show (((Function.update f i _ i : Fin k) : ℕ) : ZMod L) = ((f i : ℕ) : ZMod L) + 1
        rw [Function.update_self]
        exact Nat.cast_succ _
      · rw [uv_ne (m + 1) L hij, add_zero]
        show (((Function.update f j _ i : Fin k) : ℕ) : ZMod L) = ((f i : ℕ) : ZMod L)
        rw [Function.update_of_ne hij]
  have h1 : outc (m + 1) L (A.image (em (m + 1) L k)) (uv (m + 1) L j) ≤
      (A.filter fun f => em (m + 1) L k f + uv (m + 1) L j ∉ A.image (em (m + 1) L k)).card := by
    unfold outc
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := em (m + 1) L k))
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨_, hx1, hx2⟩ := hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hx1
    exact Finset.mem_image.2 ⟨f, Finset.mem_filter.2 ⟨hf, hx2⟩, rfl⟩
  refine le_trans h1 ?_
  have h2 : (A.filter fun f => em (m + 1) L k f + uv (m + 1) L j ∉
      A.image (em (m + 1) L k)).card ≤ (Finset.univ : Finset (Fin m → Fin k)).card := by
    refine Finset.card_le_card_of_injOn (fun f i => f (j.succAbove i)) ?_ ?_
    · intro f _
      exact Finset.mem_coe.2 (Finset.mem_univ _)
    · intro f hf g hg h
      have hf' := Finset.mem_filter.1 (Finset.mem_coe.1 hf)
      have hg' := Finset.mem_filter.1 (Finset.mem_coe.1 hg)
      have hoff : ∀ i, i ≠ j → f i = g i := by
        intro i hij
        obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hij
        exact congrFun h z
      have hj1 := key f g hf'.2 hg'.1 hoff
      have hj2 := key g f hg'.2 hf'.1 fun i hi => (hoff i hi).symm
      funext i
      by_cases hij : i = j
      · subst hij
        exact Fin.ext (le_antisymm hj2 hj1)
      · exact hoff i hij
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h2
  exact h2

private lemma bMin_le_box (m L k n : ℕ) [NeZero L] (hL : 3 ≤ L) (hk : k ≤ L)
    (hn : n ≤ k ^ (m + 1)) : bMin (m + 1) L n ≤ 2 * ((m + 1) * k ^ m) := by
  obtain ⟨S, hS, hb⟩ := exists_box m L k n hk hn
  have h1 : bMin (m + 1) L n ≤ bondBoundary (m + 1) L S := Nat.sInf_le ⟨S, hS, rfl⟩
  refine le_trans h1 ?_
  rw [bb_eq (m + 1) L hL]
  refine Nat.mul_le_mul_left 2 ?_
  refine le_trans (Finset.sum_le_card_nsmul _ _ _ fun j _ => hb j) ?_
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### One dimension -/

private lemma two_le_bb_one (L : ℕ) [NeZero L] (hL : 3 ≤ L) (C : Finset (Site 1 L))
    (h1 : 0 < C.card) (h2 : C.card < L) : 2 ≤ bondBoundary 1 L C := by
  obtain ⟨x, hx⟩ := Finset.card_pos.1 h1
  have hex : ∃ x' : Site 1 L, x' ∉ C := by
    by_contra hcon
    have huniv : C = Finset.univ :=
      Finset.eq_univ_iff_forall.2 fun z => by
        by_contra hz
        exact hcon ⟨z, hz⟩
    rw [huniv, Finset.card_univ, card_site, pow_one] at h2
    exact lt_irrefl _ h2
  obtain ⟨x', hx'⟩ := hex
  have hy : (fun i : Fin 0 => x' i.succ) = fun i : Fin 0 => x i.succ := by
    funext i
    exact i.elim0
  obtain ⟨t, ht1, ht2⟩ := cyc_exit L (fun t => cs 0 L t (fun i => x i.succ) ∈ C) (x 0) (x' 0)
    (by
      show cs 0 L (x 0) (fun i => x i.succ) ∈ C
      rw [cs_eta]
      exact hx)
    (by
      show cs 0 L (x' 0) (fun i => x i.succ) ∉ C
      rw [← hy, cs_eta]
      exact hx')
  have hpos : 0 < outc 1 L C (uv 1 L 0) := by
    unfold outc
    refine Finset.card_pos.2 ⟨cs 0 L t (fun i => x i.succ), ?_⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ht1, ?_⟩
    have h := cs_add_zero 0 L t (fun i => x i.succ)
    intro hmem
    apply ht2
    show cs 0 L (t + 1) (fun i => x i.succ) ∈ C
    rw [← h]
    exact hmem
  have hb := bb_succ 0 L hL C
  have hpos' : 0 < outc (0 + 1) L C (uv (0 + 1) L 0) := hpos
  have hb' : bondBoundary 1 L C = ∑ t : ZMod L, bondBoundary 0 L (sl 0 L C t) +
      2 * outc (0 + 1) L C (uv (0 + 1) L 0) := hb
  omega

/-- In `d = 1`, for `4 ∣ L`, every nonempty proper subset `U` has `2 * numClusters 1 L U ≤ b(U)`,
and `b_min(n) = 2` for `1 ≤ n ≤ L - 1`. -/
theorem d1_cluster_and_bMin (L : ℕ) [NeZero L] (hL : 4 ∣ L) :
    (∀ U : Finset (Site 1 L), 1 ≤ U.card → U.card ≤ L - 1 →
      2 * numClusters 1 L U ≤ bondBoundary 1 L U) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ L - 1 → bMin 1 L n = 2) := by
  have hL3 := three_le hL
  constructor
  · intro U _ hU2
    refine le_trans ?_ (sum_boundary_le 1 L U)
    have h : ∀ c ∈ (Finset.univ : Finset
        ((torusGraph 1 L).induce (U : Set (Site 1 L))).ConnectedComponent),
        2 ≤ bondBoundary 1 L (compFin 1 L U c) := by
      intro c _
      have hle := Finset.card_le_card (compFin_subset 1 L U c)
      exact two_le_bb_one L hL3 _ (compFin_pos 1 L U c) (by omega)
    have h' := Finset.card_nsmul_le_sum _ _ _ h
    rw [Finset.card_univ, smul_eq_mul, mul_comm] at h'
    exact h'
  · intro n hn1 hn2
    apply le_antisymm
    · have h := bMin_le_box 0 L n n hL3 (by omega) (by simp)
      simpa using h
    · have hne : {k : ℕ | ∃ S : Finset (Site 1 L), S.card = n ∧ k = bondBoundary 1 L S}.Nonempty := by
        obtain ⟨S, hS, _⟩ := exists_box 0 L n n (by omega) (by simp)
        exact ⟨_, S, hS, rfl⟩
      obtain ⟨S, hS, hk⟩ := Nat.sInf_mem hne
      have h2 := two_le_bb_one L hL3 S (by omega) (by omega)
      unfold bMin
      rw [hk]
      exact h2

/-! ### The isoperimetric inequality -/

private lemma exists_root (d : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ R : ℝ, 0 < R ∧ R ^ d * R = A ∧ A ^ (1 - 1 / ((d + 1 : ℕ) : ℝ)) = R ^ d := by
  have hR : 0 < A ^ (((d + 1 : ℕ) : ℝ)⁻¹) := Real.rpow_pos_of_pos hA _
  have hRA : (A ^ (((d + 1 : ℕ) : ℝ)⁻¹)) ^ d * A ^ (((d + 1 : ℕ) : ℝ)⁻¹) = A := by
    rw [← pow_succ]
    exact Real.rpow_inv_natCast_pow hA.le (Nat.succ_ne_zero d)
  refine ⟨A ^ (((d + 1 : ℕ) : ℝ)⁻¹), hR, hRA, ?_⟩
  rw [Real.rpow_sub hA, Real.rpow_one, one_div, div_eq_iff hR.ne']
  exact hRA.symm

private lemma rpow_slice (d : ℕ) (hd : 1 ≤ d) (x R : ℝ) (hx : 0 ≤ x) (hR : 0 < R)
    (hxR : x ≤ 2 * R ^ d) : x * (2 * R)⁻¹ ≤ x ^ (1 - 1 / (d : ℝ)) := by
  have hd0 : d ≠ 0 := by omega
  have h2R : 0 < 2 * R := by linarith
  rcases eq_or_lt_of_le hx with h0 | hpos
  · rw [← h0, zero_mul]
    exact Real.rpow_nonneg (le_refl 0) _
  have hroot : x ^ ((d : ℝ)⁻¹) ≤ 2 * R := by
    have h1 : x ≤ (2 * R) ^ d := by
      refine le_trans hxR ?_
      rw [mul_pow]
      have h2 : (2 : ℝ) ≤ 2 ^ d := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
      exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hR.le d)
    have h3 := Real.rpow_le_rpow hx h1 (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) d))
    rw [Real.pow_rpow_inv_natCast h2R.le hd0] at h3
    exact h3
  rw [Real.rpow_sub hpos, Real.rpow_one, one_div, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hx (Real.rpow_pos_of_pos hpos _) hroot

private lemma iso_step (d L : ℕ) [NeZero L] (hd : 1 ≤ d) (hL4 : 4 ∣ L) (c : ℝ) (hc : 0 < c)
    (IH : ∀ S : Finset (Site d L), 0 < S.card → 2 * S.card ≤ L ^ d →
      c * (S.card : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ (bondBoundary d L S : ℝ))
    (S : Finset (Site (d + 1) L)) (hS0 : 0 < S.card) (hS : 2 * S.card ≤ L ^ (d + 1)) :
    min (1 / 4) (c / 6) * (S.card : ℝ) ^ (1 - 1 / ((d + 1 : ℕ) : ℝ)) ≤
      (bondBoundary (d + 1) L S : ℝ) := by
  have hL3 := three_le hL4
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (by omega)
  obtain ⟨R, hR, hRA, hRpow⟩ := exists_root d (S.card : ℝ) (Nat.cast_pos.2 hS0)
  rw [hRpow]
  have hS' : 2 * (S.card : ℝ) ≤ (L : ℝ) ^ d * (L : ℝ) := by
    rw [← pow_succ]
    exact_mod_cast hS
  have hA0 : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hS0
  have hRL : R ≤ (L : ℝ) := by
    refine le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) hLpos.le ?_
    rw [Nat.succ_eq_add_one, pow_succ, pow_succ, hRA]
    linarith
  have hRd : 0 < R ^ d := pow_pos hR d
  have hN : 0 < (L : ℝ) ^ d := pow_pos hLpos d
  have hRN : R ^ d ≤ (L : ℝ) ^ d := pow_le_pow_left₀ hR.le hRL d
  have hsum : (S.card : ℝ) = ∑ t : ZMod L, ((sl d L S t).card : ℝ) := by
    rw [card_eq_sum_sl d L S, Nat.cast_sum]
  have hbb : (bondBoundary (d + 1) L S : ℝ) =
      ∑ t : ZMod L, (bondBoundary d L (sl d L S t) : ℝ) +
        2 * (outc (d + 1) L S (uv (d + 1) L 0) : ℝ) := by
    rw [bb_succ d L hL3 S, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat]
  have hout : (0 : ℝ) ≤ (outc (d + 1) L S (uv (d + 1) L 0) : ℝ) := Nat.cast_nonneg _
  rw [hbb]
  by_cases hcase : ∃ a b : ZMod L,
      ((sl d L S b).card : ℝ) + R ^ d / 8 ≤ ((sl d L S a).card : ℝ)
  · obtain ⟨a, b, hab⟩ := hcase
    have h1 : ((sl d L S a).card : ℝ) ≤
        ((sl d L S b).card : ℝ) + (outc (d + 1) L S (uv (d + 1) L 0) : ℝ) := by
      exact_mod_cast sl_sub_le d L S a b
    have h2 : min (1 / 4) (c / 6) * R ^ d ≤ 1 / 4 * R ^ d :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hRd.le
    have h3 : 0 ≤ ∑ t : ZMod L, (bondBoundary d L (sl d L S t) : ℝ) :=
      Finset.sum_nonneg fun t _ => Nat.cast_nonneg _
    linarith
  · have hflat : ∀ a b : ZMod L,
        ((sl d L S a).card : ℝ) ≤ ((sl d L S b).card : ℝ) + R ^ d / 8 := by
      intro a b
      by_contra h
      exact hcase ⟨a, b, (not_le.1 h).le⟩
    have hbd : ∀ a : ZMod L,
        (L : ℝ) * ((sl d L S a).card : ℝ) ≤ (S.card : ℝ) + (L : ℝ) * (R ^ d / 8) := by
      intro a
      have h := Finset.sum_le_sum fun b (_ : b ∈ (Finset.univ : Finset (ZMod L))) => hflat a b
      rw [Finset.sum_add_distrib, ← hsum] at h
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h
      exact h
    have hprod1 : R ^ d * R ≤ R ^ d * (L : ℝ) := mul_le_mul_of_nonneg_left hRL hRd.le
    have hprod2 : (L : ℝ) * R ^ d ≤ (L : ℝ) * (L : ℝ) ^ d :=
      mul_le_mul_of_nonneg_left hRN hLpos.le
    have hprod3 : 0 < (L : ℝ) * R ^ d := mul_pos hLpos hRd
    have hprod4 : 0 < (L : ℝ) * (L : ℝ) ^ d := mul_pos hLpos hN
    have hup1 : ∀ a : ZMod L, ((sl d L S a).card : ℝ) ≤ 2 * R ^ d := by
      intro a
      have h := hbd a
      rw [← hRA] at h
      refine le_of_mul_le_mul_left ?_ hLpos
      linarith
    have hup2 : ∀ a : ZMod L, ((sl d L S a).card : ℝ) ≤ 3 / 4 * (L : ℝ) ^ d := by
      intro a
      have h := hbd a
      refine le_of_mul_le_mul_left ?_ hLpos
      linarith
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (2 * R)⁻¹ := ⟨_, rfl⟩
    have hq0 : 0 < q := by
      rw [hq]
      exact inv_pos.2 (by linarith)
    have hq1 : q * (2 * R) = 1 := by
      rw [hq]
      exact inv_mul_cancel₀ (by linarith)
    have hcq : 0 ≤ c * q := mul_nonneg hc.le hq0.le
    have hslice : ∀ a : ZMod L,
        c * q / 3 * ((sl d L S a).card : ℝ) ≤ (bondBoundary d L (sl d L S a) : ℝ) := by
      intro a
      rcases Nat.eq_zero_or_pos (sl d L S a).card with h0 | hpos
      · rw [h0, Nat.cast_zero, mul_zero]
        exact Nat.cast_nonneg _
      have hposR : (0 : ℝ) < ((sl d L S a).card : ℝ) := Nat.cast_pos.2 hpos
      by_cases h2 : 2 * (sl d L S a).card ≤ L ^ d
      · have h3 := IH _ hpos h2
        have h4 := rpow_slice d hd _ R hposR.le hR (hup1 a)
        rw [← hq] at h4
        have h5 := mul_le_mul_of_nonneg_left h4 hc.le
        have h6 := mul_nonneg hcq hposR.le
        linarith
      · have hle : (sl d L S a).card ≤ L ^ d := by
          have h := Finset.card_le_univ (sl d L S a)
          rw [card_site] at h
          exact h
        have hcc : ((sl d L S a)ᶜ).card = L ^ d - (sl d L S a).card := by
          rw [Finset.card_compl, card_site]
        have hccR : (((sl d L S a)ᶜ).card : ℝ) = (L : ℝ) ^ d - ((sl d L S a).card : ℝ) := by
          rw [hcc, Nat.cast_sub hle, Nat.cast_pow]
        have hlt : (sl d L S a).card < L ^ d := by
          have h : ((sl d L S a).card : ℝ) < (L : ℝ) ^ d := by
            have := hup2 a
            linarith
          exact_mod_cast h
        have hbig : (L : ℝ) ^ d < 2 * ((sl d L S a).card : ℝ) := by
          exact_mod_cast not_le.1 h2
        have h3 := IH (sl d L S a)ᶜ (by omega) (by omega)
        rw [bondBoundary_compl] at h3
        have hu1 := hup1 a
        have hu2 := hup2 a
        have h4 := rpow_slice d hd (((sl d L S a)ᶜ).card : ℝ) R (Nat.cast_nonneg _) hR
          (by rw [hccR]; linarith)
        rw [← hq] at h4
        have h5 := mul_le_mul_of_nonneg_left h4 hc.le
        have h7 : ((sl d L S a).card : ℝ) ≤ 3 * (((sl d L S a)ᶜ).card : ℝ) := by
          rw [hccR]
          linarith
        have h6 := mul_le_mul_of_nonneg_left h7 hcq
        linarith
    have htot := Finset.sum_le_sum fun b (_ : b ∈ (Finset.univ : Finset (ZMod L))) => hslice b
    rw [← Finset.mul_sum, ← hsum] at htot
    have hval : c * q / 3 * (S.card : ℝ) = c / 6 * R ^ d := by
      calc c * q / 3 * (S.card : ℝ) = c * q / 3 * (R ^ d * R) := by rw [hRA]
        _ = c / 6 * R ^ d * (q * (2 * R)) := by ring
        _ = c / 6 * R ^ d := by rw [hq1, mul_one]
    have h2 : min (1 / 4) (c / 6) * R ^ d ≤ c / 6 * R ^ d :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hRd.le
    linarith

/-- Discrete torus edge-isoperimetric inequality for all `d ≥ 1`: there exists `c_d > 0`
depending only on `d` such that `b(S) ≥ c_d |S|^{1 - 1/d}` for every `S ⊆ (ℤ/Lℤ)^d` with
`0 < |S| ≤ L^d / 2`. -/
theorem torus_edge_isoperimetric (d : ℕ) (hd : 1 ≤ d) :
    ∃ c_d : ℝ, 0 < c_d ∧
      ∀ (L : ℕ) [NeZero L], 4 ∣ L →
        ∀ S : Finset (Site d L), 0 < S.card → 2 * S.card ≤ L ^ d →
          c_d * (S.card : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ (bondBoundary d L S : ℝ) := by
  induction d, hd using Nat.le_induction with
  | base =>
    refine ⟨2, two_pos, ?_⟩
    intro L _ hL S h0 h2
    rw [pow_one] at h2
    have hb := two_le_bb_one L (three_le hL) S h0 (by omega)
    have hb' : (2 : ℝ) ≤ (bondBoundary 1 L S : ℝ) := by exact_mod_cast hb
    have he : (1 : ℝ) - 1 / ((1 : ℕ) : ℝ) = 0 := by norm_num
    rw [he, Real.rpow_zero, mul_one]
    exact hb'
  | succ d hd ih =>
    obtain ⟨c, hc, IH⟩ := ih
    refine ⟨min (1 / 4) (c / 6), lt_min (by norm_num) (by linarith), ?_⟩
    intro L _ hL S h0 h2
    exact iso_step d L hd hL c hc (fun S h h' => IH L hL S h h') S h0 h2

/-- Elementary upper bound `b_min(n) ≤ C_d n^{1 - 1/d}` for `1 ≤ n ≤ L^d` (by filling an
integer box `[0, k)^d` with `k = ⌈n^{1/d}⌉`). -/
theorem bMin_upper_bound (d : ℕ) (hd : 1 ≤ d) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (L : ℕ) [NeZero L], 4 ∣ L →
        ∀ n : ℕ, 1 ≤ n → n ≤ L ^ d →
          (bMin d L n : ℝ) ≤ C_d * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  refine ⟨2 * ((m : ℝ) + 1) * 2 ^ m, by positivity, ?_⟩
  intro L _ hL n hn1 hn2
  obtain ⟨R, hR, hRA, hRpow⟩ := exists_root m (n : ℝ) (Nat.cast_pos.2 hn1)
  rw [hRpow]
  have hRL : R ≤ (L : ℝ) := by
    refine le_of_pow_le_pow_left₀ (Nat.succ_ne_zero m) (Nat.cast_nonneg L) ?_
    have h : R ^ (m + 1) ≤ (L : ℝ) ^ (m + 1) := by
      rw [pow_succ R m, hRA]
      exact_mod_cast hn2
    exact h
  have hR1 : 1 ≤ R := by
    refine le_of_pow_le_pow_left₀ (Nat.succ_ne_zero m) hR.le ?_
    have h : (1 : ℝ) ^ (m + 1) ≤ R ^ (m + 1) := by
      rw [one_pow, pow_succ R m, hRA]
      exact_mod_cast hn1
    exact h
  have hkL : ⌈R⌉₊ ≤ L := Nat.ceil_le.2 hRL
  have hnk : n ≤ ⌈R⌉₊ ^ (m + 1) := by
    have h : (n : ℝ) ≤ ((⌈R⌉₊ : ℕ) : ℝ) ^ (m + 1) := by
      rw [← hRA, ← pow_succ]
      exact pow_le_pow_left₀ hR.le (Nat.le_ceil R) _
    exact_mod_cast h
  have hk2 : ((⌈R⌉₊ : ℕ) : ℝ) ≤ 2 * R := by
    have := Nat.ceil_lt_add_one hR.le
    linarith
  have h1 := bMin_le_box m L _ n (three_le hL) hkL hnk
  have h2 : (bMin (m + 1) L n : ℝ) ≤ 2 * (((m : ℝ) + 1) * ((⌈R⌉₊ : ℕ) : ℝ) ^ m) := by
    exact_mod_cast h1
  have h3 : ((⌈R⌉₊ : ℕ) : ℝ) ^ m ≤ 2 ^ m * R ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hk2 m
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
  calc (bMin (m + 1) L n : ℝ) ≤ 2 * (((m : ℝ) + 1) * ((⌈R⌉₊ : ℕ) : ℝ) ^ m) := h2
    _ = 2 * ((m : ℝ) + 1) * ((⌈R⌉₊ : ℕ) : ℝ) ^ m := by ring
    _ ≤ 2 * ((m : ℝ) + 1) * (2 ^ m * R ^ m) := h4
    _ = 2 * ((m : ℝ) + 1) * 2 ^ m * R ^ m := by ring

/-- Deterministic cluster size bound: for `d ≥ 1`, there exists `c_d > 0` depending only on `d`
such that for `4 ∣ L`, `1 ≤ |U| ≤ L^d - 1`, and `0 < η ≤ 1 / 2`,
`smallClusterSites d L U η |U| ≤ ((η |U|)^{1/d} / c_d) * b(U)`. -/
theorem smallClusterSites_bound (d : ℕ) (hd : 1 ≤ d) :
    ∃ c_d : ℝ, 0 < c_d ∧
      ∀ (L : ℕ) [NeZero L], 4 ∣ L →
        ∀ (U : Finset (Site d L)), 1 ≤ U.card → U.card ≤ L ^ d - 1 →
        ∀ (η : ℝ), 0 < η → η ≤ 1 / 2 →
          (smallClusterSites d L U η U.card : ℝ) ≤
            ((η * (U.card : ℝ)) ^ (1 / (d : ℝ)) / c_d) * (bondBoundary d L U : ℝ) := by
  obtain ⟨c_d, hc, hiso⟩ := torus_edge_isoperimetric d hd
  refine ⟨c_d, hc, ?_⟩
  intro L _ hL U hU1 hU2 η hη0 hη1
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.2 hU1
  have hηU : 0 ≤ η * (U.card : ℝ) := mul_nonneg hη0.le hUpos.le
  have hK : 0 ≤ (η * (U.card : ℝ)) ^ (1 / (d : ℝ)) / c_d :=
    div_nonneg (Real.rpow_nonneg hηU _) hc.le
  have hterm : ∀ c : ((torusGraph d L).induce (U : Set (Site d L))).ConnectedComponent,
      ((if (compSize d L U c : ℝ) < η * (U.card : ℝ) then compSize d L U c else 0 : ℕ) : ℝ) ≤
        (η * (U.card : ℝ)) ^ (1 / (d : ℝ)) / c_d *
          (bondBoundary d L (compFin d L U c) : ℝ) := by
    intro c
    split_ifs with h
    · rw [compSize_eq] at h ⊢
      have hpos := compFin_pos d L U c
      have h2 : 2 * (compFin d L U c).card ≤ L ^ d := by
        have h3 : 2 * ((compFin d L U c).card : ℝ) < (U.card : ℝ) := by
          have := mul_le_mul_of_nonneg_right hη1 hUpos.le
          linarith
        have h4 : 2 * (compFin d L U c).card < U.card := by exact_mod_cast h3
        omega
      have h5 := hiso L hL _ hpos h2
      have hx : (0 : ℝ) < ((compFin d L U c).card : ℝ) := Nat.cast_pos.2 hpos
      have h6 : ((compFin d L U c).card : ℝ) =
          ((compFin d L U c).card : ℝ) ^ (1 / (d : ℝ)) *
            ((compFin d L U c).card : ℝ) ^ (1 - 1 / (d : ℝ)) := by
        rw [← Real.rpow_add hx, add_sub_cancel, Real.rpow_one]
      have h7 : ((compFin d L U c).card : ℝ) ^ (1 / (d : ℝ)) ≤
          (η * (U.card : ℝ)) ^ (1 / (d : ℝ)) :=
        Real.rpow_le_rpow hx.le h.le (by positivity)
      have h8 : ((compFin d L U c).card : ℝ) ^ (1 - 1 / (d : ℝ)) ≤
          (bondBoundary d L (compFin d L U c) : ℝ) / c_d := by
        rw [le_div_iff₀ hc, mul_comm]
        exact h5
      calc ((compFin d L U c).card : ℝ) = _ := h6
        _ ≤ (η * (U.card : ℝ)) ^ (1 / (d : ℝ)) *
            ((bondBoundary d L (compFin d L U c) : ℝ) / c_d) :=
          mul_le_mul h7 h8 (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hηU _)
        _ = _ := by ring
    · rw [Nat.cast_zero]
      exact mul_nonneg hK (Nat.cast_nonneg _)
  unfold smallClusterSites
  rw [Nat.cast_sum]
  refine le_trans (Finset.sum_le_sum fun c _ => hterm c) ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hK
  rw [← Nat.cast_sum]
  exact Nat.cast_le.2 (sum_boundary_le d L U)

/-! ### The largest clusters -/

private lemma list_drop_bound (l : List ℕ) (hl : l.Pairwise (fun a b => a ≥ b)) (n N : ℕ)
    (hN : l.sum ≤ N) (x : ℕ) (hx : x ∈ l.drop n) : (n + 1) * x ≤ N := by
  have h := List.take_append_drop n l
  have hsum : l.sum = (l.take n).sum + (l.drop n).sum := by
    rw [← List.sum_append, h]
  rw [← h, List.pairwise_append] at hl
  obtain ⟨_, _, h3⟩ := hl
  have hlen : (l.take n).length = n := by
    have h0 : 0 < (l.drop n).length := List.length_pos_of_mem hx
    rw [List.length_drop] at h0
    rw [List.length_take]
    omega
  have h1 : (l.take n).length • x ≤ (l.take n).sum :=
    List.length_nsmul_le_sum _ _ fun a ha => h3 a ha x hx
  have h2 : x ≤ (l.drop n).sum := List.le_sum_of_mem hx
  rw [hlen, smul_eq_mul] at h1
  have h4 : (n + 1) * x = n * x + x := Nat.succ_mul n x
  omega

private lemma list_drop_sum_le (l : List ℕ) (n : ℕ) (g : ℕ → ℕ) (hg : ∀ x ∈ l.drop n, g x = x) :
    (l.drop n).sum ≤ (l.map g).sum := by
  have h1 : (l.drop n).map g = l.drop n := by
    conv_rhs => rw [← List.map_id (l.drop n)]
    exact List.map_congr_left hg
  have h2 : (l.map g).sum = ((l.take n).map g).sum + ((l.drop n).map g).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  rw [h2, h1]
  exact Nat.le_add_left _ _

/-- Deterministic outside-`n`-largest bound: for `1 ≤ |U|` and `1 ≤ n`, every cluster outside the
`n` largest has strictly fewer than `|U| / n` sites, so
`outsideNLargest d L U n ≤ smallClusterSites d L U (1 / n) |U|`. -/
theorem outsideNLargest_le_smallClusterSites (d L : ℕ) [NeZero L]
    (U : Finset (Site d L)) (hU : 1 ≤ U.card) (n : ℕ) (hn : 1 ≤ n) :
    outsideNLargest d L U n ≤ smallClusterSites d L U (1 / (n : ℝ)) U.card := by
  have hcoe : ((clusterSizes d L U : List ℕ) : Multiset ℕ) =
      (Finset.univ : Finset
        ((torusGraph d L).induce (U : Set (Site d L))).ConnectedComponent).val.map
          (compSize d L U) := by
    unfold clusterSizes
    exact Multiset.sort_eq _ _
  have hsorted : (clusterSizes d L U).Pairwise (fun a b => a ≥ b) := by
    unfold clusterSizes
    exact Multiset.pairwise_sort _ _
  have hsum : ∀ g : ℕ → ℕ, ((clusterSizes d L U).map g).sum =
      ∑ c : ((torusGraph d L).induce (U : Set (Site d L))).ConnectedComponent,
        g (compSize d L U c) := by
    intro g
    rw [← Multiset.sum_coe, ← Multiset.map_coe, hcoe, Multiset.map_map]
    rfl
  have htot : (clusterSizes d L U).sum ≤ U.card := by
    have h := hsum id
    rw [List.map_id] at h
    rw [h]
    refine le_trans (le_of_eq ?_) (sum_compFin_le d L U)
    exact Finset.sum_congr rfl fun c _ => compSize_eq d L U c
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hsmall : ∀ x ∈ (clusterSizes d L U).drop n,
      ((x : ℕ) : ℝ) < 1 / (n : ℝ) * ((U.card : ℕ) : ℝ) := by
    intro x hx
    have h := list_drop_bound _ hsorted n _ htot x hx
    have h4 : (n + 1) * x = n * x + x := Nat.succ_mul n x
    have h5 : n * x < U.card := by
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · subst h0
        rw [Nat.mul_zero]
        exact hU
      · omega
    have h6 : (n : ℝ) * (x : ℝ) < ((U.card : ℕ) : ℝ) := by exact_mod_cast h5
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hnpos, mul_comm]
    exact h6
  have hfin := list_drop_sum_le (clusterSizes d L U) n
    (fun s => if (s : ℝ) < 1 / (n : ℝ) * ((U.card : ℕ) : ℝ) then s else 0)
    (fun x hx => by
      simp only [hsmall x hx, ite_true])
  rw [hsum] at hfin
  exact hfin

/-! ### Finite range pairs -/

private lemma walk_cross {V : Type*} (G : SimpleGraph V) (S : V → Prop) :
    ∀ {x y : V} (w : G.Walk x y), S x → ¬ S y →
      ∃ u v, G.Adj u v ∧ S u ∧ ¬ S v ∧ (∃ p : G.Walk u x, p.length ≤ w.length) ∧
        ∃ q : G.Walk u y, q.length ≤ w.length := by
  intro x y w
  induction w with
  | nil => intro hx hy; exact absurd hx hy
  | @cons x z y h p ih =>
    intro hx hy
    by_cases hz : S z
    · obtain ⟨u, v, huv, hu, hv, ⟨p', hp'⟩, ⟨q', hq'⟩⟩ := ih hz hy
      refine ⟨u, v, huv, hu, hv, ⟨p'.concat h.symm, ?_⟩, ⟨q', ?_⟩⟩
      · rw [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_cons]
        omega
      · rw [SimpleGraph.Walk.length_cons]
        omega
    · exact ⟨x, z, h, hx, hz, ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩,
        ⟨SimpleGraph.Walk.cons h p, le_refl _⟩⟩

private lemma exists_ball (d L : ℕ) [NeZero L] (hL : 3 ≤ L) (r : ℕ) :
    ∀ u : Site d L, ∃ B : Finset (Site d L), B.card ≤ (d * 2 + 1) ^ r ∧
      ∀ (z : Site d L) (w : (torusGraph d L).Walk u z), w.length ≤ r → z ∈ B := by
  classical
  induction r with
  | zero =>
    intro u
    refine ⟨{u}, by simp, ?_⟩
    intro z w hw
    have h := SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.1 hw)
    rw [Finset.mem_singleton]
    exact h.symm
  | succ r ih =>
    choose B hB1 hB2 using ih
    intro u
    refine ⟨(Finset.univ : Finset (Option (Fin d × Bool))).biUnion
      (fun o => B (u + o.elim 0 (stp d L))), ?_, ?_⟩
    · refine le_trans (Finset.card_biUnion_le_card_mul _ _ _ fun o _ => hB1 _) ?_
      rw [Finset.card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, pow_succ, mul_comm]
    · intro z w hw
      rw [Finset.mem_biUnion]
      cases w with
      | nil =>
        refine ⟨none, Finset.mem_univ _, ?_⟩
        show u ∈ B (u + 0)
        rw [add_zero]
        exact hB2 u u SimpleGraph.Walk.nil (Nat.zero_le _)
      | @cons _ v _ h p =>
        obtain ⟨σ, hσ⟩ := (adj_iff_stp d L hL u v).1 h
        refine ⟨some σ, Finset.mem_univ _, ?_⟩
        show z ∈ B (u + stp d L σ)
        rw [← hσ]
        rw [SimpleGraph.Walk.length_cons] at hw
        exact hB2 v z p (by omega)

/-- Finite-range boundary pair count (Section 1 remark): for `d ≥ 1` and `r : ℕ`, there exists
`C_{d,r} : ℕ` depending only on `d` and `r` such that the number of pairs `(x, y)` with `x ∈ S`,
`y ∉ S`, and `edist x y ≤ r` is at most `C_{d,r} * b(S)`. -/
theorem finite_range_pair_count (d r : ℕ) (_hd : 1 ≤ d) :
    ∃ C : ℕ, ∀ (L : ℕ) [NeZero L], 4 ∣ L →
      ∀ S : Finset (Site d L),
        ((S ×ˢ Sᶜ).filter fun p => (torusGraph d L).edist p.1 p.2 ≤ (r : ENat)).card ≤
          C * bondBoundary d L S := by
  refine ⟨(d * 2 + 1) ^ r * (d * 2 + 1) ^ r, ?_⟩
  intro L _ hL S
  classical
  choose B hB1 hB2 using exists_ball d L (three_le hL) r
  have hsub : ((S ×ˢ Sᶜ).filter fun p => (torusGraph d L).edist p.1 p.2 ≤ (r : ENat)) ⊆
      ((S ×ˢ Sᶜ).filter fun p => (torusGraph d L).Adj p.1 p.2).biUnion
        (fun p => B p.1 ×ˢ B p.1) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    have hne : (torusGraph d L).edist p.1 p.2 ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt h3 (ENat.natCast_lt_top r))
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    have hwr : w.length ≤ r := by
      rw [← hw] at h3
      exact_mod_cast h3
    obtain ⟨u, v, huv, hu, hv, ⟨p', hp'⟩, ⟨q', hq'⟩⟩ :=
      walk_cross (torusGraph d L) (fun z => z ∈ S) w h1 h2
    rw [Finset.mem_biUnion]
    refine ⟨(u, v), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
      exact ⟨⟨hu, hv⟩, huv⟩
    · rw [Finset.mem_product]
      exact ⟨hB2 u _ p' (le_trans hp' hwr), hB2 u _ q' (le_trans hq' hwr)⟩
  refine le_trans (Finset.card_le_card hsub) ?_
  refine le_trans (Finset.card_biUnion_le_card_mul _ _
    ((d * 2 + 1) ^ r * (d * 2 + 1) ^ r) fun p _ => ?_) ?_
  · rw [Finset.card_product]
    exact Nat.mul_le_mul (hB1 _) (hB1 _)
  · unfold bondBoundary
    rw [mul_comm]

end StrongExchangeTJ

end
