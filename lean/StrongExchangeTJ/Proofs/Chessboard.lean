-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongExchangeTJ.Defs.All

/-! # Abstract Chessboard Estimate and Two-Site Block Combinatorics (Lemmas 2.2 & 2.3) -/

@[expose] public section

noncomputable section

namespace StrongExchangeTJ

open scoped BigOperators

/-! ### Arithmetic of `ZMod L` through `val` -/

private theorem aux_vadd {L : ℕ} [NeZero L] (a b : ZMod L) :
    (a + b).val = a.val + b.val ∨ (a + b).val + L = a.val + b.val := by
  have h := ZMod.val_add a b
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  rcases Nat.lt_or_ge (a.val + b.val) L with h1 | h1
  · left
    rw [h, Nat.mod_eq_of_lt h1]
  · right
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at h
    omega

private theorem aux_vone {L m : ℕ} [NeZero L] (hL : L = 4 * m) : (1 : ZMod L).val = 1 := by
  have h0 : L ≠ 0 := NeZero.ne L
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]

private theorem aux_pos {L m : ℕ} [NeZero L] (hL : L = 4 * m) : 1 ≤ m := by
  have h0 : L ≠ 0 := NeZero.ne L
  omega

/-- Successor. -/
private theorem aux_succ {L m : ℕ} [NeZero L] (hL : L = 4 * m) (a c : ZMod L) :
    (a + 1 - c).val = (a - c).val + 1 ∨ ((a + 1 - c).val = 0 ∧ (a - c).val + 1 = L) := by
  have h := aux_vadd (a - c) 1
  have e : a - c + 1 = a + 1 - c := by ring
  have h1 := aux_vone hL
  have h2 := ZMod.val_lt (a - c)
  have h3 := ZMod.val_lt (a + 1 - c)
  rw [e, h1] at h
  omega

/-- Predecessor. -/
private theorem aux_pred {L m : ℕ} [NeZero L] (hL : L = 4 * m) (a c : ZMod L) :
    (a - c).val = (a - 1 - c).val + 1 ∨ ((a - c).val = 0 ∧ (a - 1 - c).val + 1 = L) := by
  have h := aux_succ hL (a - 1) c
  rwa [sub_add_cancel] at h

private theorem aux_shift {L : ℕ} [NeZero L] (a k c : ZMod L) :
    (a - c).val = (a - k).val + (k - c).val ∨
      (a - c).val + L = (a - k).val + (k - c).val := by
  have h := aux_vadd (a - k) (k - c)
  rwa [sub_add_sub_cancel] at h

private theorem aux_refl {L m : ℕ} [NeZero L] (hL : L = 4 * m) (a k c : ZMod L) :
    (2 * k - 1 - a - c).val + (a - c).val + 1 = 2 * (k - c).val ∨
    (2 * k - 1 - a - c).val + (a - c).val + 1 + L = 2 * (k - c).val ∨
    (2 * k - 1 - a - c).val + (a - c).val + 1 = 2 * (k - c).val + L := by
  have h1 := aux_vadd (2 * k - 1 - a - c) (a - c)
  have h2 := aux_vadd (2 * k - 1 - a - c + (a - c)) 1
  have h3 := aux_vadd (k - c) (k - c)
  have e : 2 * k - 1 - a - c + (a - c) + 1 = k - c + (k - c) := by ring
  rw [e, aux_vone hL] at h2
  have b1 := ZMod.val_lt (2 * k - 1 - a - c)
  have b2 := ZMod.val_lt (a - c)
  have b3 := ZMod.val_lt (k - c)
  have b4 := ZMod.val_lt (k - c + (k - c))
  have b5 := ZMod.val_lt (2 * k - 1 - a - c + (a - c))
  omega

private theorem aux_refl_self {L m : ℕ} [NeZero L] (hL : L = 4 * m) (a k : ZMod L) :
    (2 * k - 1 - a - k).val + (a - k).val + 1 = L := by
  have h := aux_refl hL a k k
  have h0 : (k - k).val = 0 := by rw [sub_self, ZMod.val_zero]
  have b1 := ZMod.val_lt (2 * k - 1 - a - k)
  have b2 := ZMod.val_lt (a - k)
  omega

private theorem aux_inj {L : ℕ} [NeZero L] {a b c : ZMod L} (h : (a - c).val = (b - c).val) :
    a = b := by
  have h1 := ZMod.val_injective L h
  exact sub_left_injective h1

private theorem aux_one_ne {L m : ℕ} [NeZero L] (hL : L = 4 * m) : (1 : ZMod L) ≠ 0 := by
  intro h
  have h1 := aux_vone hL
  rw [h, ZMod.val_zero] at h1
  omega

private theorem aux_two_ne {L m : ℕ} [NeZero L] (hL : L = 4 * m) : (1 : ZMod L) + 1 ≠ 0 := by
  intro h
  have h1 := aux_vone hL
  have h2 := aux_vadd (1 : ZMod L) 1
  have h3 := aux_pos hL
  rw [h, ZMod.val_zero] at h2
  omega

/-! ### Slots, partners and site contents -/

/-- Slot of a site inside the period-4 pattern. -/
private def tau (d L : ℕ) [NeZero L] (j : Fin d) (p : Fin 2) (x : Site d L) : Fin 2 :=
  ⟨((x j - (p.val : ZMod L)).val / 2 + (x j - (p.val : ZMod L)).val % 2) % 2,
    Nat.mod_lt _ Nat.zero_lt_two⟩

/-- The other site of the block of `x`. -/
private def prt (d L : ℕ) [NeZero L] (j : Fin d) (p : Fin 2) (x : Site d L) : Site d L :=
  if (x j - (p.val : ZMod L)).val % 2 = 0 then x + Pi.single j 1 else x - Pi.single j 1

/-- Content of the block of `x`. -/
private def dc (d L : ℕ) [NeZero L] (j : Fin d) (p : Fin 2) (S : Finset (Site d L))
    (x : Site d L) : Finset (Fin 2) :=
  Finset.univ.filter fun b =>
    (x ∈ S ∧ tau d L j p x = b) ∨ (prt d L j p x ∈ S ∧ tau d L j p (prt d L j p x) = b)

private theorem mem_dc {d L : ℕ} [NeZero L] {j : Fin d} {p : Fin 2} {S : Finset (Site d L)}
    {x : Site d L} {b : Fin 2} : b ∈ dc d L j p S x ↔
    (x ∈ S ∧ tau d L j p x = b) ∨ (prt d L j p x ∈ S ∧ tau d L j p (prt d L j p x) = b) := by
  unfold dc
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

private theorem mem_pattern {d L : ℕ} [NeZero L] {j : Fin d} {p : Fin 2} {c : Finset (Fin 2)}
    {x : Site d L} : x ∈ blockPattern d L j p c ↔ tau d L j p x ∈ c := by
  unfold blockPattern
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

private theorem mem_heads {d L : ℕ} [NeZero L] {j : Fin d} {p : Fin 2}
    {x : Site d L} : x ∈ blockHeads d L j p ↔ (x j - (p.val : ZMod L)).val % 2 = 0 := by
  unfold blockHeads
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

private theorem mem_half {d L : ℕ} [NeZero L] {i : Fin d} {k : ZMod L}
    {x : Site d L} : x ∈ halfTorus d L i k ↔ (x i - k).val < L / 2 := by
  unfold halfTorus
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

private theorem add_single_same {d L : ℕ} (x : Site d L) (i : Fin d) (z : ZMod L) :
    (x + Pi.single i z : Site d L) i = x i + z := by
  rw [Pi.add_apply, Pi.single_eq_same]

private theorem sub_single_same {d L : ℕ} (x : Site d L) (i : Fin d) (z : ZMod L) :
    (x - Pi.single i z : Site d L) i = x i - z := by
  rw [Pi.sub_apply, Pi.single_eq_same]

private theorem add_single_ne {d L : ℕ} (x : Site d L) {i l : Fin d} (h : l ≠ i) (z : ZMod L) :
    (x + Pi.single i z : Site d L) l = x l := by
  rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

private theorem sub_single_ne {d L : ℕ} (x : Site d L) {i l : Fin d} (h : l ≠ i) (z : ZMod L) :
    (x - Pi.single i z : Site d L) l = x l := by
  rw [Pi.sub_apply, Pi.single_eq_of_ne h, sub_zero]

private theorem prt_even {d L : ℕ} [NeZero L] {j : Fin d} {p : Fin 2} {x : Site d L}
    (h : (x j - (p.val : ZMod L)).val % 2 = 0) : prt d L j p x = x + Pi.single j 1 := by
  unfold prt
  rw [ite_eq_left h]

private theorem prt_odd {d L : ℕ} [NeZero L] {j : Fin d} {p : Fin 2} {x : Site d L}
    (h : ¬ (x j - (p.val : ZMod L)).val % 2 = 0) : prt d L j p x = x - Pi.single j 1 := by
  unfold prt
  rw [ite_eq_right h]

private theorem par_succ {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (j : Fin d) (p : Fin 2)
    (x : Site d L) : ((x + Pi.single j 1 : Site d L) j - (p.val : ZMod L)).val % 2 = 0 ↔
      ¬ (x j - (p.val : ZMod L)).val % 2 = 0 := by
  rw [add_single_same]
  have h := aux_succ hL (x j) (p.val : ZMod L)
  omega

private theorem par_pred {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (j : Fin d) (p : Fin 2)
    (x : Site d L) : ((x - Pi.single j 1 : Site d L) j - (p.val : ZMod L)).val % 2 = 0 ↔
      ¬ (x j - (p.val : ZMod L)).val % 2 = 0 := by
  rw [sub_single_same]
  have h := aux_pred hL (x j) (p.val : ZMod L)
  omega

private theorem prt_prt {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (j : Fin d) (p : Fin 2)
    (x : Site d L) : prt d L j p (prt d L j p x) = x := by
  by_cases h : (x j - (p.val : ZMod L)).val % 2 = 0
  · rw [prt_even h, prt_odd (fun h' => (par_succ hL j p x).1 h' h), add_sub_cancel_right]
  · rw [prt_odd h, prt_even ((par_pred hL j p x).2 h), sub_add_cancel]

private theorem tau_eq_iff {d L : ℕ} [NeZero L] {j : Fin d} {p : Fin 2} {x y : Site d L} :
    tau d L j p x = tau d L j p y ↔
      ((x j - (p.val : ZMod L)).val / 2 + (x j - (p.val : ZMod L)).val % 2) % 2 =
      ((y j - (p.val : ZMod L)).val / 2 + (y j - (p.val : ZMod L)).val % 2) % 2 := by
  unfold tau
  exact Fin.mk.injEq _ _ _ _ ▸ Iff.rfl

private theorem tau_prt_ne {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (j : Fin d) (p : Fin 2)
    (x : Site d L) : tau d L j p (prt d L j p x) ≠ tau d L j p x := by
  rw [Ne, tau_eq_iff]
  have b := ZMod.val_lt (x j - (p.val : ZMod L))
  by_cases h : (x j - (p.val : ZMod L)).val % 2 = 0
  · rw [prt_even h, add_single_same]
    have h1 := aux_succ hL (x j) (p.val : ZMod L)
    omega
  · rw [prt_odd h, sub_single_same]
    have h1 := aux_pred hL (x j) (p.val : ZMod L)
    omega

private theorem dc_prt {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (j : Fin d) (p : Fin 2)
    (S : Finset (Site d L)) (x : Site d L) :
    dc d L j p S (prt d L j p x) = dc d L j p S x := by
  ext b
  rw [mem_dc, mem_dc, prt_prt hL]
  exact Or.comm

/-- A set is recovered from its contents. -/
private theorem mem_iff_dc {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (j : Fin d) (p : Fin 2)
    (S : Finset (Site d L)) (x : Site d L) : x ∈ S ↔ tau d L j p x ∈ dc d L j p S x := by
  rw [mem_dc]
  constructor
  · intro h
    exact Or.inl ⟨h, rfl⟩
  · rintro (h | h)
    · exact h.1
    · exact absurd h.2 (tau_prt_ne hL j p x)

private theorem content_eq_dc {d L m : ℕ} [NeZero L] (hL : L = 4 * m) {j : Fin d} {p : Fin 2}
    (S : Finset (Site d L)) {q : Site d L} (hq : q ∈ blockHeads d L j p) :
    blockContent d L j p S q = dc d L j p S q := by
  rw [mem_heads] at hq
  have b := ZMod.val_lt (q j - (p.val : ZMod L))
  have h1 := aux_succ hL (q j) (p.val : ZMod L)
  have e0 : tau d L j p q =
      ⟨((q j - (p.val : ZMod L)).val / 2) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ := by
    unfold tau
    apply Fin.ext
    show (_ : ℕ) = _
    dsimp only
    omega
  have e1 : tau d L j p (q + Pi.single j 1) =
      ⟨((q j - (p.val : ZMod L)).val / 2 + 1) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ := by
    unfold tau
    apply Fin.ext
    show (_ : ℕ) = _
    dsimp only
    rw [add_single_same]
    omega
  ext c
  rw [mem_dc, prt_even hq, e0, e1]
  unfold blockContent
  dsimp only
  rw [Finset.mem_union]
  by_cases h2 : q ∈ S <;> by_cases h3 : q + Pi.single j 1 ∈ S <;>
    simp [h2, h3, eq_comm]

/-! ### Sums over blocks -/

private theorem sum_blocks {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (j : Fin d) (p : Fin 2)
    {M : Type*} [AddCommMonoid M] (f : Site d L → M) :
    ∑ q ∈ blockHeads d L j p, (f q + f (q + Pi.single j 1)) = ∑ x, f x := by
  have h1 : ∑ x : Site d L, f x =
      ∑ x : Site d L, ((if (x j - (p.val : ZMod L)).val % 2 = 0 then f x else 0) +
        (if (x j - (p.val : ZMod L)).val % 2 = 0 then 0 else f x)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : (x j - (p.val : ZMod L)).val % 2 = 0
    · rw [ite_eq_left h, ite_eq_left h, add_zero]
    · rw [ite_eq_right h, ite_eq_right h, zero_add]
  have h2 : ∑ x : Site d L, (if (x j - (p.val : ZMod L)).val % 2 = 0 then 0 else f x) =
      ∑ x : Site d L,
        (if (x j - (p.val : ZMod L)).val % 2 = 0 then f (x + Pi.single j 1) else 0) := by
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single j 1 : Site d L))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Equiv.coe_addRight]
    by_cases h : (x j - (p.val : ZMod L)).val % 2 = 0
    · rw [ite_eq_left h, ite_eq_right (fun h' => (par_succ hL j p x).1 h' h)]
    · rw [ite_eq_right h, ite_eq_left ((par_succ hL j p x).2 h)]
  have h3 : blockHeads d L j p =
      Finset.univ.filter fun q : Site d L => (q j - (p.val : ZMod L)).val % 2 = 0 := rfl
  rw [h3, Finset.sum_filter, h1, Finset.sum_add_distrib, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : (x j - (p.val : ZMod L)).val % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_zero]

private theorem content_card {d L : ℕ} [NeZero L] (j : Fin d) (p : Fin 2)
    (S : Finset (Site d L)) (q : Site d L) :
    (blockContent d L j p S q).card =
      (if q ∈ S then 1 else 0) + (if q + Pi.single j 1 ∈ S then 1 else 0) := by
  have hne : (⟨((q j - (p.val : ZMod L)).val / 2) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ : Fin 2) ≠
      ⟨((q j - (p.val : ZMod L)).val / 2 + 1) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ := by
    intro h
    have h' := congrArg Fin.val h
    dsimp only at h'
    omega
  unfold blockContent
  dsimp only
  by_cases h2 : q ∈ S <;> by_cases h3 : q + Pi.single j 1 ∈ S
  · rw [ite_eq_left h2, ite_eq_left h3, ite_eq_left h2, ite_eq_left h3, Finset.card_union_of_disjoint
      (Finset.disjoint_singleton.2 hne), Finset.card_singleton, Finset.card_singleton]
  · rw [ite_eq_left h2, ite_eq_right h3, ite_eq_left h2, ite_eq_right h3, Finset.union_empty, Finset.card_singleton]
  · rw [ite_eq_right h2, ite_eq_left h3, ite_eq_right h2, ite_eq_left h3, Finset.empty_union, Finset.card_singleton]
  · rw [ite_eq_right h2, ite_eq_right h3, ite_eq_right h2, ite_eq_right h3, Finset.empty_union, Finset.card_empty]

private theorem card_eq_sum {d L : ℕ} [NeZero L] (S : Finset (Site d L)) :
    S.card = ∑ x : Site d L, if x ∈ S then 1 else 0 := by
  rw [← Finset.card_filter]
  congr 1
  ext x
  simp

/-! ### Reflections -/

private theorem refl_same {d L : ℕ} [NeZero L] (i : Fin d) (k : ZMod L) (x : Site d L) :
    reflectSite d L i k x i = 2 * k - 1 - x i := by
  unfold reflectSite
  rw [Function.update_self]

private theorem refl_ne {d L : ℕ} [NeZero L] {i l : Fin d} (h : l ≠ i) (k : ZMod L)
    (x : Site d L) : reflectSite d L i k x l = x l := by
  unfold reflectSite
  rw [Function.update_of_ne h]

private theorem refl_refl {d L : ℕ} [NeZero L] (i : Fin d) (k : ZMod L) (x : Site d L) :
    reflectSite d L i k (reflectSite d L i k x) = x := by
  funext l
  by_cases h : l = i
  · subst h
    rw [refl_same, refl_same, sub_sub_cancel]
  · rw [refl_ne h, refl_ne h]

private theorem refl_add_ne {d L : ℕ} [NeZero L] {i l : Fin d} (h : l ≠ i) (k : ZMod L)
    (x : Site d L) (z : ZMod L) :
    reflectSite d L i k (x + Pi.single l z) = reflectSite d L i k x + Pi.single l z := by
  funext t
  by_cases ht : t = i
  · subst ht
    rw [refl_same, add_single_ne _ (Ne.symm h), add_single_ne _ (Ne.symm h), refl_same]
  · rw [refl_ne ht, Pi.add_apply, Pi.add_apply, refl_ne ht]

private theorem refl_add_same {d L : ℕ} [NeZero L] (i : Fin d) (k : ZMod L)
    (x : Site d L) (z : ZMod L) :
    reflectSite d L i k (x + Pi.single i z) = reflectSite d L i k x - Pi.single i z := by
  funext t
  by_cases ht : t = i
  · subst ht
    rw [refl_same, add_single_same, sub_single_same, refl_same]
    ring
  · rw [refl_ne ht, add_single_ne _ ht, sub_single_ne _ ht, refl_ne ht]

private theorem refl_sub_ne {d L : ℕ} [NeZero L] {i l : Fin d} (h : l ≠ i) (k : ZMod L)
    (x : Site d L) (z : ZMod L) :
    reflectSite d L i k (x - Pi.single l z) = reflectSite d L i k x - Pi.single l z := by
  have h1 := refl_add_ne h k (x - Pi.single l z) z
  rw [sub_add_cancel] at h1
  rw [h1, add_sub_cancel_right]

private theorem refl_sub_same {d L : ℕ} [NeZero L] (i : Fin d) (k : ZMod L)
    (x : Site d L) (z : ZMod L) :
    reflectSite d L i k (x - Pi.single i z) = reflectSite d L i k x + Pi.single i z := by
  have h1 := refl_add_same i k (x - Pi.single i z) z
  rw [sub_add_cancel] at h1
  rw [h1, sub_add_cancel]

private theorem half_refl {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (i : Fin d) (k : ZMod L)
    (x : Site d L) :
    reflectSite d L i k x ∈ halfTorus d L i k ↔ ¬ x ∈ halfTorus d L i k := by
  rw [mem_half, mem_half, refl_same]
  have h := aux_refl_self hL (x i) k
  omega

/-- At a cut, the neighbour is the mirror image. -/
private theorem refl_cross {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (i : Fin d) (k : ZMod L)
    (x : Site d L)
    (h : ¬ (x ∈ halfTorus d L i k ↔ x + Pi.single i 1 ∈ halfTorus d L i k)) :
    reflectSite d L i k x = x + Pi.single i 1 := by
  rw [mem_half, mem_half, add_single_same] at h
  funext t
  by_cases ht : t = i
  · subst ht
    rw [refl_same, add_single_same]
    apply aux_inj (c := k)
    have h1 := aux_refl_self hL (x t) k
    have h2 := aux_succ hL (x t) k
    have h3 := aux_pos hL
    omega
  · rw [refl_ne ht, add_single_ne _ ht]

private theorem tau_refl {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (j : Fin d) (p : Fin 2)
    (i : Fin d) (k : ZMod L) (hk : i = j → (k - (p.val : ZMod L)).val % 2 = 0) (x : Site d L) :
    tau d L j p (reflectSite d L i k x) = tau d L j p x := by
  rw [tau_eq_iff]
  by_cases h : j = i
  · subst h
    rw [refl_same]
    have h1 := aux_refl hL (x j) k (p.val : ZMod L)
    have h2 := hk rfl
    omega
  · rw [refl_ne h]

private theorem prt_refl {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (j : Fin d) (p : Fin 2)
    (i : Fin d) (k : ZMod L) (x : Site d L) :
    prt d L j p (reflectSite d L i k x) = reflectSite d L i k (prt d L j p x) := by
  by_cases h : j = i
  · subst h
    have h1 := aux_refl hL (x j) k (p.val : ZMod L)
    by_cases h3 : (x j - (p.val : ZMod L)).val % 2 = 0
    · rw [prt_even h3, refl_add_same, prt_odd]
      rw [refl_same]
      omega
    · rw [prt_odd h3, refl_sub_same, prt_even]
      rw [refl_same]
      omega
  · by_cases h3 : (x j - (p.val : ZMod L)).val % 2 = 0
    · rw [prt_even h3, refl_add_ne h, prt_even]
      rw [refl_ne h]
      exact h3
    · rw [prt_odd h3, refl_sub_ne h, prt_odd]
      rw [refl_ne h]
      exact h3

private theorem half_prt {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (j : Fin d) (p : Fin 2)
    (i : Fin d) (k : ZMod L) (hk : i = j → (k - (p.val : ZMod L)).val % 2 = 0) (x : Site d L) :
    prt d L j p x ∈ halfTorus d L i k ↔ x ∈ halfTorus d L i k := by
  rw [mem_half, mem_half]
  by_cases h : i = j
  · have h2 := hk h
    subst h
    have h1 := aux_shift (x i) k (p.val : ZMod L)
    have b := ZMod.val_lt (x i - k)
    by_cases h3 : (x i - (p.val : ZMod L)).val % 2 = 0
    · rw [prt_even h3, add_single_same]
      have h4 := aux_succ hL (x i) k
      omega
    · rw [prt_odd h3, sub_single_same]
      have h4 := aux_pred hL (x i) k
      omega
  · by_cases h3 : (x j - (p.val : ZMod L)).val % 2 = 0
    · rw [prt_even h3, add_single_ne _ h]
    · rw [prt_odd h3, sub_single_ne _ h]

/-! ### Folding a site into one half -/

/-- `fld true` folds onto the half-torus, `fld false` onto its complement. -/
private def fld (d L : ℕ) [NeZero L] (i : Fin d) (k : ZMod L) (b : Bool) (x : Site d L) :
    Site d L :=
  if (x ∈ halfTorus d L i k ↔ b = true) then x else reflectSite d L i k x

private theorem fld_pos {d L : ℕ} [NeZero L] {i : Fin d} {k : ZMod L} {b : Bool} {x : Site d L}
    (h : x ∈ halfTorus d L i k ↔ b = true) : fld d L i k b x = x := by
  unfold fld
  rw [ite_eq_left h]

private theorem fld_neg {d L : ℕ} [NeZero L] {i : Fin d} {k : ZMod L} {b : Bool} {x : Site d L}
    (h : ¬ (x ∈ halfTorus d L i k ↔ b = true)) :
    fld d L i k b x = reflectSite d L i k x := by
  unfold fld
  rw [ite_eq_right h]

private theorem fld_t_in {d L : ℕ} [NeZero L] {i : Fin d} {k : ZMod L} {x : Site d L}
    (h : x ∈ halfTorus d L i k) : fld d L i k true x = x :=
  fld_pos ⟨fun _ => rfl, fun _ => h⟩

private theorem fld_t_out {d L : ℕ} [NeZero L] {i : Fin d} {k : ZMod L} {x : Site d L}
    (h : ¬ x ∈ halfTorus d L i k) : fld d L i k true x = reflectSite d L i k x :=
  fld_neg fun h' => h (h'.2 rfl)

private theorem fld_f_in {d L : ℕ} [NeZero L] {i : Fin d} {k : ZMod L} {x : Site d L}
    (h : x ∈ halfTorus d L i k) : fld d L i k false x = reflectSite d L i k x :=
  fld_neg fun h' => Bool.false_ne_true (h'.1 h)

private theorem fld_f_out {d L : ℕ} [NeZero L] {i : Fin d} {k : ZMod L} {x : Site d L}
    (h : ¬ x ∈ halfTorus d L i k) : fld d L i k false x = x :=
  fld_pos ⟨fun h' => absurd h' h, fun h' => absurd h' Bool.false_ne_true⟩

private theorem fld_pair {d L : ℕ} [NeZero L] (i : Fin d) (k : ZMod L) {M : Type*}
    [AddCommMonoid M] (f : Site d L → M) (x : Site d L) :
    f (fld d L i k true x) + f (fld d L i k false x) = f x + f (reflectSite d L i k x) := by
  by_cases h : x ∈ halfTorus d L i k
  · rw [fld_t_in h, fld_f_in h]
  · rw [fld_t_out h, fld_f_out h, add_comm]

private theorem sum_refl {d L : ℕ} [NeZero L] (i : Fin d) (k : ZMod L) {M : Type*}
    [AddCommMonoid M] (f : Site d L → M) :
    ∑ x, f (reflectSite d L i k x) = ∑ x, f x :=
  Equiv.sum_comp (⟨reflectSite d L i k, reflectSite d L i k, refl_refl i k, refl_refl i k⟩ :
    Site d L ≃ Site d L) f

private theorem sum_fld {d L : ℕ} [NeZero L] (i : Fin d) (k : ZMod L) {M : Type*}
    [AddCommMonoid M] (f : Site d L → M) :
    ∑ x, f (fld d L i k true x) + ∑ x, f (fld d L i k false x) = ∑ x, f x + ∑ x, f x := by
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun x _ => fld_pair i k f x,
    Finset.sum_add_distrib, sum_refl]

/-- The set pulled back along a folding. -/
private def fset (d L : ℕ) [NeZero L] (i : Fin d) (k : ZMod L) (b : Bool)
    (S : Finset (Site d L)) : Finset (Site d L) :=
  Finset.univ.filter fun x => fld d L i k b x ∈ S

private theorem mem_fset {d L : ℕ} [NeZero L] {i : Fin d} {k : ZMod L} {b : Bool}
    {S : Finset (Site d L)} {x : Site d L} :
    x ∈ fset d L i k b S ↔ fld d L i k b x ∈ S := by
  unfold fset
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

private theorem dc_fset {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (j : Fin d) (p : Fin 2)
    (i : Fin d) (k : ZMod L) (hk : i = j → (k - (p.val : ZMod L)).val % 2 = 0) (b : Bool)
    (S : Finset (Site d L)) (x : Site d L) :
    dc d L j p (fset d L i k b S) x = dc d L j p S (fld d L i k b x) := by
  have ht : ∀ y, tau d L j p (fld d L i k b y) = tau d L j p y := by
    intro y
    by_cases h : (y ∈ halfTorus d L i k ↔ b = true)
    · rw [fld_pos h]
    · rw [fld_neg h, tau_refl hL j p i k hk]
  have hp : prt d L j p (fld d L i k b x) = fld d L i k b (prt d L j p x) := by
    by_cases h : (x ∈ halfTorus d L i k ↔ b = true)
    · rw [fld_pos h, fld_pos ((half_prt hL j p i k hk x).trans h)]
    · rw [fld_neg h, fld_neg (fun h' => h ((half_prt hL j p i k hk x).symm.trans h')),
        prt_refl hL]
  ext c
  rw [mem_dc, mem_dc, mem_fset, mem_fset, hp, ht, ht]

private theorem mem_glue {d L : ℕ} [NeZero L] (i : Fin d) (k : ZMod L)
    (A B : Finset (Site d L)) (y : Site d L) :
    y ∈ glueHalves d L i k A B ↔ y ∈ A ∨ reflectSite d L i k y ∈ B := by
  unfold glueHalves
  rw [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨z, hz, rfl⟩)
    · exact Or.inl h
    · right
      rw [refl_refl]
      exact hz
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨_, h, refl_refl i k y⟩

/-- Reflection inequality in terms of folded sets. -/
private theorem rp_fset {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (j : Fin d) (p : Fin 2)
    (F : Finset (Site d L) → ℝ)
    (hRP : ∀ (i : Fin d) (k : ZMod L) (Sminus Splus : Finset (Site d L)),
      (i = j → (k - (p.val : ZMod L)).val % 2 = 0) →
      Sminus ⊆ halfTorus d L i k → Splus ⊆ halfTorus d L i k →
      F (glueHalves d L i k Sminus Splus) ≤
        (1 / 2 : ℝ) * F (glueHalves d L i k Sminus Sminus) +
          (1 / 2 : ℝ) * F (glueHalves d L i k Splus Splus))
    (i : Fin d) (k : ZMod L) (hk : i = j → (k - (p.val : ZMod L)).val % 2 = 0)
    (S : Finset (Site d L)) :
    F S ≤ (1 / 2 : ℝ) * F (fset d L i k true S) + (1 / 2 : ℝ) * F (fset d L i k false S) := by
  have hA : ∀ y, y ∈ (halfTorus d L i k).filter (fun y => y ∈ S) ↔
      y ∈ halfTorus d L i k ∧ y ∈ S := fun y => Finset.mem_filter
  have hB : ∀ y, y ∈ (halfTorus d L i k).filter (fun y => reflectSite d L i k y ∈ S) ↔
      y ∈ halfTorus d L i k ∧ reflectSite d L i k y ∈ S := fun y => Finset.mem_filter
  have h := hRP i k ((halfTorus d L i k).filter (fun y => y ∈ S))
    ((halfTorus d L i k).filter (fun y => reflectSite d L i k y ∈ S)) hk
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have e1 : glueHalves d L i k ((halfTorus d L i k).filter (fun y => y ∈ S))
      ((halfTorus d L i k).filter (fun y => reflectSite d L i k y ∈ S)) = S := by
    ext y
    rw [mem_glue, hA, hB, half_refl hL, refl_refl]
    by_cases hy : y ∈ halfTorus d L i k <;> simp [hy]
  have e2 : glueHalves d L i k ((halfTorus d L i k).filter (fun y => y ∈ S))
      ((halfTorus d L i k).filter (fun y => y ∈ S)) = fset d L i k true S := by
    ext y
    rw [mem_glue, hA, hA, half_refl hL, mem_fset]
    by_cases hy : y ∈ halfTorus d L i k
    · rw [fld_t_in hy]
      simp [hy]
    · rw [fld_t_out hy]
      simp [hy]
  have e3 : glueHalves d L i k ((halfTorus d L i k).filter (fun y => reflectSite d L i k y ∈ S))
      ((halfTorus d L i k).filter (fun y => reflectSite d L i k y ∈ S)) =
      fset d L i k false S := by
    ext y
    rw [mem_glue, hB, hB, half_refl hL, refl_refl, mem_fset]
    by_cases hy : y ∈ halfTorus d L i k
    · rw [fld_f_in hy]
      simp [hy]
    · rw [fld_f_out hy]
      simp [hy]
  rw [e1, e2, e3] at h
  exact h
/-! ### Counting bad bonds -/

/-- Indicator of a bond with different values at its ends. -/
private def bad {d L : ℕ} (c : Site d L → Finset (Fin 2)) (l : Fin d) (x : Site d L) : ℕ :=
  if c x = c (x + Pi.single l 1) then 0 else 1

private theorem bad_zero {d L : ℕ} {c : Site d L → Finset (Fin 2)} {l : Fin d} {x : Site d L}
    (h : c x = c (x + Pi.single l 1)) : bad c l x = 0 := by
  unfold bad
  rw [ite_eq_left h]

private theorem bad_one {d L : ℕ} {c : Site d L → Finset (Fin 2)} {l : Fin d} {x : Site d L}
    (h : ¬ c x = c (x + Pi.single l 1)) : bad c l x = 1 := by
  unfold bad
  rw [ite_eq_right h]

private theorem bad_congr {d L : ℕ} {c c' : Site d L → Finset (Fin 2)} {l : Fin d}
    {x y : Site d L}
    (h : c x = c (x + Pi.single l 1) ↔ c' y = c' (y + Pi.single l 1)) :
    bad c l x = bad c' l y := by
  by_cases h1 : c x = c (x + Pi.single l 1)
  · rw [bad_zero h1, bad_zero (h.1 h1)]
  · rw [bad_one h1, bad_one (fun h2 => h1 (h.2 h2))]

private theorem bad_ne {d L : ℕ} [NeZero L] (i : Fin d) (k : ZMod L)
    (c : Site d L → Finset (Fin 2)) {l : Fin d} (hl : l ≠ i) :
    ∑ x, bad (fun y => c (fld d L i k true y)) l x +
      ∑ x, bad (fun y => c (fld d L i k false y)) l x =
    ∑ x, bad c l x + ∑ x, bad c l x := by
  have h : ∀ (b : Bool) (x : Site d L),
      bad (fun y => c (fld d L i k b y)) l x = bad c l (fld d L i k b x) := by
    intro b x
    have e : fld d L i k b (x + Pi.single l 1) = fld d L i k b x + Pi.single l 1 := by
      have hh : x + Pi.single l 1 ∈ halfTorus d L i k ↔ x ∈ halfTorus d L i k := by
        rw [mem_half, mem_half, add_single_ne _ (Ne.symm hl)]
      by_cases h : (x ∈ halfTorus d L i k ↔ b = true)
      · rw [fld_pos h, fld_pos (hh.trans h)]
      · rw [fld_neg h, fld_neg (fun h' => h (hh.symm.trans h')), refl_add_ne hl]
    apply bad_congr
    rw [e]
  rw [Finset.sum_congr rfl fun x _ => h true x, Finset.sum_congr rfl fun x _ => h false x]
  exact sum_fld i k (bad c l)

private theorem bad_same_pt {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (i : Fin d) (k : ZMod L)
    (c : Site d L → Finset (Fin 2)) (x : Site d L) :
    (bad (fun y => c (fld d L i k true y)) i x + bad (fun y => c (fld d L i k false y)) i x =
      bad c i x + bad c i (reflectSite d L i k (x + Pi.single i 1))) ∨
    (reflectSite d L i k x = x + Pi.single i 1 ∧
      bad (fun y => c (fld d L i k true y)) i x +
        bad (fun y => c (fld d L i k false y)) i x = 0) := by
  have e : reflectSite d L i k (x + Pi.single i 1) + Pi.single i 1 = reflectSite d L i k x := by
    rw [refl_add_same, sub_add_cancel]
  by_cases h : (x ∈ halfTorus d L i k ↔ x + Pi.single i 1 ∈ halfTorus d L i k)
  · left
    by_cases h1 : x ∈ halfTorus d L i k
    · have h2 := h.1 h1
      congr 1
      · apply bad_congr
        rw [fld_t_in h1, fld_t_in h2]
      · apply bad_congr
        rw [fld_f_in h1, fld_f_in h2, e]
        exact eq_comm
    · have h2 : ¬ x + Pi.single i 1 ∈ halfTorus d L i k := fun h' => h1 (h.2 h')
      rw [add_comm]
      congr 1
      · apply bad_congr
        rw [fld_f_out h1, fld_f_out h2]
      · apply bad_congr
        rw [fld_t_out h1, fld_t_out h2, e]
        exact eq_comm
  · right
    have h3 := refl_cross hL i k x h
    have h4 : reflectSite d L i k (x + Pi.single i 1) = x := by
      rw [← h3, refl_refl]
    refine ⟨h3, ?_⟩
    by_cases h1 : x ∈ halfTorus d L i k
    · have h2 : ¬ x + Pi.single i 1 ∈ halfTorus d L i k :=
        fun h' => h ⟨fun _ => h', fun _ => h1⟩
      rw [bad_zero, bad_zero]
      · rw [fld_f_in h1, fld_f_out h2, h3]
      · rw [fld_t_in h1, fld_t_out h2, h4]
    · have h2 : x + Pi.single i 1 ∈ halfTorus d L i k := by
        by_contra h'
        exact h ⟨fun h'' => absurd h'' h1, fun h'' => absurd h'' h'⟩
      rw [bad_zero, bad_zero]
      · rw [fld_f_out h1, fld_f_in h2, h4]
      · rw [fld_t_out h1, fld_t_in h2, h3]

private theorem sum_bad_refl {d L : ℕ} [NeZero L] (i : Fin d) (k : ZMod L)
    (c : Site d L → Finset (Fin 2)) :
    ∑ x : Site d L, bad c i (reflectSite d L i k (x + Pi.single i 1)) = ∑ x, bad c i x := by
  have h : ∑ x : Site d L, bad c i (reflectSite d L i k (x + Pi.single i 1)) =
      ∑ x : Site d L, bad c i (reflectSite d L i k x) :=
    Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : Site d L))
      (fun x => bad c i (reflectSite d L i k x))
  exact h.trans (sum_refl i k (bad c i))

private theorem bad_same_le {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (i : Fin d) (k : ZMod L)
    (c : Site d L → Finset (Fin 2)) :
    ∑ x, bad (fun y => c (fld d L i k true y)) i x +
      ∑ x, bad (fun y => c (fld d L i k false y)) i x ≤
    ∑ x, bad c i x + ∑ x, bad c i x := by
  have h := sum_bad_refl i k c
  calc _ = ∑ x, (bad (fun y => c (fld d L i k true y)) i x +
        bad (fun y => c (fld d L i k false y)) i x) := Finset.sum_add_distrib.symm
    _ ≤ ∑ x : Site d L, (bad c i x + bad c i (reflectSite d L i k (x + Pi.single i 1))) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rcases bad_same_pt hL i k c x with h1 | ⟨_, h1⟩
        · exact h1.le
        · rw [h1]
          exact Nat.zero_le _
    _ = _ := by rw [Finset.sum_add_distrib, h]

private theorem bad_same_lt {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (i : Fin d) (k : ZMod L)
    (c : Site d L → Finset (Fin 2)) (z : Site d L)
    (hz : ¬ (z ∈ halfTorus d L i k ↔ z + Pi.single i 1 ∈ halfTorus d L i k))
    (hc : ¬ c z = c (z + Pi.single i 1)) :
    ∑ x, bad (fun y => c (fld d L i k true y)) i x +
      ∑ x, bad (fun y => c (fld d L i k false y)) i x <
    ∑ x, bad c i x + ∑ x, bad c i x := by
  have h := sum_bad_refl i k c
  calc _ = ∑ x, (bad (fun y => c (fld d L i k true y)) i x +
        bad (fun y => c (fld d L i k false y)) i x) := Finset.sum_add_distrib.symm
    _ < ∑ x : Site d L, (bad c i x + bad c i (reflectSite d L i k (x + Pi.single i 1))) := by
        refine Finset.sum_lt_sum (fun x _ => ?_) ⟨z, Finset.mem_univ _, ?_⟩
        · rcases bad_same_pt hL i k c x with h1 | ⟨_, h1⟩
          · exact h1.le
          · rw [h1]
            exact Nat.zero_le _
        · have h3 := refl_cross hL i k z hz
          have h4 : reflectSite d L i k (z + Pi.single i 1) = z := by
            rw [← h3, refl_refl]
          have h0 : bad (fun y => c (fld d L i k true y)) i z +
              bad (fun y => c (fld d L i k false y)) i z = 0 := by
            by_cases h1 : z ∈ halfTorus d L i k
            · have h2 : ¬ z + Pi.single i 1 ∈ halfTorus d L i k :=
                fun h' => hz ⟨fun _ => h', fun _ => h1⟩
              rw [bad_zero, bad_zero]
              · rw [fld_f_in h1, fld_f_out h2, h3]
              · rw [fld_t_in h1, fld_t_out h2, h4]
            · have h2 : z + Pi.single i 1 ∈ halfTorus d L i k := by
                by_contra h'
                exact hz ⟨fun h'' => absurd h'' h1, fun h'' => absurd h'' h'⟩
              rw [bad_zero, bad_zero]
              · rw [fld_f_out h1, fld_f_in h2, h4]
              · rw [fld_t_out h1, fld_t_in h2, h3]
          rw [h0, bad_one hc]
          omega
    _ = _ := by rw [Finset.sum_add_distrib, h]

/-- Number of bad bonds. -/
private def nbad {d L : ℕ} [NeZero L] (c : Site d L → Finset (Fin 2)) : ℕ :=
  ∑ l : Fin d, ∑ x : Site d L, bad c l x

private theorem nbad_cross {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (i : Fin d) (k : ZMod L)
    (c : Site d L → Finset (Fin 2))
    (h1 : nbad c ≤ nbad (fun y => c (fld d L i k true y)))
    (h2 : nbad c ≤ nbad (fun y => c (fld d L i k false y)))
    (z : Site d L) (hz : z i + 1 = k) : c z = c (z + Pi.single i 1) := by
  by_contra hc
  have hz' : ¬ (z ∈ halfTorus d L i k ↔ z + Pi.single i 1 ∈ halfTorus d L i k) := by
    rw [mem_half, mem_half, add_single_same, hz]
    have a1 := aux_succ hL (z i) k
    have a2 := aux_pos hL
    rw [hz] at a1
    have a3 : (k - k).val = 0 := by rw [sub_self, ZMod.val_zero]
    omega
  have h : nbad (fun y => c (fld d L i k true y)) + nbad (fun y => c (fld d L i k false y)) <
      nbad c + nbad c := by
    unfold nbad
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun l _ => ?_) ⟨i, Finset.mem_univ _, bad_same_lt hL i k c z hz' hc⟩
    by_cases hl : l = i
    · rw [hl]
      exact bad_same_le hL i k c
    · exact (bad_ne i k c hl).le
  omega

/-! ### Constant functions on the torus -/

private theorem const_of_step {d L : ℕ} [NeZero L] {α : Type*} (f : Site d L → α)
    (h : ∀ (i : Fin d) (x : Site d L), f x = f (x + Pi.single i 1)) (x y : Site d L) :
    f x = f y := by
  have h1 : ∀ (i : Fin d) (n : ℕ) (x : Site d L), f (x + Pi.single i (n : ZMod L)) = f x := by
    intro i n
    induction n with
    | zero =>
      intro x
      rw [Nat.cast_zero, Pi.single_zero, add_zero]
    | succ n ih =>
      intro x
      rw [Nat.cast_succ, Pi.single_add, ← add_assoc, ← h, ih]
  have h2 : ∀ (i : Fin d) (z : ZMod L) (x : Site d L), f (x + Pi.single i z) = f x := by
    intro i z x
    have h3 := h1 i z.val x
    rwa [ZMod.natCast_zmod_val] at h3
  have h4 : ∀ (v : Site d L) (s : Finset (Fin d)),
      f (∑ i ∈ s, Pi.single i (v i)) = f 0 := by
    intro v s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]
    | insert a s ha ih => rw [Finset.sum_insert ha, add_comm, h2, ih]
  have h5 : ∀ v : Site d L, f v = f 0 := by
    intro v
    have h6 := h4 v Finset.univ
    rwa [Finset.univ_sum_single] at h6
  rw [h5 x, h5 y]

private theorem card_site (d L : ℕ) [NeZero L] : Fintype.card (Site d L) = L ^ d := by
  simp [Site, ZMod.card]

/-! ### The chessboard estimate -/

private theorem chess_sites {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (j : Fin d) (p : Fin 2)
    (F : Finset (Site d L) → ℝ)
    (hRP : ∀ (i : Fin d) (k : ZMod L) (Sminus Splus : Finset (Site d L)),
      (i = j → (k - (p.val : ZMod L)).val % 2 = 0) →
      Sminus ⊆ halfTorus d L i k → Splus ⊆ halfTorus d L i k →
      F (glueHalves d L i k Sminus Splus) ≤
        (1 / 2 : ℝ) * F (glueHalves d L i k Sminus Sminus) +
          (1 / 2 : ℝ) * F (glueHalves d L i k Splus Splus))
    (S : Finset (Site d L)) :
    ((L ^ d : ℕ) : ℝ) * F S ≤ ∑ x, F (blockPattern d L j p (dc d L j p S x)) := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : Finset (Site d L) → ℝ,
      ∀ T, W T = ∑ x, F (blockPattern d L j p (dc d L j p T x)) := ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((L ^ d : ℕ) : ℝ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact Nat.cast_nonneg _
  rw [← hN, ← hW]
  obtain ⟨S1, _, hS1⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Finset (Site d L))) (fun T => N * F T - W T) ⟨∅, Finset.mem_univ _⟩
  obtain ⟨S0, hS0, hmin⟩ := Finset.exists_min_image
    ((Finset.univ : Finset (Finset (Site d L))).filter
      fun T => ∀ U, N * F U - W U ≤ N * F T - W T)
    (fun T => nbad (dc d L j p T))
    ⟨S1, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun U => hS1 U (Finset.mem_univ _)⟩⟩
  have hmax := (Finset.mem_filter.1 hS0).2
  have key : ∀ (i : Fin d) (k : ZMod L), (i = j → (k - (p.val : ZMod L)).val % 2 = 0) →
      ∀ z : Site d L, z i + 1 = k → dc d L j p S0 z = dc d L j p S0 (z + Pi.single i 1) := by
    intro i k hk
    have hF := rp_fset hL j p F hRP i k hk S0
    have hWW : W (fset d L i k true S0) + W (fset d L i k false S0) = W S0 + W S0 := by
      have e : ∀ b : Bool, W (fset d L i k b S0) =
          ∑ x, F (blockPattern d L j p (dc d L j p S0 (fld d L i k b x))) := by
        intro b
        rw [hW]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [dc_fset hL j p i k hk b S0 x]
      rw [e true, e false, hW S0]
      exact sum_fld i k (fun x => F (blockPattern d L j p (dc d L j p S0 x)))
    have m1 := hmax (fset d L i k true S0)
    have m2 := hmax (fset d L i k false S0)
    have hF' := mul_le_mul_of_nonneg_left hF hN0
    have hF2 : N * F S0 ≤ (1 / 2 : ℝ) * (N * F (fset d L i k true S0)) +
        (1 / 2 : ℝ) * (N * F (fset d L i k false S0)) := by
      calc _ ≤ _ := hF'
        _ = _ := by ring
    have m3 : N * F S0 - W S0 ≤ N * F (fset d L i k true S0) - W (fset d L i k true S0) := by
      linarith
    have m4 : N * F S0 - W S0 ≤ N * F (fset d L i k false S0) - W (fset d L i k false S0) := by
      linarith
    have q1 := hmin (fset d L i k true S0)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun U => (hmax U).trans m3⟩)
    have q2 := hmin (fset d L i k false S0)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun U => (hmax U).trans m4⟩)
    have r1 : dc d L j p (fset d L i k true S0) =
        fun y => dc d L j p S0 (fld d L i k true y) :=
      funext fun y => dc_fset hL j p i k hk true S0 y
    have r2 : dc d L j p (fset d L i k false S0) =
        fun y => dc d L j p S0 (fld d L i k false y) :=
      funext fun y => dc_fset hL j p i k hk false S0 y
    rw [r1] at q1
    rw [r2] at q2
    exact nbad_cross hL i k (dc d L j p S0) q1 q2
  have step : ∀ (i : Fin d) (z : Site d L),
      dc d L j p S0 z = dc d L j p S0 (z + Pi.single i 1) := by
    intro i z
    by_cases h : i = j
    · subst h
      by_cases h3 : (z i - (p.val : ZMod L)).val % 2 = 0
      · rw [← prt_even h3, dc_prt hL]
      · refine key i (z i + 1) (fun _ => ?_) z rfl
        have h4 := (par_succ hL i p z).2 h3
        rwa [add_single_same] at h4
    · exact key i (z i + 1) (fun h' => absurd h' h) z rfl
  have hc := const_of_step (dc d L j p S0) step
  have hP : ∀ x, blockPattern d L j p (dc d L j p S0 x) = S0 := by
    intro x
    ext y
    rw [mem_pattern, hc x y]
    exact (mem_iff_dc hL j p S0 y).symm
  have hW0 : W S0 = N * F S0 := by
    rw [hW, Finset.sum_congr rfl fun x _ => by rw [hP x], Finset.sum_const, Finset.card_univ,
      card_site, nsmul_eq_mul, hN]
  have := hmax S
  linarith

/-- Abstract chessboard inequality for any function `F : Finset (Site d L) → ℝ` satisfying
reflection subadditivity across mid-bond hyperplanes between two-site blocks. -/
theorem abstract_chessboard (d L : ℕ) [NeZero L] (hd : 1 ≤ d) (hL : 4 ∣ L)
    (j : Fin d) (p : Fin 2) (F : Finset (Site d L) → ℝ)
    (hRP : ∀ (i : Fin d) (k : ZMod L) (Sminus Splus : Finset (Site d L)),
      (i = j → (k - (p.val : ZMod L)).val % 2 = 0) →
      Sminus ⊆ halfTorus d L i k → Splus ⊆ halfTorus d L i k →
      F (glueHalves d L i k Sminus Splus) ≤
        (1 / 2 : ℝ) * F (glueHalves d L i k Sminus Sminus) +
          (1 / 2 : ℝ) * F (glueHalves d L i k Splus Splus))
    (S : Finset (Site d L)) :
    F S ≤ ∑ q ∈ blockHeads d L j p,
      (2 / ((L ^ d : ℕ) : ℝ)) * F (blockPattern d L j p (blockContent d L j p S q)) := by
  obtain ⟨m, hm⟩ := hL
  have h := chess_sites hm j p F hRP S
  rw [← sum_blocks hm j p] at h
  have hN : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)))
  have e : ∑ q ∈ blockHeads d L j p,
      (F (blockPattern d L j p (dc d L j p S q)) +
        F (blockPattern d L j p (dc d L j p S (q + Pi.single j 1)))) =
      ((L ^ d : ℕ) : ℝ) * ∑ q ∈ blockHeads d L j p,
      (2 / ((L ^ d : ℕ) : ℝ)) * F (blockPattern d L j p (blockContent d L j p S q)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have h1 := dc_prt hm j p S q
    rw [prt_even (mem_heads.1 hq)] at h1
    rw [h1, content_eq_dc hm S hq, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hN), two_mul]
  rw [e] at h
  exact le_of_mul_le_mul_left h hN

/-- For fixed `(j, p)`, twice the number of fully occupied blocks plus the number of singly
occupied blocks equals `|S|`. -/
theorem blockContent_card_sum (d L : ℕ) [NeZero L] (hd : 1 ≤ d) (hL : 4 ∣ L)
    (j : Fin d) (p : Fin 2) (S : Finset (Site d L)) :
    2 * ((blockHeads d L j p).filter fun q => (blockContent d L j p S q).card = 2).card +
      ((blockHeads d L j p).filter fun q => (blockContent d L j p S q).card = 1).card =
      S.card := by
  obtain ⟨m, hm⟩ := hL
  rw [card_eq_sum S, ← sum_blocks hm j p, Finset.card_filter, Finset.card_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [content_card]
  by_cases h2 : q ∈ S <;> by_cases h3 : q + Pi.single j 1 ∈ S <;> simp [h2, h3]

private theorem single_one_ne {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (i : Fin d) :
    (Pi.single i 1 : Site d L) ≠ 0 := by
  intro h
  have h1 := congrFun h i
  rw [Pi.single_eq_same, Pi.zero_apply] at h1
  exact aux_one_ne hL h1

private theorem single_one_inj {d L m : ℕ} [NeZero L] (hL : L = 4 * m) {i l : Fin d}
    (h : (Pi.single i 1 : Site d L) = Pi.single l 1) : l = i := by
  by_contra hne
  have h1 := congrFun h l
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
  exact aux_one_ne hL h1.symm

private theorem single_add_ne {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (i l : Fin d) :
    (Pi.single i 1 : Site d L) + Pi.single l 1 ≠ 0 := by
  intro h
  have h1 := congrFun h i
  rw [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at h1
  by_cases hl : i = l
  · subst hl
    rw [Pi.single_eq_same] at h1
    exact aux_two_ne hL h1
  · rw [Pi.single_eq_of_ne hl, add_zero] at h1
    exact aux_one_ne hL h1

/-- The adjacency indicator is the sum over the `2 d` directed unit steps. -/
private theorem adj_sum {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (x y : Site d L) :
    (if (torusGraph d L).Adj x y then 1 else 0 : ℕ) =
      ∑ i : Fin d, ((if y = x + Pi.single i 1 then 1 else 0) +
        (if x = y + Pi.single i 1 then 1 else 0)) := by
  by_cases h : ∃ i : Fin d, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1
  · have hne : x ≠ y := by
      rintro rfl
      obtain ⟨i, hi | hi⟩ := h
      · exact single_one_ne hL i (left_eq_add.1 hi)
      · exact single_one_ne hL i (left_eq_add.1 hi)
    have ha : (torusGraph d L).Adj x y := ⟨hne, h⟩
    rw [ite_eq_left ha]
    obtain ⟨i, hi | hi⟩ := h
    · have hb : ∀ l : Fin d, ¬ x = y + Pi.single l 1 := by
        intro l hl
        rw [hi, add_assoc] at hl
        exact single_add_ne hL i l (left_eq_add.1 hl)
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left hi, ite_eq_right (hb i)]
      · intro l _ hl
        have h2 : ¬ y = x + Pi.single l 1 := by
          intro h'
          rw [hi] at h'
          exact hl (single_one_inj hL (add_left_cancel h'))
        rw [ite_eq_right (hb l), ite_eq_right h2, add_zero]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · have hb : ∀ l : Fin d, ¬ y = x + Pi.single l 1 := by
        intro l hl
        rw [hi, add_assoc] at hl
        exact single_add_ne hL i l (left_eq_add.1 hl)
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left hi, ite_eq_right (hb i)]
      · intro l _ hl
        have h2 : ¬ x = y + Pi.single l 1 := by
          intro h'
          rw [hi] at h'
          exact hl (single_one_inj hL (add_left_cancel h'))
        rw [ite_eq_right (hb l), ite_eq_right h2, add_zero]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
  · have ha : ¬ (torusGraph d L).Adj x y := fun h' => h h'.2
    rw [ite_eq_right ha]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right (fun h' => h ⟨i, Or.inl h'⟩), ite_eq_right (fun h' => h ⟨i, Or.inr h'⟩), add_zero]

/-- Summing a function against the adjacency indicator. -/
private theorem sum_adj {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (x : Site d L)
    (f : Site d L → ℕ) :
    ∑ y, f y * (if (torusGraph d L).Adj x y then 1 else 0) =
      ∑ i : Fin d, (f (x + Pi.single i 1) + f (x - Pi.single i 1)) := by
  rw [Finset.sum_congr rfl fun y _ => by rw [adj_sum hL x y, Finset.mul_sum], Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun y _ => mul_add _ _ _, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single (x + Pi.single i 1)]
    · rw [ite_eq_left rfl, mul_one]
    · intro y _ hy
      rw [ite_eq_right hy, mul_zero]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [Finset.sum_eq_single (x - Pi.single i 1)]
    · rw [ite_eq_left (sub_add_cancel _ _).symm, mul_one]
    · intro y _ hy
      rw [ite_eq_right, mul_zero]
      intro h'
      exact hy (eq_sub_of_add_eq h'.symm)
    · intro h'
      exact absurd (Finset.mem_univ _) h'

private theorem boundary_sum {d L m : ℕ} [NeZero L] (hL : L = 4 * m) (S : Finset (Site d L)) :
    bondBoundary d L S = ∑ i : Fin d, ∑ x : Site d L,
      (if (x ∈ S ↔ x + Pi.single i 1 ∈ S) then 0 else 1) := by
  have h1 : bondBoundary d L S = ∑ x : Site d L, ∑ y : Site d L,
      ((if x ∈ S then 1 else 0) * (if y ∈ S then 0 else 1)) *
        (if (torusGraph d L).Adj x y then 1 else 0) := by
    have h0 : bondBoundary d L S = ((Finset.univ : Finset (Site d L × Site d L)).filter
        fun q => (q.1 ∈ S ∧ ¬ q.2 ∈ S) ∧ (torusGraph d L).Adj q.1 q.2).card := by
      unfold bondBoundary
      congr 1
      ext q
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
      exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
    rw [h0, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases a : x ∈ S <;> by_cases b : y ∈ S <;>
      by_cases c : (torusGraph d L).Adj x y <;> simp [a, b, c]
  rw [h1, Finset.sum_congr rfl fun x _ => sum_adj hL x
    (fun y => (if x ∈ S then 1 else 0) * (if y ∈ S then 0 else 1)), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_add_distrib]
  have h2 : ∑ x : Site d L,
      (if x ∈ S then 1 else 0) * (if x - Pi.single i 1 ∈ S then 0 else 1) =
      ∑ x : Site d L, (if x + Pi.single i 1 ∈ S then 1 else 0) * (if x ∈ S then 0 else 1) := by
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : Site d L))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Equiv.coe_addRight, add_sub_cancel_right]
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases a : x ∈ S <;> by_cases b : x + Pi.single i 1 ∈ S <;> simp [a, b]

/-- Summing the number of singly occupied two-site blocks over all `d` directions and both
parities `p : Fin 2` yields the exact bond boundary `b(S)`. -/
theorem sum_block_boundary_eq (d L : ℕ) [NeZero L] (hd : 1 ≤ d) (hL : 4 ∣ L)
    (S : Finset (Site d L)) :
    ∑ j : Fin d, ∑ p : Fin 2,
      ((blockHeads d L j p).filter fun q => (blockContent d L j p S q).card = 1).card =
      bondBoundary d L S := by
  obtain ⟨m, hm⟩ := hL
  rw [boundary_sum hm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ p : Fin 2,
      ((blockHeads d L j p).filter fun q => (blockContent d L j p S q).card = 1).card =
      ∑ x : Site d L, if (x j - (p.val : ZMod L)).val % 2 = 0 then
        (if (x ∈ S ↔ x + Pi.single j 1 ∈ S) then 0 else 1) else 0 := by
    intro p
    have h3 : blockHeads d L j p =
      Finset.univ.filter fun q : Site d L => (q j - (p.val : ZMod L)).val % 2 = 0 := rfl
    rw [Finset.card_filter, h3, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [content_card]
    by_cases a : x ∈ S <;> by_cases b : x + Pi.single j 1 ∈ S <;> simp [a, b]
  rw [Fin.sum_univ_two, h, h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e0 : (((0 : Fin 2).val : ℕ) : ZMod L) = 0 := Nat.cast_zero
  have e1 : (((1 : Fin 2).val : ℕ) : ZMod L) = 1 := Nat.cast_one
  rw [e0, e1, sub_zero]
  have h4 := aux_pred hm (x j) 0
  rw [sub_zero, sub_zero] at h4
  by_cases a : (x j).val % 2 = 0
  · have a' : ¬ (x j - 1).val % 2 = 0 := by omega
    rw [ite_eq_left a, ite_eq_right a', add_zero]
  · have a' : (x j - 1).val % 2 = 0 := by omega
    rw [ite_eq_right a, ite_eq_left a', zero_add]

/-- `blockPattern d L j p ∅ = ∅`. -/
theorem blockPattern_empty (d L : ℕ) [NeZero L] (j : Fin d) (p : Fin 2) :
    blockPattern d L j p ∅ = ∅ := by
  ext x
  rw [mem_pattern]
  exact ⟨fun h => absurd h (Finset.notMem_empty _), fun h => absurd h (Finset.notMem_empty _)⟩

/-- `blockPattern d L j p Finset.univ = Finset.univ`. -/
theorem blockPattern_univ (d L : ℕ) [NeZero L] (j : Fin d) (p : Fin 2) :
    blockPattern d L j p Finset.univ = Finset.univ := by
  ext x
  rw [mem_pattern]
  exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩

private theorem mem_pattern_single {d L : ℕ} [NeZero L] {j : Fin d} {p b : Fin 2}
    {x : Site d L} : x ∈ blockPattern d L j p {b} ↔
      ((x j - (p.val : ZMod L)).val / 2 + (x j - (p.val : ZMod L)).val % 2) % 2 = b.val := by
  rw [mem_pattern, Finset.mem_singleton, Fin.ext_iff]
  rfl

/-- For a one-site block content `{b}`, `S_{b}` occupies half the lattice (`2 |S_{b}| = L^d`)
and every site in `S_{b}` has exactly `2 d - 1` nearest neighbors in `S_{b}`. -/
theorem blockPattern_singleton_card_and_deg (d L : ℕ) [NeZero L] (hd : 1 ≤ d) (hL : 4 ∣ L)
    (j : Fin d) (p : Fin 2) (b : Fin 2) :
    2 * (blockPattern d L j p {b}).card = L ^ d ∧
    ∀ x ∈ blockPattern d L j p {b},
      ((blockPattern d L j p {b}).filter fun y => (torusGraph d L).Adj x y).card = 2 * d - 1 := by
  obtain ⟨m, hm⟩ := hL
  have hb := b.isLt
  constructor
  · have h1 : (blockPattern d L j p {b}).card =
        ∑ x : Site d L, if x ∈ blockPattern d L j p {b} then 0 else 1 := by
      rw [card_eq_sum, ← Equiv.sum_comp (Equiv.addRight (Pi.single j 1 + Pi.single j 1 : Site d L))]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h : x + (Pi.single j 1 + Pi.single j 1) ∈ blockPattern d L j p {b} ↔
          ¬ x ∈ blockPattern d L j p {b} := by
        rw [← add_assoc, mem_pattern_single, mem_pattern_single, add_single_same, add_single_same]
        have a1 := aux_succ hm (x j) (p.val : ZMod L)
        have a2 := aux_succ hm (x j + 1) (p.val : ZMod L)
        omega
      show (if x + (Pi.single j 1 + Pi.single j 1) ∈ blockPattern d L j p {b} then 1 else 0) = _
      by_cases a : x ∈ blockPattern d L j p {b}
      · rw [ite_eq_left a, ite_eq_right (fun h' => h.1 h' a)]
      · rw [ite_eq_right a, ite_eq_left (h.2 a)]
    have h2 : (blockPattern d L j p {b}).card + (blockPattern d L j p {b}).card = L ^ d := by
      nth_rewrite 2 [h1]
      rw [card_eq_sum, ← Finset.sum_add_distrib, ← card_site, ← Finset.card_univ,
        Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases a : x ∈ blockPattern d L j p {b}
      · rw [ite_eq_left a, ite_eq_left a]
      · rw [ite_eq_right a, ite_eq_right a]
    omega
  · intro x hx
    have h1 : ((blockPattern d L j p {b}).filter fun y => (torusGraph d L).Adj x y).card =
        ∑ y : Site d L, (if y ∈ blockPattern d L j p {b} then 1 else 0) *
          (if (torusGraph d L).Adj x y then 1 else 0) := by
      rw [card_eq_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases a : y ∈ blockPattern d L j p {b} <;>
        by_cases c : (torusGraph d L).Adj x y <;> simp [a, c]
    rw [h1, sum_adj hm x (fun y => if y ∈ blockPattern d L j p {b} then 1 else 0)]
    have h2 : ∑ i : Fin d, (((if x + Pi.single i 1 ∈ blockPattern d L j p {b} then 1 else 0) +
        (if x - Pi.single i 1 ∈ blockPattern d L j p {b} then 1 else 0)) +
          (if i = j then 1 else 0)) = ∑ _i : Fin d, 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = j
      · subst hi
        rw [ite_eq_left rfl]
        have hx' := mem_pattern_single.1 hx
        have a1 := aux_succ hm (x i) (p.val : ZMod L)
        have a2 := aux_pred hm (x i) (p.val : ZMod L)
        have h3 : x + Pi.single i 1 ∈ blockPattern d L i p {b} ↔
            ¬ x - Pi.single i 1 ∈ blockPattern d L i p {b} := by
          rw [mem_pattern_single, mem_pattern_single, add_single_same, sub_single_same]
          omega
        by_cases a : x - Pi.single i 1 ∈ blockPattern d L i p {b}
        · rw [ite_eq_left a, ite_eq_right (fun h' => h3.1 h' a)]
        · rw [ite_eq_right a, ite_eq_left (h3.2 a)]
      · have h3 : x + Pi.single i 1 ∈ blockPattern d L j p {b} := by
          rw [mem_pattern_single, add_single_ne _ (Ne.symm hi)]
          exact mem_pattern_single.1 hx
        have h4 : x - Pi.single i 1 ∈ blockPattern d L j p {b} := by
          rw [mem_pattern_single, sub_single_ne _ (Ne.symm hi)]
          exact mem_pattern_single.1 hx
        rw [ite_eq_left h3, ite_eq_left h4, ite_eq_right hi]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    omega

end StrongExchangeTJ

end
