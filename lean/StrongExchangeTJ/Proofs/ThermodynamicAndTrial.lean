-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import StrongExchangeTJ.Defs.All
public import StrongExchangeTJ.Proofs.AndersonAndDimer
public import StrongExchangeTJ.Proofs.SpinDefs

/-! # Aut(Λ)-Averaged Trial Bound (Corollary 1.2 eq. (2.1)) and Thermodynamic Limit of `a_L` -/

@[expose] public section

noncomputable section

namespace StrongExchangeTJ

open scoped BigOperators InnerProductSpace

private abbrev FullSite (d L : ℕ) [NeZero L] : Finset (Site d L) := Finset.univ

/-! ### Part 1: Basic `spinSinglet` and `spinExchangeOp` identities and bounds -/

private theorem swapSpin_apply {V : Type*} [DecidableEq V] (x y : V) (σ : V → Fin 2) (v : V) :
    swapSpin x y σ v = if v = y then σ x else if v = x then σ y else σ v := by
  simp only [swapSpin, Function.update_apply]

private theorem swapSpin_symm {V : Type*} [DecidableEq V] (x y : V) (σ : V → Fin 2) :
    swapSpin x y σ = swapSpin y x σ := by
  funext v
  rw [swapSpin_apply, swapSpin_apply]
  by_cases h1 : v = y
  · by_cases h2 : v = x
    · rw [ite_eq_left h1, ite_eq_left h2, ← h1, ← h2]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1]
  · by_cases h2 : v = x
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1]

private theorem swapSpin_invol {V : Type*} [DecidableEq V] {x y : V} (hxy : x ≠ y) :
    Function.Involutive (swapSpin x y) := by
  intro σ
  funext v
  have hx : swapSpin x y σ x = σ y := by
    rw [swapSpin_apply, ite_eq_right hxy, ite_eq_left rfl]
  have hy : swapSpin x y σ y = σ x := by
    rw [swapSpin_apply, ite_eq_left rfl]
  rw [swapSpin_apply, hx, hy]
  by_cases h1 : v = y
  · rw [ite_eq_left h1, h1]
  · rw [ite_eq_right h1]
    by_cases h2 : v = x
    · rw [ite_eq_left h2, h2]
    · rw [ite_eq_right h2, swapSpin_apply, ite_eq_right h1, ite_eq_right h2]

private theorem spinSinglet_symm {V : Type*} [Fintype V] [DecidableEq V] (x y : V) :
    spinSinglet x y = spinSinglet y x := by
  ext φ σ
  change (if σ x = σ y then 0 else (1 / 2 : ℂ) * (φ σ - φ (swapSpin x y σ))) =
    (if σ y = σ x then 0 else (1 / 2 : ℂ) * (φ σ - φ (swapSpin y x σ)))
  by_cases h : σ x = σ y
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), swapSpin_symm]

private theorem inner_re_eq (a b : ℂ) : (⟪a, b⟫_ℂ).re = a.re * b.re + a.im * b.im := by
  rw [RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem spinSinglet_inner_re_eq {V : Type*} [Fintype V] [DecidableEq V]
    {x y : V} (hxy : x ≠ y) (φ : SpinVec V) :
    (⟪φ, spinSinglet x y φ⟫_ℂ).re =
      (1 / 4 : ℝ) * ∑ σ : V → Fin 2,
        if σ x = σ y then 0 else ‖φ σ - φ (swapSpin x y σ)‖ ^ 2 := by
  let f : (V → Fin 2) → ℝ := fun σ =>
    if σ x = σ y then 0 else (1 / 2 : ℝ) * (⟪φ σ, φ σ - φ (swapSpin x y σ)⟫_ℂ).re
  have hf_sum : (⟪φ, spinSinglet x y φ⟫_ℂ).re = ∑ σ : V → Fin 2, f σ := by
    rw [PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change (⟪φ σ, if σ x = σ y then (0 : ℂ) else (1 / 2 : ℂ) * (φ σ - φ (swapSpin x y σ))⟫_ℂ).re =
      f σ
    dsimp only [f]
    split_ifs with h
    · simp
    · have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [← smul_eq_mul, hhalf, inner_smul_right, Complex.re_ofReal_mul]
  let e : (V → Fin 2) ≃ (V → Fin 2) := (swapSpin_invol hxy).toPerm (swapSpin x y)
  have he_sum : ∑ σ : V → Fin 2, f (swapSpin x y σ) = ∑ σ : V → Fin 2, f σ :=
    Fintype.sum_equiv e (fun σ => f (swapSpin x y σ)) f (fun _ => rfl)
  have h2 : 2 * (∑ σ : V → Fin 2, f σ) =
      ∑ σ : V → Fin 2, (f σ + f (swapSpin x y σ)) := by
    rw [Finset.sum_add_distrib, he_sum]; ring
  have hpair : ∀ σ : V → Fin 2,
      f σ + f (swapSpin x y σ) =
        (1 / 2 : ℝ) * (if σ x = σ y then 0 else ‖φ σ - φ (swapSpin x y σ)‖ ^ 2) := by
    intro σ
    have hx : swapSpin x y σ x = σ y := by
      rw [swapSpin_apply, ite_eq_right hxy, ite_eq_left rfl]
    have hy : swapSpin x y σ y = σ x := by
      rw [swapSpin_apply, ite_eq_left rfl]
    have hsw : swapSpin x y (swapSpin x y σ) = σ := swapSpin_invol hxy σ
    dsimp only [f]
    rw [hx, hy, hsw]
    by_cases h : σ x = σ y
    · rw [ite_eq_left h, ite_eq_left h.symm, ite_eq_left h]; ring
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ite_eq_right h]
      rw [inner_re_eq, inner_re_eq, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]
      ring
  rw [hf_sum]
  have hsum : ∑ σ : V → Fin 2, (f σ + f (swapSpin x y σ)) =
      (1 / 2 : ℝ) * ∑ σ : V → Fin 2,
        if σ x = σ y then 0 else ‖φ σ - φ (swapSpin x y σ)‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun σ _ => hpair σ, ← Finset.mul_sum]
  linarith

private theorem spinSinglet_inner_re_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {x y : V} (hxy : x ≠ y) (φ : SpinVec V) :
    0 ≤ (⟪φ, spinSinglet x y φ⟫_ℂ).re := by
  rw [spinSinglet_inner_re_eq hxy]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun σ _ => ?_)
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

private theorem spinSinglet_inner_re_le_norm_sq {V : Type*} [Fintype V] [DecidableEq V]
    {x y : V} (hxy : x ≠ y) (φ : SpinVec V) :
    (⟪φ, spinSinglet x y φ⟫_ℂ).re ≤ ‖φ‖ ^ 2 := by
  rw [spinSinglet_inner_re_eq hxy]
  have hpt : ∀ σ : V → Fin 2,
      (if σ x = σ y then (0 : ℝ) else ‖φ σ - φ (swapSpin x y σ)‖ ^ 2) ≤
        2 * (‖φ σ‖ ^ 2 + ‖φ (swapSpin x y σ)‖ ^ 2) := by
    intro σ
    split_ifs
    · positivity
    · have h1 : ‖φ σ - φ (swapSpin x y σ)‖ ^ 2 + ‖φ σ + φ (swapSpin x y σ)‖ ^ 2 =
          2 * (‖φ σ‖ ^ 2 + ‖φ (swapSpin x y σ)‖ ^ 2) := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.add_re, Complex.add_im]
        ring
      linarith [sq_nonneg ‖φ σ + φ (swapSpin x y σ)‖]
  have hsum := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => hpt σ
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  let e : (V → Fin 2) ≃ (V → Fin 2) := (swapSpin_invol hxy).toPerm (swapSpin x y)
  have he : ∑ σ : V → Fin 2, ‖φ (swapSpin x y σ)‖ ^ 2 = ∑ σ : V → Fin 2, ‖φ σ‖ ^ 2 :=
    Fintype.sum_equiv e (fun σ => ‖φ (swapSpin x y σ)‖ ^ 2) (fun σ => ‖φ σ‖ ^ 2) (fun _ => rfl)
  rw [he, ← EuclideanSpace.norm_sq_eq] at hsum
  linarith

private theorem spinExchangeOp_inner_re (d L : ℕ) [NeZero L] (S : Finset (Site d L))
    (φ : SpinVec S) :
    (⟪φ, spinExchangeOp d L S φ⟫_ℂ).re =
      (1 / 2 : ℝ) * ∑ x : S, ∑ y : S,
        if (torusGraph d L).Adj x.1 y.1 then (⟪φ, spinSinglet x y φ⟫_ℂ).re else 0 := by
  unfold spinExchangeOp
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [LinearMap.smul_apply, hhalf, inner_smul_right, Complex.re_ofReal_mul]
  congr 1
  simp only [LinearMap.sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rfl
  · simp

private theorem spinExchangeOp_inner_re_nonneg (d L : ℕ) [NeZero L] (S : Finset (Site d L))
    (φ : SpinVec S) : 0 ≤ (⟪φ, spinExchangeOp d L S φ⟫_ℂ).re := by
  rw [spinExchangeOp_inner_re]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
  split_ifs with h
  · exact spinSinglet_inner_re_nonneg (fun hxy => h.1 (congrArg Subtype.val hxy)) φ
  · exact le_rfl

private theorem spinExchangeOp_inner_re_le_card_sq (d L : ℕ) [NeZero L] (S : Finset (Site d L))
    (φ : SpinVec S) :
    (⟪φ, spinExchangeOp d L S φ⟫_ℂ).re ≤
      (1 / 2 : ℝ) * ((S.card : ℝ) ^ 2) * ‖φ‖ ^ 2 := by
  rw [spinExchangeOp_inner_re]
  have hsum : (∑ x : S, ∑ y : S,
      if (torusGraph d L).Adj x.1 y.1 then (⟪φ, spinSinglet x y φ⟫_ℂ).re else 0) ≤
      ∑ _x : S, ∑ _y : S, ‖φ‖ ^ 2 := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    split_ifs with h
    · exact spinSinglet_inner_re_le_norm_sq (fun hxy => h.1 (congrArg Subtype.val hxy)) φ
    · positivity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hsum
  nlinarith

private theorem exists_unit_spinVec {V : Type*} [Fintype V] [DecidableEq V] :
    ∃ φ : SpinVec V, ‖φ‖ = 1 := by
  let σ₀ : V → Fin 2 := fun _ => 0
  let φ : SpinVec V := WithLp.toLp 2 (fun σ => if σ = σ₀ then (1 : ℂ) else 0)
  refine ⟨φ, ?_⟩
  have hsq : ‖φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpt : ∀ σ : V → Fin 2, ‖φ σ‖ ^ 2 = if σ = σ₀ then (1 : ℝ) else 0 := by
      intro σ
      change ‖if σ = σ₀ then (1 : ℂ) else 0‖ ^ 2 = if σ = σ₀ then 1 else 0
      split_ifs <;> simp
    simp [hpt]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg φ) two_ne_zero).mp hsq

private theorem spinExchangeMax_nonempty (d L : ℕ) [NeZero L] (S : Finset (Site d L)) :
    {r : ℝ | ∃ φ : SpinVec S, ‖φ‖ = 1 ∧ r = (⟪φ, spinExchangeOp d L S φ⟫_ℂ).re}.Nonempty := by
  obtain ⟨φ, hφ⟩ := exists_unit_spinVec (V := S)
  exact ⟨(⟪φ, spinExchangeOp d L S φ⟫_ℂ).re, φ, hφ, rfl⟩

private theorem spinExchangeMax_bddAbove (d L : ℕ) [NeZero L] (S : Finset (Site d L)) :
    BddAbove {r : ℝ | ∃ φ : SpinVec S, ‖φ‖ = 1 ∧ r = (⟪φ, spinExchangeOp d L S φ⟫_ℂ).re} := by
  refine ⟨(1 / 2 : ℝ) * ((S.card : ℝ) ^ 2), ?_⟩
  rintro r ⟨φ, hφ, rfl⟩
  have h := spinExchangeOp_inner_re_le_card_sq d L S φ
  rw [hφ, one_pow, mul_one] at h
  exact h

private theorem le_spinExchangeMax (d L : ℕ) [NeZero L] (S : Finset (Site d L))
    {φ : SpinVec S} (hφ : ‖φ‖ = 1) :
    (⟪φ, spinExchangeOp d L S φ⟫_ℂ).re ≤ spinExchangeMax d L S :=
  le_csSup (spinExchangeMax_bddAbove d L S) ⟨φ, hφ, rfl⟩

private theorem spinExchangeMax_nonneg (d L : ℕ) [NeZero L] (S : Finset (Site d L)) :
    0 ≤ spinExchangeMax d L S := by
  obtain ⟨φ, hφ⟩ := exists_unit_spinVec (V := S)
  exact (spinExchangeOp_inner_re_nonneg d L S φ).trans (le_spinExchangeMax d L S hφ)

private theorem spinExchangeOp_le_max_mul_norm_sq (d L : ℕ) [NeZero L] (S : Finset (Site d L))
    (φ : SpinVec S) :
    (⟪φ, spinExchangeOp d L S φ⟫_ℂ).re ≤ spinExchangeMax d L S * ‖φ‖ ^ 2 := by
  by_cases h0 : φ = 0
  · subst h0; simp
  · have hn : 0 < ‖φ‖ := norm_pos_iff.mpr h0
    let c : ℝ := ‖φ‖⁻¹
    let ψ : SpinVec S := (c : ℂ) • φ
    have hψ : ‖ψ‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
        inv_mul_cancel₀ hn.ne']
    have hle := le_spinExchangeMax d L S hψ
    have hsc : (⟪ψ, spinExchangeOp d L S ψ⟫_ℂ).re =
        (c ^ 2) * (⟪φ, spinExchangeOp d L S φ⟫_ℂ).re := by
      dsimp only [ψ]
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]
    rw [hsc] at hle
    have hpos : 0 < ‖φ‖ ^ 2 := sq_pos_of_pos hn
    have hmul := mul_le_mul_of_nonneg_left hle hpos.le
    have hcancel : ‖φ‖ ^ 2 * (c ^ 2 * (⟪φ, spinExchangeOp d L S φ⟫_ℂ).re) =
        (⟪φ, spinExchangeOp d L S φ⟫_ℂ).re := by
      dsimp only [c]
      field_simp [hn.ne']
    linarith

private theorem exists_unit_near_spinExchangeMax (d L : ℕ) [NeZero L] (S : Finset (Site d L))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : SpinVec S, ‖φ‖ = 1 ∧
      spinExchangeMax d L S - ε < (⟪φ, spinExchangeOp d L S φ⟫_ℂ).re := by
  have hlt : spinExchangeMax d L S - ε < spinExchangeMax d L S := by linarith
  obtain ⟨r, ⟨φ, hφ, rfl⟩, hr⟩ :=
    (lt_csSup_iff (spinExchangeMax_bddAbove d L S) (spinExchangeMax_nonempty d L S)).mp hlt
  exact ⟨φ, hφ, hr⟩

/-! ### Part 2: Torus geometry helpers (`4 ∣ L`) -/

private theorem four_le_of_dvd {L : ℕ} [NeZero L] (hL : 4 ∣ L) : 4 ≤ L := by
  have hpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  exact Nat.le_of_dvd hpos hL

private theorem one_ne_zero_zmod {L : ℕ} [NeZero L] (hL : 4 ∣ L) : (1 : ZMod L) ≠ 0 := by
  have h4 : 4 ≤ L := four_le_of_dvd hL
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv
  omega

private theorem one_ne_neg_one_zmod {L : ℕ} [NeZero L] (hL : 4 ∣ L) :
    (1 : ZMod L) ≠ (-1 : ZMod L) := by
  have h4 : 4 ≤ L := four_le_of_dvd hL
  intro h
  have h2 : ((2 : ℕ) : ZMod L) = 0 := by
    have h11 : (1 : ZMod L) + 1 = 0 := by
      calc (1 : ZMod L) + 1 = (-1 : ZMod L) + 1 := by rw [← h]
        _ = 0 := neg_add_cancel 1
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one]
    exact h11
  have hv := congrArg ZMod.val h2
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
  omega

private theorem torus_adj_iff (d L : ℕ) [NeZero L] (hL : 4 ∣ L) (x y : Site d L) :
    (torusGraph d L).Adj x y ↔
      ∃ j : Fin d, y = x + Pi.single j 1 ∨ y = x - Pi.single j 1 := by
  constructor
  · rintro ⟨_, j, h | h⟩
    · exact ⟨j, Or.inl h⟩
    · exact ⟨j, Or.inr (eq_sub_of_add_eq h.symm)⟩
  · rintro ⟨j, h | h⟩
    · refine ⟨?_, j, Or.inl h⟩
      intro heq
      have h0 : (Pi.single j (1 : ZMod L) : Site d L) j = 0 := by
        have := congrFun (h.symm.trans heq.symm) j
        simpa using this
      rw [Pi.single_eq_same] at h0
      exact one_ne_zero_zmod hL h0
    · refine ⟨?_, j, Or.inr (by rw [h, sub_add_cancel])⟩
      intro heq
      have h0 : (Pi.single j (1 : ZMod L) : Site d L) j = 0 := by
        have h' : x - Pi.single j 1 = x := h.symm.trans heq.symm
        have := congrFun h' j
        simp only [Pi.sub_apply, Pi.single_eq_same] at this
        have : (1 : ZMod L) = 0 := sub_eq_self.mp this
        simpa using this
      rw [Pi.single_eq_same] at h0
      exact one_ne_zero_zmod hL h0

private theorem torus_neighbor_sum {d L : ℕ} [NeZero L] (hL : 4 ∣ L)
    (x : Site d L) (f : Site d L → ℝ) :
    (∑ y : Site d L, if (torusGraph d L).Adj x y then f y else 0) =
      (∑ j : Fin d, f (x + Pi.single j 1)) + (∑ j : Fin d, f (x - Pi.single j 1)) := by
  let g : Fin d ⊕ Fin d → Site d L := fun s =>
    match s with
    | Sum.inl j => x + Pi.single j 1
    | Sum.inr j => x - Pi.single j 1
  have hginj : Function.Injective g := by
    have h10 := one_ne_zero_zmod hL
    have h1n := one_ne_neg_one_zmod hL
    rintro (j | j) (k | k) h
    · dsimp only [g] at h
      have h' : (Pi.single j (1 : ZMod L) : Site d L) = Pi.single k 1 := add_left_cancel h
      by_contra hne
      have hj : j ≠ k := fun heq => hne (congrArg Sum.inl heq)
      have := congrFun h' j
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hj] at this
      exact h10 this
    · dsimp only [g] at h
      by_cases hjk : j = k
      · subst hjk
        have := congrFun h j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at this
        have : (1 : ZMod L) = -1 := by
          exact add_left_cancel (a := x j) (b := (1 : ZMod L)) (c := -1)
            (by simpa [sub_eq_add_neg] using this)
        exact absurd this h1n
      · have := congrFun h j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjk,
          sub_zero] at this
        exact absurd (add_left_cancel (a := x j) (b := (1 : ZMod L)) (c := 0)
          (by simpa using this)) h10
    · dsimp only [g] at h
      by_cases hjk : j = k
      · subst hjk
        have := congrFun h j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at this
        have : (1 : ZMod L) = -1 :=
          (add_left_cancel (a := x j) (b := -1) (c := (1 : ZMod L))
            (by simpa [sub_eq_add_neg] using this)).symm
        exact absurd this h1n
      · have := congrFun h k
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (Ne.symm hjk), sub_zero] at this
        exact absurd (add_left_cancel (a := x k) (b := 0) (c := (1 : ZMod L))
          (by simpa using this)).symm h10
    · dsimp only [g] at h
      have h' : (Pi.single j (1 : ZMod L) : Site d L) = Pi.single k 1 := by
        have := sub_eq_sub_iff_add_eq_add.mp h
        have h2 := congrArg (fun u => u - x) this
        simpa [add_comm] using h2.symm
      by_contra hne
      have hj : j ≠ k := fun heq => hne (congrArg Sum.inr heq)
      have := congrFun h' j
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hj] at this
      exact h10 this
  have hfilt : (Finset.univ.filter fun y : Site d L => (torusGraph d L).Adj x y) =
      Finset.univ.image g := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      torus_adj_iff d L hL]
    constructor
    · rintro ⟨j, h | h⟩
      · exact ⟨Sum.inl j, h.symm⟩
      · exact ⟨Sum.inr j, h.symm⟩
    · rintro ⟨(j | j), rfl⟩
      · exact ⟨j, Or.inl rfl⟩
      · exact ⟨j, Or.inr rfl⟩
  rw [← Finset.sum_filter, hfilt, Finset.sum_image (fun a _ b _ h => hginj h),
    Fintype.sum_sum_type]

private theorem torus_symm_edge_sum {d L : ℕ} [NeZero L] (hL : 4 ∣ L)
    (F : Site d L → Site d L → ℝ) (hF : ∀ x y, F x y = F y x) :
    (1 / 2 : ℝ) * ∑ x : Site d L, ∑ y : Site d L,
      (if (torusGraph d L).Adj x y then F x y else 0) =
      ∑ x : Site d L, ∑ j : Fin d, F x (x + Pi.single j 1) := by
  have h1 : ∀ x : Site d L,
      (∑ y : Site d L, if (torusGraph d L).Adj x y then F x y else 0) =
        (∑ j : Fin d, F x (x + Pi.single j 1)) + (∑ j : Fin d, F x (x - Pi.single j 1)) :=
    fun x => torus_neighbor_sum hL x (F x)
  simp_rw [h1]
  rw [Finset.sum_add_distrib]
  have h2 : ∑ x : Site d L, ∑ j : Fin d, F x (x - Pi.single j 1) =
      ∑ x : Site d L, ∑ j : Fin d, F x (x + Pi.single j 1) := by
    calc ∑ x : Site d L, ∑ j : Fin d, F x (x - Pi.single j 1)
        = ∑ j : Fin d, ∑ x : Site d L, F x (x - Pi.single j 1) := Finset.sum_comm
      _ = ∑ j : Fin d, ∑ x : Site d L, F x (x + Pi.single j 1) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Fintype.sum_equiv (Equiv.subRight (Pi.single j (1 : ZMod L))) _ _ fun x => ?_
          change F x (x - Pi.single j 1) =
            F (x - Pi.single j 1) ((x - Pi.single j 1) + Pi.single j 1)
          rw [sub_add_cancel, hF]
      _ = ∑ x : Site d L, ∑ j : Fin d, F x (x + Pi.single j 1) := Finset.sum_comm
  rw [h2]
  ring

private theorem torus_degree {d L : ℕ} [NeZero L] (hL : 4 ∣ L) (x : Site d L) :
    (Finset.univ.filter fun y : Site d L => (torusGraph d L).Adj x y).card = 2 * d := by
  have h := torus_neighbor_sum hL x (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have h' : ((Finset.univ.filter fun y : Site d L => (torusGraph d L).Adj x y).card : ℝ) =
      ((2 * d : ℕ) : ℝ) := by
    rw [← Finset.sum_filter] at h
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    push_cast
    linarith
  exact_mod_cast h'

private theorem interior_directed_edges_card {d L : ℕ} [NeZero L] (hL : 4 ∣ L)
    (S : Finset (Site d L)) :
    (∑ x : S, ∑ y : S, if (torusGraph d L).Adj x.1 y.1 then (1 : ℝ) else 0) =
      2 * (d : ℝ) * (S.card : ℝ) - (bondBoundary d L S : ℝ) := by
  have hsplit : ∀ x ∈ S,
      (∑ y ∈ S, if (torusGraph d L).Adj x y then (1 : ℝ) else 0) +
        (∑ y ∈ Sᶜ, if (torusGraph d L).Adj x y then (1 : ℝ) else 0) = 2 * (d : ℝ) := by
    intro x _
    have hdisj : Disjoint S Sᶜ := disjoint_compl_right
    rw [← Finset.sum_union hdisj, Finset.union_compl, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, torus_degree hL x]
    push_cast; ring
  have hsum : (∑ x ∈ S, ∑ y ∈ S, if (torusGraph d L).Adj x y then (1 : ℝ) else 0) +
      (∑ x ∈ S, ∑ y ∈ Sᶜ, if (torusGraph d L).Adj x y then (1 : ℝ) else 0) =
      2 * (d : ℝ) * (S.card : ℝ) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hsplit]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have hbd : (∑ x ∈ S, ∑ y ∈ Sᶜ, if (torusGraph d L).Adj x y then (1 : ℝ) else 0) =
      (bondBoundary d L S : ℝ) := by
    unfold bondBoundary
    rw [← Finset.sum_product', ← Finset.sum_filter]
    simp
  have hint : (∑ x : S, ∑ y : S, if (torusGraph d L).Adj x.1 y.1 then (1 : ℝ) else 0) =
      ∑ x ∈ S, ∑ y ∈ S, if (torusGraph d L).Adj x y then (1 : ℝ) else 0 := by
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_attach S]
    rfl
  linarith

/-! ### Part 3: Proof of `spin_trial_lower_bound` via `Site d L × Fin d` averaging -/

private theorem restrict_exchange_le {d L : ℕ} [NeZero L] (S : Finset (Site d L))
    (ψ : SpinVec (FullSite d L)) (hψ : ‖ψ‖ = 1) :
    (1 / 2 : ℝ) * ∑ x : S, ∑ y : S,
      (if (torusGraph d L).Adj x.1 y.1 then
        (⟪ψ, spinSinglet (⟨x.1, Finset.mem_univ _⟩ : FullSite d L)
          ⟨y.1, Finset.mem_univ _⟩ ψ⟫_ℂ).re else 0) ≤
      spinExchangeMax d L S := by
  let Sc := {x : Site d L // x ∉ S}
  let combine : (S → Fin 2) × (Sc → Fin 2) → (FullSite d L → Fin 2) :=
    fun p x => if h : x.1 ∈ S then p.1 ⟨x.1, h⟩ else p.2 ⟨x.1, h⟩
  let split : (FullSite d L → Fin 2) → (S → Fin 2) × (Sc → Fin 2) :=
    fun σ => (fun x => σ ⟨x.1, Finset.mem_univ _⟩, fun x => σ ⟨x.1, Finset.mem_univ _⟩)
  let eCfg : (FullSite d L → Fin 2) ≃ (S → Fin 2) × (Sc → Fin 2) :=
    { toFun := split
      invFun := combine
      left_inv := fun σ => by
        funext x
        dsimp only [combine, split]
        split_ifs <;> rfl
      right_inv := fun ⟨ξ, η⟩ => by
        ext x
        · dsimp only [combine, split]
          rw [dite_eq_left x.2]
        · dsimp only [combine, split]
          rw [dite_eq_right x.2] }
  let slice : (Sc → Fin 2) → SpinVec S := fun η =>
    WithLp.toLp 2 (fun ξ => ψ (combine (ξ, η)))
  have hnorm : ∑ η : Sc → Fin 2, ‖slice η‖ ^ 2 = 1 := by
    have h1 : ∑ η : Sc → Fin 2, ‖slice η‖ ^ 2 = ∑ σ : FullSite d L → Fin 2, ‖ψ σ‖ ^ 2 := by
      simp_rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv eCfg (fun σ => ‖ψ σ‖ ^ 2)
        (fun p => ‖slice p.2 p.1‖ ^ 2) (fun σ => by
          have hcomb : combine (split σ) = σ := eCfg.left_inv σ
          change ‖ψ σ‖ ^ 2 = ‖ψ (combine (split σ))‖ ^ 2
          rw [hcomb])).symm
    rw [h1, ← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  have hsing : ∀ x y : S, x ≠ y →
      ∑ η : Sc → Fin 2, (⟪slice η, spinSinglet x y (slice η)⟫_ℂ).re =
        (⟪ψ, spinSinglet (⟨x.1, Finset.mem_univ _⟩ : FullSite d L)
          ⟨y.1, Finset.mem_univ _⟩ ψ⟫_ℂ).re := by
    intro x y hxy
    have hxy' : (⟨x.1, Finset.mem_univ _⟩ : FullSite d L) ≠
        ⟨y.1, Finset.mem_univ _⟩ := fun h => hxy (Subtype.ext (congrArg (fun z : FullSite d L => z.1) h))
    rw [spinSinglet_inner_re_eq hxy']
    simp_rw [spinSinglet_inner_re_eq hxy, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv eCfg _ _ fun σ => ?_).symm
    have hcomb : combine (split σ) = σ := eCfg.left_inv σ
    have hsw : combine (swapSpin x y (split σ).1, (split σ).2) =
        swapSpin (⟨x.1, Finset.mem_univ _⟩ : FullSite d L) ⟨y.1, Finset.mem_univ _⟩ σ := by
      funext z
      dsimp only [combine, split]
      rw [swapSpin_apply]
      by_cases hz : z.1 ∈ S
      · rw [dite_eq_left hz, swapSpin_apply]
        by_cases hzy : z.1 = y.1
        · have hz1 : (⟨z.1, hz⟩ : S) = y := Subtype.ext hzy
          have hz2 : z = (⟨y.1, Finset.mem_univ _⟩ : FullSite d L) := Subtype.ext hzy
          rw [ite_eq_left hz1, ite_eq_left hz2]
        · have hz1 : (⟨z.1, hz⟩ : S) ≠ y := fun h => hzy (congrArg Subtype.val h)
          have hz2 : z ≠ (⟨y.1, Finset.mem_univ _⟩ : FullSite d L) := fun h => hzy (congrArg Subtype.val h)
          rw [ite_eq_right hz1, ite_eq_right hz2]
          by_cases hzx : z.1 = x.1
          · have hz3 : (⟨z.1, hz⟩ : S) = x := Subtype.ext hzx
            have hz4 : z = (⟨x.1, Finset.mem_univ _⟩ : FullSite d L) := Subtype.ext hzx
            rw [ite_eq_left hz3, ite_eq_left hz4]
          · have hz3 : (⟨z.1, hz⟩ : S) ≠ x := fun h => hzx (congrArg Subtype.val h)
            have hz4 : z ≠ (⟨x.1, Finset.mem_univ _⟩ : FullSite d L) := fun h => hzx (congrArg Subtype.val h)
            rw [ite_eq_right hz3, ite_eq_right hz4]
      · rw [dite_eq_right hz]
        have hzy : z ≠ (⟨y.1, Finset.mem_univ _⟩ : FullSite d L) := fun h => hz (h ▸ y.2)
        have hzx : z ≠ (⟨x.1, Finset.mem_univ _⟩ : FullSite d L) := fun h => hz (h ▸ x.2)
        rw [ite_eq_right hzy, ite_eq_right hzx]
    change (if σ ⟨x.1, Finset.mem_univ _⟩ = σ ⟨y.1, Finset.mem_univ _⟩ then (0 : ℝ) else
      ‖ψ σ - ψ (swapSpin (⟨x.1, Finset.mem_univ _⟩ : FullSite d L) ⟨y.1, Finset.mem_univ _⟩ σ)‖ ^ 2) =
      (if (split σ).1 x = (split σ).1 y then 0 else
        ‖ψ (combine (split σ)) - ψ (combine (swapSpin x y (split σ).1, (split σ).2))‖ ^ 2)
    rw [hcomb, hsw]
  have htot : (1 / 2 : ℝ) * ∑ x : S, ∑ y : S,
      (if (torusGraph d L).Adj x.1 y.1 then
        (⟪ψ, spinSinglet (⟨x.1, Finset.mem_univ _⟩ : FullSite d L)
          ⟨y.1, Finset.mem_univ _⟩ ψ⟫_ℂ).re else 0) =
      ∑ η : Sc → Fin 2, (⟪slice η, spinExchangeOp d L S (slice η)⟫_ℂ).re := by
    symm
    simp_rw [spinExchangeOp_inner_re, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hadj : (torusGraph d L).Adj x.1 y.1
    · simp_rw [ite_eq_left hadj]
      exact hsing x y (fun h => hadj.1 (congrArg Subtype.val h))
    · simp [hadj]
  rw [htot]
  calc ∑ η : Sc → Fin 2, (⟪slice η, spinExchangeOp d L S (slice η)⟫_ℂ).re
      ≤ ∑ η : Sc → Fin 2, spinExchangeMax d L S * ‖slice η‖ ^ 2 :=
        Finset.sum_le_sum fun η _ => spinExchangeOp_le_max_mul_norm_sq d L S (slice η)
    _ = spinExchangeMax d L S * ∑ η : Sc → Fin 2, ‖slice η‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = spinExchangeMax d L S := by rw [hnorm, mul_one]

/-- Cyclic shift on `Fin d` for `1 ≤ d`. -/
private def cycShift (d : ℕ) (hd : 1 ≤ d) (r : Fin d) : Fin d ≃ Fin d where
  toFun j := ⟨(j.val + r.val) % d, Nat.mod_lt _ (by omega)⟩
  invFun k := ⟨(k.val + (d - r.val)) % d, Nat.mod_lt _ (by omega)⟩
  left_inv j := by
    apply Fin.ext
    change ((j.val + r.val) % d + (d - r.val)) % d = j.val
    rw [Nat.mod_add_mod]
    have h1 : j.val + r.val + (d - r.val) = j.val + d := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  right_inv k := by
    apply Fin.ext
    change ((k.val + (d - r.val)) % d + r.val) % d = k.val
    rw [Nat.mod_add_mod]
    have h1 : k.val + (d - r.val) + r.val = k.val + d := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

/-- Torus automorphism `(a, r)` acting by coordinate cyclic shift `r` then translation `a`. -/
private def autSite (d L : ℕ) (hd : 1 ≤ d) (a : Site d L) (r : Fin d) :
    Site d L ≃ Site d L where
  toFun x k := x ((cycShift d hd r).symm k) + a k
  invFun y j := y (cycShift d hd r j) - a (cycShift d hd r j)
  left_inv x := by
    funext j
    simp only [Equiv.symm_apply_apply, add_sub_cancel_right]
  right_inv y := by
    funext k
    simp only [Equiv.apply_symm_apply, sub_add_cancel]

private theorem autSite_add_single (d L : ℕ) (hd : 1 ≤ d) (a : Site d L) (r : Fin d)
    (x : Site d L) (j : Fin d) :
    autSite d L hd a r (x + Pi.single j 1) =
      autSite d L hd a r x + Pi.single (cycShift d hd r j) 1 := by
  funext k
  change (x + (Pi.single j (1 : ZMod L) : Site d L)) ((cycShift d hd r).symm k) + a k =
    (x ((cycShift d hd r).symm k) + a k) +
      (Pi.single (cycShift d hd r j) (1 : ZMod L) : Site d L) k
  by_cases h : k = cycShift d hd r j
  · subst h
    simp only [Equiv.symm_apply_apply, Pi.add_apply, Pi.single_eq_same]
    ring
  · have h' : (cycShift d hd r).symm k ≠ j := fun heq =>
      h (by rw [← heq, Equiv.apply_symm_apply])
    simp only [Pi.add_apply, Pi.single_eq_of_ne h', Pi.single_eq_of_ne h, add_zero]

private theorem autSite_pair_bijective (d L : ℕ) (hd : 1 ≤ d) (x : Site d L) (j : Fin d) :
    Function.Bijective (fun g : Site d L × Fin d =>
      (autSite d L hd g.1 g.2 x, cycShift d hd g.2 j)) := by
  let inv : Site d L × Fin d → Site d L × Fin d := fun p =>
    let r : Fin d := ⟨(p.2.val + (d - j.val)) % d, Nat.mod_lt _ (by omega)⟩
    (fun k => p.1 k - x ((cycShift d hd r).symm k), r)
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · rintro ⟨a, r⟩
    apply Prod.ext
    · funext k
      dsimp only [inv, autSite]
      have hr : (⟨((cycShift d hd r j).val + (d - j.val)) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = r := by
        apply Fin.ext
        change ((j.val + r.val) % d + (d - j.val)) % d = r.val
        rw [Nat.mod_add_mod]
        have h1 : j.val + r.val + (d - j.val) = r.val + d := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
      rw [hr]
      change (x ((cycShift d hd r).symm k) + a k) - x ((cycShift d hd r).symm k) = a k
      ring
    · apply Fin.ext
      change ((j.val + r.val) % d + (d - j.val)) % d = r.val
      rw [Nat.mod_add_mod]
      have h1 : j.val + r.val + (d - j.val) = r.val + d := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
  · rintro ⟨z, k⟩
    apply Prod.ext
    · funext m
      change x ((cycShift d hd ⟨(k.val + (d - j.val)) % d, Nat.mod_lt _ (by omega)⟩).symm m) +
        (z m - x ((cycShift d hd ⟨(k.val + (d - j.val)) % d, Nat.mod_lt _ (by omega)⟩).symm m)) = z m
      ring
    · apply Fin.ext
      change (j.val + (k.val + (d - j.val)) % d) % d = k.val
      rw [Nat.add_mod_mod]
      have h1 : j.val + (k.val + (d - j.val)) = k.val + d := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

/-- Unitary spin permutation induced by a site bijection `e : Site d L ≃ Site d L`. -/
private def permSpinVec {d L : ℕ} [NeZero L] (e : Site d L ≃ Site d L)
    (φ : SpinVec (FullSite d L)) : SpinVec (FullSite d L) :=
  WithLp.toLp 2 (fun σ => φ (fun x => σ ⟨e.symm x.1, Finset.mem_univ _⟩))

private theorem permSpinVec_norm {d L : ℕ} [NeZero L] (e : Site d L ≃ Site d L)
    (φ : SpinVec (FullSite d L)) :
    ‖permSpinVec e φ‖ = ‖φ‖ := by
  let eCfg : (FullSite d L → Fin 2) ≃ (FullSite d L → Fin 2) :=
    { toFun := fun σ x => σ ⟨e.symm x.1, Finset.mem_univ _⟩
      invFun := fun τ y => τ ⟨e y.1, Finset.mem_univ _⟩
      left_inv := fun σ => by funext y; simp
      right_inv := fun τ => by funext x; simp }
  have hsq : ‖permSpinVec e φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv eCfg _ _ (fun _ => rfl)
  nlinarith [norm_nonneg (permSpinVec e φ), norm_nonneg φ]

private theorem permSpinVec_singlet {d L : ℕ} [NeZero L] (e : Site d L ≃ Site d L)
    (φ : SpinVec (FullSite d L)) (x y : Site d L) (hxy : x ≠ y) :
    (⟪permSpinVec e φ,
      spinSinglet (⟨x, Finset.mem_univ _⟩ : FullSite d L)
        ⟨y, Finset.mem_univ _⟩ (permSpinVec e φ)⟫_ℂ).re =
      (⟪φ, spinSinglet (⟨e x, Finset.mem_univ _⟩ : FullSite d L)
        ⟨e y, Finset.mem_univ _⟩ φ⟫_ℂ).re := by
  have h1 : (⟨x, Finset.mem_univ _⟩ : FullSite d L) ≠
      ⟨y, Finset.mem_univ _⟩ := fun h => hxy (congrArg Subtype.val h)
  have h2 : (⟨e x, Finset.mem_univ _⟩ : FullSite d L) ≠
      ⟨e y, Finset.mem_univ _⟩ := fun h => hxy (e.injective (congrArg Subtype.val h))
  rw [spinSinglet_inner_re_eq h1, spinSinglet_inner_re_eq h2]
  congr 1
  let eCfg : (FullSite d L → Fin 2) ≃ (FullSite d L → Fin 2) :=
    { toFun := fun σ z => σ ⟨e.symm z.1, Finset.mem_univ _⟩
      invFun := fun τ w => τ ⟨e w.1, Finset.mem_univ _⟩
      left_inv := fun σ => by funext w; simp
      right_inv := fun τ => by funext z; simp }
  refine Fintype.sum_equiv eCfg _ _ fun σ => ?_
  have hsw : eCfg (swapSpin (⟨x, Finset.mem_univ _⟩ : FullSite d L) ⟨y, Finset.mem_univ _⟩ σ) =
      swapSpin (⟨e x, Finset.mem_univ _⟩ : FullSite d L) ⟨e y, Finset.mem_univ _⟩ (eCfg σ) := by
    funext z
    dsimp only [eCfg, Equiv.coe_fn_mk]
    rw [swapSpin_apply, swapSpin_apply]
    by_cases hzy : z.1 = e y
    · have hz1 : (⟨e.symm z.1, Finset.mem_univ _⟩ : FullSite d L) =
          ⟨y, Finset.mem_univ _⟩ := Subtype.ext (by rw [hzy, e.symm_apply_apply])
      have hz2 : z = (⟨e y, Finset.mem_univ _⟩ : FullSite d L) := Subtype.ext hzy
      rw [ite_eq_left hz1, ite_eq_left hz2]
      simp
    · have hz1 : (⟨e.symm z.1, Finset.mem_univ _⟩ : FullSite d L) ≠
          ⟨y, Finset.mem_univ _⟩ := fun h => hzy (by
            have := congrArg Subtype.val h
            simpa using congrArg e this)
      have hz2 : z ≠ (⟨e y, Finset.mem_univ _⟩ : FullSite d L) := fun h => hzy (congrArg Subtype.val h)
      rw [ite_eq_right hz1, ite_eq_right hz2]
      by_cases hzx : z.1 = e x
      · have hz3 : (⟨e.symm z.1, Finset.mem_univ _⟩ : FullSite d L) =
            ⟨x, Finset.mem_univ _⟩ := Subtype.ext (by rw [hzx, e.symm_apply_apply])
        have hz4 : z = (⟨e x, Finset.mem_univ _⟩ : FullSite d L) := Subtype.ext hzx
        rw [ite_eq_left hz3, ite_eq_left hz4]
        simp
      · have hz3 : (⟨e.symm z.1, Finset.mem_univ _⟩ : FullSite d L) ≠
            ⟨x, Finset.mem_univ _⟩ := fun h => hzx (by
              have := congrArg Subtype.val h
              simpa using congrArg e this)
        have hz4 : z ≠ (⟨e x, Finset.mem_univ _⟩ : FullSite d L) := fun h => hzx (congrArg Subtype.val h)
        rw [ite_eq_right hz3, ite_eq_right hz4]
  have hx' : eCfg σ ⟨e x, Finset.mem_univ _⟩ = σ ⟨x, Finset.mem_univ _⟩ := by
    dsimp only [eCfg]; simp
  have hy' : eCfg σ ⟨e y, Finset.mem_univ _⟩ = σ ⟨y, Finset.mem_univ _⟩ := by
    dsimp only [eCfg]; simp
  change (if σ ⟨x, Finset.mem_univ _⟩ = σ ⟨y, Finset.mem_univ _⟩ then (0 : ℝ) else
    ‖φ (eCfg σ) - φ (eCfg (swapSpin (⟨x, Finset.mem_univ _⟩ : FullSite d L) ⟨y, Finset.mem_univ _⟩ σ))‖ ^ 2) =
    (if eCfg σ ⟨e x, Finset.mem_univ _⟩ = eCfg σ ⟨e y, Finset.mem_univ _⟩ then 0 else
      ‖φ (eCfg σ) - φ (swapSpin (⟨e x, Finset.mem_univ _⟩ : FullSite d L) ⟨e y, Finset.mem_univ _⟩ (eCfg σ))‖ ^ 2)
  rw [hx', hy', hsw]

private theorem avg_bond_eq_exchange {d L : ℕ} [NeZero L] (hd : 1 ≤ d) (hL : 4 ∣ L)
    (φ : SpinVec (FullSite d L)) {x y : Site d L}
    (hadj : (torusGraph d L).Adj x y) :
    (∑ g : Site d L × Fin d,
      (⟪permSpinVec (autSite d L hd g.1 g.2) φ,
        spinSinglet (⟨x, Finset.mem_univ _⟩ : FullSite d L)
          ⟨y, Finset.mem_univ _⟩ (permSpinVec (autSite d L hd g.1 g.2) φ)⟫_ℂ).re) =
      (⟪φ, spinExchangeOp d L (FullSite d L) φ⟫_ℂ).re := by
  have hstep : ∀ (u : Site d L) (j : Fin d),
      (∑ g : Site d L × Fin d,
        (⟪φ, spinSinglet (⟨autSite d L hd g.1 g.2 u, Finset.mem_univ _⟩ : FullSite d L)
          ⟨autSite d L hd g.1 g.2 (u + Pi.single j 1), Finset.mem_univ _⟩ φ⟫_ℂ).re) =
        (⟪φ, spinExchangeOp d L (FullSite d L) φ⟫_ℂ).re := by
    intro u j
    simp_rw [autSite_add_single]
    let eG : (Site d L × Fin d) ≃ (Site d L × Fin d) :=
      Equiv.ofBijective _ (autSite_pair_bijective d L hd u j)
    have hreidx : (∑ g : Site d L × Fin d,
        (⟪φ, spinSinglet (⟨autSite d L hd g.1 g.2 u, Finset.mem_univ _⟩ : FullSite d L)
          ⟨autSite d L hd g.1 g.2 u + Pi.single (cycShift d hd g.2 j) 1,
            Finset.mem_univ _⟩ φ⟫_ℂ).re) =
        ∑ z : Site d L, ∑ k : Fin d,
          (⟪φ, spinSinglet (⟨z, Finset.mem_univ _⟩ : FullSite d L)
            ⟨z + Pi.single k 1, Finset.mem_univ _⟩ φ⟫_ℂ).re := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv eG _ _ (fun _ => rfl)
    rw [hreidx]
    let F : Site d L → Site d L → ℝ := fun a b =>
      (⟪φ, spinSinglet (⟨a, Finset.mem_univ _⟩ : FullSite d L)
        ⟨b, Finset.mem_univ _⟩ φ⟫_ℂ).re
    have hFsymm : ∀ a b, F a b = F b a := fun a b => by
      dsimp only [F]; rw [spinSinglet_symm]
    rw [← torus_symm_edge_sum hL F hFsymm, spinExchangeOp_inner_re]
    congr 1
    rw [← Finset.sum_attach (FullSite d L)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_attach (FullSite d L)]
    rfl
  simp_rw [permSpinVec_singlet _ φ x y hadj.1]
  rcases (torus_adj_iff d L hL x y).mp hadj with ⟨j, rfl | hy⟩
  · exact hstep x j
  · have hx : x = y + Pi.single j 1 := by rw [hy, sub_add_cancel]
    have hsym : ∀ g : Site d L × Fin d,
        (⟪φ, spinSinglet (⟨autSite d L hd g.1 g.2 x, Finset.mem_univ _⟩ : FullSite d L)
          ⟨autSite d L hd g.1 g.2 y, Finset.mem_univ _⟩ φ⟫_ℂ).re =
        (⟪φ, spinSinglet (⟨autSite d L hd g.1 g.2 y, Finset.mem_univ _⟩ : FullSite d L)
          ⟨autSite d L hd g.1 g.2 (y + Pi.single j 1), Finset.mem_univ _⟩ φ⟫_ℂ).re := by
      intro g
      rw [← hx, spinSinglet_symm]
    simp_rw [hsym]
    exact hstep y j

/-- Corollary 1.2 eq. (2.1) without Lieb--Mattis: averaging a Heisenberg ground state over
`Aut(Λ)` (translations and coordinate cyclic shifts) and restricting to
`S ⊆ Λ` yields `A_spin(S) ≥ a_L |S| - (a_L / (2 d)) b(S)`. -/
theorem spin_trial_lower_bound (d L : ℕ) [NeZero L] (hd : 1 ≤ d) (hL : 4 ∣ L)
    (S : Finset (Site d L)) :
    (spinExchangeMax d L Finset.univ / ((L ^ d : ℕ) : ℝ)) * (S.card : ℝ) -
      (spinExchangeMax d L Finset.univ / (2 * (d : ℝ) * ((L ^ d : ℕ) : ℝ))) *
        (bondBoundary d L S : ℝ) ≤
      spinExchangeMax d L S := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hL_pos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by
    have : 0 < L ^ d := Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne L))
    exact_mod_cast this
  have hGcard : (Fintype.card (Site d L × Fin d) : ℝ) = ((L ^ d : ℕ) : ℝ) * (d : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_pi_const, ZMod.card, Fintype.card_fin]
    push_cast; ring
  have hstep : ∀ φ : SpinVec (FullSite d L), ‖φ‖ = 1 →
      ((⟪φ, spinExchangeOp d L (FullSite d L) φ⟫_ℂ).re / ((L ^ d : ℕ) : ℝ)) * (S.card : ℝ) -
        ((⟪φ, spinExchangeOp d L (FullSite d L) φ⟫_ℂ).re / (2 * (d : ℝ) * ((L ^ d : ℕ) : ℝ))) *
          (bondBoundary d L S : ℝ) ≤
        spinExchangeMax d L S := by
    intro φ hφ
    have hsum_le : ∑ g : Site d L × Fin d,
        ((1 / 2 : ℝ) * ∑ x : S, ∑ y : S,
          if (torusGraph d L).Adj x.1 y.1 then
            (⟪permSpinVec (autSite d L hd g.1 g.2) φ,
              spinSinglet (⟨x.1, Finset.mem_univ _⟩ : FullSite d L)
                ⟨y.1, Finset.mem_univ _⟩ (permSpinVec (autSite d L hd g.1 g.2) φ)⟫_ℂ).re
          else 0) ≤
        (Fintype.card (Site d L × Fin d) : ℝ) * spinExchangeMax d L S := by
      calc _ ≤ ∑ _g : Site d L × Fin d, spinExchangeMax d L S := by
            refine Finset.sum_le_sum fun g _ =>
              restrict_exchange_le S _ ((permSpinVec_norm _ φ).trans hφ)
        _ = (Fintype.card (Site d L × Fin d) : ℝ) * spinExchangeMax d L S := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hswap : ∑ g : Site d L × Fin d,
        ((1 / 2 : ℝ) * ∑ x : S, ∑ y : S,
          if (torusGraph d L).Adj x.1 y.1 then
            (⟪permSpinVec (autSite d L hd g.1 g.2) φ,
              spinSinglet (⟨x.1, Finset.mem_univ _⟩ : FullSite d L)
                ⟨y.1, Finset.mem_univ _⟩ (permSpinVec (autSite d L hd g.1 g.2) φ)⟫_ℂ).re
          else 0) =
        (1 / 2 : ℝ) * (2 * (d : ℝ) * (S.card : ℝ) - (bondBoundary d L S : ℝ)) *
          (⟪φ, spinExchangeOp d L (FullSite d L) φ⟫_ℂ).re := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∑ x : S, ∑ g : Site d L × Fin d, ∑ y : S,
          (if (torusGraph d L).Adj x.1 y.1 then
            (⟪permSpinVec (autSite d L hd g.1 g.2) φ,
              spinSinglet (⟨x.1, Finset.mem_univ _⟩ : FullSite d L)
                ⟨y.1, Finset.mem_univ _⟩ (permSpinVec (autSite d L hd g.1 g.2) φ)⟫_ℂ).re
          else 0) =
          (∑ x : S, ∑ y : S, if (torusGraph d L).Adj x.1 y.1 then (1 : ℝ) else 0) *
            (⟪φ, spinExchangeOp d L (FullSite d L) φ⟫_ℂ).re := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hadj : (torusGraph d L).Adj x.1 y.1
        · simp_rw [ite_eq_left hadj]
          rw [one_mul]
          exact avg_bond_eq_exchange hd hL φ hadj
        · simp [hadj]
      rw [hinner, interior_directed_edges_card hL S]
      ring
    rw [hswap, hGcard] at hsum_le
    have hdiv : ((1 / 2 : ℝ) * (2 * (d : ℝ) * (S.card : ℝ) - (bondBoundary d L S : ℝ)) *
        (⟪φ, spinExchangeOp d L (FullSite d L) φ⟫_ℂ).re) / (((L ^ d : ℕ) : ℝ) * (d : ℝ)) ≤
        spinExchangeMax d L S := by
      rw [div_le_iff₀ (mul_pos hL_pos hd_pos)]
      linarith
    have halg : ((1 / 2 : ℝ) * (2 * (d : ℝ) * (S.card : ℝ) - (bondBoundary d L S : ℝ)) *
        (⟪φ, spinExchangeOp d L (FullSite d L) φ⟫_ℂ).re) / (((L ^ d : ℕ) : ℝ) * (d : ℝ)) =
        ((⟪φ, spinExchangeOp d L (FullSite d L) φ⟫_ℂ).re / ((L ^ d : ℕ) : ℝ)) * (S.card : ℝ) -
        ((⟪φ, spinExchangeOp d L (FullSite d L) φ⟫_ℂ).re / (2 * (d : ℝ) * ((L ^ d : ℕ) : ℝ))) *
          (bondBoundary d L S : ℝ) := by
      field_simp [hd_pos.ne', hL_pos.ne']
    linarith
  have hc_nonneg : 0 ≤ (S.card : ℝ) / ((L ^ d : ℕ) : ℝ) -
      (bondBoundary d L S : ℝ) / (2 * (d : ℝ) * ((L ^ d : ℕ) : ℝ)) := by
    have hcard_nn : 0 ≤ 2 * (d : ℝ) * (S.card : ℝ) - (bondBoundary d L S : ℝ) := by
      rw [← interior_directed_edges_card hL S]
      refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
      split_ifs <;> norm_num
    have hrewrite : (S.card : ℝ) / ((L ^ d : ℕ) : ℝ) -
        (bondBoundary d L S : ℝ) / (2 * (d : ℝ) * ((L ^ d : ℕ) : ℝ)) =
        (2 * (d : ℝ) * (S.card : ℝ) - (bondBoundary d L S : ℝ)) /
          (2 * (d : ℝ) * ((L ^ d : ℕ) : ℝ)) := by
      field_simp [hd_pos.ne', hL_pos.ne']
    rw [hrewrite]
    exact div_nonneg hcard_nn (by positivity)
  by_contra hlt
  push Not at hlt
  set c : ℝ := (S.card : ℝ) / ((L ^ d : ℕ) : ℝ) -
    (bondBoundary d L S : ℝ) / (2 * (d : ℝ) * ((L ^ d : ℕ) : ℝ))
  have hgoal_eq : (spinExchangeMax d L Finset.univ / ((L ^ d : ℕ) : ℝ)) * (S.card : ℝ) -
      (spinExchangeMax d L Finset.univ / (2 * (d : ℝ) * ((L ^ d : ℕ) : ℝ))) *
        (bondBoundary d L S : ℝ) = spinExchangeMax d L Finset.univ * c := by
    dsimp only [c]; ring
  rw [hgoal_eq] at hlt
  have hgap : 0 < spinExchangeMax d L Finset.univ * c - spinExchangeMax d L S := by linarith
  have hc_pos : 0 < c := by
    rcases hc_nonneg.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero] at hlt
      linarith [spinExchangeMax_nonneg d L S]
    · exact hpos
  let ε : ℝ := (spinExchangeMax d L Finset.univ * c - spinExchangeMax d L S) / (2 * c)
  have hε : 0 < ε := div_pos hgap (by linarith)
  obtain ⟨φ, hφ, hnear⟩ := exists_unit_near_spinExchangeMax d L (FullSite d L) hε
  have hle := hstep φ hφ
  have hle' : (⟪φ, spinExchangeOp d L (FullSite d L) φ⟫_ℂ).re * c ≤ spinExchangeMax d L S := by
    have : ((⟪φ, spinExchangeOp d L (FullSite d L) φ⟫_ℂ).re / ((L ^ d : ℕ) : ℝ)) * (S.card : ℝ) -
        ((⟪φ, spinExchangeOp d L (FullSite d L) φ⟫_ℂ).re / (2 * (d : ℝ) * ((L ^ d : ℕ) : ℝ))) *
          (bondBoundary d L S : ℝ) = (⟪φ, spinExchangeOp d L (FullSite d L) φ⟫_ℂ).re * c := by
      dsimp only [c]; ring
    linarith
  have h1 : (spinExchangeMax d L Finset.univ - ε) * c <
      (⟪φ, spinExchangeOp d L (FullSite d L) φ⟫_ℂ).re * c :=
    mul_lt_mul_of_pos_right hnear hc_pos
  have h2 : ε * c = (spinExchangeMax d L Finset.univ * c - spinExchangeMax d L S) / 2 := by
    dsimp only [ε]; field_simp [hc_pos.ne']
  linarith

/-! ### Part 4: Proof of `spin_exchange_density_tendsto` via open-box tiling -/

private theorem spinExchangeMax_le_d_mul_vol (d L : ℕ) [NeZero L] (hL : 4 ∣ L) :
    spinExchangeMax d L Finset.univ ≤ (d : ℝ) * ((L ^ d : ℕ) : ℝ) := by
  refine csSup_le (spinExchangeMax_nonempty d L Finset.univ) ?_
  rintro r ⟨φ, hφ, rfl⟩
  rw [spinExchangeOp_inner_re]
  have h1 : (1 / 2 : ℝ) * ∑ x : FullSite d L, ∑ y : FullSite d L,
        (if (torusGraph d L).Adj x.1 y.1 then (⟪φ, spinSinglet x y φ⟫_ℂ).re else 0) ≤
      (1 / 2 : ℝ) * ∑ x : Site d L, ∑ y : Site d L,
        (if (torusGraph d L).Adj x y then (1 : ℝ) else 0) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hattach : (∑ x : Site d L, ∑ y : Site d L,
        if (torusGraph d L).Adj x y then (1 : ℝ) else 0) =
        ∑ x : FullSite d L, ∑ y : FullSite d L,
          if (torusGraph d L).Adj x.1 y.1 then (1 : ℝ) else 0 := by
      rw [← Finset.sum_attach (FullSite d L)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_attach (FullSite d L)]
      rfl
    rw [hattach]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    split_ifs with h
    · have hle := spinSinglet_inner_re_le_norm_sq
        (fun hxy => h.1 (congrArg Subtype.val hxy)) φ
      rw [hφ, one_pow] at hle
      exact hle
    · exact le_rfl
  have h2 : (1 / 2 : ℝ) * ∑ x : Site d L, ∑ y : Site d L,
      (if (torusGraph d L).Adj x y then (1 : ℝ) else 0) = (d : ℝ) * ((L ^ d : ℕ) : ℝ) := by
    rw [torus_symm_edge_sum hL (fun _ _ => (1 : ℝ)) (fun _ _ => rfl)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_pi_const,
      ZMod.card, nsmul_eq_mul, mul_one]
    ring
  linarith

/-- Wraparound sites in direction `j`: `(x j).val = L - 1`. -/
private theorem wraparound_card (d L : ℕ) [NeZero L] (j : Fin d) :
    L * (Finset.univ.filter fun x : Site d L => (x j).val + 1 = L).card = L ^ d := by
  have hpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  let S := Finset.univ.filter fun x : Site d L => (x j).val + 1 = L
  let e : (S × ZMod L) ≃ Site d L :=
    { toFun := fun p => Function.update p.1.1 j p.2
      invFun := fun y =>
        (⟨Function.update y j ((L - 1 : ℕ) : ZMod L), by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self,
            ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
          omega⟩, y j)
      left_inv := fun ⟨⟨x, hx⟩, t⟩ => by
        apply Prod.ext
        · apply Subtype.ext
          funext k
          simp only [Function.update_apply]
          split_ifs with hkj
          · subst hkj
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            have hv : (x k).val = L - 1 := by omega
            rw [← hv, ZMod.natCast_zmod_val]
          · rfl
        · simp
      right_inv := fun y => by
        funext k
        simp only [Function.update_apply]
        split_ifs with hkj
        · subst hkj; rfl
        · rfl }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_coe, ZMod.card, Fintype.card_pi_const] at hcard
  rw [mul_comm]
  exact hcard

/-- Box embedding `(c, u) ↦ c * L₁ + u` inside `(ℤ/L₂ℤ)^d` when `q * L₁ ≤ L₂`. -/
private def boxEmbed {d L₁ L₂ q : ℕ} (c : Fin d → Fin q) (u : Site d L₁) : Site d L₂ :=
  fun k => (((c k).val * L₁ + (u k).val : ℕ) : ZMod L₂)

private theorem boxEmbed_injective {d L₁ L₂ q : ℕ} [NeZero L₁] [NeZero L₂]
    (hqL : q * L₁ ≤ L₂) :
    Function.Injective (fun p : (Fin d → Fin q) × Site d L₁ =>
      boxEmbed (L₂ := L₂) p.1 p.2) := by
  have hL₁ : 0 < L₁ := Nat.pos_of_ne_zero (NeZero.ne L₁)
  rintro ⟨c₁, u₁⟩ ⟨c₂, u₂⟩ h
  have hcoord : ∀ k : Fin d, (c₁ k).val * L₁ + (u₁ k).val = (c₂ k).val * L₁ + (u₂ k).val := by
    intro k
    have hv := congrArg ZMod.val (congrFun h k)
    dsimp only [boxEmbed] at hv
    have hb1 : (c₁ k).val * L₁ + (u₁ k).val < L₂ := by
      have hu1 : (u₁ k).val < L₁ := ZMod.val_lt (u₁ k)
      have hc1 : (c₁ k).val + 1 ≤ q := (c₁ k).isLt
      have : ((c₁ k).val + 1) * L₁ ≤ q * L₁ := Nat.mul_le_mul_right L₁ hc1
      nlinarith
    have hb2 : (c₂ k).val * L₁ + (u₂ k).val < L₂ := by
      have hu2 : (u₂ k).val < L₁ := ZMod.val_lt (u₂ k)
      have hc2 : (c₂ k).val + 1 ≤ q := (c₂ k).isLt
      have : ((c₂ k).val + 1) * L₁ ≤ q * L₁ := Nat.mul_le_mul_right L₁ hc2
      nlinarith
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hv
    exact hv
  apply Prod.ext
  · funext k
    apply Fin.ext
    have hk := hcoord k
    have hu1 : (u₁ k).val < L₁ := ZMod.val_lt (u₁ k)
    have hu2 : (u₂ k).val < L₁ := ZMod.val_lt (u₂ k)
    have hdiv := congrArg (· / L₁) hk
    rw [mul_comm (c₁ k).val L₁, mul_comm (c₂ k).val L₁,
      Nat.mul_add_div hL₁, Nat.mul_add_div hL₁, Nat.div_eq_of_lt hu1, Nat.div_eq_of_lt hu2,
      add_zero, add_zero] at hdiv
    exact hdiv
  · funext k
    have hk := hcoord k
    have hu1 : (u₁ k).val < L₁ := ZMod.val_lt (u₁ k)
    have hu2 : (u₂ k).val < L₁ := ZMod.val_lt (u₂ k)
    have hmod := congrArg (· % L₁) hk
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hu1, Nat.mod_eq_of_lt hu2] at hmod
    have := congrArg (fun n : ℕ => (n : ZMod L₁)) hmod
    simpa [ZMod.natCast_zmod_val] using this

private theorem boxEmbed_add_single {d L₁ L₂ q : ℕ} [NeZero L₁] [NeZero L₂]
    (c : Fin d → Fin q) (u : Site d L₁) (j : Fin d) (hnw : (u j).val + 1 < L₁) :
    boxEmbed (L₂ := L₂) c (u + Pi.single j 1) =
      boxEmbed (L₂ := L₂) c u + Pi.single j 1 := by
  funext k
  change (((c k).val * L₁ + ((u + (Pi.single j (1 : ZMod L₁) : Site d L₁)) k).val : ℕ) : ZMod L₂) =
    (((c k).val * L₁ + (u k).val : ℕ) : ZMod L₂) + (Pi.single j (1 : ZMod L₂) : Site d L₂) k
  by_cases hkj : k = j
  · subst hkj
    simp only [Pi.add_apply, Pi.single_eq_same]
    have hval : (u k + 1).val = (u k).val + 1 := by
      calc (u k + 1).val
          = (((u k).val : ZMod L₁) + ((1 : ℕ) : ZMod L₁)).val := by
              rw [ZMod.natCast_zmod_val, Nat.cast_one]
        _ = (((u k).val + 1 : ℕ) : ZMod L₁).val := by rw [Nat.cast_add]
        _ = (u k).val + 1 := ZMod.val_natCast_of_lt hnw
    rw [hval, ← add_assoc, Nat.cast_add, Nat.cast_one]
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hkj, add_zero]

private theorem sum_image_le_univ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (emb : α → β) (hemb : Function.Injective emb) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    (∑ a : α, g (emb a)) ≤ ∑ b : β, g b := by
  rw [← Finset.sum_image (f := g) (fun _ _ _ _ h => hemb h)]
  exact Finset.sum_le_univ_sum_of_nonneg hg

/-- Existence of the product trial vector `Φ` on `(ℤ/L₂ℤ)^d` placing independent copies of a
unit vector `φ` on each of the `q^d` disjoint boxes `boxEmbed c ·`. -/
private theorem exists_boxProduct_vec {d L₁ L₂ q : ℕ} [NeZero L₁] [NeZero L₂]
    (hqL : q * L₁ ≤ L₂) (φ : SpinVec (FullSite d L₁)) (hφ : ‖φ‖ = 1) :
    ∃ Φ : SpinVec (FullSite d L₂), ‖Φ‖ = 1 ∧
      ∀ (c₀ : Fin d → Fin q) (u v : Site d L₁), u ≠ v →
        (⟪Φ, spinSinglet (⟨boxEmbed c₀ u, Finset.mem_univ _⟩ : FullSite d L₂)
          ⟨boxEmbed c₀ v, Finset.mem_univ _⟩ Φ⟫_ℂ).re =
        (⟪φ, spinSinglet (⟨u, Finset.mem_univ _⟩ : FullSite d L₁)
          ⟨v, Finset.mem_univ _⟩ φ⟫_ℂ).re := by
  let emb : (Fin d → Fin q) × Site d L₁ → Site d L₂ := fun p => boxEmbed p.1 p.2
  have hemb_inj : Function.Injective emb := boxEmbed_injective hqL
  let B : Finset (Site d L₂) := Finset.univ.image emb
  let Bout := {z : Site d L₂ // z ∉ B}
  let splitCfg : (FullSite d L₂ → Fin 2) →
      ((Fin d → Fin q) → (FullSite d L₁ → Fin 2)) × (Bout → Fin 2) :=
    fun σ => (fun c u => σ ⟨emb (c, u.1), Finset.mem_univ _⟩,
      fun z => σ ⟨z.1, Finset.mem_univ _⟩)
  let combineCfg :
      ((Fin d → Fin q) → (FullSite d L₁ → Fin 2)) × (Bout → Fin 2) →
      (FullSite d L₂ → Fin 2) :=
    fun p z =>
      if h : z.1 ∈ B then
        let idx := Classical.choose (Finset.mem_image.mp h)
        p.1 idx.1 ⟨idx.2, Finset.mem_univ _⟩
      else
        p.2 ⟨z.1, h⟩
  have hcomb_emb : ∀ (p : ((Fin d → Fin q) → (FullSite d L₁ → Fin 2)) × (Bout → Fin 2))
      (c : Fin d → Fin q) (u : Site d L₁),
      combineCfg p ⟨emb (c, u), Finset.mem_univ _⟩ = p.1 c ⟨u, Finset.mem_univ _⟩ := by
    intro p c u
    have hm : emb (c, u) ∈ B := Finset.mem_image_of_mem emb (Finset.mem_univ (c, u))
    dsimp only [combineCfg]
    rw [dite_eq_left hm]
    have hspec := (Classical.choose_spec (Finset.mem_image.mp hm)).2
    have heq : Classical.choose (Finset.mem_image.mp hm) = (c, u) := hemb_inj hspec
    rw [heq]
  let eCfg : (FullSite d L₂ → Fin 2) ≃
      ((Fin d → Fin q) → (FullSite d L₁ → Fin 2)) × (Bout → Fin 2) :=
    { toFun := splitCfg
      invFun := combineCfg
      left_inv := fun σ => by
        funext z
        dsimp only [combineCfg, splitCfg]
        split_ifs with hz
        · have hspec := (Classical.choose_spec (Finset.mem_image.mp hz)).2
          have hz' : (⟨emb (Classical.choose (Finset.mem_image.mp hz)),
              Finset.mem_univ _⟩ : FullSite d L₂) = z := Subtype.ext hspec
          rw [hz']
        · rfl
      right_inv := fun ⟨f, g⟩ => by
        apply Prod.ext
        · funext c u
          exact hcomb_emb (f, g) c u.1
        · funext z
          dsimp only [combineCfg, splitCfg]
          rw [dite_eq_right z.2] }
  let Φ : SpinVec (FullSite d L₂) :=
    WithLp.toLp 2 fun σ =>
      if (splitCfg σ).2 = (fun _ => 0) then
        ∏ c : Fin d → Fin q, φ ((splitCfg σ).1 c)
      else 0
  have hφ_sq : ∑ τ : FullSite d L₁ → Fin 2, ‖φ τ‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hφ, one_pow]
  have hΦ_norm : ‖Φ‖ = 1 := by
    have hsq : ‖Φ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Fintype.sum_equiv eCfg _
        (fun p => if p.2 = (fun _ => 0) then ∏ c : Fin d → Fin q, ‖φ (p.1 c)‖ ^ 2 else 0)
        (fun σ => by
          have heCfg : eCfg σ = splitCfg σ := rfl
          rw [heCfg]
          change ‖if (splitCfg σ).2 = (fun _ => 0) then
            ∏ c : Fin d → Fin q, φ ((splitCfg σ).1 c) else 0‖ ^ 2 = _
          split_ifs
          · rw [norm_prod, Finset.prod_pow]
          · simp)]
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Fintype.prod_sum (fun (_ : Fin d → Fin q) τ => ‖φ τ‖ ^ 2)]
      simp [hφ_sq]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg Φ) two_ne_zero).mp hsq
  refine ⟨Φ, hΦ_norm, ?_⟩
  intro c₀ u v huv
  have huv1 : (⟨u, Finset.mem_univ _⟩ : FullSite d L₁) ≠
      ⟨v, Finset.mem_univ _⟩ := fun h => huv (congrArg Subtype.val h)
  have huv2 : (⟨emb (c₀, u), Finset.mem_univ _⟩ : FullSite d L₂) ≠
      ⟨emb (c₀, v), Finset.mem_univ _⟩ := fun h =>
    huv (congrArg Prod.snd (hemb_inj (congrArg Subtype.val h)))
  change (⟪Φ, spinSinglet (⟨emb (c₀, u), Finset.mem_univ _⟩ : FullSite d L₂)
    ⟨emb (c₀, v), Finset.mem_univ _⟩ Φ⟫_ℂ).re = _
  rw [spinSinglet_inner_re_eq huv2, spinSinglet_inner_re_eq huv1]
  congr 1
  let upd : ((Fin d → Fin q) → (FullSite d L₁ → Fin 2)) →
      ((Fin d → Fin q) → (FullSite d L₁ → Fin 2)) :=
    fun f => Function.update f c₀
      (swapSpin (⟨u, Finset.mem_univ _⟩ : FullSite d L₁) ⟨v, Finset.mem_univ _⟩ (f c₀))
  have hsw : ∀ σ : FullSite d L₂ → Fin 2,
      splitCfg (swapSpin (⟨emb (c₀, u), Finset.mem_univ _⟩ : FullSite d L₂)
        ⟨emb (c₀, v), Finset.mem_univ _⟩ σ) = (upd (splitCfg σ).1, (splitCfg σ).2) := by
    intro σ
    apply Prod.ext
    · funext c w
      dsimp only [splitCfg, upd]
      rw [swapSpin_apply, Function.update_apply]
      by_cases hc : c = c₀
      · subst hc
        rw [ite_eq_left rfl, swapSpin_apply]
        by_cases hwv : w.1 = v
        · have h1 : (⟨emb (c, w.1), Finset.mem_univ _⟩ : FullSite d L₂) =
              ⟨emb (c, v), Finset.mem_univ _⟩ := Subtype.ext (by rw [hwv])
          have h2 : w = (⟨v, Finset.mem_univ _⟩ : FullSite d L₁) := Subtype.ext hwv
          rw [ite_eq_left h1, ite_eq_left h2]
        · have h1 : (⟨emb (c, w.1), Finset.mem_univ _⟩ : FullSite d L₂) ≠
              ⟨emb (c, v), Finset.mem_univ _⟩ := fun h =>
            hwv (congrArg Prod.snd (hemb_inj (congrArg Subtype.val h)))
          have h2 : w ≠ (⟨v, Finset.mem_univ _⟩ : FullSite d L₁) := fun h =>
            hwv (congrArg Subtype.val h)
          rw [ite_eq_right h1, ite_eq_right h2]
          by_cases hwu : w.1 = u
          · have h3 : (⟨emb (c, w.1), Finset.mem_univ _⟩ : FullSite d L₂) =
                ⟨emb (c, u), Finset.mem_univ _⟩ := Subtype.ext (by rw [hwu])
            have h4 : w = (⟨u, Finset.mem_univ _⟩ : FullSite d L₁) := Subtype.ext hwu
            rw [ite_eq_left h3, ite_eq_left h4]
          · have h3 : (⟨emb (c, w.1), Finset.mem_univ _⟩ : FullSite d L₂) ≠
                ⟨emb (c, u), Finset.mem_univ _⟩ := fun h =>
              hwu (congrArg Prod.snd (hemb_inj (congrArg Subtype.val h)))
            have h4 : w ≠ (⟨u, Finset.mem_univ _⟩ : FullSite d L₁) := fun h =>
              hwu (congrArg Subtype.val h)
            rw [ite_eq_right h3, ite_eq_right h4]
      · rw [ite_eq_right hc]
        have h1 : (⟨emb (c, w.1), Finset.mem_univ _⟩ : FullSite d L₂) ≠
            ⟨emb (c₀, v), Finset.mem_univ _⟩ := fun h =>
          hc (congrArg Prod.fst (hemb_inj (congrArg Subtype.val h)))
        have h2 : (⟨emb (c, w.1), Finset.mem_univ _⟩ : FullSite d L₂) ≠
            ⟨emb (c₀, u), Finset.mem_univ _⟩ := fun h =>
          hc (congrArg Prod.fst (hemb_inj (congrArg Subtype.val h)))
        rw [ite_eq_right h1, ite_eq_right h2]
    · funext z
      dsimp only [splitCfg]
      rw [swapSpin_apply]
      have h1 : (⟨z.1, Finset.mem_univ _⟩ : FullSite d L₂) ≠
          ⟨emb (c₀, v), Finset.mem_univ _⟩ := fun h =>
        z.2 (congrArg Subtype.val h ▸ Finset.mem_image_of_mem emb (Finset.mem_univ (c₀, v)))
      have h2 : (⟨z.1, Finset.mem_univ _⟩ : FullSite d L₂) ≠
          ⟨emb (c₀, u), Finset.mem_univ _⟩ := fun h =>
        z.2 (congrArg Subtype.val h ▸ Finset.mem_image_of_mem emb (Finset.mem_univ (c₀, u)))
      rw [ite_eq_right h1, ite_eq_right h2]
  let gTerm : ((Fin d → Fin q) → (FullSite d L₁ → Fin 2)) → ℝ :=
    fun f =>
      (if f c₀ ⟨u, Finset.mem_univ _⟩ = f c₀ ⟨v, Finset.mem_univ _⟩ then 0 else
        ‖φ (f c₀) - φ (swapSpin (⟨u, Finset.mem_univ _⟩ : FullSite d L₁)
          ⟨v, Finset.mem_univ _⟩ (f c₀))‖ ^ 2) *
      ∏ c ∈ Finset.univ.erase c₀, ‖φ (f c)‖ ^ 2
  rw [Fintype.sum_equiv eCfg _
    (fun p => if p.2 = (fun _ => 0) then gTerm p.1 else 0)
    (fun σ => by
      have heCfg : eCfg σ = splitCfg σ := rfl
      rw [heCfg]
      dsimp only [Φ, gTerm]
      change (if σ ⟨emb (c₀, u), Finset.mem_univ _⟩ = σ ⟨emb (c₀, v), Finset.mem_univ _⟩
        then (0 : ℝ) else
          ‖(if (splitCfg σ).2 = (fun _ => 0) then ∏ c, φ ((splitCfg σ).1 c) else 0) -
            (if (splitCfg (swapSpin (⟨emb (c₀, u), Finset.mem_univ _⟩ : FullSite d L₂)
              ⟨emb (c₀, v), Finset.mem_univ _⟩ σ)).2 = (fun _ => 0) then
                ∏ c, φ ((splitCfg (swapSpin (⟨emb (c₀, u), Finset.mem_univ _⟩ : FullSite d L₂)
                  ⟨emb (c₀, v), Finset.mem_univ _⟩ σ)).1 c) else 0)‖ ^ 2) = _
      rw [hsw]
      by_cases h0 : (splitCfg σ).2 = (fun _ => 0)
      · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left h0]
        by_cases heq : σ ⟨emb (c₀, u), Finset.mem_univ _⟩ = σ ⟨emb (c₀, v), Finset.mem_univ _⟩
        · have heq' : (splitCfg σ).1 c₀ ⟨u, Finset.mem_univ _⟩ =
              (splitCfg σ).1 c₀ ⟨v, Finset.mem_univ _⟩ := heq
          rw [ite_eq_left heq, ite_eq_left heq', zero_mul]
        · have heq' : (splitCfg σ).1 c₀ ⟨u, Finset.mem_univ _⟩ ≠
              (splitCfg σ).1 c₀ ⟨v, Finset.mem_univ _⟩ := heq
          rw [ite_eq_right heq, ite_eq_right heq']
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀),
            ← Finset.mul_prod_erase Finset.univ (fun c => φ (upd (splitCfg σ).1 c))
              (Finset.mem_univ c₀)]
          have herase : ∏ c ∈ Finset.univ.erase c₀, φ (upd (splitCfg σ).1 c) =
              ∏ c ∈ Finset.univ.erase c₀, φ ((splitCfg σ).1 c) :=
            Finset.prod_congr rfl fun c hc => by
              dsimp only [upd]
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
          have hc0 : upd (splitCfg σ).1 c₀ =
              swapSpin (⟨u, Finset.mem_univ _⟩ : FullSite d L₁)
                ⟨v, Finset.mem_univ _⟩ ((splitCfg σ).1 c₀) :=
            Function.update_self _ _ _
          rw [herase, hc0, ← sub_mul, norm_mul, mul_pow, norm_prod, Finset.prod_pow]
      · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h0]
        split_ifs <;> simp)]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let wt : (Fin d → Fin q) → (FullSite d L₁ → Fin 2) → ℝ :=
    fun c τ =>
      if c = c₀ then
        if τ ⟨u, Finset.mem_univ _⟩ = τ ⟨v, Finset.mem_univ _⟩ then 0 else
          ‖φ τ - φ (swapSpin (⟨u, Finset.mem_univ _⟩ : FullSite d L₁)
            ⟨v, Finset.mem_univ _⟩ τ)‖ ^ 2
      else ‖φ τ‖ ^ 2
  have hg_prod : ∀ f, gTerm f = ∏ c : Fin d → Fin q, wt c (f c) := by
    intro f
    dsimp only [gTerm, wt]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀), ite_eq_left rfl]
    congr 1
    refine Finset.prod_congr rfl fun c hc => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hc)]
  simp_rw [hg_prod]
  rw [← Fintype.prod_sum wt, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀)]
  have hother : ∏ c ∈ Finset.univ.erase c₀, ∑ τ, wt c τ = 1 := by
    refine Finset.prod_eq_one fun c hc => ?_
    have hne : c ≠ c₀ := Finset.ne_of_mem_erase hc
    simp_rw [wt, ite_eq_right hne]
    exact hφ_sq
  rw [hother, mul_one]
  simp [wt]

/-- Pure real-valued open-box tiling inequality: given nonnegative bond energies `F₂` on `Λ_{L₂}`
matching `F₁ ≤ 1` on all non-wraparound bonds of each embedded copy of `Λ_{L₁}`, the total sum
on `Λ_{L₂}` is at least `q^d` times the `Λ_{L₁}` sum minus the wraparound boundary loss. -/
private theorem tiling_sum_step {d L₁ L₂ q : ℕ} [NeZero L₁] [NeZero L₂]
    (hqL : q * L₁ ≤ L₂)
    (F₁ : Site d L₁ → Site d L₁ → ℝ) (F₂ : Site d L₂ → Site d L₂ → ℝ)
    (hF₂_nn : ∀ z : Site d L₂, ∀ j : Fin d, 0 ≤ F₂ z (z + Pi.single j 1))
    (hF₁_le : ∀ u : Site d L₁, ∀ j : Fin d, F₁ u (u + Pi.single j 1) ≤ 1)
    (hmatch : ∀ (c : Fin d → Fin q) (u : Site d L₁) (j : Fin d), (u j).val + 1 < L₁ →
      F₂ (boxEmbed c u) (boxEmbed c u + Pi.single j 1) = F₁ u (u + Pi.single j 1)) :
    ((q ^ d : ℕ) : ℝ) *
      ((∑ u : Site d L₁, ∑ j : Fin d, F₁ u (u + Pi.single j 1)) -
        (d : ℝ) * ((L₁ ^ d : ℕ) : ℝ) / (L₁ : ℝ)) ≤
      ∑ z : Site d L₂, ∑ j : Fin d, F₂ z (z + Pi.single j 1) := by
  have hL₁_pos : (0 : ℝ) < (L₁ : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L₁)
  let emb : (Fin d → Fin q) × Site d L₁ → Site d L₂ := fun p => boxEmbed p.1 p.2
  have hemb_inj : Function.Injective emb := boxEmbed_injective hqL
  have hdrop : ∑ p : (Fin d → Fin q) × Site d L₁, ∑ j : Fin d,
      (if (p.2 j).val + 1 < L₁ then F₂ (emb p) (emb p + Pi.single j 1) else 0) ≤
      ∑ z : Site d L₂, ∑ j : Fin d, F₂ z (z + Pi.single j 1) := by
    have h1 : (∑ p : (Fin d → Fin q) × Site d L₁, ∑ j : Fin d,
        if (p.2 j).val + 1 < L₁ then F₂ (emb p) (emb p + Pi.single j 1) else 0) ≤
        ∑ p : (Fin d → Fin q) × Site d L₁, ∑ j : Fin d,
          F₂ (emb p) (emb p + Pi.single j 1) := by
      refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · exact le_rfl
      · exact hF₂_nn _ _
    exact h1.trans (sum_image_le_univ emb hemb_inj
      (fun z => ∑ j : Fin d, F₂ z (z + Pi.single j 1))
      (fun z => Finset.sum_nonneg fun j _ => hF₂_nn z j))
  have hblocks : ∑ p : (Fin d → Fin q) × Site d L₁, ∑ j : Fin d,
      (if (p.2 j).val + 1 < L₁ then F₂ (emb p) (emb p + Pi.single j 1) else 0) =
      ((q ^ d : ℕ) : ℝ) * ∑ u : Site d L₁, ∑ j : Fin d,
        (if (u j).val + 1 < L₁ then F₁ u (u + Pi.single j 1) else 0) := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ c : Fin d → Fin q,
        (∑ u : Site d L₁, ∑ j : Fin d,
          if (u j).val + 1 < L₁ then F₂ (emb (c, u)) (emb (c, u) + Pi.single j 1) else 0) =
        ∑ u : Site d L₁, ∑ j : Fin d,
          if (u j).val + 1 < L₁ then F₁ u (u + Pi.single j 1) else 0 := by
      intro c
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hnw
      · exact hmatch c u j hnw
      · rfl
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin, nsmul_eq_mul]
  have hwrap : (∑ u : Site d L₁, ∑ j : Fin d, F₁ u (u + Pi.single j 1)) -
      (∑ u : Site d L₁, ∑ j : Fin d,
        if (u j).val + 1 < L₁ then F₁ u (u + Pi.single j 1) else 0) ≤
      (d : ℝ) * ((L₁ ^ d : ℕ) : ℝ) / (L₁ : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have hdiff : ∑ u : Site d L₁,
        ((∑ j : Fin d, F₁ u (u + Pi.single j 1)) -
          (∑ j : Fin d, if (u j).val + 1 < L₁ then F₁ u (u + Pi.single j 1) else 0)) =
        ∑ j : Fin d, ∑ u : Site d L₁,
          if (u j).val + 1 = L₁ then F₁ u (u + Pi.single j 1) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlt : (u j).val < L₁ := ZMod.val_lt (u j)
      by_cases hnw : (u j).val + 1 < L₁
      · rw [ite_eq_left hnw, ite_eq_right (by omega), sub_self]
      · rw [ite_eq_right hnw, ite_eq_left (by omega), sub_zero]
    rw [hdiff]
    have hle_j : ∀ j : Fin d,
        (∑ u : Site d L₁, if (u j).val + 1 = L₁ then F₁ u (u + Pi.single j 1) else 0) ≤
          ((L₁ ^ d : ℕ) : ℝ) / (L₁ : ℝ) := by
      intro j
      have h1 : (∑ u : Site d L₁,
          if (u j).val + 1 = L₁ then F₁ u (u + Pi.single j 1) else 0) ≤
          ((Finset.univ.filter fun u : Site d L₁ => (u j).val + 1 = L₁).card : ℝ) := by
        rw [← Finset.sum_filter]
        calc
          ∑ u ∈ Finset.univ.filter (fun u : Site d L₁ => (u j).val + 1 = L₁),
              F₁ u (u + Pi.single j 1)
            ≤ ∑ _u ∈ Finset.univ.filter (fun u : Site d L₁ => (u j).val + 1 = L₁), (1 : ℝ) :=
              Finset.sum_le_sum fun u _ => hF₁_le u j
          _ = _ := by simp
      have hwc : (L₁ : ℝ) *
          ((Finset.univ.filter fun u : Site d L₁ => (u j).val + 1 = L₁).card : ℝ) =
          ((L₁ ^ d : ℕ) : ℝ) := by exact_mod_cast wraparound_card d L₁ j
      have hwc' : ((Finset.univ.filter fun u : Site d L₁ => (u j).val + 1 = L₁).card : ℝ) =
          ((L₁ ^ d : ℕ) : ℝ) / (L₁ : ℝ) := by
        rw [eq_div_iff hL₁_pos.ne']; linarith
      linarith
    calc _ ≤ ∑ _j : Fin d, ((L₁ ^ d : ℕ) : ℝ) / (L₁ : ℝ) := Finset.sum_le_sum fun j _ => hle_j j
      _ = (d : ℝ) * ((L₁ ^ d : ℕ) : ℝ) / (L₁ : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hqd_nn : (0 : ℝ) ≤ ((q ^ d : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left (by linarith :
    (∑ u : Site d L₁, ∑ j : Fin d, F₁ u (u + Pi.single j 1)) -
      (d : ℝ) * ((L₁ ^ d : ℕ) : ℝ) / (L₁ : ℝ) ≤
      ∑ u : Site d L₁, ∑ j : Fin d,
        if (u j).val + 1 < L₁ then F₁ u (u + Pi.single j 1) else 0) hqd_nn
  linarith

/-- Open-box tiling lower bound: packing `q^d` disjoint copies of `[0, L₁-1]^d` into `(ℤ/L₂ℤ)^d`
gives `a(L₂) ≥ (q L₁ / L₂)^d (a(L₁) - d / L₁)` whenever `q * L₁ ≤ L₂`. -/
private theorem tiling_lower_bound {d L₁ L₂ q : ℕ} [NeZero L₁] [NeZero L₂]
    (hL₁ : 4 ∣ L₁) (hL₂ : 4 ∣ L₂) (hqL : q * L₁ ≤ L₂) :
    (((q * L₁ : ℕ) : ℝ) / (L₂ : ℝ)) ^ d *
      (spinExchangeMax d L₁ Finset.univ / ((L₁ ^ d : ℕ) : ℝ) - (d : ℝ) / (L₁ : ℝ)) ≤
      spinExchangeMax d L₂ Finset.univ / ((L₂ ^ d : ℕ) : ℝ) := by
  have hL₁_pos : (0 : ℝ) < (L₁ : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L₁)
  have hL₂_pos : (0 : ℝ) < (L₂ : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L₂)
  have hL₁d_pos : (0 : ℝ) < ((L₁ ^ d : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne L₁))
  have hL₂d_pos : (0 : ℝ) < ((L₂ ^ d : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne L₂))
  have hcore : ∀ φ : SpinVec (FullSite d L₁), ‖φ‖ = 1 →
      ((q ^ d : ℕ) : ℝ) *
        ((⟪φ, spinExchangeOp d L₁ (FullSite d L₁) φ⟫_ℂ).re -
          (d : ℝ) * ((L₁ ^ d : ℕ) : ℝ) / (L₁ : ℝ)) ≤
        spinExchangeMax d L₂ (FullSite d L₂) := by
    intro φ hφ
    obtain ⟨Φ, hΦ_norm, hΦ_sing⟩ := exists_boxProduct_vec hqL φ hφ
    have hΦ_le : (⟪Φ, spinExchangeOp d L₂ (FullSite d L₂) Φ⟫_ℂ).re ≤
        spinExchangeMax d L₂ (FullSite d L₂) := le_spinExchangeMax d L₂ (FullSite d L₂) hΦ_norm
    let F₁ : Site d L₁ → Site d L₁ → ℝ := fun u v =>
      (⟪φ, spinSinglet (⟨u, Finset.mem_univ _⟩ : FullSite d L₁)
        ⟨v, Finset.mem_univ _⟩ φ⟫_ℂ).re
    let F₂ : Site d L₂ → Site d L₂ → ℝ := fun x y =>
      (⟪Φ, spinSinglet (⟨x, Finset.mem_univ _⟩ : FullSite d L₂)
        ⟨y, Finset.mem_univ _⟩ Φ⟫_ℂ).re
    have hE₁ : (⟪φ, spinExchangeOp d L₁ (FullSite d L₁) φ⟫_ℂ).re =
        ∑ u : Site d L₁, ∑ j : Fin d, F₁ u (u + Pi.single j 1) := by
      rw [spinExchangeOp_inner_re, ← torus_symm_edge_sum hL₁ F₁ (fun a b => by
        dsimp only [F₁]; rw [spinSinglet_symm])]
      congr 1
      rw [← Finset.sum_attach (FullSite d L₁)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_attach (FullSite d L₁)]
      rfl
    have hE₂ : (⟪Φ, spinExchangeOp d L₂ (FullSite d L₂) Φ⟫_ℂ).re =
        ∑ z : Site d L₂, ∑ j : Fin d, F₂ z (z + Pi.single j 1) := by
      rw [spinExchangeOp_inner_re, ← torus_symm_edge_sum hL₂ F₂ (fun a b => by
        dsimp only [F₂]; rw [spinSinglet_symm])]
      congr 1
      rw [← Finset.sum_attach (FullSite d L₂)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_attach (FullSite d L₂)]
      rfl
    have hstep := tiling_sum_step hqL F₁ F₂
      (fun z j => by
        have hne : (⟨z, Finset.mem_univ _⟩ : FullSite d L₂) ≠
            ⟨z + Pi.single j 1, Finset.mem_univ _⟩ := by
          intro h
          have h' := congrFun (congrArg Subtype.val h) j
          simp only [Pi.add_apply, Pi.single_eq_same] at h'
          exact one_ne_zero_zmod hL₂ (add_left_cancel (a := z j) (b := 0) (c := (1 : ZMod L₂))
            (by simpa using h')).symm
        exact spinSinglet_inner_re_nonneg hne Φ)
      (fun u j => by
        have hne : (⟨u, Finset.mem_univ _⟩ : FullSite d L₁) ≠
            ⟨u + Pi.single j 1, Finset.mem_univ _⟩ := by
          intro h
          have h' := congrFun (congrArg Subtype.val h) j
          simp only [Pi.add_apply, Pi.single_eq_same] at h'
          exact one_ne_zero_zmod hL₁ (add_left_cancel (a := u j) (b := 0) (c := (1 : ZMod L₁))
            (by simpa using h')).symm
        have hle := spinSinglet_inner_re_le_norm_sq hne φ
        rw [hφ, one_pow] at hle
        exact hle)
      (fun c u j hnw => by
        dsimp only [F₁, F₂]
        rw [← boxEmbed_add_single c u j hnw]
        have hne : u ≠ u + Pi.single j 1 := by
          intro h
          have := congrFun h j
          simp only [Pi.add_apply, Pi.single_eq_same] at this
          exact one_ne_zero_zmod hL₁ (add_left_cancel (a := u j) (b := 0) (c := (1 : ZMod L₁))
            (by simpa using this)).symm
        exact hΦ_sing c u (u + Pi.single j 1) hne)
    rw [hE₁]
    linarith
  have hmax : ((q ^ d : ℕ) : ℝ) *
      (spinExchangeMax d L₁ Finset.univ - (d : ℝ) * ((L₁ ^ d : ℕ) : ℝ) / (L₁ : ℝ)) ≤
      spinExchangeMax d L₂ Finset.univ := by
    by_cases hq0 : q = 0
    · subst hq0
      by_cases hd0 : d = 0
      · subst hd0
        simp only [Nat.cast_zero, zero_mul, zero_div, sub_zero, pow_zero, Nat.cast_one, one_mul]
        have h1 : spinExchangeMax 0 L₁ Finset.univ ≤ 0 := by
          refine csSup_le (spinExchangeMax_nonempty 0 L₁ Finset.univ) ?_
          rintro r ⟨ψ, _, rfl⟩
          rw [spinExchangeOp_inner_re]
          have : ∀ x y : FullSite 0 L₁, ¬(torusGraph 0 L₁).Adj x.1 y.1 := by
            rintro x y ⟨_, j, _⟩; exact Fin.elim0 j
          simp [this]
        linarith [spinExchangeMax_nonneg 0 L₂ Finset.univ]
      · simp [zero_pow hd0, spinExchangeMax_nonneg]
    · have hqd_pos : (0 : ℝ) < ((q ^ d : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_pos (Nat.pos_of_ne_zero hq0)
      by_contra hlt
      push Not at hlt
      let ε : ℝ := ((((q ^ d : ℕ) : ℝ) *
        (spinExchangeMax d L₁ Finset.univ - (d : ℝ) * ((L₁ ^ d : ℕ) : ℝ) / (L₁ : ℝ)) -
        spinExchangeMax d L₂ Finset.univ)) / (2 * ((q ^ d : ℕ) : ℝ))
      have hε : 0 < ε := div_pos (by linarith) (by linarith)
      obtain ⟨φ, hφ, hnear⟩ := exists_unit_near_spinExchangeMax d L₁ (FullSite d L₁) hε
      have hc := hcore φ hφ
      have h1 : ((q ^ d : ℕ) : ℝ) * (spinExchangeMax d L₁ Finset.univ - ε -
          (d : ℝ) * ((L₁ ^ d : ℕ) : ℝ) / (L₁ : ℝ)) <
          ((q ^ d : ℕ) : ℝ) * ((⟪φ, spinExchangeOp d L₁ (FullSite d L₁) φ⟫_ℂ).re -
          (d : ℝ) * ((L₁ ^ d : ℕ) : ℝ) / (L₁ : ℝ)) :=
        mul_lt_mul_of_pos_left (by linarith) hqd_pos
      have h2 : ((q ^ d : ℕ) : ℝ) * ε =
          ((((q ^ d : ℕ) : ℝ) *
            (spinExchangeMax d L₁ Finset.univ - (d : ℝ) * ((L₁ ^ d : ℕ) : ℝ) / (L₁ : ℝ)) -
            spinExchangeMax d L₂ Finset.univ)) / 2 := by
        dsimp only [ε]; field_simp [hqd_pos.ne']
      linarith
  rw [le_div_iff₀ hL₂d_pos]
  have halg : (((q * L₁ : ℕ) : ℝ) / (L₂ : ℝ)) ^ d *
      (spinExchangeMax d L₁ Finset.univ / ((L₁ ^ d : ℕ) : ℝ) - (d : ℝ) / (L₁ : ℝ)) *
      ((L₂ ^ d : ℕ) : ℝ) =
      ((q ^ d : ℕ) : ℝ) *
        (spinExchangeMax d L₁ Finset.univ - (d : ℝ) * ((L₁ ^ d : ℕ) : ℝ) / (L₁ : ℝ)) := by
    push_cast
    rw [div_pow, mul_pow]
    field_simp [hL₁_pos.ne', hL₂_pos.ne']
  linarith

/-- Section 1: Existence of the thermodynamic limit `a = lim_{L→∞} a_L` along positive multiples
of `4`, by box tiling using `0 ≤ P_{xy} ≤ 1`. -/
theorem spin_exchange_density_tendsto (d : ℕ) (_hd : 1 ≤ d) :
    ∃ a : ℝ, Filter.Tendsto
      (fun m : ℕ =>
        spinExchangeMax d (4 * (m + 1)) Finset.univ / (((4 * (m + 1)) ^ d : ℕ) : ℝ))
      Filter.atTop (nhds a) := by
  let f : ℕ → ℝ := fun m =>
    spinExchangeMax d (4 * (m + 1)) Finset.univ / (((4 * (m + 1)) ^ d : ℕ) : ℝ)
  have hf_nn : ∀ m, 0 ≤ f m := fun m => by
    dsimp only [f]
    exact div_nonneg (spinExchangeMax_nonneg d (4 * (m + 1)) Finset.univ) (Nat.cast_nonneg _)
  have hf_le : ∀ m, f m ≤ (d : ℝ) := fun m => by
    dsimp only [f]
    have hpos : (0 : ℝ) < (((4 * (m + 1)) ^ d : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_pos (by omega : 0 < 4 * (m + 1))
    rw [div_le_iff₀ hpos]
    exact spinExchangeMax_le_d_mul_vol d (4 * (m + 1)) ⟨m + 1, rfl⟩
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop f :=
    Filter.isBoundedUnder_of ⟨(d : ℝ), hf_le⟩
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop f :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop hf_nn
  let s : ℝ := Filter.limsup f Filter.atTop
  refine ⟨s, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  have hev_upper : ∀ᶠ m in Filter.atTop, f m < s + ε :=
    Filter.eventually_lt_of_limsup_lt (by linarith) hbdd
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev_upper
  have hfreq : ∃ᶠ m in Filter.atTop, s - ε / 3 < f m :=
    Filter.frequently_lt_of_lt_limsup hcobdd (by linarith)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((d : ℝ) / (ε / 3))
  obtain ⟨m₁, hm₁_ge, hm₁_gt⟩ := Filter.frequently_atTop.mp hfreq M₀
  let L₁ : ℕ := 4 * (m₁ + 1)
  have hL₁_pos : (0 : ℝ) < (L₁ : ℝ) := by
    dsimp only [L₁]; positivity
  have hwrap_small : (d : ℝ) / (L₁ : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ hL₁_pos]
    have hM : (M₀ : ℝ) < (L₁ : ℝ) := by
      have : M₀ < L₁ := by dsimp only [L₁]; omega
      exact_mod_cast this
    have h1 : (d : ℝ) < (M₀ : ℝ) * (ε / 3) :=
      (div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 3)).mp hM₀
    nlinarith
  set c : ℝ := f m₁ - (d : ℝ) / (L₁ : ℝ)
  have hc_gt : s - 2 * ε / 3 < c := by dsimp only [c]; linarith
  by_cases hc_pos : 0 < c
  · have hratio : Filter.Tendsto
        (fun m : ℕ => ((((4 * (m + 1)) / L₁ * L₁ : ℕ) : ℝ) / ((4 * (m + 1) : ℕ) : ℝ)) ^ d * c)
        Filter.atTop (nhds ((1 : ℝ) ^ d * c)) := by
      have h1 : Filter.Tendsto
          (fun m : ℕ => (((4 * (m + 1)) / L₁ * L₁ : ℕ) : ℝ) / ((4 * (m + 1) : ℕ) : ℝ))
          Filter.atTop (nhds 1) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (g := fun m : ℕ => 1 - (L₁ : ℝ) / ((4 * (m + 1) : ℕ) : ℝ))
          (h := fun _ => (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
        · have h0 : Filter.Tendsto (fun m : ℕ => (L₁ : ℝ) / ((4 * (m + 1) : ℕ) : ℝ))
              Filter.atTop (nhds 0) := by
            refine tendsto_const_nhds.div_atTop ?_
            have hden : Filter.Tendsto (fun m : ℕ => (4 : ℝ) * ((m + 1 : ℕ) : ℝ))
                Filter.atTop Filter.atTop :=
              Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
                (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
            refine hden.congr fun m => ?_
            push_cast; rfl
          simpa using tendsto_const_nhds.sub h0
        · intro m
          dsimp only
          have hLm_pos : (0 : ℝ) < ((4 * (m + 1) : ℕ) : ℝ) := by positivity
          rw [sub_div' hLm_pos.ne', one_mul, div_le_div_iff_of_pos_right hLm_pos]
          have hdivmod : 4 * (m + 1) = (4 * (m + 1)) / L₁ * L₁ + (4 * (m + 1)) % L₁ := by
            have := Nat.div_add_mod (4 * (m + 1)) L₁
            linarith
          have hmod_lt : (4 * (m + 1)) % L₁ < L₁ := Nat.mod_lt _ (by dsimp only [L₁]; omega)
          have hle_nat : 4 * (m + 1) ≤ (4 * (m + 1)) / L₁ * L₁ + L₁ := by omega
          have hle_real : ((4 * (m + 1) : ℕ) : ℝ) ≤
              (((4 * (m + 1)) / L₁ * L₁ : ℕ) : ℝ) + (L₁ : ℝ) := by exact_mod_cast hle_nat
          linarith
        · intro m
          dsimp only
          have hLm_pos : (0 : ℝ) < ((4 * (m + 1) : ℕ) : ℝ) := by positivity
          rw [div_le_one hLm_pos]
          exact_mod_cast Nat.div_mul_le_self (4 * (m + 1)) L₁
      exact (h1.pow d).mul_const c
    rw [one_pow, one_mul] at hratio
    have hev_lower : ∀ᶠ m in Filter.atTop,
        s - ε < ((((4 * (m + 1)) / L₁ * L₁ : ℕ) : ℝ) / ((4 * (m + 1) : ℕ) : ℝ)) ^ d * c :=
      (tendsto_order.mp hratio).1 (s - ε) (by linarith)
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev_lower
    refine ⟨max N₁ N₂, fun m hm => ?_⟩
    have hm1 : N₁ ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : N₂ ≤ m := le_trans (le_max_right _ _) hm
    have hup := hN₁ m hm1
    have hlo1 := hN₂ m hm2
    have hlo2 : ((((4 * (m + 1)) / L₁ * L₁ : ℕ) : ℝ) / ((4 * (m + 1) : ℕ) : ℝ)) ^ d * c ≤ f m :=
      tiling_lower_bound (d := d) (L₁ := L₁) (L₂ := 4 * (m + 1)) (q := (4 * (m + 1)) / L₁)
        ⟨m₁ + 1, rfl⟩ ⟨m + 1, rfl⟩ (Nat.div_mul_le_self _ _)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · refine ⟨N₁, fun m hm => ?_⟩
    have hup := hN₁ m hm
    have hnn := hf_nn m
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

end StrongExchangeTJ

end