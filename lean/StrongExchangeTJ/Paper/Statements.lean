-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongExchangeTJ.Defs.All
import StrongExchangeTJ.Proofs.GroundStates
import StrongExchangeTJ.Proofs.SpinBridge
import StrongExchangeTJ.Proofs.AndersonAndDimer
import StrongExchangeTJ.Proofs.ReflectionPositivity
import StrongExchangeTJ.Proofs.Chessboard
import StrongExchangeTJ.Proofs.ThermodynamicAndTrial
import StrongExchangeTJ.Proofs.Isoperimetry

/-! # Statements and Proofs of All Main Results and Lemmas of the Paper

Theorem, corollary, and lemma numbers match version 1 of the paper:
- Section 1: existence of `a = lim_{L→∞} a_L` and `a_L = -E(N)/(JN)`
- Theorem 1.1: operator lower bound `H ≥ -a_L J N_e + (λ_L J - |t|) B` and `a_L`, `λ_L` lower bounds
- Corollary 1.2: finite-volume two-sided energy bounds, ground-state `⟨B⟩` bound, and
  thermodynamic limit `E(N_e)/N → -a J (1 - δ)`
- Corollary 1.3: cluster bounds in `d = 1` (part (i)) and general `d ≥ 1` (part (ii)), for both
  holes and electrons
- Abstract / remark after Corollary 1.3: fraction of holes (and electrons) outside the `n` largest
  clusters bounded by `C n^{-1/d}` uniformly in `L` for `J > 16 d (2 d - 1) |t|`
- Section 1 remark: finite-range complex Hermitian hopping extension
- Lemma 2.1: reflection positivity with holes
- Lemma 2.2: two-site block chessboard estimate
- Lemma 2.3: static exchange bound `A(S) ≤ a_L |S| - λ_L b(S)`
- Non-vacuity witness: existence of ground states in every sector `0 ≤ N_e ≤ L^d`
-/

@[expose] public section

noncomputable section

namespace StrongExchangeTJ

open scoped BigOperators InnerProductSpace

/-- Lemma 2.1 (Reflection positivity with holes): For `d ≥ 1`, `0 < L` with `4 ∣ L`, any coordinate
direction `j`, any cut `k : ZMod L`, and subsets `S_-, S_+ ⊆ Λ_-`,
`A(S_-, S_+) ≤ (1/2) A(S_-, S_-) + (1/2) A(S_+, S_+)`. -/
theorem lemma_2_1_reflection_positivity (d L : ℕ) [NeZero L] (hd : 1 ≤ d) (hL : 4 ∣ L)
    (j : Fin d) (k : ZMod L) (Sminus Splus : Finset (Site d L))
    (hminus : Sminus ⊆ halfTorus d L j k) (hplus : Splus ⊆ halfTorus d L j k) :
    exchangeMax d L (glueHalves d L j k Sminus Splus) ≤
      (1 / 2 : ℝ) * exchangeMax d L (glueHalves d L j k Sminus Sminus) +
        (1 / 2 : ℝ) * exchangeMax d L (glueHalves d L j k Splus Splus) := by
  rw [exchangeMax_eq_spinExchangeMax, exchangeMax_eq_spinExchangeMax,
    exchangeMax_eq_spinExchangeMax]
  exact spin_reflection_positivity d L hd hL j k Sminus Splus hminus hplus

/-- Lemma 2.2 (Block chessboard estimate): For `d ≥ 1`, `0 < L` with `4 ∣ L`, any coordinate
direction `j`, parity offset `p : Fin 2`, and `S ⊆ Λ`,
`A(S) ≤ ∑_Q (2 / N) A(S_{c_Q(S)})`. -/
theorem lemma_2_2_chessboard (d L : ℕ) [NeZero L] (hd : 1 ≤ d) (hL : 4 ∣ L)
    (j : Fin d) (p : Fin 2) (S : Finset (Site d L)) :
    exchangeMax d L S ≤
      ∑ q ∈ blockHeads d L j p,
        (2 / ((L ^ d : ℕ) : ℝ)) *
          exchangeMax d L (blockPattern d L j p (blockContent d L j p S q)) := by
  exact abstract_chessboard d L hd hL j p (exchangeMax d L)
    (fun i k Sminus Splus _ hm hp =>
      lemma_2_1_reflection_positivity d L hd hL i k Sminus Splus hm hp) S

/-- Helper: `exchangeMax d L ∅ = 0`. -/
private lemma exchangeMax_empty (d L : ℕ) [NeZero L] : exchangeMax d L ∅ = 0 := by
  rw [exchangeMax_eq_spinExchangeMax]
  unfold spinExchangeMax
  have hzero : ∀ φ : SpinVec (∅ : Finset (Site d L)),
      (⟪φ, spinExchangeOp d L ∅ φ⟫_ℂ).re = 0 := by
    intro φ
    unfold spinExchangeOp
    simp
  have hset : {r : ℝ | ∃ φ : SpinVec (∅ : Finset (Site d L)),
      ‖φ‖ = 1 ∧ r = (⟪φ, spinExchangeOp d L ∅ φ⟫_ℂ).re} = {0} := by
    ext r
    constructor
    · rintro ⟨φ, _, rfl⟩; simp [hzero φ]
    · rintro rfl
      let φ0 : SpinVec (∅ : Finset (Site d L)) :=
        WithLp.toLp 2 (Pi.single (fun x => absurd x.2 (Finset.notMem_empty _)) (1 : ℂ))
      have hnorm : ‖φ0‖ = 1 := by
        have hsq : ‖φ0‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hcard : Fintype.card ((∅ : Finset (Site d L)) → Fin 2) = 1 := by simp
          have huniq : ∀ σ : (∅ : Finset (Site d L)) → Fin 2,
              σ = fun x => absurd x.2 (Finset.notMem_empty _) :=
            fun σ => funext fun x => absurd x.2 (Finset.notMem_empty _)
          simp [φ0, huniq]
        nlinarith [norm_nonneg φ0]
      exact ⟨φ0, hnorm, (hzero φ0).symm⟩
  rw [hset, csSup_singleton]

/-- Helper: upper bound `(2 / N) * A(S_{b}) ≤ d / 2` via Anderson's bound. -/
private lemma exchangeMax_singleton_pattern_le (d L : ℕ) [NeZero L] (hd : 1 ≤ d) (hL : 4 ∣ L)
    (j : Fin d) (p : Fin 2) (b : Fin 2) :
    (2 / ((L ^ d : ℕ) : ℝ)) * exchangeMax d L (blockPattern d L j p {b}) ≤ (d : ℝ) / 2 := by
  have hNpos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero d (NeZero.ne L))
  obtain ⟨hcard, hdeg⟩ := blockPattern_singleton_card_and_deg d L hd hL j p b
  let S := blockPattern d L j p {b}
  have hA : exchangeMax d L S ≤ (1 / 2 : ℝ) * (S.card : ℝ) * (d : ℝ) := by
    rw [exchangeMax_eq_spinExchangeMax]
    unfold spinExchangeMax
    apply csSup_le
    · let φ0 : SpinVec S := WithLp.toLp 2 (Pi.single (fun _ => (0 : Fin 2)) (1 : ℂ))
      have hnorm : ‖φ0‖ = 1 := by
        have hsq : ‖φ0‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          have ht : ∀ σ : S → Fin 2, ‖φ0 σ‖ ^ 2 = if σ = (fun _ => (0 : Fin 2)) then (1 : ℝ) else 0 :=
            fun σ => by
              by_cases h : σ = fun _ => (0 : Fin 2)
              · subst h; simp [φ0]
              · simp [φ0, h]
          simp [ht]
        nlinarith [norm_nonneg φ0]
      exact ⟨_, φ0, hnorm, rfl⟩
    · rintro r ⟨φ, hφn, rfl⟩
      unfold spinExchangeOp
      simp only [LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, inner_smul_right,
        inner_sum]
      have hre : ((1 / 2 : ℂ) * ∑ x : S, ∑ y : S,
          ⟪φ, (if (torusGraph d L).Adj x.1 y.1 then spinSinglet x y else 0) φ⟫_ℂ).re =
          (1 / 2 : ℝ) * ∑ x : S, ∑ y : S,
            if (torusGraph d L).Adj x.1 y.1 then (⟪φ, spinSinglet x y φ⟫_ℂ).re else 0 := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.re_sum]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
      rw [hre]
      have hxle : ∀ x : S,
          (∑ y : S, if (torusGraph d L).Adj x.1 y.1 then (⟪φ, spinSinglet x y φ⟫_ℂ).re else 0) ≤
            (d : ℝ) := by
        intro x
        let Nbs : Finset S := Finset.univ.filter fun y : S => (torusGraph d L).Adj x.1 y.1
        have hxnot : x ∉ Nbs := by
          simp [Nbs, (torusGraph d L).loopless.irrefl x.1]
        have hsum_eq : (∑ y : S, if (torusGraph d L).Adj x.1 y.1 then
            (⟪φ, spinSinglet x y φ⟫_ℂ).re else 0) =
            ∑ y ∈ Nbs, (⟪φ, spinSinglet x y φ⟫_ℂ).re := by
          rw [Finset.sum_filter]
        rw [hsum_eq]
        have hand := anderson_bound x Nbs hxnot φ
        rw [hφn, one_pow, mul_one] at hand
        have hNbCard : Nbs.card = 2 * d - 1 := by
          have hbij : Nbs.card = (S.filter fun y => (torusGraph d L).Adj x.1 y).card := by
            refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
            · intro y hy
              simp only [Nbs, Finset.mem_filter, Finset.mem_univ, true_and] at hy
              exact Finset.mem_filter.mpr ⟨y.2, hy⟩
            · intro y₁ _ y₂ _ hEq; exact Subtype.ext hEq
            · intro y hy
              simp only [Finset.mem_filter] at hy
              exact ⟨⟨y, hy.1⟩, by simp [Nbs, hy.2], rfl⟩
          rw [hbij]
          exact hdeg x.1 x.2
        have hcast : ((Nbs.card : ℝ) + 1) / 2 = (d : ℝ) := by
          rw [hNbCard]
          have hd2 : 1 ≤ 2 * d := by omega
          rw [Nat.cast_sub hd2]
          push_cast
          ring
        linarith
      calc (1 / 2 : ℝ) * ∑ x : S, ∑ y : S,
            (if (torusGraph d L).Adj x.1 y.1 then (⟪φ, spinSinglet x y φ⟫_ℂ).re else 0)
          ≤ (1 / 2 : ℝ) * ∑ _x : S, (d : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hxle x) (by norm_num)
        _ = (1 / 2 : ℝ) * (S.card : ℝ) * (d : ℝ) := by simp [mul_assoc]
  have hScardR : 2 * (S.card : ℝ) = ((L ^ d : ℕ) : ℝ) := by exact_mod_cast hcard
  have h1 : (2 / ((L ^ d : ℕ) : ℝ)) * exchangeMax d L S ≤
      (2 / ((L ^ d : ℕ) : ℝ)) * ((1 / 2 : ℝ) * (S.card : ℝ) * (d : ℝ)) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have h2 : (2 / ((L ^ d : ℕ) : ℝ)) * ((1 / 2 : ℝ) * (S.card : ℝ) * (d : ℝ)) = (d : ℝ) / 2 := by
    field_simp [hNpos.ne']
    linarith
  linarith

/-- Lemma 2.3 (Static exchange bound): For `d ≥ 1`, `0 < L` with `4 ∣ L`, and `S ⊆ Λ`,
`A(S) ≤ a_L |S| - λ_L b(S)`. -/
theorem lemma_2_3_static_bound (d L : ℕ) [NeZero L] (hd : 1 ≤ d) (hL : 4 ∣ L)
    (S : Finset (Site d L)) :
    exchangeMax d L S ≤ aL d L * (S.card : ℝ) - lambdaL d L * (bondBoundary d L S : ℝ) := by
  have hNpos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero d (NeZero.ne L))
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hjp : ∀ (j : Fin d) (p : Fin 2),
      exchangeMax d L S ≤ aL d L * (S.card : ℝ) -
        (aL d L - (d : ℝ) / 2) *
          (((blockHeads d L j p).filter fun q => (blockContent d L j p S q).card = 1).card : ℝ) := by
    intro j p
    have hchess := lemma_2_2_chessboard d L hd hL j p S
    have hterm : ∀ q ∈ blockHeads d L j p,
        (2 / ((L ^ d : ℕ) : ℝ)) *
          exchangeMax d L (blockPattern d L j p (blockContent d L j p S q)) ≤
        (if (blockContent d L j p S q).card = 2 then 2 * aL d L else 0) +
        (if (blockContent d L j p S q).card = 1 then (d : ℝ) / 2 else 0) := by
      intro q _
      set c := blockContent d L j p S q
      have hcard_le : c.card ≤ 2 := (Finset.card_le_univ c).trans (by simp)
      interval_cases hc : c.card
      · have hc0 : c = ∅ := Finset.card_eq_zero.mp hc
        rw [hc0, blockPattern_empty, exchangeMax_empty]
        simp
      · obtain ⟨b, hcb⟩ := Finset.card_eq_one.mp hc
        rw [hcb]
        simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, zero_add]
        exact exchangeMax_singleton_pattern_le d L hd hL j p b
      · have hcu : c = Finset.univ := Finset.eq_univ_of_card c (by simpa using hc)
        rw [hcu, blockPattern_univ]
        simp only [Finset.card_univ, Fintype.card_fin, ↓reduceIte, OfNat.ofNat_ne_one, add_zero]
        unfold aL
        field_simp [hNpos.ne']
        exact le_refl _
    have hsum := hchess.trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite] at hsum
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero] at hsum
    have hcnt : 2 * (((blockHeads d L j p).filter fun q => (blockContent d L j p S q).card = 2).card : ℝ) +
        (((blockHeads d L j p).filter fun q => (blockContent d L j p S q).card = 1).card : ℝ) =
        (S.card : ℝ) := by
      exact_mod_cast blockContent_card_sum d L hd hL j p S
    have hrew : (((blockHeads d L j p).filter fun q => (blockContent d L j p S q).card = 2).card : ℝ) *
          (2 * aL d L) +
        (((blockHeads d L j p).filter fun q => (blockContent d L j p S q).card = 1).card : ℝ) *
          ((d : ℝ) / 2) =
        aL d L * (S.card : ℝ) -
          (aL d L - (d : ℝ) / 2) *
            (((blockHeads d L j p).filter fun q => (blockContent d L j p S q).card = 1).card : ℝ) := by
      rw [← hcnt]; ring
    linarith
  have havg : ∑ j : Fin d, ∑ p : Fin 2, exchangeMax d L S ≤
      ∑ j : Fin d, ∑ p : Fin 2,
        (aL d L * (S.card : ℝ) -
          (aL d L - (d : ℝ) / 2) *
            (((blockHeads d L j p).filter fun q => (blockContent d L j p S q).card = 1).card : ℝ)) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun p _ => hjp j p
  have hLHS : (∑ _j : Fin d, ∑ _p : Fin 2, exchangeMax d L S) =
      (2 * (d : ℝ)) * exchangeMax d L S := by
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  have hRHS : (∑ j : Fin d, ∑ p : Fin 2,
        (aL d L * (S.card : ℝ) -
          (aL d L - (d : ℝ) / 2) *
            (((blockHeads d L j p).filter fun q => (blockContent d L j p S q).card = 1).card : ℝ))) =
      (2 * (d : ℝ)) * (aL d L * (S.card : ℝ)) -
        (aL d L - (d : ℝ) / 2) * (bondBoundary d L S : ℝ) := by
    have h2 : (∑ j : Fin d, ∑ p : Fin 2,
        (((blockHeads d L j p).filter fun q => (blockContent d L j p S q).card = 1).card : ℝ)) =
        (bondBoundary d L S : ℝ) := by
      exact_mod_cast sum_block_boundary_eq d L hd hL S
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h2]
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hLHS, hRHS] at havg
  unfold lambdaL
  have h2d : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hdiv := div_le_div_of_nonneg_right havg h2d.le
  field_simp [h2d.ne'] at hdiv ⊢
  linarith

/-- Theorem 1.1: For `d ≥ 1`, `0 < L` with `4 ∣ L`, `t ∈ ℝ`, `J > 0`, and `N_e ≤ L^d`:
(1.2) `H ≥ -a_L J N_e + (λ_L J - |t|) B` on the `N_e`-electron no-double-occupancy sector;
(1.3) `a_L ≥ d / 2 + 1 / (8 (2 d - 1))` and `λ_L ≥ 1 / (16 d (2 d - 1))`. -/
theorem theorem_1_1 (d L : ℕ) [NeZero L] (hd : 1 ≤ d) (hL : 4 ∣ L)
    (t J : ℝ) (hJ : 0 < J) (N_e : ℕ) (_hNe : N_e ≤ L ^ d) :
    (∀ ψ : Fock (Site d L × Fin 2), ψ ∈ tjSector d L N_e →
      (-aL d L * J * (N_e : ℝ)) * ‖ψ‖ ^ 2 +
          (lambdaL d L * J - |t|) * (⟪ψ, boundaryOp d L ψ⟫_ℂ).re ≤
        (⟪ψ, tJHam d L t J ψ⟫_ℂ).re) ∧
    (d : ℝ) / 2 + 1 / (8 * (2 * (d : ℝ) - 1)) ≤ aL d L ∧
    1 / (16 * (d : ℝ) * (2 * (d : ℝ) - 1)) ≤ lambdaL d L := by
  have hNpos : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero d (NeZero.ne L))
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h2d1 : (0 : ℝ) < 2 * (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have haL : (d : ℝ) / 2 + 1 / (8 * (2 * (d : ℝ) - 1)) ≤ aL d L := by
    obtain ⟨φ, hφn, htrial⟩ := dimer_trial_state d L hd hL
    unfold aL
    rw [le_div_iff₀ hNpos, exchangeMax_eq_spinExchangeMax]
    let φ' : SpinVec (Finset.univ : Finset (Site d L)) :=
      WithLp.toLp 2 fun σ => φ (fun x => σ ⟨x, Finset.mem_univ x⟩)
    have hφ'n : ‖φ'‖ = 1 := by
      have hsq : ‖φ'‖ ^ 2 = ‖φ‖ ^ 2 := by
        simp_rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_bij (fun σ _ => fun x => σ ⟨x, Finset.mem_univ x⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro σ₁ _ σ₂ _ hEq
          funext ⟨x, hx⟩
          exact congrFun hEq x
        · intro τ _
          exact ⟨fun x => τ x.1, Finset.mem_univ _, rfl⟩
      rw [hφn] at hsq
      nlinarith [norm_nonneg φ']
    have hval : (⟪φ', spinExchangeOp d L Finset.univ φ'⟫_ℂ).re =
        (1 / 2 : ℝ) * ∑ x : Site d L, ∑ y : Site d L,
          if (torusGraph d L).Adj x y then (⟪φ, spinSinglet x y φ⟫_ℂ).re else 0 := by
      unfold spinExchangeOp
      simp only [LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, inner_smul_right,
        inner_sum]
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      rw [← Finset.sum_coe_sort (Finset.univ : Finset (Site d L))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.re_sum, ← Finset.sum_coe_sort (Finset.univ : Finset (Site d L))]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs
      · congr 1
        simp only [PiLp.inner_apply, RCLike.inner_apply]
        refine Finset.sum_bij (fun σ _ => fun z => σ ⟨z, Finset.mem_univ z⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro σ₁ _ σ₂ _ hEq; funext ⟨z, hz⟩; exact congrFun hEq z
        · intro τ _; exact ⟨fun z => τ z.1, Finset.mem_univ _, rfl⟩
        · intro σ _
          change (if σ x = σ y then (0 : ℂ) else
              (1 / 2 : ℂ) * (φ' σ - φ' (swapSpin x y σ))) * (starRingEnd ℂ) (φ' σ) =
            (if σ ⟨x.1, Finset.mem_univ x.1⟩ = σ ⟨y.1, Finset.mem_univ y.1⟩ then (0 : ℂ) else
              (1 / 2 : ℂ) * (φ (fun z => σ ⟨z, Finset.mem_univ z⟩) -
                φ (swapSpin x.1 y.1 (fun z => σ ⟨z, Finset.mem_univ z⟩)))) *
              (starRingEnd ℂ) (φ (fun z => σ ⟨z, Finset.mem_univ z⟩))
          split_ifs
          · rfl
          · have hswap : φ' (swapSpin x y σ) = φ (swapSpin x.1 y.1 (fun z => σ ⟨z, Finset.mem_univ z⟩)) := by
              dsimp only [φ', PiLp.toLp_apply, swapSpin]
              refine congrArg (fun f => φ f) ?_
              funext z
              by_cases hzy : z = y.1
              · subst hzy; simp [Function.update_self]
              · by_cases hzx : z = x.1
                · subst hzx
                  have hne : (⟨x.1, Finset.mem_univ x.1⟩ : (Finset.univ : Finset (Site d L))) ≠ y :=
                    fun h => hzy (congrArg Subtype.val h)
                  simp [Function.update_of_ne hzy, Function.update_of_ne hne, Function.update_self]
                · have hney : (⟨z, Finset.mem_univ z⟩ : (Finset.univ : Finset (Site d L))) ≠ y :=
                    fun h => hzy (congrArg Subtype.val h)
                  have hnex : (⟨z, Finset.mem_univ z⟩ : (Finset.univ : Finset (Site d L))) ≠ x :=
                    fun h => hzx (congrArg Subtype.val h)
                  simp [Function.update_of_ne hzy, Function.update_of_ne hzx,
                    Function.update_of_ne hney, Function.update_of_ne hnex]
            rw [hswap]
      · simp
    have hbdd : BddAbove {r : ℝ | ∃ ψ : SpinVec (Finset.univ : Finset (Site d L)),
        ‖ψ‖ = 1 ∧ r = (⟪ψ, spinExchangeOp d L Finset.univ ψ⟫_ℂ).re} := by
      let f : SpinVec (Finset.univ : Finset (Site d L)) →L[ℂ]
          SpinVec (Finset.univ : Finset (Site d L)) :=
        LinearMap.toContinuousLinearMap (spinExchangeOp d L Finset.univ)
      refine ⟨‖f‖, ?_⟩
      rintro r ⟨ψ, hψn, rfl⟩
      have h1 : (⟪ψ, spinExchangeOp d L Finset.univ ψ⟫_ℂ).re ≤ ‖⟪ψ, spinExchangeOp d L Finset.univ ψ⟫_ℂ‖ :=
        Complex.re_le_norm _
      have h2 : ‖⟪ψ, spinExchangeOp d L Finset.univ ψ⟫_ℂ‖ ≤ ‖ψ‖ * ‖spinExchangeOp d L Finset.univ ψ‖ :=
        norm_inner_le_norm _ _
      have h3 : ‖spinExchangeOp d L Finset.univ ψ‖ ≤ ‖f‖ * ‖ψ‖ := f.le_opNorm ψ
      rw [hψn, one_mul] at h2
      rw [hψn, mul_one] at h3
      linarith
    exact htrial.trans (hval ▸ le_csSup hbdd ⟨φ', hφ'n, rfl⟩)
  have hlam : 1 / (16 * (d : ℝ) * (2 * (d : ℝ) - 1)) ≤ lambdaL d L := by
    unfold lambdaL
    have hdiff : 1 / (8 * (2 * (d : ℝ) - 1)) ≤ aL d L - (d : ℝ) / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (show (0 : ℝ) ≤ 1 / (2 * (d : ℝ)) by positivity)
    have hEq : (1 / (2 * (d : ℝ))) * (1 / (8 * (2 * (d : ℝ) - 1))) =
        1 / (16 * (d : ℝ) * (2 * (d : ℝ) - 1)) := by
      field_simp [hdpos.ne', h2d1.ne']
      ring
    linarith
  refine ⟨?_, haL, hlam⟩
  intro ψ hψ
  unfold tJHam
  rw [LinearMap.sub_apply, inner_sub_right, Complex.sub_re]
  have hex_re : (⟪ψ, ((J : ℂ) • exchangeOp d L) ψ⟫_ℂ).re = J * (⟪ψ, exchangeOp d L ψ⟫_ℂ).re := by
    rw [LinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul]
  rw [hex_re]
  have hhop := hoppingOp_bound t hψ.1
  have hhop_lb : -(|t| * (⟪ψ, boundaryOp d L ψ⟫_ℂ).re) ≤
      (⟪ψ, (-(t : ℂ) • (projectionOp (Site d L) * hoppingOp (torusGraph d L) *
        projectionOp (Site d L))) ψ⟫_ℂ).re := by
    linarith [neg_abs_le (⟪ψ, (-(t : ℂ) • (projectionOp (Site d L) * hoppingOp (torusGraph d L) *
        projectionOp (Site d L))) ψ⟫_ℂ).re]
  have hex := exchangeOp_inner_le_sum_sectorProj hψ
  have hstatic : ∑ S ∈ (Finset.univ : Finset (Finset (Site d L))).filter (fun S => S.card = N_e),
      exchangeMax d L S * ‖sectorProj S ψ‖ ^ 2 ≤
      aL d L * (N_e : ℝ) * ‖ψ‖ ^ 2 - lambdaL d L * (⟪ψ, boundaryOp d L ψ⟫_ℂ).re := by
    rw [norm_sq_eq_sum_sectorProj hψ, boundaryOp_inner_eq_sum_sectorProj hψ,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun S hS => ?_
    have hScard : S.card = N_e := (Finset.mem_filter.mp hS).2
    have hst := lemma_2_3_static_bound d L hd hL S
    rw [hScard] at hst
    have hmul := mul_le_mul_of_nonneg_right hst (sq_nonneg ‖sectorProj S ψ‖)
    linarith
  have hex_ub : J * (⟪ψ, exchangeOp d L ψ⟫_ℂ).re ≤
      J * (aL d L * (N_e : ℝ) * ‖ψ‖ ^ 2 - lambdaL d L * (⟪ψ, boundaryOp d L ψ⟫_ℂ).re) :=
    mul_le_mul_of_nonneg_left (hex.trans hstatic) hJ.le
  linarith

/-- Section 1: For every dimension `d ≥ 1`, the finite-volume Heisenberg exchange energy per site
`a_L = A(Λ)/N` equals `-E(N)/(J N)` for every `L` with `0 < L` and `4 ∣ L`, `t ∈ ℝ`, and `J > 0`,
and converges along positive multiples of `4` to `a = exchangeDensity d`, with
`a ≥ d / 2 + 1 / (8 (2 d - 1))` and `λ = (a - d/2) / (2 d) ≥ 1 / (16 d (2 d - 1))`. -/
theorem section_1_exchange_density (d : ℕ) (hd : 1 ≤ d) :
    Filter.Tendsto (fun m : ℕ => aL d (4 * (m + 1))) Filter.atTop (nhds (exchangeDensity d)) ∧
    (∀ (L : ℕ) [NeZero L], 4 ∣ L → ∀ (t J : ℝ), 0 < J →
      aL d L = -tjEnergy d L t J (L ^ d) / (J * ((L ^ d : ℕ) : ℝ))) ∧
    (d : ℝ) / 2 + 1 / (8 * (2 * (d : ℝ) - 1)) ≤ exchangeDensity d ∧
    1 / (16 * (d : ℝ) * (2 * (d : ℝ) - 1)) ≤ lambdaLim d := by
  obtain ⟨a, ha⟩ := spin_exchange_density_tendsto d hd
  have hseq : (fun m : ℕ => aL d (4 * (m + 1))) =
      fun m : ℕ => spinExchangeMax d (4 * (m + 1)) Finset.univ / (((4 * (m + 1)) ^ d : ℕ) : ℝ) := by
    ext m
    unfold aL
    rw [exchangeMax_eq_spinExchangeMax]
  have htend_a : Filter.Tendsto (fun m : ℕ => aL d (4 * (m + 1))) Filter.atTop (nhds a) := by
    rw [hseq]; exact ha
  have ha_eq : exchangeDensity d = a := htend_a.limsup_eq
  have htend : Filter.Tendsto (fun m : ℕ => aL d (4 * (m + 1))) Filter.atTop (nhds (exchangeDensity d)) := by
    rwa [ha_eq]
  have hal_lb : (d : ℝ) / 2 + 1 / (8 * (2 * (d : ℝ) - 1)) ≤ exchangeDensity d := by
    refine ge_of_tendsto htend (Filter.Eventually.of_forall fun m => ?_)
    have h4 : 4 ∣ 4 * (m + 1) := dvd_mul_right 4 (m + 1)
    exact (theorem_1_1 d (4 * (m + 1)) hd h4 0 1 zero_lt_one 0 (Nat.zero_le _)).2.1
  have hlam_lb : 1 / (16 * (d : ℝ) * (2 * (d : ℝ) - 1)) ≤ lambdaLim d := by
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have h2d1 : (0 : ℝ) < 2 * (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    unfold lambdaLim
    have hdiff : 1 / (8 * (2 * (d : ℝ) - 1)) ≤ exchangeDensity d - (d : ℝ) / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (show (0 : ℝ) ≤ 1 / (2 * (d : ℝ)) by positivity)
    have hEq : (1 / (2 * (d : ℝ))) * (1 / (8 * (2 * (d : ℝ) - 1))) =
        1 / (16 * (d : ℝ) * (2 * (d : ℝ) - 1)) := by
      field_simp [hdpos.ne', h2d1.ne']
      ring
    linarith
  exact ⟨htend, fun L _ _ t J hJ => aL_eq_neg_tjEnergy t J hJ, hal_lb, hlam_lb⟩

/-- Corollary 1.2 (finite-volume bounds): For `d ≥ 1`, `0 < L` with `4 ∣ L`, `t ∈ ℝ`, `J > 0`,
`N_e ≤ L^d`, and `|t| < λ_L J` (which holds whenever `16 d (2 d - 1) |t| < J`):
`(λ_L J - |t|) b_min(N_e) ≤ E(N_e) + a_L J N_e ≤ (a_L / (2 d)) J b_min(N_e)`,
and in every ground state `ρ` on the `N_e`-electron sector, `⟨B⟩_ρ ≤ γ_L b_min(N_e)`. -/
theorem corollary_1_2_finite_volume (d L : ℕ) [NeZero L] (hd : 1 ≤ d) (hL : 4 ∣ L)
    (t J : ℝ) (hJ : 0 < J) (N_e : ℕ) (hNe : N_e ≤ L ^ d)
    (hstrong : |t| < lambdaL d L * J) :
    (lambdaL d L * J - |t|) * (bMin d L N_e : ℝ) ≤
      tjEnergy d L t J N_e + aL d L * J * (N_e : ℝ) ∧
    tjEnergy d L t J N_e + aL d L * J * (N_e : ℝ) ≤
      (aL d L / (2 * (d : ℝ))) * J * (bMin d L N_e : ℝ) ∧
    (∀ ρ : Module.End ℂ (Fock (Site d L × Fin 2)),
      IsGroundState (tJHam d L t J) (tjSector d L N_e) ρ →
      stateExpect (boundaryOp d L) ρ ≤ gammaL d L t J * (bMin d L N_e : ℝ)) := by
  have hmain := (theorem_1_1 d L hd hL t J hJ N_e hNe).1
  have hpos_coeff : 0 < lambdaL d L * J - |t| := sub_pos.mpr hstrong
  have hlb : (lambdaL d L * J - |t|) * (bMin d L N_e : ℝ) ≤
      tjEnergy d L t J N_e + aL d L * J * (N_e : ℝ) := by
    have hle : -aL d L * J * (N_e : ℝ) + (lambdaL d L * J - |t|) * (bMin d L N_e : ℝ) ≤
        tjEnergy d L t J N_e := by
      apply le_groundEnergy_of_forall _ _ (tjSector_exists_unit d L N_e hNe)
      intro ψ hψ hψn
      have h1 := hmain ψ hψ
      rw [hψn, one_pow, mul_one] at h1
      have hB : (bMin d L N_e : ℝ) ≤ (⟪ψ, boundaryOp d L ψ⟫_ℂ).re := by
        rw [boundaryOp_inner_eq_sum_sectorProj hψ]
        have hnorm : 1 = ∑ S ∈ (Finset.univ : Finset (Finset (Site d L))).filter (fun S => S.card = N_e),
            ‖sectorProj S ψ‖ ^ 2 := by
          rw [← norm_sq_eq_sum_sectorProj hψ, hψn, one_pow]
        calc (bMin d L N_e : ℝ)
            = (bMin d L N_e : ℝ) * ∑ S ∈ (Finset.univ : Finset (Finset (Site d L))).filter (fun S => S.card = N_e),
                ‖sectorProj S ψ‖ ^ 2 := by rw [← hnorm, mul_one]
          _ = ∑ S ∈ (Finset.univ : Finset (Finset (Site d L))).filter (fun S => S.card = N_e),
                (bMin d L N_e : ℝ) * ‖sectorProj S ψ‖ ^ 2 := Finset.mul_sum _ _ _
          _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Site d L))).filter (fun S => S.card = N_e),
                (bondBoundary d L S : ℝ) * ‖sectorProj S ψ‖ ^ 2 := by
              refine Finset.sum_le_sum fun S hS => ?_
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have hle_b : bMin d L N_e ≤ bondBoundary d L S :=
                Nat.sInf_le ⟨S, (Finset.mem_filter.mp hS).2, rfl⟩
              exact_mod_cast hle_b
      nlinarith
    linarith
  have hub : tjEnergy d L t J N_e + aL d L * J * (N_e : ℝ) ≤
      (aL d L / (2 * (d : ℝ))) * J * (bMin d L N_e : ℝ) := by
    have hcard : N_e ≤ (Finset.univ : Finset (Site d L)).card := by
      simpa [Site, ZMod.card] using hNe
    have hne : {k : ℕ | ∃ S : Finset (Site d L), S.card = N_e ∧ k = bondBoundary d L S}.Nonempty := by
      obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq hcard
      exact ⟨bondBoundary d L S, S, hS, rfl⟩
    have hmem_sInf := Nat.sInf_mem hne
    rcases hmem_sInf with ⟨S₀, hS₀card, hS₀b⟩
    obtain ⟨ψ₀, hψ₀S, hψ₀n, hψ₀min⟩ := groundEnergy_attained (-exchangeOp d L)
      (fixedSiteSector d L S₀) (fixedSiteSector_exists_unit d L S₀)
    have hψ₀sec : ψ₀ ∈ tjSector d L N_e := by
      refine ⟨fun C hnd => hψ₀S C (fun h => hnd h.1), fun C hcard' => ?_⟩
      by_cases hnd : NoDouble C
      · apply hψ₀S C
        intro ⟨_, hocc⟩
        apply hcard'
        rw [noDouble_card_eq_occSites hnd, hocc, hS₀card]
      · exact hψ₀S C (fun h => hnd h.1)
    have hE_le : tjEnergy d L t J N_e ≤ (⟪ψ₀, tJHam d L t J ψ₀⟫_ℂ).re :=
      groundEnergy_le_of_unit _ _ ψ₀ hψ₀sec hψ₀n
    have hhop0 : (⟪ψ₀, (-(t : ℂ) • (projectionOp (Site d L) * hoppingOp (torusGraph d L) *
        projectionOp (Site d L))) ψ₀⟫_ℂ).re = 0 := by
      rw [LinearMap.smul_apply, inner_smul_right, fixedSiteSector_hopping_zero S₀ hψ₀S, mul_zero,
        Complex.zero_re]
    have hval0 : (⟪ψ₀, tJHam d L t J ψ₀⟫_ℂ).re = -J * exchangeMax d L S₀ := by
      unfold tJHam exchangeMax
      rw [LinearMap.sub_apply, inner_sub_right, Complex.sub_re, hhop0, zero_sub,
        LinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul]
      have hneg : -(⟪ψ₀, exchangeOp d L ψ₀⟫_ℂ).re =
          groundEnergy (-exchangeOp d L) (fixedSiteSector d L S₀) := by
        rw [← hψ₀min]
        simp
      rw [← hneg]
      ring
    have htrial := spin_trial_lower_bound d L hd hL S₀
    rw [← exchangeMax_eq_spinExchangeMax, ← exchangeMax_eq_spinExchangeMax] at htrial
    have haL_def : exchangeMax d L Finset.univ / ((L ^ d : ℕ) : ℝ) = aL d L := rfl
    have haL_div : exchangeMax d L Finset.univ / (2 * (d : ℝ) * ((L ^ d : ℕ) : ℝ)) =
        aL d L / (2 * (d : ℝ)) := by
      unfold aL
      ring
    rw [haL_def, haL_div, hS₀card] at htrial
    have hS₀b' : (bondBoundary d L S₀ : ℝ) = (bMin d L N_e : ℝ) := by
      unfold bMin
      exact_mod_cast hS₀b.symm
    rw [hS₀b'] at htrial
    have hJmul := mul_le_mul_of_nonneg_left htrial hJ.le
    linarith
  refine ⟨hlb, hub, ?_⟩
  intro ρ hρ
  let A_lb : Module.End ℂ (Fock (Site d L × Fin 2)) :=
    ((-aL d L * J * (N_e : ℝ) : ℝ) : ℂ) • 1 + ((lambdaL d L * J - |t| : ℝ) : ℂ) • boundaryOp d L
  have hmono := stateExpect_mono_on_sector (tjSector d L N_e) ρ hρ.1 hρ.2.2.1 A_lb (tJHam d L t J)
    (fun ψ hψ => by
      have h1 := hmain ψ hψ
      simp only [A_lb, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
        inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
      have hnorm : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [hnorm]
      exact h1)
  rw [stateExpect_add, stateExpect_smul_real, stateExpect_smul_real,
    stateExpect_one_of_trace_one ρ hρ.2.1, mul_one, hρ.2.2.2] at hmono
  have hbound : (lambdaL d L * J - |t|) * stateExpect (boundaryOp d L) ρ ≤
      (aL d L / (2 * (d : ℝ))) * J * (bMin d L N_e : ℝ) := by
    unfold tjEnergy at hub
    linarith
  unfold gammaL
  have hdiv := div_le_div_of_nonneg_right hbound hpos_coeff.le
  rw [mul_div_cancel_left₀ _ hpos_coeff.ne'] at hdiv
  calc stateExpect (boundaryOp d L) ρ
      ≤ (aL d L / (2 * (d : ℝ))) * J * (bMin d L N_e : ℝ) / (lambdaL d L * J - |t|) := hdiv
    _ = (aL d L / (2 * (d : ℝ))) * (J / (lambdaL d L * J - |t|)) * (bMin d L N_e : ℝ) := by ring

/-- Corollary 1.2 (thermodynamic limit): For `d ≥ 1`, `t ∈ ℝ`, `J > 0`, `|t| < λ J`,
`0 ≤ δ ≤ 1`, and any sequence of positive multiples of `4` with `L_k → ∞` and
`N_e(k) / L_k^d → 1 - δ`, the ground energy per site `E(N_e(k)) / L_k^d` converges to
`-a J (1 - δ)`. -/
theorem corollary_1_2_thermodynamic_limit (d : ℕ) (hd : 1 ≤ d) (t J : ℝ) (hJ : 0 < J)
    (hstrong : |t| < lambdaLim d * J) (δ : ℝ) (_hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1)
    (L : ℕ → ℕ) [∀ k, NeZero (L k)] (hL4 : ∀ k, 4 ∣ L k)
    (N_e : ℕ → ℕ) (hNe : ∀ k, N_e k ≤ (L k) ^ d)
    (hLtop : Filter.Tendsto L Filter.atTop Filter.atTop)
    (hDens : Filter.Tendsto (fun k : ℕ => (N_e k : ℝ) / (((L k) ^ d : ℕ) : ℝ))
      Filter.atTop (nhds (1 - δ))) :
    Filter.Tendsto (fun k : ℕ => tjEnergy d (L k) t J (N_e k) / (((L k) ^ d : ℕ) : ℝ))
      Filter.atTop (nhds (-exchangeDensity d * J * (1 - δ))) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have ha_tend_std := (section_1_exchange_density d hd).1
  -- Show aL d (L k) → exchangeDensity d
  have hMtop : Filter.Tendsto (fun k : ℕ => L k / 4 - 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop] at hLtop ⊢
    intro b
    obtain ⟨K, hK⟩ := hLtop (4 * (b + 1))
    refine ⟨K, fun k hk => ?_⟩
    have := hK k hk
    omega
  have ha_tend : Filter.Tendsto (fun k : ℕ => aL d (L k)) Filter.atTop (nhds (exchangeDensity d)) := by
    have hcomp := ha_tend_std.comp hMtop
    have heq : (fun k : ℕ => aL d (L k)) = (fun m => aL d (4 * (m + 1))) ∘ (fun k => L k / 4 - 1) := by
      ext k
      simp only [Function.comp_apply]
      have hpos : 0 < L k := Nat.pos_of_ne_zero (NeZero.ne (L k))
      obtain ⟨q, hq⟩ := hL4 k
      have hqpos : 1 ≤ q := by omega
      have hEqL : 4 * (L k / 4 - 1 + 1) = L k := by omega
      congr 1
      exact hEqL.symm
    rw [heq]
    exact hcomp
  have hlam_tend : Filter.Tendsto (fun k : ℕ => lambdaL d (L k) * J) Filter.atTop
      (nhds (lambdaLim d * J)) := by
    unfold lambdaL lambdaLim
    exact (((ha_tend.sub tendsto_const_nhds).const_mul (1 / (2 * (d : ℝ)))).mul_const J)
  have hev_strong : ∀ᶠ (k : ℕ) in Filter.atTop, |t| < lambdaL d (L k) * J :=
    hlam_tend.eventually (Ioi_mem_nhds hstrong)
  obtain ⟨C_u, hCu_pos, hCu⟩ := bMin_upper_bound d hd
  have hmain_tend : Filter.Tendsto
      (fun k : ℕ => -aL d (L k) * J * ((N_e k : ℝ) / (((L k) ^ d : ℕ) : ℝ)))
      Filter.atTop (nhds (-exchangeDensity d * J * (1 - δ))) :=
    ((ha_tend.neg.mul_const J).mul hDens)
  have herr_tend : Filter.Tendsto
      (fun k : ℕ => (aL d (L k) / (2 * (d : ℝ))) * J * (C_u / (L k : ℝ)))
      Filter.atTop (nhds 0) := by
    have hLreal : Filter.Tendsto (fun k : ℕ => (L k : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hLtop
    have hinv : Filter.Tendsto (fun k : ℕ => C_u / (L k : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hLreal).const_mul C_u
    have h := ((ha_tend.div_const (2 * (d : ℝ))).mul_const J).mul hinv
    simpa using h
  have hup_tend : Filter.Tendsto
      (fun k : ℕ => -aL d (L k) * J * ((N_e k : ℝ) / (((L k) ^ d : ℕ) : ℝ)) +
        (aL d (L k) / (2 * (d : ℝ))) * J * (C_u / (L k : ℝ)))
      Filter.atTop (nhds (-exchangeDensity d * J * (1 - δ))) := by
    simpa using hmain_tend.add herr_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain_tend hup_tend ?_ ?_
  · filter_upwards [hev_strong] with k hk
    have hNpos : (0 : ℝ) < (((L k) ^ d : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero d (NeZero.ne (L k)))
    have hfv := corollary_1_2_finite_volume d (L k) hd (hL4 k) t J hJ (N_e k) (hNe k) hk
    have h0 : (0 : ℝ) ≤ (lambdaL d (L k) * J - |t|) * (bMin d (L k) (N_e k) : ℝ) :=
      mul_nonneg (sub_nonneg.mpr hk.le) (Nat.cast_nonneg _)
    have h1 : -aL d (L k) * J * (N_e k : ℝ) ≤ tjEnergy d (L k) t J (N_e k) := by linarith [hfv.1]
    have h2 := div_le_div_of_nonneg_right h1 hNpos.le
    calc -aL d (L k) * J * ((N_e k : ℝ) / (((L k) ^ d : ℕ) : ℝ))
        = -aL d (L k) * J * (N_e k : ℝ) / (((L k) ^ d : ℕ) : ℝ) := by ring
      _ ≤ tjEnergy d (L k) t J (N_e k) / (((L k) ^ d : ℕ) : ℝ) := h2
  · filter_upwards [hev_strong] with k hk
    have hNpos : (0 : ℝ) < (((L k) ^ d : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero d (NeZero.ne (L k)))
    have hLpos : (0 : ℝ) < (L k : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (L k))
    have hfv := corollary_1_2_finite_volume d (L k) hd (hL4 k) t J hJ (N_e k) (hNe k) hk
    have hb_div : (bMin d (L k) (N_e k) : ℝ) / (((L k) ^ d : ℕ) : ℝ) ≤ C_u / (L k : ℝ) := by
      by_cases h0 : N_e k = 0
      · have hb0 : bMin d (L k) 0 = 0 := by
          apply Nat.eq_zero_of_le_zero
          refine Nat.sInf_le ⟨∅, rfl, ?_⟩
          simp [bondBoundary]
        rw [h0, hb0, Nat.cast_zero, zero_div]
        positivity
      · have h1 : 1 ≤ N_e k := Nat.pos_of_ne_zero h0
        have hb1 := hCu (L k) (hL4 k) (N_e k) h1 (hNe k)
        have hpow_le : ((N_e k : ℝ)) ^ (1 - 1 / (d : ℝ)) ≤ (((L k) ^ d : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) := by
          refine Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hNe k) ?_
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          rw [sub_nonneg, div_le_one hdpos]
          exact this
        have hpow_eq : (((L k) ^ d : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) / (((L k) ^ d : ℕ) : ℝ) =
            1 / (L k : ℝ) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast (L k : ℝ) d, ← Real.rpow_mul hLpos.le]
          have hexp : (d : ℝ) * (1 - 1 / (d : ℝ)) = (d : ℝ) - 1 := by
            field_simp [hdpos.ne']
          rw [hexp, Real.rpow_sub hLpos, Real.rpow_one, div_div, mul_comm (L k : ℝ),
            ← div_div, div_self (Real.rpow_pos_of_pos hLpos _).ne']
        calc (bMin d (L k) (N_e k) : ℝ) / (((L k) ^ d : ℕ) : ℝ)
            ≤ C_u * ((N_e k : ℝ)) ^ (1 - 1 / (d : ℝ)) / (((L k) ^ d : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hb1 hNpos.le
          _ ≤ C_u * (((L k) ^ d : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) / (((L k) ^ d : ℕ) : ℝ) := by
              refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hCu_pos.le) hNpos.le
          _ = C_u * ((((L k) ^ d : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) / (((L k) ^ d : ℕ) : ℝ)) := by ring
          _ = C_u / (L k : ℝ) := by rw [hpow_eq]; ring
    have haL_nn : 0 ≤ aL d (L k) := by
      have := (theorem_1_1 d (L k) hd (hL4 k) t J hJ (N_e k) (hNe k)).2.1
      have : (0 : ℝ) < 2 * (d : ℝ) - 1 := by
        have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      linarith [show (0 : ℝ) < (d : ℝ) / 2 + 1 / (8 * (2 * (d : ℝ) - 1)) by positivity]
    have hcoeff_nn : 0 ≤ (aL d (L k) / (2 * (d : ℝ))) * J := by positivity
    have hdiv := div_le_div_of_nonneg_right hfv.2.1 hNpos.le
    calc tjEnergy d (L k) t J (N_e k) / (((L k) ^ d : ℕ) : ℝ)
        ≤ -aL d (L k) * J * ((N_e k : ℝ) / (((L k) ^ d : ℕ) : ℝ)) +
            (aL d (L k) / (2 * (d : ℝ))) * J * ((bMin d (L k) (N_e k) : ℝ) / (((L k) ^ d : ℕ) : ℝ)) := by
          have : (tjEnergy d (L k) t J (N_e k) + aL d (L k) * J * (N_e k : ℝ)) / (((L k) ^ d : ℕ) : ℝ) =
              tjEnergy d (L k) t J (N_e k) / (((L k) ^ d : ℕ) : ℝ) +
                aL d (L k) * J * ((N_e k : ℝ) / (((L k) ^ d : ℕ) : ℝ)) := by ring
          have : (aL d (L k) / (2 * (d : ℝ))) * J * (bMin d (L k) (N_e k) : ℝ) / (((L k) ^ d : ℕ) : ℝ) =
              (aL d (L k) / (2 * (d : ℝ))) * J * ((bMin d (L k) (N_e k) : ℝ) / (((L k) ^ d : ℕ) : ℝ)) := by ring
          linarith
      _ ≤ -aL d (L k) * J * ((N_e k : ℝ) / (((L k) ^ d : ℕ) : ℝ)) +
            (aL d (L k) / (2 * (d : ℝ))) * J * (C_u / (L k : ℝ)) := by
          linarith [mul_le_mul_of_nonneg_left hb_div hcoeff_nn]

/-- Corollary 1.3 (i): For `d = 1`, `0 < L` with `4 ∣ L`, `t ∈ ℝ`, `J > 0`, `|t| < λ_L J`,
`1 ≤ h ≤ L - 1`, and any ground state `ρ` with `h` holes (`L - h` electrons), the expected number
of hole clusters and the expected number of electron clusters are each at most `γ_L`. -/
theorem corollary_1_3_part_i (L : ℕ) [NeZero L] (hL : 4 ∣ L)
    (t J : ℝ) (hJ : 0 < J) (hstrong : |t| < lambdaL 1 L * J)
    (h : ℕ) (hh1 : 1 ≤ h) (hh2 : h ≤ L - 1)
    (ρ : Module.End ℂ (Fock (Site 1 L × Fin 2)))
    (hρ : IsGroundState (tJHam 1 L t J) (tjSector 1 L (L - h)) ρ) :
    stateExpect (holeClusterCountOp 1 L) ρ ≤ gammaL 1 L t J ∧
    stateExpect (elecClusterCountOp 1 L) ρ ≤ gammaL 1 L t J := by
  have hNe : L - h ≤ L ^ 1 := by rw [pow_one]; omega
  have hfv := (corollary_1_2_finite_volume 1 L le_rfl hL t J hJ (L - h) hNe hstrong).2.2 ρ hρ
  obtain ⟨hclus, hbmin⟩ := d1_cluster_and_bMin L hL
  have hNe1 : 1 ≤ L - h := by omega
  have hNe2 : L - h ≤ L - 1 := by omega
  rw [hbmin (L - h) hNe1 hNe2] at hfv
  have hdiag : ∀ (f : Finset (Site 1 L × Fin 2) → ℝ),
      (∀ C, NoDouble C → C.card = L - h → 2 * f C ≤ (bondBoundary 1 L (occSites C) : ℝ)) →
      stateExpect (diagOp f) ρ ≤ gammaL 1 L t J := by
    intro f hf
    have hmono := stateExpect_mono_on_sector (tjSector 1 L (L - h)) ρ hρ.1 hρ.2.2.1
      (((2 : ℝ) : ℂ) • diagOp f) (boundaryOp 1 L) (fun ψ hψ => by
        rw [LinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul, diagOp_inner_re,
          boundaryOp, diagOp_inner_re, Finset.mul_sum]
        refine Finset.sum_le_sum fun C _ => ?_
        by_cases hnd : NoDouble C
        · by_cases hcard : C.card = L - h
          · rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hf C hnd hcard) (sq_nonneg _)
          · simp [hψ.2 C hcard]
        · simp [hψ.1 C hnd])
    rw [stateExpect_smul_real] at hmono
    have h2 : (2 : ℝ) * stateExpect (diagOp f) ρ ≤ gammaL 1 L t J * (2 : ℝ) := by
      simpa using hmono.trans hfv
    linarith
  constructor
  · apply hdiag
    intro C hnd hcard
    have hScard : (occSites C).card = L - h := by rw [← noDouble_card_eq_occSites hnd, hcard]
    have hTcard : (occSites C)ᶜ.card = h := by
      rw [Finset.card_compl, hScard]
      simp [Site, ZMod.card]
      omega
    have h1 := hclus (occSites C)ᶜ (hTcard ▸ hh1) (hTcard ▸ hh2)
    rw [bondBoundary_compl] at h1
    exact_mod_cast h1
  · apply hdiag
    intro C hnd hcard
    have hScard : (occSites C).card = L - h := by rw [← noDouble_card_eq_occSites hnd, hcard]
    have h1 := hclus (occSites C) (hScard ▸ hNe1) (hScard ▸ hNe2)
    exact_mod_cast h1

/-- Corollary 1.3 (ii): For every `d ≥ 1`, there exists `C_d > 0` depending only on `d` such that
for all `0 < L` with `4 ∣ L`, `t ∈ ℝ`, `J > 0`, `|t| < λ_L J`, `1 ≤ h ≤ L^d - 1`, `0 < η ≤ 1`,
and any ground state `ρ` with `h` holes (`L^d - h` electrons), the expected number of holes in
clusters of size `< η h` is at most `C_d γ_L η^{1/d} h`, and the same holds for the electrons with
`N_e = L^d - h`. -/
theorem corollary_1_3_part_ii (d : ℕ) (hd : 1 ≤ d) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (L : ℕ) [NeZero L], 4 ∣ L → ∀ (t J : ℝ), 0 < J → |t| < lambdaL d L * J →
        ∀ (h : ℕ), 1 ≤ h → h ≤ L ^ d - 1 → ∀ (η : ℝ), 0 < η → η ≤ 1 →
        ∀ ρ : Module.End ℂ (Fock (Site d L × Fin 2)),
          IsGroundState (tJHam d L t J) (tjSector d L (L ^ d - h)) ρ →
          stateExpect (smallHoleClusterOp d L η h) ρ ≤
            C_d * gammaL d L t J * η ^ (1 / (d : ℝ)) * (h : ℝ) ∧
          stateExpect (smallElecClusterOp d L η (L ^ d - h)) ρ ≤
            C_d * gammaL d L t J * η ^ (1 / (d : ℝ)) * ((L ^ d - h : ℕ) : ℝ) := by
  obtain ⟨c_d, hcd_pos, hcd⟩ := smallClusterSites_bound d hd
  obtain ⟨C_u, hCu_pos, hCu⟩ := bMin_upper_bound d hd
  refine ⟨max 2 (C_u / c_d), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro L _ hL t J hJ hstrong h hh1 hh2 η hη0 hη1 ρ hρ
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hNe_le : L ^ d - h ≤ L ^ d := Nat.sub_le _ _
  have hNpos : 1 ≤ L ^ d := Nat.pos_of_ne_zero (pow_ne_zero d (NeZero.ne L))
  have hh_le_N : h ≤ L ^ d := by omega
  have hNe1 : 1 ≤ L ^ d - h := by omega
  have hNe2 : L ^ d - h ≤ L ^ d - 1 := by omega
  have hB_exp := (corollary_1_2_finite_volume d L hd hL t J hJ (L ^ d - h) hNe_le hstrong).2.2 ρ hρ
  -- Show γ_L ≥ 1
  have hgamma_ge_one : 1 ≤ gammaL d L t J := by
    have hlam_pos : 0 < lambdaL d L := by
      have h1 := (theorem_1_1 d L hd hL t J hJ (L ^ d - h) hNe_le).2.2
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h2d1 : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith
      linarith [show (0 : ℝ) < 1 / (16 * (d : ℝ) * (2 * (d : ℝ) - 1)) by positivity]
    have hden_pos : 0 < lambdaL d L * J - |t| := sub_pos.mpr hstrong
    have hden_le : lambdaL d L * J - |t| ≤ lambdaL d L * J := by linarith [abs_nonneg t]
    have haL_ge : 2 * (d : ℝ) * lambdaL d L ≤ aL d L := by
      unfold lambdaL
      have hEq : 2 * (d : ℝ) * (1 / (2 * (d : ℝ)) * (aL d L - (d : ℝ) / 2)) =
          aL d L - (d : ℝ) / 2 := by
        field_simp [hdpos.ne']
      linarith
    unfold gammaL
    rw [show (aL d L / (2 * (d : ℝ))) * (J / (lambdaL d L * J - |t|)) =
      (aL d L * J) / (2 * (d : ℝ) * (lambdaL d L * J - |t|)) by
        field_simp [hdpos.ne', hden_pos.ne']]
    rw [one_le_div (by positivity)]
    have h1 : 2 * (d : ℝ) * (lambdaL d L * J - |t|) ≤ 2 * (d : ℝ) * (lambdaL d L * J) :=
      mul_le_mul_of_nonneg_left hden_le (by positivity)
    nlinarith
  have hbound_side : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ L ^ d - 1)
      (Uof : Finset (Site d L × Fin 2) → Finset (Site d L))
      (hUcard : ∀ C, NoDouble C → C.card = L ^ d - h → (Uof C).card = m)
      (hUbnd : ∀ C, NoDouble C → C.card = L ^ d - h → bondBoundary d L (Uof C) = bondBoundary d L (occSites C))
      (hbmin_eq : bMin d L (L ^ d - h) = bMin d L m),
      stateExpect (diagOp fun C => (smallClusterSites d L (Uof C) η m : ℝ)) ρ ≤
        max 2 (C_u / c_d) * gammaL d L t J * η ^ (1 / (d : ℝ)) * (m : ℝ) := by
    intro m hm1 hm2 Uof hUcard hUbnd hbmin_eq
    by_cases hηhalf : η ≤ 1 / 2
    · -- Non-trivial regime 0 < η ≤ 1/2: apply isoperimetric bound!
      let coeff : ℝ := (η * (m : ℝ)) ^ (1 / (d : ℝ)) / c_d
      have hmono := stateExpect_mono_on_sector (tjSector d L (L ^ d - h)) ρ hρ.1 hρ.2.2.1
        (diagOp fun C => (smallClusterSites d L (Uof C) η m : ℝ))
        ((coeff : ℂ) • boundaryOp d L) (fun ψ hψ => by
          rw [LinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul, diagOp_inner_re,
            boundaryOp, diagOp_inner_re, Finset.mul_sum]
          refine Finset.sum_le_sum fun C _ => ?_
          by_cases hnd : NoDouble C
          · by_cases hcard : C.card = L ^ d - h
            · rw [← mul_assoc]
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have hUc := hUcard C hnd hcard
              have hiso := hcd L hL (Uof C) (hUc ▸ hm1) (hUc ▸ hm2) η hη0 hηhalf
              rw [hUc, hUbnd C hnd hcard] at hiso
              exact hiso
            · simp [hψ.2 C hcard]
          · simp [hψ.1 C hnd])
      rw [stateExpect_smul_real] at hmono
      have hcoeff_nn : 0 ≤ coeff := by positivity
      have hb_m : (bMin d L m : ℝ) ≤ C_u * (m : ℝ) ^ (1 - 1 / (d : ℝ)) :=
        hCu L hL m hm1 (by omega)
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hpow_comb : (η * (m : ℝ)) ^ (1 / (d : ℝ)) * (m : ℝ) ^ (1 - 1 / (d : ℝ)) =
          η ^ (1 / (d : ℝ)) * (m : ℝ) := by
        rw [Real.mul_rpow hη0.le hmpos.le, mul_assoc, ← Real.rpow_add hmpos]
        simp
      calc stateExpect (diagOp fun C => (smallClusterSites d L (Uof C) η m : ℝ)) ρ
          ≤ coeff * stateExpect (boundaryOp d L) ρ := hmono
        _ ≤ coeff * (gammaL d L t J * (bMin d L (L ^ d - h) : ℝ)) :=
            mul_le_mul_of_nonneg_left hB_exp hcoeff_nn
        _ = coeff * (gammaL d L t J * (bMin d L m : ℝ)) := by rw [hbmin_eq]
        _ ≤ coeff * (gammaL d L t J * (C_u * (m : ℝ) ^ (1 - 1 / (d : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hb_m (by linarith)) hcoeff_nn
        _ = (C_u / c_d) * gammaL d L t J * ((η * (m : ℝ)) ^ (1 / (d : ℝ)) * (m : ℝ) ^ (1 - 1 / (d : ℝ))) := by
            dsimp only [coeff]; ring
        _ = (C_u / c_d) * gammaL d L t J * η ^ (1 / (d : ℝ)) * (m : ℝ) := by
            rw [hpow_comb]; ring
        _ ≤ max 2 (C_u / c_d) * gammaL d L t J * η ^ (1 / (d : ℝ)) * (m : ℝ) := by
            have hnn : 0 ≤ gammaL d L t J * η ^ (1 / (d : ℝ)) * (m : ℝ) := by
              have h1 : 0 ≤ gammaL d L t J := by linarith
              have h2 : 0 ≤ η ^ (1 / (d : ℝ)) := Real.rpow_nonneg hη0.le _
              positivity
            have hle := mul_le_mul_of_nonneg_right (le_max_right (2 : ℝ) (C_u / c_d)) hnn
            linarith
    · -- Trivial regime η > 1/2: smallClusterSites ≤ m ≤ 2 * γ_L * η^{1/d} * m
      have hη_gt : (1 / 2 : ℝ) < η := lt_of_not_ge hηhalf
      have hpow_ge : (1 / 2 : ℝ) ≤ η ^ (1 / (d : ℝ)) := by
        have h1 : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / (d : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
          rw [div_le_one hdpos]; exact_mod_cast hd
        have h2 : (1 / 2 : ℝ) ^ (1 / (d : ℝ)) ≤ η ^ (1 / (d : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) hη_gt.le (by positivity)
        simpa using h1.trans h2
      have htriv : stateExpect (diagOp fun C => (smallClusterSites d L (Uof C) η m : ℝ)) ρ ≤ (m : ℝ) := by
        have hmono := stateExpect_mono_on_sector (tjSector d L (L ^ d - h)) ρ hρ.1 hρ.2.2.1
          (diagOp fun C => (smallClusterSites d L (Uof C) η m : ℝ))
          (((m : ℝ) : ℂ) • 1) (fun ψ hψ => by
            rw [LinearMap.smul_apply, Module.End.one_apply, inner_smul_right,
              Complex.re_ofReal_mul, diagOp_inner_re]
            have hnorm : (⟪ψ, ψ⟫_ℂ).re = ∑ C : Finset (Site d L × Fin 2), ‖ψ C‖ ^ 2 := by
              rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
                Complex.ofReal_re, EuclideanSpace.norm_sq_eq]
            rw [hnorm, Finset.mul_sum]
            refine Finset.sum_le_sum fun C _ => ?_
            by_cases hnd : NoDouble C
            · by_cases hcard : C.card = L ^ d - h
              · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                have hle_sum : smallClusterSites d L (Uof C) η m ≤ (Uof C).card := by
                  classical
                  unfold smallClusterSites compSize
                  have h1 : (∑ c : ((torusGraph d L).induce ((Uof C) : Set (Site d L))).ConnectedComponent,
                      if ((Finset.univ.filter fun x : Uof C =>
                          ((torusGraph d L).induce ((Uof C) : Set (Site d L))).connectedComponentMk x = c).card : ℝ) <
                          η * (m : ℝ) then
                        (Finset.univ.filter fun x : Uof C =>
                          ((torusGraph d L).induce ((Uof C) : Set (Site d L))).connectedComponentMk x = c).card
                      else 0) ≤
                      ∑ c : ((torusGraph d L).induce ((Uof C) : Set (Site d L))).ConnectedComponent,
                        (Finset.univ.filter fun x : Uof C =>
                          ((torusGraph d L).induce ((Uof C) : Set (Site d L))).connectedComponentMk x = c).card :=
                    Finset.sum_le_sum fun c _ => by split_ifs <;> omega
                  refine h1.trans (le_of_eq ?_)
                  have hpart := Finset.card_eq_sum_card_fiberwise
                    (s := (Finset.univ : Finset (Uof C)))
                    (t := (Finset.univ : Finset ((torusGraph d L).induce ((Uof C) : Set (Site d L))).ConnectedComponent))
                    (f := ((torusGraph d L).induce ((Uof C) : Set (Site d L))).connectedComponentMk)
                    (fun _ _ => Finset.mem_univ _)
                  simpa using hpart.symm
                rw [hUcard C hnd hcard] at hle_sum
                exact_mod_cast hle_sum
              · simp [hψ.2 C hcard]
            · simp [hψ.1 C hnd])
        rw [stateExpect_smul_real, stateExpect_one_of_trace_one ρ hρ.2.1, mul_one] at hmono
        exact hmono
      have h2ge : (1 : ℝ) ≤ max 2 (C_u / c_d) * gammaL d L t J * η ^ (1 / (d : ℝ)) := by
        have hmax : (2 : ℝ) ≤ max 2 (C_u / c_d) := le_max_left _ _
        have h1 : (2 : ℝ) ≤ max 2 (C_u / c_d) * gammaL d L t J := by nlinarith
        nlinarith
      calc stateExpect (diagOp fun C => (smallClusterSites d L (Uof C) η m : ℝ)) ρ
          ≤ (m : ℝ) := htriv
        _ = 1 * (m : ℝ) := (one_mul _).symm
        _ ≤ max 2 (C_u / c_d) * gammaL d L t J * η ^ (1 / (d : ℝ)) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right h2ge (Nat.cast_nonneg m)
  constructor
  · exact hbound_side h hh1 hh2 (fun C => (occSites C)ᶜ)
      (fun C hnd hcard => by
        rw [Finset.card_compl, ← noDouble_card_eq_occSites hnd, hcard]
        simp [Site, ZMod.card]
        omega)
      (fun C _ _ => bondBoundary_compl d L (occSites C))
      (bMin_compl d L h hh_le_N)
  · exact hbound_side (L ^ d - h) hNe1 hNe2 (fun C => occSites C)
      (fun C hnd hcard => by rw [← noDouble_card_eq_occSites hnd, hcard])
      (fun _ _ _ => rfl) rfl

/-- Abstract and remark after Corollary 1.3: For every `d ≥ 1`, `t ∈ ℝ`, and
`J > 16 d (2 d - 1) |t|` (with `J > 0`), there exists `C > 0` independent of `L`, `h`, and `n`
such that for all `0 < L` with `4 ∣ L`, `1 ≤ h ≤ L^d - 1`, `1 ≤ n`, and every ground state `ρ`
with `h` holes (`L^d - h` electrons), the expected fraction of holes outside the `n` largest hole
clusters, and the expected fraction of electrons outside the `n` largest electron clusters, are
each at most `C n^{-1/d}`. -/
theorem abstract_outside_n_largest_clusters (d : ℕ) (hd : 1 ≤ d) (t J : ℝ) (hJ : 0 < J)
    (hstrong : 16 * (d : ℝ) * (2 * (d : ℝ) - 1) * |t| < J) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L], 4 ∣ L →
        ∀ (h : ℕ), 1 ≤ h → h ≤ L ^ d - 1 →
        ∀ (n : ℕ), 1 ≤ n →
        ∀ ρ : Module.End ℂ (Fock (Site d L × Fin 2)),
          IsGroundState (tJHam d L t J) (tjSector d L (L ^ d - h)) ρ →
          stateExpect (outsideNLargestHolesOp d L n) ρ / (h : ℝ) ≤
            C * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ∧
          stateExpect (outsideNLargestElecsOp d L n) ρ / ((L ^ d - h : ℕ) : ℝ) ≤
            C * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
  obtain ⟨C_d, hCd_pos, hCd⟩ := corollary_1_3_part_ii d hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2d1 : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith
  have hden0 : 0 < J / (16 * (d : ℝ) * (2 * (d : ℝ) - 1)) - |t| := by
    rw [sub_pos, lt_div_iff₀ (by positivity)]
    linarith
  let Γ : ℝ := (1 / 2 : ℝ) * (J / (J / (16 * (d : ℝ) * (2 * (d : ℝ) - 1)) - |t|))
  have hΓ_pos : 0 < Γ := by positivity
  refine ⟨C_d * Γ, mul_pos hCd_pos hΓ_pos, ?_⟩
  intro L _ hL h hh1 hh2 n hn ρ hρ
  have hNe_le : L ^ d - h ≤ L ^ d := Nat.sub_le _ _
  have hlam := (theorem_1_1 d L hd hL t J hJ (L ^ d - h) hNe_le).2.2
  have hstrongL : |t| < lambdaL d L * J := by
    have h1 : J / (16 * (d : ℝ) * (2 * (d : ℝ) - 1)) ≤ lambdaL d L * J := by
      have := mul_le_mul_of_nonneg_right hlam hJ.le
      linarith [show 1 / (16 * (d : ℝ) * (2 * (d : ℝ) - 1)) * J =
        J / (16 * (d : ℝ) * (2 * (d : ℝ) - 1)) by ring]
    linarith
  have hgamma_le : gammaL d L t J ≤ Γ := by
    unfold gammaL
    have haL_le : aL d L / (2 * (d : ℝ)) ≤ 1 / 2 := by
      have h1 := aL_le_d (d := d) (L := L) hd hL
      rw [div_le_iff₀ (by positivity)]
      linarith
    have haL_nn : 0 ≤ aL d L / (2 * (d : ℝ)) := by
      have := (theorem_1_1 d L hd hL t J hJ (L ^ d - h) hNe_le).2.1
      have : 0 ≤ aL d L := by
        linarith [show (0 : ℝ) < (d : ℝ) / 2 + 1 / (8 * (2 * (d : ℝ) - 1)) by positivity]
      positivity
    have hden_le : J / (16 * (d : ℝ) * (2 * (d : ℝ) - 1)) - |t| ≤ lambdaL d L * J - |t| := by
      have := mul_le_mul_of_nonneg_right hlam hJ.le
      linarith [show 1 / (16 * (d : ℝ) * (2 * (d : ℝ) - 1)) * J =
        J / (16 * (d : ℝ) * (2 * (d : ℝ) - 1)) by ring]
    have hfrac_le : J / (lambdaL d L * J - |t|) ≤ J / (J / (16 * (d : ℝ) * (2 * (d : ℝ) - 1)) - |t|) :=
      div_le_div_of_nonneg_left hJ.le hden0 hden_le
    exact mul_le_mul haL_le hfrac_le (by positivity) (by norm_num)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hη0 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hη1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hnpos]; exact_mod_cast hn
  have hcor := hCd L hL t J hJ hstrongL h hh1 hh2 (1 / (n : ℝ)) hη0 hη1 ρ hρ
  have hpow : (1 / (n : ℝ)) ^ (1 / (d : ℝ)) = (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
    rw [one_div, Real.inv_rpow hnpos.le, ← Real.rpow_neg hnpos.le, neg_div]
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  have hNepos : (0 : ℝ) < ((L ^ d - h : ℕ) : ℝ) := by
    have : 1 ≤ L ^ d - h := by omega
    exact_mod_cast this
  constructor
  · have hmono := stateExpect_mono_on_sector (tjSector d L (L ^ d - h)) ρ hρ.1 hρ.2.2.1
      (outsideNLargestHolesOp d L n) (smallHoleClusterOp d L (1 / (n : ℝ)) h) (fun ψ hψ => by
        rw [outsideNLargestHolesOp, smallHoleClusterOp, diagOp_inner_re, diagOp_inner_re]
        refine Finset.sum_le_sum fun C _ => ?_
        by_cases hnd : NoDouble C
        · by_cases hcard : C.card = L ^ d - h
          · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hTcard : (occSites C)ᶜ.card = h := by
              rw [Finset.card_compl, ← noDouble_card_eq_occSites hnd, hcard]
              simp [Site, ZMod.card]; omega
            have hle := outsideNLargest_le_smallClusterSites d L (occSites C)ᶜ (hTcard ▸ hh1) n hn
            rw [hTcard] at hle
            exact_mod_cast hle
          · simp [hψ.2 C hcard]
        · simp [hψ.1 C hnd])
    have h1 := hmono.trans hcor.1
    rw [div_le_iff₀ hhpos]
    rw [hpow] at h1
    have h2 : C_d * gammaL d L t J * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * (h : ℝ) ≤
        C_d * Γ * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * (h : ℝ) := by
      have hnn : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * (h : ℝ) := by
        have := Real.rpow_nonneg hnpos.le (-(1 : ℝ) / (d : ℝ))
        positivity
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgamma_le hCd_pos.le) hnn
      linarith
    linarith
  · have hmono := stateExpect_mono_on_sector (tjSector d L (L ^ d - h)) ρ hρ.1 hρ.2.2.1
      (outsideNLargestElecsOp d L n) (smallElecClusterOp d L (1 / (n : ℝ)) (L ^ d - h)) (fun ψ hψ => by
        rw [outsideNLargestElecsOp, smallElecClusterOp, diagOp_inner_re, diagOp_inner_re]
        refine Finset.sum_le_sum fun C _ => ?_
        by_cases hnd : NoDouble C
        · by_cases hcard : C.card = L ^ d - h
          · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hScard : (occSites C).card = L ^ d - h := by
              rw [← noDouble_card_eq_occSites hnd, hcard]
            have h1 : 1 ≤ (occSites C).card := by omega
            have hle := outsideNLargest_le_smallClusterSites d L (occSites C) h1 n hn
            rw [hScard] at hle
            exact_mod_cast hle
          · simp [hψ.2 C hcard]
        · simp [hψ.1 C hnd])
    have h1 := hmono.trans hcor.2
    rw [div_le_iff₀ hNepos]
    rw [hpow] at h1
    have h2 : C_d * gammaL d L t J * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * ((L ^ d - h : ℕ) : ℝ) ≤
        C_d * Γ * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * ((L ^ d - h : ℕ) : ℝ) := by
      have hnn : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) * ((L ^ d - h : ℕ) : ℝ) := by
        have := Real.rpow_nonneg hnpos.le (-(1 : ℝ) / (d : ℝ))
        positivity
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgamma_le hCd_pos.le) hnn
      linarith
    linarith

/-- Section 1 remark (finite-range complex Hermitian hopping): For every `d ≥ 1` and range
`r : ℕ`, there exists `C_{d,r} ≥ 0` depending only on `d` and `r` such that for all `0 < L` with
`4 ∣ L`, `t ∈ ℝ`, `J > 0`, any Hermitian hopping matrix `tMat` vanishing beyond graph distance `r`
with `‖tMat x y‖ ≤ |t|`, `N_e ≤ L^d`, and `ψ ∈ tjSector d L N_e`,
`H_{tMat, J} ≥ -a_L J N_e + (λ_L J - C_{d,r} |t|) B`. -/
theorem section_1_finite_range_extension (d r : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (L : ℕ) [NeZero L], 4 ∣ L → ∀ (t J : ℝ), 0 < J →
        ∀ tMat : Site d L → Site d L → ℂ,
          (∀ x y, tMat y x = star (tMat x y)) →
          (∀ x y, (r : ENat) < (torusGraph d L).edist x y → tMat x y = 0) →
          (∀ x y, ‖tMat x y‖ ≤ |t|) →
          ∀ (N_e : ℕ), N_e ≤ L ^ d →
          ∀ ψ : Fock (Site d L × Fin 2), ψ ∈ tjSector d L N_e →
            (-aL d L * J * (N_e : ℝ)) * ‖ψ‖ ^ 2 +
                (lambdaL d L * J - C * |t|) * (⟪ψ, boundaryOp d L ψ⟫_ℂ).re ≤
              (⟪ψ, generalTJHam d L tMat J ψ⟫_ℂ).re := by
  obtain ⟨C_dr, hcount⟩ := finite_range_pair_count d r hd
  refine ⟨(C_dr : ℝ), Nat.cast_nonneg C_dr, ?_⟩
  intro L _ hL t J hJ tMat _ hdist hamp N_e _ ψ hψ
  unfold generalTJHam
  rw [LinearMap.sub_apply, inner_sub_right, Complex.sub_re, LinearMap.smul_apply,
    inner_smul_right, Complex.re_ofReal_mul]
  have hhop := generalHoppingOp_bound hdist hamp (hcount L hL) hψ.1
  have hhop_lb : -((C_dr : ℝ) * |t| * (⟪ψ, boundaryOp d L ψ⟫_ℂ).re) ≤
      (⟪ψ, (-(projectionOp (Site d L) * generalHoppingOp tMat *
        projectionOp (Site d L))) ψ⟫_ℂ).re := by
    linarith [neg_abs_le (⟪ψ, (-(projectionOp (Site d L) * generalHoppingOp tMat *
        projectionOp (Site d L))) ψ⟫_ℂ).re]
  have hex := exchangeOp_inner_le_sum_sectorProj hψ
  have hstatic : ∑ S ∈ (Finset.univ : Finset (Finset (Site d L))).filter (fun S => S.card = N_e),
      exchangeMax d L S * ‖sectorProj S ψ‖ ^ 2 ≤
      aL d L * (N_e : ℝ) * ‖ψ‖ ^ 2 - lambdaL d L * (⟪ψ, boundaryOp d L ψ⟫_ℂ).re := by
    rw [norm_sq_eq_sum_sectorProj hψ, boundaryOp_inner_eq_sum_sectorProj hψ,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun S hS => ?_
    have hScard : S.card = N_e := (Finset.mem_filter.mp hS).2
    have hst := lemma_2_3_static_bound d L hd hL S
    rw [hScard] at hst
    have hmul := mul_le_mul_of_nonneg_right hst (sq_nonneg ‖sectorProj S ψ‖)
    linarith
  have hex_ub : J * (⟪ψ, exchangeOp d L ψ⟫_ℂ).re ≤
      J * (aL d L * (N_e : ℝ) * ‖ψ‖ ^ 2 - lambdaL d L * (⟪ψ, boundaryOp d L ψ⟫_ℂ).re) :=
    mul_le_mul_of_nonneg_left (hex.trans hstatic) hJ.le
  linarith

/-- Non-vacuity witness: For every `d ≥ 1`, `0 < L` with `4 ∣ L`, `t, J ∈ ℝ`, and `N_e ≤ L^d`,
the projected `t-J` Hamiltonian admits a ground state `ρ` on the `N_e`-electron sector. -/
theorem ground_state_exists (d L : ℕ) [NeZero L] (hd : 1 ≤ d) (hL : 4 ∣ L)
    (t J : ℝ) (N_e : ℕ) (hNe : N_e ≤ L ^ d) :
    ∃ ρ : Module.End ℂ (Fock (Site d L × Fin 2)),
      IsGroundState (tJHam d L t J) (tjSector d L N_e) ρ :=
  ground_state_exists_proof d L hd hL t J N_e hNe

end StrongExchangeTJ

end
