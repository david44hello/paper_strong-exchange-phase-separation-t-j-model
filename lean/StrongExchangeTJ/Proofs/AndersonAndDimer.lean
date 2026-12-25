-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongExchangeTJ.Defs.All

/-! # Anderson's Bound (Lemma 2.3) and Dimer Trial State Bound (Theorem 1.1 eq. (1.3)) -/

@[expose] public section

noncomputable section

namespace StrongExchangeTJ

open scoped BigOperators InnerProductSpace

/-- Spin-1/2 Hilbert space `(ℂ²)^⊗V` on a finite site type `V`. -/
abbrev SpinVec (V : Type*) [Fintype V] : Type _ := EuclideanSpace ℂ (V → Fin 2)

/-- Swap the spins at two sites `x, y : V`. -/
def swapSpin {V : Type*} [DecidableEq V] (x y : V) (σ : V → Fin 2) : V → Fin 2 :=
  Function.update (Function.update σ x (σ y)) y (σ x)

/-- Singlet projection operator `P_{xy}` on `SpinVec V`:
`(P_{xy} φ)(σ) = if σ x = σ y then 0 else (1/2) (φ σ - φ (swapSpin x y σ))`. -/
def spinSinglet {V : Type*} [Fintype V] [DecidableEq V] (x y : V) :
    Module.End ℂ (SpinVec V) where
  toFun φ := WithLp.toLp 2 fun σ =>
    if σ x = σ y then 0 else (1 / 2 : ℂ) * (φ σ - φ (swapSpin x y σ))
  map_add' φ ψ := PiLp.ext fun σ => by
    dsimp only [PiLp.toLp_apply, PiLp.add_apply]
    split_ifs
    · exact (add_zero 0).symm
    · ring
  map_smul' z φ := PiLp.ext fun σ => by
    dsimp only [PiLp.toLp_apply, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs
    · exact (mul_zero z).symm
    · ring

/-! ### Helpers: swaps -/

private theorem swap_apply {V : Type*} [DecidableEq V] (x y : V) (σ : V → Fin 2) (v : V) :
    swapSpin x y σ v = if v = y then σ x else if v = x then σ y else σ v := by
  simp only [swapSpin, Function.update_apply]

private theorem swap_same {V : Type*} [DecidableEq V] {x y : V} {σ : V → Fin 2}
    (h : σ x = σ y) : swapSpin x y σ = σ := by
  funext v
  rw [swap_apply]
  by_cases h1 : v = y
  · rw [ite_eq_left h1, h1, h]
  · rw [ite_eq_right h1]
    by_cases h2 : v = x
    · rw [ite_eq_left h2, h2, h]
    · rw [ite_eq_right h2]

private theorem swap_symm {V : Type*} [DecidableEq V] (x y : V) (σ : V → Fin 2) :
    swapSpin x y σ = swapSpin y x σ := by
  funext v
  rw [swap_apply, swap_apply]
  by_cases h1 : v = y
  · by_cases h2 : v = x
    · rw [ite_eq_left h1, ite_eq_left h2, ← h1, ← h2]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1]
  · by_cases h2 : v = x
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1]

private theorem swap_invol {V : Type*} [DecidableEq V] {x y : V} (hxy : x ≠ y) :
    Function.Involutive (swapSpin x y) := by
  intro σ
  funext v
  have hx : swapSpin x y σ x = σ y := by rw [swap_apply, ite_eq_right hxy, ite_eq_left rfl]
  have hy : swapSpin x y σ y = σ x := by rw [swap_apply, ite_eq_left rfl]
  rw [swap_apply, hx, hy]
  by_cases h1 : v = y
  · rw [ite_eq_left h1, h1]
  · rw [ite_eq_right h1]
    by_cases h2 : v = x
    · rw [ite_eq_left h2, h2]
    · rw [ite_eq_right h2, swap_apply, ite_eq_right h1, ite_eq_right h2]

private theorem swap_comp {V : Type*} [DecidableEq V] {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) {σ : V → Fin 2} (h : σ x = σ y) :
    swapSpin x y (swapSpin x z σ) = swapSpin y z σ := by
  have hx : swapSpin x z σ x = σ z := by rw [swap_apply, ite_eq_right hxz, ite_eq_left rfl]
  have hy : swapSpin x z σ y = σ y := by rw [swap_apply, ite_eq_right hyz, ite_eq_right hxy.symm]
  funext v
  rw [swap_apply, hx, hy, swap_apply, swap_apply]
  by_cases h1 : v = y
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by rw [h1]; exact hyz)]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : v = x
    · rw [ite_eq_left h2, ite_eq_right (by rw [h2]; exact hxz), h2, h]
    · rw [ite_eq_right h2, ite_eq_right h2, h]

/-- Two of three spins agree: the antisymmetrizer on three sites vanishes. -/
private theorem three_spin {V : Type*} [DecidableEq V] {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (σ : V → Fin 2) (u : (V → Fin 2) → ℝ) :
    u (swapSpin x y (swapSpin x z σ)) + u (swapSpin x z (swapSpin x y σ)) =
      u (swapSpin x y σ) + u (swapSpin x z σ) + u (swapSpin y z σ) - u σ := by
  have hpig : ∀ a b c : Fin 2, a = b ∨ a = c ∨ b = c := by decide
  rcases hpig (σ x) (σ y) (σ z) with h | h | h
  · rw [swap_comp hxy hxz hyz h, swap_same h]
    ring
  · rw [swap_comp hxz hxy hyz.symm h, swap_same h, swap_symm z y σ]
    ring
  · have e1 : swapSpin x y (swapSpin x z σ) = swapSpin x z σ := by
      apply swap_same
      rw [swap_apply, swap_apply, ite_eq_right hxz, ite_eq_left rfl, ite_eq_right hyz,
        ite_eq_right hxy.symm, h]
    have e2 : swapSpin x z (swapSpin x y σ) = swapSpin x y σ := by
      apply swap_same
      rw [swap_apply, swap_apply, ite_eq_right hxy, ite_eq_left rfl, ite_eq_right hyz.symm,
        ite_eq_right hxz.symm, h]
    rw [e1, e2, swap_same h]
    ring

/-- Reindexing a sum over configurations by a swap. -/
private theorem sum_swap {V : Type*} [Fintype V] [DecidableEq V] {x y : V} (hxy : x ≠ y)
    (f : (V → Fin 2) → ℝ) : ∑ σ, f (swapSpin x y σ) = ∑ σ, f σ :=
  Fintype.sum_bijective _ (swap_invol hxy).bijective _ _ fun _ => rfl

private theorem pair_bound {V : Type*} [Fintype V] [DecidableEq V] {x y z : V} (hxy : x ≠ y)
    (hxz : x ≠ z) (u : (V → Fin 2) → ℝ) :
    2 * ∑ σ, u (swapSpin x y σ) * u (swapSpin x z σ) ≤
      ((∑ σ, u σ * u (swapSpin x y σ)) + ∑ σ, u σ * u (swapSpin x z σ)) +
        if y = z then 2 * (∑ σ, u σ * u σ) - 2 * ∑ σ, u σ * u (swapSpin x y σ) else 0 := by
  by_cases hyz : y = z
  · subst hyz
    rw [ite_eq_left rfl, sum_swap hxy fun σ => u σ * u σ]
    linarith
  · rw [ite_eq_right hyz]
    have h1 : ∑ σ, u (swapSpin x y σ) * u (swapSpin x z σ) =
        ∑ σ, u σ * u (swapSpin x z (swapSpin x y σ)) := by
      rw [← sum_swap hxy fun σ => u σ * u (swapSpin x z (swapSpin x y σ))]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [swap_invol hxy σ]
    have h2 : ∑ σ, u (swapSpin x y σ) * u (swapSpin x z σ) =
        ∑ σ, u σ * u (swapSpin x y (swapSpin x z σ)) := by
      rw [← sum_swap hxz fun σ => u σ * u (swapSpin x y (swapSpin x z σ))]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [swap_invol hxz σ, mul_comm]
    have h3 : (∑ σ, u σ * u (swapSpin x y (swapSpin x z σ))) +
        ∑ σ, u σ * u (swapSpin x z (swapSpin x y σ)) =
        (∑ σ, u σ * u (swapSpin x y σ)) + (∑ σ, u σ * u (swapSpin x z σ)) +
          (∑ σ, u σ * u (swapSpin y z σ)) - ∑ σ, u σ * u σ := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← mul_add, three_spin hxy hxz hyz σ u]
      ring
    have h4 : 2 * ∑ σ, u σ * u (swapSpin y z σ) ≤ (∑ σ, u σ * u σ) + ∑ σ, u σ * u σ := by
      have h5 : (∑ σ, u σ * u σ) + ∑ σ, u σ * u σ =
          (∑ σ, u σ * u σ) + ∑ σ, u (swapSpin y z σ) * u (swapSpin y z σ) := by
        rw [sum_swap hyz fun σ => u σ * u σ]
      rw [h5, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      nlinarith [mul_self_nonneg (u σ - u (swapSpin y z σ))]
    linarith

/-- The star of transpositions at `x₀` is bounded below by `-1` on spin-1/2 configurations. -/
private theorem star_bound {V : Type*} [Fintype V] [DecidableEq V] (x₀ : V) (N : Finset V)
    (hx₀ : x₀ ∉ N) (u : (V → Fin 2) → ℝ) :
    0 ≤ (∑ σ, u σ * u σ) + ∑ y ∈ N, ∑ σ, u σ * u (swapSpin x₀ y σ) := by
  have hne : ∀ y ∈ N, x₀ ≠ y := fun y hy h => hx₀ (by rw [h]; exact hy)
  have h1 : ∀ σ : V → Fin 2, (u σ + ∑ y ∈ N, u (swapSpin x₀ y σ)) ^ 2 =
      u σ * u σ + 2 * (∑ y ∈ N, u σ * u (swapSpin x₀ y σ)) +
        ∑ y ∈ N, ∑ z ∈ N, u (swapSpin x₀ y σ) * u (swapSpin x₀ z σ) := by
    intro σ
    rw [← Finset.mul_sum, ← Finset.sum_mul_sum]
    ring
  have h2 : ∑ σ : V → Fin 2, ∑ y ∈ N, u σ * u (swapSpin x₀ y σ) =
      ∑ y ∈ N, ∑ σ, u σ * u (swapSpin x₀ y σ) := Finset.sum_comm
  have h3 : ∑ σ : V → Fin 2, ∑ y ∈ N, ∑ z ∈ N, u (swapSpin x₀ y σ) * u (swapSpin x₀ z σ) =
      ∑ y ∈ N, ∑ z ∈ N, ∑ σ, u (swapSpin x₀ y σ) * u (swapSpin x₀ z σ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
  have h4 : 0 ≤ ∑ σ : V → Fin 2, (u σ + ∑ y ∈ N, u (swapSpin x₀ y σ)) ^ 2 :=
    Finset.sum_nonneg fun σ _ => sq_nonneg _
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, h2, h3] at h4
  have h5 : 2 * (∑ y ∈ N, ∑ z ∈ N, ∑ σ, u (swapSpin x₀ y σ) * u (swapSpin x₀ z σ)) ≤
      ∑ y ∈ N, ∑ z ∈ N, (((∑ σ, u σ * u (swapSpin x₀ y σ)) +
        ∑ σ, u σ * u (swapSpin x₀ z σ)) +
        if y = z then 2 * (∑ σ, u σ * u σ) - 2 * ∑ σ, u σ * u (swapSpin x₀ y σ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z hz => pair_bound (hne y hy) (hne z hz) u
  generalize (∑ σ, u σ * u σ) = n at h4 h5 ⊢
  generalize (∑ y ∈ N, ∑ z ∈ N, ∑ σ, u (swapSpin x₀ y σ) * u (swapSpin x₀ z σ)) = G at h4 h5
  obtain ⟨B, hB⟩ : ∃ B : V → ℝ, ∀ y, B y = ∑ σ, u σ * u (swapSpin x₀ y σ) :=
    ⟨fun y => ∑ σ, u σ * u (swapSpin x₀ y σ), fun _ => rfl⟩
  simp only [← hB] at h4 h5 ⊢
  have h6 : ∑ y ∈ N, ∑ z ∈ N, ((B y + B z) + if y = z then 2 * n - 2 * B y else 0) =
      2 * (N.card : ℝ) * (∑ y ∈ N, B y) + 2 * (N.card : ℝ) * n - 2 * ∑ y ∈ N, B y := by
    have h7 : ∀ y ∈ N, ∑ z ∈ N, ((B y + B z) + if y = z then 2 * n - 2 * B y else 0) =
        ((N.card : ℝ) * B y + ∑ z ∈ N, B z) + (2 * n - 2 * B y) := by
      intro y hy
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_eq, ite_eq_left hy]
    rw [Finset.sum_congr rfl h7, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have h5' : 2 * G ≤ 2 * (N.card : ℝ) * (∑ y ∈ N, B y) + 2 * (N.card : ℝ) * n -
      2 * ∑ y ∈ N, B y := by
    rw [← h6]
    exact h5
  have hz : (0 : ℝ) ≤ (N.card : ℝ) := Nat.cast_nonneg _
  by_contra hcon
  have hneg : n + ∑ y ∈ N, B y < 0 := not_le.mp hcon
  nlinarith [mul_nonneg hz (neg_nonneg.mpr hneg.le)]

/-! ### Helpers: product states on a paired site set -/

private theorem pair_fubini {V : Type*} [Fintype V] [DecidableEq V] (ε : V → Bool) (τ : V → V)
    (hτ : ∀ x, τ (τ x) = x) (hε : ∀ x, ε (τ x) = !ε x)
    (g : {q : V // ε q = true} → Fin 2 → Fin 2 → ℝ) :
    ∑ σ : V → Fin 2, ∏ q : {q : V // ε q = true}, g q (σ q.1) (σ (τ q.1)) =
      ∏ q : {q : V // ε q = true}, ∑ a, ∑ b, g q a b := by
  have hbij : Function.Bijective (fun (σ : V → Fin 2) (q : {q : V // ε q = true}) =>
      ((σ q.1, σ (τ q.1)) : Fin 2 × Fin 2)) := by
    constructor
    · intro σ σ' h
      funext v
      by_cases hv : ε v = true
      · exact congrArg Prod.fst (congrFun h ⟨v, hv⟩)
      · have hv' : ε (τ v) = true := by
          rw [hε]
          simpa using hv
        have h1 : σ (τ (τ v)) = σ' (τ (τ v)) := congrArg Prod.snd (congrFun h ⟨τ v, hv'⟩)
        rwa [hτ] at h1
    · intro c
      refine ⟨fun v => if h : ε v = true then (c ⟨v, h⟩).1 else
        (c ⟨τ v, by rw [hε]; simpa using h⟩).2, ?_⟩
      funext q
      obtain ⟨q, hq⟩ := q
      have hq' : ¬ ε (τ q) = true := by
        rw [hε, hq]
        decide
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [dite_eq_left hq]
      · dsimp only
        rw [dite_eq_right hq']
        have h1 : ∀ (r : V) (hr : ε r = true), r = q → (c ⟨r, hr⟩).2 = (c ⟨q, hq⟩).2 := by
          intro r hr h
          subst h
          rfl
        exact h1 _ _ (hτ q)
  calc ∑ σ : V → Fin 2, ∏ q : {q : V // ε q = true}, g q (σ q.1) (σ (τ q.1))
      = ∑ c : {q : V // ε q = true} → Fin 2 × Fin 2,
          ∏ q : {q : V // ε q = true}, g q (c q).1 (c q).2 :=
        Fintype.sum_bijective _ hbij _ _ fun σ => rfl
    _ = ∏ q : {q : V // ε q = true}, ∑ c : Fin 2 × Fin 2, g q c.1 c.2 :=
        (Fintype.prod_sum fun (q : {q : V // ε q = true}) (c : Fin 2 × Fin 2) =>
          g q c.1 c.2).symm
    _ = _ := Finset.prod_congr rfl fun q _ => Fintype.sum_prod_type _

private theorem prod_single_pair {V : Type*} [Fintype V] [DecidableEq V] (ε : V → Bool) (x : V)
    (hx : ε x = true) (A : ℝ) :
    ∏ q : {q : V // ε q = true}, (if q.1 = x then A else 1) = A := by
  rw [Finset.prod_eq_single (⟨x, hx⟩ : {q : V // ε q = true})]
  · exact ite_eq_left rfl
  · intro q _ hq
    exact ite_eq_right fun h => hq (Subtype.ext h)
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem state_norm {V : Type*} [Fintype V] [DecidableEq V] (ε : V → Bool) (τ : V → V)
    (hτ : ∀ x, τ (τ x) = x) (hε : ∀ x, ε (τ x) = !ε x) (p : Fin 2 → Fin 2 → ℝ)
    (hp : ∀ a, p a a = 0) (hn : p 0 1 * p 0 1 + p 1 0 * p 1 0 = 1) :
    ∑ σ : V → Fin 2, (∏ q : {q : V // ε q = true}, p (σ q.1) (σ (τ q.1))) *
      (∏ q : {q : V // ε q = true}, p (σ q.1) (σ (τ q.1))) = 1 := by
  simp only [← Finset.prod_mul_distrib]
  refine (pair_fubini ε τ hτ hε fun _ a b => p a b * p a b).trans ?_
  refine Finset.prod_eq_one fun q _ => ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hp, hp]
  linarith

private theorem state_dimer {V : Type*} [Fintype V] [DecidableEq V] (ε : V → Bool) (τ : V → V)
    (hτ : ∀ x, τ (τ x) = x) (hε : ∀ x, ε (τ x) = !ε x) (p : Fin 2 → Fin 2 → ℝ)
    (hp : ∀ a, p a a = 0) (hn : p 0 1 * p 0 1 + p 1 0 * p 1 0 = 1) (x : V) (hx : ε x = true) :
    ∑ σ : V → Fin 2, (∏ q : {q : V // ε q = true}, p (σ q.1) (σ (τ q.1))) *
      (∏ q : {q : V // ε q = true},
        p (swapSpin x (τ x) σ q.1) (swapSpin x (τ x) σ (τ q.1))) = 2 * (p 0 1 * p 1 0) := by
  have hf : ∀ q, ε q = true → ε (τ q) = false := fun q hq => by rw [hε, hq]; rfl
  have hne : ∀ q r, ε q = true → ε r = true → q ≠ τ r := by
    intro q r hq hr h
    have h1 := hf r hr
    rw [← h, hq] at h1
    exact Bool.noConfusion h1
  have h1 : ∀ σ : V → Fin 2, (∏ q : {q : V // ε q = true}, p (σ q.1) (σ (τ q.1))) *
      (∏ q : {q : V // ε q = true},
        p (swapSpin x (τ x) σ q.1) (swapSpin x (τ x) σ (τ q.1))) =
      ∏ q : {q : V // ε q = true}, (fun (q : {q : V // ε q = true}) (a b : Fin 2) =>
        if q.1 = x then p a b * p b a else p a b * p a b) q (σ q.1) (σ (τ q.1)) := by
    intro σ
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    dsimp only
    by_cases hq : q.1 = x
    · rw [ite_eq_left hq, hq, swap_apply, swap_apply, ite_eq_right (hne x x hx hx),
        ite_eq_left rfl, ite_eq_left rfl]
    · have h2 : τ q.1 ≠ τ x := fun h => hq (by rw [← hτ q.1, h, hτ])
      rw [ite_eq_right hq, swap_apply, swap_apply, ite_eq_right (hne q.1 x q.2 hx),
        ite_eq_right hq, ite_eq_right h2, ite_eq_right (hne x q.1 hx q.2).symm]
  rw [Finset.sum_congr rfl fun σ _ => h1 σ]
  refine (pair_fubini ε τ hτ hε fun (q : {q : V // ε q = true}) (a b : Fin 2) =>
    if q.1 = x then p a b * p b a else p a b * p a b).trans ?_
  rw [← prod_single_pair ε x hx (2 * (p 0 1 * p 1 0))]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases hq : q.1 = x
  · simp only [ite_eq_left hq, Fin.sum_univ_two, hp]
    ring
  · simp only [ite_eq_right hq, Fin.sum_univ_two, hp]
    linarith

private theorem state_cross {V : Type*} [Fintype V] [DecidableEq V] (ε : V → Bool) (τ : V → V)
    (hτ : ∀ x, τ (τ x) = x) (hε : ∀ x, ε (τ x) = !ε x) (p : Fin 2 → Fin 2 → ℝ)
    (hp : ∀ a, p a a = 0) (hn : p 0 1 * p 0 1 + p 1 0 * p 1 0 = 1) (x z : V) (hx : ε x = true)
    (hz : ε z = true) (hxz : x ≠ z) :
    ∑ σ : V → Fin 2, (∏ q : {q : V // ε q = true}, p (σ q.1) (σ (τ q.1))) *
      (∏ q : {q : V // ε q = true},
        p (swapSpin x (τ z) σ q.1) (swapSpin x (τ z) σ (τ q.1))) =
      2 * ((p 0 1 * p 0 1) * (p 1 0 * p 1 0)) := by
  have hf : ∀ q, ε q = true → ε (τ q) = false := fun q hq => by rw [hε, hq]; rfl
  have hne : ∀ q r, ε q = true → ε r = true → q ≠ τ r := by
    intro q r hq hr h
    have h1 := hf r hr
    rw [← h, hq] at h1
    exact Bool.noConfusion h1
  have hτi : τ x ≠ τ z := fun h => hxz (by rw [← hτ x, h, hτ])
  have h1 : ∀ σ : V → Fin 2, (∏ q : {q : V // ε q = true}, p (σ q.1) (σ (τ q.1))) *
      (∏ q : {q : V // ε q = true},
        p (swapSpin x (τ z) σ q.1) (swapSpin x (τ z) σ (τ q.1))) =
      ∑ v : Fin 2, ∏ q : {q : V // ε q = true},
        (fun (q : {q : V // ε q = true}) (a b : Fin 2) =>
          p a b * p a b * (if q.1 = x then (if a = v then 1 else 0) else 1) *
            (if q.1 = z then (if b = v then 1 else 0) else 1)) q (σ q.1) (σ (τ q.1)) := by
    intro σ
    have hzero1 : ∀ v : Fin 2, σ x ≠ v → ∏ q : {q : V // ε q = true},
        (fun (q : {q : V // ε q = true}) (a b : Fin 2) =>
          p a b * p a b * (if q.1 = x then (if a = v then 1 else 0) else 1) *
            (if q.1 = z then (if b = v then 1 else 0) else 1)) q (σ q.1) (σ (τ q.1)) = 0 := by
      intro v hv
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨x, hx⟩ : {q : V // ε q = true})) ?_
      dsimp only
      rw [ite_eq_left rfl, ite_eq_right hv, mul_zero, zero_mul]
    have hzero2 : ∀ v : Fin 2, σ (τ z) ≠ v → ∏ q : {q : V // ε q = true},
        (fun (q : {q : V // ε q = true}) (a b : Fin 2) =>
          p a b * p a b * (if q.1 = x then (if a = v then 1 else 0) else 1) *
            (if q.1 = z then (if b = v then 1 else 0) else 1)) q (σ q.1) (σ (τ q.1)) = 0 := by
      intro v hv
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨z, hz⟩ : {q : V // ε q = true})) ?_
      dsimp only
      rw [ite_eq_left (rfl : z = z), ite_eq_right hv, mul_zero]
    by_cases h : σ x = σ (τ z)
    · rw [swap_same h, Finset.sum_eq_single (σ x) (fun v _ hv => hzero1 v hv.symm)
        (fun h => absurd (Finset.mem_univ _) h), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q _ => ?_
      dsimp only
      have e1 : (if q.1 = x then (if σ q.1 = σ x then (1 : ℝ) else 0) else 1) = 1 := by
        by_cases hq : q.1 = x
        · rw [ite_eq_left hq, hq, ite_eq_left rfl]
        · rw [ite_eq_right hq]
      have e2 : (if q.1 = z then (if σ (τ q.1) = σ x then (1 : ℝ) else 0) else 1) = 1 := by
        by_cases hq : q.1 = z
        · rw [ite_eq_left hq, hq, ite_eq_left h.symm]
        · rw [ite_eq_right hq]
      rw [e1, e2, mul_one, mul_one]
    · have hR : ∀ v ∈ (Finset.univ : Finset (Fin 2)), ∏ q : {q : V // ε q = true},
          (fun (q : {q : V // ε q = true}) (a b : Fin 2) =>
            p a b * p a b * (if q.1 = x then (if a = v then 1 else 0) else 1) *
              (if q.1 = z then (if b = v then 1 else 0) else 1)) q (σ q.1) (σ (τ q.1)) = 0 := by
        intro v _
        by_cases hv : σ x = v
        · exact hzero2 v fun h' => h (hv.trans h'.symm)
        · exact hzero1 v hv
      rw [Finset.sum_eq_zero hR]
      have hpig : ∀ a b c : Fin 2, a ≠ b → a = c ∨ b = c := by decide
      rcases hpig _ _ (σ (τ x)) h with h' | h'
      · have h2 : ∏ q : {q : V // ε q = true}, p (σ q.1) (σ (τ q.1)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ (⟨x, hx⟩ : {q : V // ε q = true})) ?_
          dsimp only
          rw [h', hp]
        rw [h2, zero_mul]
      · have h2 : ∏ q : {q : V // ε q = true},
            p (swapSpin x (τ z) σ q.1) (swapSpin x (τ z) σ (τ q.1)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ (⟨x, hx⟩ : {q : V // ε q = true})) ?_
          dsimp only
          rw [swap_apply, swap_apply, ite_eq_right (hne x z hx hz), ite_eq_left rfl,
            ite_eq_right hτi, ite_eq_right (hne x x hx hx).symm, h', hp]
        rw [h2, mul_zero]
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_comm]
  have h2 : ∀ v : Fin 2, ∑ σ : V → Fin 2, ∏ q : {q : V // ε q = true},
      (fun (q : {q : V // ε q = true}) (a b : Fin 2) =>
        p a b * p a b * (if q.1 = x then (if a = v then 1 else 0) else 1) *
          (if q.1 = z then (if b = v then 1 else 0) else 1)) q (σ q.1) (σ (τ q.1)) =
      (p 0 1 * p 0 1) * (p 1 0 * p 1 0) := by
    intro v
    refine (pair_fubini ε τ hτ hε fun (q : {q : V // ε q = true}) (a b : Fin 2) =>
      p a b * p a b * (if q.1 = x then (if a = v then 1 else 0) else 1) *
        (if q.1 = z then (if b = v then 1 else 0) else 1)).trans ?_
    have hv : ∀ v : Fin 2, v = 0 ∨ v = 1 := by decide
    have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    have h01 : ¬ ((0 : Fin 2) = 1) := by decide
    rcases hv v with rfl | rfl
    · rw [← prod_single_pair ε x hx (p 0 1 * p 0 1), ← prod_single_pair ε z hz (p 1 0 * p 1 0),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q _ => ?_
      simp only [Fin.sum_univ_two, hp, ite_eq_right h10, if_true]
      by_cases hq : q.1 = x
      · have hq' : ¬ q.1 = z := fun h => hxz (hq.symm.trans h)
        simp only [ite_eq_left hq, ite_eq_right hq']
        ring
      · by_cases hq' : q.1 = z
        · simp only [ite_eq_right hq, ite_eq_left hq']
          ring
        · simp only [ite_eq_right hq, ite_eq_right hq']
          linarith
    · rw [mul_comm (p 0 1 * p 0 1), ← prod_single_pair ε x hx (p 1 0 * p 1 0),
        ← prod_single_pair ε z hz (p 0 1 * p 0 1), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q _ => ?_
      simp only [Fin.sum_univ_two, hp, ite_eq_right h01, if_true]
      by_cases hq : q.1 = x
      · have hq' : ¬ q.1 = z := fun h => hxz (hq.symm.trans h)
        simp only [ite_eq_left hq, ite_eq_right hq']
        ring
      · by_cases hq' : q.1 = z
        · simp only [ite_eq_right hq, ite_eq_left hq']
          ring
        · simp only [ite_eq_right hq, ite_eq_right hq']
          linarith
  rw [Fin.sum_univ_two, h2, h2]
  ring

/-- The product state, with its overlaps under all swaps of sites of opposite parity. -/
private theorem state_exists {V : Type*} [Fintype V] [DecidableEq V] (ε : V → Bool) (τ : V → V)
    (hτ : ∀ x, τ (τ x) = x) (hε : ∀ x, ε (τ x) = !ε x) (α β s : ℝ)
    (h1 : α * α + β * β = 1) (h2 : 2 * (α * β) = s) :
    ∃ u : (V → Fin 2) → ℝ, ∑ σ, u σ * u σ = 1 ∧
      (∀ x, ∑ σ, u σ * u (swapSpin x (τ x) σ) = -s) ∧
      ∀ x y, ε x ≠ ε y → y ≠ τ x → ∑ σ, u σ * u (swapSpin x y σ) = s ^ 2 / 2 := by
  obtain ⟨p, hp, hp1, hp2⟩ : ∃ p : Fin 2 → Fin 2 → ℝ,
      (∀ a, p a a = 0) ∧ p 0 1 = α ∧ p 1 0 = -β := by
    refine ⟨fun a b => if a = b then 0 else if a = 0 then α else -β,
      fun a => ite_eq_left rfl, ?_, ?_⟩
    · have h01 : ¬ ((0 : Fin 2) = 1) := by decide
      dsimp only
      rw [ite_eq_right h01, ite_eq_left rfl]
    · have h10 : ¬ ((1 : Fin 2) = 0) := by decide
      dsimp only
      rw [ite_eq_right h10, ite_eq_right h10]
  have hn : p 0 1 * p 0 1 + p 1 0 * p 1 0 = 1 := by
    rw [hp1, hp2]
    linarith
  have hs : 2 * ((p 0 1 * p 0 1) * (p 1 0 * p 1 0)) = s ^ 2 / 2 := by
    rw [hp1, hp2, ← h2]
    ring
  have hd : 2 * (p 0 1 * p 1 0) = -s := by
    rw [hp1, hp2, ← h2]
    ring
  refine ⟨fun σ => ∏ q : {q : V // ε q = true}, p (σ q.1) (σ (τ q.1)),
    state_norm ε τ hτ hε p hp hn, ?_, ?_⟩
  · intro x
    by_cases hx : ε x = true
    · exact (state_dimer ε τ hτ hε p hp hn x hx).trans hd
    · have hx' : ε (τ x) = true := by
        rw [hε]
        simpa using hx
      have h3 := (state_dimer ε τ hτ hε p hp hn (τ x) hx').trans hd
      rw [hτ] at h3
      simp only [swap_symm x (τ x)]
      exact h3
  · intro x y hxy hy
    by_cases hx : ε x = true
    · have hy' : ε (τ y) = true := by
        rw [hε]
        cases h : ε y
        · rfl
        · exact absurd (hx.trans h.symm) hxy
      have h3 := (state_cross ε τ hτ hε p hp hn x (τ y) hx hy'
        (fun h => hy (by rw [h, hτ]))).trans hs
      rw [hτ] at h3
      exact h3
    · have hx' : ε (τ x) = true := by
        rw [hε]
        simpa using hx
      have hy' : ε y = true := by
        cases h : ε y
        · cases h' : ε x
          · exact absurd (h'.trans h.symm) hxy
          · exact absurd h' hx
        · rfl
      have h3 := (state_cross ε τ hτ hε p hp hn y (τ x) hy' hx' hy).trans hs
      rw [hτ] at h3
      simp only [swap_symm x y]
      exact h3
/-! ### Helpers: parity and pairing on the torus -/

/-- Pairing data on the torus, and the lower bound `2 d` for the degree. -/
private theorem torus_pairing (d L : ℕ) [NeZero L] (hd : 1 ≤ d) (hL : 4 ∣ L) :
    ∃ (ε : Site d L → Bool) (τ : Site d L → Site d L),
      (∀ x, τ (τ x) = x) ∧ (∀ x, ε (τ x) = !ε x) ∧
      (∀ x y, (torusGraph d L).Adj x y → ε x ≠ ε y) ∧
      (∀ x, (torusGraph d L).Adj x (τ x)) ∧
      ∀ x, d * 2 ≤ (Finset.univ.filter fun y => (torusGraph d L).Adj x y).card := by
  have h2L : 2 ∣ L := Dvd.dvd.trans (by decide) hL
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hL4 : 4 ≤ L := Nat.le_of_dvd hL0 hL
  obtain ⟨c, -⟩ : ∃ c : ZMod L →+* ZMod 2, c = c := ⟨ZMod.castHom h2L (ZMod 2), rfl⟩
  have hz1 : ∀ a : ZMod 2, decide (a + 1 = 0) = !decide (a = 0) := by
    first
      | decide
      | (intro a; fin_cases a <;> rfl)
  have hz2 : ∀ a : ZMod 2, decide (a - 1 = 0) = !decide (a = 0) := by
    first
      | decide
      | (intro a; fin_cases a <;> rfl)
  have hz3 : ∀ a : ZMod 2, a = 0 → a + 1 ≠ 0 := by decide
  have hz4 : ∀ a : ZMod 2, a ≠ 0 → a - 1 = 0 := by decide
  have hone : (1 : ZMod L) ≠ 0 := by
    intro h
    have h1 : ((1 : ℕ) : ZMod L) = 0 := by rw [Nat.cast_one]; exact h
    have h2 := Nat.le_of_dvd Nat.one_pos ((ZMod.natCast_eq_zero_iff 1 L).mp h1)
    omega
  have htwo : (1 : ZMod L) + 1 ≠ 0 := by
    intro h
    have h1 : ((1 + 1 : ℕ) : ZMod L) = 0 := by rw [Nat.cast_add, Nat.cast_one]; exact h
    have h2 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (1 + 1) L).mp h1)
    omega
  have hsingle : ∀ j : Fin d, ∑ i, c ((Pi.single j 1 : Site d L) i) = 1 := by
    intro j
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, map_one]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi, map_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hadd : ∀ (x : Site d L) (j : Fin d),
      ∑ i, c ((x + Pi.single j 1 : Site d L) i) = (∑ i, c (x i)) + 1 := by
    intro x j
    rw [← hsingle j, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, map_add]
  have hsub : ∀ (x : Site d L) (j : Fin d),
      ∑ i, c ((x - Pi.single j 1 : Site d L) i) = (∑ i, c (x i)) - 1 := by
    intro x j
    rw [← hsingle j, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply, map_sub]
  have hεadd : ∀ (x : Site d L) (j : Fin d),
      decide (∑ i, c ((x + Pi.single j 1 : Site d L) i) = 0) = !decide (∑ i, c (x i) = 0) := by
    intro x j
    rw [hadd x j]
    exact hz1 _
  have hεsub : ∀ (x : Site d L) (j : Fin d),
      decide (∑ i, c ((x - Pi.single j 1 : Site d L) i) = 0) = !decide (∑ i, c (x i) = 0) := by
    intro x j
    rw [hsub x j]
    exact hz2 _
  have hbne : ∀ b b' : Bool, b' = !b → b ≠ b' := by decide
  have hadj1 : ∀ (x : Site d L) (j : Fin d), (torusGraph d L).Adj x (x + Pi.single j 1) := by
    intro x j
    refine ⟨fun h => ?_, j, Or.inl rfl⟩
    have h1 := hεadd x j
    rw [← h] at h1
    exact hbne _ _ h1 rfl
  have hadj2 : ∀ (x : Site d L) (j : Fin d), (torusGraph d L).Adj x (x - Pi.single j 1) := by
    intro x j
    refine ⟨fun h => ?_, j, Or.inr (sub_add_cancel _ _).symm⟩
    have h1 := hεsub x j
    rw [← h] at h1
    exact hbne _ _ h1 rfl
  obtain ⟨j₀, -⟩ : ∃ j₀ : Fin d, j₀ = j₀ := ⟨⟨0, hd⟩, rfl⟩
  refine ⟨fun x => decide (∑ i, c (x i) = 0),
    fun x => if c (x j₀) = 0 then x + Pi.single j₀ 1 else x - Pi.single j₀ 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only
    by_cases h : c (x j₀) = 0
    · have h1 : ¬ c ((x + Pi.single j₀ 1 : Site d L) j₀) = 0 := by
        rw [Pi.add_apply, Pi.single_eq_same, map_add, map_one]
        exact hz3 _ h
      rw [ite_eq_left h, ite_eq_right h1, add_sub_cancel_right]
    · have h1 : c ((x - Pi.single j₀ 1 : Site d L) j₀) = 0 := by
        rw [Pi.sub_apply, Pi.single_eq_same, map_sub, map_one]
        exact hz4 _ h
      rw [ite_eq_right h, ite_eq_left h1, sub_add_cancel]
  · intro x
    dsimp only
    by_cases h : c (x j₀) = 0
    · rw [ite_eq_left h]
      exact hεadd x j₀
    · rw [ite_eq_right h]
      exact hεsub x j₀
  · intro x y h
    obtain ⟨-, j, h | h⟩ := h
    · rw [h]
      exact hbne _ _ (hεadd x j)
    · rw [h]
      exact (hbne _ _ (hεadd y j)).symm
  · intro x
    dsimp only
    by_cases h : c (x j₀) = 0
    · rw [ite_eq_left h]
      exact hadj1 x j₀
    · rw [ite_eq_right h]
      exact hadj2 x j₀
  · intro x
    have hs1 : ∀ i j : Fin d, (Pi.single i 1 : Site d L) = Pi.single j 1 → i = j := by
      intro i j h
      by_contra hij
      have h1 := congrFun h i
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at h1
      exact hone h1
    have hs2 : ∀ i j : Fin d, (Pi.single i 1 : Site d L) + Pi.single j 1 ≠ 0 := by
      intro i j h
      have h1 := congrFun h i
      rw [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at h1
      by_cases hij : i = j
      · rw [hij, Pi.single_eq_same] at h1
        exact htwo h1
      · rw [Pi.single_eq_of_ne hij, add_zero] at h1
        exact hone h1
    have hinj : Function.Injective (fun jb : Fin d × Bool =>
        if jb.2 = true then x + (Pi.single jb.1 1 : Site d L) else x - Pi.single jb.1 1) := by
      rintro ⟨i, b⟩ ⟨j, b'⟩ h
      cases b <;> cases b'
      · have h1 : x - (Pi.single i 1 : Site d L) = x - Pi.single j 1 := h
        rw [hs1 i j (sub_right_injective h1)]
      · have h1 : x - (Pi.single i 1 : Site d L) = x + Pi.single j 1 := h
        refine absurd ?_ (hs2 i j)
        have h2 : x + ((Pi.single i 1 : Site d L) + Pi.single j 1) = x + 0 := by
          rw [add_comm (Pi.single i 1 : Site d L), ← add_assoc, ← h1, sub_add_cancel, add_zero]
        exact add_left_cancel h2
      · have h1 : x + (Pi.single i 1 : Site d L) = x - Pi.single j 1 := h
        refine absurd ?_ (hs2 i j)
        have h2 : x + ((Pi.single i 1 : Site d L) + Pi.single j 1) = x + 0 := by
          rw [← add_assoc, h1, sub_add_cancel, add_zero]
        exact add_left_cancel h2
      · have h1 : x + (Pi.single i 1 : Site d L) = x + Pi.single j 1 := h
        rw [hs1 i j (add_left_cancel h1)]
    have hcard := Finset.card_image_of_injective (Finset.univ : Finset (Fin d × Bool)) hinj
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
    rw [← hcard]
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨⟨j, b⟩, -, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    cases b
    · exact hadj2 x j
    · exact hadj1 x j

private theorem neighbor_sum {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → Prop)
    [DecidableRel A] (τ : V → V) (E : V → V → ℝ) (a b : ℝ) (k : ℕ) (hb : 0 ≤ b)
    (hA : ∀ x, A x (τ x)) (hdeg : ∀ x, k ≤ (Finset.univ.filter fun y => A x y).card)
    (h1 : ∀ x, E x (τ x) = a) (h2 : ∀ x y, A x y → y ≠ τ x → E x y = b) :
    (Fintype.card V : ℝ) * ((k : ℝ) * b + (a - b)) ≤
      ∑ x, ∑ y, if A x y then E x y else 0 := by
  have hx : ∀ x ∈ (Finset.univ : Finset V), (k : ℝ) * b + (a - b) ≤
      ∑ y, if A x y then E x y else 0 := by
    intro x _
    have h3 : ∀ y ∈ (Finset.univ : Finset V), (if A x y then E x y else 0) =
        (if A x y then b else 0) + if y = τ x then a - b else 0 := by
      intro y _
      by_cases hy : y = τ x
      · rw [hy, ite_eq_left (hA x), ite_eq_left (hA x), ite_eq_left rfl, h1]
        ring
      · rw [ite_eq_right hy, add_zero]
        by_cases hxy : A x y
        · rw [ite_eq_left hxy, ite_eq_left hxy, h2 x y hxy hy]
        · rw [ite_eq_right hxy, ite_eq_right hxy]
    rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    have h4 : (k : ℝ) ≤ ((Finset.univ.filter fun y => A x y).card : ℝ) :=
      Nat.cast_le.mpr (hdeg x)
    linarith [mul_le_mul_of_nonneg_right h4 hb]
  have h5 := Finset.card_nsmul_le_sum _ _ _ hx
  rwa [nsmul_eq_mul, Finset.card_univ] at h5

private theorem sum_half {ι : Type*} (N : Finset ι) (A C : ℝ) (B D : ι → ℝ) :
    ∑ y ∈ N, (1 / 2 * (A - B y) + 1 / 2 * (C - D y)) =
      (N.card : ℝ) / 2 * (A + C) - 1 / 2 * (∑ y ∈ N, B y) - 1 / 2 * ∑ y ∈ N, D y := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- The final arithmetic, with `t = 2 d - 1` and `s = 1 / t`. -/
private theorem final_arith (D t s M : ℝ) (ht : t = 2 * D - 1) (hst : s * t = 1) :
    M * (2 * D * (1 / 2 * (1 - s ^ 2 / 2)) + (1 / 2 * (1 - -s) - 1 / 2 * (1 - s ^ 2 / 2))) =
      2 * ((D / 2 + s / 8) * M) := by
  have hD : 2 * D = t + 1 := by linarith
  have h1 : s ^ 2 * t = s := by
    calc s ^ 2 * t = s * (s * t) := by ring
      _ = s := by rw [hst, mul_one]
  have hD' : D = (t + 1) / 2 := by linarith
  rw [hD']
  linear_combination (-(M / 4)) * h1

/-! ### Helpers: from complex vectors to real sums -/

private theorem norm_sq_parts {V : Type*} [Fintype V] [DecidableEq V] (φ : SpinVec V) :
    ‖φ‖ ^ 2 = (∑ σ, (φ σ).re * (φ σ).re) + ∑ σ, (φ σ).im * (φ σ).im := by
  rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]

private theorem inner_re_parts (a b : ℂ) : (⟪a, b⟫_ℂ).re = a.re * b.re + a.im * b.im := by
  have e : ⟪a, b⟫_ℂ = b * (starRingEnd ℂ) a := RCLike.inner_apply a b
  rw [e, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem singlet_re {V : Type*} [Fintype V] [DecidableEq V] (x y : V) (φ : SpinVec V) :
    (⟪φ, spinSinglet x y φ⟫_ℂ).re =
      1 / 2 * ((∑ σ, (φ σ).re * (φ σ).re) - ∑ σ, (φ σ).re * (φ (swapSpin x y σ)).re) +
      1 / 2 * ((∑ σ, (φ σ).im * (φ σ).im) - ∑ σ, (φ σ).im * (φ (swapSpin x y σ)).im) := by
  have hpt : ∀ σ : V → Fin 2, (φ σ).re * ((spinSinglet x y φ) σ).re +
      (φ σ).im * ((spinSinglet x y φ) σ).im =
      1 / 2 * ((φ σ).re * (φ σ).re - (φ σ).re * (φ (swapSpin x y σ)).re) +
      1 / 2 * ((φ σ).im * (φ σ).im - (φ σ).im * (φ (swapSpin x y σ)).im) := by
    intro σ
    have h1 : (spinSinglet x y φ) σ =
        if σ x = σ y then 0 else (1 / 2 : ℂ) * (φ σ - φ (swapSpin x y σ)) := rfl
    have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      first
        | (norm_num; done)
        | (push_cast; rfl)
    rw [h1]
    by_cases h : σ x = σ y
    · rw [ite_eq_left h, swap_same h, Complex.zero_re, Complex.zero_im]
      ring
    · rw [ite_eq_right h, h2, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.sub_re,
        Complex.sub_im]
      ring
  have h3 : (⟪φ, spinSinglet x y φ⟫_ℂ).re = ∑ σ, ((φ σ).re * ((spinSinglet x y φ) σ).re +
      (φ σ).im * ((spinSinglet x y φ) σ).im) := by
    rw [PiLp.inner_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun σ _ => inner_re_parts _ _
  rw [h3, Finset.sum_congr rfl fun σ _ => hpt σ, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]

/-- Anderson's bound: for a central spin `x₀` and `z = |Nbs|` distinct neighbor spins `Nbs`
(`x₀ ∉ Nbs`), `∑_{y ∈ Nbs} ⟨φ, P_{x₀ y} φ⟩ ≤ ((z + 1) / 2) ‖φ‖²`. -/
theorem anderson_bound {V : Type*} [Fintype V] [DecidableEq V]
    (x₀ : V) (Nbs : Finset V) (hx₀ : x₀ ∉ Nbs) (φ : SpinVec V) :
    (∑ y ∈ Nbs, (⟪φ, spinSinglet x₀ y φ⟫_ℂ).re) ≤
      (((Nbs.card : ℝ) + 1) / 2) * ‖φ‖ ^ 2 := by
  have h1 : 0 ≤ (∑ σ, (φ σ).re * (φ σ).re) +
      ∑ y ∈ Nbs, ∑ σ, (φ σ).re * (φ (swapSpin x₀ y σ)).re :=
    star_bound x₀ Nbs hx₀ fun σ => (φ σ).re
  have h2 : 0 ≤ (∑ σ, (φ σ).im * (φ σ).im) +
      ∑ y ∈ Nbs, ∑ σ, (φ σ).im * (φ (swapSpin x₀ y σ)).im :=
    star_bound x₀ Nbs hx₀ fun σ => (φ σ).im
  have h3 : (∑ y ∈ Nbs, (⟪φ, spinSinglet x₀ y φ⟫_ℂ).re) =
      (Nbs.card : ℝ) / 2 * ((∑ σ, (φ σ).re * (φ σ).re) + ∑ σ, (φ σ).im * (φ σ).im) -
        1 / 2 * (∑ y ∈ Nbs, ∑ σ, (φ σ).re * (φ (swapSpin x₀ y σ)).re) -
        1 / 2 * ∑ y ∈ Nbs, ∑ σ, (φ σ).im * (φ (swapSpin x₀ y σ)).im := by
    rw [Finset.sum_congr rfl fun y _ => singlet_re x₀ y φ]
    exact sum_half Nbs _ _ (fun y => ∑ σ, (φ σ).re * (φ (swapSpin x₀ y σ)).re)
      (fun y => ∑ σ, (φ σ).im * (φ (swapSpin x₀ y σ)).im)
  rw [h3, norm_sq_parts φ]
  generalize (∑ σ, (φ σ).re * (φ σ).re) = A at h1 ⊢
  generalize (∑ σ, (φ σ).im * (φ σ).im) = C at h2 ⊢
  generalize (∑ y ∈ Nbs, ∑ σ, (φ σ).re * (φ (swapSpin x₀ y σ)).re) = B at h1 ⊢
  generalize (∑ y ∈ Nbs, ∑ σ, (φ σ).im * (φ (swapSpin x₀ y σ)).im) = D at h2 ⊢
  have h4 : ((Nbs.card : ℝ) + 1) / 2 * (A + C) =
      (Nbs.card : ℝ) / 2 * (A + C) + 1 / 2 * (A + C) := by ring
  rw [h4]
  linarith

/-- Dimer product trial state lower bound (Theorem 1.1 eq. (1.3)):
there exists a unit vector `φ` on `(ℤ/Lℤ)^d` with exchange expectation at least
`(d / 2 + 1 / (8 (2 d - 1))) L^d`. -/
theorem dimer_trial_state (d L : ℕ) [NeZero L] (hd : 1 ≤ d) (hL : 4 ∣ L) :
    ∃ φ : SpinVec (Site d L), ‖φ‖ = 1 ∧
      ((d : ℝ) / 2 + 1 / (8 * (2 * (d : ℝ) - 1))) * ((L ^ d : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) * ∑ x : Site d L, ∑ y : Site d L,
          if (torusGraph d L).Adj x y then (⟪φ, spinSinglet x y φ⟫_ℂ).re else 0 := by
  obtain ⟨ε, τ, hτ, hε, hadj, hτadj, hdeg⟩ := torus_pairing d L hd hL
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * (d : ℝ) - 1 := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / t := ⟨_, rfl⟩
  have hst : s * t = 1 := by
    rw [hs]
    exact one_div_mul_cancel ht0.ne'
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact one_div_nonneg.mpr ht0.le
  have hs1 : s ≤ 1 := by nlinarith [mul_nonneg hs0 (sub_nonneg.mpr ht1)]
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A * A = 1 + s :=
    ⟨Real.sqrt (1 + s), Real.mul_self_sqrt (by linarith)⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B * B = 1 - s :=
    ⟨Real.sqrt (1 - s), Real.mul_self_sqrt (by linarith)⟩
  obtain ⟨u, hu1, hu2, hu3⟩ := state_exists ε τ hτ hε ((A + B) / 2) ((A - B) / 2) s
    (by linear_combination (1 / 2) * hA + (1 / 2) * hB)
    (by linear_combination (1 / 2) * hA - (1 / 2) * hB)
  obtain ⟨φ, hφ⟩ : ∃ φ : SpinVec (Site d L), ∀ σ, φ σ = ((u σ : ℝ) : ℂ) :=
    ⟨WithLp.toLp 2 fun σ => ((u σ : ℝ) : ℂ), fun _ => rfl⟩
  have hre : ∀ σ, (φ σ).re = u σ := fun σ => by rw [hφ, Complex.ofReal_re]
  have him : ∀ σ, (φ σ).im = 0 := fun σ => by rw [hφ, Complex.ofReal_im]
  have hnorm : ‖φ‖ ^ 2 = 1 := by
    rw [norm_sq_parts]
    simp only [hre, him, mul_zero, Finset.sum_const_zero, add_zero, hu1]
  have hE : ∀ x y : Site d L, (⟪φ, spinSinglet x y φ⟫_ℂ).re =
      1 / 2 * (1 - ∑ σ, u σ * u (swapSpin x y σ)) := by
    intro x y
    rw [singlet_re]
    simp only [hre, him, mul_zero, Finset.sum_const_zero, sub_zero, add_zero, hu1]
  refine ⟨φ, (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hnorm, ?_⟩
  have key : (Fintype.card (Site d L) : ℝ) * (((d * 2 : ℕ) : ℝ) * (1 / 2 * (1 - s ^ 2 / 2)) +
      (1 / 2 * (1 - -s) - 1 / 2 * (1 - s ^ 2 / 2))) ≤
      ∑ x : Site d L, ∑ y : Site d L,
        if (torusGraph d L).Adj x y then (⟪φ, spinSinglet x y φ⟫_ℂ).re else 0 :=
    neighbor_sum (torusGraph d L).Adj τ (fun x y => (⟪φ, spinSinglet x y φ⟫_ℂ).re)
      (1 / 2 * (1 - -s)) (1 / 2 * (1 - s ^ 2 / 2)) (d * 2) (by linarith) hτadj hdeg
      (fun x => (hE x (τ x)).trans (by rw [hu2 x]))
      (fun x y h hy => (hE x y).trans (by rw [hu3 x y (hadj x y h) hy]))
  have hcard : Fintype.card (Site d L) = L ^ d :=
    (Fintype.card_pi_const (ZMod L) d).trans (by rw [ZMod.card])
  have hk : ((d * 2 : ℕ) : ℝ) = 2 * (d : ℝ) := by
    push_cast
    ring
  rw [hcard, hk, final_arith (d : ℝ) t s ((L ^ d : ℕ) : ℝ) ht hst] at key
  have hcoef : (d : ℝ) / 2 + 1 / (8 * (2 * (d : ℝ) - 1)) = (d : ℝ) / 2 + s / 8 := by
    rw [← ht, hs, div_div, mul_comm t 8]
  rw [hcoef]
  linarith

end StrongExchangeTJ

end
