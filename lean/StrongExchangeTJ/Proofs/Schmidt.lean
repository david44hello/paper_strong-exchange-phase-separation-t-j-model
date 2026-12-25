-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongExchangeTJ.Defs.All
public import Mathlib.Analysis.Matrix.Spectrum

/-! # Schmidt Decomposition for Finite-Dimensional Bipartite Pure States -/

@[expose] public section

noncomputable section

namespace StrongExchangeTJ

open scoped BigOperators InnerProductSpace

/-- The inner product of `EuclideanSpace ℂ γ` in coordinates. -/
private theorem schmidt_inner_coord {γ : Type*} [Fintype γ] (x y : EuclideanSpace ℂ γ) :
    ⟪x, y⟫_ℂ = ∑ c, star (x c) * y c := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact RCLike.inner_apply' (x c) (y c)

/-- Eigenvector basis of `M * Mᴴ`, in coordinates. -/
private theorem schmidt_eigen {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (M : Matrix α β ℂ) :
    ∃ (e : OrthonormalBasis α ℂ (EuclideanSpace ℂ α)) (μ : α → ℝ),
      ∀ j a, ∑ a₁, (∑ b, M a b * star (M a₁ b)) * e j a₁ = (μ j : ℂ) * e j a := by
  have hA : (M * Matrix.conjTranspose M).IsHermitian :=
    Matrix.isHermitian_mul_conjTranspose_self M
  refine ⟨hA.eigenvectorBasis, hA.eigenvalues, fun j a => ?_⟩
  have h := congrFun (hA.mulVec_eigenvectorBasis j) a
  refine Eq.trans ?_ (h.trans ?_)
  · first
      | rfl
      | simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · first
      | exact Complex.real_smul
      | (rw [Pi.smul_apply]; exact Complex.real_smul)
      | simp [Complex.real_smul]

/-- The algebra behind the Gram matrix of the coefficient vectors. -/
private theorem schmidt_gram {α β : Type*} [Fintype α] [Fintype β]
    (M : α → β → ℂ) (x y : α → ℂ) (m : ℂ)
    (hx : ∀ a, ∑ a₁, (∑ b, M a b * star (M a₁ b)) * x a₁ = m * x a) :
    ∑ b, star (∑ a, star (x a) * M a b) * (∑ a, star (y a) * M a b)
      = m * ∑ a, star (y a) * x a := by
  have h1 : ∑ b, star (∑ a, star (x a) * M a b) * (∑ a, star (y a) * M a b)
      = ∑ b, ∑ a, ∑ a₁, star (y a) * ((M a b * star (M a₁ b)) * x a₁) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a₁ _ => ?_
    rw [star_mul', star_star]
    ring
  have h2 : ∑ b, ∑ a, ∑ a₁, star (y a) * ((M a b * star (M a₁ b)) * x a₁)
      = ∑ a, star (y a) * ∑ a₁, (∑ b, M a b * star (M a₁ b)) * x a₁ := by
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_comm.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  have h3 : ∑ a, star (y a) * ∑ a₁, (∑ b, M a b * star (M a₁ b)) * x a₁
      = m * ∑ a, star (y a) * x a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hx a]
    ring
  exact h1.trans (h2.trans h3)

/-- All spectral data needed for the Schmidt decomposition, in coordinates. -/
private theorem schmidt_data {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (M : α → β → ℂ) :
    ∃ (u : α → EuclideanSpace ℂ α) (W : α → β → ℂ) (μ : α → ℝ),
      Orthonormal ℂ u ∧
      (∀ j l, ∑ b, star (W j b) * W l b = if j = l then (μ j : ℂ) else 0) ∧
      (∀ j, ∑ b, ‖W j b‖ ^ 2 = μ j) ∧
      (∑ j, μ j = ∑ b, ∑ a, ‖M a b‖ ^ 2) ∧
      ∀ a b, M a b = ∑ j, u j a * W j b := by
  obtain ⟨e, μ, hμ⟩ := schmidt_eigen M
  obtain ⟨W, hW⟩ : ∃ W : α → β → ℂ, ∀ j b, W j b = ∑ a, star (e j a) * M a b :=
    ⟨fun j b => ∑ a, star (e j a) * M a b, fun _ _ => rfl⟩
  obtain ⟨c, hc0⟩ : ∃ c : β → EuclideanSpace ℂ α, ∀ b a, c b a = M a b :=
    ⟨fun b => WithLp.toLp 2 (fun a => M a b), fun _ _ => rfl⟩
  have hc : ∀ j b, ⟪e j, c b⟫_ℂ = W j b := by
    intro j b
    rw [schmidt_inner_coord, hW]
    exact Finset.sum_congr rfl fun a _ => by rw [hc0]
  have hG : ∀ j l, ∑ b, star (W j b) * W l b = if j = l then (μ j : ℂ) else 0 := by
    intro j l
    have h : ∑ b, star (∑ a, star (e j a) * M a b) * (∑ a, star (e l a) * M a b)
        = (μ j : ℂ) * ∑ a, star (e l a) * e j a :=
      schmidt_gram M (fun a => e j a) (fun a => e l a) (μ j : ℂ) (fun a => hμ j a)
    have h2 : ∑ a, star (e l a) * e j a = if l = j then (1 : ℂ) else 0 :=
      (schmidt_inner_coord (e l) (e j)).symm.trans
        (orthonormal_iff_ite.mp e.orthonormal l j)
    have h3 : ∑ b, star (W j b) * W l b
        = ∑ b, star (∑ a, star (e j a) * M a b) * (∑ a, star (e l a) * M a b) :=
      Finset.sum_congr rfl fun b _ => by rw [hW j b, hW l b]
    rw [h3, h, h2]
    by_cases hjl : j = l
    · rw [if_pos hjl, if_pos hjl.symm, mul_one]
    · rw [if_neg hjl, if_neg (fun h' => hjl h'.symm), mul_zero]
  have hN : ∀ j, ∑ b, ‖W j b‖ ^ 2 = μ j := by
    intro j
    refine Complex.ofReal_inj.mp ?_
    have h := hG j j
    rw [if_pos rfl] at h
    rw [← h, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.ofReal_pow]
    exact (Complex.conj_mul' (W j b)).symm
  refine ⟨fun j => e j, W, μ, e.orthonormal, hG, hN, ?_, ?_⟩
  · have h1 : ∑ j, μ j = ∑ j, ∑ b, ‖W j b‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ => (hN j).symm
    have h2 : ∑ j, ∑ b, ‖W j b‖ ^ 2 = ∑ b, ∑ j, ‖W j b‖ ^ 2 := Finset.sum_comm
    have h3 : ∑ b, ∑ j, ‖W j b‖ ^ 2 = ∑ b, ∑ a, ‖M a b‖ ^ 2 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have h := e.sum_sq_norm_inner_right (c b)
      rw [EuclideanSpace.norm_sq_eq (c b)] at h
      simp only [hc, hc0] at h
      exact h
    exact h1.trans (h2.trans h3)
  · intro a b
    have h := e.sum_inner_mul_inner (EuclideanSpace.single a (1 : ℂ)) (c b)
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul, hc, hc0] at h
    exact h.symm

/-- Enumerating a finset by `Fin P.card` does not change sums supported on it. -/
private theorem schmidt_sum_enum {α R : Type*} [Fintype α] [AddCommMonoid R]
    (P : Finset α) (g : α → R) (h : ∀ j, j ∉ P → g j = 0) :
    ∑ i : Fin P.card, g (P.equivFin.symm i).1 = ∑ j, g j := by
  have h1 : ∑ i : Fin P.card, g (P.equivFin.symm i).1 = ∑ x : P, g x.1 :=
    Equiv.sum_comp P.equivFin.symm (fun x : P => g x.1)
  have h2 : ∑ x : P, g x.1 = ∑ x ∈ P, g x := Finset.sum_coe_sort P g
  have h3 : ∑ x ∈ P, g x = ∑ j, g j :=
    Finset.sum_subset (Finset.subset_univ P) fun j _ hj => h j hj
  exact h1.trans (h2.trans h3)

/-- Enumeration of the indices with positive eigenvalue. -/
private theorem schmidt_enum {α : Type*} [Fintype α] (μ : α → ℝ) :
    ∃ (k : ℕ) (f : Fin k → α), Function.Injective f ∧ (∀ i, 0 < μ (f i)) ∧
      (∀ g : α → ℝ, (∀ j, ¬ 0 < μ j → g j = 0) → ∑ i, g (f i) = ∑ j, g j) ∧
      (∀ g : α → ℂ, (∀ j, ¬ 0 < μ j → g j = 0) → ∑ i, g (f i) = ∑ j, g j) := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Finset α, ∀ j, j ∈ P ↔ 0 < μ j :=
    ⟨Finset.univ.filter fun j => 0 < μ j, fun j => by simp⟩
  refine ⟨P.card, fun i => (P.equivFin.symm i).1, ?_, ?_, ?_, ?_⟩
  · intro i i' h
    exact P.equivFin.symm.injective (Subtype.ext h)
  · intro i
    exact (hP _).mp (P.equivFin.symm i).2
  · intro g hg
    exact schmidt_sum_enum P g fun j hj => hg j fun h => hj ((hP j).mpr h)
  · intro g hg
    exact schmidt_sum_enum P g fun j hj => hg j fun h => hj ((hP j).mpr h)

/-- Every unit vector `ψ : EuclideanSpace ℂ (α × β)` admits a Schmidt decomposition
`ψ (a, b) = ∑ i, s_i u_i(a) v_i(b)` with `s_i > 0`, `∑ s_i^2 = 1`, and orthonormal `u, v`. -/
theorem exists_schmidt_decomposition {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (ψ : EuclideanSpace ℂ (α × β)) (hψ : ‖ψ‖ = 1) :
    ∃ (k : ℕ) (s : Fin k → ℝ) (u : Fin k → EuclideanSpace ℂ α) (v : Fin k → EuclideanSpace ℂ β),
      (∀ i, 0 < s i) ∧
      (∑ i, s i ^ 2 = 1) ∧
      Orthonormal ℂ u ∧
      Orthonormal ℂ v ∧
      ∀ a b, ψ (a, b) = ∑ i, (s i : ℂ) * u i a * v i b := by
  obtain ⟨u, W, μ, hu, hG, hN, hsum, hE⟩ := schmidt_data (fun a b => ψ (a, b))
  obtain ⟨k, f, hinj, hpos, hsR, hsC⟩ := schmidt_enum μ
  have hS : ∑ j, μ j = 1 := by
    have h := EuclideanSpace.norm_sq_eq ψ
    rw [hψ, Fintype.sum_prod_type] at h
    have h' : ∑ a, ∑ b, ‖ψ (a, b)‖ ^ 2 = ∑ b, ∑ a, ‖ψ (a, b)‖ ^ 2 := Finset.sum_comm
    exact hsum.trans (h'.symm.trans (h.symm.trans (one_pow 2)))
  have hμ0 : ∀ j, 0 ≤ μ j := fun j =>
    le_of_le_of_eq (Finset.sum_nonneg fun b _ => sq_nonneg ‖W j b‖) (hN j)
  have hz : ∀ j, ¬ 0 < μ j → μ j = 0 := fun j hj => le_antisymm (not_lt.mp hj) (hμ0 j)
  have hW0 : ∀ j, ¬ 0 < μ j → ∀ b, W j b = 0 := by
    intro j hj b
    have h := (hN j).trans (hz j hj)
    have h' := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ => sq_nonneg ‖W j b‖)).mp h b (Finset.mem_univ b)
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h')
  obtain ⟨s, hs⟩ : ∃ s : Fin k → ℝ, ∀ i, s i = Real.sqrt (μ (f i)) :=
    ⟨fun i => Real.sqrt (μ (f i)), fun _ => rfl⟩
  have hspos : ∀ i, 0 < s i := by
    intro i
    rw [hs i]
    exact Real.sqrt_pos.mpr (hpos i)
  have hssq : ∀ i, s i ^ 2 = μ (f i) := by
    intro i
    rw [hs i]
    exact Real.sq_sqrt (hμ0 (f i))
  have hsne : ∀ i, (s i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.mpr (hspos i).ne'
  have hsC2 : ∀ i, (μ (f i) : ℂ) = (s i : ℂ) * (s i : ℂ) := by
    intro i
    rw [← hssq i, Complex.ofReal_pow, pow_two]
  have hstar : ∀ i, star ((s i : ℂ)⁻¹) = (s i : ℂ)⁻¹ := by
    intro i
    rw [star_inv₀]
    exact congrArg (fun z : ℂ => z⁻¹) (Complex.conj_ofReal (s i))
  obtain ⟨v, hv⟩ : ∃ v : Fin k → EuclideanSpace ℂ β,
      ∀ i b, v i b = (s i : ℂ)⁻¹ * W (f i) b :=
    ⟨fun i => WithLp.toLp 2 (fun b => (s i : ℂ)⁻¹ * W (f i) b), fun _ _ => rfl⟩
  refine ⟨k, s, fun i => u (f i), v, hspos, ?_, hu.comp f hinj, ?_, ?_⟩
  · have h1 : ∑ i, s i ^ 2 = ∑ i, μ (f i) := Finset.sum_congr rfl fun i _ => hssq i
    exact h1.trans ((hsR μ hz).trans hS)
  · rw [orthonormal_iff_ite]
    intro i i'
    have h1 : ∑ b, star (v i b) * v i' b
        = ((s i : ℂ)⁻¹ * (s i' : ℂ)⁻¹) * ∑ b, star (W (f i) b) * W (f i') b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hv i b, hv i' b, star_mul', hstar i]
      ring
    rw [schmidt_inner_coord, h1, hG]
    by_cases h : i = i'
    · subst h
      rw [if_pos rfl, if_pos rfl, hsC2 i, mul_mul_mul_comm, inv_mul_cancel₀ (hsne i), one_mul]
    · rw [if_neg (fun h' => h (hinj h')), if_neg h, mul_zero]
  · intro a b
    have h1 : ψ (a, b) = ∑ j, u j a * W j b := hE a b
    have h2 : ∑ i, u (f i) a * W (f i) b = ∑ j, u j a * W j b :=
      hsC (fun j => u j a * W j b) fun j hj => by
        show u j a * W j b = 0
        rw [hW0 j hj b, mul_zero]
    have h3 : ∑ i, u (f i) a * W (f i) b = ∑ i, (s i : ℂ) * u (f i) a * v i b := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h4 : (s i : ℂ) * u (f i) a * ((s i : ℂ)⁻¹ * W (f i) b)
          = ((s i : ℂ) * (s i : ℂ)⁻¹) * (u (f i) a * W (f i) b) :=
        mul_mul_mul_comm _ _ _ _ |>.trans rfl
      rw [hv i b, h4, mul_inv_cancel₀ (hsne i), one_mul]
    exact h1.trans (h2.symm.trans h3)

end StrongExchangeTJ

end
