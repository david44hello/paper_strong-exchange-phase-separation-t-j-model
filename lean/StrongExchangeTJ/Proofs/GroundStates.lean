-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import StrongExchangeTJ.Defs.All
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! # Ground States, Self-Adjointness, Spectral Trace Formula, and Monotonicity on Sectors -/

@[expose] public section

noncomputable section

namespace StrongExchangeTJ

open scoped BigOperators InnerProductSpace

section AdjointAndSymmetry

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `create i` is the Hilbert-space adjoint of `annihilate i`. -/
lemma inner_annihilate_eq_inner_create (i : V × Fin 2) (φ ψ : Fock (V × Fin 2)) :
    ⟪φ, annihilate i ψ⟫_ℂ = ⟪create i φ, ψ⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  change ∑ C : Finset (V × Fin 2),
      (if i ∈ C then (0 : ℂ) else (jwSign i C : ℂ) * ψ (insert i C)) * star (φ C) =
    ∑ D : Finset (V × Fin 2),
      ψ D * star (if i ∈ D then (jwSign i (D.erase i) : ℂ) * φ (D.erase i) else 0)
  have hL : ∑ C : Finset (V × Fin 2),
      (if i ∈ C then (0 : ℂ) else (jwSign i C : ℂ) * ψ (insert i C)) * star (φ C) =
      ∑ C ∈ Finset.univ.filter (fun C : Finset (V × Fin 2) => i ∉ C),
        (jwSign i C : ℂ) * ψ (insert i C) * star (φ C) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun C _ => ?_
    split_ifs <;> simp
  have hR : ∑ D : Finset (V × Fin 2),
      ψ D * star (if i ∈ D then (jwSign i (D.erase i) : ℂ) * φ (D.erase i) else 0) =
      ∑ D ∈ Finset.univ.filter (fun D : Finset (V × Fin 2) => i ∈ D),
        ψ D * ((jwSign i (D.erase i) : ℂ) * star (φ (D.erase i))) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun D _ => ?_
    split_ifs <;> simp [Complex.conj_ofReal]
  rw [hL, hR]
  refine Finset.sum_bij (fun C _ => insert i C) ?_ ?_ ?_ ?_
  · intro C hC
    simp [Finset.mem_insert]
  · intro C₁ hC₁ C₂ hC₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC₁ hC₂
    have := congrArg (fun S => S.erase i) hEq
    simpa [Finset.erase_insert hC₁, Finset.erase_insert hC₂] using this
  · intro D hD
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
    exact ⟨D.erase i, by simp, Finset.insert_erase hD⟩
  · intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
    rw [Finset.erase_insert hC]
    ring

lemma inner_create_eq_inner_annihilate (i : V × Fin 2) (φ ψ : Fock (V × Fin 2)) :
    ⟪φ, create i ψ⟫_ℂ = ⟪annihilate i φ, ψ⟫_ℂ := by
  have := congrArg star (inner_annihilate_eq_inner_create i ψ φ)
  simpa [inner_conj_symm] using this.symm

lemma diagOp_isSymmetric (f : Finset (V × Fin 2) → ℝ) :
    (diagOp f).IsSymmetric := by
  intro φ ψ
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun C _ => ?_
  change ψ C * star ((f C : ℂ) * φ C) = ((f C : ℂ) * ψ C) * star (φ C)
  simp [Complex.conj_ofReal]
  ring

lemma diagOp_inner_re (f : Finset (V × Fin 2) → ℝ) (ψ : Fock (V × Fin 2)) :
    (⟪ψ, diagOp f ψ⟫_ℂ).re = ∑ C : Finset (V × Fin 2), f C * ‖ψ C‖ ^ 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  change (((f C : ℂ) * ψ C) * star (ψ C)).re = f C * ‖ψ C‖ ^ 2
  rw [mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]

end AdjointAndSymmetry

section NonemptinessAndGroundEnergy

/-- Basis vector `e_C` of `Fock ι` supported at configuration `C`. -/
def fockBasisVec {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Finset ι) : Fock ι :=
  WithLp.toLp 2 (Pi.single C (1 : ℂ))

lemma norm_fockBasisVec {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Finset ι) :
    ‖fockBasisVec C‖ = 1 := by
  have hsq : ‖fockBasisVec C‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : Finset ι, ‖fockBasisVec C x‖ ^ 2 = if x = C then (1 : ℝ) else 0 := by
      intro x
      by_cases hx : x = C
      · subst hx; simp [fockBasisVec]
      · simp [fockBasisVec, hx]
    simp [hterm]
  nlinarith [norm_nonneg (fockBasisVec C)]

/-- Every `N_e`-electron sector (`N_e ≤ L^d`) contains a unit vector. -/
lemma tjSector_exists_unit (d L N_e : ℕ) [NeZero L] (hNe : N_e ≤ L ^ d) :
    ∃ ψ : Fock (Site d L × Fin 2), ψ ∈ tjSector d L N_e ∧ ‖ψ‖ = 1 := by
  have hcard : N_e ≤ (Finset.univ : Finset (Site d L)).card := by
    simpa [Site, ZMod.card] using hNe
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq hcard
  let C : Finset (Site d L × Fin 2) := S.image (fun x => (x, (0 : Fin 2)))
  refine ⟨fockBasisVec C, ⟨?_, ?_⟩, norm_fockBasisVec C⟩
  · intro D hD
    have hneq : D ≠ C := by
      rintro rfl
      apply hD
      intro x ⟨_, h1⟩
      simp only [C, Finset.mem_image] at h1
      obtain ⟨_, _, hEq⟩ := h1
      have : (0 : Fin 2) = 1 := congrArg Prod.snd hEq
      exact absurd this (by decide)
    simp [fockBasisVec, hneq]
  · intro D hD
    have hCcard : C.card = N_e := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), hScard]
    have hneq : D ≠ C := fun h => hD (h ▸ hCcard)
    simp [fockBasisVec, hneq]

/-- Every fixed-site sector `ℋ_S` contains a unit vector. -/
lemma fixedSiteSector_exists_unit (d L : ℕ) [NeZero L] (S : Finset (Site d L)) :
    ∃ ψ : Fock (Site d L × Fin 2), ψ ∈ fixedSiteSector d L S ∧ ‖ψ‖ = 1 := by
  let C : Finset (Site d L × Fin 2) := S.image (fun x => (x, (0 : Fin 2)))
  refine ⟨fockBasisVec C, ?_, norm_fockBasisVec C⟩
  intro D hD
  have hC : NoDouble C ∧ occSites C = S := by
    refine ⟨?_, ?_⟩
    · intro x ⟨_, h1⟩
      simp only [C, Finset.mem_image] at h1
      obtain ⟨_, _, hEq⟩ := h1
      have : (0 : Fin 2) = 1 := congrArg Prod.snd hEq
      exact absurd this (by decide)
    · ext x
      simp [occSites, C]
  have hneq : D ≠ C := fun h => hD (h ▸ hC)
  simp [fockBasisVec, hneq]

/-- On any finite-dimensional Fock subspace `K` containing a unit vector, `groundEnergy A K` is
attained by a unit vector `ψ₀ ∈ K`. -/
lemma groundEnergy_attained {ι : Type*} [Fintype ι]
    (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι))
    (hK : ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1) :
    ∃ ψ₀ : Fock ι, ψ₀ ∈ K ∧ ‖ψ₀‖ = 1 ∧ (⟪ψ₀, A ψ₀⟫_ℂ).re = groundEnergy A K := by
  let S : Set (Fock ι) := {ψ | ψ ∈ K ∧ ‖ψ‖ = 1}
  have hS_ne : S.Nonempty := hK
  have hS_closed : IsClosed S :=
    (Submodule.closed_of_finiteDimensional K).inter (isClosed_eq continuous_norm continuous_const)
  have hS_bdd : Bornology.IsBounded S :=
    (Metric.isBounded_closedBall (x := (0 : Fock ι)) (r := 1)).subset fun ψ hψ => by
      simp [Metric.mem_closedBall, dist_zero_right, hψ.2]
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hcont : Continuous fun ψ : Fock ι => (⟪ψ, A ψ⟫_ℂ).re :=
    Complex.continuous_re.comp (continuous_id.inner A.continuous_of_finiteDimensional)
  obtain ⟨ψ₀, hψ₀S, hmin⟩ := hS_compact.exists_isMinOn hS_ne hcont.continuousOn
  refine ⟨ψ₀, hψ₀S.1, hψ₀S.2, ?_⟩
  have hset : {r : ℝ | ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, A ψ⟫_ℂ).re} =
      (fun ψ : Fock ι => (⟪ψ, A ψ⟫_ℂ).re) '' S := by
    ext r; constructor
    · rintro ⟨ψ, h1, h2, rfl⟩; exact ⟨ψ, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨ψ, ⟨h1, h2⟩, rfl⟩; exact ⟨ψ, h1, h2, rfl⟩
  unfold groundEnergy
  rw [hset]
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨ψ₀, hψ₀S, rfl⟩, ?_⟩
  rintro _ ⟨ψ, hψS, rfl⟩
  exact hmin hψS

lemma groundEnergy_le_of_unit {ι : Type*} [Fintype ι]
    (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι))
    (ψ : Fock ι) (hψK : ψ ∈ K) (hψn : ‖ψ‖ = 1) :
    groundEnergy A K ≤ (⟪ψ, A ψ⟫_ℂ).re := by
  have hbdd : BddBelow {r : ℝ | ∃ φ : Fock ι, φ ∈ K ∧ ‖φ‖ = 1 ∧ r = (⟪φ, A φ⟫_ℂ).re} := by
    obtain ⟨ψ₀, _, _, hψ₀⟩ := groundEnergy_attained A K ⟨ψ, hψK, hψn⟩
    -- Actually prove bounded below directly via ‖A‖
    let f : Fock ι →L[ℂ] Fock ι := LinearMap.toContinuousLinearMap A
    refine ⟨-‖f‖, ?_⟩
    rintro r ⟨φ, _, hφn, rfl⟩
    have h1 : |(⟪φ, A φ⟫_ℂ).re| ≤ ‖⟪φ, A φ⟫_ℂ‖ := Complex.abs_re_le_norm _
    have h2 : ‖⟪φ, A φ⟫_ℂ‖ ≤ ‖φ‖ * ‖A φ‖ := norm_inner_le_norm _ _
    have h3 : ‖A φ‖ ≤ ‖f‖ * ‖φ‖ := f.le_opNorm φ
    rw [hφn, one_mul] at h2
    rw [hφn, mul_one] at h3
    linarith [neg_abs_le (⟪φ, A φ⟫_ℂ).re]
  exact csInf_le hbdd ⟨ψ, hψK, hψn, rfl⟩

lemma le_groundEnergy_of_forall {ι : Type*} [Fintype ι]
    (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι))
    (hK : ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1) (c : ℝ)
    (hc : ∀ ψ ∈ K, ‖ψ‖ = 1 → c ≤ (⟪ψ, A ψ⟫_ℂ).re) :
    c ≤ groundEnergy A K := by
  obtain ⟨ψ₀, h1, h2, h3⟩ := groundEnergy_attained A K hK
  rw [← h3]
  exact hc ψ₀ h1 h2

lemma groundEnergy_mul_norm_sq_le {ι : Type*} [Fintype ι]
    (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι))
    (ψ : Fock ι) (hψK : ψ ∈ K) :
    groundEnergy A K * ‖ψ‖ ^ 2 ≤ (⟪ψ, A ψ⟫_ℂ).re := by
  by_cases h0 : ψ = 0
  · subst h0; simp
  · have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr h0
    let u : Fock ι := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
    have huK : u ∈ K := K.smul_mem _ hψK
    have hun : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hle := groundEnergy_le_of_unit A K u huK hun
    have hinner : (⟪u, A u⟫_ℂ).re = (‖ψ‖ ^ 2)⁻¹ * (⟪ψ, A ψ⟫_ℂ).re := by
      simp only [u, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul]
      simp [inv_pow]
    rw [hinner] at hle
    have hsq : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos hpos
    have := mul_le_mul_of_nonneg_right hle hsq.le
    rw [mul_assoc, mul_comm (⟪ψ, A ψ⟫_ℂ).re, ← mul_assoc, inv_mul_cancel₀ hsq.ne', one_mul] at this
    exact this

end NonemptinessAndGroundEnergy

section DensityStates

/-- Rank-one orthogonal projection `|ψ₀⟩⟨ψ₀|` onto a unit vector `ψ₀`. -/
def pureDensity {ι : Type*} [Fintype ι] (ψ₀ : Fock ι) : Module.End ℂ (Fock ι) where
  toFun φ := ⟪ψ₀, φ⟫_ℂ • ψ₀
  map_add' φ χ := by rw [inner_add_right, add_smul]
  map_smul' z φ := by simp [inner_smul_right, smul_smul]

/-- Trace of `M : Module.End ℂ (Fock ι)` computed in an orthonormal basis `b`. -/
lemma trace_eq_sum_orthonormalBasis {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis κ ℂ (Fock ι)) (M : Module.End ℂ (Fock ι)) :
    LinearMap.trace ℂ (Fock ι) M = ∑ k : κ, ⟪b k, M (b k)⟫_ℂ := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis M]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply, b.coe_toBasis]

lemma pureDensity_trace_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ₀ : Fock ι) (M : Module.End ℂ (Fock ι)) :
    LinearMap.trace ℂ (Fock ι) (M * pureDensity ψ₀) = ⟪ψ₀, M ψ₀⟫_ℂ := by
  let b : OrthonormalBasis (Finset ι) ℂ (Fock ι) := EuclideanSpace.basisFun (Finset ι) ℂ
  rw [trace_eq_sum_orthonormalBasis b]
  have hterm : ∀ C : Finset ι, ⟪b C, (M * pureDensity ψ₀) (b C)⟫_ℂ =
      ⟪ψ₀, b C⟫_ℂ * ⟪b C, M ψ₀⟫_ℂ := by
    intro C
    simp [Module.End.mul_apply, pureDensity, inner_smul_right]
  simp_rw [hterm]
  exact b.sum_inner_mul_inner ψ₀ (M ψ₀)

lemma pureDensity_isGroundState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι))
    (ψ₀ : Fock ι) (hψ₀K : ψ₀ ∈ K) (hψ₀n : ‖ψ₀‖ = 1)
    (hmin : (⟪ψ₀, A ψ₀⟫_ℂ).re = groundEnergy A K) :
    IsGroundState A K (pureDensity ψ₀) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro φ χ
      simp only [pureDensity, LinearMap.coe_mk, AddHom.coe_mk, inner_smul_left, inner_smul_right]
      rw [inner_conj_symm φ ψ₀, mul_comm]
    · intro φ
      simp only [pureDensity, LinearMap.coe_mk, AddHom.coe_mk, inner_smul_left]
      have h : ⟪ψ₀, φ⟫_ℂ * (starRingEnd ℂ) ⟪ψ₀, φ⟫_ℂ = ((‖⟪ψ₀, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [mul_comm, h]
      rw [RCLike.re_eq_complex_re, Complex.ofReal_re]
      exact sq_nonneg _
  · have htr := pureDensity_trace_mul ψ₀ 1
    rw [one_mul, Module.End.one_apply, inner_self_eq_norm_sq_to_K, hψ₀n] at htr
    simpa using htr
  · rintro _ ⟨φ, rfl⟩
    exact K.smul_mem _ hψ₀K
  · unfold stateExpect
    rw [pureDensity_trace_mul, hmin]

/-- Spectral expectation formula for any positive operator `ρ` with `range ρ ≤ K`. -/
lemma stateExpect_mono_on_sector {ι : Type*} [Fintype ι]
    (K : Submodule ℂ (Fock ι)) (ρ : Module.End ℂ (Fock ι))
    (hpos : ρ.IsPositive) (hrange : LinearMap.range ρ ≤ K)
    (A B : Module.End ℂ (Fock ι))
    (hle : ∀ ψ ∈ K, (⟪ψ, A ψ⟫_ℂ).re ≤ (⟪ψ, B ψ⟫_ℂ).re) :
    stateExpect A ρ ≤ stateExpect B ρ := by
  have hsym : ρ.IsSymmetric := hpos.1
  let n := Module.finrank ℂ (Fock ι)
  let b := hsym.eigenvectorBasis (n := n) rfl
  let lam := hsym.eigenvalues (n := n) rfl
  have heig : ∀ k : Fin n, ρ (b k) = (lam k : ℂ) • b k := fun k => by
    simp [b, lam]
  have hlam_nn : ∀ k : Fin n, 0 ≤ lam k := fun k => by
    have h1 := hpos.2 (b k)
    rw [heig k, inner_smul_left, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k] at h1
    simpa [Complex.conj_ofReal] using h1
  have htrace : ∀ M : Module.End ℂ (Fock ι),
      stateExpect M ρ = ∑ k : Fin n, lam k * (⟪b k, M (b k)⟫_ℂ).re := by
    intro M
    unfold stateExpect
    rw [trace_eq_sum_orthonormalBasis b, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Module.End.mul_apply, heig k, map_smul, inner_smul_right, Complex.re_ofReal_mul]
  rw [htrace A, htrace B]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases h0 : lam k = 0
  · simp [h0]
  · have hposk : 0 < lam k := lt_of_le_of_ne (hlam_nn k) (Ne.symm h0)
    have hmem : b k ∈ K := by
      have h1 : (lam k : ℂ) • b k ∈ LinearMap.range ρ := ⟨b k, heig k⟩
      have h2 : (lam k : ℂ) • b k ∈ K := hrange h1
      have h3 : ((lam k : ℂ)⁻¹) • ((lam k : ℂ) • b k) ∈ K := K.smul_mem _ h2
      rwa [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hposk.ne'), one_smul] at h3
    exact mul_le_mul_of_nonneg_left (hle (b k) hmem) hposk.le

lemma stateExpect_add {ι : Type*} [Fintype ι] (A B ρ : Module.End ℂ (Fock ι)) :
    stateExpect (A + B) ρ = stateExpect A ρ + stateExpect B ρ := by
  unfold stateExpect
  rw [add_mul, map_add, Complex.add_re]

lemma stateExpect_smul_real {ι : Type*} [Fintype ι] (c : ℝ) (A ρ : Module.End ℂ (Fock ι)) :
    stateExpect ((c : ℂ) • A) ρ = c * stateExpect A ρ := by
  unfold stateExpect
  rw [smul_mul_assoc, map_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma stateExpect_one_of_trace_one {ι : Type*} [Fintype ι] (ρ : Module.End ℂ (Fock ι))
    (htr : LinearMap.trace ℂ (Fock ι) ρ = 1) :
    stateExpect 1 ρ = 1 := by
  unfold stateExpect
  rw [one_mul, htr, Complex.one_re]

/-- Proof of `ground_state_exists` for any `N_e ≤ L^d`. -/
theorem ground_state_exists_proof (d L : ℕ) [NeZero L] (_hd : 1 ≤ d) (_hL : 4 ∣ L)
    (t J : ℝ) (N_e : ℕ) (hNe : N_e ≤ L ^ d) :
    ∃ ρ : Module.End ℂ (Fock (Site d L × Fin 2)),
      IsGroundState (tJHam d L t J) (tjSector d L N_e) ρ := by
  obtain ⟨ψ₀, h1, h2, h3⟩ :=
    groundEnergy_attained (tJHam d L t J) (tjSector d L N_e) (tjSector_exists_unit d L N_e hNe)
  exact ⟨pureDensity ψ₀, pureDensity_isGroundState _ _ ψ₀ h1 h2 h3⟩

end DensityStates

end StrongExchangeTJ

end
