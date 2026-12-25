-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup

/-! # Core Definitions for the Strong-Exchange `t-J` Model on `(ℤ/Lℤ)^d`

All definitions used by the compared statements live in this single file and appear verbatim in
`RegistryChallenge.lean`.
-/

@[expose] public section

noncomputable section

namespace StrongExchangeTJ

open scoped BigOperators InnerProductSpace

/-! ## Torus lattice, bonds, boundary, and clusters -/

/-- Sites of the `d`-dimensional periodic cubic lattice `Λ = (ℤ/Lℤ)^d`. -/
abbrev Site (d L : ℕ) : Type := Fin d → ZMod L

/-- Nearest-neighbor graph on `Λ = (ℤ/Lℤ)^d`. -/
def torusGraph (d L : ℕ) : SimpleGraph (Site d L) where
  Adj x y := x ≠ y ∧ ∃ j : Fin d, y = x + Pi.single j 1 ∨ x = y + Pi.single j 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hj => hj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance torusGraphDecidableAdj (d L : ℕ) : DecidableRel (torusGraph d L).Adj :=
  fun x y =>
    inferInstanceAs
      (Decidable (x ≠ y ∧ ∃ j : Fin d, y = x + Pi.single j 1 ∨ x = y + Pi.single j 1))

/-- Number `b(S)` of nearest-neighbor bonds with exactly one endpoint in `S`. -/
def bondBoundary (d L : ℕ) [NeZero L] (S : Finset (Site d L)) : ℕ :=
  ((S ×ˢ Sᶜ).filter fun p => (torusGraph d L).Adj p.1 p.2).card

/-- Minimum boundary `b_min(n)` over all `n`-element subsets `S ⊆ Λ`. -/
def bMin (d L n : ℕ) [NeZero L] : ℕ :=
  sInf {k : ℕ | ∃ S : Finset (Site d L), S.card = n ∧ k = bondBoundary d L S}

/-- Size of a connected component `c` of the induced subgraph of `torusGraph d L` on `U`. -/
def compSize (d L : ℕ) [NeZero L] (U : Finset (Site d L))
    (c : ((torusGraph d L).induce (U : Set (Site d L))).ConnectedComponent) : ℕ :=
  letI := Classical.decEq ((torusGraph d L).induce (U : Set (Site d L))).ConnectedComponent
  (Finset.univ.filter fun x : U =>
    ((torusGraph d L).induce (U : Set (Site d L))).connectedComponentMk x = c).card

/-- Number of connected components (clusters) of `U ⊆ Λ`. -/
def numClusters (d L : ℕ) [NeZero L] (U : Finset (Site d L)) : ℕ :=
  Fintype.card ((torusGraph d L).induce (U : Set (Site d L))).ConnectedComponent

/-- Number of sites of `U` lying in clusters of size strictly less than `η * m`. -/
def smallClusterSites (d L : ℕ) [NeZero L] (U : Finset (Site d L)) (η : ℝ) (m : ℕ) : ℕ :=
  ∑ c : ((torusGraph d L).induce (U : Set (Site d L))).ConnectedComponent,
    if (compSize d L U c : ℝ) < η * (m : ℝ) then compSize d L U c else 0

/-- Cluster sizes of `U` sorted in nonincreasing order. -/
def clusterSizes (d L : ℕ) [NeZero L] (U : Finset (Site d L)) : List ℕ :=
  Multiset.sort
    ((Finset.univ :
      Finset ((torusGraph d L).induce (U : Set (Site d L))).ConnectedComponent).val.map
      (compSize d L U))
    (· ≥ ·)

/-- Number of sites of `U` outside the `n` largest clusters. -/
def outsideNLargest (d L : ℕ) [NeZero L] (U : Finset (Site d L)) (n : ℕ) : ℕ :=
  ((clusterSizes d L U).drop n).sum

/-! ## Fermionic Fock space, no-double-occupancy subspace, and `t-J` Hamiltonian -/

/-- Fermionic Fock space over orbitals `ι` in the occupation-number basis. -/
abbrev Fock (ι : Type*) [Fintype ι] : Type _ := EuclideanSpace ℂ (Finset ι)

/-- Canonical site-grouped orbital index placing `(x, 0)` and `(x, 1)` consecutively. -/
def orbIdx {V : Type*} [Fintype V] (p : V × Fin 2) : ℕ :=
  2 * (Fintype.equivFin V p.1 : ℕ) + (p.2 : ℕ)

/-- Jordan--Wigner pair sign `-1` if `orbIdx k < orbIdx i`, else `1`. -/
def orbSign {V : Type*} [Fintype V] (k i : V × Fin 2) : ℝ :=
  if orbIdx k < orbIdx i then -1 else 1

/-- Jordan--Wigner sign `(-1)^{|{k ∈ C : orbIdx k < orbIdx i}|}`. -/
def jwSign {V : Type*} [Fintype V] (i : V × Fin 2) (C : Finset (V × Fin 2)) : ℝ :=
  ∏ k ∈ C, orbSign k i

/-- Fermionic annihilation operator `c_i`. -/
def annihilate {V : Type*} [Fintype V] [DecidableEq V] (i : V × Fin 2) :
    Module.End ℂ (Fock (V × Fin 2)) where
  toFun ψ := WithLp.toLp 2 fun C =>
    if i ∈ C then 0 else (jwSign i C : ℂ) * ψ (insert i C)
  map_add' ψ χ :=
    PiLp.ext fun C => by
      dsimp only [PiLp.toLp_apply, PiLp.add_apply]
      split_ifs
      · exact (add_zero 0).symm
      · exact mul_add _ _ _
  map_smul' z ψ :=
    PiLp.ext fun C => by
      dsimp only [PiLp.toLp_apply, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
      split_ifs
      · exact (mul_zero z).symm
      · exact mul_left_comm _ z _

/-- Fermionic creation operator `c_i†` (the Hilbert-space adjoint of `annihilate i`). -/
def create {V : Type*} [Fintype V] [DecidableEq V] (i : V × Fin 2) :
    Module.End ℂ (Fock (V × Fin 2)) where
  toFun ψ := WithLp.toLp 2 fun C =>
    if i ∈ C then (jwSign i (C.erase i) : ℂ) * ψ (C.erase i) else 0
  map_add' ψ χ :=
    PiLp.ext fun C => by
      dsimp only [PiLp.toLp_apply, PiLp.add_apply]
      split_ifs
      · exact mul_add _ _ _
      · exact (add_zero 0).symm
  map_smul' z ψ :=
    PiLp.ext fun C => by
      dsimp only [PiLp.toLp_apply, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
      split_ifs
      · exact mul_left_comm _ z _
      · exact (mul_zero z).symm

/-- Site occupation number `n_x = ∑_σ c†_{xσ} c_{xσ}`. -/
def siteNumber {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ σ : Fin 2, create (x, σ) * annihilate (x, σ)

/-- The three Pauli matrices `σ^1, σ^2, σ^3`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- Local spin component `S_x^a = ∑_{σ,τ} c†_{xσ} (σ^a_{στ} / 2) c_{xτ}`. -/
def spinOp {V : Type*} [Fintype V] [DecidableEq V] (a : Fin 3) (x : V) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ σ : Fin 2, ∑ τ : Fin 2, (pauli a σ τ / 2) • (create (x, σ) * annihilate (x, τ))

/-- Singlet operator `P_{xy} = (1/4) n_x n_y - S_x · S_y` (eq. (1.1)). -/
def singletOp {V : Type*} [Fintype V] [DecidableEq V] (x y : V) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  (1 / 4 : ℂ) • (siteNumber x * siteNumber y) - ∑ a : Fin 3, spinOp a x * spinOp a y

/-- No-double-occupancy condition on a Fock configuration `C`. -/
def NoDouble {V : Type*} (C : Finset (V × Fin 2)) : Prop :=
  ∀ x : V, ¬((x, 0) ∈ C ∧ (x, 1) ∈ C)

instance decidableNoDouble {V : Type*} [Fintype V] [DecidableEq V] :
    DecidablePred (NoDouble (V := V)) :=
  fun C => inferInstanceAs (Decidable (∀ x : V, ¬((x, 0) ∈ C ∧ (x, 1) ∈ C)))

/-- Set of occupied lattice sites of a Fock configuration `C`. -/
def occSites {V : Type*} [DecidableEq V] (C : Finset (V × Fin 2)) : Finset V :=
  C.image Prod.fst

/-- Subspace of states with no doubly occupied sites. -/
def projectedSpace (V : Type*) [Fintype V] [DecidableEq V] :
    Submodule ℂ (Fock (V × Fin 2)) where
  carrier := {ψ | ∀ C : Finset (V × Fin 2), ¬NoDouble C → ψ C = 0}
  add_mem' {_ _} hψ hχ C hC := (congrArg₂ (· + ·) (hψ C hC) (hχ C hC)).trans (add_zero 0)
  zero_mem' _ _ := rfl
  smul_mem' z {_} hψ C hC := (congrArg (z * ·) (hψ C hC)).trans (mul_zero z)

/-- Orthogonal projection `Π` onto `projectedSpace V`. -/
def projectionOp (V : Type*) [Fintype V] [DecidableEq V] :
    Module.End ℂ (Fock (V × Fin 2)) where
  toFun ψ := WithLp.toLp 2 fun C => if NoDouble C then ψ C else 0
  map_add' ψ χ :=
    PiLp.ext fun C => by
      dsimp only [PiLp.toLp_apply, PiLp.add_apply]
      split_ifs
      · rfl
      · exact (add_zero 0).symm
  map_smul' z ψ :=
    PiLp.ext fun C => by
      dsimp only [PiLp.toLp_apply, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
      split_ifs
      · rfl
      · exact (mul_zero z).symm

/-- Subspace of states with exactly `n` electrons. -/
def electronSector (V : Type*) [Fintype V] [DecidableEq V] (n : ℕ) :
    Submodule ℂ (Fock (V × Fin 2)) where
  carrier := {ψ | ∀ C : Finset (V × Fin 2), C.card ≠ n → ψ C = 0}
  add_mem' {_ _} hψ hχ C hC := (congrArg₂ (· + ·) (hψ C hC) (hχ C hC)).trans (add_zero 0)
  zero_mem' _ _ := rfl
  smul_mem' z {_} hψ C hC := (congrArg (z * ·) (hψ C hC)).trans (mul_zero z)

/-- `N_e`-electron sector without doubly occupied sites on `(ℤ/Lℤ)^d`. -/
def tjSector (d L N_e : ℕ) [NeZero L] : Submodule ℂ (Fock (Site d L × Fin 2)) :=
  projectedSpace (Site d L) ⊓ electronSector (Site d L) N_e

/-- Fixed-occupied-site subspace `ℋ_S ⊆ projectedSpace` with occupied site set `S`. -/
def fixedSiteSector (d L : ℕ) [NeZero L] (S : Finset (Site d L)) :
    Submodule ℂ (Fock (Site d L × Fin 2)) where
  carrier := {ψ | ∀ C : Finset (Site d L × Fin 2), ¬(NoDouble C ∧ occSites C = S) → ψ C = 0}
  add_mem' {_ _} hψ hχ C hC := (congrArg₂ (· + ·) (hψ C hC) (hχ C hC)).trans (add_zero 0)
  zero_mem' _ _ := rfl
  smul_mem' z {_} hψ C hC := (congrArg (z * ·) (hψ C hC)).trans (mul_zero z)

/-- Nearest-neighbor hopping sum `∑_{⟨x,y⟩,σ} (c†_{xσ} c_{yσ} + c†_{yσ} c_{xσ})` written over
ordered adjacent pairs. -/
def hoppingOp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ x : V, ∑ y : V, if G.Adj x y then
    ∑ σ : Fin 2, create (x, σ) * annihilate (y, σ) else 0

/-- Exchange sum `∑_{⟨x,y⟩} P_{xy}` over undirected nearest-neighbor bonds of `(ℤ/Lℤ)^d`. -/
def exchangeOp (d L : ℕ) [NeZero L] : Module.End ℂ (Fock (Site d L × Fin 2)) :=
  (1 / 2 : ℂ) • ∑ x : Site d L, ∑ y : Site d L,
    if (torusGraph d L).Adj x y then singletOp x y else 0

/-- Projected `t-J` Hamiltonian `H` on `(ℤ/Lℤ)^d` (eq. (1.1)). -/
def tJHam (d L : ℕ) [NeZero L] (t J : ℝ) : Module.End ℂ (Fock (Site d L × Fin 2)) :=
  -(t : ℂ) • (projectionOp (Site d L) * hoppingOp (torusGraph d L) * projectionOp (Site d L)) -
    (J : ℂ) • exchangeOp d L

/-! ## Diagonal observables, ground energies, and ground states -/

/-- Operator diagonal in the Fock occupation basis with real eigenvalue `f C`. -/
def diagOp {V : Type*} [Fintype V] [DecidableEq V] (f : Finset (V × Fin 2) → ℝ) :
    Module.End ℂ (Fock (V × Fin 2)) where
  toFun ψ := WithLp.toLp 2 fun C => (f C : ℂ) * ψ C
  map_add' ψ χ := PiLp.ext fun C => mul_add (f C : ℂ) (ψ C) (χ C)
  map_smul' z ψ := PiLp.ext fun C => mul_left_comm (f C : ℂ) z (ψ C)

/-- Boundary operator `B` with value `b(S)` on states with occupied site set `S`. -/
def boundaryOp (d L : ℕ) [NeZero L] : Module.End ℂ (Fock (Site d L × Fin 2)) :=
  diagOp fun C => (bondBoundary d L (occSites C) : ℝ)

/-- Diagonal operator counting connected components (clusters) of holes `Λ \ S`. -/
def holeClusterCountOp (d L : ℕ) [NeZero L] : Module.End ℂ (Fock (Site d L × Fin 2)) :=
  diagOp fun C => (numClusters d L (occSites C)ᶜ : ℝ)

/-- Diagonal operator counting connected components (clusters) of electrons `S`. -/
def elecClusterCountOp (d L : ℕ) [NeZero L] : Module.End ℂ (Fock (Site d L × Fin 2)) :=
  diagOp fun C => (numClusters d L (occSites C) : ℝ)

/-- Diagonal operator counting holes in clusters of size `< η * h`. -/
def smallHoleClusterOp (d L : ℕ) [NeZero L] (η : ℝ) (h : ℕ) :
    Module.End ℂ (Fock (Site d L × Fin 2)) :=
  diagOp fun C => (smallClusterSites d L (occSites C)ᶜ η h : ℝ)

/-- Diagonal operator counting electrons in clusters of size `< η * N_e`. -/
def smallElecClusterOp (d L : ℕ) [NeZero L] (η : ℝ) (N_e : ℕ) :
    Module.End ℂ (Fock (Site d L × Fin 2)) :=
  diagOp fun C => (smallClusterSites d L (occSites C) η N_e : ℝ)

/-- Diagonal operator counting holes outside the `n` largest hole clusters. -/
def outsideNLargestHolesOp (d L : ℕ) [NeZero L] (n : ℕ) :
    Module.End ℂ (Fock (Site d L × Fin 2)) :=
  diagOp fun C => (outsideNLargest d L (occSites C)ᶜ n : ℝ)

/-- Diagonal operator counting electrons outside the `n` largest electron clusters. -/
def outsideNLargestElecsOp (d L : ℕ) [NeZero L] (n : ℕ) :
    Module.End ℂ (Fock (Site d L × Fin 2)) :=
  diagOp fun C => (outsideNLargest d L (occSites C) n : ℝ)

/-- Ground energy of `A` on subspace `K`: infimum of `Re ⟨ψ, A ψ⟩` over unit vectors `ψ ∈ K`. -/
def groundEnergy {ι : Type*} [Fintype ι] (A : Module.End ℂ (Fock ι))
    (K : Submodule ℂ (Fock ι)) : ℝ :=
  sInf {r : ℝ | ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, A ψ⟫_ℂ).re}

/-- Lowest energy `E(N_e)` of the `t-J` Hamiltonian with `N_e` electrons. -/
def tjEnergy (d L : ℕ) [NeZero L] (t J : ℝ) (N_e : ℕ) : ℝ :=
  groundEnergy (tJHam d L t J) (tjSector d L N_e)

/-- Largest eigenvalue `A(S)` of `∑_{⟨x,y⟩ ⊂ S} P_{xy}` on `ℋ_S`. -/
def exchangeMax (d L : ℕ) [NeZero L] (S : Finset (Site d L)) : ℝ :=
  -groundEnergy (-exchangeOp d L) (fixedSiteSector d L S)

/-- Finite-volume Heisenberg exchange energy per site `a_L = A(Λ) / N = -E(N) / (J N)`. -/
def aL (d L : ℕ) [NeZero L] : ℝ :=
  exchangeMax d L Finset.univ / ((L ^ d : ℕ) : ℝ)

/-- Finite-volume stiffness parameter `λ_L = (1 / (2 d)) (a_L - d / 2)`. -/
def lambdaL (d L : ℕ) [NeZero L] : ℝ :=
  (1 / (2 * (d : ℝ))) * (aL d L - (d : ℝ) / 2)

/-- Thermodynamic limit `a = lim_{L→∞} a_L` along positive multiples of `4`. -/
def exchangeDensity (d : ℕ) : ℝ :=
  Filter.limsup (fun m : ℕ => aL d (4 * (m + 1))) Filter.atTop

/-- Thermodynamic stiffness `λ = (1 / (2 d)) (a - d / 2)`. -/
def lambdaLim (d : ℕ) : ℝ :=
  (1 / (2 * (d : ℝ))) * (exchangeDensity d - (d : ℝ) / 2)

/-- Ratio `γ_L = (a_L / (2 d)) * (J / (λ_L J - |t|))` from Corollary 1.2. -/
def gammaL (d L : ℕ) [NeZero L] (t J : ℝ) : ℝ :=
  (aL d L / (2 * (d : ℝ))) * (J / (lambdaL d L * J - |t|))

/-- Expectation `Re Tr(A ρ)` of an operator `A` in a density operator `ρ`. -/
def stateExpect {ι : Type*} [Fintype ι] (A ρ : Module.End ℂ (Fock ι)) : ℝ :=
  (LinearMap.trace ℂ (Fock ι) (A * ρ)).re

/-- A ground state (pure or mixed) of `A` on subspace `K`: positive operator `ρ` of trace `1`
with range in `K` achieving expectation `groundEnergy A K`. -/
def IsGroundState {ι : Type*} [Fintype ι] (A : Module.End ℂ (Fock ι))
    (K : Submodule ℂ (Fock ι)) (ρ : Module.End ℂ (Fock ι)) : Prop :=
  ρ.IsPositive ∧ LinearMap.trace ℂ (Fock ι) ρ = 1 ∧ LinearMap.range ρ ≤ K ∧
    stateExpect A ρ = groundEnergy A K

/-! ## Compared Statements (6 core main results) -/

/-- Theorem 1.1: For `d ≥ 1`, `0 < L` with `4 ∣ L`, `t ∈ ℝ`, `J > 0`, and `N_e ≤ L^d`:
(1.2) `H ≥ -a_L J N_e + (λ_L J - |t|) B` on the `N_e`-electron no-double-occupancy sector;
(1.3) `a_L ≥ d / 2 + 1 / (8 (2 d - 1))` and `λ_L ≥ 1 / (16 d (2 d - 1))`. -/
theorem theorem_1_1 (d L : ℕ) [NeZero L] (hd : 1 ≤ d) (hL : 4 ∣ L)
    (t J : ℝ) (hJ : 0 < J) (N_e : ℕ) (hNe : N_e ≤ L ^ d) :
    (∀ ψ : Fock (Site d L × Fin 2), ψ ∈ tjSector d L N_e →
      (-aL d L * J * (N_e : ℝ)) * ‖ψ‖ ^ 2 +
          (lambdaL d L * J - |t|) * (⟪ψ, boundaryOp d L ψ⟫_ℂ).re ≤
        (⟪ψ, tJHam d L t J ψ⟫_ℂ).re) ∧
    (d : ℝ) / 2 + 1 / (8 * (2 * (d : ℝ) - 1)) ≤ aL d L ∧
    1 / (16 * (d : ℝ) * (2 * (d : ℝ) - 1)) ≤ lambdaL d L := by
  sorry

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
  sorry

/-- Corollary 1.2 (thermodynamic limit): For `d ≥ 1`, `t ∈ ℝ`, `J > 0`, `|t| < λ J`,
`0 ≤ δ ≤ 1`, and any sequence of positive multiples of `4` with `L_k → ∞` and
`N_e(k) / L_k^d → 1 - δ`, the ground energy per site `E(N_e(k)) / L_k^d` converges to
`-a J (1 - δ)`. -/
theorem corollary_1_2_thermodynamic_limit (d : ℕ) (hd : 1 ≤ d) (t J : ℝ) (hJ : 0 < J)
    (hstrong : |t| < lambdaLim d * J) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (L : ℕ → ℕ) [∀ k, NeZero (L k)] (hL4 : ∀ k, 4 ∣ L k)
    (N_e : ℕ → ℕ) (hNe : ∀ k, N_e k ≤ (L k) ^ d)
    (hLtop : Filter.Tendsto L Filter.atTop Filter.atTop)
    (hDens : Filter.Tendsto (fun k : ℕ => (N_e k : ℝ) / (((L k) ^ d : ℕ) : ℝ))
      Filter.atTop (nhds (1 - δ))) :
    Filter.Tendsto (fun k : ℕ => tjEnergy d (L k) t J (N_e k) / (((L k) ^ d : ℕ) : ℝ))
      Filter.atTop (nhds (-exchangeDensity d * J * (1 - δ))) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end StrongExchangeTJ

end
