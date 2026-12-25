# Guide to the `StrongExchangeTJ` Lean 4 Formalization

Theorem numbers match version 1 of the paper (*Strong Exchange Separates Electrons and Holes in the $t$-$J$ Model into Two Phases at Every Density*).

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## File map

- `StrongExchangeTJ/Defs/All.lean`: All definitions used by the compared statements — the torus `(ℤ/Lℤ)^d` (`Site`, `torusGraph`, `N = L^d`), undirected bond boundary `bondBoundary` (`b(S) = |{(x,y) ∈ S × (Λ \ S) : x ~ y}|`) and `bMin`, connected-component cluster observables in the periodic torus graph (`compSize`, `numClusters`, `smallClusterSites`, `clusterSizes`, `outsideNLargest`), fermionic Fock space with site-grouped Jordan–Wigner signs (`annihilate`, `create`, `siteNumber`, `pauli`, spin-1/2 `spinOp` `S_x^a = (1/2) c† σ^a c`, singlet projection `singletOp` `P_{xy} = (1/4) n_x n_y - S_x · S_y`), no-double-occupancy subspace `projectedSpace`, sectors `tjSector` and `fixedSiteSector`, `tJHam` (`H = -t Π ∑_{⟨x,y⟩,σ} (c†_{xσ} c_{yσ} + c†_{yσ} c_{xσ}) Π - J ∑_{⟨x,y⟩} P_{xy}` over undirected bonds), off-diagonal (`x ≠ y`) finite-range `generalTJHam`, diagonal boundary operator `boundaryOp`, ground energies `groundEnergy`, `tjEnergy`, `exchangeMax` (`A(S)`), `aL` (`A(Λ)/N`), `lambdaL` (`(a_L - d/2)/(2d)`), `exchangeDensity` (`a = lim_{m→∞} a_{4(m+1)}`), `lambdaLim` (`(a - d/2)/(2d)`), `gammaL` (`(a_L/(2d))(J/(λ_L J - |t|))`), trace-1 positive density-operator ground states `IsGroundState` (covering pure and mixed states), reflections `halfTorus`, `reflectSite`, `glueHalves` (`(S_-, S_+) = S_- ∪ ϑ(S_+)`), and the `N/2` two-site blocks `blockHeads`, `blockContent`, `blockPattern`. The exact same definition text stands at the top of `RegistryChallenge.lean`.
- `StrongExchangeTJ/Paper/Statements.lean`: Proofs of the 6 compared core theorems matching `RegistryChallenge.lean` together with 6 additional library-proved results (Section 1 exchange density limit and finite-range extension, Lemmas 2.1–2.3, and finite-volume ground-state existence).
- `StrongExchangeTJ/Proofs/GroundStates.lean`: Creation/annihilation adjoint relation, self-adjointness of diagonal observables, nonemptiness of `tjSector` and `fixedSiteSector`, compactness attainment of `groundEnergy`, spectral trace formula and monotonicity for positive trace-1 density operators `ρ`, and `ground_state_exists`.
- `StrongExchangeTJ/Proofs/SpinDefs.lean`: Pure spin-space `SpinVec S = (ℂ²)^⊗S`, `spinExchangeOp`, and `spinExchangeMax`.
- `StrongExchangeTJ/Proofs/SpinBridge.lean`: Unitary equivalence `spinToFock` between `SpinVec S` and `fixedSiteSector d L S` (exploiting site-grouped orbital indexing so same-site spin operators carry no Jordan–Wigner signs), sector decomposition of `exchangeOp` and `boundaryOp`, nearest-neighbor and finite-range hopping bounds, `aL = -E(N)/(JN)`, and `aL ≤ d`.
- `StrongExchangeTJ/Proofs/Schmidt.lean`: Direct proof of finite-dimensional bipartite Schmidt decomposition from Mathlib's Hermitian spectral theorem on `M * Mᴴ`.
- `StrongExchangeTJ/Proofs/ReflectionPositivity.lean`: Proof of Lemma 2.1 (`spin_reflection_positivity`) via sign-flipped mirror states and Schmidt decomposition.
- `StrongExchangeTJ/Proofs/Chessboard.lean`: Proof of the abstract two-site block chessboard inequality (Lemma 2.2), block counting identities, 2d-tiling boundary identity, and `(2d - 1)`-regularity of single-site period-4 patterns.
- `StrongExchangeTJ/Proofs/AndersonAndDimer.lean`: Elementary sum-of-squares spin-swap proof of Anderson's bound and algebraic dimer product trial state yielding (1.3).
- `StrongExchangeTJ/Proofs/ThermodynamicAndTrial.lean`: Averaging of scalar bond expectations over translated and cyclically coordinate-shifted copies of a fixed unit trial vector together with arbitrarily near-optimal trial vectors yielding (2.1) without Lieb–Mattis, and open-box tiling convergence `a_L → a`.
- `StrongExchangeTJ/Proofs/Isoperimetry.lean`: Self-contained slice-induction proof of the discrete torus edge-isoperimetric inequality `b(S) ≥ c_d |S|^{1-1/d}` for all `d ≥ 1` (`0 < |S| ≤ L^d / 2`), lexicographic box upper bound `b_min(n) ≤ C_d n^{1-1/d}`, `d = 1` cluster count and `b_min(n) = 2` for `1 ≤ n ≤ L - 1`, deterministic cluster-size and outside-`n`-largest bounds, and finite-range boundary pair counting.
- `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json`, `PrintAxioms.lean`: Comparator interface and axiom check.

## Alternate arguments eliminating external assumptions

1. **Anderson's bound (Lemma 2.3):** Proved directly by a sum-of-squares argument using spin swaps (`three_spin`, `pair_bound`, `star_bound`) without representation theory.
2. **Symmetric ground-state trial inequality (Corollary 1.2, eq. (2.1)):** Instead of invoking Lieb–Mattis uniqueness of the Heisenberg ground state, for any fixed unit trial vector on `Λ` Lean averages the scalar bond expectations of its separately translated and cyclically coordinate-shifted copies over `Site d L × Fin d` (giving a common average equal to its full exchange expectation divided by `d L^d`), and then uses arbitrarily near-optimal trial vectors to obtain the exact finite-volume bound (2.1).
3. **Discrete torus edge-isoperimetric inequality (Corollary 1.3 (ii)):** Instead of invoking Bollobás–Leader or Diskin–Samotij, `b(S) ≥ c_d |S|^{1-1/d}` for `0 < |S| ≤ L^d / 2` is proved directly for all `d ≥ 1` by slice induction on `d`.

## Verification

- **Lean 4 (`v4.35.0`):** `lake build` compiles the entire library from scratch with zero `sorry` and zero custom axioms (`PrintAxioms.lean`).
- **`lake comparator` (standard and `--paranoid`):** verifies that `RegistrySolution` proves every declaration stated in `RegistryChallenge` using only `[propext, Classical.choice, Quot.sound]`.
- **`nanoda` (`0.4.32`):** independent external kernel replay of the exported proof environment.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see `LICENSE`.
