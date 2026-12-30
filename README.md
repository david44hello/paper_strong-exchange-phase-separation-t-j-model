# Strong Exchange Completely Separates Electrons from Holes in the t-J Model in Every Dimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/MZVVV.PCZDB  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25811119  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25589225  
**Hexagon Math:** https://hexagonmath.org/2612.08074

## Abstract

We prove that strong exchange completely separates electrons from holes in the ground states of the t-J model on the cubic lattice, in every dimension d ≥ 1 and at every density. The result is two phases, the antiferromagnet without holes and the empty lattice. If the exchange J and the hopping amplitude t satisfy J > 16d(2d-1)|t|, then in the thermodynamic limit the ground state energy per site at hole density 0 < δ < 1 is exactly (1-δ) times its value without holes. For these J and t, in every ground state the expected number of bonds between electrons and holes is at most a constant times its smallest possible value, and the expected fraction of the holes outside of the n largest clusters is at most a constant times n^(-1/d), on every torus whose side is a multiple of 4, with constants that depend only on d and J/|t|. The proof uses reflection positivity for fixed positions of the holes. The strongly repulsive Hubbard model has small J/|t| and is not covered.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_strong-exchange-phase-separation-t-j-model/tree/main/lean (the 6 core main results are checked with lake comparator and nanoda 0.4.32). Theorem 1.1, Corollary 1.2 (finite-volume and thermodynamic-limit statements), Corollary 1.3 (i) and (ii), and the abstract's bound on the holes outside the n largest clusters (with an electron counterpart) are compared in RegistryChallenge.lean and comparator.json (the abstract's condition J > 16d(2d-1)|t| for the energy limit follows with the bound on lambda in section_1_exchange_density, which is proved in the library alongside lemma_2_1_reflection_positivity but not compared), and six additional results (the Section 1.1 exchange energy density limit, Lemmas 2.1, 2.2, and 2.3, the Section 2.5 finite-range hopping extension, and a finite-volume ground-state existence witness; all six take d >= 1, L > 0, and 4 | L, and the a_L formula and finite-range bound also take J > 0) are proved in StrongExchangeTJ/Paper/Statements.lean. All twelve statements are proved directly from Lean's three standard axioms alone, with no external theorem assumptions, no custom axioms, and no native_decide (Anderson's bound and the discrete torus edge-isoperimetric inequality are proved from Mathlib; Lieb-Mattis uniqueness is not needed because averaging scalar bond expectations over translations and cyclic coordinate shifts with arbitrarily near-optimal trial vectors yields Eq. (2.1)). Not formalized: Proposition 1.4 (the single complete-separation threshold J_c(d) for energy and spatial separation, Eq. (1.4), parts (i)-(iv), and its proof in Appendix A.1, which incorporates the monotonicity in J), the criterion with finite groups of electrons in Appendix A.3, Table 1 and the threshold comparisons of Section 1.2 and Appendix A.2 (10.4 for d = 1 from a = ln 2; 23.81 for d = 2 using the cited certified energy bound of arXiv:2611.03241; 39.4 for d = 3 from numerical estimates; and the lower bounds, including the free-fermion and 1D pair-binding bounds), the upper bound of Corollary 1.2 for all J > 0 (Lean states it for |t| < lambda_L J), the hard-core spin-1/2 boson remark and the constant 1 for nearest-neighbor complex amplitudes in Section 2.5, the remarks after Corollary 1.3 (at most 1/eta clusters of size at least eta h, the explicit C_d gamma_L n^(-1/d) bound, and the convergence of gamma_L and uniform large-L cluster bound under lambda J > |t|), the Section 1.3 related-work discussion, Figures 1-3, and the Section 3 discussion (Conjectures 3.1-3.2 and Open Questions 3.3-3.4).

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000239&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_strong-exchange-phase-separation-t-j-model/

## Contents

- `paper/strong_exchange_t_j_model_v3.pdf`: the paper (v3, 12 pages).
- `paper/strong_exchange_t_j_model_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong-exchange-phase-separation-t-j-model/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_strong-exchange-phase-separation-t-j-model/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 05:24:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981399** (`2026-12-24 05:59:36 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong-exchange-phase-separation-t-j-model/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_strong-exchange-phase-separation-t-j-model/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 01:15:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981628** (`2026-12-26 01:58:56 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_strong-exchange-phase-separation-t-j-model/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_strong-exchange-phase-separation-t-j-model/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 22:25:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982367** (`2026-12-30 22:29:46 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
