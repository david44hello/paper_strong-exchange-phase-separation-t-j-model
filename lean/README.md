<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-25-000239](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000239&version=1).**

**Partial formalization of version 3 (all 6 core main results from version 1 proved unconditionally).** Theorem 1.1, Corollary 1.2 (finite-volume and thermodynamic-limit), Corollary 1.3 (i) and (ii), and the abstract's bound on holes outside the n largest clusters (with an electron counterpart) are proved using only Lean's three standard axioms, with no external results assumed (6 additional supporting results are proved in the library without Comparator comparison). **Version 3 superseding scope note (the signed record below is preserved verbatim from version 1, with version 1's title and numbering):** Version 3 (*Strong Exchange Completely Separates Electrons from Holes in the t-J Model in Every Dimension*) adds results not formalized here: Proposition 1.4 (the single complete-separation threshold J_c(d), Eq. (1.4), parts (i)-(iv), and Appendix A.1, which incorporates the monotonicity in J), Appendix A.3 (finite groups of electrons), Table 1 and the threshold comparisons of Section 1.2 and Appendix A.2 (10.4 for d = 1 from a = ln 2; 23.81 for d = 2 using the cited certified energy bound of arXiv:2611.03241; 39.4 for d = 3 from numerical estimates; and the lower bounds, including the free-fermion and 1D pair-binding bounds), the Section 1.3 related-work discussion, Section 2.5 (renumbered from Section 1 in version 1: the finite-range hopping extension proved below corresponds to Section 2.5, while the hard-core spin-1/2 boson remark and the constant 1 for nearest-neighbor complex amplitudes are not formalized), Figures 1-3, and Section 3 (Conjectures 3.1-3.2 and Open Questions 3.3-3.4); the other version 1 omissions listed below (including the unrestricted all-J > 0 upper bound of Corollary 1.2 and the remarks after Corollary 1.3) also remain unformalized.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked every proof in `StrongExchangeTJ` | passed |
| nanoda and con-ron | independent proof checkers verified the exported proofs of the 6 compared theorems | passed |
| Comparator | the 6 proved theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the 6 compared theorems in its entry | registered 2026-12-25 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_strong-exchange-phase-separation-t-j-model/
<!-- LIVE-LINKS-END -->

# Strong Exchange Separates Electrons and Holes in the t-J Model into Two Phases at Every Density — Lean 4 Formalization

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_strong-exchange-phase-separation-t-j-model).

## What is proved

Six core main results of the paper are compared in `RegistryChallenge.lean` and `comparator.json` (exported via `RegistrySolution`), and six additional supporting results and extensions are proved in the same `StrongExchangeTJ` Lean library (`StrongExchangeTJ/Paper/Statements.lean`, checked by `lake build` and `PrintAxioms.lean`). All twelve statements are proved directly using only Lean's three standard axioms, with zero external theorem assumptions, zero custom axioms, and no `native_decide`.

Conventions matching version 1 of the paper: on $\Lambda = (\mathbb{Z}/L\mathbb{Z})^d$ ($N = L^d$), the projected $t$-$J$ Hamiltonian is $H = -t\,\Pi\!\left(\sum_{\langle x,y\rangle,\sigma}(c^\dagger_{x\sigma} c_{y\sigma} + c^\dagger_{y\sigma} c_{x\sigma})\right)\!\Pi - J\sum_{\langle x,y\rangle} P_{xy}$ summed over undirected nearest-neighbor bonds, with spin-$1/2$ operators $S_x^a = \frac{1}{2}\sum_{\sigma,\tau} c^\dagger_{x\sigma}\sigma^a_{\sigma\tau} c_{x\tau}$ and singlet projection $P_{xy} = \frac{1}{4} n_x n_y - S_x\cdot S_y$ (including the $-(J/4)n_x n_y$ shift relative to $+J\sum S_x\cdot S_y$). Here $A(S)$ is the largest eigenvalue of $\sum_{\langle x,y\rangle \subset S} P_{xy}$ on $\mathcal{H}_S$, $a_L = A(\Lambda)/N$, $\lambda_L = (a_L - d/2)/(2d)$, $\lambda = (a - d/2)/(2d)$, $\gamma_L = \frac{a_L}{2d}\frac{J}{\lambda_L J - \mathrm{abs}(t)}$, $b(S) = \lvert\{(x,y)\in S\times(\Lambda\setminus S): x\sim y\}\rvert$ is the undirected bond boundary, $\mathsf{B}$ is the diagonal boundary operator with eigenvalue $b(S)$, $b_{\min}(n) = \min_{\lvert S\rvert = n} b(S)$, clusters are connected components in the periodic nearest-neighbor torus graph, and ground states are trace-$1$ positive density operators $\rho$ supported in the $N_e$-electron no-double-occupancy sector (covering both pure and mixed ground states).

### Compared in `RegistryChallenge.lean` and `comparator.json` (6 core statements)

In all six items below, $d \ge 1$, $L > 0$, $4 \mid L$, $t \in \mathbb{R}$, and $J > 0$; in items 1–3, $0 \le N_e \le L^d$ (in item 3 for every member of the sequence):

1. **Theorem 1.1 (`StrongExchangeTJ.theorem_1_1`):** Operator lower bound $H \ge -a_L J N_e + (\lambda_L J - \mathrm{abs}(t)) \mathsf{B}$ on the $N_e$-electron no-double-occupancy sector, together with $a_L \ge d/2 + 1/(8(2d-1))$ and $\lambda_L \ge 1/(16 d (2d-1))$.
2. **Corollary 1.2, finite volume (`StrongExchangeTJ.corollary_1_2_finite_volume`):** For $\lambda_L J > \mathrm{abs}(t)$, $(\lambda_L J - \mathrm{abs}(t)) b_{\min}(N_e) \le E(N_e) + a_L J N_e \le \frac{a_L}{2d} J b_{\min}(N_e)$, and in every ground state $\langle \mathsf{B} \rangle \le \gamma_L b_{\min}(N_e)$.
3. **Corollary 1.2, thermodynamic limit (`StrongExchangeTJ.corollary_1_2_thermodynamic_limit`):** For $\lambda J > \mathrm{abs}(t)$, $L \to \infty$ ($4 \mid L$), and $N_e / L^d \to 1 - \delta$ ($0 \le \delta \le 1$), $E(N_e) / L^d \to -a J (1 - \delta)$.
4. **Corollary 1.3 (i) (`StrongExchangeTJ.corollary_1_3_part_i`):** For $d = 1$, $\lambda_L J > \mathrm{abs}(t)$, and $1 \le h \le L - 1$, in every ground state with $h$ holes the expected number of hole clusters and the expected number of electron clusters are each at most $\gamma_L$.
5. **Corollary 1.3 (ii) (`StrongExchangeTJ.corollary_1_3_part_ii`):** There exists $C_d > 0$ depending only on $d$ such that for $\lambda_L J > \mathrm{abs}(t)$, $1 \le h \le L^d - 1$, and $0 < \eta \le 1$, in every ground state with $h$ holes the expected number of holes in clusters of size $< \eta h$ is at most $C_d \gamma_L \eta^{1/d} h$, and the expected number of electrons in clusters of size $< \eta N_e$ is at most $C_d \gamma_L \eta^{1/d} N_e$, with $N_e = L^d - h$.
6. **Abstract & added electron counterpart (`StrongExchangeTJ.abstract_outside_n_largest_clusters`):** For $J > 16 d (2d - 1) \mathrm{abs}(t)$, there exists $C > 0$ depending only on $d, t, J$ such that in every ground state with $1 \le h \le L^d - 1$ holes and for every $n \ge 1$, the expected fractions of holes (Abstract) and of electrons (added here; it follows from Corollary 1.3 (ii) and (1.3)) outside the $n$ largest clusters are each at most $C n^{-1/d}$. (The remark's explicit constant $C_d \gamma_L$ for $\lambda_L J > \mathrm{abs}(t)$ is not stated separately.)

### Also proved in the `StrongExchangeTJ` library (6 additional statements, not compared in `comparator.json`)

These six results are proved in `StrongExchangeTJ/Paper/Statements.lean` and checked by `lake build` and `PrintAxioms.lean` from the same three standard axioms, without being listed in `comparator.json`:

1. **Section 1 (`StrongExchangeTJ.section_1_exchange_density`):** The finite-volume Heisenberg exchange energy per site $a_L = A(\Lambda)/N$ equals $-E(N)/(J N)$, converges along positive multiples of $4$ to $a = \lim_{m \to \infty} a_{4(m+1)}$, and satisfies $a \ge d/2 + 1/(8(2d-1))$ and $\lambda = (a - d/2)/(2d) \ge 1/(16 d (2d-1))$ (the paper prints these bounds for $a_L$ and $\lambda_L$).
2. **Lemma 2.1 (`StrongExchangeTJ.lemma_2_1_reflection_positivity`):** For any coordinate cut and subsets $S_-, S_+ \subseteq \Lambda_-$, reflection positivity with holes, $A(S_-, S_+) \le \frac{1}{2} A(S_-, S_-) + \frac{1}{2} A(S_+, S_+)$, where $(S_-, S_+) = S_- \cup \vartheta(S_+)$.
3. **Lemma 2.2 (`StrongExchangeTJ.lemma_2_2_chessboard`):** For any coordinate direction, parity offset, and $S \subseteq \Lambda$, two-site block chessboard estimate, $A(S) \le \sum_Q \frac{2}{N} A(S_{c_Q(S)})$ summed over the $N/2$ two-site blocks $Q$ along that direction.
4. **Lemma 2.3 (`StrongExchangeTJ.lemma_2_3_static_bound`):** For every $S \subseteq \Lambda$, static exchange bound, $A(S) \le a_L \lvert S\rvert - \lambda_L b(S)$.
5. **Section 1 remark (`StrongExchangeTJ.section_1_finite_range_extension`):** For fixed $d$ and $r \in \mathbb{N}$, there exists $C_{d,r} \ge 0$ depending only on $d$ and $r$ such that for any off-diagonal ($x \ne y$) complex Hermitian hopping matrix $t_{xy}$ vanishing beyond graph distance $r$ with $\lvert t_{xy}\rvert \le \mathrm{abs}(t)$, $H_{t_{\mathrm{mat}}, J} \ge -a_L J N_e + (\lambda_L J - C_{d,r} \mathrm{abs}(t)) \mathsf{B}$ holds on the $N_e$-electron sector. (The constant $1$ for nearest-neighbor complex amplitudes is not stated separately.)
6. **Added non-vacuity witness (`StrongExchangeTJ.ground_state_exists`):** For any real $t, J$ and $0 \le N_e \le L^d$, every finite-volume sector admits a ground state $\rho$.

## What is assumed and what is not in Lean

- **Assumed results:** None. Zero external theorem hypotheses and zero custom axioms are used. Anderson's bound and the discrete torus edge-isoperimetric inequality (for $4 \mid L$ and $0 < \lvert S\rvert \le L^d / 2$) are proved in Lean directly from Mathlib. The Lieb–Mattis uniqueness of the Heisenberg ground state is not proved and not needed: for any fixed unit trial vector on $\Lambda$, Lean averages the scalar bond expectations of its separately translated and cyclically coordinate-shifted copies (giving a common average equal to its full exchange expectation divided by $d L^d$) and uses arbitrarily near-optimal trial vectors to obtain (2.1) (see `WHAT_TO_READ.md`).
- **Not formalized:** The threshold comparisons (10.4 for $d = 1$ from the cited exact value $a = \ln 2$; 23.7 and 39.4 from numerical estimates), the free-fermion and 1D pair-binding remarks, the monotonicity-in-$J$ remark, the upper bound of Corollary 1.2 for all $J > 0$ (Lean states it only for $\lvert t\rvert < \lambda_L J$), the hard-core spin-1/2 boson remark, the remark that at most $1/\eta$ clusters have at least $\eta h$ holes, the explicit $C_d \gamma_L n^{-1/d}$ bound, the convergence of $\gamma_L$ and the uniform cluster bound for all large $L$ under $\lambda J > \mathrm{abs}(t)$, the constant $1$ for nearest-neighbor complex amplitudes, and the literature discussion in Section 1.

See `WHAT_TO_READ.md` for the proof architecture and `CLAIM_MAP.tsv` for the claim-by-claim map.

## How to verify

Install Lean 4 (`v4.35.0` via `elan`), then from `lean/` run:

```sh
lake build && lake env lean PrintAxioms.lean && lake comparator --config comparator.json
```

Expected output: `lake build` (which builds the default targets `StrongExchangeTJ` and `RegistrySolution`) succeeds with zero errors and zero `sorry` warnings; `PrintAxioms.lean` prints only `[propext, Classical.choice, Quot.sound]` for all 12 theorems (the 6 compared core theorems and the 6 additional library-proved theorems); `lake comparator --config comparator.json` checks all 6 compared core theorems and ends with `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see `LICENSE`.
