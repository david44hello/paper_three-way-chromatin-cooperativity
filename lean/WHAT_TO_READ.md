# What to read

The statements are in [ChromatinGCI/Paper/Statements.lean](ChromatinGCI/Paper/Statements.lean), one theorem per claim,
named by the theorem and part of the paper. The definitions they use are in [ChromatinGCI/Defs/](ChromatinGCI/Defs).
[CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps every printed claim to its Lean theorem, or says why it has none.

## What is proved

- **Theorem 1** (pairwise Hi-C blindness): existence and uniqueness of the equilibrium twin `J* ∈ V` for every contact map in the
  relative interior, Csiszár's Pythagorean identity, the unique minimizer, and the two positive claims of the remark after it.
- **Theorem 2** (Gaussian positive cooperativity): the partition and product bounds, `𝒬_{j;ik} ≥ 1`, `P_ijk ≥ P_ij P_jk P_ik`, the
  compaction scale mixtures (parts 1–2), together with Royen's Gaussian correlation inequality itself; in part 3, the scalar cross-covariance blocks, the range and
  meaning of the Law-of-Cosines correlation `ρ`, and the open-wedge probability `min(P_ij, P_jk)` at the singular boundary `|ρ| = 1`; part 4, the tethered example with limit `2/3`.
- **Theorem 3** (Gaussian realizability): the criterion `G(P) ⪰ 0` in both directions, its `𝟏^⊥` form, the three-locus case, the
  `ψ_d`-triangle inequality and its `P = 1/2` case, `G(P)𝟏 = 0`, concavity of `λ_min^⊥` and Jensen's inequality.
- **Theorem 4** (dropout and sticky ends): the triplet and `k`-star dropout identities, complete-case conditioning, the
  sticky-end ligation probabilities and suppression, and the regular-degree factor (conditional on the conformation).
- **Theorem 5**: the 3D packing inequality and its three consequences (given the kissing number), the 3-way KL bound, the
  bond-deletion comparison `σ'² ≥ σ²`, `P' ≤ P`, and the first-order response with `dim 𝒮_a ≤ N - 1`.
- **Theorem 6**: `𝒬 ≥ 1 ⟺ OR ≥ 1` (positive off-diagonal cells) and its cross-product form (positive marginals); for the minimax
  lower bound, only its finite algebra: the stratum weights and their `χ²` value, the two threshold estimates and `log(1 + K/4) ≥ ½ log K`.
- **Section 6**: the joint-detection example (complete-case `𝒬 = 1/5`).

## What is taken as given

One published result enters as a named hypothesis of the theorems that use it (see
[ChromatinGCI/Defs/Polymer.lean](ChromatinGCI/Defs/Polymer.lean)):

- `KissingThree`, used by Theorem 5(1): at most 12 points of the unit sphere of `ℝ³` have pairwise distances at least 1.
  K. Schütte and B. L. van der Waerden, Math. Ann. 125 (1953) 325–334.

Royen's Gaussian correlation inequality (T. Royen, Far East J. Theor. Stat. 48 (2014) 139–145; R. Latała and D. Matlak, Lecture
Notes in Math. 2169 (2017) 265–275), which Theorem 2(1)–(2) use, is proved here (`thm2_1_gaussian_correlation`) for every centered
Gaussian measure on `ℝⁿ`, singular ones included, and all nonempty closed symmetric convex sets. Csiszár's identity and the
pair-variance comparison drawn from Löwner's inverse order are also proved here, not assumed. No other assumption is used: every
theorem depends only on Lean's axioms `propext`, `Classical.choice` and `Quot.sound` (see [AUDIT.md](AUDIT.md)).

## What is not formalized

The closed-form wedge and clique integrals of Theorem 2(3), its monotonicity and heat-kernel derivative formulas, and the
skew-block example; the numerical values in Theorem 3(2); the asymptotic statements of Theorems 3(3) and 6(1), the Fisher test,
bootstrap and FDR statements; the minimax rates of Theorem 6(2); the fat-Cantor example after Theorem 1. The numerical, data and
simulation sections are records of computer runs and are not part of this directory.

## Where the Lean proofs take another route

See [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How the release was checked

- On a fresh checkout, `bash scripts/check.sh` checks the statement hashes, builds the project from empty and checks the axioms
  of the 43 theorems in [the map](CLAIM_MAP.tsv); each depends only on `propext`, `Classical.choice` and `Quot.sound`.
- The whole project was exported (61,906 declarations) and checked again outside Lean's own build by seven checker runs:
  `leanchecker`, `leanchecker-paranoid`, `lean4lean`, NanoDa (bundled with `lake comparator`), NanoDa 0.4.32, `con-leche`
  and `con-ron`. All seven checker runs passed, and the export declares no axioms beyond the three above.
- `lake comparator` checked that each theorem of `comparator/Challenge.lean` is proved with exactly the stated type and only
  these axioms: with the bundled NanoDa, and with NanoDa 0.4.32 in standard and `--paranoid` mode. Each run ended with
  `Your solution is okay!`. How to run it: [comparator/README.md](../comparator/README.md).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](LICENSE).
