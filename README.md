# Cohesin Depletion Flips Three-Way Chromatin Cooperativity from Negative to Positive

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source with figures, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Cohesin Depletion Flips Three-Way Chromatin Cooperativity from Negative to Positive*.

## Summary

Static pairwise Hi-C maps alone cannot distinguish active loop extrusion from equilibrium folding: any pairwise contact matrix `P` inside the relative interior of the realizable set of a confined polymer law `μ_0` on `Ω^N ⊂ (ℝ^d)^N` is reproduced by a unique equilibrium pairwise Boltzmann model `p_{J^*} ≪ μ_0`. Three-way contacts are far more constraining. For any centered Gaussian polymer, Royen's Gaussian correlation inequality forces `Q_{j;ik} = P_{j;ik}/(P_{ij} P_{jk}) ≥ 1`, even with spatial anisotropy, repulsive springs, or compaction scale mixtures. For jointly isotropic Gaussian polymers, Schoenberg's theorem characterizes pairwise realizability, and Löwner anti-monotonicity rules out contact gains when attractive springs are removed at fixed cutoff. In the human single-cell tracing data of Bintu et al. and Su et al., wild-type chromosomes violate `Q_{j;ik} ≥ 1` hundreds to thousands of times, whereas six hours of RAD21 depletion cuts unfiltered violations nearly fifty-fold (`397 → 8` BH, `189 → 7` BY), flips median `log(Q/Q^Gauss)` from `−0.0700` to `+0.0594`, and boosts distal contacts by up to `137%`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/three_way_chromatin_cooperativity_v1.pdf` | Frozen `v1` manuscript PDF (20 pages) |
| `paper/three_way_chromatin_cooperativity.tex` | Public LaTeX source for `v1` |
| `paper/figures/` | Three vector figure PDFs |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`43` mapped declarations across `42` `.lean` files, `0` custom axioms, including Royen's Gaussian correlation inequality proved unconditionally) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`43` mapped declarations: `39` proved directly — including Royen's Gaussian correlation inequality — and `4` proved given the 3D kissing number `12` in Theorem 5(1), `0` custom axioms; closed-form integrals of Theorem 2(3), asymptotic/minimax rates of Theorems 3(3) and 6, and empirical data analyses remain in paper):** We verify in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), checked with `lake comparator` using `nanoda 0.4.32`, Theorems 1, 4, and 5 (the regular-degree factor of Theorem 4(2) conditionally on the conformation, and Theorem 5(1) using the kissing number `12` of `ℝ³` as an explicit hypothesis), Royen's Gaussian correlation inequality and parts (1), (2), and (4) of Theorem 2, the scalar blocks, correlation range, and singular wedge boundary of Theorem 2(3), the realizability criterion and `ψ_d`-triangle inequality of Theorem 3 with the concavity and Jensen steps of Theorem 3(3), the odds-ratio equivalence of Theorem 6(1), and the finite algebra of the lower bound in Theorem 6(2). The closed-form integrals of Theorem 2(3), the asymptotic and minimax rate statements of Theorems 3(3) and 6, and the empirical data analyses remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
