# Cohesin Depletion Flips Three-Way Chromatin Cooperativity from Negative to Positive

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/OGMXR.AEDSG  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25454808  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25325213

## Abstract

Static pairwise Hi-C maps alone cannot tell active loop extrusion apart from equilibrium folding: any pairwise contact matrix P inside the relative interior of the realizable set of a confined polymer law μ₀ on Ωᴺ ⊂ (ℝᵈ)ᴺ is reproduced by a unique equilibrium pairwise Boltzmann model p_{J*} ≪ μ₀. Three-way contacts are more constraining. For any centered Gaussian polymer, Royen's Gaussian correlation inequality forces Q_{j;ik} = P_{j;ik}/(P_{ij}P_{jk}) ≥ 1, even with spatial anisotropy, repulsive springs, or compaction scale mixtures. For jointly isotropic Gaussian polymers, Schoenberg's theorem characterizes pairwise realizability, and Löwner anti-monotonicity rules out contact gains when attractive springs are removed at fixed cutoff. In the human single-cell tracing data of Bintu et al. and Su et al., wild-type chromosomes break Q_{j;ik} ≥ 1 hundreds to thousands of times. Six hours of RAD21 depletion cut unfiltered violations nearly fifty-fold (397 → 8 BH, 189 → 7 BY), flip median log(Q/Q^Gauss) from −0.0700 to +0.0594, and boost distal contacts by up to 137%.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_three-way-chromatin-cooperativity/tree/main/lean . Theorems 1–6, the remark after Theorem 1 and the selection example of Section 6.1 are proved from Mathlib using only Lean's three standard axioms, with no step of this paper and no result of the literature assumed. Royen's Gaussian correlation inequality, the Benjamini–Yekutieli theorem and the kissing number of R^3 (at most 12, with files adapted from the formalization by M. Wrzos) are proved as well. Theorem 5(3a) is stated in Lean for the covariances with Σ1 = Σ′1 = 0; pair contacts do not depend on this choice. The results are stated as 66 theorems and checked with lake comparator using nanoda 0.4.32. Not formalized: the remarks that particular network models of chromatin are Gaussian polymers of this kind, the remark on ergodic dynamics after Theorem 1, the variant of Theorem 3(3) in which frequencies are dropped and its sentence on where resampling is centered, the remarks on assays in Theorem 4, and all numerical checks, data and simulations.

Theorem numbers as in version 2 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000264&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_three-way-chromatin-cooperativity/

## Contents

- `paper/three_way_chromatin_cooperativity_v2.pdf`: the paper (v2, 20 pages).
- `paper/three_way_chromatin_cooperativity_v2.tex`: its LaTeX source.
- `paper/figures/fig1_cohesin_switch.pdf, paper/figures/fig2_atlas_and_md.pdf, paper/figures/fig3_loewner_perturbation.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 06:06:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981402** (`2026-12-24 06:27:04 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
