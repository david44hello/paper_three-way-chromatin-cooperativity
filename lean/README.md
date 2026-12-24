<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000264](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000264&version=1).**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_three-way-chromatin-cooperativity/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Cohesin Depletion Flips Three-Way Chromatin Cooperativity from Negative to Positive

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_three-way-chromatin-cooperativity).

This folder proves Theorems 1 to 6 of the paper, with the remark after Theorem 1 and the example of Section 6.1. Together they are 66 theorems in Lean, because the results have many parts. The analysis of data, the simulations and a few remarks inside the theorems are not formalized; the [guide](WHAT_TO_READ.md) lists them. It also says where a statement differs from the paper, for example the upper bound on the clipping level in Theorem 3 (3).

- **No step of the paper and no published result is assumed.** The results that the paper cites and that the theorems need are proved here, among them the Gaussian correlation inequality of Royen, the theorem of Benjamini and Yekutieli, and the kissing number of three-dimensional space. The files for the kissing number are adapted from the [formalization by Marek Wrzos](https://github.com/Pendzoncymisio/kissing-number-lean/tree/2e403b0d1afe84f41a90cb77d926bc31666a8972) (Apache License 2.0).
- All proofs use only Lean's three standard axioms.
- The one file with open proofs is `RegistryChallenge.lean`. It states the 66 compared theorems for an independent check with `lake comparator`.

Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). `CLAIM_MAP.tsv` has one line on the scope of each statement, and [AUDIT_NOTES.md](AUDIT_NOTES.md) has further notes.

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
lake comparator --config comparator.json
```

The script scans the sources, builds the library, the challenge and the solution, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. The comparator checks that the library proves exactly the statements of the challenge.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
