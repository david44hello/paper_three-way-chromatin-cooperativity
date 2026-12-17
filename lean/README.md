# Gaussian correlation bounds for three-way chromatin contacts in Lean

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_three-way-chromatin-cooperativity).

Selected mathematical results of Theorems 1 to 6 of the paper are proved here in Lean 4, with the scope listed in
[the map](CLAIM_MAP.tsv). Royen's Gaussian correlation inequality, which Theorem 2 uses, is proved here as well. One
published result is taken as a stated hypothesis: the kissing number 12 of three-dimensional space (Theorem 5(1)). The closed-form
integrals of Theorem 2(3), the asymptotic and minimax statements of Theorem 6 and the numerical values are not
formalized. The [guide](WHAT_TO_READ.md) lists every result with what it takes as given.

## How to verify

Install [Lean via elan](https://lean-lang.org/install/), Git, Bash, Python 3 and GNU coreutils. In
this directory run

```sh
bash scripts/check.sh
```

Lake uses the toolchain and dependencies pinned in this directory. The command checks the statement
hashes, builds the project and checks the axioms of each declaration in
[the map](CLAIM_MAP.tsv) against [AUDIT.md](AUDIT.md). A successful run ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](LICENSE).
