# Cohesin Depletion Flips Three-Way Chromatin Cooperativity from Negative to Positive

Lean 4 formalization of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25325213](https://doi.org/10.5281/zenodo.25325213)).

A chromosome is modelled as $N$ random points in space, and two of them are in contact if their distance is at most a positive cutoff. For a locus $j$ and two partners $i$ and $k$, the paper compares the probability that $j$ touches both with the product of the two pair probabilities. This ratio, if both pair probabilities are positive, is the cooperativity $`\mathcal{Q}_{j;ik}`$. The paper asks which values it can have in models of folding at equilibrium, and how a violation can be found in data.

## What is proved

The mathematical results of the paper, Theorems 1 to 6, are proved from Lean's three standard axioms and Mathlib. No step of the paper and no published result is taken as a hypothesis. The guide in the [`lean` folder](lean/README.md) lists where a statement differs from the paper and what is not formalized.

1. **Pair contacts do not identify the mechanism** (Theorem 1). Fix a reference law. Every map of pair probabilities in the relative interior of the possible maps (the interior within the smallest affine space that contains them all) belongs to exactly one equilibrium model with pair interactions. Among all laws with this map that are absolutely continuous with respect to the reference law it is the one closest to the reference law in relative entropy.
2. **Gaussian polymers are cooperative** (Theorem 2). For centered Gaussian polymers $`\mathcal{Q}_{j;ik} \ge 1`$. This stays true if all distances are multiplied by one positive random number that is independent of the polymer. The Gaussian correlation inequality of Royen, on which this rests, is proved here as well. For isotropic Gaussian polymers the three pair probabilities of a triplet, if they lie strictly between 0 and 1, determine the probabilities of the open wedge ($j$ touches $i$ and $k$) and of the clique (all three touch). There are integral formulas for both (for the clique in dimension 3), and strict monotonicity and derivatives for the wedge.
3. **Which pair probabilities an isotropic Gaussian polymer can have** (Theorem 3). For pair probabilities strictly between 0 and 1 the answer is: exactly those for which a matrix built from quantiles of the $\chi^2$ distribution is positive semidefinite. This matrix can be estimated from $M$ independent cells, with frequencies that are clipped to $`[\delta_M, 1 - \delta_M]`$. If all pair probabilities lie strictly between a fixed $`\epsilon_0`$ and $`1 - \epsilon_0`$, and if $`M^{-k} \le \delta_M \le \epsilon_0`$ for large $M$, then its entries have a bias of at most order $1/M$ and a noise of at most order $1/\sqrt{M}$. In one example, for positive clipping levels that tend to 0, the smallest eigenvalue of the estimate is negative with probability at least 1/4 for every large $M$, although the polymer is Gaussian.
4. **Effects of the measurement** (Theorem 4). If loci are lost independently of each other and of the conformation, and each is detected with positive probability, the measured ratio, with a contact of a lost locus counted as no contact, is at least the true one. If a locus always has $D \ge 3$ neighbours and ligates to two of them, chosen uniformly at random, the measured ratio is the true one times $D/(2(D-1))$, which is at most 3/4.
5. **Geometry and deletion of bonds** (Theorem 5). An inequality for contacts in three dimensions. It rests on the kissing number: at most twelve points of the unit sphere have pairwise distances of at least 1. This theorem of Schütte and van der Waerden is proved here too, after Musin, with files adapted from the [formalization by Marek Wrzos](https://github.com/Pendzoncymisio/kissing-number-lean). Also a lower bound for the relative entropy from a single event, and the fact that weaker attractive springs cannot raise a contact probability of an isotropic Gaussian polymer at a fixed positive cutoff, as long as the network stays stable. In the equilibrium models of Theorem 1, the first-order response of the pair probabilities to a change of the interactions is given by the covariance matrix of the contacts.
6. **Statistics** (Theorem 6). Limit laws for the estimated ratio, the bootstrap over whole traces, Fisher's exact test with finite samples, control of the false discovery rate for many triplets, and the number of observations that a test needs, up to constants.

Not formalized are the analysis of data, the simulations, the numerical checks and a few remarks inside the theorems.

## What is compared

A program, `lake comparator`, checks that the library proves exactly the statements in `lean/RegistryChallenge.lean`. This file has the definitions and 66 theorems, which we call the compared theorems. It imports Mathlib only. The library `lean/ChromatinGCI` proves the theorems, and `lean/RegistrySolution.lean` collects them.

Start with the [README of the `lean` folder](lean/README.md). It links to a guide that explains the definitions, the structure of the proofs and where they differ from the paper.

## Check it

```bash
cd lean
./scripts/check.sh
lake comparator --config comparator.json
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
