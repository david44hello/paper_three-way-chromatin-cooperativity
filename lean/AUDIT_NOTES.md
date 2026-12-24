# Notes on scope

## Hypotheses

No step of the paper and no published result is a hypothesis. The hypotheses of the 66 compared theorems are conditions on the objects. [WHAT_TO_READ.md](WHAT_TO_READ.md) lists where they differ from version 1 of the paper.

## Results of others that are proved here

- The Gaussian correlation inequality (T. Royen, Far East J. Theor. Stat. 48 (2014), 139–145; R. Latała and D. Matlak, Lecture Notes in Math. 2169 (2017), 265–275), as `thm2_1_gaussian_correlation`.
- The theorem on the false discovery rate under arbitrary dependence (Y. Benjamini and D. Yekutieli, Ann. Statist. 29 (2001), 1165–1188), as `thm6_1_benjamini_yekutieli`.
- The kissing number of three-dimensional space (K. Schütte and B. L. van der Waerden, Math. Ann. 125 (1953), 325–334), as `thm5_1_kissing_number`. The proof follows O. R. Musin (Discrete Comput. Geom. 35 (2006), 375–384). The files in `Proofs/Kissing/` with the name of Marek Wrzos in the first line are adapted from Wrzos's [formalization](https://github.com/Pendzoncymisio/kissing-number-lean/tree/2e403b0d1afe84f41a90cb77d926bc31666a8972), which is licensed under the Apache License 2.0.
- Csiszár's Pythagorean identity, as `thm1_2_pythagoras`, and Schoenberg's criterion in the form of Theorem 3 (1).
- The central limit theorem for bounded vectors, the delta method and the limit law of the bootstrap. They are lemmas in `Main/`.

## Reading the main theorems

- `thm1_1_unique_twin` and the other theorems on the pair model hold for any probability space, and for any measurable functions with values in $[0, 1]$ as contacts.
- `thm1_2_unique_minimizer` allows competitors with infinite divergence. The minimum is finite.
- `thm2_3_manifold` connects the polymer with the two functions `wedgeGauss` and `cliqueGauss`. The statements on integrals, derivatives and monotonicity are about these functions.
- `thm2_3_derivative` has the exponent $(d-3)/2$, which is negative for $d = 2$. The integral converges: its value is positive, and Lean gives an integral that does not converge the value zero.
- In `thm3_1_realizable_iff` the covariance matrix may be singular.
- `thm3_3_rates` is about every entry of the estimated matrix. The noise is of order $M^{-1/2}$ in probability: for every $\eta > 0$ there is a $K$ such that the error is larger than $K/\sqrt{M}$ with probability at most $\eta$, for all large $M$.
- `thm6_1_bootstrap` is about the estimates minus their true values, times $\sqrt{M}$, and about the resampled estimates minus the estimates, times $\sqrt{M}$. One covariance matrix belongs to both limits. The convergence of the bootstrap laws is weak convergence for almost every sequence of traces.
- `thm6_1_fisher` holds for every sample size, also if no trace shows all three loci. Then the $p$-value is 1.
- In `thm6_1_scan` the bound has the number of true null hypotheses as a factor, so it is at most $q$.
- `thm6_2_single` and `thm6_2_scan` bound `minimaxCount` from below and from above, for all alternatives and for those with a density. The lower bounds are positive.

## Conventions

- **Values outside of the domain.** Lean gives a quotient with denominator zero, the logarithm of zero, the infimum of the empty set and an integral that does not converge the value zero. In every compared theorem a hypothesis or a part of the conclusion excludes these values where they would matter. So the pair probabilities are positive where they stand in a denominator, the integrals of random quantities come with integrability, `thm6_1_estimators_defined` says when the estimators are defined, and `thm5_2_kl` says for every event: if the equilibrium twin gives it the probability 0 or 1, then the law gives it the same probability, and the binary divergence is 0 by the usual convention. The converse is not true in general: the law can give an event the probability 0 while the twin gives it a positive probability below 1. The binary divergence then has its usual value, with $0 \log 0 = 0$.
- **The quantile** `chiSqInv d p` has a meaning for $p \in (0, 1)$. The entries on the diagonal of `edmGram` do not use it. The estimators of Theorem 6 (1) are also evaluated on samples with frequencies 0 or 1. Such samples disappear in the limit, as `thm6_1_estimators_defined` says, and the limit laws do not depend on them.
- **The smallest eigenvalue** `lamMinPerp` is an infimum over the unit vectors orthogonal to $\mathbf{1}$. There are such vectors for $N \ge 2$, and every compared theorem that uses it has $N \ge 2$ as a hypothesis or is about three loci. For a symmetric matrix that maps $\mathbf{1}$ to 0 it is the smallest eigenvalue on this space. The theorems on concavity and on Jensen's inequality hold for every real matrix.
- **The false discovery proportion** is $V / \max(R, 1)$, which is 0 if nothing is rejected.
- **The sample count** `minimaxCount` would be 0 if no number of observations were enough. The positive lower bounds in `thm6_2_single` and `thm6_2_scan` show that this does not occur.
- **Ligation.** `ligProb` is a quotient of two numbers of subsets. The denominator is positive.
- Relative entropy is in nats, with values in $[0, \infty]$.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
