# What to read

This guide explains what the Lean files prove about *Cohesin Depletion Flips Three-Way Chromatin Cooperativity from Negative to Positive* and where to look. Section, theorem and equation numbers are those of version 1 of the paper ([doi:10.5281/zenodo.25325214](https://doi.org/10.5281/zenodo.25325214)).

## The short version

1. Theorems 1 to 6 are proved, with the remark after Theorem 1 and the example of Section 6.1. They are 66 theorems in Lean, because the results have many parts. What is left out is listed below.
2. No step of the paper and no published result is a hypothesis. The kissing number of three-dimensional space, which Theorem 5 (1) uses, is the compared theorem `thm5_1_kissing_number`.
3. To trust the result you need to read `RegistryChallenge.lean`. It has all definitions and the 66 statements in one file, and it imports Mathlib only. Lean checks the rest.

## The compared statements

`RegistryChallenge.lean` repeats the definitions of `ChromatinGCI/Defs/Basic.lean` and states the theorems with open proofs. The library proves the same statements under the same names, in `ChromatinGCI/Paper/Statements.lean`, and `RegistrySolution.lean` collects them. All names begin with `ChromatinGCI.`

| Paper | Lean |
| --- | --- |
| Section 2.1 (the quantile) | `chiSq_quantile_existsUnique` |
| Section 2.1 (the quantile function) | `chiSq_quantile_function` |
| Section 2.1 (the density) | `chiSq_density` |
| Theorem 1 (1) | `thm1_1_unique_twin` |
| Theorem 1 (2) (identity) | `thm1_2_pythagoras` |
| Theorem 1 (2) (minimizer) | `thm1_2_unique_minimizer` |
| Remark after Theorem 1 (example) | `remark1_boundary_example` |
| Remark after Theorem 1 (equivalent laws) | `remark1_mutual_ac_relint` |
| Remark after Theorem 1 (V = 0) | `remark1_V_trivial` |
| Theorem 2 (1) (Gaussian correlation inequality) | `thm2_1_gaussian_correlation` |
| Theorem 2 (1) | `thm2_1_partition` |
| Theorem 2 (1) (triplets) | `thm2_1_triplet` |
| Theorem 2 (2) | `thm2_2_scale_mixture` |
| Theorem 2 (3) (scalar blocks) | `thm2_3_scalar_blocks` |
| Theorem 2 (3) (the manifold) | `thm2_3_manifold` |
| Theorem 2 (3) (wedge integral) | `thm2_3_wedge_integral` |
| Theorem 2 (3) (singular boundary) | `thm2_3_wedge_boundary` |
| Theorem 2 (3) (even and increasing) | `thm2_3_even_increasing` |
| Theorem 2 (3) (derivative, d = 1) | `thm2_3_derivative_one` |
| Theorem 2 (3) (derivative, d >= 2) | `thm2_3_derivative` |
| Theorem 2 (3) (cooperativity) | `thm2_3_monotone` |
| Theorem 2 (3) (clique integral) | `thm2_3_clique_integral` |
| Theorem 2 (3) (clique at rho = 1, -1) | `thm2_3_clique_boundary` |
| Theorem 2 (3) (skew cross-blocks) | `thm2_3_skew_block` |
| Theorem 2 (4) | `thm2_4_tether` |
| Theorem 3 (1) | `thm3_1_realizable_iff` |
| Theorem 3 (1) (smallest eigenvalue) | `thm3_1_perp_iff` |
| Theorem 3 (1) (three loci) | `thm3_1_three_loci` |
| Theorem 3 (1) (rank) | `thm3_1_rank` |
| Theorem 3 (2) | `thm3_2_psi_triangle` |
| Theorem 3 (2) (probabilities 1/2) | `thm3_2_half` |
| Theorem 3 (2) (the number) | `thm3_2_half_value` |
| Theorem 3 (3) (kernel) | `thm3_3_kernel` |
| Theorem 3 (3) (concavity) | `thm3_3_concave` |
| Theorem 3 (3) (Jensen) | `thm3_3_jensen` |
| Theorem 3 (3) (bias and noise) | `thm3_3_rates` |
| Theorem 3 (3) (Jensen for the plug-in matrix) | `thm3_3_plugin_jensen` |
| Theorem 3 (3) (no evidence on its own) | `thm3_3_negative_eigenvalue` |
| Theorem 4 (1) (triplets) | `thm4_1_wedge` |
| Theorem 4 (1) (stars) | `thm4_1_star` |
| Theorem 4 (1) (complete cases) | `thm4_1_complete_case` |
| Theorem 4 (2) | `thm4_2_ligation` |
| Theorem 4 (2) (regular degree) | `thm4_2_ensemble` |
| Theorem 5 (1) (kissing number) | `thm5_1_kissing_number` |
| Theorem 5 (1) | `thm5_1_packing` |
| Theorem 5 (1) (N >= 14) | `thm5_1_strict_cube` |
| Theorem 5 (1) (dimension 13) | `thm5_1_strict_dim13` |
| Theorem 5 (1) (mixtures) | `thm5_1_mixture` |
| Theorem 5 (2) | `thm5_2_kl` |
| Theorem 5 (3a) | `thm5_3a_loewner` |
| Theorem 5 (3b) (response) | `thm5_3b_response` |
| Theorem 5 (3b) (dimension) | `thm5_3b_dim` |
| Theorem 6 (1) (odds ratio) | `thm6_1_coop_iff_oddsRatio` |
| Theorem 6 (1) (cross products) | `thm6_1_coop_iff_crossProduct` |
| Theorem 6 (1) (limit laws) | `thm6_1_limit_laws` |
| Theorem 6 (1) (defined estimators) | `thm6_1_estimators_defined` |
| Theorem 6 (1) (bootstrap) | `thm6_1_bootstrap` |
| Theorem 6 (1) (monotone likelihood ratio) | `thm6_1_likelihood_ratio` |
| Theorem 6 (1) (Fisher's test) | `thm6_1_fisher` |
| Theorem 6 (1) (Benjamini and Yekutieli) | `thm6_1_benjamini_yekutieli` |
| Theorem 6 (1) (scan) | `thm6_1_scan` |
| Theorem 6 (2) (upper bound) | `thm6_2_upper` |
| Theorem 6 (2) (lower bound) | `thm6_2_lower` |
| Theorem 6 (2) (one triplet) | `thm6_2_single` |
| Theorem 6 (2) (scan) | `thm6_2_scan` |
| Section 6.1 (joint detection) | `discussion_selection_example` |

## The definitions

All are in `ChromatinGCI/Defs/Basic.lean`.

1. **Polymers.** A configuration (`Config N d`) is a function from the $N$ loci to $\mathbb{R}^d$ with the Euclidean norm. The loci are numbered from 0. `ballEvent i j R` is $E_{ij}$, and `pairProb`, `wedgeProb`, `cliqueProb` and `coop` are $P_{ij}$, $P_{j;ik}$, $P_{ijk}$ and $\mathcal{Q}_{j;ik}$, with a radius for each pair.
2. **Gaussian polymers.** `diffVec` is the vector of all differences from the first locus. Its first entry is zero, so it is centered Gaussian exactly if the vector $\mathbf{x}$ of the paper is. `IsIsoGaussian μ S` says that $\mu$ is the law $\mathcal{N}(0, \Sigma \otimes I_d)$: Gaussian, with mean zero and the second moments $\Sigma_{ij}\delta_{ab}$. `scaleMixture` is the law of $\xi \cdot \mathbf{Z}$.
3. **The pair model.** `realizable` is $\mathcal{P}(\mu_0)$, `tangentSpace` is $V$, and `pairFamily μ₀ C J` is $p_J$. The space is any probability space and the contacts are any measurable functions with values in $[0, 1]$.
4. **The $\chi^2$ distribution.** `chiSqCDF` is the law of $\|Z\|^2$ for a standard Gaussian vector $Z$. `chiSqInv` is its quantile function, `chiSqPDF` the usual density, and `ncChiSqCDF` the noncentral distribution function. The first three theorems say that the distribution function, its quantile on $(0, 1)$ and the density fit together.
5. **The three-way manifold.** `wedgeGauss d a b ρ` and `cliqueGauss d a b ρ` are $`P^{\mathrm{Gauss}}_{j;ik}`$ and $`P^{\mathrm{Gauss}}_{ijk}`$, as probabilities for two Gaussian vectors with correlation $\rho$. `pairRho` is the number $\rho$ that three pair probabilities determine. It is a correlation if it lies in $[-1, 1]$, as it does for the pair probabilities of an isotropic Gaussian polymer. `coopGauss` is $\mathcal{Q}^{\mathrm{Gauss}}$.
6. **Realizability.** `edmGram d P` is the Gram matrix $G(P) = -\frac{1}{2} H D(P) H$. Here $D(P)$ has the reciprocals of the $\chi^2$ quantiles of the $P_{ij}$ off the diagonal and zeros on the diagonal, and $H = I - \frac{1}{N}\mathbf{1}\mathbf{1}^{\top}$. `lamMinPerp A` is $\lambda_{\min}^{\perp}(A)$, the infimum of $u^{\top} A u$ over the unit vectors $u$ orthogonal to $\mathbf{1}$, and `clippedFreq R δ x` is the matrix of the frequencies in the sample $x$, each clipped to $[\delta, 1 - \delta]$.
7. **Ligation.** `ligProb` counts the subsets of the neighbours of a locus: it is the probability that a uniform choice of $\min(d_{\mathrm{end}}, D)$ neighbours contains a given set.
8. **Traces.** A `Trace` is a configuration together with a flag for every locus that says if it was detected. `caseFreq` is the frequency of an event among the traces in which all three loci of a triplet are detected. `logCoopHat`, `excessHat` and `logGaussHat` are $\log\hat{\mathcal{Q}}$, $\hat{D}$ and $\log\mathcal{Q}^{\mathrm{Gauss}}(\hat{P})$.
9. **Tests.** `fisherP` is the one-sided $p$-value of Fisher's exact test, and `hyperProb` is the noncentral hypergeometric law, for $s\le a+b$ and an odds ratio $\omega>0$. `byReject` is the procedure of Benjamini and Yekutieli, and `falseProp` the proportion $V / \max(R, 1)$ of false discoveries.
10. **The kissing number.** `KissingThree` says that at most 12 points of the unit sphere of $\mathbb{R}^3$ have pairwise distances of at least 1.
11. **Minimax sample counts.** `Testable H₀ H₁ γ M` says that some test with $M$ observations has a sum of the two error probabilities of at most $\gamma$, for every law in $H_0$ and every law in $H_1$. `minimaxCount` is the smallest such $M$ (0 if there is none).

## Where the statements differ from version 1 of the paper

1. **Theorem 2 (3), skew blocks.** The paper says that cross-blocks that are not scalar can change the wedge probability. Lean has an example for every $d \ge 2$. In dimension 1 there is none, because a skew-symmetric block is zero.
2. **Theorem 2 (3), the clique at $\rho = \pm 1$.** The formula holds in every dimension. The case $\rho = 1$, $a = b$, where the paper sets $0^{-1} = +\infty$, is written as its own case.
3. **Theorem 2 (4)** has the condition $L > 0$.
4. **Theorem 3 (1).** The quantiles enter as the positive solutions of $F(q_{ij}) = P_{ij}$. `chiSq_quantile_existsUnique` says that there is exactly one.
5. **Theorem 3 (3), clipping.** The bounds $(\epsilon_0, 1 - \epsilon_0)$ are asked for pairs of different loci, since $P_{ii} = 1$. The clipping level satisfies $M^{-k} \le \delta_M \le \epsilon_0$ for large $M$. The upper bound is not in the paper; without it the clipping could move the frequencies away from the probabilities, and the bias would not vanish. The constants depend on the law of the cells, which need not be Gaussian. Both rates are proved; the paper states them without a proof.
6. **Theorem 3 (3), the last sentence.** "Not on its own evidence against Gaussianity" is a theorem in Lean: for every $d \ge 1$ there is an isotropic Gaussian polymer of three loci for which the smallest eigenvalue of the estimated matrix is negative with probability at least 1/4 for every large $M$, if the clipping levels are positive and tend to 0.
7. **Theorem 4 (1).** The detection events are measurable sets. The pair probabilities are positive, so that the ratios are defined, and a star has at least one arm.
8. **Theorem 4 (2).** The factor $D/(2(D-1))$ is proved also after the average over all conformations, if the locus has $D$ neighbours almost surely.
9. **Theorem 5 (2)** is stated for every event, not only for the open wedges.
10. **Theorem 5 (3a).** The two covariance matrices are those with $\Sigma\mathbf{1} = \Sigma'\mathbf{1} = 0$. Pair contacts do not depend on this choice.
11. **Theorem 6 (1), sampling.** A trace is a conformation together with its detection flags. The traces are independent and identically distributed, and the flags are independent of the conformation. The flags of one trace may depend on each other.
12. **Theorem 6 (1), the linear form.** The paper says that $\hat{D}$ behaves "identically". Its limit variance is $\mathrm{Var}(C_{ij}C_{jk} - P_{jk}C_{ij} - P_{ij}C_{jk})$, which is not the variance for the logarithm.
13. **Theorem 6 (1), the odds ratio.** The equivalence with $\mathrm{OR} \ge 1$ needs $p_{10}, p_{01} > 0$. The equivalence with $p_{10}p_{01} \le p_{11}p_{00}$ holds for every table with positive margins. In the statements on tests the null hypothesis is written as $P_{ij}P_{jk} \le P_{j;ik}$, which is also defined for pair probabilities zero.
14. **Theorem 6 (1), defined estimators.** The logarithms are not defined on every sample. `thm6_1_limit_laws` and `thm6_1_estimators_defined` say, under their conditions, that the estimators are defined on all large samples, almost surely, and that a resample leaves this range with a bootstrap probability that tends to zero.
15. **Theorem 6 (1), the scan.** The false discovery rate is at most $q|H_0|/m$, where $m$ is the number of triplets and $H_0$ the set of all triplets of the family for which the null hypothesis is true. Lean has the bound for every set $H_0$ of such triplets, and then only rejections in $H_0$ count as false. The theorem of Benjamini and Yekutieli (2001), which version 1 does not have in its references, is proved here.
16. **Theorem 6 (2).** The paper leaves the error level open. In Lean the sum of the two error probabilities is at most $\gamma$, for any fixed $\gamma \in (0, 1)$, and the constants depend on $p_0$ and $\gamma$ only. The three loci of a triplet are different, and no locus occurs in two triplets, so $N \ge 3K$. The lower bounds hold already for alternatives with a density, and the upper bound holds for every family of triplets.

The footnote on the first page of version 1 describes an earlier and smaller Lean library. It names the integral formulas of Theorem 2 (3) and the asymptotic and minimax statements of Theorems 3 (3) and 6 as not formalized. They are proved here.

## What is not formalized

- The remarks that networks such as HIPPS, DIMES, HLM and the Rouse model are Gaussian polymers of this kind (before Theorem 2 and in its parts 1 and 3), and that the condition of the remark after Theorem 1 holds for ergodic dynamics.
- In Theorem 3 (3): the variant in which frequencies 0 and 1 are dropped and not clipped, and the sentence on where resampling is centered.
- The remarks on particular assays in Theorem 4.
- The numerical checks of Section 3, the analysis of data in Section 4, the simulations in Section 5, and the open problems.

## How the proofs are organized

`ChromatinGCI/Main` and `ChromatinGCI/Proofs` have the proofs. `ChromatinGCI/Paper/Statements.lean` collects the compared theorems in the order of the paper.

| Result | Files |
| --- | --- |
| Theorem 1 and its remark | `Proofs/`: `Interior`, `Response`, `Entropy`, `Remarks`; `Main/BoundaryExample` |
| Gaussian correlation inequality | `Proofs/`: `Royen`, `Strips`, `GaussianPath`, `Minors`, `Interpolation`, `Moments`, `Tests`, `Laplace`, `GaussianIntegral` |
| Theorem 2 (1), (2), (4) | `Proofs/`: `GCI`, `PolymerGCI`, `ScaleMixture`, `Tether` |
| Theorem 2 (3) | `Main/`: `PolymerWedge`, `Noncentral`, `PolarA`, `Polar`, `WedgeDeriv`, `WedgeShape`, `Clique`, `SkewBlock`, `GaussianSplit`; `Proofs/`: `ScalarBlocks`, `Glue`, `RhoCorr` |
| Theorem 3 (1), (2) | `Proofs/`: `ChiSq`, `Bridge`, `Realizable`, `Triangle`, `ThreeLoci`, `Spectral`; `Main/`: `Quantile`, `Rank`, `HalfValue` |
| Theorem 3 (3) | `Main/`: `ClipCount`, `ClipGrowth`, `ClipEntry`, `ClipRates`, `NestedSampling`, `NegativeEigenvalue`; `Proofs/Spectral` |
| Theorem 4 | `Proofs/`: `Dropout`, `StickyEnd`; `Main/Ligation` |
| The kissing number | `Proofs/Kissing`; `Proofs/Kissing/`: `Basic`, `Cap`, `Copositive`, `Majorant`, `Rows`, `Certificate`, `OnePoint`, `TwoPoints`, `ThreePoints`, `FourPoints`, `Sphere` |
| Theorem 5 | `Proofs/`: `Packing`, `BinaryKL`, `LoewnerPairVar`, `Loewner`, `Response`, `Anchor` |
| Theorem 6 (1), limits and bootstrap | `Main/`: `SampleMean`, `VectorClt`, `ResampleClt`, `DeltaMethod`, `Resample`, `CoopSmooth`, `Defined`, `InferenceClt`, `Inference` |
| Theorem 6 (1), tests | `Main/`: `LikelihoodRatio`, `Fisher`, `BenjaminiYekutieli`, `TripletFdr`; `Proofs/Thm6Algebra` |
| Theorem 6 (2) | `Main/`: `MinimaxUpper`, `BlockMoments`, `BlockModel`, `Ingster`, `MinimaxLower`, `Minimax` |
| Section 6.1 | `Proofs/Selection` |

## Where the Lean proof differs from the paper

1. **Theorem 1 (1).** The paper minimizes the log-partition function. The Lean proof conditions the reference law on half-spaces, which gives laws of finite entropy on both sides of $P$ in every direction of $V$. Relative entropy then gives affine lower bounds, and compactness gives the minimizer.
2. **The Gaussian correlation inequality** follows Royen's interpolation of the covariance, as presented by Latała and Matlak, for finite systems of symmetric strips. In place of the Laplace transform of the multivariate gamma law and its inversion, the strips are tested with increasing polynomials in exponentials of squared projections. Singular Gaussian laws are covered.
3. **Theorem 2 (2).** That any two contact sets are positively correlated is kept under a mixture over an independent positive scale. The product bound follows by induction, as in part (1).
4. **Theorem 2 (3), the derivative.** The paper uses the heat identity and the divergence theorem on a product of two balls. The Lean proof writes the wedge probability in polar coordinates and differentiates under the integral over the two radii.
5. **Theorem 3 (3), the rates.** The bias comes from a Taylor expansion of the inverse quantile up to the second order. Hoeffding's inequality bounds the probability that a frequency is far from its mean. On this event the inverse quantile grows only like a power of $M$, because of the lower bound for the clipping level.
6. **Theorem 3 (3), the example.** The three loci are at $-Z$, $0$ and $Z$ for one Gaussian vector $Z$, so the triangle inequality for $\psi_d$ is an equality. By the central limit theorem the estimates violate it with a probability of at least $1/2 - \eta$ for large $M$, for every $\eta > 0$.
7. **Theorem 5 (1).** The paper deletes one endpoint of every contact at once, the Lean proof one endpoint at a time. The paper cites the kissing number from K. Schütte and B. L. van der Waerden (Math. Ann. 125 (1953), 325–334). The Lean proof follows O. R. Musin (Discrete Comput. Geom. 35 (2006), 375–384) in the [formalization by Marek Wrzos](https://github.com/Pendzoncymisio/kissing-number-lean/tree/2e403b0d1afe84f41a90cb77d926bc31666a8972). It was adapted to this library. Its four polynomial inequalities, for one to four points in a cap, and the bound for Musin's polynomial have the same certificates (sums of squares) as there, written with integers. Each is now one identity of polynomials that Lean's kernel computes (`Proofs/Kissing/Certificate`).
8. **Theorem 5 (3a).** Löwner's theorem is not used. The difference of the two covariances, as quadratic forms on the vectors orthogonal to $\mathbf{1}$, is written as a sum of two quadratic forms that are not negative.
9. **Theorem 6 (1).** The limit laws come from a central limit theorem for bounded vectors and the delta method. The bootstrap is proved with characteristic functions, for every bounded sequence whose means and second moments converge.
10. **Theorem 6 (2).** The upper bound counts events and uses Hoeffding's inequality. For the lower bound the null law has independent Gaussian blocks, one for each triplet. The alternatives change the weights of the four combinations of the two contacts in one block, and the second moment of the likelihood ratio bounds the power of every test.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
