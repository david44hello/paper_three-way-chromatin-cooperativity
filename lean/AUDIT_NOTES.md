# Notes on the Lean proofs

Where a Lean proof takes another route than the printed proof:

1. Theorem 1(1). The printed proof uses strict convexity of the log-partition function and a Fatou argument for coercivity. The Lean proof conditions the reference law on half-spaces to obtain finite-entropy laws on both sides of `P` in every tangent direction, uses relative entropy for affine lower bounds, and then compactness, stationarity and entropy separation for existence and uniqueness. The case `V = {0}` is included.
2. Theorem 2(2). The printed proof applies Theorem 2(1) conditionally on the scale and then iterates Chebyshev's association inequality over the product. The Lean proof shows that the two-set correlation property itself survives an independent positive scale mixture (Chebyshev's association inequality for two antitone functions) and then derives the product bound by induction, as in Theorem 2(1).
3. Theorem 2(1). The correlation inequality is applied to the law of the difference vector `(r_m - r_0)_m`, whose entry `m = 0` is zero; this vector is centered Gaussian exactly when the printed `(N-1)d`-dimensional vector is.
4. Theorem 5(1). The printed proof deletes one endpoint of every contact edge at once; the Lean proof deletes one endpoint at a time, by induction.
5. Theorem 5(3a). Löwner's theorem is not used. For `x = e_u - e_v`, `a = Σx` and `b = Σ'x`, the pair variances are `σ²_uv = x·a` and `σ'²_uv = x·b`, and `x·b - x·a = (b-a)·K'(b-a) + a·(K-K')a ≥ 0` because `K'` is positive on contrasts and `K - K' = ∑ₜ κₜ wₜ wₜᵀ` with `κₜ ≥ 0` and `wₜ = e_{aₜ} - e_{bₜ}` for the two endpoints of deleted edge `t`.
6. Theorem 4(2). The ligation probabilities are those of a uniformly chosen `d_end`-subset of the `D` neighbours, including the case `d_end = 1`.

7. Royen's Gaussian correlation inequality, cited in the proof of Theorem 2(1), is proved here following Royen's covariance interpolation as presented by Latała and Matlak: reduction to finite systems of symmetric strips, then interpolation of the covariance between the two blocks. Instead of the multivariate gamma Laplace transform and its inversion, the proof tests the strip events against increasing polynomials in exponentials of squared projections, uses three independent copies of the law to show that the derivative along the interpolation is nonnegative, and orders the principal minors by a convexity argument. Singular Gaussian laws are covered directly.

Statement that takes a published result as a stated hypothesis:

- `KissingThree`: the kissing number of three-dimensional space is 12 (K. Schütte and B. L. van der Waerden, Math. Ann. 125 (1953)). Used by Theorem 5(1).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](LICENSE).
