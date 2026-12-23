-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.UniformOn

/-! # Definitions

All objects that the theorems of the paper speak about: configurations of `N` loci in `ℝ^d` and
contact probabilities, centered and isotropic Gaussian polymers, the `χ²` distributions, the
equilibrium pairwise Boltzmann family, the contact polytope, ligation with finitely many sticky
ends, estimators from `M` traces, and tests with their minimax sample counts.
-/

open MeasureTheory ProbabilityTheory Set

noncomputable section
namespace ChromatinGCI

/-! ## Contact bodies and correlation -/

section Bodies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A contact set: nonempty, closed, convex and symmetric about the origin. -/
@[expose] public def ContactBody (A : Set E) : Prop :=
  A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧ ∀ x ∈ A, -x ∈ A

variable [MeasurableSpace E]

/-- The distribution after multiplying by an independent positive scale. -/
@[expose] public def scaleMixture (ν : Measure (Ioi (0 : ℝ))) (μ : Measure E) : Measure E :=
  (ν.prod μ).map fun p => p.1.val • p.2

end Bodies

/-! ## The pairwise Boltzmann family (Theorems 1 and 5) -/

section Family

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

/-- Mean contact map `𝔼_ν[C]`. In the theorems `C` is measurable with values in `[0,1]`, so the
integrals converge. -/
@[expose] public def meanVec (ν : Measure X) (C : X → Fin m → ℝ) : Fin m → ℝ :=
  fun a => ∫ x, C x a ∂ν

/-- Realizable contact maps `𝒫(μ₀) = {𝔼_μ[C] : μ ≪ μ₀}` (over probability measures `μ`). -/
@[expose] public def realizable (μ₀ : Measure X) (C : X → Fin m → ℝ) : Set (Fin m → ℝ) :=
  {P | ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ ≪ μ₀ ∧ meanVec μ C = P}

/-- The tangent subspace `V` of the affine hull `𝒜 = P₀ + V` of `𝒫(μ₀)`. -/
@[expose] public def tangentSpace (μ₀ : Measure X) (C : X → Fin m → ℝ) :
    Submodule ℝ (Fin m → ℝ) :=
  (affineSpan ℝ (realizable μ₀ C)).direction

/-- The equilibrium pairwise Boltzmann law `p_J`, `dp_J/dμ₀ = exp(⟨J, C⟩) / Z(J)`. For a
probability measure `μ₀` and measurable `C` with values in `[0,1]` the integral `Z(J)` is finite and
positive. -/
@[expose] public def pairFamily (μ₀ : Measure X) (C : X → Fin m → ℝ) (J : Fin m → ℝ) :
    Measure X :=
  μ₀.tilted fun x => ∑ a, J a * C x a

/-- Binary Kullback–Leibler divergence `d_KL(p ‖ q)` (in nats), for `p ∈ [0,1]` and `q ∈ (0,1)`, with
`0 log 0 = 0`. It is also right, with the value `0`, for `p = q = 0` and `p = q = 1`. -/
@[expose] public def binKL (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- Covariance matrix `Cov_ν(C)_{ab} = 𝔼_ν[C_a C_b] - 𝔼_ν[C_a] 𝔼_ν[C_b]`, for a probability measure `ν`
and measurable `C` with values in `[0,1]`. -/
@[expose] public def covMat (ν : Measure X) (C : X → Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b => (∫ x, C x a * C x b ∂ν) - (∫ x, C x a ∂ν) * ∫ x, C x b ∂ν

/-- Couplings incident to the anchor `a`: `𝒮_a = {δJ : δJ_e = 0 whenever a is not an endpoint
of the pair `e`}`, for coordinates labelled by pairs `edge e = (u, v)`. -/
@[expose] public def anchorCouplings {N : ℕ} (edge : Fin m → Fin N × Fin N) (a : Fin N) :
    Submodule ℝ (Fin m → ℝ) where
  carrier := {δ | ∀ e, a ≠ (edge e).1 → a ≠ (edge e).2 → δ e = 0}
  add_mem' := fun hx hy e h1 h2 =>
    (congrArg₂ (· + ·) (hx e h1 h2) (hy e h1 h2)).trans (add_zero 0)
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ hx e h1 h2 => (congrArg (c * ·) (hx e h1 h2)).trans (mul_zero c)

end Family

/-! ## Polymers, contacts and `χ²` quantiles -/

/-- Physical space `ℝ^d`. -/
public abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Configurations `𝐫 = (𝐫_1, …, 𝐫_N) ∈ (ℝ^d)^N` of `N` loci. -/
public abbrev Config (N d : ℕ) := Fin N → Space d

variable {N d : ℕ}

/-- The contact event of the pair `(i, j)` for a contact set `B ⊆ ℝ^d`: `𝐫_i - 𝐫_j ∈ B`. -/
@[expose] public def contactEvent (i j : Fin N) (B : Set (Space d)) : Set (Config N d) :=
  {r | r i - r j ∈ B}

/-- The ball contact event `E_ij = {𝐫 : ‖𝐫_i - 𝐫_j‖₂ ≤ R}`. -/
@[expose] public def ballEvent (i j : Fin N) (R : ℝ) : Set (Config N d) :=
  {r | ‖r i - r j‖ ≤ R}

/-- Pairwise contact probability `P_ij = μ(E_ij)`. -/
@[expose] public def pairProb (μ : Measure (Config N d)) (i j : Fin N) (R : ℝ) : ℝ :=
  μ.real (ballEvent i j R)

/-- Open-wedge contact probability hinged at `j`: `P_{j;ik} = μ(E_ij ∩ E_jk)`. -/
@[expose] public def wedgeProb (μ : Measure (Config N d)) (i j k : Fin N) (Rij Rjk : ℝ) : ℝ :=
  μ.real (ballEvent i j Rij ∩ ballEvent j k Rjk)

/-- Three-way clique probability `P_ijk = μ(E_ij ∩ E_jk ∩ E_ik)`. -/
@[expose] public def cliqueProb (μ : Measure (Config N d)) (i j k : Fin N) (Rij Rjk Rik : ℝ) :
    ℝ :=
  μ.real (ballEvent i j Rij ∩ ballEvent j k Rjk ∩ ballEvent i k Rik)

/-- Open-wedge cooperativity ratio `𝒬_{j;ik} = P_{j;ik} / (P_ij P_jk)`, for `P_ij, P_jk > 0`. -/
@[expose] public def coop (μ : Measure (Config N d)) (i j k : Fin N) (Rij Rjk : ℝ) : ℝ :=
  wedgeProb μ i j k Rij Rjk / (pairProb μ i j Rij * pairProb μ j k Rjk)

/-- The difference vector `𝐱 = (𝐫_m - 𝐫_0)_m`. Its entry `m = 0` is identically zero, so `𝐱`
is centered Gaussian exactly when the paper's `(N-1)d`-dimensional vector
`(𝐫_2 - 𝐫_1, …, 𝐫_N - 𝐫_1)` is. -/
@[expose] public def diffVec [NeZero N] (r : Config N d) : Config N d := fun m => r m - r 0

/-- A centered Gaussian law: Gaussian, with mean zero. -/
@[expose] public def IsCenteredGaussian (γ : Measure (Config N d)) : Prop :=
  IsGaussian γ ∧ ∫ x, x ∂γ = 0

/-- **Royen's Gaussian correlation inequality** [Roy14; LM17], in the two-set form of
Eskenazis, Nayar and Tkocz (arXiv:1611.04921, Theorem 15, display (25)): for every centered
Gaussian measure `γ` on `ℝⁿ` and all symmetric convex sets `K, L ⊆ ℝⁿ`,
`γ(K ∩ L) ≥ γ(K) γ(L)`. Stated here only for nonempty closed sets. -/
@[expose] public def RoyenGCI : Prop :=
  ∀ (n : ℕ) (γ : Measure (EuclideanSpace ℝ (Fin n))), IsGaussian γ → ∫ x, x ∂γ = 0 →
    ∀ K L : Set (EuclideanSpace ℝ (Fin n)), ContactBody K → ContactBody L →
      γ.real K * γ.real L ≤ γ.real (K ∩ L)

/-- **The kissing number of `ℝ³` is at most `12`** [SVW53]: at most `12` points of the unit sphere
of `ℝ³` have pairwise (chord) distances at least `1`. -/
@[expose] public def KissingThree : Prop :=
  ∀ s : Finset (Space 3), (∀ x ∈ s, ‖x‖ = 1) → (∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ ‖x - y‖) →
    s.card ≤ 12

/-- The `χ²_d` distribution function: `F_{χ²_d}(x) = ℙ(‖Z‖² ≤ x)` for `Z` standard Gaussian
in `ℝ^d` (the sum of the squares of `d` independent standard normals). -/
@[expose] public def chiSqCDF (d : ℕ) (x : ℝ) : ℝ :=
  (stdGaussian (Space d)).real {z | ‖z‖ ^ 2 ≤ x}

/-- `μ` is the centered isotropic `d`-dimensional Gaussian polymer law `𝒩(0, Σ ⊗ I_d)`:
a Gaussian law on configurations with mean zero and `E[(𝐫_i)_a (𝐫_j)_b] = Σ_ij δ_ab`. -/
@[expose] public def IsIsoGaussian (μ : Measure (Config N d)) (S : Matrix (Fin N) (Fin N) ℝ) :
    Prop :=
  IsGaussian μ ∧ (∫ r, r ∂μ) = 0 ∧
    ∀ (i j : Fin N) (a b : Fin d), ∫ r, (r i) a * (r j) b ∂μ = if a = b then S i j else 0

/-- Variance of each coordinate of a pair difference: `σ²_ij = Σ_ii + Σ_jj - 2 Σ_ij`, for symmetric
`Σ`. -/
@[expose] public def pairVar (S : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) : ℝ :=
  S i i + S j j - 2 * S i j

/-- The centering projection `H = I_N - (1/N) 𝟏𝟏ᵀ` onto `𝟏^⊥`, for `N ≥ 1`. -/
@[expose] public def centering (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - Matrix.of fun _ _ => (1 : ℝ) / N

/-- The `χ²`-quantile distance matrix `D(P)`: `D_ij = [F_{χ²_d}^{-1}(P_ij)]^{-1}` off the
diagonal and `D_ii = 0`, written through quantile values `q_ij = F_{χ²_d}^{-1}(P_ij) > 0`. -/
@[expose] public def quantileDist (q : Fin N → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if i = j then 0 else (q i j)⁻¹

/-- The double-centered matrix `G = -½ H D H`. -/
@[expose] public def doubleCenter (D : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  -(1 / 2 : ℝ) • (centering N * D * centering N)

/-- `λ_min^⊥(A) = inf {uᵀ A u : u ⊥ 𝟏, ‖u‖₂ = 1}`, for `N ≥ 2`. (For `N ≤ 1` there is no such `u`.) -/
@[expose] public def lamMinPerp (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ⨅ u : {u : Fin N → ℝ // ∑ i, u i = 0 ∧ ∑ i, u i ^ 2 = 1}, u.1 ⬝ᵥ A.mulVec u.1

/-- Contact vector of a configuration at cutoff `R`: `(𝟏{‖𝐫_i - 𝐫_j‖₂ ≤ R})_{i,j}`. -/
@[expose] public def contactVec (R : ℝ) (r : Config N d) : Fin N → Fin N → ℝ :=
  fun i j => if ‖r i - r j‖ ≤ R then 1 else 0

/-- The contact polytope for a cutoff `R > 0`, on which it does not depend: `𝒰_d(N) = conv {contact vectors of configurations in ℝ^d}`,
in pair coordinates `(i, j)` (the diagonal and the entries `j < i` repeat fixed data). -/
@[expose] public def contactPolytope (N d : ℕ) (R : ℝ) : Set (Fin N → Fin N → ℝ) :=
  convexHull ℝ (range (contactVec (N := N) (d := d) R))

/-- The cube `[0,1]^{N choose 2}` in the same pair coordinates. -/
@[expose] public def contactCube (N : ℕ) : Set (Fin N → Fin N → ℝ) :=
  {P | (∀ i j, P i j = P j i) ∧ (∀ i, P i i = 1) ∧ ∀ i j, P i j ∈ Icc (0 : ℝ) 1}

/-- The collinear landmarks `𝛍_1 = (-L,0,0)`, `𝛍_2 = 0`, `𝛍_3 = (+L,0,0)` (loci `0, 1, 2`). -/
@[expose] public def landmark (L : ℝ) : Fin 3 → Space 3 :=
  ![EuclideanSpace.single 0 (-L), 0, EuclideanSpace.single 0 L]

/-- The tethered law: `𝐫_m = 𝛍_m + ε 𝐳_m` with `𝐳_m` i.i.d. standard Gaussian in `ℝ³`. -/
@[expose] public def tetherLaw (L ε : ℝ) : Measure (Config 3 3) :=
  (Measure.pi fun _ : Fin 3 => stdGaussian (Space 3)).map fun z m => landmark L m + ε • z m

/-! ## The Gaussian three-way manifold (Theorem 2(3)) -/

/-- The `χ²_d` quantile `F_{χ²_d}^{-1}(p)`: the least `q ≥ 0` with `F_{χ²_d}(q) ≥ p`. For `d ≥ 1`
and `p ∈ (0,1)` it is the only solution of `F_{χ²_d}(q) = p` (`chiSq_quantile_function`). For other `p`
the value is `0` and has no meaning. -/
@[expose] public def chiSqInv (d : ℕ) (p : ℝ) : ℝ := sInf {q : ℝ | 0 ≤ q ∧ p ≤ chiSqCDF d q}

/-- The `χ²_d` density `f_{χ²_d}(t) = t^{d/2-1} e^{-t/2} / (2^{d/2} Γ(d/2))`, for `d ≥ 1` and `t > 0`. -/
@[expose] public def chiSqPDF (d : ℕ) (t : ℝ) : ℝ :=
  t ^ ((d : ℝ) / 2 - 1) * Real.exp (-t / 2) / (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2))

/-- The noncentral `χ'²_d(λ)` distribution function: `ℙ(‖Z + m‖² ≤ x)` for `Z` standard Gaussian in
`ℝ^d` and a mean `m` with `‖m‖² = λ`, here the vector with all entries `√(λ/d)`, for `d ≥ 1` and
`λ ≥ 0`. -/
@[expose] public def ncChiSqCDF (d : ℕ) (lam x : ℝ) : ℝ :=
  (stdGaussian (Space d)).real {z | ‖z + WithLp.toLp 2 (fun _ => √(lam / d))‖ ^ 2 ≤ x}

/-- `P^{Gauss}_{j;ik}(a, b; ρ) = ℙ(‖u‖ ≤ a, ‖v‖ ≤ b)` for standard Gaussian vectors `u, v` in `ℝ^d`
with `Cov(u, v) = ρ I_d`, written as `v = ρ u + √(1-ρ²) w` with `w` independent of `u`, for
`|ρ| ≤ 1`. -/
@[expose] public def wedgeGauss (d : ℕ) (a b ρ : ℝ) : ℝ :=
  ((stdGaussian (Space d)).prod (stdGaussian (Space d))).real
    {p | ‖p.1‖ ≤ a ∧ ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ ≤ b}

/-- `P^{Gauss}_{ijk}`, the clique probability: in addition `‖u/a - v/b‖ ≤ 1`. For `a, b > 0`, `|ρ| ≤ 1`. -/
@[expose] public def cliqueGauss (d : ℕ) (a b ρ : ℝ) : ℝ :=
  ((stdGaussian (Space d)).prod (stdGaussian (Space d))).real
    {p | ‖p.1‖ ≤ a ∧ ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ ≤ b ∧
      ‖a⁻¹ • p.1 - b⁻¹ • (ρ • p.1 + √(1 - ρ ^ 2) • p.2)‖ ≤ 1}

/-- The Law-of-Cosines number `ρ = (a⁻² + b⁻² - c⁻²) / (2 a⁻¹ b⁻¹)`, for `a, b, c > 0`. It is a correlation if it
lies in `[-1, 1]`. -/
@[expose] public def cosineRho (a b c : ℝ) : ℝ :=
  (a⁻¹ ^ 2 + b⁻¹ ^ 2 - c⁻¹ ^ 2) / (2 * a⁻¹ * b⁻¹)

/-- `a = √(F_{χ²_d}^{-1}(p))`, for `p ∈ (0,1)`. -/
@[expose] public def pairRadius (d : ℕ) (p : ℝ) : ℝ := √(chiSqInv d p)

/-- The number `ρ` that three pair probabilities `(P_ij, P_jk, P_ik)` in `(0,1)` fix at the vertex `j`.
It is a correlation if it lies in `[-1, 1]`. -/
@[expose] public def pairRho (d : ℕ) (pij pjk pik : ℝ) : ℝ :=
  cosineRho (pairRadius d pij) (pairRadius d pjk) (pairRadius d pik)

/-- `𝒬^{Gauss}`, the open-wedge cooperativity that the pair probabilities `(P_ij, P_jk, P_ik)`
imply for an isotropic Gaussian polymer. They are in `(0,1)`, and their `ρ` is in `[-1,1]`. -/
@[expose] public def coopGauss (d : ℕ) (pij pjk pik : ℝ) : ℝ :=
  wedgeGauss d (pairRadius d pij) (pairRadius d pjk) (pairRho d pij pjk pik) / (pij * pjk)

/-- The area `ω_d` of the unit sphere `S^{d-1}` of `ℝ^d`, `d ≥ 1`. -/
@[expose] public def sphereArea (d : ℕ) : ℝ := (volume : Measure (Space d)).toSphere.real univ

/-- `z_min(r, s) = max(-1, min(1, ((r/a)² + (s/b)² - 1) / (2 (r/a) (s/b))))`, for
`a, b, r, s > 0`. -/
@[expose] public def zMin (a b r s : ℝ) : ℝ :=
  max (-1) (min 1 (((r / a) ^ 2 + (s / b) ^ 2 - 1) / (2 * (r / a) * (s / b))))

/-! ## The plug-in spectral diagnostic (Theorem 3) and ligation (Theorem 4(2)) -/

/-- `D(P)` and `G(P) = -½ H D(P) H` for a matrix `P` of pair probabilities, where
`D_ij = [F_{χ²_d}^{-1}(P_ij)]^{-1}` for `i ≠ j` and `D_ii = 0`. The entries `P_ij`, `i ≠ j`, are in
`(0,1)`. -/
@[expose] public def edmGram (d : ℕ) (P : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  doubleCenter (quantileDist fun i j => chiSqInv d (P i j))

open Classical in
/-- The number of observations among `x_1, …, x_M` that lie in `A`. -/
@[expose] public def count {X : Type*} {M : ℕ} (x : Fin M → X) (A : Set X) : ℕ :=
  (Finset.univ.filter fun m => x m ∈ A).card

/-- The matrix of empirical pair frequencies `P̂_ij` in `M ≥ 1` observations, each clipped to
`[δ, 1 - δ]`, for `δ ≤ 1/2`. -/
@[expose] public def clippedFreq (R δ : ℝ) {M : ℕ} (x : Fin M → Config N d) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => max δ (min (count x (ballEvent i j R) / M) (1 - δ))

open Classical in
/-- The contact neighbourhood `N_j(𝐫)`: all loci `i ≠ j` with `‖𝐫_i - 𝐫_j‖₂ ≤ R`. -/
@[expose] public def neighbours (R : ℝ) (r : Config N d) (j : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun i => i ≠ j ∧ r ∈ ballEvent i j R

/-- The probability that a fragment ligates to every locus of `s`, when it ligates to
`min(d_end, |Nb|)` distinct neighbours, drawn uniformly without replacement from `Nb`. -/
@[expose] public def ligProb (dEnd : ℕ) (Nb s : Finset (Fin N)) : ℝ :=
  ((Finset.powersetCard (min dEnd Nb.card) Nb).filter fun t => s ⊆ t).card /
    (Finset.powersetCard (min dEnd Nb.card) Nb).card

/-! ## Estimators from traces (Theorem 6(1)) -/

/-- An observed trace: a conformation and, for every locus, whether it was detected. -/
public abbrev Trace (N d : ℕ) := Config N d × (Fin N → Bool)

/-- The three loci of a triplet `t = (i, j, k)` (flank, hinge, flank) are all detected. -/
@[expose] public def detected (t : Fin 3 → Fin N) : Set (Trace N d) := {x | ∀ s, x.2 (t s) = true}

/-- Frequency of the event `A` among those traces in which the triplet `t` is detected (`0` if there is
no such trace). -/
@[expose] public def caseFreq {M : ℕ} (x : Fin M → Trace N d) (t : Fin 3 → Fin N)
    (A : Set (Config N d)) : ℝ :=
  count x (detected t ∩ Prod.fst ⁻¹' A) / count x (detected t)

/-- The events `E_ij`, `E_jk`, `E_ik` of a triplet `t = (i, j, k)`, at cutoff `R`. -/
@[expose] public def tripletEvent (R : ℝ) (t : Fin 3 → Fin N) : Fin 3 → Set (Config N d) :=
  ![ballEvent (t 0) (t 1) R, ballEvent (t 1) (t 2) R, ballEvent (t 0) (t 2) R]

/-- `log 𝒬̂_{j;ik} = log(P̂_{j;ik} / (P̂_ij P̂_jk))`, for `P̂_{j;ik} > 0`. For samples with `P̂_{j;ik} = 0` the
value is `0`, a convention. -/
@[expose] public def logCoopHat (R : ℝ) (t : Fin 3 → Fin N) {M : ℕ} (x : Fin M → Trace N d) : ℝ :=
  Real.log (caseFreq x t (tripletEvent R t 0 ∩ tripletEvent R t 1) /
    (caseFreq x t (tripletEvent R t 0) * caseFreq x t (tripletEvent R t 1)))

/-- `D̂_{j;ik} = P̂_{j;ik} - P̂_ij P̂_jk`. -/
@[expose] public def excessHat (R : ℝ) (t : Fin 3 → Fin N) {M : ℕ} (x : Fin M → Trace N d) : ℝ :=
  caseFreq x t (tripletEvent R t 0 ∩ tripletEvent R t 1) -
    caseFreq x t (tripletEvent R t 0) * caseFreq x t (tripletEvent R t 1)

/-- `log 𝒬^{Gauss}(P̂)` at the empirical pair frequencies of the triplet, for samples on which the
estimators are defined (`EstimatesDefined`). -/
@[expose] public def logGaussHat (R : ℝ) (t : Fin 3 → Fin N) {M : ℕ} (x : Fin M → Trace N d) : ℝ :=
  Real.log (coopGauss d (caseFreq x t (tripletEvent R t 0)) (caseFreq x t (tripletEvent R t 1))
    (caseFreq x t (tripletEvent R t 2)))

/-- The estimators of a triplet are defined on the sample `x`: the empirical pair frequencies lie
in `(0, 1)`, `P̂_{j;ik} > 0`, and the correlation `ρ` that they fix has `|ρ| < 1`. -/
@[expose] public def EstimatesDefined (R : ℝ) (t : Fin 3 → Fin N) {M : ℕ} (x : Fin M → Trace N d) :
    Prop :=
  (∀ l, caseFreq x t (tripletEvent R t l) ∈ Ioo (0 : ℝ) 1) ∧
    0 < caseFreq x t (tripletEvent R t 0 ∩ tripletEvent R t 1) ∧
    |pairRho d (caseFreq x t (tripletEvent R t 0)) (caseFreq x t (tripletEvent R t 1))
      (caseFreq x t (tripletEvent R t 2))| < 1

/-- The statistics `(log 𝒬̂, log 𝒬̂ - log 𝒬^{Gauss}(P̂))` of all triplets `t` of a finite family. -/
@[expose] public def jointStat {ι : Type*} [Fintype ι] (R : ℝ) (t : ι → Fin 3 → Fin N) {M : ℕ}
    (x : Fin M → Trace N d) : EuclideanSpace ℝ (ι × Bool) :=
  WithLp.toLp 2 fun s => logCoopHat R (t s.1) x - if s.2 then logGaussHat R (t s.1) x else 0

/-- The bootstrap law of `√M (T(x*) - T(x))` given the data `x`: the resample `x*` draws `M` whole
traces from `x_1, …, x_M`, uniformly with replacement. -/
@[expose] public def bootLaw {X E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] {M : ℕ}
    (T : (Fin M → X) → E) (x : Fin M → X) : Measure E :=
  (uniformOn (univ : Set (Fin M → Fin M))).map fun I => √(M : ℝ) • (T (x ∘ I) - T x)

/-- The one-sided `p`-value of Fisher's exact test for a `2 × 2` table: the hypergeometric
probability, with both margins fixed, of a first cell of at most `n₁₁`. -/
@[expose] public def fisherP (n11 n10 n01 n00 : ℕ) : ℝ :=
  (∑ y ∈ Finset.range (n11 + 1), ((n11 + n10).choose y * (n01 + n00).choose (n11 + n01 - y) : ℝ)) /
    (n11 + n10 + n01 + n00).choose (n11 + n01)

/-- The noncentral hypergeometric law: the probability that the first cell of a `2 × 2` table is `y`,
given the sums `a`, `b` of the two rows and `s` of the first column, for the odds ratio `ω > 0`. Here
`y ≤ s ≤ a + b`. -/
@[expose] public def hyperProb (a b s : ℕ) (ω : ℝ) (y : ℕ) : ℝ :=
  (a.choose y * b.choose (s - y) : ℝ) * ω ^ y /
    ∑ z ∈ Finset.range (s + 1), (a.choose z * b.choose (s - z) : ℝ) * ω ^ z

/-- Fisher's `p`-value for the table of `(C_ij, C_jk)` over the traces that detect `t`. -/
@[expose] public def tripletP (R : ℝ) (t : Fin 3 → Fin N) {M : ℕ} (x : Fin M → Trace N d) : ℝ :=
  let A := tripletEvent (d := d) R t 0
  let B := tripletEvent (d := d) R t 1
  fisherP (count x (detected t ∩ Prod.fst ⁻¹' (A ∩ B))) (count x (detected t ∩ Prod.fst ⁻¹' (A \ B)))
    (count x (detected t ∩ Prod.fst ⁻¹' (B \ A))) (count x (detected t ∩ Prod.fst ⁻¹' (A ∪ B)ᶜ))

/-- The Benjamini–Yekutieli threshold `r q / (m H_m)`, `H_m = 1 + 1/2 + ⋯ + 1/m`, `m ≥ 1`. -/
@[expose] public def byLevel (m : ℕ) (q : ℝ) (r : ℕ) : ℝ :=
  r * q / (m * ∑ l ∈ Finset.range m, 1 / ((l : ℝ) + 1))

open Classical in
/-- The Benjamini–Yekutieli step-up procedure at level `q` for `p`-values `p_i`: with the largest
`r ≤ m` such that at least `r` of them are `≤ r q / (m H_m)`, it rejects exactly these. -/
@[expose] public def byReject {ι : Type*} [Fintype ι] (q : ℝ) (p : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i => p i ≤ byLevel (Fintype.card ι) q
    (Nat.findGreatest (fun r => r ≤ (Finset.univ.filter fun i' =>
      p i' ≤ byLevel (Fintype.card ι) q r).card) (Fintype.card ι))

open Classical in
/-- The false discovery proportion `V / max(R, 1)`: `R` hypotheses are rejected, and `V` of them are
true null hypotheses, those of the set `H₀`. -/
@[expose] public def falseProp {ι : Type*} [Fintype ι] (q : ℝ) (p : ι → ℝ) (H₀ : Finset ι) : ℝ :=
  ((byReject q p ∩ H₀).card : ℝ) / max ((byReject q p).card : ℝ) 1

/-! ## Tests and minimax sample counts (Theorem 6(2)) -/

/-- The composite null: polymers whose difference vector is centered Gaussian, or a centered
Gaussian vector times an independent positive scale. -/
@[expose] public def nullLaws (N d : ℕ) [NeZero N] : Set (Measure (Config N d)) :=
  {μ | IsProbabilityMeasure μ ∧ (IsCenteredGaussian (μ.map diffVec) ∨
    ∃ (ν : Measure (Ioi (0 : ℝ))) (γ : Measure (Config N d)), IsProbabilityMeasure ν ∧
      IsCenteredGaussian γ ∧ μ.map diffVec = scaleMixture ν γ)}

/-- The alternatives `ℋ₁(Δ)`: laws in which some triplet `(i, j, k)` of the family has
`P_ij, P_jk ∈ [p₀, 1 - p₀]` and `𝒬_{j;ik} ≤ 1 - Δ`, for `p₀ > 0`. -/
@[expose] public def altLaws {K : ℕ} (R p₀ Δ : ℝ) (t : Fin K → Fin 3 → Fin N) :
    Set (Measure (Config N d)) :=
  {μ | IsProbabilityMeasure μ ∧ ∃ s, pairProb μ (t s 0) (t s 1) R ∈ Icc p₀ (1 - p₀) ∧
    pairProb μ (t s 1) (t s 2) R ∈ Icc p₀ (1 - p₀) ∧ coop μ (t s 0) (t s 1) (t s 2) R R ≤ 1 - Δ}

/-- Some test `φ` (the probability to reject, given `M` independent observations) has at most `γ` as
the sum of its errors of first and second kind, for every pair of a null law and an alternative. -/
@[expose] public def Testable {X : Type*} [MeasurableSpace X] (H₀ H₁ : Set (Measure X)) (γ : ℝ)
    (M : ℕ) : Prop :=
  ∃ φ : (Fin M → X) → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧ ∀ μ₀ ∈ H₀, ∀ μ₁ ∈ H₁,
    (∫ x, φ x ∂Measure.pi fun _ => μ₀) + (∫ x, (1 - φ x) ∂Measure.pi fun _ => μ₁) ≤ γ

/-- The minimax sample count `M*`: the least number of observations with which `ℋ₀` and `ℋ₁` can be
told apart with error sum at most `γ` (`0` if no number suffices, which the lower bounds
of Theorem 6(2) exclude). -/
@[expose] public def minimaxCount {X : Type*} [MeasurableSpace X] (H₀ H₁ : Set (Measure X))
    (γ : ℝ) : ℕ :=
  sInf {M | Testable H₀ H₁ γ M}

end ChromatinGCI
