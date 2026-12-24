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
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Sym.Sym2

/-! # Definitions

All objects that the theorems of the paper speak about: configurations of `N` loci in `ℝ^d` and
contact probabilities, centered and isotropic Gaussian polymers, the `χ²` distributions, the
equilibrium pairwise Boltzmann family, the contact polytope, ligation with finitely many sticky
ends, estimators from `M` traces, and tests with their minimax sample counts.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ChromatinGCI

/-! ## Contact bodies and correlation -/
section Bodies
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- A contact set: nonempty, closed, convex and symmetric about the origin. -/
def ContactBody (A : Set E) : Prop := A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧ ∀ x ∈ A, -x ∈ A
variable [MeasurableSpace E]
/-- The distribution after multiplying by an independent positive scale. -/
def scaleMixture (ν : Measure (Ioi (0 : ℝ))) (μ : Measure E) : Measure E := (ν.prod μ).map fun p => p.1.val • p.2
end Bodies

/-! ## The pairwise Boltzmann family (Theorems 1 and 5) -/
section Family
variable {X : Type*} [MeasurableSpace X] {m : ℕ}
/-- Mean contact map `𝔼_ν[C]`. In the theorems `C` is measurable with values in `[0,1]`, so the integrals converge. -/
def meanVec (ν : Measure X) (C : X → Fin m → ℝ) : Fin m → ℝ := fun a => ∫ x, C x a ∂ν
/-- Realizable contact maps `𝒫(μ₀) = {𝔼_μ[C] : μ ≪ μ₀}` (over probability measures `μ`). -/
def realizable (μ₀ : Measure X) (C : X → Fin m → ℝ) : Set (Fin m → ℝ) :=
  {P | ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ ≪ μ₀ ∧ meanVec μ C = P}
/-- The tangent subspace `V` of the affine hull `𝒜 = P₀ + V` of `𝒫(μ₀)`. -/
def tangentSpace (μ₀ : Measure X) (C : X → Fin m → ℝ) : Submodule ℝ (Fin m → ℝ) :=
  (affineSpan ℝ (realizable μ₀ C)).direction
/-- The equilibrium pairwise Boltzmann law `p_J`, `dp_J/dμ₀ = exp(⟨J, C⟩) / Z(J)`. For a probability measure `μ₀` and
measurable `C` with values in `[0,1]` the integral `Z(J)` is finite and positive. -/
def pairFamily (μ₀ : Measure X) (C : X → Fin m → ℝ) (J : Fin m → ℝ) : Measure X := μ₀.tilted fun x => ∑ a, J a * C x a
/-- Binary Kullback–Leibler divergence `d_KL(p ‖ q)` (in nats), for `p ∈ [0,1]` and `q ∈ (0,1)`, with `0 log 0 = 0`.
It is also right, with the value `0`, for `p = q = 0` and `p = q = 1`. -/
def binKL (p q : ℝ) : ℝ := p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))
/-- Covariance matrix `Cov_ν(C)_{ab} = 𝔼_ν[C_a C_b] - 𝔼_ν[C_a] 𝔼_ν[C_b]`, for a probability measure `ν` and measurable
`C` with values in `[0,1]`. -/
def covMat (ν : Measure X) (C : X → Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b => (∫ x, C x a * C x b ∂ν) - (∫ x, C x a ∂ν) * ∫ x, C x b ∂ν
/-- Couplings incident to the anchor `a`: `𝒮_a = {δJ : δJ_e = 0 whenever a is not an endpoint of the pair `e`}`, for
coordinates labelled by pairs `edge e = (u, v)`. -/
def anchorCouplings {N : ℕ} (edge : Fin m → Fin N × Fin N) (a : Fin N) : Submodule ℝ (Fin m → ℝ) where
  carrier := {δ | ∀ e, a ≠ (edge e).1 → a ≠ (edge e).2 → δ e = 0}
  add_mem' := fun hx hy e h1 h2 => (congrArg₂ (· + ·) (hx e h1 h2) (hy e h1 h2)).trans (add_zero 0)
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ hx e h1 h2 => (congrArg (c * ·) (hx e h1 h2)).trans (mul_zero c)
end Family

/-! ## Polymers, contacts and `χ²` quantiles -/
/-- Physical space `ℝ^d`. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
/-- Configurations `𝐫 = (𝐫_1, …, 𝐫_N) ∈ (ℝ^d)^N` of `N` loci. -/
abbrev Config (N d : ℕ) := Fin N → Space d
variable {N d : ℕ}
/-- The contact event of the pair `(i, j)` for a contact set `B ⊆ ℝ^d`: `𝐫_i - 𝐫_j ∈ B`. -/
def contactEvent (i j : Fin N) (B : Set (Space d)) : Set (Config N d) := {r | r i - r j ∈ B}
/-- The ball contact event `E_ij = {𝐫 : ‖𝐫_i - 𝐫_j‖₂ ≤ R}`. -/
def ballEvent (i j : Fin N) (R : ℝ) : Set (Config N d) := {r | ‖r i - r j‖ ≤ R}
/-- Pairwise contact probability `P_ij = μ(E_ij)`. -/
def pairProb (μ : Measure (Config N d)) (i j : Fin N) (R : ℝ) : ℝ := μ.real (ballEvent i j R)
/-- Open-wedge contact probability hinged at `j`: `P_{j;ik} = μ(E_ij ∩ E_jk)`. -/
def wedgeProb (μ : Measure (Config N d)) (i j k : Fin N) (Rij Rjk : ℝ) : ℝ :=
  μ.real (ballEvent i j Rij ∩ ballEvent j k Rjk)
/-- Three-way clique probability `P_ijk = μ(E_ij ∩ E_jk ∩ E_ik)`. -/
def cliqueProb (μ : Measure (Config N d)) (i j k : Fin N) (Rij Rjk Rik : ℝ) : ℝ :=
  μ.real (ballEvent i j Rij ∩ ballEvent j k Rjk ∩ ballEvent i k Rik)
/-- Open-wedge cooperativity ratio `𝒬_{j;ik} = P_{j;ik} / (P_ij P_jk)`, for `P_ij, P_jk > 0`. -/
def coop (μ : Measure (Config N d)) (i j k : Fin N) (Rij Rjk : ℝ) : ℝ :=
  wedgeProb μ i j k Rij Rjk / (pairProb μ i j Rij * pairProb μ j k Rjk)
/-- The difference vector `𝐱 = (𝐫_m - 𝐫_0)_m`. Its entry `m = 0` is identically zero, so `𝐱` is centered Gaussian
exactly when the paper's `(N-1)d`-dimensional vector `(𝐫_2 - 𝐫_1, …, 𝐫_N - 𝐫_1)` is. -/
def diffVec [NeZero N] (r : Config N d) : Config N d := fun m => r m - r 0
/-- A centered Gaussian law: Gaussian, with mean zero. -/
def IsCenteredGaussian (γ : Measure (Config N d)) : Prop := IsGaussian γ ∧ ∫ x, x ∂γ = 0
/-- **Royen's Gaussian correlation inequality** [Roy14; LM17], in the two-set form of Eskenazis, Nayar and Tkocz
(arXiv:1611.04921, Theorem 15, display (25)): for every centered Gaussian measure `γ` on `ℝⁿ` and all symmetric convex
sets `K, L ⊆ ℝⁿ`, `γ(K ∩ L) ≥ γ(K) γ(L)`. Stated here only for nonempty closed sets. -/
def RoyenGCI : Prop := ∀ (n : ℕ) (γ : Measure (EuclideanSpace ℝ (Fin n))), IsGaussian γ → ∫ x, x ∂γ = 0 →
    ∀ K L : Set (EuclideanSpace ℝ (Fin n)), ContactBody K → ContactBody L → γ.real K * γ.real L ≤ γ.real (K ∩ L)
/-- **The kissing number of `ℝ³` is at most `12`** [SVW53]: at most `12` points of the unit sphere of `ℝ³` have pairwise
(chord) distances at least `1`. -/
def KissingThree : Prop := ∀ s : Finset (Space 3), (∀ x ∈ s, ‖x‖ = 1) → (∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ ‖x - y‖) →
    s.card ≤ 12
/-- The `χ²_d` distribution function: `F_{χ²_d}(x) = ℙ(‖Z‖² ≤ x)` for `Z` standard Gaussian in `ℝ^d` (the sum of the
squares of `d` independent standard normals). -/
def chiSqCDF (d : ℕ) (x : ℝ) : ℝ := (stdGaussian (Space d)).real {z | ‖z‖ ^ 2 ≤ x}
/-- `μ` is the centered isotropic `d`-dimensional Gaussian polymer law `𝒩(0, Σ ⊗ I_d)`: a Gaussian law on
configurations with mean zero and `E[(𝐫_i)_a (𝐫_j)_b] = Σ_ij δ_ab`. -/
def IsIsoGaussian (μ : Measure (Config N d)) (S : Matrix (Fin N) (Fin N) ℝ) : Prop := IsGaussian μ ∧ (∫ r, r ∂μ) = 0 ∧
    ∀ (i j : Fin N) (a b : Fin d), ∫ r, (r i) a * (r j) b ∂μ = if a = b then S i j else 0
/-- Variance of each coordinate of a pair difference: `σ²_ij = Σ_ii + Σ_jj - 2 Σ_ij`, for symmetric `Σ`. -/
def pairVar (S : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) : ℝ := S i i + S j j - 2 * S i j
/-- The centering projection `H = I_N - (1/N) 𝟏𝟏ᵀ` onto `𝟏^⊥`, for `N ≥ 1`. -/
def centering (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := 1 - Matrix.of fun _ _ => (1 : ℝ) / N
/-- The `χ²`-quantile distance matrix `D(P)`: `D_ij = [F_{χ²_d}^{-1}(P_ij)]^{-1}` off the diagonal and `D_ii = 0`,
written through quantile values `q_ij = F_{χ²_d}^{-1}(P_ij) > 0`. -/
def quantileDist (q : Fin N → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if i = j then 0 else (q i j)⁻¹
/-- The double-centered matrix `G = -½ H D H`. -/
def doubleCenter (D : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  -(1 / 2 : ℝ) • (centering N * D * centering N)
/-- `λ_min^⊥(A) = inf {uᵀ A u : u ⊥ 𝟏, ‖u‖₂ = 1}`, for `N ≥ 2`. (For `N ≤ 1` there is no such `u`.) -/
def lamMinPerp (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ⨅ u : {u : Fin N → ℝ // ∑ i, u i = 0 ∧ ∑ i, u i ^ 2 = 1}, u.1 ⬝ᵥ A.mulVec u.1
/-- Contact vector of a configuration at cutoff `R`: `(𝟏{‖𝐫_i - 𝐫_j‖₂ ≤ R})_{i,j}`. -/
def contactVec (R : ℝ) (r : Config N d) : Fin N → Fin N → ℝ := fun i j => if ‖r i - r j‖ ≤ R then 1 else 0
/-- The contact polytope for a cutoff `R > 0`, on which it does not depend:
`𝒰_d(N) = conv {contact vectors of configurations in ℝ^d}`, in pair coordinates `(i, j)` (the diagonal and the entries
`j < i` repeat fixed data). -/
def contactPolytope (N d : ℕ) (R : ℝ) : Set (Fin N → Fin N → ℝ) :=
  convexHull ℝ (range (contactVec (N := N) (d := d) R))
/-- The cube `[0,1]^{N choose 2}` in the same pair coordinates. -/
def contactCube (N : ℕ) : Set (Fin N → Fin N → ℝ) :=
  {P | (∀ i j, P i j = P j i) ∧ (∀ i, P i i = 1) ∧ ∀ i j, P i j ∈ Icc (0 : ℝ) 1}
/-- The collinear landmarks `𝛍_1 = (-L,0,0)`, `𝛍_2 = 0`, `𝛍_3 = (+L,0,0)` (loci `0, 1, 2`). -/
def landmark (L : ℝ) : Fin 3 → Space 3 := ![EuclideanSpace.single 0 (-L), 0, EuclideanSpace.single 0 L]
/-- The tethered law: `𝐫_m = 𝛍_m + ε 𝐳_m` with `𝐳_m` i.i.d. standard Gaussian in `ℝ³`. -/
def tetherLaw (L ε : ℝ) : Measure (Config 3 3) :=
  (Measure.pi fun _ : Fin 3 => stdGaussian (Space 3)).map fun z m => landmark L m + ε • z m

/-! ## The Gaussian three-way manifold (Theorem 2(3)) -/
/-- The `χ²_d` quantile `F_{χ²_d}^{-1}(p)`: the least `q ≥ 0` with `F_{χ²_d}(q) ≥ p`. For `d ≥ 1` and `p ∈ (0,1)` it
is the only solution of `F_{χ²_d}(q) = p` (`chiSq_quantile_function`). For other `p` the value is `0` and has no
meaning. -/
def chiSqInv (d : ℕ) (p : ℝ) : ℝ := sInf {q : ℝ | 0 ≤ q ∧ p ≤ chiSqCDF d q}
/-- The `χ²_d` density `f_{χ²_d}(t) = t^{d/2-1} e^{-t/2} / (2^{d/2} Γ(d/2))`, for `d ≥ 1` and `t > 0`. -/
def chiSqPDF (d : ℕ) (t : ℝ) : ℝ :=
  t ^ ((d : ℝ) / 2 - 1) * Real.exp (-t / 2) / (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2))
/-- The noncentral `χ'²_d(λ)` distribution function: `ℙ(‖Z + m‖² ≤ x)` for `Z` standard Gaussian in `ℝ^d` and a mean
`m` with `‖m‖² = λ`, here the vector with all entries `√(λ/d)`, for `d ≥ 1` and `λ ≥ 0`. -/
def ncChiSqCDF (d : ℕ) (lam x : ℝ) : ℝ :=
  (stdGaussian (Space d)).real {z | ‖z + WithLp.toLp 2 (fun _ => √(lam / d))‖ ^ 2 ≤ x}
/-- `P^{Gauss}_{j;ik}(a, b; ρ) = ℙ(‖u‖ ≤ a, ‖v‖ ≤ b)` for standard Gaussian vectors `u, v` in `ℝ^d` with
`Cov(u, v) = ρ I_d`, written as `v = ρ u + √(1-ρ²) w` with `w` independent of `u`, for `|ρ| ≤ 1`. -/
def wedgeGauss (d : ℕ) (a b ρ : ℝ) : ℝ := ((stdGaussian (Space d)).prod (stdGaussian (Space d))).real
    {p | ‖p.1‖ ≤ a ∧ ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ ≤ b}
/-- `P^{Gauss}_{ijk}`, the clique probability: in addition `‖u/a - v/b‖ ≤ 1`. For `a, b > 0`, `|ρ| ≤ 1`. -/
def cliqueGauss (d : ℕ) (a b ρ : ℝ) : ℝ := ((stdGaussian (Space d)).prod (stdGaussian (Space d))).real
    {p | ‖p.1‖ ≤ a ∧ ‖ρ • p.1 + √(1 - ρ ^ 2) • p.2‖ ≤ b ∧ ‖a⁻¹ • p.1 - b⁻¹ • (ρ • p.1 + √(1 - ρ ^ 2) • p.2)‖ ≤ 1}
/-- The Law-of-Cosines number `ρ = (a⁻² + b⁻² - c⁻²) / (2 a⁻¹ b⁻¹)`, for `a, b, c > 0`. It is a correlation if it lies
in `[-1, 1]`. -/
def cosineRho (a b c : ℝ) : ℝ := (a⁻¹ ^ 2 + b⁻¹ ^ 2 - c⁻¹ ^ 2) / (2 * a⁻¹ * b⁻¹)
/-- `a = √(F_{χ²_d}^{-1}(p))`, for `p ∈ (0,1)`. -/
def pairRadius (d : ℕ) (p : ℝ) : ℝ := √(chiSqInv d p)
/-- The number `ρ` that three pair probabilities `(P_ij, P_jk, P_ik)` in `(0,1)` fix at the vertex `j`. It is a
correlation if it lies in `[-1, 1]`. -/
def pairRho (d : ℕ) (pij pjk pik : ℝ) : ℝ := cosineRho (pairRadius d pij) (pairRadius d pjk) (pairRadius d pik)
/-- `𝒬^{Gauss}`, the open-wedge cooperativity that the pair probabilities `(P_ij, P_jk, P_ik)` imply for an isotropic
Gaussian polymer. They are in `(0,1)`, and their `ρ` is in `[-1,1]`. -/
def coopGauss (d : ℕ) (pij pjk pik : ℝ) : ℝ :=
  wedgeGauss d (pairRadius d pij) (pairRadius d pjk) (pairRho d pij pjk pik) / (pij * pjk)
/-- The area `ω_d` of the unit sphere `S^{d-1}` of `ℝ^d`, `d ≥ 1`. -/
def sphereArea (d : ℕ) : ℝ := (volume : Measure (Space d)).toSphere.real univ
/-- `z_min(r, s) = max(-1, min(1, ((r/a)² + (s/b)² - 1) / (2 (r/a) (s/b))))`, for `a, b, r, s > 0`. -/
def zMin (a b r s : ℝ) : ℝ := max (-1) (min 1 (((r / a) ^ 2 + (s / b) ^ 2 - 1) / (2 * (r / a) * (s / b))))

/-! ## The plug-in spectral diagnostic (Theorem 3) and ligation (Theorem 4(2)) -/
/-- `D(P)` and `G(P) = -½ H D(P) H` for a matrix `P` of pair probabilities, where `D_ij = [F_{χ²_d}^{-1}(P_ij)]^{-1}`
for `i ≠ j` and `D_ii = 0`. The entries `P_ij`, `i ≠ j`, are in `(0,1)`. -/
def edmGram (d : ℕ) (P : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  doubleCenter (quantileDist fun i j => chiSqInv d (P i j))
open Classical in
/-- The number of observations among `x_1, …, x_M` that lie in `A`. -/
def count {X : Type*} {M : ℕ} (x : Fin M → X) (A : Set X) : ℕ := (Finset.univ.filter fun m => x m ∈ A).card
/-- The matrix of empirical pair frequencies `P̂_ij` in `M ≥ 1` observations, each clipped to `[δ, 1 - δ]`, for
`δ ≤ 1/2`. -/
def clippedFreq (R δ : ℝ) {M : ℕ} (x : Fin M → Config N d) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => max δ (min (count x (ballEvent i j R) / M) (1 - δ))
open Classical in
/-- The contact neighbourhood `N_j(𝐫)`: all loci `i ≠ j` with `‖𝐫_i - 𝐫_j‖₂ ≤ R`. -/
def neighbours (R : ℝ) (r : Config N d) (j : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun i => i ≠ j ∧ r ∈ ballEvent i j R
/-- The probability that a fragment ligates to every locus of `s`, when it ligates to `min(d_end, |Nb|)` distinct
neighbours, drawn uniformly without replacement from `Nb`. -/
def ligProb (dEnd : ℕ) (Nb s : Finset (Fin N)) : ℝ :=
  ((Finset.powersetCard (min dEnd Nb.card) Nb).filter fun t => s ⊆ t).card /
    (Finset.powersetCard (min dEnd Nb.card) Nb).card

/-! ## Estimators from traces (Theorem 6(1)) -/
/-- An observed trace: a conformation and, for every locus, whether it was detected. -/
abbrev Trace (N d : ℕ) := Config N d × (Fin N → Bool)
/-- The three loci of a triplet `t = (i, j, k)` (flank, hinge, flank) are all detected. -/
def detected (t : Fin 3 → Fin N) : Set (Trace N d) := {x | ∀ s, x.2 (t s) = true}
/-- Frequency of the event `A` among those traces in which the triplet `t` is detected (`0` if there is no such
trace). -/
def caseFreq {M : ℕ} (x : Fin M → Trace N d) (t : Fin 3 → Fin N) (A : Set (Config N d)) : ℝ :=
  count x (detected t ∩ Prod.fst ⁻¹' A) / count x (detected t)
/-- The events `E_ij`, `E_jk`, `E_ik` of a triplet `t = (i, j, k)`, at cutoff `R`. -/
def tripletEvent (R : ℝ) (t : Fin 3 → Fin N) : Fin 3 → Set (Config N d) :=
  ![ballEvent (t 0) (t 1) R, ballEvent (t 1) (t 2) R, ballEvent (t 0) (t 2) R]
/-- `log 𝒬̂_{j;ik} = log(P̂_{j;ik} / (P̂_ij P̂_jk))`, for `P̂_{j;ik} > 0`. For samples with `P̂_{j;ik} = 0` the value
is `0`, a convention. -/
def logCoopHat (R : ℝ) (t : Fin 3 → Fin N) {M : ℕ} (x : Fin M → Trace N d) : ℝ :=
  Real.log (caseFreq x t (tripletEvent R t 0 ∩ tripletEvent R t 1) /
    (caseFreq x t (tripletEvent R t 0) * caseFreq x t (tripletEvent R t 1)))
/-- `D̂_{j;ik} = P̂_{j;ik} - P̂_ij P̂_jk`. -/
def excessHat (R : ℝ) (t : Fin 3 → Fin N) {M : ℕ} (x : Fin M → Trace N d) : ℝ :=
  caseFreq x t (tripletEvent R t 0 ∩ tripletEvent R t 1) -
    caseFreq x t (tripletEvent R t 0) * caseFreq x t (tripletEvent R t 1)
/-- `log 𝒬^{Gauss}(P̂)` at the empirical pair frequencies of the triplet, for samples on which the estimators are
defined (`EstimatesDefined`). -/
def logGaussHat (R : ℝ) (t : Fin 3 → Fin N) {M : ℕ} (x : Fin M → Trace N d) : ℝ :=
  Real.log (coopGauss d (caseFreq x t (tripletEvent R t 0)) (caseFreq x t (tripletEvent R t 1))
    (caseFreq x t (tripletEvent R t 2)))
/-- The estimators of a triplet are defined on the sample `x`: the empirical pair frequencies lie in `(0, 1)`,
`P̂_{j;ik} > 0`, and the correlation `ρ` that they fix has `|ρ| < 1`. -/
def EstimatesDefined (R : ℝ) (t : Fin 3 → Fin N) {M : ℕ} (x : Fin M → Trace N d) : Prop :=
  (∀ l, caseFreq x t (tripletEvent R t l) ∈ Ioo (0 : ℝ) 1) ∧
    0 < caseFreq x t (tripletEvent R t 0 ∩ tripletEvent R t 1) ∧
    |pairRho d (caseFreq x t (tripletEvent R t 0)) (caseFreq x t (tripletEvent R t 1))
      (caseFreq x t (tripletEvent R t 2))| < 1
/-- The statistics `(log 𝒬̂, log 𝒬̂ - log 𝒬^{Gauss}(P̂))` of all triplets `t` of a finite family. -/
def jointStat {ι : Type*} [Fintype ι] (R : ℝ) (t : ι → Fin 3 → Fin N) {M : ℕ}
    (x : Fin M → Trace N d) : EuclideanSpace ℝ (ι × Bool) :=
  WithLp.toLp 2 fun s => logCoopHat R (t s.1) x - if s.2 then logGaussHat R (t s.1) x else 0
/-- The bootstrap law of `√M (T(x*) - T(x))` given the data `x`: the resample `x*` draws `M` whole traces from
`x_1, …, x_M`, uniformly with replacement. -/
def bootLaw {X E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] {M : ℕ}
    (T : (Fin M → X) → E) (x : Fin M → X) : Measure E :=
  (uniformOn (univ : Set (Fin M → Fin M))).map fun I => √(M : ℝ) • (T (x ∘ I) - T x)
/-- The one-sided `p`-value of Fisher's exact test for a `2 × 2` table: the hypergeometric probability, with both
margins fixed, of a first cell of at most `n₁₁`. -/
def fisherP (n11 n10 n01 n00 : ℕ) : ℝ :=
  (∑ y ∈ Finset.range (n11 + 1), ((n11 + n10).choose y * (n01 + n00).choose (n11 + n01 - y) : ℝ)) /
    (n11 + n10 + n01 + n00).choose (n11 + n01)
/-- The noncentral hypergeometric law: the probability that the first cell of a `2 × 2` table is `y`, given the sums
`a`, `b` of the two rows and `s` of the first column, for the odds ratio `ω > 0`. Here `y ≤ s ≤ a + b`. -/
def hyperProb (a b s : ℕ) (ω : ℝ) (y : ℕ) : ℝ := (a.choose y * b.choose (s - y) : ℝ) * ω ^ y /
    ∑ z ∈ Finset.range (s + 1), (a.choose z * b.choose (s - z) : ℝ) * ω ^ z
/-- Fisher's `p`-value for the table of `(C_ij, C_jk)` over the traces that detect `t`. -/
def tripletP (R : ℝ) (t : Fin 3 → Fin N) {M : ℕ} (x : Fin M → Trace N d) : ℝ :=
  let A := tripletEvent (d := d) R t 0
  let B := tripletEvent (d := d) R t 1
  fisherP (count x (detected t ∩ Prod.fst ⁻¹' (A ∩ B))) (count x (detected t ∩ Prod.fst ⁻¹' (A \ B)))
    (count x (detected t ∩ Prod.fst ⁻¹' (B \ A))) (count x (detected t ∩ Prod.fst ⁻¹' (A ∪ B)ᶜ))
/-- The Benjamini–Yekutieli threshold `r q / (m H_m)`, `H_m = 1 + 1/2 + ⋯ + 1/m`, `m ≥ 1`. -/
def byLevel (m : ℕ) (q : ℝ) (r : ℕ) : ℝ := r * q / (m * ∑ l ∈ Finset.range m, 1 / ((l : ℝ) + 1))
open Classical in
/-- The Benjamini–Yekutieli step-up procedure at level `q` for `p`-values `p_i`: with the largest `r ≤ m` such that at
least `r` of them are `≤ r q / (m H_m)`, it rejects exactly these. -/
def byReject {ι : Type*} [Fintype ι] (q : ℝ) (p : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i => p i ≤ byLevel (Fintype.card ι) q
    (Nat.findGreatest (fun r => r ≤ (Finset.univ.filter fun i' =>
      p i' ≤ byLevel (Fintype.card ι) q r).card) (Fintype.card ι))
open Classical in
/-- The false discovery proportion `V / max(R, 1)`: `R` hypotheses are rejected, and `V` of them are true null
hypotheses, those of the set `H₀`. -/
def falseProp {ι : Type*} [Fintype ι] (q : ℝ) (p : ι → ℝ) (H₀ : Finset ι) : ℝ :=
  ((byReject q p ∩ H₀).card : ℝ) / max ((byReject q p).card : ℝ) 1

/-! ## Tests and minimax sample counts (Theorem 6(2)) -/
/-- The composite null: polymers whose difference vector is centered Gaussian, or a centered Gaussian vector times an
independent positive scale. -/
def nullLaws (N d : ℕ) [NeZero N] : Set (Measure (Config N d)) :=
  {μ | IsProbabilityMeasure μ ∧ (IsCenteredGaussian (μ.map diffVec) ∨
    ∃ (ν : Measure (Ioi (0 : ℝ))) (γ : Measure (Config N d)), IsProbabilityMeasure ν ∧
      IsCenteredGaussian γ ∧ μ.map diffVec = scaleMixture ν γ)}
/-- The alternatives `ℋ₁(Δ)`: laws in which some triplet `(i, j, k)` of the family has `P_ij, P_jk ∈ [p₀, 1 - p₀]` and
`𝒬_{j;ik} ≤ 1 - Δ`, for `p₀ > 0`. -/
def altLaws {K : ℕ} (R p₀ Δ : ℝ) (t : Fin K → Fin 3 → Fin N) : Set (Measure (Config N d)) :=
  {μ | IsProbabilityMeasure μ ∧ ∃ s, pairProb μ (t s 0) (t s 1) R ∈ Icc p₀ (1 - p₀) ∧
    pairProb μ (t s 1) (t s 2) R ∈ Icc p₀ (1 - p₀) ∧ coop μ (t s 0) (t s 1) (t s 2) R R ≤ 1 - Δ}
/-- Some test `φ` (the probability to reject, given `M` independent observations) has at most `γ` as the sum of its
errors of first and second kind, for every pair of a null law and an alternative. -/
def Testable {X : Type*} [MeasurableSpace X] (H₀ H₁ : Set (Measure X)) (γ : ℝ) (M : ℕ) : Prop :=
  ∃ φ : (Fin M → X) → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧ ∀ μ₀ ∈ H₀, ∀ μ₁ ∈ H₁,
    (∫ x, φ x ∂Measure.pi fun _ => μ₀) + (∫ x, (1 - φ x) ∂Measure.pi fun _ => μ₁) ≤ γ
/-- The minimax sample count `M*`: the least number of observations with which `ℋ₀` and `ℋ₁` can be told apart with
error sum at most `γ` (`0` if no number suffices, which the lower bounds of Theorem 6(2) exclude). -/
def minimaxCount {X : Type*} [MeasurableSpace X] (H₀ H₁ : Set (Measure X)) (γ : ℝ) : ℕ :=
  sInf {M | Testable H₀ H₁ γ M}

/-! ## The compared theorems -/
open Filter Topology InformationTheory
open scoped BoundedContinuousFunction

/-! ## Standing setup -/
/-- The `χ²_d` quantile: for `d ≥ 1` every `p ∈ (0,1)` has exactly one positive quantile `F_{χ²_d}^{-1}(p) > 0`. -/
theorem chiSq_quantile_existsUnique {d : ℕ} (hd : 1 ≤ d) (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃! q : ℝ, 0 < q ∧ chiSqCDF d q = p := by sorry
/-- The quantile function `F_{χ²_d}^{-1}` of the definitions: for `p ∈ (0,1)` it is the only positive solution of
`F_{χ²_d}(q) = p`. -/
theorem chiSq_quantile_function {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    0 < chiSqInv d p ∧ chiSqCDF d (chiSqInv d p) = p ∧
      ∀ q : ℝ, 0 < q → chiSqCDF d q = p → q = chiSqInv d p := by sorry
/-- `f_{χ²_d}` is the density of the `χ²_d` law: `F_{χ²_d}(x) = ∫_0^x f_{χ²_d}(t) dt` for `x ≥ 0`, `d ≥ 1`. -/
theorem chiSq_density {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (chiSqPDF d) volume 0 x ∧ chiSqCDF d x = ∫ t in (0 : ℝ)..x, chiSqPDF d t := by sorry

/-! ## Theorem 1 (Interior pairwise Hi-C blindness) -/
/-- **Theorem 1(1).** Let `C` be measurable with values in `[0,1]^m`. For a contact map `P` in the relative interior
of the realizable set, there is a unique coupling vector `J* ∈ V` with `𝔼_{p_{J*}}[C] = P`. -/
theorem thm1_1_unique_twin {X : Type*} [MeasurableSpace X] {m : ℕ} (μ₀ : Measure X)
    [IsProbabilityMeasure μ₀] (C : X → Fin m → ℝ) (hC : Measurable C)
    (hC01 : ∀ x a, C x a ∈ Icc (0 : ℝ) 1) (P : Fin m → ℝ)
    (hP : P ∈ intrinsicInterior ℝ (realizable μ₀ C)) :
    ∃! J : Fin m → ℝ, J ∈ tangentSpace μ₀ C ∧ meanVec (pairFamily μ₀ C J) C = P := by sorry
/-- **Theorem 1(2).** Csiszár's Pythagorean identity: for every `μ ≪ μ₀` with `𝔼_μ[C] = P` and `D_KL(μ ‖ μ₀) < ∞`, and
every `p_J` in the family, if `𝔼_{p_{J*}}[C] = P`, `D_KL(μ ‖ p_J) = D_KL(μ ‖ p_{J*}) + D_KL(p_{J*} ‖ p_J)`. -/
theorem thm1_2_pythagoras {X : Type*} [MeasurableSpace X] {m : ℕ} (μ₀ : Measure X)
    [IsProbabilityMeasure μ₀] (C : X → Fin m → ℝ) (hC : Measurable C)
    (hC01 : ∀ x a, C x a ∈ Icc (0 : ℝ) 1) (P Jstar : Fin m → ℝ)
    (hJ : meanVec (pairFamily μ₀ C Jstar) C = P) (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : μ ≪ μ₀) (hμP : meanVec μ C = P) (hKL : klDiv μ μ₀ ≠ ⊤) (J : Fin m → ℝ) :
    klDiv μ (pairFamily μ₀ C J) =
      klDiv μ (pairFamily μ₀ C Jstar) + klDiv (pairFamily μ₀ C Jstar) (pairFamily μ₀ C J) := by sorry
/-- **Theorem 1(2), the minimizer.** `p_{J*}` uniquely minimizes `D_KL(μ ‖ μ₀)` among all ensembles `μ ≪ μ₀` sharing
the contact map `P` (competitors of infinite divergence included). -/
theorem thm1_2_unique_minimizer {X : Type*} [MeasurableSpace X] {m : ℕ} (μ₀ : Measure X)
    [IsProbabilityMeasure μ₀] (C : X → Fin m → ℝ) (hC : Measurable C)
    (hC01 : ∀ x a, C x a ∈ Icc (0 : ℝ) 1) (P Jstar : Fin m → ℝ)
    (hJ : meanVec (pairFamily μ₀ C Jstar) C = P) (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : μ ≪ μ₀) (hμP : meanVec μ C = P) :
    klDiv (pairFamily μ₀ C Jstar) μ₀ ≠ ⊤ ∧ klDiv (pairFamily μ₀ C Jstar) μ₀ ≤ klDiv μ μ₀ ∧
      (klDiv μ μ₀ = klDiv (pairFamily μ₀ C Jstar) μ₀ → μ = pairFamily μ₀ C Jstar) := by sorry
/-- **Remark after Theorem 1.** Absolute continuity and full support do not put the contact map into the relative
interior. Condition the uniform law `μ₀` on `[0, 1]` on the complement of a closed contact set `K` of positive measure
without inner points (a fat Cantor set). The conditioned law `μ` charges every open set that meets `(0, 1)`, but its
contact map is `0`, on the relative boundary of `𝒫(μ₀)`. -/
theorem remark1_boundary_example : ∃ K : Set ℝ, IsClosed K ∧ interior K = ∅ ∧
      let μ₀ : Measure ℝ := volume.restrict (Icc 0 1)
      let μ : Measure ℝ := μ₀[|Kᶜ]
      let C : ℝ → Fin 1 → ℝ := fun x _ => K.indicator 1 x
      IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure μ ∧ 0 < μ₀ K ∧ μ ≪ μ₀ ∧
        (∀ U : Set ℝ, IsOpen U → (U ∩ Ioo 0 1).Nonempty → 0 < μ U) ∧
        meanVec μ C = 0 ∧ meanVec μ C ∈ realizable μ₀ C ∧
        meanVec μ C ∉ intrinsicInterior ℝ (realizable μ₀ C) := by sorry
/-- **Remark after Theorem 1.** `P ∈ relint 𝒫(μ₀)` holds whenever `μ` and `μ₀` are mutually absolutely continuous. -/
theorem remark1_mutual_ac_relint {X : Type*} [MeasurableSpace X] {m : ℕ} (μ₀ : Measure X)
    [IsProbabilityMeasure μ₀] (C : X → Fin m → ℝ) (hC : Measurable C)
    (hC01 : ∀ x a, C x a ∈ Icc (0 : ℝ) 1) (μ : Measure X) [IsProbabilityMeasure μ]
    (h1 : μ ≪ μ₀) (h2 : μ₀ ≪ μ) :
    meanVec μ C ∈ intrinsicInterior ℝ (realizable μ₀ C) := by sorry
/-- **Remark after Theorem 1.** When `V = {0}`, every contact is `μ₀`-a.s. constant and `J* = 0 ∈ V`. -/
theorem remark1_V_trivial {X : Type*} [MeasurableSpace X] {m : ℕ} (μ₀ : Measure X)
    [IsProbabilityMeasure μ₀] (C : X → Fin m → ℝ) (hC : Measurable C)
    (hC01 : ∀ x a, C x a ∈ Icc (0 : ℝ) 1) (hV : tangentSpace μ₀ C = ⊥) :
    (∀ a, ∃ c : ℝ, ∀ᵐ x ∂μ₀, C x a = c) ∧ ∀ P ∈ realizable μ₀ C, meanVec (pairFamily μ₀ C 0) C = P := by sorry

/-! ## Theorem 2 (Universal Gaussian positive cooperativity) -/
/-- **Proof of Theorem 2(1): Royen's Gaussian correlation inequality** [Roy14; LM17]. For every centered Gaussian
measure `γ` on `ℝⁿ` and all nonempty closed symmetric convex sets `K, L`, `γ(K ∩ L) ≥ γ(K) γ(L)`. -/
theorem thm2_1_gaussian_correlation : RoyenGCI := by sorry
/-- **Theorem 2(1).** If the difference vector of the polymer is centered Gaussian, then for a finite family `S` of
nonempty closed convex symmetric contact sets and every partition `S = S₁ ⊔ S₂`,
`ℙ(⋂_S E_e) ≥ ℙ(⋂_{S₁} E_e) ℙ(⋂_{S₂} E_e) ≥ ∏_S ℙ(E_e)`. -/
theorem thm2_1_partition {N d : ℕ} [NeZero N] (μ : Measure (Config N d))
    [IsProbabilityMeasure μ] (hμ : IsCenteredGaussian (μ.map diffVec)) {ι : Type*}
    [DecidableEq ι] (edge : ι → Fin N × Fin N) (B : ι → Set (Space d))
    (hB : ∀ e, ContactBody (B e)) (S₁ S₂ : Finset ι) (hS : Disjoint S₁ S₂) :
    μ.real (⋂ e ∈ S₁, contactEvent (edge e).1 (edge e).2 (B e)) *
        μ.real (⋂ e ∈ S₂, contactEvent (edge e).1 (edge e).2 (B e)) ≤
      μ.real (⋂ e ∈ S₁ ∪ S₂, contactEvent (edge e).1 (edge e).2 (B e)) ∧
    ∏ e ∈ S₁ ∪ S₂, μ.real (contactEvent (edge e).1 (edge e).2 (B e)) ≤
      μ.real (⋂ e ∈ S₁, contactEvent (edge e).1 (edge e).2 (B e)) *
        μ.real (⋂ e ∈ S₂, contactEvent (edge e).1 (edge e).2 (B e)) := by sorry
/-- **Theorem 2(1), triplets.** Let the difference vector be centered Gaussian. Every triplet satisfies
`P_ijk ≥ P_ij P_jk P_ik`, and `𝒬_{j;ik} ≥ 1` if `P_ij, P_jk > 0`. The radii are positive. -/
theorem thm2_1_triplet {N d : ℕ} [NeZero N] (μ : Measure (Config N d))
    [IsProbabilityMeasure μ] (hμ : IsCenteredGaussian (μ.map diffVec)) (i j k : Fin N)
    (Rij Rjk Rik : ℝ) (hij : 0 < Rij) (hjk : 0 < Rjk) (hik : 0 < Rik) :
    (0 < pairProb μ i j Rij → 0 < pairProb μ j k Rjk → 1 ≤ coop μ i j k Rij Rjk) ∧
      pairProb μ i j Rij * pairProb μ j k Rjk * pairProb μ i k Rik ≤
        cliqueProb μ i j k Rij Rjk Rik := by sorry
/-- **Theorem 2(2).** If the difference vector is `ξ · 𝐙` with `𝐙` centered Gaussian and `ξ > 0` an independent
random scale, then `ℙ(⋂_S E_e) ≥ ∏_S ℙ(E_e)` for finitely many nonempty closed convex symmetric contact sets, and at
positive cutoffs `𝒬_{j;ik} ≥ 1` if `P_ij, P_jk > 0`. -/
theorem thm2_2_scale_mixture {N d : ℕ} [NeZero N]
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ] (ν : Measure (Ioi (0 : ℝ)))
    [IsProbabilityMeasure ν] (γ : Measure (Config N d)) (hγ : IsCenteredGaussian γ)
    (hμ : μ.map diffVec = scaleMixture ν γ) {ι : Type*} [DecidableEq ι]
    (edge : ι → Fin N × Fin N) (B : ι → Set (Space d)) (hB : ∀ e, ContactBody (B e))
    (S : Finset ι) (i j k : Fin N) (Rij Rjk : ℝ) (hij : 0 < Rij) (hjk : 0 < Rjk) :
    ∏ e ∈ S, μ.real (contactEvent (edge e).1 (edge e).2 (B e)) ≤
        μ.real (⋂ e ∈ S, contactEvent (edge e).1 (edge e).2 (B e)) ∧
      (0 < pairProb μ i j Rij → 0 < pairProb μ j k Rjk → 1 ≤ coop μ i j k Rij Rjk) := by sorry
/-- **Theorem 2(3), scalar blocks.** Joint `O(d)`-rotational invariance of a Gaussian polymer law forces scalar
cross-covariance blocks `𝔼[(𝐫_i)_a (𝐫_j)_b] = c_ij δ_ab`. -/
theorem thm2_3_scalar_blocks {N d : ℕ} (μ : Measure (Config N d)) [IsGaussian μ]
    (hinv : ∀ A : Space d ≃ₗᵢ[ℝ] Space d, μ.map (fun r i => A (r i)) = μ) (i j : Fin N) :
    ∃ c : ℝ, ∀ a b : Fin d, ∫ r, (r i) a * (r j) b ∂μ = if a = b then c else 0 := by sorry
/-- **Theorem 2(3), the manifold.** In a jointly isotropic Gaussian polymer the three pair probabilities of a triplet,
if they are in `(0,1)`, determine its wedge and clique probabilities. With `a² = F^{-1}(P_ij)`, `b² = F^{-1}(P_jk)`,
`c² = F^{-1}(P_ik)` the Law-of-Cosines number `ρ` lies in `[-1, 1]`, is the correlation of each coordinate of
`𝐫_i - 𝐫_j` with the same coordinate of `𝐫_k - 𝐫_j` (their variances are positive), and
`P_{j;ik} = P^{Gauss}_{j;ik}(a, b; ρ)`, `P_ijk = P^{Gauss}_{ijk}(a, b; ρ)`. -/
theorem thm2_3_manifold {N d : ℕ} (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (S : Matrix (Fin N) (Fin N) ℝ) (μ : Measure (Config N d)) (hμ : IsIsoGaussian μ S)
    (i j k : Fin N) (h01 : pairProb μ i j R ∈ Ioo (0 : ℝ) 1 ∧ pairProb μ j k R ∈ Ioo (0 : ℝ) 1 ∧
      pairProb μ i k R ∈ Ioo (0 : ℝ) 1) :
    let a := pairRadius d (pairProb μ i j R)
    let b := pairRadius d (pairProb μ j k R)
    let ρ := pairRho d (pairProb μ i j R) (pairProb μ j k R) (pairProb μ i k R)
    ρ ∈ Icc (-1 : ℝ) 1 ∧ (∀ x : Fin d, 0 < ∫ r, (r i - r j) x ^ 2 ∂μ ∧ 0 < ∫ r, (r k - r j) x ^ 2 ∂μ ∧
        ρ = (∫ r, (r i - r j) x * (r k - r j) x ∂μ) / (√(∫ r, (r i - r j) x ^ 2 ∂μ) * √(∫ r, (r k - r j) x ^ 2 ∂μ))) ∧
      wedgeProb μ i j k R R = wedgeGauss d a b ρ ∧
      cliqueProb μ i j k R R R = cliqueGauss d a b ρ := by sorry
/-- **Theorem 2(3), the wedge probability.** For `d ≥ 1`, `a, b > 0` and `|ρ| < 1`, `P^{Gauss}_{j;ik} = ∫_0^{a²} f_{χ²_d}(t)
F_{χ'²_d(ρ² t/(1-ρ²))}(b²/(1-ρ²)) dt`, an integral of an integrable function. -/
theorem thm2_3_wedge_integral {d : ℕ} (hd : 1 ≤ d) {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : |ρ| < 1) :
    IntervalIntegrable (fun t => chiSqPDF d t *
        ncChiSqCDF d (ρ ^ 2 * t / (1 - ρ ^ 2)) (b ^ 2 / (1 - ρ ^ 2))) volume 0 (a ^ 2) ∧
      wedgeGauss d a b ρ = ∫ t in (0 : ℝ)..a ^ 2, chiSqPDF d t *
        ncChiSqCDF d (ρ ^ 2 * t / (1 - ρ ^ 2)) (b ^ 2 / (1 - ρ ^ 2)) := by sorry
/-- **Theorem 2(3), singular boundary.** For `a, b > 0` and `ρ = ±1`, `P^{Gauss}_{j;ik} = min(P_ij, P_jk)`, where
`P_ij = F(a²)` and `P_jk = F(b²)`. -/
theorem thm2_3_wedge_boundary {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    wedgeGauss d a b 1 = min (chiSqCDF d (a ^ 2)) (chiSqCDF d (b ^ 2)) ∧
      wedgeGauss d a b (-1) = min (chiSqCDF d (a ^ 2)) (chiSqCDF d (b ^ 2)) := by sorry
/-- **Theorem 2(3), monotonicity in `|ρ|`.** For fixed `a, b > 0` the wedge probability is even in `ρ ∈ [-1, 1]` and
strictly increasing in `|ρ| ∈ [0, 1]`, for every `d ≥ 1`. -/
theorem thm2_3_even_increasing {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ ρ ∈ Icc (-1 : ℝ) 1, wedgeGauss d a b (-ρ) = wedgeGauss d a b ρ) ∧
      StrictMonoOn (wedgeGauss d a b) (Icc (0 : ℝ) 1) := by sorry
/-- **Theorem 2(3), the derivative in `τ = |ρ| ∈ (0,1)` for `d = 1`,** and its sign, for `a, b > 0`. -/
theorem thm2_3_derivative_one {a b τ : ℝ} (ha : 0 < a) (hb : 0 < b) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (wedgeGauss 1 a b) (2 / (Real.pi * √(1 - τ ^ 2)) *
        Real.exp (-(a ^ 2 + b ^ 2) / (2 * (1 - τ ^ 2))) * Real.sinh (τ * a * b / (1 - τ ^ 2))) τ ∧
      0 < 2 / (Real.pi * √(1 - τ ^ 2)) *
        Real.exp (-(a ^ 2 + b ^ 2) / (2 * (1 - τ ^ 2))) * Real.sinh (τ * a * b / (1 - τ ^ 2)) := by sorry
/-- **Theorem 2(3), the derivative in `τ = |ρ| ∈ (0,1)` for `d ≥ 2`,** and its sign, for `a, b > 0`. `ω_d` is the area
of the unit sphere of `ℝ^d`. -/
theorem thm2_3_derivative {d : ℕ} (hd : 2 ≤ d) {a b τ : ℝ} (ha : 0 < a) (hb : 0 < b) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (wedgeGauss d a b) (2 * a ^ (d - 1) * b ^ (d - 1) * sphereArea d * sphereArea (d - 1) /
          ((2 * Real.pi) ^ d * (1 - τ ^ 2) ^ ((d : ℝ) / 2)) *
          Real.exp (-(a ^ 2 + b ^ 2) / (2 * (1 - τ ^ 2))) *
          ∫ z in (0 : ℝ)..1, z * Real.sinh (τ * a * b / (1 - τ ^ 2) * z) * (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2)) τ ∧
      0 < 2 * a ^ (d - 1) * b ^ (d - 1) * sphereArea d * sphereArea (d - 1) /
          ((2 * Real.pi) ^ d * (1 - τ ^ 2) ^ ((d : ℝ) / 2)) *
          Real.exp (-(a ^ 2 + b ^ 2) / (2 * (1 - τ ^ 2))) *
          ∫ z in (0 : ℝ)..1, z * Real.sinh (τ * a * b / (1 - τ ^ 2) * z) *
            (1 - z ^ 2) ^ (((d : ℝ) - 3) / 2) := by sorry
/-- **Theorem 2(3), monotonicity.** For `d ≥ 1` and fixed pair probabilities `P_ij = F(a²)`, `P_jk = F(b²)`, `a, b > 0`, the
cooperativity `𝒬^{Gauss}` increases strictly as `ρ ≤ 0` decreases to `-1`, with the limit
`min(P_ij, P_jk) / (P_ij P_jk)`. -/
theorem thm2_3_monotone {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictAntiOn (fun ρ => wedgeGauss d a b ρ / (chiSqCDF d (a ^ 2) * chiSqCDF d (b ^ 2))) (Icc (-1 : ℝ) 0) ∧
      Tendsto (fun ρ => wedgeGauss d a b ρ / (chiSqCDF d (a ^ 2) * chiSqCDF d (b ^ 2)))
        (𝓝[>] (-1)) (𝓝 (min (chiSqCDF d (a ^ 2)) (chiSqCDF d (b ^ 2)) /
          (chiSqCDF d (a ^ 2) * chiSqCDF d (b ^ 2)))) := by sorry
/-- **Theorem 2(3), the clique probability in `d = 3`** for `a, b > 0` and `|ρ| < 1`, an integral of an integrable
function. -/
theorem thm2_3_clique_integral {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : |ρ| < 1) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 ^ 2 * p.2 ^ 2 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * (1 - ρ ^ 2))) *
          ∫ z in zMin a b p.1 p.2..1, Real.exp (ρ * p.1 * p.2 / (1 - ρ ^ 2) * z))
        (Ioc 0 a ×ˢ Ioc 0 b) ∧
      cliqueGauss 3 a b ρ = 1 / (Real.pi * (1 - ρ ^ 2) ^ (3 / 2 : ℝ)) *
        ∫ r in (0 : ℝ)..a, ∫ s in (0 : ℝ)..b, r ^ 2 * s ^ 2 * Real.exp (-(r ^ 2 + s ^ 2) / (2 * (1 - ρ ^ 2))) *
            ∫ z in zMin a b r s..1, Real.exp (ρ * r * s / (1 - ρ ^ 2) * z) := by sorry
/-- **Theorem 2(3), the clique probability at `ρ = ±1`,** for `a, b > 0`. The clique event is
`‖u‖ ≤ min(a, b, |a⁻¹ ∓ b⁻¹|⁻¹)`; the last bound is absent if `ρ = 1` and `a = b`. -/
theorem thm2_3_clique_boundary {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : cliqueGauss d a b 1 = chiSqCDF d
        ((if a = b then a else min (min a b) |a⁻¹ - b⁻¹|⁻¹) ^ 2) ∧
      cliqueGauss d a b (-1) = chiSqCDF d ((min (min a b) |a⁻¹ + b⁻¹|⁻¹) ^ 2) := by sorry
/-- **Theorem 2(3), joint isotropy is needed.** For every `d ≥ 2` a centered Gaussian polymer with scalar covariances
of all pair differences, the same as those of an isotropic Gaussian polymer, can have a nonzero skew-symmetric cross
block between `𝐫_1 - 𝐫_2` and `𝐫_3 - 𝐫_2`. All pair probabilities then agree, but the wedge probability at locus `2`
is strictly larger, at every positive cutoff. (Loci `0, 1, 2` in Lean.) -/
theorem thm2_3_skew_block {d : ℕ} (hd : 2 ≤ d) :
    ∃ (μ μ' : Measure (Config 3 d)) (S : Matrix (Fin 3) (Fin 3) ℝ), IsCenteredGaussian μ ∧ IsIsoGaussian μ' S ∧
      (∀ (i j : Fin 3) (x y : Fin d), ∫ r, (r i - r j) x * (r i - r j) y ∂μ = if x = y then pairVar S i j else 0) ∧
      (∀ x y : Fin d, ∫ r, (r 0 - r 1) x * (r 2 - r 1) y ∂μ = -∫ r, (r 0 - r 1) y * (r 2 - r 1) x ∂μ) ∧
      (∃ x y : Fin d, ∫ r, (r 0 - r 1) x * (r 2 - r 1) y ∂μ ≠ 0) ∧
      ∀ R : ℝ, 0 < R → (∀ i j, pairProb μ i j R = pairProb μ' i j R) ∧
        wedgeProb μ' 0 1 2 R R < wedgeProb μ 0 1 2 R R := by sorry
/-- **Theorem 2(4).** Let `L > 0`. The centering hypothesis is sharp: for loci tethered to collinear landmarks
`(-L,0,0), 0, (L,0,0)` with i.i.d. standard Gaussian noise of size `ε` and cutoff `R_c = L`, as `ε ↓ 0`:
`P_12, P_23 → 1/2`, `P_{2;13} → 1/6`, and `𝒬_{2;13} → 2/3 < 1`; in particular `𝒬_{2;13} < 1` for all small `ε`. -/
theorem thm2_4_tether (L : ℝ) (hL : 0 < L) : Tendsto (fun ε => pairProb (tetherLaw L ε) 0 1 L) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun ε => pairProb (tetherLaw L ε) 1 2 L) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun ε => wedgeProb (tetherLaw L ε) 0 1 2 L L) (𝓝[>] 0) (𝓝 (1 / 6)) ∧
      Tendsto (fun ε => coop (tetherLaw L ε) 0 1 2 L L) (𝓝[>] 0) (𝓝 (2 / 3)) ∧
      (2 / 3 : ℝ) < 1 ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), coop (tetherLaw L ε) 0 1 2 L L < 1 := by sorry

/-! ## Theorem 3 (Pairwise Gaussian realizability and spectral diagnostic) -/
/-- **Theorem 3(1).** Let `P` be symmetric with `P_ii = 1` and `P_ij ∈ (0,1)` for `i ≠ j`. A centered isotropic
`d`-dimensional Gaussian polymer `𝒩(0, Σ ⊗ I_d)` (`Σ ⪰ 0`) with cutoff `R_c > 0` reproduces `P_ij` for every pair if
and only if `G(P) = -½ H D(P) H ⪰ 0`. -/
theorem thm3_1_realizable_iff {N d : ℕ} (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (P : Matrix (Fin N) (Fin N) ℝ) (hPsymm : P.IsSymm) (hPdiag : ∀ i, P i i = 1)
    (hP01 : ∀ i j, i ≠ j → P i j ∈ Ioo (0 : ℝ) 1) (q : Fin N → Fin N → ℝ)
    (hq : ∀ i j, i ≠ j → 0 < q i j ∧ chiSqCDF d (q i j) = P i j) :
    (∃ (S : Matrix (Fin N) (Fin N) ℝ) (μ : Measure (Config N d)), S.PosSemidef ∧
        IsIsoGaussian μ S ∧ ∀ i j, i ≠ j → pairProb μ i j R = P i j) ↔
      (doubleCenter (quantileDist q)).PosSemidef := by sorry
/-- **Theorem 3(1), the `𝟏^⊥` form.** For `N ≥ 2` and a symmetric `G` with `G 𝟏 = 0`, `G ⪰ 0 ⟺ λ_min^⊥(G) ≥ 0`. -/
theorem thm3_1_perp_iff {N : ℕ} (hN : 2 ≤ N) (G : Matrix (Fin N) (Fin N) ℝ) (hG : G.IsSymm)
    (h1 : G.mulVec (fun _ => 1) = 0) :
    G.PosSemidef ↔ 0 ≤ lamMinPerp G := by sorry
/-- **Proof of Theorem 3(1), `N = 3`.** For three loci and symmetric `q_ij > 0`, `G(P) ⪰ 0` amounts to the
`ψ_d`-triangle inequalities, `ψ_d = q^{-1/2}`. -/
theorem thm3_1_three_loci (q : Fin 3 → Fin 3 → ℝ) (hq : ∀ i j, i ≠ j → 0 < q i j) (hsymm : ∀ i j, q i j = q j i) :
    (doubleCenter (quantileDist q)).PosSemidef ↔ ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
        (Real.sqrt (q i k))⁻¹ ≤ (Real.sqrt (q i j))⁻¹ + (Real.sqrt (q j k))⁻¹ := by sorry
/-- **Theorem 3(1), the rank.** For `d ≥ 1`, a cutoff `R > 0` and every `1 ≤ r ≤ N - 1` some isotropic Gaussian polymer of `N` loci in `ℝ^d`, with
all pair probabilities strictly between `0` and `1`, has a covariance matrix `Σ` and a matrix `G(P)` of rank `r`: the
rank is not limited by the dimension `d`. -/
theorem thm3_1_rank {N d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hrN : r + 1 ≤ N) (R : ℝ) (hR : 0 < R) :
    ∃ (S : Matrix (Fin N) (Fin N) ℝ) (μ : Measure (Config N d)), S.PosSemidef ∧ S.rank = r ∧ IsIsoGaussian μ S ∧
      (∀ i j, i ≠ j → pairProb μ i j R ∈ Ioo (0 : ℝ) 1) ∧
      (edmGram d (Matrix.of fun i j => pairProb μ i j R)).rank = r := by sorry
/-- **Theorem 3(2).** Every isotropic `d`-dimensional Gaussian polymer whose three pair probabilities are in `(0,1)`
obeys the `ψ_d`-triangle inequality `ψ_d(P_ik) ≤ ψ_d(P_ij) + ψ_d(P_jk)`, where `ψ_d(p) = [F^{-1}(p)]^{-1/2}`;
equivalently `P_ik ≥ F([ψ_d(P_ij) + ψ_d(P_jk)]^{-2})`. -/
theorem thm3_2_psi_triangle {N d : ℕ} (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (S : Matrix (Fin N) (Fin N) ℝ) (μ : Measure (Config N d)) (hμ : IsIsoGaussian μ S)
    (i j k : Fin N) (qij qjk qik : ℝ)
    (h01 : pairProb μ i j R ∈ Ioo (0 : ℝ) 1 ∧ pairProb μ j k R ∈ Ioo (0 : ℝ) 1 ∧ pairProb μ i k R ∈ Ioo (0 : ℝ) 1)
    (hij : 0 < qij ∧ chiSqCDF d qij = pairProb μ i j R)
    (hjk : 0 < qjk ∧ chiSqCDF d qjk = pairProb μ j k R)
    (hik : 0 < qik ∧ chiSqCDF d qik = pairProb μ i k R) :
    (Real.sqrt qik)⁻¹ ≤ (Real.sqrt qij)⁻¹ + (Real.sqrt qjk)⁻¹ ∧
      chiSqCDF d (((Real.sqrt qij)⁻¹ + (Real.sqrt qjk)⁻¹)⁻¹ ^ 2) ≤ pairProb μ i k R := by sorry
/-- **Theorem 3(2), the case `P_ij = P_jk = 1/2` in `d = 3`.** Then `P_ik ≥ F_{χ²_3}(F_{χ²_3}^{-1}(0.5)/4)`, for
`P_ik ∈ (0,1)`. -/
theorem thm3_2_half {N : ℕ} (R : ℝ) (hR : 0 < R) (S : Matrix (Fin N) (Fin N) ℝ)
    (μ : Measure (Config N 3)) (hμ : IsIsoGaussian μ S) (i j k : Fin N)
    (hik01 : pairProb μ i k R ∈ Ioo (0 : ℝ) 1)
    (hij : pairProb μ i j R = 1 / 2) (hjk : pairProb μ j k R = 1 / 2) (qh : ℝ)
    (hqh : 0 < qh ∧ chiSqCDF 3 qh = 1 / 2) :
    chiSqCDF 3 (qh / 4) ≤ pairProb μ i k R := by sorry
/-- **Theorem 3(2), the number.** `F_{χ²_3}(F_{χ²_3}^{-1}(1/2)/4)` is `0.101623` with an error below `10⁻⁶`, and more
than `1016` times `10⁻⁴`. -/
theorem thm3_2_half_value : |chiSqCDF 3 (chiSqInv 3 (1 / 2) / 4) - 0.101623| < 0.000001 ∧
      1016 * (10 : ℝ) ^ (-4 : ℤ) < chiSqCDF 3 (chiSqInv 3 (1 / 2) / 4) := by sorry
/-- **Theorem 3(3).** `G(P) 𝟏 = 0`. -/
theorem thm3_3_kernel {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) : (doubleCenter D).mulVec (fun _ => 1) = 0 := by sorry
/-- **Theorem 3(3).** `A ↦ λ_min^⊥(A)` is concave. -/
theorem thm3_3_concave {N : ℕ} (hN : 2 ≤ N) :
    ConcaveOn ℝ (univ : Set (Matrix (Fin N) (Fin N) ℝ)) lamMinPerp := by sorry
/-- **Theorem 3(3).** Jensen: for a random matrix `Ĝ` with integrable entries `λ_min^⊥(Ĝ)` is integrable and
`𝔼[λ_min^⊥(Ĝ)] ≤ λ_min^⊥(𝔼[Ĝ])`. -/
theorem thm3_3_jensen {N : ℕ} (hN : 2 ≤ N) {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω)
    [IsProbabilityMeasure Pr] (G : Ω → Matrix (Fin N) (Fin N) ℝ)
    (hG : ∀ i j, Integrable (fun ω => G ω i j) Pr) :
    Integrable (fun ω => lamMinPerp (G ω)) Pr ∧
      ∫ ω, lamMinPerp (G ω) ∂Pr ≤ lamMinPerp (Matrix.of fun i j => ∫ ω, G ω i j ∂Pr) := by sorry
/-- **Theorem 3(3), bias and noise.** For cells drawn independently from a law `μ` with all pair probabilities in
`(ε₀, 1 - ε₀)`, `0 < ε₀ < 1/2`, let `Ĝ = G(P̂)` with frequencies clipped to `[δ_M, 1 - δ_M]`, where
`M^{-k} ≤ δ_M ≤ ε₀` for large `M`. Every entry of `Ĝ` has bias `O(M⁻¹)` and noise `O_p(M^{-1/2})`. The constants
depend on `μ`. -/
theorem thm3_3_rates {N d : ℕ} (hd : 1 ≤ d) {ε₀ : ℝ} (hε : ε₀ ∈ Ioo (0 : ℝ) (1 / 2))
    (k' : ℕ) (δ : ℕ → ℝ) (hδ : ∀ᶠ M : ℕ in atTop, ((M : ℝ) ^ k')⁻¹ ≤ δ M ∧ δ M ≤ ε₀) (R : ℝ)
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (hP : ∀ i j, i ≠ j → pairProb μ i j R ∈ Ioo ε₀ (1 - ε₀)) :
    (∃ C : ℝ, ∀ᶠ M : ℕ in atTop, ∀ i j, Integrable (fun x : Fin M → Config N d =>
        edmGram d (clippedFreq R (δ M) x) i j) (Measure.pi fun _ => μ) ∧
      |(∫ x : Fin M → Config N d, edmGram d (clippedFreq R (δ M) x) i j ∂Measure.pi fun _ => μ) -
        edmGram d (Matrix.of fun i' j' => pairProb μ i' j' R) i j| ≤ C / M) ∧
    (∀ η : ℝ, 0 < η → ∃ K : ℝ, ∀ᶠ M : ℕ in atTop, ∀ i j, (Measure.pi fun _ : Fin M => μ).real
      {x | K / √M < |edmGram d (clippedFreq R (δ M) x) i j -
        edmGram d (Matrix.of fun i' j' => pairProb μ i' j' R) i j|} ≤ η) := by sorry
/-- **Theorem 3(3), Jensen for the plug-in matrix.** `𝔼[λ_min^⊥(Ĝ)] ≤ λ_min^⊥(𝔼[Ĝ])` for the clipped plug-in matrix,
for every clipping level `δ ∈ (0, 1/2]` and every sample size `M ≥ 1`. -/
theorem thm3_3_plugin_jensen {N d : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) (R δ : ℝ)
    (hδ : δ ∈ Ioc (0 : ℝ) (1 / 2)) (M : ℕ) (hM : 1 ≤ M) (μ : Measure (Config N d))
    [IsProbabilityMeasure μ] :
    Integrable (fun x : Fin M → Config N d => lamMinPerp (edmGram d (clippedFreq R δ x))) (Measure.pi fun _ => μ) ∧
      (∫ x : Fin M → Config N d, lamMinPerp (edmGram d (clippedFreq R δ x))
        ∂Measure.pi fun _ => μ) ≤ lamMinPerp (Matrix.of fun i j =>
          ∫ x : Fin M → Config N d, edmGram d (clippedFreq R δ x) i j ∂Measure.pi fun _ => μ) := by sorry
/-- **Theorem 3(3), a negative plug-in eigenvalue is not evidence on its own.** For every `d ≥ 1` and every positive
cutoff there is an isotropic Gaussian polymer of three loci, with all pair probabilities strictly between `0` and
`1`, for which `λ_min^⊥(Ĝ) < 0` has probability at least `1/4` for every large number `M` of independent cells,
whatever positive clipping levels `δ_M → 0` are used. -/
theorem thm3_3_negative_eigenvalue {d : ℕ} (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R) :
    ∃ (S : Matrix (Fin 3) (Fin 3) ℝ) (μ : Measure (Config 3 d)), IsProbabilityMeasure μ ∧
      IsIsoGaussian μ S ∧ (∀ i j, i ≠ j → pairProb μ i j R ∈ Ioo (0 : ℝ) 1) ∧
      ∀ δ : ℕ → ℝ, (∀ M, 0 < δ M) → Tendsto δ atTop (𝓝 0) →
        ∀ᶠ M : ℕ in atTop, (1 / 4 : ℝ) ≤ (Measure.pi fun _ : Fin M => μ).real
          {x | lamMinPerp (edmGram d (clippedFreq R (δ M) x)) < 0} := by sorry

/-! ## Theorem 4 (Independent dropout and direct sticky-end suppression) -/
/-- **Theorem 4(1), triplets.** Under independent locus capture (detection events `O_i` mutually independent, of
positive probability, and independent of the conformation), for distinct loci with `P_ij, P_jk > 0`,
`𝒬̃_{j;ik} = 𝒬_{j;ik} / η_j ≥ 𝒬_{j;ik}` with `η_j = ℙ(O_j)`. -/
theorem thm4_1_wedge {N d : ℕ} (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (O : Fin N → Set Y) (hOm : ∀ i, MeasurableSet (O i))
    (hO : iIndepSet O ν) (hη : ∀ i, 0 < ν.real (O i)) (i j k : Fin N)
    (hji : j ≠ i) (hjk : j ≠ k) (hik : i ≠ k) (Rij Rjk : ℝ) (hPij : 0 < pairProb μ i j Rij)
    (hPjk : 0 < pairProb μ j k Rjk) :
    (μ.prod ν).real ((ballEvent i j Rij ∩ ballEvent j k Rjk) ×ˢ (O j ∩ (O i ∩ O k))) /
        ((μ.prod ν).real (ballEvent i j Rij ×ˢ (O j ∩ O i)) * (μ.prod ν).real (ballEvent j k Rjk ×ˢ (O j ∩ O k))) =
      1 / ν.real (O j) * coop μ i j k Rij Rjk ∧
    coop μ i j k Rij Rjk ≤ (μ.prod ν).real ((ballEvent i j Rij ∩ ballEvent j k Rjk) ×ˢ (O j ∩ (O i ∩ O k))) /
        ((μ.prod ν).real (ballEvent i j Rij ×ˢ (O j ∩ O i)) *
          (μ.prod ν).real (ballEvent j k Rjk ×ˢ (O j ∩ O k))) := by sorry
/-- **Theorem 4(1), `k`-stars.** `𝒬̃_{j;i_1,…,i_k} = 𝒬_{j;i_1,…,i_k} / η_j^{k-1} ≥ 𝒬` for `k ≥ 1` loci different
from `j` with positive pair probabilities (individual contact radii `R_{j i}`), for detection events as in the first
part: mutually independent, of positive probability, and independent of the conformation. -/
theorem thm4_1_star {N d : ℕ} (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (O : Fin N → Set Y) (hOm : ∀ i, MeasurableSet (O i))
    (hO : iIndepSet O ν) (hη : ∀ i, 0 < ν.real (O i)) (j : Fin N)
    (s : Finset (Fin N)) (hs : s.Nonempty) (hjs : j ∉ s) (R : Fin N → ℝ)
    (hP : ∀ i ∈ s, 0 < pairProb μ j i (R i)) :
    (μ.prod ν).real ((⋂ i ∈ s, ballEvent j i (R i)) ×ˢ ⋂ i ∈ insert j s, O i) /
        ∏ i ∈ s, (μ.prod ν).real (ballEvent j i (R i) ×ˢ (O j ∩ O i)) =
      1 / ν.real (O j) ^ (s.card - 1) * (μ.real (⋂ i ∈ s, ballEvent j i (R i)) / ∏ i ∈ s, pairProb μ j i (R i)) ∧
    μ.real (⋂ i ∈ s, ballEvent j i (R i)) / ∏ i ∈ s, pairProb μ j i (R i) ≤
      (μ.prod ν).real ((⋂ i ∈ s, ballEvent j i (R i)) ×ˢ ⋂ i ∈ insert j s, O i) /
        ∏ i ∈ s, (μ.prod ν).real (ballEvent j i (R i) ×ˢ (O j ∩ O i)) := by sorry
/-- **Theorem 4(1), complete cases.** Conditioning on `{O_i = O_j = O_k = 1}` removes the capture factor completely,
if the detection is independent of the conformation and this event has positive probability: the conditional law of
any conformation event is its true law. -/
theorem thm4_1_complete_case {N d : ℕ} (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (O : Fin N → Set Y) (hOm : ∀ i, MeasurableSet (O i)) (i j k : Fin N)
    (hpos : 0 < ν.real (O i ∩ O j ∩ O k)) (A : Set (Config N d)) (hA : MeasurableSet A) :
    (μ.prod ν).real (A ×ˢ (O i ∩ O j ∩ O k)) / (μ.prod ν).real (univ ×ˢ (O i ∩ O j ∩ O k)) = μ.real A := by sorry
/-- **Theorem 4(2).** A fragment with `d_end` free ends that ligates uniformly without replacement to `d_end` of its
`D` eligible neighbours (`1 ≤ d_end < D`), for two different neighbours `i` and `k`:
`ℙ(lig_ij ∩ lig_jk) = d_end (d_end - 1) / (D (D - 1))`, `ℙ(lig_ij) = d_end / D`, and `ℙ(lig_ij ∩ lig_jk) = (1 -
1/d_end)/(1 - 1/D) ℙ(lig_ij) ℙ(lig_jk) < ℙ(lig_ij) ℙ(lig_jk)`. -/
theorem thm4_2_ligation {N : ℕ} (Nb : Finset (Fin N)) (dEnd : ℕ) (i k : Fin N) (hi : i ∈ Nb)
    (hk : k ∈ Nb) (hik : i ≠ k) (hd1 : 1 ≤ dEnd) (hdD : dEnd < Nb.card) :
    ligProb dEnd Nb {i, k} = dEnd * (dEnd - 1) / (Nb.card * (Nb.card - 1)) ∧ ligProb dEnd Nb {i} = dEnd / Nb.card ∧
      ligProb dEnd Nb {i, k} = (1 - 1 / (dEnd : ℝ)) / (1 - 1 / (Nb.card : ℝ)) *
        ligProb dEnd Nb {i} * ligProb dEnd Nb {k} ∧
      ligProb dEnd Nb {i, k} < ligProb dEnd Nb {i} * ligProb dEnd Nb {k} := by sorry
/-- **Theorem 4(2), regular degree.** Let `i, j, k` be different loci with `P_ij, P_jk > 0`. On an ensemble in which
locus `j` almost surely has `D ≥ 3` neighbours, two sticky ends multiply the cooperativity by
`D / (2(D - 1)) ∈ (1/2, 3/4]`, also after the average over all conformations. The averaged pair probabilities are
`2 P_ij / D` and `2 P_jk / D`. -/
theorem thm4_2_ensemble {N d : ℕ} (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (R : ℝ) (i j k : Fin N) (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k) (D : ℕ) (hD : 3 ≤ D)
    (hreg : ∀ᵐ r ∂μ, (neighbours R r j).card = D)
    (hPij : 0 < pairProb μ i j R) (hPjk : 0 < pairProb μ j k R) :
    (∫ r, ligProb 2 (neighbours R r j) {i} ∂μ) = 2 / D * pairProb μ i j R ∧
      (∫ r, ligProb 2 (neighbours R r j) {k} ∂μ) = 2 / D * pairProb μ j k R ∧
      (∫ r, ligProb 2 (neighbours R r j) {i, k} ∂μ) /
          ((∫ r, ligProb 2 (neighbours R r j) {i} ∂μ) * ∫ r, ligProb 2 (neighbours R r j) {k} ∂μ) =
        D / (2 * (D - 1)) * coop μ i j k R R ∧
      (1 / 2 : ℝ) < D / (2 * (D - 1)) ∧ (D : ℝ) / (2 * (D - 1)) ≤ 3 / 4 := by sorry

/-! ## Theorem 5 (3D packing, 3-way KL, and perturbation–response breaking) -/
/-- **Theorem 5(1), the kissing number.** At most `12` points of the unit sphere of `ℝ³` have pairwise distances at
least `1` [SVW53]. The paper cites this; it is proved here after O. R. Musin (Discrete Comput. Geom. 35 (2006),
375–384). -/
theorem thm5_1_kissing_number : KissingThree := by sorry
/-- **Theorem 5(1), packing inequality.** Every `P ∈ 𝒰_3(N)` satisfies `∑_{i ∈ S} P_{0i} - ∑_{\{i,j\} ⊆ S} P_ij ≤ 12`
for every locus `0` and `S ⊆ [N] \ {0}`. -/
theorem thm5_1_packing {N : ℕ} (R : ℝ) (hR : 0 < R)
    (P : Fin N → Fin N → ℝ) (hP : P ∈ contactPolytope N 3 R) (o : Fin N) (S : Finset (Fin N))
    (ho : o ∉ S) :
    ∑ i ∈ S, P o i - ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), P i j ≤ 12 := by sorry
/-- **Theorem 5(1), separation.** `𝒰_3(N) ⊊ [0,1]^{N choose 2}` for every `N ≥ 14`. -/
theorem thm5_1_strict_cube {N : ℕ} (hN : 14 ≤ N) (R : ℝ) (hR : 0 < R) :
    contactPolytope N 3 R ⊆ contactCube N ∧ contactPolytope N 3 R ≠ contactCube N := by sorry
/-- **Theorem 5(1), dimension.** `𝒰_3(14) ⊊ 𝒰_13(14)`. -/
theorem thm5_1_strict_dim13 (R : ℝ) (hR : 0 < R) : contactPolytope 14 3 R ⊆ contactPolytope 14 13 R ∧
      contactPolytope 14 3 R ≠ contactPolytope 14 13 R := by sorry
/-- **Theorem 5(1), mixtures.** At a positive cutoff, if locus `0` is not in `I`, `P_{0i} > 0` for `i ∈ I` and
`P_ij = 0` for `i ≠ j` in `I`, then any mixture of `K` deterministic 3D conformations realizing `P` has
`K ≥ ⌈|I| / 12⌉`. -/
theorem thm5_1_mixture {N K : ℕ} (R : ℝ) (hR : 0 < R) (w : Fin K → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) (r : Fin K → Config N 3) (o : Fin N)
    (I : Finset (Fin N)) (hoI : o ∉ I)
    (hpos : ∀ i ∈ I, 0 < ∑ a, w a * contactVec R (r a) o i)
    (hzero : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∑ a, w a * contactVec R (r a) i j = 0) :
    ⌈(I.card : ℝ) / 12⌉₊ ≤ K := by sorry
/-- **Theorem 5(2).** For `μ ≪ μ₀` of finite divergence with the contact map of `p_{J*}`,
`inf_J D_KL(μ ‖ p_J) = D_KL(μ ‖ p_{J*})`, and this bounds the binary KL divergence of every event, in particular every
open wedge `P_{j;ik}`. The divergence is finite, and if `p_{J*}` gives an event the probability `0` or `1`, then so
does `μ`, so that the binary divergence has its usual value. -/
theorem thm5_2_kl {X : Type*} [MeasurableSpace X] {m : ℕ} (μ₀ : Measure X)
    [IsProbabilityMeasure μ₀] (C : X → Fin m → ℝ) (hC : Measurable C)
    (hC01 : ∀ x a, C x a ∈ Icc (0 : ℝ) 1) (P Jstar : Fin m → ℝ)
    (hJ : meanVec (pairFamily μ₀ C Jstar) C = P) (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : μ ≪ μ₀) (hμP : meanVec μ C = P) (hKL : klDiv μ μ₀ ≠ ⊤) :
    ⨅ J : Fin m → ℝ, klDiv μ (pairFamily μ₀ C J) = klDiv μ (pairFamily μ₀ C Jstar) ∧
      klDiv μ (pairFamily μ₀ C Jstar) ≠ ⊤ ∧
      ∀ W : Set X, MeasurableSet W → ((pairFamily μ₀ C Jstar).real W = 0 → μ.real W = 0) ∧
        ((pairFamily μ₀ C Jstar).real W = 1 → μ.real W = 1) ∧
        binKL (μ.real W) ((pairFamily μ₀ C Jstar).real W) ≤ (klDiv μ (pairFamily μ₀ C Jstar)).toReal := by sorry
/-- **Theorem 5(3a).** Weakening or removing attractive springs (`ΔK ⪯ 0`, preserving `ker K' = span 𝟏` and
`K'|_{𝟏^⊥} ≻ 0`) gives `Σ' ⪰ Σ` on `𝟏^⊥`, so `σ'²_uv ≥ σ²_uv`, and `P'_uv ≤ P_uv` at every positive cutoff, for the
isotropic Gaussian polymers in dimension `d ≥ 1` with `Σ = K⁺`, `Σ' = K'⁺` on `𝟏^⊥` (the pair-variance consequence
of Löwner's inverse order, proved directly), taken in the centered gauge `Σ 𝟏 = Σ' 𝟏 = 0` (no common translation
mode). -/
theorem thm5_3a_loewner {N d : ℕ} (hd : 1 ≤ d) (K K' S S' : Matrix (Fin N) (Fin N) ℝ)
    (hK : K.PosSemidef) (hKker : ∀ v, K.mulVec v = 0 ↔ ∃ c : ℝ, v = fun _ => c)
    {M : ℕ} (κ : Fin M → ℝ) (hκ : ∀ t, 0 ≤ κ t) (ends : Fin M → Fin N × Fin N)
    (hK' : K' = K - ∑ t, κ t • Matrix.vecMulVec (Pi.single (ends t).1 1 - Pi.single (ends t).2 1)
        (Pi.single (ends t).1 1 - Pi.single (ends t).2 1))
    (hK'ker : ∀ v, K'.mulVec v = 0 ↔ ∃ c : ℝ, v = fun _ => c)
    (hK'pos : ∀ v : Fin N → ℝ, ∑ i, v i = 0 → v ≠ 0 → 0 < v ⬝ᵥ K'.mulVec v)
    (hS : S.IsSymm ∧ S.mulVec (fun _ => 1) = 0 ∧ K * S = centering N)
    (hS' : S'.IsSymm ∧ S'.mulVec (fun _ => 1) = 0 ∧ K' * S' = centering N) :
    (∀ x : Fin N → ℝ, ∑ i, x i = 0 → x ⬝ᵥ S.mulVec x ≤ x ⬝ᵥ S'.mulVec x) ∧ (∀ u v, pairVar S u v ≤ pairVar S' u v) ∧
      ∀ R : ℝ, 0 < R → ∀ μ μ' : Measure (Config N d), IsIsoGaussian μ S →
        IsIsoGaussian μ' S' → ∀ u v, pairProb μ' u v R ≤ pairProb μ u v R := by sorry
/-- **Theorem 5(3b).** The first-order contact response of an equilibrium Boltzmann polymer is `δP = Cov_{p_J}(C) δJ`;
varying only couplings in `𝒮_a` confines it to `Cov_{p_J}(C) 𝒮_a`. -/
theorem thm5_3b_response {X : Type*} [MeasurableSpace X] {m : ℕ} (μ₀ : Measure X)
    [IsProbabilityMeasure μ₀] (C : X → Fin m → ℝ) (hC : Measurable C)
    (hC01 : ∀ x a, C x a ∈ Icc (0 : ℝ) 1) {N : ℕ} (edge : Fin m → Fin N × Fin N) (a : Fin N)
    (J : Fin m → ℝ) :
    HasFDerivAt (fun J' => meanVec (pairFamily μ₀ C J') C)
        (LinearMap.toContinuousLinearMap (covMat (pairFamily μ₀ C J) C).mulVecLin) J ∧
      ∀ δ ∈ anchorCouplings edge a, (fderiv ℝ (fun J' => meanVec (pairFamily μ₀ C J') C) J) δ ∈
          (anchorCouplings edge a).map (covMat (pairFamily μ₀ C J) C).mulVecLin := by sorry
/-- **Theorem 5(3b), dimension.** For distinct unordered pairs of distinct loci, `dim 𝒮_a ≤ N - 1`. -/
theorem thm5_3b_dim {N m : ℕ} (edge : Fin m → Fin N × Fin N)
    (hinj : Function.Injective fun e => Sym2.mk (edge e).1 (edge e).2) (hloop : ∀ e, (edge e).1 ≠ (edge e).2)
    (a : Fin N) :
    Module.finrank ℝ (anchorCouplings edge a) ≤ N - 1 := by sorry

/-! ## Theorem 6 (inference and minimax complexity) -/
/-- **Theorem 6(1).** `𝒬_{j;ik} ≥ 1 ⟺ OR(C_ij, C_jk) ≥ 1` for the `2 × 2` table of the two contact indicators (cells
`p_11, p_10, p_01, p_00`, off-diagonal cells positive). -/
theorem thm6_1_coop_iff_oddsRatio (p11 p10 p01 p00 : ℝ) (h11 : 0 ≤ p11) (h10 : 0 < p10)
    (h01 : 0 < p01) (h00 : 0 ≤ p00) (hsum : p11 + p10 + p01 + p00 = 1) :
    1 ≤ p11 / ((p11 + p10) * (p11 + p01)) ↔ 1 ≤ p11 * p00 / (p10 * p01) := by sorry
/-- **Theorem 6(1), cross-product form.** For every `2 × 2` table with positive marginals,
`𝒬_{j;ik} ≥ 1 ⟺ p_10 p_01 ≤ p_11 p_00` (zero off-diagonal cells allowed). -/
theorem thm6_1_coop_iff_crossProduct (p11 p10 p01 p00 : ℝ) (h11 : 0 ≤ p11) (h10 : 0 ≤ p10)
    (h01 : 0 ≤ p01) (h00 : 0 ≤ p00) (hsum : p11 + p10 + p01 + p00 = 1)
    (hm1 : 0 < p11 + p10) (hm2 : 0 < p11 + p01) :
    1 ≤ p11 / ((p11 + p10) * (p11 + p01)) ↔ p10 * p01 ≤ p11 * p00 := by sorry
/-- **Theorem 6(1), limit laws.** Independent traces with law `μ ⊗ ν`: conformations with law `μ`, and detection flags
with law `ν`, independent of them. If a triplet `t = (i, j, k)` is detected with positive probability and
`P_ij, P_jk, P_{j;ik} > 0`, then almost surely `M_ijk → ∞`, and from some `M` on `P̂_{j;ik} > 0`, so that `𝒬̂` and its
logarithm are defined; and `√M_ijk (log 𝒬̂ - log 𝒬)` and `√M_ijk (D̂ - D)` have centered Gaussian limits with the
variances of `C_ij C_jk / P_{j;ik} - C_ij / P_ij - C_jk / P_jk` and `C_ij C_jk - P_jk C_ij - P_ij C_jk`. -/
theorem thm6_1_limit_laws {N d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin N → Bool)) [IsProbabilityMeasure ν] (X : ℕ → Ω → Trace N d)
    (hXm : ∀ m, Measurable (X m)) (hind : iIndepFun X Pr) (hlaw : ∀ m, Pr.map (X m) = μ.prod ν)
    (R : ℝ) (t : Fin 3 → Fin N) (hdet : 0 < ν.real {o | ∀ s, o (t s) = true})
    (hPij : 0 < pairProb μ (t 0) (t 1) R) (hPjk : 0 < pairProb μ (t 1) (t 2) R)
    (hPw : 0 < wedgeProb μ (t 0) (t 1) (t 2) R R) :
    let Pij := pairProb μ (t 0) (t 1) R
    let Pjk := pairProb μ (t 1) (t 2) R
    let Pw := wedgeProb μ (t 0) (t 1) (t 2) R R
    let Cij := (ballEvent (N := N) (d := d) (t 0) (t 1) R).indicator fun _ => (1 : ℝ)
    let Cjk := (ballEvent (N := N) (d := d) (t 1) (t 2) R).indicator fun _ => (1 : ℝ)
    let Mt := fun (M : ℕ) ω => count (fun m : Fin M => X m ω) (detected t)
    (∀ᵐ ω ∂Pr, Tendsto (fun M => Mt M ω) atTop atTop) ∧
      (∀ᵐ ω ∂Pr, ∀ᶠ M : ℕ in atTop, 0 < caseFreq (fun m : Fin M => X m ω) t
        (tripletEvent R t 0 ∩ tripletEvent R t 1)) ∧
      TendstoInDistribution (fun (M : ℕ) ω => √(Mt M ω : ℝ) *
          (logCoopHat R t (fun m : Fin M => X m ω) - Real.log (Pw / (Pij * Pjk)))) atTop id
        (fun _ => Pr) (gaussianReal 0 (Var[fun r => Cij r * Cjk r / Pw - Cij r / Pij - Cjk r / Pjk; μ]).toNNReal) ∧
      TendstoInDistribution (fun (M : ℕ) ω => √(Mt M ω : ℝ) *
          (excessHat R t (fun m : Fin M => X m ω) - (Pw - Pij * Pjk))) atTop id
        (fun _ => Pr) (gaussianReal 0
          (Var[fun r => Cij r * Cjk r - Pjk * Cij r - Pij * Cjk r; μ]).toNNReal) := by sorry
/-- **Theorem 6(1), the estimators are defined.** Under the hypotheses of the bootstrap statement and for almost every
sequence of traces, the estimators of all triplets of the family are defined from some `M` on: the pair frequencies
lie in `(0,1)`, `P̂_{j;ik} > 0` and `|ρ̂| < 1`. The bootstrap probability that this fails for a resample tends to `0`.
-/
theorem thm6_1_estimators_defined {N d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {ι : Type*} [Fintype ι] (hd : 1 ≤ d)
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ] (ν : Measure (Fin N → Bool))
    [IsProbabilityMeasure ν] (X : ℕ → Ω → Trace N d) (hXm : ∀ m, Measurable (X m))
    (hind : iIndepFun X Pr) (hlaw : ∀ m, Pr.map (X m) = μ.prod ν) (R : ℝ)
    (t : ι → Fin 3 → Fin N) (hdet : ∀ s, 0 < ν.real {o | ∀ l, o (t s l) = true})
    (hP : ∀ s, pairProb μ (t s 0) (t s 1) R ∈ Ioo (0 : ℝ) 1 ∧
      pairProb μ (t s 1) (t s 2) R ∈ Ioo (0 : ℝ) 1 ∧ pairProb μ (t s 0) (t s 2) R ∈ Ioo (0 : ℝ) 1)
    (hPw : ∀ s, 0 < wedgeProb μ (t s 0) (t s 1) (t s 2) R R)
    (hρ : ∀ s, |pairRho d (pairProb μ (t s 0) (t s 1) R) (pairProb μ (t s 1) (t s 2) R)
      (pairProb μ (t s 0) (t s 2) R)| < 1) :
    ∀ᵐ ω ∂Pr, (∀ᶠ M : ℕ in atTop, ∀ s, EstimatesDefined R (t s) fun m : Fin M => X m ω) ∧
      Tendsto (fun M : ℕ => (uniformOn (univ : Set (Fin M → Fin M))).real
        {I | ∃ s, ¬ EstimatesDefined R (t s) fun l => X (I l) ω}) atTop (𝓝 0) := by sorry
/-- **Theorem 6(1), the bootstrap.** For independent traces with law `μ ⊗ ν` as in the limit laws, `d ≥ 1`, and
every finite family of triplets, each detected with positive probability, with pair probabilities in `(0,1)`,
`P_{j;ik} > 0` and `|ρ| < 1`, let `T` be the vector of all `(log 𝒬̂, log 𝒬̂ - log 𝒬^{Gauss}(P̂))`. Then
`√M (T - T₀)`, with the true value `T₀`, has a joint centered Gaussian limit law, and for almost every sequence of
traces the bootstrap law of `√M (T* - T)`, over whole traces with their detection flags, converges to the same law.
On samples where an estimator is not defined, Lean gives it a value without meaning. By `thm6_1_estimators_defined`
almost every sequence of traces has only finitely many such samples, and the bootstrap probability of such resamples
tends to `0`. So these values do not change the limits. -/
theorem thm6_1_bootstrap {N d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {ι : Type*} [Fintype ι] [DecidableEq ι] (hd : 1 ≤ d)
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ] (ν : Measure (Fin N → Bool))
    [IsProbabilityMeasure ν] (X : ℕ → Ω → Trace N d) (hXm : ∀ m, Measurable (X m))
    (hind : iIndepFun X Pr) (hlaw : ∀ m, Pr.map (X m) = μ.prod ν) (R : ℝ)
    (t : ι → Fin 3 → Fin N) (hdet : ∀ s, 0 < ν.real {o | ∀ l, o (t s l) = true})
    (hP : ∀ s, pairProb μ (t s 0) (t s 1) R ∈ Ioo (0 : ℝ) 1 ∧
      pairProb μ (t s 1) (t s 2) R ∈ Ioo (0 : ℝ) 1 ∧ pairProb μ (t s 0) (t s 2) R ∈ Ioo (0 : ℝ) 1)
    (hPw : ∀ s, 0 < wedgeProb μ (t s 0) (t s 1) (t s 2) R R)
    (hρ : ∀ s, |pairRho d (pairProb μ (t s 0) (t s 1) R) (pairProb μ (t s 1) (t s 2) R)
      (pairProb μ (t s 0) (t s 2) R)| < 1) :
    ∃ Sig : Matrix (ι × Bool) (ι × Bool) ℝ, Sig.PosSemidef ∧ TendstoInDistribution (fun (M : ℕ) ω => √(M : ℝ) •
          (jointStat R t (fun m : Fin M => X m ω) - WithLp.toLp 2 fun s : ι × Bool =>
            Real.log (coop μ (t s.1 0) (t s.1 1) (t s.1 2) R R) -
              if s.2 then Real.log (coopGauss d (pairProb μ (t s.1 0) (t s.1 1) R)
                (pairProb μ (t s.1 1) (t s.1 2) R) (pairProb μ (t s.1 0) (t s.1 2) R)) else 0))
        atTop id (fun _ => Pr) (multivariateGaussian 0 Sig) ∧
      ∀ᵐ ω ∂Pr, ∀ f : EuclideanSpace ℝ (ι × Bool) →ᵇ ℝ,
        Tendsto (fun M : ℕ => ∫ y, f y ∂bootLaw (jointStat R t) fun m : Fin M => X m ω)
          atTop (𝓝 (∫ y, f y ∂multivariateGaussian 0 Sig)) := by sorry
/-- **Theorem 6(1), the monotone likelihood ratio.** For margins that fit together, `s ≤ a + b`, the noncentral
hypergeometric law is a probability law with monotone likelihood ratio in the odds ratio `ω > 0`, so its distribution
function does not increase in `ω`. For `ω = 1` the distribution function is Fisher's `p`-value. -/
theorem thm6_1_likelihood_ratio : (∀ a b s : ℕ, s ≤ a + b → ∀ ω ω' : ℝ, 0 < ω → ω ≤ ω' →
      ∑ y ∈ Finset.range (s + 1), hyperProb a b s ω y = 1 ∧
      (∀ y y' : ℕ, y ≤ y' → y' ≤ s → hyperProb a b s ω' y * hyperProb a b s ω y' ≤
          hyperProb a b s ω y * hyperProb a b s ω' y') ∧
      ∀ n ≤ s, ∑ y ∈ Finset.range (n + 1), hyperProb a b s ω' y ≤ ∑ y ∈ Finset.range (n + 1), hyperProb a b s ω y) ∧
    ∀ n11 n10 n01 n00 : ℕ, fisherP n11 n10 n01 n00 =
      ∑ y ∈ Finset.range (n11 + 1), hyperProb (n11 + n10) (n01 + n00) (n11 + n01) 1 y := by sorry
/-- **Theorem 6(1), Fisher's exact test.** For `M` independent traces with law `μ ⊗ ν` and `𝒬_{j;ik} ≥ 1`, written
without division as `P_ij P_jk ≤ P_{j;ik}`, the one-sided `p`-value of the triplet satisfies `ℙ(p ≤ α) ≤ α`. -/
theorem thm6_1_fisher {N d M : ℕ} (μ : Measure (Config N d)) [IsProbabilityMeasure μ]
    (ν : Measure (Fin N → Bool)) [IsProbabilityMeasure ν] (R : ℝ) (t : Fin 3 → Fin N)
    (hnull : pairProb μ (t 0) (t 1) R * pairProb μ (t 1) (t 2) R ≤
      wedgeProb μ (t 0) (t 1) (t 2) R R) (α : ℝ) (hα : 0 ≤ α) :
    (Measure.pi fun _ : Fin M => μ.prod ν).real {x | tripletP R t x ≤ α} ≤ α := by sorry
/-- **The Benjamini–Yekutieli theorem,** cited in Theorem 6(1) and proved here. For `p`-values `p_i` on one
probability space with arbitrary dependence, such that `ℙ(p_i ≤ α) ≤ α` for every true null hypothesis `i ∈ H₀`, the
procedure at level `q ≥ 0` has false discovery rate at most `q |H₀| / m`. -/
theorem thm6_1_benjamini_yekutieli {ι Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr] (p : ι → Ω → ℝ)
    (hp : ∀ i, Measurable (p i)) (H₀ : Finset ι)
    (hnull : ∀ i ∈ H₀, ∀ α : ℝ, 0 ≤ α → Pr.real {ω | p i ω ≤ α} ≤ α) (q : ℝ) (hq : 0 ≤ q) :
    Integrable (fun ω => falseProp q (fun i => p i ω) H₀) Pr ∧
      ∫ ω, falseProp q (fun i => p i ω) H₀ ∂Pr ≤ q * H₀.card / Fintype.card ι := by sorry
/-- **Theorem 6(1), the scan.** For independent traces with law `μ ⊗ ν` the Benjamini–Yekutieli procedure at level
`q ≥ 0`, applied to Fisher's `p`-values of a finite nonempty family of triplets, has false discovery rate at most
`q |H₀| / m`. Here `H₀` is any set of triplets of the family with `𝒬_{j;ik} ≥ 1`, written as `P_ij P_jk ≤ P_{j;ik}`,
and only rejections in `H₀` count as false. -/
theorem thm6_1_scan {N d M : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (μ : Measure (Config N d)) [IsProbabilityMeasure μ] (ν : Measure (Fin N → Bool))
    [IsProbabilityMeasure ν] (R : ℝ) (t : ι → Fin 3 → Fin N) (H₀ : Finset ι)
    (hnull : ∀ s ∈ H₀, pairProb μ (t s 0) (t s 1) R * pairProb μ (t s 1) (t s 2) R ≤
      wedgeProb μ (t s 0) (t s 1) (t s 2) R R) (q : ℝ) (hq : 0 ≤ q) :
    Integrable (fun x => falseProp q (fun s => tripletP R (t s) x) H₀) (Measure.pi fun _ : Fin M => μ.prod ν) ∧
      ∫ x, falseProp q (fun s => tripletP R (t s) x) H₀ ∂(Measure.pi fun _ : Fin M => μ.prod ν) ≤
        q * H₀.card / Fintype.card ι := by sorry
/-- **Theorem 6(2), the upper bound.** For `p₀ > 0`, an error sum `γ > 0` and every positive cutoff,
`C log(K+1) / Δ²` observations suffice for a family of `K ≥ 1` triplets and `0 < Δ ≤ 1`, with a constant `C > 0`
that depends on `p₀` and `γ` only. -/
theorem thm6_2_upper {p₀ γ : ℝ} (hp : 0 < p₀) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N d : ℕ) [NeZero N] (K : ℕ), 1 ≤ K → ∀ (R : ℝ), 0 < R →
      ∀ (t : Fin K → Fin 3 → Fin N) (Δ : ℝ), 0 < Δ → Δ ≤ 1 → ∀ M : ℕ, C * Real.log (K + 1) / Δ ^ 2 ≤ M →
          Testable (nullLaws N d) (altLaws R p₀ Δ t) γ M := by sorry
/-- **Theorem 6(2), the lower bound.** For `d ≥ 1`, `R > 0`, `K ≥ 1` locus-disjoint triplets, `p₀ ∈ (0, 1/4]` and `Δ ∈ (0, 1/2]` every
test with error sum at most `γ < 1` needs `M ≥ ((1-p₀)²/p₀²) log(1 + 4 K (1-γ)²) / Δ²` observations, already against
alternatives with a density. For `γ = 3/4` the logarithm is `log(1 + K/4)`. -/
theorem thm6_2_lower {N d K : ℕ} [NeZero N] (hd : 1 ≤ d) (hK : 1 ≤ K) {R p₀ Δ γ : ℝ}
    (hR : 0 < R) (hp : p₀ ∈ Ioc (0 : ℝ) (1 / 4)) (hΔ : Δ ∈ Ioc (0 : ℝ) (1 / 2)) (hγ : γ < 1)
    (t : Fin K → Fin 3 → Fin N) (ht : Function.Injective (Function.uncurry t)) (M : ℕ)
    (hM : Testable (nullLaws N d) (altLaws R p₀ Δ t ∩ {μ | μ ≪ volume}) γ M) :
    (1 - p₀) ^ 2 / p₀ ^ 2 * Real.log (1 + 4 * K * (1 - γ) ^ 2) / Δ ^ 2 ≤ M := by sorry
/-- **Theorem 6(2), one triplet.** `M* = Θ(Δ⁻²)` for `d ≥ 1`, `R > 0`, `Δ ∈ (0, 1/2]`, `p₀ ∈ (0, 1/4]` and an error sum `γ ∈ (0, 1)`,
with constants that depend on `p₀` and `γ` only, for all alternatives and for those with a density. -/
theorem thm6_2_single {p₀ γ : ℝ} (hp : p₀ ∈ Ioc (0 : ℝ) (1 / 4)) (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N d : ℕ) [NeZero N], 1 ≤ d → ∀ R : ℝ, 0 < R →
      ∀ t : Fin 1 → Fin 3 → Fin N, Function.Injective (Function.uncurry t) → ∀ Δ ∈ Ioc (0 : ℝ) (1 / 2),
          c / Δ ^ 2 ≤ minimaxCount (nullLaws N d) (altLaws R p₀ Δ t ∩ {μ | μ ≪ volume}) γ ∧
          minimaxCount (nullLaws N d) (altLaws R p₀ Δ t ∩ {μ | μ ≪ volume}) γ ≤
            minimaxCount (nullLaws N d) (altLaws R p₀ Δ t) γ ∧
          (minimaxCount (nullLaws N d) (altLaws R p₀ Δ t) γ : ℝ) ≤ C / Δ ^ 2 := by sorry
/-- **Theorem 6(2), a scan over `K ≥ 2` locus-disjoint triplets.** `M* = Θ((log K) Δ⁻²)` for `d ≥ 1`, `R > 0`, `Δ ∈ (0, 1/2]`,
`p₀ ∈ (0, 1/4]` and an error sum `γ ∈ (0, 1)`, with constants that depend on `p₀` and `γ` only. -/
theorem thm6_2_scan {p₀ γ : ℝ} (hp : p₀ ∈ Ioc (0 : ℝ) (1 / 4)) (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N d K : ℕ) [NeZero N], 1 ≤ d → 2 ≤ K → ∀ R : ℝ, 0 < R →
      ∀ t : Fin K → Fin 3 → Fin N, Function.Injective (Function.uncurry t) → ∀ Δ ∈ Ioc (0 : ℝ) (1 / 2),
          c * Real.log K / Δ ^ 2 ≤ minimaxCount (nullLaws N d) (altLaws R p₀ Δ t ∩ {μ | μ ≪ volume}) γ ∧
          minimaxCount (nullLaws N d) (altLaws R p₀ Δ t ∩ {μ | μ ≪ volume}) γ ≤
            minimaxCount (nullLaws N d) (altLaws R p₀ Δ t) γ ∧
          (minimaxCount (nullLaws N d) (altLaws R p₀ Δ t) γ : ℝ) ≤ C * Real.log K / Δ ^ 2 := by sorry

/-! ## Discussion -/
/-- **Discussion, joint-detection example.** Two independent fair contacts at a hinge; the hinge is detected with
probability `0.1` when the contacts agree and `0.9` when they disagree. The detection rate given either contact stays
`1/2`, but the complete-case cooperativity is `1/5` (the true one is `1`). Cells are indexed by the two contact
indicators. -/
theorem discussion_selection_example :
    let w : Bool → Bool → ℝ := fun c₁ c₂ => (1 / 4) * (if c₁ = c₂ then 1 / 10 else 9 / 10)
    (∑ c₁, ∑ c₂, w c₁ c₂ = 1 / 2) ∧
      (∀ c₁, (∑ c₂, w c₁ c₂) / (1 / 2) = 1 / 2) ∧ (∀ c₂, (∑ c₁, w c₁ c₂) / (1 / 2) = 1 / 2) ∧
      (w true true / (∑ c₁, ∑ c₂, w c₁ c₂)) / (((∑ c₂, w true c₂) / (∑ c₁, ∑ c₂, w c₁ c₂)) *
            ((∑ c₁, w c₁ true) / (∑ c₁, ∑ c₂, w c₁ c₂))) = 1 / 5 ∧
      ((1 / 4 : ℝ) / ((1 / 2) * (1 / 2)) = 1) := by sorry
end ChromatinGCI
