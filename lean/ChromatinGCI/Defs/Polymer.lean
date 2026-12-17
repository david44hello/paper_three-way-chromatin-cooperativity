-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Contact
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Polymer configurations, contact events and contact statistics

Standing setup of Section 2.1 of the paper: `N` loci with coordinates in `ℝ^d`, contact events,
pairwise, open-wedge and clique contact probabilities, the cooperativity ratio, the `χ²_d`
distribution function, the isotropic Gaussian polymer law `𝒩(0, Σ ⊗ I_d)`, the double-centered
`χ²`-quantile matrix, and the 3D contact polytope. It also states two cited results: Royen's
Gaussian correlation inequality, which is proved in this library, and the 3D kissing number,
which enters Theorem 5(1) as an explicit hypothesis.
-/

open MeasureTheory ProbabilityTheory Set

noncomputable section
namespace ChromatinGCI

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

/-- Open-wedge cooperativity ratio `𝒬_{j;ik} = P_{j;ik} / (P_ij P_jk)`. -/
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

/-- **The kissing number of `ℝ³` is `12`** [SVW53]: at most `12` points of the unit sphere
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

/-- Variance of a pair difference: `σ²_ij = Σ_ii + Σ_jj - 2 Σ_ij`. -/
@[expose] public def pairVar (S : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) : ℝ :=
  S i i + S j j - 2 * S i j

/-- The centering projection `H = I_N - (1/N) 𝟏𝟏ᵀ` onto `𝟏^⊥`. -/
@[expose] public def centering (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - Matrix.of fun _ _ => (1 : ℝ) / N

/-- The `χ²`-quantile distance matrix `D(P)`: `D_ij = [F_{χ²_d}^{-1}(P_ij)]^{-1}` off the
diagonal and `D_ii = 0`, written through quantile values `q_ij = F_{χ²_d}^{-1}(P_ij)`. -/
@[expose] public def quantileDist (q : Fin N → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if i = j then 0 else (q i j)⁻¹

/-- The double-centered matrix `G = -½ H D H`. -/
@[expose] public def doubleCenter (D : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  -(1 / 2 : ℝ) • (centering N * D * centering N)

/-- `λ_min^⊥(A) = inf {uᵀ A u : u ⊥ 𝟏, ‖u‖₂ = 1}`. -/
@[expose] public def lamMinPerp (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ⨅ u : {u : Fin N → ℝ // ∑ i, u i = 0 ∧ ∑ i, u i ^ 2 = 1}, u.1 ⬝ᵥ A.mulVec u.1

/-- Contact vector of a configuration at cutoff `R`: `(𝟏{‖𝐫_i - 𝐫_j‖₂ ≤ R})_{i,j}`. -/
@[expose] public def contactVec (R : ℝ) (r : Config N d) : Fin N → Fin N → ℝ :=
  fun i j => if ‖r i - r j‖ ≤ R then 1 else 0

/-- The unit-ball contact polytope `𝒰_d(N) = conv {contact vectors of configurations in ℝ^d}`,
in pair coordinates `(i, j)` (the diagonal and the entries `j < i` repeat fixed data). -/
@[expose] public def contactPolytope (N d : ℕ) (R : ℝ) : Set (Fin N → Fin N → ℝ) :=
  convexHull ℝ (range (contactVec (N := N) (d := d) R))

/-- The cube `[0,1]^{N choose 2}` in the same pair coordinates. -/
@[expose] public def contactCube (N : ℕ) : Set (Fin N → Fin N → ℝ) :=
  {P | (∀ i j, P i j = P j i) ∧ (∀ i, P i i = 1) ∧ ∀ i j, P i j ∈ Icc (0 : ℝ) 1}

end ChromatinGCI
