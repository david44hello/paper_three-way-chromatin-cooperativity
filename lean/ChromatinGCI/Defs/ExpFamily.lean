-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-! # The equilibrium pairwise-interaction Boltzmann family (Theorems 1 and 5(2)-(3b))

A reference probability `μ₀` on a measurable space `X` (the conformations `Ω^N`), a measurable
vector `C : X → [0,1]^m` of contact kernels, the realizable contact maps, their tangent
subspace `V`, and the exponential family `p_J ∝ exp(⟨J, C⟩) μ₀`.
-/

open MeasureTheory Set

noncomputable section
namespace ChromatinGCI

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

/-- Mean contact map `𝔼_ν[C]`. -/
@[expose] public def meanVec (ν : Measure X) (C : X → Fin m → ℝ) : Fin m → ℝ :=
  fun a => ∫ x, C x a ∂ν

/-- Realizable contact maps `𝒫(μ₀) = {𝔼_μ[C] : μ ≪ μ₀}` (over probability measures `μ`). -/
@[expose] public def realizable (μ₀ : Measure X) (C : X → Fin m → ℝ) : Set (Fin m → ℝ) :=
  {P | ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ ≪ μ₀ ∧ meanVec μ C = P}

/-- The tangent subspace `V` of the affine hull `𝒜 = P₀ + V` of `𝒫(μ₀)`. -/
@[expose] public def tangentSpace (μ₀ : Measure X) (C : X → Fin m → ℝ) :
    Submodule ℝ (Fin m → ℝ) :=
  (affineSpan ℝ (realizable μ₀ C)).direction

/-- The equilibrium pairwise Boltzmann law `p_J`, `dp_J/dμ₀ = exp(⟨J, C⟩) / Z(J)`. -/
@[expose] public def pairFamily (μ₀ : Measure X) (C : X → Fin m → ℝ) (J : Fin m → ℝ) :
    Measure X :=
  μ₀.tilted fun x => ∑ a, J a * C x a

/-- Binary Kullback–Leibler divergence `d_KL(p ‖ q)` (in nats). -/
@[expose] public def binKL (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- Covariance matrix `Cov_ν(C)_{ab} = 𝔼_ν[C_a C_b] - 𝔼_ν[C_a] 𝔼_ν[C_b]`. -/
@[expose] public def covMat (ν : Measure X) (C : X → Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b => (∫ x, C x a * C x b ∂ν) - (∫ x, C x a ∂ν) * ∫ x, C x b ∂ν

/-- Couplings incident to the anchor `a`: `𝒮_a = {δJ : δJ_e = 0 whenever a is not an endpoint
of the pair `e``}, for coordinates labelled by pairs `edge e = (u, v)`. -/
@[expose] public def anchorCouplings {N : ℕ} (edge : Fin m → Fin N × Fin N) (a : Fin N) :
    Submodule ℝ (Fin m → ℝ) where
  carrier := {δ | ∀ e, a ≠ (edge e).1 → a ≠ (edge e).2 → δ e = 0}
  add_mem' := by
    intro x y hx hy e h1 h2
    simp [hx e h1 h2, hy e h1 h2]
  zero_mem' := by
    intro e _ _
    rfl
  smul_mem' := by
    intro c x hx e h1 h2
    simp [hx e h1 h2]

end ChromatinGCI
