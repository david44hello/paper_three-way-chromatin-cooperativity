-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Exponential moments of a positive semidefinite quadratic form

Diagonalize in an orthonormal eigenbasis of the quadratic form. In that
basis the standard Gaussian law becomes a product of real Gaussian laws.
We square the integral to avoid square roots of matrix determinants. -/

open Matrix MeasureTheory ProbabilityTheory Real Unitary
open scoped RealInnerProductSpace
noncomputable section
namespace ChromatinGCI.Royen

private lemma scalar_integral (a : ℝ) (ha : 0 ≤ a) :
    (∫ x, exp (-(a * x ^ 2) / 2) ∂gaussianReal 0 1) ^ 2 * (1 + a) = 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have he (x : ℝ) : gaussianPDFReal 0 1 x • exp (-(a * x ^ 2) / 2) =
      (√(2 * π))⁻¹ * exp (-((1 + a) / 2) * x ^ 2) := by
    simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
      mul_assoc, ← exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_gaussian, mul_pow, inv_pow, sq_sqrt (by positivity),
    sq_sqrt (by positivity)]
  have := Real.pi_pos
  field_simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

private lemma shift_det (h : A.IsHermitian) :
    (1 + A).det = ∏ i, (1 + h.eigenvalues i) := by
  let U := h.eigenvectorUnitary
  have ht : (conjStarAlgAut ℝ _ (star U) (1 + A)).det = (1 + A).det := by
    rw [conjStarAlgAut_star_apply, Matrix.mul_assoc, det_mul_comm, Matrix.mul_assoc,
      U.property.2, Matrix.mul_one]
  rw [← ht, map_add, map_one, show U = h.eigenvectorUnitary from rfl,
    h.conjStarAlgAut_star_eigenvectorUnitary]
  rw [← diagonal_one, diagonal_add, det_diagonal]
  simp

private lemma eigen_form (h : A.IsHermitian) (x : ι → ℝ) :
    let z := ∑ i, x i • h.eigenvectorBasis i
    z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = ∑ i, h.eigenvalues i * (x i)^2 := by
  let b := h.eigenvectorBasis
  have he (i j : ι) : (b i).ofLp ⬝ᵥ (b j).ofLp = if j = i then 1 else 0 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      (orthonormal_iff_ite.mp b.orthonormal j i)
  dsimp only
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul,
    h.mulVec_eigenvectorBasis, dotProduct_sum, sum_dotProduct, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [← show b = h.eigenvectorBasis from rfl, he, mul_ite]
  ring

/-- The normalized Gaussian quadratic integral. -/
@[expose] public def quadInt (A : Matrix ι ι ℝ) :=
  ∫ z : EuclideanSpace ℝ ι, exp (-(z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)) / 2) ∂stdGaussian _

public lemma quad_identity (h : A.PosSemidef) :
    quadInt A ^ 2 * (1 + A).det = 1 := by
  let b := h.isHermitian.eigenvectorBasis
  let f := fun (i : ι) (x : ℝ) => exp (-(h.isHermitian.eigenvalues i * x^2) / 2)
  have hq : quadInt A = ∏ i, ∫ x, f i x ∂gaussianReal 0 1 := by
    rw [quadInt, stdGaussian_eq_map_pi_orthonormalBasis b,
      integral_map (by apply Continuous.aemeasurable; fun_prop) (by
        apply Continuous.aestronglyMeasurable
        unfold Matrix.mulVec dotProduct
        fun_prop)]
    rw [← integral_fintype_prod_eq_prod (μ := fun _ : ι => gaussianReal 0 1) f]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [b, f]
    rw [eigen_form h.isHermitian x, ← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
  rw [hq, shift_det h.isHermitian, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => scalar_integral _ (h.eigenvalues_nonneg i)

end ChromatinGCI.Royen
