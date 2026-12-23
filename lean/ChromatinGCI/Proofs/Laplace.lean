-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Proofs.GaussianIntegral
public import ChromatinGCI.Proofs.Interpolation
import Mathlib.Tactic.Ring

/-! # From Gaussian characteristic functions to Laplace moments

Integrate the characteristic function against an auxiliary standard
Gaussian vector. Both orders of integration are valid since the integrand
has norm one. This works directly with singular covariance matrices. -/

noncomputable section
namespace ChromatinGCI.Royen

open MeasureTheory ProbabilityTheory Real Matrix
open scoped RealInnerProductSpace

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

@[expose] public def GaussianChar (μ : Measure Ω) (Y : Ω → ι → ℝ) (A : Matrix ι ι ℝ) :=
  ∀ w : ι → ℝ, (∫ x, Complex.exp (↑(w ⬝ᵥ Y x) * Complex.I) ∂μ) =
    ↑(exp (-(w ⬝ᵥ (A *ᵥ w)) / 2))

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ι → ℝ} {A : Matrix ι ι ℝ}

omit [DecidableEq ι] in
private lemma reciprocal (hY : ∀ i, Measurable fun x => Y x i) (h : GaussianChar μ Y A) :
    (∫ x, exp (-(∑ i, Y x i ^ 2) / 2) ∂μ) = quadInt A := by
  let F := fun (x : Ω) (z : EuclideanSpace ℝ ι) => Complex.exp (↑(z.ofLp ⬝ᵥ Y x) * Complex.I)
  have hi : Integrable (Function.uncurry F) (μ.prod (stdGaussian _)) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1
      (ae_of_all _ fun p => (Complex.norm_exp_ofReal_mul_I _).le)
    have hm (i : ι) : Measurable (fun p : Ω × EuclideanSpace ℝ ι => Y p.1 i) :=
      (hY i).comp measurable_fst
    unfold Function.uncurry F dotProduct
    fun_prop
  have hl (x : Ω) :
      (∫ z, F x z ∂stdGaussian _) = (↑(exp (-(∑ i, Y x i ^ 2) / 2)) : ℂ) := by
    let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (Y x)
    have he (z : EuclideanSpace ℝ ι) : z.ofLp ⬝ᵥ Y x = ⟪z, v⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simp only [F, he, ← charFun_apply, charFun_stdGaussian]
    have hn : ‖v‖ ^ 2 = ∑ i, Y x i ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, v]
    rw [← hn]
    push_cast
    rfl
  have hr (z : EuclideanSpace ℝ ι) : (∫ x, F x z ∂μ) =
      (↑(exp (-(z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)) / 2)) : ℂ) := h z.ofLp
  have he := integral_integral_swap hi
  simp_rw [hl, hr, integral_complex_ofReal] at he
  exact Complex.ofReal_injective he

omit [IsProbabilityMeasure μ] in
private lemma diag_char (h : GaussianChar μ Y A) (d : ι → ℝ) :
    GaussianChar μ (fun x i => d i * Y x i) (diagonal d * A * (diagonal d)ᴴ) := by
  intro w
  have he (x : Ω) : w ⬝ᵥ (fun i => d i * Y x i) = (w ᵥ* diagonal d) ⬝ᵥ Y x := by
    simp [dotProduct, vecMul_diagonal, mul_assoc]
  simp_rw [he]
  rw [h (w ᵥ* diagonal d), conjTranspose_eq_transpose_of_trivial, ← mulVec_mulVec,
    ← mulVec_mulVec, mulVec_transpose, dotProduct_mulVec w (diagonal d)]

/-- The Gaussian Laplace identity for a multi-index of nonnegative integers. -/
public theorem gaussian_moments (hY : ∀ i, Measurable fun x => Y x i)
    (hc : GaussianChar μ Y A) (hA : A.PosSemidef) (k : ι → ℕ) :
    cubeMoment μ (fun x i => exp (-(Y x i ^ 2) / 2)) k ^ 2 * divisor A k = 1 := by
  let d : ι → ℝ := fun i => √(k i : ℝ)
  let D := diagonal d
  have hd : Dᴴ = D := by unfold D; rw [diagonal_conjTranspose, star_trivial]
  have hs : D * D = diagonal (fun i => (k i : ℝ)) := by
    unfold D d
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (Nat.cast_nonneg (k i)))
  have hdet : (1 + D * A * Dᴴ).det = divisor A k := by
    rw [hd, det_one_add_mul_comm (D * A) D, ← Matrix.mul_assoc, hs]
    rfl
  have hx (x : Ω) : (∏ i, exp (-(Y x i ^ 2) / 2) ^ k i) =
      exp (-(∑ i, (d i * Y x i) ^ 2) / 2) := by
    simp only [← Real.exp_nat_mul, ← Real.exp_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, show d i ^ 2 = (k i : ℝ) from Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hQ := quad_identity (hA.mul_mul_conjTranspose_same D)
  rw [hdet] at hQ
  unfold cubeMoment
  simp_rw [hx]
  rw [reciprocal (Y := fun x i => d i * Y x i) (fun i => measurable_const.mul (hY i)) (diag_char hc d)]
  exact hQ

end ChromatinGCI.Royen
