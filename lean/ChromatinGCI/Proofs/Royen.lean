-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Proofs.Strips
public import ChromatinGCI.Proofs.GaussianPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Gaussian correlation inequality

The argument follows Royen and Latała–Matlak through finite strips and
covariance interpolation. We test the Laplace moments against increasing
polynomials and use three copies of the law to establish positivity.
This avoids differentiating a density and includes singular Gaussian laws. -/

noncomputable section
namespace ChromatinGCI

open MeasureTheory ProbabilityTheory Set Real

namespace Royen

private lemma threshold (x : ℝ) :
    1 / 2 ≤ exp (-((√(2 * log 2) * x)^2) / 2) ↔ |x| ≤ 1 := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have he : (1 : ℝ) / 2 = exp (-log 2) := by rw [exp_neg, exp_log (by norm_num), one_div]
  rw [he, Real.exp_le_exp, mul_pow, Real.sq_sqrt (by positivity)]
  rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]
  constructor
  · intro h
    apply le_of_mul_le_mul_left _ hp
    linarith only [h]
  · intro h
    linarith only [mul_le_mul_of_nonneg_left h hp.le]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] {μ : Measure E} [IsGaussian μ]

/-- Finite strip systems with any centered Gaussian measure. -/
public theorem finite_strips (hc : (∫ x, x ∂μ) = 0) (n : ℕ)
    (f g : Fin n → StrongDual ℝ E) :
    μ.real {x | ∀ i, |f i x| ≤ 1} * μ.real {x | ∀ i, |g i x| ≤ 1} ≤
      μ.real ({x | ∀ i, |f i x| ≤ 1} ∩ {x | ∀ i, |g i x| ≤ 1}) := by
  let L := fun i : Fin n ⊕ Fin n => √(2 * log 2) • Sum.elim f g i
  let side : Fin n ⊕ Fin n → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let U := {x | ∀ i, |f i x| ≤ 1}
  let V := {x | ∀ i, |g i x| ≤ 1}
  have hl : {p : E × E | ∀ i, 1/2 ≤ exp (-((L i (if side i then p.2 else p.1))^2) / 2)} =
      U ×ˢ V := by
    ext p
    simp only [L, smul_apply, smul_eq_mul, threshold]
    simp [side, Sum.forall, U, V]
  have hr : {p : E × E | ∀ i, 1/2 ≤ exp (-((L i p.1)^2) / 2)} =
      (U ∩ V) ×ˢ univ := by
    ext p
    simp only [L, smul_apply, smul_eq_mul, threshold]
    simp [Sum.forall, U, V]
  have h := compare_blocks hc L side
  rw [hl, hr, measureReal_prod_prod, measureReal_prod_prod, probReal_univ, mul_one] at h
  exact h

/-- Correlation for all closed convex symmetric sets. -/
public theorem gaussian_correlation (hc : (∫ x, x ∂μ) = 0) : Correlated μ :=
  of_finite_strips (finite_strips hc)

end Royen

/-- Royen's Gaussian correlation inequality in the Euclidean formulation
used in Theorem 2. -/
public theorem royenGCI_proof : RoyenGCI := by
  intro n γ hγ hc
  exact Royen.gaussian_correlation hc

end ChromatinGCI
