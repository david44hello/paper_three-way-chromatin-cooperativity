-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.MeanValue
public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Main.Quantile
public import ChromatinGCI.Proofs.ChiSq
public import Mathlib.Analysis.Calculus.Taylor

/-! # Growth and Taylor expansion of the inverse quantile -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction ContDiff

noncomputable section
namespace ChromatinGCI

theorem gaussianPDFReal_le_half (y : ℝ) : gaussianPDFReal 0 1 y ≤ 1 / 2 := by
  rw [gaussianPDFReal]
  have h1 : (2 : ℝ) ≤ √(2 * Real.pi * (1 : NNReal)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := Real.two_le_pi
    norm_num
    linarith
  have h2 : (√(2 * Real.pi * (1 : NNReal)))⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos h1
  have h3 : Real.exp (-(y - 0) ^ 2 / (2 * (1 : NNReal))) ≤ 1 := by
    refine Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
    have := sq_nonneg (y - 0)
    linarith
  calc _ ≤ (2 : ℝ)⁻¹ * 1 := by gcongr
    _ = 1 / 2 := by norm_num

/-- One coordinate of a standard Gaussian vector has a density at most `1/√(2π)`. -/
public theorem chiSqCDF_le_sqrt {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (_hx : 0 ≤ x) : chiSqCDF d x ≤ √x := by
  have : NeZero d := ⟨by omega⟩
  have h1 : chiSqCDF d x ≤ (gaussianReal 0 1).real (Icc (-√x) √x) := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : Space d))
      (S := (1 : Matrix (Fin d) (Fin d) ℝ)) Matrix.PosSemidef.one (i := 0)
    rw [multivariateGaussian_zero_one] at hmp
    have h2 := hmp.measureReal_preimage (s := Icc (-√x) √x) measurableSet_Icc.nullMeasurableSet
    simp only [Matrix.one_apply_eq, Real.toNNReal_one, PiLp.zero_apply] at h2
    rw [← h2, chiSqCDF]
    refine measureReal_mono fun z hz => ?_
    have hz' : z 0 ^ 2 ≤ x := by
      refine le_trans ?_ hz
      rw [EuclideanSpace.norm_sq_eq]
      refine le_trans (le_of_eq ?_)
        (Finset.single_le_sum (fun i _ => sq_nonneg ‖z i‖) (Finset.mem_univ (0 : Fin d)))
      rw [Real.norm_eq_abs, sq_abs]
    exact abs_le.1 (Real.abs_le_sqrt hz')
  refine h1.trans ?_
  have h3 : gaussianReal 0 1 (Icc (-√x) √x) ≤ ENNReal.ofReal √x := by
    rw [gaussianReal_apply _ one_ne_zero]
    calc ∫⁻ y in Icc (-√x) √x, gaussianPDF 0 1 y
        ≤ ∫⁻ _ in Icc (-√x) √x, ENNReal.ofReal (1 / 2) := by
          refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
          exact gaussianPDFReal_le_half y
      _ = ENNReal.ofReal √x := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg x) h3

public theorem chiSqInv_inv_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (chiSqInv d p)⁻¹ ≤ (p⁻¹) ^ 2 := by
  obtain ⟨h1, h2, -⟩ := chiSq_quantile_spec hd hp
  have h3 : p ≤ √(chiSqInv d p) := by
    have h := chiSqCDF_le_sqrt hd h1.le
    rwa [h2] at h
  have h4 : p ^ 2 ≤ chiSqInv d p := by
    calc p ^ 2 ≤ √(chiSqInv d p) ^ 2 := by gcongr; exact hp.1.le
      _ = chiSqInv d p := Real.sq_sqrt h1.le
  rw [inv_pow]
  exact inv_anti₀ (pow_pos hp.1 2) h4

/-- First and second order expansion of `1/F^{-1}` on a compact interval in `(0, 1)`. -/
public theorem chiSqInv_inv_taylor {d : ℕ} (hd : 1 ≤ d) {u v P : ℝ} (hu : 0 < u) (hv : v < 1)
    (hP : P ∈ Ioo u v) :
    ∃ c L : ℝ, 0 ≤ L ∧ ∀ p ∈ Icc u v,
      |(chiSqInv d p)⁻¹ - (chiSqInv d P)⁻¹ - c * (p - P)| ≤ L * (p - P) ^ 2 ∧
        |(chiSqInv d p)⁻¹ - (chiSqInv d P)⁻¹| ≤ L * |p - P| := by
  set D : ℝ → ℝ := fun p => (chiSqInv d p)⁻¹ with hDdef
  have hsub : Icc u v ⊆ Ioo (0 : ℝ) 1 := fun p hp => ⟨hu.trans_le hp.1, hp.2.trans_lt hv⟩
  have hD : ContDiffOn ℝ ∞ D (Ioo 0 1) :=
    (chiSqInv_contDiffOn hd).inv fun p hp => (chiSq_quantile_spec hd hp).1.ne'
  have hE : ContDiffOn ℝ ∞ (deriv D) (Ioo 0 1) := hD.deriv_of_isOpen isOpen_Ioo (by simp)
  have hE' : ContinuousOn (deriv (deriv D)) (Ioo 0 1) :=
    hE.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
  have hdD : ∀ p ∈ Icc u v, DifferentiableAt ℝ D p := fun p hp =>
    ((hD.differentiableOn (by simp)) p (hsub hp)).differentiableAt (isOpen_Ioo.mem_nhds (hsub hp))
  have hdE : ∀ p ∈ Icc u v, DifferentiableAt ℝ (deriv D) p := fun p hp =>
    ((hE.differentiableOn (by simp)) p (hsub hp)).differentiableAt (isOpen_Ioo.mem_nhds (hsub hp))
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hE.continuousOn.mono hsub)
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hE'.mono hsub)
  have hPm : P ∈ Icc u v := ⟨hP.1.le, hP.2.le⟩
  have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ P hPm)
  have hB₂0 : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ P hPm)
  refine ⟨deriv D P, B₁ + B₂, by positivity, fun p hp => ⟨?_, ?_⟩⟩
  · have hseg : uIcc P p ⊆ Icc u v := uIcc_subset_Icc hPm hp
    have h1 : ∀ q ∈ uIcc P p, HasDerivWithinAt (fun q => D q - deriv D P * (q - P))
        (deriv D q - deriv D P) (uIcc P p) q := fun q hq => by
      have h := (hdD q (hseg hq)).hasDerivAt.fun_sub
        (((hasDerivAt_id q).sub_const P).const_mul (deriv D P))
      simpa using h.hasDerivWithinAt
    have h2 : ∀ q ∈ uIcc P p, ‖deriv D q - deriv D P‖ ≤ B₂ * |p - P| := fun q hq => by
      have h := Convex.norm_image_sub_le_of_norm_deriv_le hdE hB₂ (convex_Icc u v) hPm (hseg hq)
      refine h.trans ?_
      gcongr
      rw [Real.norm_eq_abs]
      exact abs_sub_left_of_mem_uIcc hq
    have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le h1 h2 (convex_uIcc P p)
      left_mem_uIcc right_mem_uIcc
    have h4 : |D p - D P - deriv D P * (p - P)| ≤ B₂ * |p - P| * |p - P| := by
      refine (le_of_eq ?_).trans h3
      rw [Real.norm_eq_abs]
      congr 1
      ring
    refine h4.trans ?_
    rw [mul_assoc, ← sq, sq_abs]
    nlinarith [sq_nonneg (p - P)]
  · have h := Convex.norm_image_sub_le_of_norm_deriv_le hdD hB₁ (convex_Icc u v) hPm hp
    refine h.trans ?_
    rw [Real.norm_eq_abs]
    gcongr
    linarith

end ChromatinGCI
