-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Theorem 6: real-number algebra (odds ratio, reweighted alternative, thresholds) -/

noncomputable section
namespace ChromatinGCI

/-- **Theorem 6(1).** Cooperativity `≥ 1` iff odds ratio `≥ 1`. -/
public theorem thm6_1_coop_iff_oddsRatio_proof (p11 p10 p01 p00 : ℝ) (h11 : 0 ≤ p11)
    (h10 : 0 < p10) (h01 : 0 < p01) (h00 : 0 ≤ p00) (hsum : p11 + p10 + p01 + p00 = 1) :
    1 ≤ p11 / ((p11 + p10) * (p11 + p01)) ↔ 1 ≤ p11 * p00 / (p10 * p01) := by
  have hA : 0 < (p11 + p10) * (p11 + p01) := by positivity
  have hB : 0 < p10 * p01 := by positivity
  rw [one_le_div hA, one_le_div hB]
  have key : p11 - (p11 + p10) * (p11 + p01) = p11 * p00 - p10 * p01 := by
    have : p11 = p11 * (p11 + p10 + p01 + p00) := by rw [hsum, mul_one]
    linear_combination this
  constructor
  · intro h; linarith
  · intro h; linarith

/-- **Theorem 6(2), the reweighted alternative.** -/
public theorem thm6_2_weights_proof (p Δ : ℝ) (hp : 0 < p) (hp4 : p ≤ 1 / 4) (hΔ : 0 < Δ)
    (hΔ2 : Δ ≤ 1 / 2) :
    0 < (1 - Δ) * p ^ 2 ∧ 0 < p - (1 - Δ) * p ^ 2 ∧ 0 < 1 - 2 * p + (1 - Δ) * p ^ 2 ∧
      (1 - Δ) * p ^ 2 + 2 * (p - (1 - Δ) * p ^ 2) + (1 - 2 * p + (1 - Δ) * p ^ 2) = 1 ∧
      (1 - Δ) * p ^ 2 + (p - (1 - Δ) * p ^ 2) = p ∧
      (1 - Δ) * p ^ 2 / (p * p) = 1 - Δ ∧
      ((1 - Δ) * p ^ 2 - p ^ 2) ^ 2 / p ^ 2 +
          2 * ((p - (1 - Δ) * p ^ 2 - p * (1 - p)) ^ 2 / (p * (1 - p))) +
          ((1 - 2 * p + (1 - Δ) * p ^ 2) - (1 - p) ^ 2) ^ 2 / (1 - p) ^ 2 =
        Δ ^ 2 * p ^ 2 / (1 - p) ^ 2 := by
  have h1Δ : 0 < 1 - Δ := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hp0 : p ≠ 0 := hp.ne'
  have hp1 : 1 - p ≠ 0 := h1p.ne'
  refine ⟨by positivity, ?_, ?_, by ring, by ring, ?_, ?_⟩
  · have : (1 - Δ) * p ≤ 1 / 4 := by nlinarith
    nlinarith
  · have : (0 : ℝ) ≤ (1 - Δ) * p ^ 2 := by positivity
    nlinarith
  · field_simp
  · field_simp
    ring

/-- `(1 + x)^M ≤ exp (M x)`. -/
theorem one_add_pow_le_exp_mul (x : ℝ) (hx : 0 ≤ x) (M : ℕ) :
    (1 + x) ^ M ≤ Real.exp (M * x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) M

/-- **Theorem 6(2), single-triplet threshold.** -/
public theorem thm6_2_single_threshold_proof (x : ℝ) (hx : 0 ≤ x) (M : ℕ)
    (hM : M * x < Real.log (5 / 4)) :
    (1 + x) ^ M - 1 < 1 / 4 ∧ (1 / 2) * Real.sqrt ((1 + x) ^ M - 1) < 1 / 4 := by
  have hexp : Real.exp (M * x) < 5 / 4 := by
    calc Real.exp (M * x) < Real.exp (Real.log (5 / 4)) := Real.exp_lt_exp.2 hM
      _ = 5 / 4 := Real.exp_log (by norm_num)
  have h1 : (1 + x) ^ M - 1 < 1 / 4 := by
    linarith [one_add_pow_le_exp_mul x hx M]
  refine ⟨h1, ?_⟩
  have h2 : Real.sqrt ((1 + x) ^ M - 1) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  linarith

/-- **Theorem 6(2), scan threshold.** -/
public theorem thm6_2_scan_threshold_proof (x : ℝ) (hx : 0 ≤ x) (M K : ℕ) (hK : 2 ≤ K)
    (hM : M * x < Real.log (1 + K / 4)) :
    (1 / (K : ℝ)) * ((1 + x) ^ M - 1) ≤ (1 / (K : ℝ)) * (Real.exp (M * x) - 1) ∧
      (1 / (K : ℝ)) * (Real.exp (M * x) - 1) < 1 / 4 := by
  have hKpos : (0 : ℝ) < K := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  refine ⟨?_, ?_⟩
  · have := one_add_pow_le_exp_mul x hx M
    have hK1 : (0 : ℝ) ≤ 1 / K := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hK1
  · have hexp : Real.exp (M * x) < 1 + K / 4 := by
      calc Real.exp (M * x) < Real.exp (Real.log (1 + K / 4)) := Real.exp_lt_exp.2 hM
        _ = 1 + K / 4 := Real.exp_log (by positivity)
    rw [one_div_mul_eq_div, div_lt_iff₀ hKpos]
    linarith

/-- **Theorem 6(2), logarithm comparison.** -/
public theorem thm6_2_log_proof (K : ℕ) (hK : 2 ≤ K) :
    (1 / 2) * Real.log K ≤ Real.log (1 + K / 4) ∧
      ((1 / 2) * Real.log (4 : ℝ) = Real.log (1 + (4 : ℝ) / 4)) := by
  have hKpos : (0 : ℝ) < K := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  refine ⟨?_, ?_⟩
  · have hsq : (K : ℝ) ≤ (1 + K / 4) ^ 2 := by nlinarith [sq_nonneg ((K : ℝ) / 4 - 1)]
    have hlog : Real.log K ≤ Real.log ((1 + K / 4) ^ 2) := Real.log_le_log hKpos hsq
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  · have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
    ring

end ChromatinGCI
