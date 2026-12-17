-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polynomial tests for an upper orthant of the unit cube

The polynomials 1 - (1 - x^n)^(n 2^n) are increasing in x on the unit interval.
They converge to the indicator of [1/2,1], including at the endpoint.
The transform proof only needs polynomial tests with nonnegative derivative. -/

noncomputable section
namespace ChromatinGCI.Royen

open MeasureTheory Polynomial Filter Topology Set

private def test (n : ℕ) : ℝ[X] := 1 - (1 - X^n)^(n * 2^n)

private lemma test_range (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (test n).eval x ∈ Icc (0 : ℝ) 1 := by
  simp only [test, eval_sub, eval_one, eval_pow, eval_X]
  have hu := sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2 (n := n))
  have hv := sub_le_self (1 : ℝ) (pow_nonneg hx.1 n)
  exact ⟨sub_nonneg.mpr (pow_le_one₀ hu hv), sub_le_self _ (pow_nonneg hu _)⟩

private lemma test_deriv (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ (derivative (test n)).eval x := by
  simp only [test, derivative_sub, derivative_one, derivative_pow, derivative_X,
    eval_sub, eval_one, eval_pow, eval_X, eval_mul, eval_C, zero_sub,
    mul_one, mul_neg, neg_neg]
  have hu := sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2 (n := n))
  have hx' := hx.1
  positivity

private lemma test_limit {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => (test n).eval x) atTop (𝓝 (if 1/2 ≤ x then (1:ℝ) else 0)) := by
  have hn (n : ℕ) : ((n * 2^n : ℕ) : ℝ) * x^n = (n:ℝ) * (2*x)^n := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow, mul_assoc]
  split
  · next h =>
    have ht : Tendsto (fun n : ℕ => (1 - x^n)^(n * 2^n)) atTop (𝓝 0) := by
      have hu : Tendsto (fun n : ℕ => (1 + (n:ℝ))⁻¹) atTop (𝓝 0) :=
        (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      refine squeeze_zero (fun n => pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2)) _)
        (fun n => ?_) hu
      have hp : 1 ≤ (2*x)^n := one_le_pow₀ (by linarith)
      have hk : 1 + (n:ℝ) ≤ (1 + x^n)^(n * 2^n) := by
        apply le_trans _ (one_add_mul_le_pow (a := x^n) _ (n * 2^n))
        · rw [hn]
          exact add_le_add_right (le_mul_of_one_le_right (Nat.cast_nonneg _) hp) _
        · exact le_trans (by norm_num : (-2:ℝ) ≤ 0) (pow_nonneg hx.1 _)
      rw [← one_div, le_div_iff₀ (by positivity)]
      refine (mul_le_mul_of_nonneg_left hk
        (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2)) _)).trans ?_
      rw [← mul_pow]
      apply pow_le_one₀
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2))
          (add_nonneg zero_le_one (pow_nonneg hx.1 n))
      · nlinarith only [sq_nonneg (x^n)]
    simpa only [test, eval_sub, eval_one, eval_pow, eval_X, sub_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).sub ht
  · next h =>
    have ht := tendsto_self_mul_const_pow_of_lt_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hx.1)
      (by linarith : 2*x < 1)
    refine squeeze_zero (fun n => (test_range n hx).1) (fun n => ?_) ht
    simp only [test, eval_sub, eval_one, eval_pow, eval_X]
    have hk := one_add_mul_le_pow
      (show (-2:ℝ) ≤ -(x^n) by linarith [pow_le_one₀ hx.1 hx.2 (n := n)]) (n * 2^n)
    rw [mul_neg, hn, ← sub_eq_add_neg, ← sub_eq_add_neg] at hk
    linarith only [hk]

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma expectation_limit (u : Ω → ι → ℝ) (hu : ∀ i, Measurable fun x => u x i)
    (hb : ∀ x i, u x i ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => ∫ x, ∏ i, (test n).eval (u x i) ∂μ) atTop
      (𝓝 (μ.real {x | ∀ i, 1/2 ≤ u x i})) := by
  classical
  let A := {x | ∀ i, 1/2 ≤ u x i}
  have hm : MeasurableSet A := by
    rw [show A = ⋂ i, {x | 1/2 ≤ u x i} by ext; simp [A]]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (hu i)
  rw [← integral_indicator_one hm]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ae_of_all _ fun x => ?_)
    (integrable_const _) (ae_of_all _ fun x => ?_)
  · exact (Finset.measurable_prod _ fun i _ =>
      (test n).continuous.measurable.comp (hu i)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => (test_range n (hb x i)).1)]
    exact Finset.prod_le_one₀ (fun i _ => (test_range n (hb x i)).1)
      (fun i _ => (test_range n (hb x i)).2)
  · have h := tendsto_finsetProd Finset.univ (fun i _ => test_limit (hb x i))
    have he : (∏ i, if 1/2 ≤ u x i then (1:ℝ) else 0) = A.indicator 1 x := by
      by_cases hy : x ∈ A
      · rw [indicator_of_mem hy]
        exact (Finset.prod_eq_one fun i _ => ite_eq_left (hy i)).trans rfl
      · rw [indicator_of_notMem hy]
        obtain ⟨i, hi⟩ := not_forall.mp hy
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    rwa [he] at h

/-- A comparison for products of increasing nonnegative polynomial tests
implies the desired probability comparison for a closed orthant. -/
public theorem orthant_of_polynomial (u v : Ω → ι → ℝ) (hu : ∀ i, Measurable fun x => u x i)
    (hv : ∀ i, Measurable fun x => v x i) (bu : ∀ x i, u x i ∈ Icc (0:ℝ) 1)
    (bv : ∀ x i, v x i ∈ Icc (0:ℝ) 1)
    (h : ∀ p : ℝ[X], (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ p.eval x) →
      (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ (derivative p).eval x) →
      (∫ x, ∏ i, p.eval (u x i) ∂μ) ≤ ∫ x, ∏ i, p.eval (v x i) ∂μ) :
    μ.real {x | ∀ i, 1/2 ≤ u x i} ≤ μ.real {x | ∀ i, 1/2 ≤ v x i} :=
  le_of_tendsto_of_tendsto (expectation_limit u hu bu) (expectation_limit v hv bv)
    (Eventually.of_forall fun n => h (test n) (fun _ hx => (test_range n hx).1)
      (fun _ hx => test_deriv n hx))

end ChromatinGCI.Royen
