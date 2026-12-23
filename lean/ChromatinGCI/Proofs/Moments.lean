-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Proofs.Tests
import Mathlib.Tactic.Ring

/-! # Nonnegative combinations of moments from product tests

A sum of monomials nonnegative on the cube stays nonnegative if each
coefficient is multiplied by the corresponding moment of a cube-valued law.
Three applications implement the exponent -3/2 without a density formula. -/

noncomputable section
namespace ChromatinGCI.Royen
open MeasureTheory Polynomial Set

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

@[expose] public def cubeMoment (μ : Measure Ω) (u : Ω → ι → ℝ) (k : ι → ℕ) : ℝ :=
  ∫ x, ∏ i, (u x i)^(k i) ∂μ

@[expose] public def indices (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℝ[X]) :=
  Fintype.piFinset (fun _ : ι => p.support)

private lemma deriv_as_sum (p : ℝ[X]) (x : ℝ) :
    x * (derivative p).eval x = ∑ n ∈ p.support, p.coeff n * n * x^n := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow, derivative_sum, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  cases n with
  | zero => simp
  | succ n =>
    simp only [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, eval_mul, eval_C,
      eval_pow, eval_X]
    rw [pow_succ x]
    ring

private lemma coeff_nonneg (p : ℝ[X]) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ p.eval x)
    (h1 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ (derivative p).eval x) (s : Finset ι)
    (z : ι → ℝ) (hz : ∀ i, z i ∈ Icc (0:ℝ) 1) :
    0 ≤ ∑ k ∈ indices ι p, ((∏ i, p.coeff (k i)) * (∏ i ∈ s, (k i : ℝ))) *
        ∏ i, z i ^ k i := by
  let f := fun (i : ι) (n : ℕ) => p.coeff n * (if i ∈ s then (n:ℝ) else 1) * z i ^ n
  have hf (i : ι) : 0 ≤ ∑ n ∈ p.support, f i n := by
    by_cases hi : i ∈ s
    · simpa [f, hi, deriv_as_sum] using mul_nonneg (hz i).1 (h1 _ (hz i))
    · simpa [f, hi, Polynomial.eval_eq_sum, Polynomial.sum] using h0 _ (hz i)
  have h := Finset.prod_nonneg (s := Finset.univ) fun i _ => hf i
  rw [Finset.prod_univ_sum] at h
  simpa only [indices, f, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter] using h

variable {u : Ω → ι → ℝ} (hu : ∀ i, Measurable fun x => u x i)
    (hb : ∀ x i, u x i ∈ Icc (0:ℝ) 1)

include hu hb

omit [DecidableEq ι] in
private lemma mono_integrable (k : ι → ℕ) :
    Integrable (fun x => ∏ i, (u x i)^(k i)) μ := by
  refine Integrable.of_bound
    (Finset.measurable_prod _ fun i _ => (hu i).pow_const (k i)).aestronglyMeasurable 1 ?_
  refine ae_of_all μ fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (hb x i).1 _)]
  exact Finset.prod_le_one₀ (fun i _ => pow_nonneg (hb x i).1 _) fun i _ =>
    pow_le_one₀ (hb x i).1 (hb x i).2

public lemma polynomial_expectation (p : ℝ[X]) :
    (∫ x, ∏ i, p.eval (u x i) ∂μ) =
      ∑ k ∈ indices ι p, (∏ i, p.coeff (k i)) * cubeMoment μ u k := by
  have he (x : Ω) : (∏ i, p.eval (u x i)) =
      ∑ k ∈ indices ι p, (∏ i, p.coeff (k i)) * ∏ i, u x i ^ k i := by
    simp only [Polynomial.eval_eq_sum, Polynomial.sum, Finset.prod_univ_sum, indices,
      Finset.prod_mul_distrib]
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ => (mono_integrable (μ := μ) hu hb k).const_mul
    (∏ i, p.coeff (k i)))]
  simp only [integral_const_mul, cubeMoment]

omit [DecidableEq ι] in
private lemma lift_moments (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Finset (ι → ℕ))
    (c : (ι → ℕ) → ℝ)
    (h : ∀ z : ι → ℝ, (∀ i, z i ∈ Icc (0:ℝ) 1) → 0 ≤ ∑ k ∈ T, c k * ∏ i, z i ^ k i)
    (z : ι → ℝ) (hz : ∀ i, z i ∈ Icc (0:ℝ) 1) :
    0 ≤ ∑ k ∈ T, c k * cubeMoment μ u k * ∏ i, z i ^ k i := by
  have hpos (x : Ω) := h (fun i => z i * u x i) (fun i =>
    ⟨mul_nonneg (hz i).1 (hb x i).1, (mul_le_of_le_one_left (hb x i).1 (hz i).2).trans (hb x i).2⟩)
  simp only [mul_pow, Finset.prod_mul_distrib, ← mul_assoc] at hpos
  have hi := integral_nonneg (μ := μ) (f := fun x =>
    ∑ k ∈ T, (c k * ∏ i, z i ^ k i) * ∏ i, u x i ^ k i) (fun x => hpos x)
  rw [integral_finsetSum _ (fun k _ => (mono_integrable (μ := μ) hu hb k).const_mul
    (c k * ∏ i, z i ^ k i))] at hi
  simp only [integral_const_mul] at hi
  refine hi.trans_eq (Finset.sum_congr rfl fun k _ => ?_)
  rw [cubeMoment, mul_right_comm]

public lemma cube_weight_nonneg (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ[X]) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ p.eval x)
    (h1 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ (derivative p).eval x) (s : Finset ι) :
    0 ≤ ∑ k ∈ indices ι p, (∏ i, p.coeff (k i)) * (∏ i ∈ s, (k i : ℝ)) *
        cubeMoment μ u k ^ 3 := by
  have h := lift_moments hu hb μ _ _ (coeff_nonneg p h0 h1 s)
  have h' := lift_moments hu hb μ _ _ h
  have h'' := lift_moments hu hb μ _ _ h' (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
  simpa only [one_pow, Finset.prod_const_one, mul_one, pow_succ, pow_zero, one_mul,
    mul_assoc] using h''

end ChromatinGCI.Royen
