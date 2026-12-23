-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License of 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Main.Quantile
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic

/-! # Theorem 3(2): the numerical value for `P_ij = P_jk = 1/2` in three dimensions -/

open MeasureTheory ProbabilityTheory Set Filter Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 0

noncomputable section
namespace ChromatinGCI

private def halfValueTaylor (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.range 12,
    (-1 : ℝ) ^ n * y ^ (2 * n + 3) /
      ((2 : ℝ) ^ n * (n.factorial : ℝ) * (2 * (n : ℝ) + 3))

private def halfValueTaylorUpper (y : ℝ) : ℝ :=
  halfValueTaylor y +
    y ^ 27 / ((2 : ℝ) ^ 12 * (Nat.factorial 12 : ℝ) * 27)

private def halfValueTaylorIntegrand (m : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range m,
    (-1 : ℝ) ^ n * t ^ (2 * n + 2) /
      ((2 : ℝ) ^ n * (n.factorial : ℝ))

private lemma halfValue_gamma_three_halves :
    Real.Gamma ((3 : ℝ) / 2) = Real.sqrt Real.pi / 2 := by
  rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Real.Gamma_one_half_eq]
  ring

private lemma halfValueTaylorIntegrand_continuous (m : ℕ) :
    Continuous (halfValueTaylorIntegrand m) := by
  unfold halfValueTaylorIntegrand
  fun_prop

private lemma halfValueTaylorIntegrand_integral (m : ℕ) (y : ℝ) :
    (∫ t in (0 : ℝ)..y, halfValueTaylorIntegrand m t) =
      ∑ n ∈ Finset.range m,
        (-1 : ℝ) ^ n * y ^ (2 * n + 3) /
          ((2 : ℝ) ^ n * (n.factorial : ℝ) * (2 * (n : ℝ) + 3)) := by
  unfold halfValueTaylorIntegrand
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro n hn
    have hfun :
        (fun t : ℝ =>
          (-1 : ℝ) ^ n * t ^ (2 * n + 2) /
            ((2 : ℝ) ^ n * (n.factorial : ℝ))) =
        (fun t : ℝ =>
          ((-1 : ℝ) ^ n / ((2 : ℝ) ^ n * (n.factorial : ℝ))) *
            t ^ (2 * n + 2)) := by
      funext t
      ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
    have hnexp : 2 * n + 2 + 1 = 2 * n + 3 := by omega
    rw [hnexp, zero_pow (by omega : 2 * n + 3 ≠ 0), sub_zero]
    push_cast
    rw [div_mul_div_comm]
    congr 1 <;> ring
  · intro n hn
    exact (by
      fun_prop : Continuous (fun t : ℝ =>
        (-1 : ℝ) ^ n * t ^ (2 * n + 2) /
          ((2 : ℝ) ^ n * (n.factorial : ℝ)))).intervalIntegrable _ _

private lemma halfValueTaylor_integral (y : ℝ) :
    (∫ t in (0 : ℝ)..y, halfValueTaylorIntegrand 12 t) =
      halfValueTaylor y := by
  simpa only [halfValueTaylor] using
    halfValueTaylorIntegrand_integral 12 y

private lemma halfValueTaylorUpper_integral (y : ℝ) :
    (∫ t in (0 : ℝ)..y, halfValueTaylorIntegrand 13 t) =
      halfValueTaylorUpper y := by
  rw [halfValueTaylorIntegrand_integral]
  norm_num [halfValueTaylorUpper, halfValueTaylor,
    Finset.sum_range_succ, Nat.factorial]

private lemma halfValue_radial_normalization :
    Real.sqrt (2 / Real.pi) *
      ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma ((3 : ℝ) / 2)) = 2 := by
  have hpow : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
    rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    ring
  rw [hpow, halfValue_gamma_three_halves]
  have hs :
      (Real.sqrt (2 / Real.pi) *
        (Real.sqrt 2 * Real.sqrt Real.pi)) ^ 2 = 4 := by
    rw [mul_pow, mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / Real.pi),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt Real.pi_pos.le]
    field_simp [ne_of_gt Real.pi_pos] <;> ring
  have hn :
      0 ≤ Real.sqrt (2 / Real.pi) *
        (Real.sqrt 2 * Real.sqrt Real.pi) := by
    positivity
  have hfactor :
      (Real.sqrt (2 / Real.pi) *
          (Real.sqrt 2 * Real.sqrt Real.pi) - 2) *
        (Real.sqrt (2 / Real.pi) *
          (Real.sqrt 2 * Real.sqrt Real.pi) + 2) = 0 := by
    nlinarith only [hs]
  have hroot :
      Real.sqrt (2 / Real.pi) *
        (Real.sqrt 2 * Real.sqrt Real.pi) = 2 := by
    rcases mul_eq_zero.mp hfactor with h | h
    · linarith only [h]
    · linarith only [h, hn]
  calc
    Real.sqrt (2 / Real.pi) *
        (2 * Real.sqrt 2 * (Real.sqrt Real.pi / 2)) =
        Real.sqrt (2 / Real.pi) *
          (Real.sqrt 2 * Real.sqrt Real.pi) := by ring
    _ = 2 := hroot

private lemma halfValue_chiSqPDF_three (x : ℝ) :
    chiSqPDF 3 x =
      (Real.sqrt (2 / Real.pi) / 2) *
        (Real.sqrt x * Real.exp (-x / 2)) := by
  have hD :
      (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma ((3 : ℝ) / 2) ≠ 0 := by
    rw [halfValue_gamma_three_halves]
    positivity
  have hcoeff :
      (1 : ℝ) /
          ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma ((3 : ℝ) / 2)) =
        Real.sqrt (2 / Real.pi) / 2 := by
    apply (div_eq_iff hD).2
    nlinarith only [halfValue_radial_normalization]
  unfold chiSqPDF
  norm_num only [Nat.cast_ofNat]
  rw [← Real.sqrt_eq_rpow]
  calc
    Real.sqrt x * Real.exp (-x / 2) /
        ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma ((3 : ℝ) / 2)) =
        ((1 : ℝ) /
          ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.Gamma ((3 : ℝ) / 2))) *
            (Real.sqrt x * Real.exp (-x / 2)) := by ring
    _ = (Real.sqrt (2 / Real.pi) / 2) *
        (Real.sqrt x * Real.exp (-x / 2)) := by rw [hcoeff]

private lemma halfValue_chiSqPDF_three_continuous :
    Continuous (chiSqPDF 3) := by
  have hfun :
      chiSqPDF 3 =
        fun x : ℝ =>
          (Real.sqrt (2 / Real.pi) / 2) *
            (Real.sqrt x * Real.exp (-x / 2)) := by
    funext x
    exact halfValue_chiSqPDF_three x
  rw [hfun]
  fun_prop

private lemma halfValue_radial_density {t : ℝ} (ht : 0 ≤ t) :
    chiSqPDF 3 (t ^ 2) * (2 * t) =
      Real.sqrt (2 / Real.pi) *
        (t ^ 2 * Real.exp (-(t ^ 2) / 2)) := by
  rw [halfValue_chiSqPDF_three, Real.sqrt_sq ht]
  ring

/-- Quadratic substitution for a continuous integrand. -/
private lemma halfValue_square_substitution
    (g : ℝ → ℝ) (hg : Continuous g) (y : ℝ) :
    (∫ x in (0 : ℝ)..y ^ 2, g x) =
      ∫ t in (0 : ℝ)..y, g (t ^ 2) * (2 * t) := by
  have hderiv :
      ∀ t ∈ uIcc (0 : ℝ) y,
        HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
    intro t ht
    convert! (hasDerivAt_id t).pow 2 using 1 <;> simp
  have hsub :=
    intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := y)
      (f := fun t : ℝ => t ^ 2)
      (f' := fun t : ℝ => 2 * t)
      (g := g) hderiv (by fun_prop) hg
  simpa using hsub.symm

/-- Radial substitution in the integral of the three-dimensional density. -/
private lemma chiSqCDF_three_radial_integral {y : ℝ} (hy : 0 ≤ y) :
    chiSqCDF 3 (y ^ 2) =
      Real.sqrt (2 / Real.pi) *
        ∫ t in (0 : ℝ)..y, t ^ 2 * Real.exp (-(t ^ 2) / 2) := by
  rw [(chiSqCDF_eq_integral (d := 3) (by norm_num) (sq_nonneg y)).2,
    halfValue_square_substitution
      (chiSqPDF 3) halfValue_chiSqPDF_three_continuous y,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hy] at ht
  exact halfValue_radial_density ht.1

/-- Identify the Taylor polynomial using the derivatives of `exp (-x)` at zero. -/
private lemma halfValue_exp_taylor_identity {x : ℝ} (hx : 0 < x) (n : ℕ) :
    taylorWithinEval (fun s : ℝ => Real.exp (-1 * s)) n (uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * x ^ k / (k.factorial : ℝ) := by
  rw [taylor_within_apply]
  apply Finset.sum_congr rfl
  intro k hk
  have hderiv :
      iteratedDerivWithin k (fun s : ℝ => Real.exp (-1 * s)) (uIcc 0 x) 0 =
        iteratedDeriv k (fun s : ℝ => Real.exp (-1 * s)) 0 := by
    apply iteratedDerivWithin_eq_iteratedDeriv <;>
      first
      | exact uniqueDiffOn_uIcc (ne_of_lt hx)
      | fun_prop
      | simp
  rw [hderiv, iteratedDeriv_exp_const_mul]
  simp only [mul_zero, Real.exp_zero, mul_one, sub_zero, smul_eq_mul]
  ring

/-- The signs of the Lagrange remainders give the two polynomial bounds. -/
private lemma halfValue_exp_polynomial_bounds {x : ℝ} (hx : 0 ≤ x) :
    (∑ n ∈ Finset.range 12,
      (-1 : ℝ) ^ n * x ^ n / (n.factorial : ℝ)) ≤ Real.exp (-x) ∧
      Real.exp (-x) ≤
        ∑ n ∈ Finset.range 13,
          (-1 : ℝ) ^ n * x ^ n / (n.factorial : ℝ) := by
  rcases eq_or_lt_of_le hx with (rfl | hx)
  · norm_num [Finset.sum_range_succ]
  constructor
  · obtain ⟨z, _, hr⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv
        (f := fun s : ℝ => Real.exp (-1 * s)) (n := 11)
        (ne_of_lt hx) (by fun_prop)
    have hd :
        0 ≤ iteratedDeriv 12 (fun s : ℝ => Real.exp (-1 * s)) z := by
      rw [iteratedDeriv_exp_const_mul]
      simpa only [show (-1 : ℝ) ^ 12 = 1 by norm_num,
        neg_mul, one_mul] using (Real.exp_pos (-z)).le
    have hrem :
        0 ≤ Real.exp (-1 * x) -
          taylorWithinEval (fun s : ℝ => Real.exp (-1 * s))
            11 (uIcc 0 x) 0 x := by
      rw [hr]
      exact div_nonneg
        (mul_nonneg hd (pow_nonneg (sub_nonneg.mpr hx.le) _))
        (by positivity)
    rw [halfValue_exp_taylor_identity hx 11] at hrem
    simpa only [neg_mul, one_mul] using (sub_nonneg.mp hrem)
  · obtain ⟨z, _, hr⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv
        (f := fun s : ℝ => Real.exp (-1 * s)) (n := 12)
        (ne_of_lt hx) (by fun_prop)
    have hd :
        iteratedDeriv 13 (fun s : ℝ => Real.exp (-1 * s)) z ≤ 0 := by
      rw [iteratedDeriv_exp_const_mul]
      simpa only [show (-1 : ℝ) ^ 13 = -1 by norm_num,
        neg_mul, one_mul] using
        (neg_nonpos.mpr (Real.exp_pos (-z)).le)
    have hrem :
        Real.exp (-1 * x) -
          taylorWithinEval (fun s : ℝ => Real.exp (-1 * s))
            12 (uIcc 0 x) 0 x ≤ 0 := by
      rw [hr]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hd
          (pow_nonneg (sub_nonneg.mpr hx.le) _))
        (by positivity)
    rw [halfValue_exp_taylor_identity hx 12] at hrem
    simpa only [neg_mul, one_mul] using (sub_nonpos.mp hrem)

/-- Factor the kernel Taylor polynomial into `t²` times an exponential polynomial. -/
private lemma halfValueTaylorIntegrand_eq_sum (m : ℕ) (t : ℝ) :
    halfValueTaylorIntegrand m t =
      t ^ 2 *
        ∑ n ∈ Finset.range m,
          (-1 : ℝ) ^ n * (t ^ 2 / 2) ^ n / (n.factorial : ℝ) := by
  unfold halfValueTaylorIntegrand
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have htwo : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfac : (n.factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  rw [pow_add, pow_mul, div_pow]
  field_simp [htwo, hfac] <;> ring

/-- The odd-degree Taylor polynomial is a lower bound for `exp (-t²/2)`,
and the next even-degree polynomial is an upper bound, after multiplication by `t²`. -/
private lemma halfValue_exp_taylor_enclosure {t : ℝ} (ht : 0 ≤ t) :
    halfValueTaylorIntegrand 12 t ≤ t ^ 2 * Real.exp (-(t ^ 2) / 2) ∧
      t ^ 2 * Real.exp (-(t ^ 2) / 2) ≤ halfValueTaylorIntegrand 13 t := by
  have hx : 0 ≤ t ^ 2 / 2 :=
    div_nonneg (pow_nonneg ht _) (by norm_num)
  obtain ⟨hl, hu⟩ := halfValue_exp_polynomial_bounds hx
  have harg : -(t ^ 2 / 2) = -(t ^ 2) / 2 := by ring
  rw [harg] at hl hu
  constructor
  · rw [halfValueTaylorIntegrand_eq_sum]
    exact mul_le_mul_of_nonneg_left hl (sq_nonneg t)
  · rw [halfValueTaylorIntegrand_eq_sum]
    exact mul_le_mul_of_nonneg_left hu (sq_nonneg t)

/-- Integrate the pointwise Taylor bounds and apply the radial normalization. -/
private lemma chiSqCDF_three_taylor_enclosure {y : ℝ} (hy : 0 ≤ y) :
    Real.sqrt (2 / Real.pi) * halfValueTaylor y ≤ chiSqCDF 3 (y ^ 2) ∧
      chiSqCDF 3 (y ^ 2) ≤
        Real.sqrt (2 / Real.pi) * halfValueTaylorUpper y := by
  have hkernel :
      IntervalIntegrable
        (fun t : ℝ => t ^ 2 * Real.exp (-(t ^ 2) / 2)) volume 0 y :=
    (by
      fun_prop : Continuous
        (fun t : ℝ => t ^ 2 * Real.exp (-(t ^ 2) / 2))).intervalIntegrable _ _
  have hl :
      (∫ t in (0 : ℝ)..y, halfValueTaylorIntegrand 12 t) ≤
        ∫ t in (0 : ℝ)..y, t ^ 2 * Real.exp (-(t ^ 2) / 2) := by
    apply intervalIntegral.integral_mono_on hy
      ((halfValueTaylorIntegrand_continuous 12).intervalIntegrable _ _) hkernel
    intro t ht
    exact (halfValue_exp_taylor_enclosure ht.1).1
  have hu :
      (∫ t in (0 : ℝ)..y, t ^ 2 * Real.exp (-(t ^ 2) / 2)) ≤
        ∫ t in (0 : ℝ)..y, halfValueTaylorIntegrand 13 t := by
    apply intervalIntegral.integral_mono_on hy hkernel
      ((halfValueTaylorIntegrand_continuous 13).intervalIntegrable _ _)
    intro t ht
    exact (halfValue_exp_taylor_enclosure ht.1).2
  rw [halfValueTaylor_integral] at hl
  rw [halfValueTaylorUpper_integral] at hu
  constructor
  · rw [chiSqCDF_three_radial_integral hy]
    exact mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _)
  · rw [chiSqCDF_three_radial_integral hy]
    exact mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)

private lemma halfValueCoefficient_bounds :
    (0.79788455 : ℝ) ≤ Real.sqrt (2 / Real.pi) ∧
      Real.sqrt (2 / Real.pi) ≤ (0.79788457 : ℝ) := by
  have hsq : (Real.sqrt (2 / Real.pi)) ^ 2 = 2 / Real.pi :=
    Real.sq_sqrt (by positivity)
  have hlo : (0.79788455 : ℝ) ^ 2 < 2 / Real.pi := by
    apply (lt_div_iff₀ Real.pi_pos).2
    nlinarith [Real.pi_lt_d20]
  have hhi : 2 / Real.pi < (0.79788457 : ℝ) ^ 2 := by
    apply (div_lt_iff₀ Real.pi_pos).2
    nlinarith [Real.pi_gt_d20]
  constructor <;> nlinarith [Real.sqrt_nonneg (2 / Real.pi)]

private lemma halfValue_cdf_bounds {y l u : ℝ}
    (hy : 0 ≤ y)
    (hP : 0 ≤ halfValueTaylor y)
    (hl : l < (0.79788455 : ℝ) * halfValueTaylor y)
    (hu : (0.79788457 : ℝ) * halfValueTaylorUpper y < u) :
    l < chiSqCDF 3 (y ^ 2) ∧ chiSqCDF 3 (y ^ 2) < u := by
  have hU : 0 ≤ halfValueTaylorUpper y := by
    unfold halfValueTaylorUpper
    apply add_nonneg hP
    exact div_nonneg (pow_nonneg hy _) (by norm_num [Nat.factorial])
  obtain ⟨hcl, hcu⟩ := halfValueCoefficient_bounds
  obtain ⟨hFl, hFu⟩ := chiSqCDF_three_taylor_enclosure hy
  constructor
  · exact lt_of_lt_of_le hl
      ((mul_le_mul_of_nonneg_right hcl hP).trans hFl)
  · exact lt_of_le_of_lt
      (hFu.trans (mul_le_mul_of_nonneg_right hcu hU)) hu

private def halfValueLo : ℝ := 1538172 / 1000000

private def halfValueHi : ℝ := 1538173 / 1000000

private lemma halfValue_numerical_brackets :
    chiSqCDF 3 (halfValueLo ^ 2) < (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) < chiSqCDF 3 (halfValueHi ^ 2) ∧
      (0.101622 : ℝ) < chiSqCDF 3 ((halfValueLo / 2) ^ 2) ∧
      chiSqCDF 3 ((halfValueHi / 2) ^ 2) < (0.101624 : ℝ) := by
  have h₁ :
      (0 : ℝ) < chiSqCDF 3 (halfValueLo ^ 2) ∧
        chiSqCDF 3 (halfValueLo ^ 2) < (1 / 2 : ℝ) := by
    apply halfValue_cdf_bounds <;>
      norm_num [halfValueLo, halfValueTaylor, halfValueTaylorUpper,
        Finset.sum_range_succ, Nat.factorial]
  have h₂ :
      (1 / 2 : ℝ) < chiSqCDF 3 (halfValueHi ^ 2) ∧
        chiSqCDF 3 (halfValueHi ^ 2) < (1 : ℝ) := by
    apply halfValue_cdf_bounds <;>
      norm_num [halfValueHi, halfValueTaylor, halfValueTaylorUpper,
        Finset.sum_range_succ, Nat.factorial]
  have h₃ :
      (0.101622 : ℝ) < chiSqCDF 3 ((halfValueLo / 2) ^ 2) ∧
        chiSqCDF 3 ((halfValueLo / 2) ^ 2) < (0.101624 : ℝ) := by
    apply halfValue_cdf_bounds <;>
      norm_num [halfValueLo, halfValueTaylor, halfValueTaylorUpper,
        Finset.sum_range_succ, Nat.factorial]
  have h₄ :
      (0.101622 : ℝ) < chiSqCDF 3 ((halfValueHi / 2) ^ 2) ∧
        chiSqCDF 3 ((halfValueHi / 2) ^ 2) < (0.101624 : ℝ) := by
    apply halfValue_cdf_bounds <;>
      norm_num [halfValueHi, halfValueTaylor, halfValueTaylorUpper,
        Finset.sum_range_succ, Nat.factorial]
  exact ⟨h₁.2, h₂.1, h₃.1, h₄.2⟩

/-- `F_{χ²_3}(F_{χ²_3}^{-1}(1/2)/4) = 0.101623…`, more than `1016` times `10⁻⁴`. -/
public theorem half_value_proof :
    |chiSqCDF 3 (chiSqInv 3 (1 / 2) / 4) - 0.101623| < 0.000001 ∧
      1016 * (10 : ℝ) ^ (-4 : ℤ) < chiSqCDF 3 (chiSqInv 3 (1 / 2) / 4) := by
  obtain ⟨hmedLo, hmedHi, hsmallLo, hsmallHi⟩ :=
    halfValue_numerical_brackets
  obtain ⟨hqpos, hqeq, _⟩ :=
    chiSq_quantile_spec (d := 3) (p := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
  have hqLo : halfValueLo ^ 2 ≤ chiSqInv 3 (1 / 2) := by
    apply le_of_chiSqCDF_le (d := 3) (by norm_num)
      (sq_nonneg _) (le_of_lt hqpos)
    rw [hqeq]
    exact le_of_lt hmedLo
  have hqHi : chiSqInv 3 (1 / 2) ≤ halfValueHi ^ 2 := by
    apply le_of_chiSqCDF_le (d := 3) (by norm_num)
      (le_of_lt hqpos) (sq_nonneg _)
    rw [hqeq]
    exact le_of_lt hmedHi
  have hlo :
      (0.101622 : ℝ) < chiSqCDF 3 (chiSqInv 3 (1 / 2) / 4) := by
    apply lt_of_lt_of_le hsmallLo
    exact (chiSqCDF_monotone (d := 3)) (by nlinarith [hqLo])
  have hhi :
      chiSqCDF 3 (chiSqInv 3 (1 / 2) / 4) < (0.101624 : ℝ) := by
    apply lt_of_le_of_lt _ hsmallHi
    exact (chiSqCDF_monotone (d := 3)) (by nlinarith [hqHi])
  constructor
  · rw [abs_lt]
    constructor <;> linarith
  · have hsmall :
        1016 * (10 : ℝ) ^ (-4 : ℤ) < (0.101622 : ℝ) := by
      norm_num
    exact hsmall.trans hlo

end ChromatinGCI
