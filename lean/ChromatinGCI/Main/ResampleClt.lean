-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Main.SampleMean
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # The limit law of a resampled mean -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction

noncomputable section
namespace ChromatinGCI

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma sum_const_euclidean {M : ℕ} (z : EuclideanSpace ℝ κ) :
    (∑ _ : Fin M, z) = (M : ℝ) • z := by
  calc
    (∑ _ : Fin M, z) = ∑ _ : Fin M, (1 : ℝ) • z := by simp
    _ = (∑ _ : Fin M, (1 : ℝ)) • z := by rw [Finset.sum_smul]
    _ = (M : ℝ) • z := by simp

private lemma sum_sub_sampleMean {M : ℕ} (y : Fin M → EuclideanSpace ℝ κ) :
    (∑ m, (y m - sampleMean y)) = 0 := by
  classical
  by_cases hM : M = 0
  · subst M
    simp [sampleMean]
  · have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
    rw [Finset.sum_sub_distrib, sum_const_euclidean, sampleMean,
      smul_smul, mul_inv_cancel₀ hMr, one_smul, sub_self]

private lemma sum_inner_sub_sampleMean {M : ℕ}
    (y : Fin M → EuclideanSpace ℝ κ) (s : EuclideanSpace ℝ κ) :
    (∑ m, inner ℝ s (y m - sampleMean y)) = 0 := by
  rw [← inner_sum, sum_sub_sampleMean]
  simp

private lemma sampleMean_comp_sub {M : ℕ}
    (y : Fin M → EuclideanSpace ℝ κ) (I : Fin M → Fin M) :
    sampleMean (y ∘ I) - sampleMean y =
      (M : ℝ)⁻¹ • ∑ l, (y (I l) - sampleMean y) := by
  classical
  by_cases hM : M = 0
  · subst M
    simp [sampleMean]
  · have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
    change
      (M : ℝ)⁻¹ • (∑ l : Fin M, y (I l)) - sampleMean y =
        (M : ℝ)⁻¹ • ∑ l : Fin M, (y (I l) - sampleMean y)
    rw [Finset.sum_sub_distrib, sum_const_euclidean, smul_sub,
      smul_smul, inv_mul_cancel₀ hMr, one_smul]

private lemma sqrt_nat_mul_inv (M : ℕ) :
    √(M : ℝ) * (M : ℝ)⁻¹ = (√(M : ℝ))⁻¹ := by
  calc
    √(M : ℝ) * (M : ℝ)⁻¹ =
        √(M : ℝ) * (√(M : ℝ) * √(M : ℝ))⁻¹ := by
      rw [Real.mul_self_sqrt (Nat.cast_nonneg M)]
    _ = (√(M : ℝ))⁻¹ := by
      by_cases h : √(M : ℝ) = 0
      · simp [h]
      · rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

private lemma resample_eq_inv_sqrt_sum {M : ℕ}
    (y : Fin M → EuclideanSpace ℝ κ) (I : Fin M → Fin M) :
    √(M : ℝ) • (sampleMean (y ∘ I) - sampleMean y) =
      (√(M : ℝ))⁻¹ • ∑ l, (y (I l) - sampleMean y) := by
  rw [sampleMean_comp_sub, smul_smul, sqrt_nat_mul_inv]

/-- The exponential of the resampled sum factors before taking its expectation. -/
private lemma resample_exp_eq_prod {M : ℕ}
    (y : Fin M → EuclideanSpace ℝ κ) (s : EuclideanSpace ℝ κ)
    (I : Fin M → Fin M) :
    Complex.exp
        (Complex.ofReal
          (inner ℝ s (√(M : ℝ) • (sampleMean (y ∘ I) - sampleMean y))) *
            Complex.I) =
      ∏ l : Fin M,
        Complex.exp
          (Complex.ofReal
            ((√(M : ℝ))⁻¹ * inner ℝ s (y (I l) - sampleMean y)) *
              Complex.I) := by
  rw [resample_eq_inv_sqrt_sum]
  simp only [inner_smul_right, inner_sum, Finset.mul_sum,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Complex.exp_sum]

/-- Summing a product over all index strings gives a power of a single sum. -/
private lemma sum_prod_fin (M : ℕ) (f : Fin M → ℂ) :
    (∑ I : Fin M → Fin M, ∏ l : Fin M, f (I l)) =
      (∑ m : Fin M, f m) ^ M := by
  classical
  have h := Finset.prod_univ_sum
    (fun _ : Fin M => (Finset.univ : Finset (Fin M)))
    (fun (_ : Fin M) (m : Fin M) => f m)
  simpa only [Fintype.piFinset_univ, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] using h.symm

/-- The normalized finite-sum version of independence under uniform resampling.
This also covers `M = 0`, when the space of index strings is a singleton. -/
private lemma average_prod_fin (M : ℕ) (f : Fin M → ℂ) :
    (Fintype.card (Fin M → Fin M) : ℂ)⁻¹ *
        (∑ I : Fin M → Fin M, ∏ l : Fin M, f (I l)) =
      ((M : ℂ)⁻¹ * ∑ m : Fin M, f m) ^ M := by
  rw [sum_prod_fin]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_pow, inv_pow]

/-- The finite uniform average of the resampled characteristic-function integrand.
The inner product on the left has the same argument order as `charFun`. -/
private lemma resample_exp_average_eq_pow {M : ℕ}
    (y : Fin M → EuclideanSpace ℝ κ) (s : EuclideanSpace ℝ κ) :
    (Fintype.card (Fin M → Fin M) : ℂ)⁻¹ *
        (∑ I : Fin M → Fin M,
          Complex.exp
            (Complex.ofReal
              (inner ℝ (√(M : ℝ) • (sampleMean (y ∘ I) - sampleMean y)) s) *
                Complex.I)) =
      ((M : ℂ)⁻¹ *
        ∑ m : Fin M,
          Complex.exp
            (Complex.ofReal
              ((√(M : ℝ))⁻¹ * inner ℝ s (y m - sampleMean y)) *
                Complex.I)) ^ M := by
  classical
  have hprod (I : Fin M → Fin M) :
      Complex.exp
          (Complex.ofReal
            (inner ℝ (√(M : ℝ) • (sampleMean (y ∘ I) - sampleMean y)) s) *
              Complex.I) =
        ∏ l : Fin M,
          Complex.exp
            (Complex.ofReal
              ((√(M : ℝ))⁻¹ * inner ℝ s (y (I l) - sampleMean y)) *
                Complex.I) := by
    rw [real_inner_comm]
    exact resample_exp_eq_prod y s I
  simp_rw [hprod]
  exact average_prod_fin M
    (fun m =>
      Complex.exp
        (Complex.ofReal
          ((√(M : ℝ))⁻¹ * inner ℝ s (y m - sampleMean y)) *
            Complex.I))

/-- Integration against a finite uniform law is the normalized finite sum. -/
private lemma integral_uniformOn_univ_complex
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : α → ℂ) :
    (∫ a, f a ∂uniformOn (univ : Set α)) =
      (Fintype.card α : ℂ)⁻¹ * ∑ a, f a := by
  classical
  have hf : Integrable f (uniformOn (univ : Set α)) := by
    by_cases hα : Nonempty α
    · letI : IsProbabilityMeasure (uniformOn (univ : Set α)) :=
        isProbabilityMeasure_uniformOn (toFinite _)
          ⟨Classical.choice hα, mem_univ _⟩
      refine Integrable.of_bound
        (measurable_of_finite f).aestronglyMeasurable
        (∑ a, ‖f a‖) ?_
      exact Filter.Eventually.of_forall fun a =>
        Finset.single_le_sum (fun b _ => norm_nonneg (f b)) (Finset.mem_univ a)
    · have hfzero : f = 0 := by
        funext a
        exact (hα ⟨a⟩).elim
      rw [hfzero]
      exact integrable_zero _ _ _
  calc
    (∫ a, f a ∂uniformOn (univ : Set α)) =
        ∑ a, (Fintype.card α : ℝ)⁻¹ • f a := by
      rw [integral_fintype hf]
      apply Finset.sum_congr rfl
      intro a ha
      congr 1
      simp [measureReal_def, uniformOn_univ]
    _ = (Fintype.card α : ℂ)⁻¹ * ∑ a, f a := by
      rw [← Finset.smul_sum]
      simp [RCLike.real_smul_eq_coe_mul]

private lemma measurable_resample_statistic {M : ℕ}
    (y : Fin M → EuclideanSpace ℝ κ) :
    Measurable
      (fun I : Fin M → Fin M =>
        √(M : ℝ) • (sampleMean (y ∘ I) - sampleMean y)) := by
  exact measurable_of_finite _

private lemma measurable_centered_resample_statistic {M : ℕ}
    (y : Fin M → EuclideanSpace ℝ κ) :
    Measurable
      (fun I : Fin M → Fin M =>
        (√(M : ℝ))⁻¹ • ∑ l : Fin M, (y (I l) - sampleMean y)) := by
  exact measurable_of_finite _

/-- The exact characteristic function of the bootstrap mean, including `M = 0`. -/
private lemma charFun_bootLaw_sampleMean {M : ℕ}
    (y : Fin M → EuclideanSpace ℝ κ) (s : EuclideanSpace ℝ κ) :
    charFun
        (bootLaw (fun z : Fin M → EuclideanSpace ℝ κ => sampleMean z) y) s =
      ((M : ℂ)⁻¹ *
        ∑ m : Fin M,
          Complex.exp
            (Complex.ofReal
              ((√(M : ℝ))⁻¹ * inner ℝ s (y m - sampleMean y)) *
                Complex.I)) ^ M := by
  change
    charFun
      ((uniformOn (univ : Set (Fin M → Fin M))).map
        (fun I : Fin M → Fin M =>
          √(M : ℝ) • (sampleMean (y ∘ I) - sampleMean y))) s = _
  rw [charFun_apply,
    integral_map (measurable_resample_statistic y).aemeasurable (by fun_prop)]
  rw [integral_uniformOn_univ_complex]
  exact resample_exp_average_eq_pow y s

/-- The same characteristic-function identity for the centered-sum formulation. -/
private lemma charFun_centered_resample_eq_pow {M : ℕ}
    (y : Fin M → EuclideanSpace ℝ κ) (s : EuclideanSpace ℝ κ) :
    charFun
        ((uniformOn (univ : Set (Fin M → Fin M))).map
          (fun I : Fin M → Fin M =>
            (√(M : ℝ))⁻¹ • ∑ l : Fin M, (y (I l) - sampleMean y))) s =
      ((M : ℂ)⁻¹ *
        ∑ m : Fin M,
          Complex.exp
            (Complex.ofReal
              ((√(M : ℝ))⁻¹ * inner ℝ s (y m - sampleMean y)) *
                Complex.I)) ^ M := by
  have hstat :
      (fun I : Fin M → Fin M =>
        (√(M : ℝ))⁻¹ • ∑ l : Fin M, (y (I l) - sampleMean y)) =
      (fun I : Fin M → Fin M =>
        √(M : ℝ) • (sampleMean (y ∘ I) - sampleMean y)) := by
    funext I
    exact (resample_eq_inv_sqrt_sum y I).symm
  rw [hstat]
  exact charFun_bootLaw_sampleMean y s

private lemma tendsto_inv_sqrt_nat :
    Tendsto (fun M : ℕ => (√(M : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) := by
  exact tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private lemma norm_sampleMean_le {M : ℕ}
    (y : Fin M → EuclideanSpace ℝ κ) {C : ℝ}
    (hC : 0 ≤ C) (hy : ∀ m, ‖y m‖ ≤ C) :
    ‖sampleMean y‖ ≤ C := by
  classical
  by_cases hM : M = 0
  · subst M
    simpa [sampleMean] using hC
  · have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
    have hinv : 0 ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg M)
    calc
      ‖sampleMean y‖ = (M : ℝ)⁻¹ * ‖∑ m, y m‖ := by
        simp only [sampleMean, norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv]
      _ ≤ (M : ℝ)⁻¹ * ∑ m, ‖y m‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hinv
      _ ≤ (M : ℝ)⁻¹ * ∑ _ : Fin M, C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hy m) hinv
      _ = C := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ hMr, one_mul]

private lemma norm_sub_sampleMean_le {M : ℕ}
    (y : Fin M → EuclideanSpace ℝ κ) {C : ℝ}
    (hC : 0 ≤ C) (hy : ∀ m, ‖y m‖ ≤ C) (m : Fin M) :
    ‖y m - sampleMean y‖ ≤ 2 * C := by
  calc
    ‖y m - sampleMean y‖ ≤ ‖y m‖ + ‖sampleMean y‖ := norm_sub_le _ _
    _ ≤ C + C := add_le_add (hy m) (norm_sampleMean_le y hC hy)
    _ = 2 * C := (two_mul C).symm

private lemma abs_inner_sub_sampleMean_le {M : ℕ}
    (y : Fin M → EuclideanSpace ℝ κ) {C : ℝ}
    (hC : 0 ≤ C) (hy : ∀ m, ‖y m‖ ≤ C)
    (s : EuclideanSpace ℝ κ) (m : Fin M) :
    |inner ℝ s (y m - sampleMean y)| ≤ ‖s‖ * (2 * C) := by
  calc
    |inner ℝ s (y m - sampleMean y)| =
        ‖inner ℝ s (y m - sampleMean y)‖ := by
      rw [Real.norm_eq_abs]
    _ ≤ ‖s‖ * ‖y m - sampleMean y‖ := norm_inner_le_norm _ _
    _ ≤ ‖s‖ * (2 * C) :=
      mul_le_mul_of_nonneg_left
        (norm_sub_sampleMean_le y hC hy m) (norm_nonneg s)

private lemma abs_resample_scalar_argument_le {M : ℕ}
    (y : Fin M → EuclideanSpace ℝ κ) {C : ℝ}
    (hC : 0 ≤ C) (hy : ∀ m, ‖y m‖ ≤ C)
    (s : EuclideanSpace ℝ κ) (m : Fin M) :
    |(√(M : ℝ))⁻¹ * inner ℝ s (y m - sampleMean y)| ≤
      (√(M : ℝ))⁻¹ * (‖s‖ * (2 * C)) := by
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_left
    (abs_inner_sub_sampleMean_le y hC hy s m)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- Bounded observations make every argument in a row of the exponential sum
uniformly small as the row length tends to infinity. -/
private lemma eventually_abs_resample_scalar_argument_lt
    (y : ℕ → EuclideanSpace ℝ κ) {C : ℝ}
    (hy : ∀ m, ‖y m‖ ≤ C) (s : EuclideanSpace ℝ κ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ m : Fin M,
      |(√(M : ℝ))⁻¹ *
        inner ℝ s (y m - sampleMean fun j : Fin M => y j)| < ε := by
  have hC : 0 ≤ C := (norm_nonneg (y 0)).trans (hy 0)
  have hlim :
      Tendsto
        (fun M : ℕ => (√(M : ℝ))⁻¹ * (‖s‖ * (2 * C)))
        atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using
      tendsto_inv_sqrt_nat.mul_const (‖s‖ * (2 * C))
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with M hM
  intro m
  exact
    (abs_resample_scalar_argument_le
      (fun j : Fin M => y j) hC (fun j => hy j) s m).trans_lt hM

/-- A cubic bound for the quadratic Taylor remainder on the imaginary axis. -/
private lemma norm_exp_mul_I_sub_quadratic_le
    (x : ℝ) (hx : |x| ≤ 1) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1 -
        (x : ℂ) * Complex.I + (x : ℂ) ^ 2 / 2‖ ≤
      |x| ^ 3 * Real.exp 1 := by
  have hpoly :
      (∑ m ∈ Finset.range 3,
        ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)) =
        1 + (x : ℂ) * Complex.I - (x : ℂ) ^ 2 / 2 := by
    norm_num [Finset.sum_range_succ, mul_pow, Complex.I_sq] <;> ring
  have hnorm : ‖(x : ℂ) * Complex.I‖ = |x| := by
    simp
  calc
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1 -
        (x : ℂ) * Complex.I + (x : ℂ) ^ 2 / 2‖ =
        ‖Complex.exp ((x : ℂ) * Complex.I) -
          ∑ m ∈ Finset.range 3,
            ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)‖ := by
      rw [hpoly]
      congr 1 <;> ring
    _ ≤ ‖(x : ℂ) * Complex.I‖ ^ 3 *
        Real.exp ‖(x : ℂ) * Complex.I‖ :=
      Complex.norm_exp_sub_sum_le_norm_mul_exp _ 3
    _ = |x| ^ 3 * Real.exp |x| := by rw [hnorm]
    _ ≤ |x| ^ 3 * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx)
        (pow_nonneg (abs_nonneg x) 3)

/-- Summing the Taylor estimates cancels the linear term in a centered row. -/
private lemma norm_sum_exp_mul_I_sub_quadratic_le {M : ℕ}
    (u : Fin M → ℝ) (hu : ∀ m, |u m| ≤ 1)
    (hsum : ∑ m, u m = 0) :
    ‖(∑ m, Complex.exp ((u m : ℂ) * Complex.I)) -
        (M : ℂ) + (∑ m, (u m : ℂ) ^ 2) / 2‖ ≤
      (∑ m, |u m| ^ 3) * Real.exp 1 := by
  classical
  have hcancel : (∑ m, (u m : ℂ) * Complex.I) = 0 := by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum]
    simp
  have hrem :
      (∑ m, Complex.exp ((u m : ℂ) * Complex.I)) -
          (M : ℂ) + (∑ m, (u m : ℂ) ^ 2) / 2 =
        ∑ m, (Complex.exp ((u m : ℂ) * Complex.I) - 1 -
          (u m : ℂ) * Complex.I + (u m : ℂ) ^ 2 / 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_div, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hcancel, sub_zero]
  rw [hrem]
  calc
    ‖∑ m, (Complex.exp ((u m : ℂ) * Complex.I) - 1 -
        (u m : ℂ) * Complex.I + (u m : ℂ) ^ 2 / 2)‖ ≤
        ∑ m, ‖Complex.exp ((u m : ℂ) * Complex.I) - 1 -
          (u m : ℂ) * Complex.I + (u m : ℂ) ^ 2 / 2‖ :=
      norm_sum_le _ _
    _ ≤ ∑ m, |u m| ^ 3 * Real.exp 1 :=
      Finset.sum_le_sum fun m _ =>
        norm_exp_mul_I_sub_quadratic_le (u m) (hu m)
    _ = (∑ m, |u m| ^ 3) * Real.exp 1 := by
      rw [Finset.sum_mul]

private lemma sum_sq_resample_scalar_argument {M : ℕ}
    (y : Fin M → EuclideanSpace ℝ κ) (s : EuclideanSpace ℝ κ) :
    (∑ m, ((√(M : ℝ))⁻¹ * inner ℝ s (y m - sampleMean y)) ^ 2) =
      (M : ℝ)⁻¹ * ∑ m, (inner ℝ s (y m - sampleMean y)) ^ 2 := by
  simp_rw [mul_pow]
  rw [← Finset.mul_sum, inv_pow, Real.sq_sqrt (Nat.cast_nonneg M)]

/-- The sum of cubic errors is of order `M⁻¹ᐟ²`, including the empty row. -/
private lemma sum_cube_abs_resample_scalar_argument_le {M : ℕ}
    (y : Fin M → EuclideanSpace ℝ κ) {C : ℝ}
    (hC : 0 ≤ C) (hy : ∀ m, ‖y m‖ ≤ C)
    (s : EuclideanSpace ℝ κ) :
    (∑ m, |(√(M : ℝ))⁻¹ *
        inner ℝ s (y m - sampleMean y)| ^ 3) ≤
      (√(M : ℝ))⁻¹ * (‖s‖ * (2 * C)) ^ 3 := by
  classical
  by_cases hM : M = 0
  · subst M
    simp
  · have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
    have hscale : (M : ℝ) * ((√(M : ℝ))⁻¹) ^ 2 = 1 := by
      rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg M), mul_inv_cancel₀ hMr]
    calc
      (∑ m, |(√(M : ℝ))⁻¹ *
          inner ℝ s (y m - sampleMean y)| ^ 3) ≤
          ∑ _ : Fin M, ((√(M : ℝ))⁻¹ * (‖s‖ * (2 * C))) ^ 3 := by
        apply Finset.sum_le_sum
        intro m hm
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_resample_scalar_argument_le y hC hy s m) 3
      _ = (M : ℝ) *
          ((√(M : ℝ))⁻¹ * (‖s‖ * (2 * C))) ^ 3 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      _ = ((M : ℝ) * ((√(M : ℝ))⁻¹) ^ 2) *
          (√(M : ℝ))⁻¹ * (‖s‖ * (2 * C)) ^ 3 := by
        ring
      _ = (√(M : ℝ))⁻¹ * (‖s‖ * (2 * C)) ^ 3 := by
        rw [hscale, one_mul]

/-- A quantitative bound for the whole row's quadratic Taylor remainder. -/
private lemma resample_exp_sum_quadratic_remainder_le {M : ℕ}
    (y : Fin M → EuclideanSpace ℝ κ) {C : ℝ}
    (hC : 0 ≤ C) (hy : ∀ m, ‖y m‖ ≤ C)
    (s : EuclideanSpace ℝ κ)
    (hsmall : ∀ m, |(√(M : ℝ))⁻¹ *
      inner ℝ s (y m - sampleMean y)| ≤ 1) :
    ‖(∑ m, Complex.exp
          (Complex.ofReal
            ((√(M : ℝ))⁻¹ * inner ℝ s (y m - sampleMean y)) *
              Complex.I)) -
        (M : ℂ) +
        (∑ m, (Complex.ofReal
          ((√(M : ℝ))⁻¹ * inner ℝ s (y m - sampleMean y))) ^ 2) / 2‖ ≤
      (√(M : ℝ))⁻¹ * (‖s‖ * (2 * C)) ^ 3 * Real.exp 1 := by
  have hcancel :
      (∑ m, (√(M : ℝ))⁻¹ * inner ℝ s (y m - sampleMean y)) = 0 := by
    rw [← Finset.mul_sum, sum_inner_sub_sampleMean, mul_zero]
  calc
    ‖(∑ m, Complex.exp
          (Complex.ofReal
            ((√(M : ℝ))⁻¹ * inner ℝ s (y m - sampleMean y)) *
              Complex.I)) -
        (M : ℂ) +
        (∑ m, (Complex.ofReal
          ((√(M : ℝ))⁻¹ * inner ℝ s (y m - sampleMean y))) ^ 2) / 2‖ ≤
        (∑ m, |(√(M : ℝ))⁻¹ *
          inner ℝ s (y m - sampleMean y)| ^ 3) * Real.exp 1 :=
      norm_sum_exp_mul_I_sub_quadratic_le _ hsmall hcancel
    _ ≤ (√(M : ℝ))⁻¹ * (‖s‖ * (2 * C)) ^ 3 * Real.exp 1 :=
      mul_le_mul_of_nonneg_right
        (sum_cube_abs_resample_scalar_argument_le y hC hy s)
        (Real.exp_pos 1).le

/-- After multiplication by the row length, the Taylor error still tends to zero. -/
private lemma tendsto_resample_exp_sum_quadratic_remainder_zero
    (y : ℕ → EuclideanSpace ℝ κ) {C : ℝ}
    (hy : ∀ m, ‖y m‖ ≤ C) (s : EuclideanSpace ℝ κ) :
    Tendsto
      (fun M : ℕ =>
        (∑ m : Fin M, Complex.exp
          (Complex.ofReal
            ((√(M : ℝ))⁻¹ *
              inner ℝ s (y m - sampleMean fun j : Fin M => y j)) *
                Complex.I)) -
          (M : ℂ) +
          (∑ m : Fin M, (Complex.ofReal
            ((√(M : ℝ))⁻¹ *
              inner ℝ s (y m - sampleMean fun j : Fin M => y j))) ^ 2) / 2)
      atTop (𝓝 (0 : ℂ)) := by
  have hC : 0 ≤ C := (norm_nonneg (y 0)).trans (hy 0)
  have hlim :
      Tendsto
        (fun M : ℕ =>
          (√(M : ℝ))⁻¹ * (‖s‖ * (2 * C)) ^ 3 * Real.exp 1)
        atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using
      (tendsto_inv_sqrt_nat.mul_const ((‖s‖ * (2 * C)) ^ 3)).mul_const
        (Real.exp 1)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε),
    eventually_abs_resample_scalar_argument_lt y hy s
      (show (0 : ℝ) < 1 by norm_num)] with M hM hsmall
  rw [dist_zero_right]
  exact
    (resample_exp_sum_quadratic_remainder_le
      (fun m : Fin M => y m) hC (fun m => hy m) s
      (fun m => (hsmall m).le)).trans_lt hM

/-- Projected variance convergence identifies the first-order deviation of the
unnormalized exponential sum from the row length. -/
private lemma tendsto_resample_exp_sum_sub_nat_of_variance
    (y : ℕ → EuclideanSpace ℝ κ) {C : ℝ}
    (hy : ∀ m, ‖y m‖ ≤ C) (s : EuclideanSpace ℝ κ)
    (v : ℝ)
    (hvar : Tendsto
      (fun M : ℕ => (M : ℝ)⁻¹ *
        ∑ m : Fin M,
          (inner ℝ s (y m - sampleMean fun j : Fin M => y j)) ^ 2)
      atTop (𝓝 v)) :
    Tendsto
      (fun M : ℕ =>
        (∑ m : Fin M, Complex.exp
          (Complex.ofReal
            ((√(M : ℝ))⁻¹ *
              inner ℝ s (y m - sampleMean fun j : Fin M => y j)) *
                Complex.I)) - (M : ℂ))
      atTop (𝓝 (-((v : ℂ) / 2))) := by
  have hvar' :
      Tendsto
        (fun M : ℕ => ∑ m : Fin M,
          ((√(M : ℝ))⁻¹ *
            inner ℝ s (y m - sampleMean fun j : Fin M => y j)) ^ 2)
        atTop (𝓝 v) := by
    simpa only [sum_sq_resample_scalar_argument] using hvar
  have hcomplex :
      Tendsto
        (fun M : ℕ =>
          (∑ m : Fin M, (Complex.ofReal
            ((√(M : ℝ))⁻¹ *
              inner ℝ s (y m - sampleMean fun j : Fin M => y j))) ^ 2) / 2)
        atTop (𝓝 ((v : ℂ) / 2)) := by
    have hcast := Complex.continuous_ofReal.continuousAt.tendsto.comp hvar'
    simpa only [Function.comp_def, Complex.ofReal_sum, Complex.ofReal_pow] using
      hcast.div_const (2 : ℂ)
  simpa only [add_sub_cancel_right, zero_sub] using
    (tendsto_resample_exp_sum_quadratic_remainder_zero y hy s).sub hcomplex

/-- Expansion of the averaged square of a finite linear combination. -/
private lemma average_sq_sum_eq {M : ℕ}
    (a : Fin M → κ → ℝ) (s : κ → ℝ) :
    (M : ℝ)⁻¹ * ∑ m, (∑ i, s i * a m i) ^ 2 =
      ∑ i, ∑ j,
        s i * s j * ((M : ℝ)⁻¹ * ∑ m, a m i * a m j) := by
  classical
  have hsquare (m : Fin M) :
      (∑ i, s i * a m i) ^ 2 =
        ∑ i, ∑ j, s i * s j * (a m i * a m j) := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  calc
    (M : ℝ)⁻¹ * ∑ m, (∑ i, s i * a m i) ^ 2 =
        (M : ℝ)⁻¹ *
          ∑ m, ∑ i, ∑ j, s i * s j * (a m i * a m j) := by
      simp_rw [hsquare]
    _ = (M : ℝ)⁻¹ *
        ∑ i, ∑ j, ∑ m : Fin M, s i * s j * (a m i * a m j) := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ j,
        s i * s j * ((M : ℝ)⁻¹ * ∑ m, a m i * a m j) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro m hm
      ring

/-- A projected second moment is the quadratic form in coordinate second moments. -/
private lemma projected_secondMoment_eq {M : ℕ}
    (y : Fin M → EuclideanSpace ℝ κ)
    (z s : EuclideanSpace ℝ κ) :
    (M : ℝ)⁻¹ * ∑ m, (inner ℝ s (y m - z)) ^ 2 =
      ∑ i, ∑ j,
        s i * s j *
          ((M : ℝ)⁻¹ * ∑ m, (y m i - z i) * (y m j - z j)) := by
  have hinner (m : Fin M) :
      inner ℝ s (y m - z) = ∑ i, s i * (y m i - z i) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  simp_rw [hinner]
  exact average_sq_sum_eq (fun m i => y m i - z i) (fun i => s i)

/-- Replacing a fixed center by the sample mean subtracts the squared projected bias. -/
private lemma projected_variance_centering_eq {M : ℕ} (hM : M ≠ 0)
    (y : Fin M → EuclideanSpace ℝ κ)
    (z s : EuclideanSpace ℝ κ) :
    (M : ℝ)⁻¹ * ∑ m, (inner ℝ s (y m - sampleMean y)) ^ 2 =
      (M : ℝ)⁻¹ * ∑ m, (inner ℝ s (y m - z)) ^ 2 -
        (inner ℝ s (sampleMean y - z)) ^ 2 := by
  classical
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  let a : Fin M → ℝ := fun m => inner ℝ s (y m - z)
  let d : ℝ := inner ℝ s (sampleMean y - z)
  have hsumy : (M : ℝ) • sampleMean y = ∑ m, y m := by
    rw [sampleMean, smul_smul, mul_inv_cancel₀ hMr, one_smul]
  have hsum : (∑ m, a m) = (M : ℝ) * d := by
    dsimp [a, d]
    rw [← inner_sum, Finset.sum_sub_distrib, sum_const_euclidean,
      ← hsumy, ← smul_sub, inner_smul_right]
  have hterm (m : Fin M) :
      inner ℝ s (y m - sampleMean y) = a m - d := by
    dsimp [a, d]
    simp only [inner_sub_right]
    ring
  have hexpand :
      (∑ m, (a m - d) ^ 2) =
        (∑ m, (a m) ^ 2) - (2 * d) * (∑ m, a m) + (M : ℝ) * d ^ 2 := by
    have hsq (x : ℝ) : (x - d) ^ 2 = x ^ 2 - (2 * d) * x + d ^ 2 := by
      ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  calc
    (M : ℝ)⁻¹ * ∑ m, (inner ℝ s (y m - sampleMean y)) ^ 2 =
        (M : ℝ)⁻¹ * ∑ m, (a m - d) ^ 2 := by
      simp_rw [hterm]
    _ = (M : ℝ)⁻¹ *
        ((∑ m, (a m) ^ 2) - (2 * d) * ((M : ℝ) * d) +
          (M : ℝ) * d ^ 2) := by
      rw [hexpand, hsum]
    _ = (M : ℝ)⁻¹ * (∑ m, (a m) ^ 2) -
        ((M : ℝ)⁻¹ * (M : ℝ)) * d ^ 2 := by
      ring
    _ = (M : ℝ)⁻¹ * (∑ m, (a m) ^ 2) - d ^ 2 := by
      rw [inv_mul_cancel₀ hMr, one_mul]
    _ = (M : ℝ)⁻¹ * ∑ m, (inner ℝ s (y m - z)) ^ 2 -
        (inner ℝ s (sampleMean y - z)) ^ 2 := by
      rfl

/-- Coordinate covariance convergence and mean convergence imply every projected variance limit. -/
private lemma tendsto_projected_centered_variance
    (y : ℕ → EuclideanSpace ℝ κ)
    (m₀ : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ)
    (hmean : Tendsto (fun M : ℕ => sampleMean fun m : Fin M => y m) atTop (𝓝 m₀))
    (hcov : ∀ i j, Tendsto
      (fun M : ℕ => (M : ℝ)⁻¹ *
        ∑ m : Fin M, (y m i - m₀ i) * (y m j - m₀ j))
      atTop (𝓝 (S i j)))
    (s : EuclideanSpace ℝ κ) :
    Tendsto
      (fun M : ℕ => (M : ℝ)⁻¹ *
        ∑ m : Fin M,
          (inner ℝ s (y m - sampleMean fun j : Fin M => y j)) ^ 2)
      atTop (𝓝 (s ⬝ᵥ (Matrix.mulVec S s))) := by
  classical
  have hdouble :
      Tendsto
        (fun M : ℕ => ∑ i, ∑ j,
          s i * s j *
            ((M : ℝ)⁻¹ *
              ∑ m : Fin M, (y m i - m₀ i) * (y m j - m₀ j)))
        atTop (𝓝 (∑ i, ∑ j, s i * s j * S i j)) := by
    exact tendsto_finset_sum _ fun i _ =>
      tendsto_finset_sum _ fun j _ =>
        (hcov i j).const_mul (s i * s j)
  have hquad :
      (∑ i, ∑ j, s i * s j * S i j) = s ⬝ᵥ (Matrix.mulVec S s) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hraw :
      Tendsto
        (fun M : ℕ => (M : ℝ)⁻¹ *
          ∑ m : Fin M, (inner ℝ s (y m - m₀)) ^ 2)
        atTop (𝓝 (s ⬝ᵥ (Matrix.mulVec S s))) := by
    simp_rw [projected_secondMoment_eq]
    rw [← hquad]
    exact hdouble
  have hcont :
      Continuous (fun x : EuclideanSpace ℝ κ => inner ℝ s (x - m₀)) := by
    fun_prop
  have hdelta :
      Tendsto
        (fun M : ℕ => inner ℝ s ((sampleMean fun m : Fin M => y m) - m₀))
        atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, sub_self, inner_zero_right] using
      hcont.continuousAt.tendsto.comp hmean
  have hrawsub :
      Tendsto
        (fun M : ℕ =>
          (M : ℝ)⁻¹ * ∑ m : Fin M, (inner ℝ s (y m - m₀)) ^ 2 -
            (inner ℝ s ((sampleMean fun m : Fin M => y m) - m₀)) ^ 2)
        atTop (𝓝 (s ⬝ᵥ (Matrix.mulVec S s))) := by
    simpa using hraw.sub (hdelta.pow 2)
  rw [Metric.tendsto_nhds] at hrawsub ⊢
  intro ε hε
  filter_upwards [hrawsub ε hε, eventually_gt_atTop 0] with M hbound hM
  rw [projected_variance_centering_eq
    (Nat.ne_of_gt hM) (fun m : Fin M => y m) m₀ s]
  exact hbound

/-- The scalar complex-power limit needed after the Taylor expansion. -/
private lemma tendsto_inv_nat_mul_pow_exp_of_sub_nat
    (g : ℕ → ℂ) (t : ℂ)
    (h : Tendsto (fun M : ℕ => g M - (M : ℂ)) atTop (𝓝 t)) :
    Tendsto (fun M : ℕ => ((M : ℂ)⁻¹ * g M) ^ M)
      atTop (𝓝 (Complex.exp t)) := by
  have hscaled :
      Tendsto
        (fun M : ℕ => (M : ℂ) * ((M : ℂ)⁻¹ * g M - 1))
        atTop (𝓝 t) := by
    apply h.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with M hM
    have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
    simp only [mul_sub, ← mul_assoc, mul_inv_cancel₀ hMc, one_mul, mul_one]
  have hbase (M : ℕ) :
      1 + ((M : ℂ)⁻¹ * g M - 1) = (M : ℂ)⁻¹ * g M := by
    ring
  simpa only [hbase] using
    Complex.tendsto_one_add_pow_exp_of_tendsto hscaled

/-- The remaining probabilistic step, with the resampling statistic written as a centered sum. -/
private theorem centered_resample_clt
    (y : ℕ → EuclideanSpace ℝ κ) {C : ℝ} (hy : ∀ m, ‖y m‖ ≤ C)
    (m₀ : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (hmean : Tendsto (fun M : ℕ => sampleMean fun m : Fin M => y m) atTop (𝓝 m₀))
    (hcov : ∀ s s', Tendsto
      (fun M : ℕ => (M : ℝ)⁻¹ *
        ∑ m : Fin M, (y m s - m₀ s) * (y m s' - m₀ s'))
      atTop (𝓝 (S s s'))) :
    TendstoInDistribution
      (fun (M : ℕ) (I : Fin M → Fin M) =>
        (√(M : ℝ))⁻¹ •
          ∑ l : Fin M, (y (I l) - sampleMean fun m : Fin M => y m))
      atTop id
      (fun M => uniformOn (univ : Set (Fin M → Fin M)))
      (multivariateGaussian 0 S) := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun M => (measurable_centered_resample_statistic
      (fun m : Fin M => y m)).aemeasurable)
    measurable_id.aemeasurable ?_
  intro s
  have hpow :=
    tendsto_inv_nat_mul_pow_exp_of_sub_nat
      (fun M : ℕ =>
        ∑ m : Fin M, Complex.exp
          (Complex.ofReal
            ((√(M : ℝ))⁻¹ *
              inner ℝ s (y m - sampleMean fun j : Fin M => y j)) *
                Complex.I))
      (-(((s ⬝ᵥ (Matrix.mulVec S s) : ℝ) : ℂ) / 2))
      (tendsto_resample_exp_sum_sub_nat_of_variance y hy s
        (s ⬝ᵥ (Matrix.mulVec S s))
        (tendsto_projected_centered_variance y m₀ S hmean hcov s))
  have hchar (M : ℕ) :=
    charFun_centered_resample_eq_pow (fun m : Fin M => y m) s
  simpa only [Measure.map_id, hchar,
    charFun_multivariateGaussian hS, inner_zero_right,
    Complex.ofReal_zero, zero_mul, zero_sub] using hpow

/-- **The bootstrap of a mean.** A fixed bounded sequence `y_0, y_1, …` of vectors whose sample means
tend to `m₀` and whose sample covariances tend to `S`. If `I_1, …, I_M` are independent and uniform on
the first `M` indices, then `√M (M⁻¹ ∑_l y_{I_l} - M⁻¹ ∑_m y_m)` converges in law to `𝒩(0, S)`. -/
public theorem resample_clt (y : ℕ → EuclideanSpace ℝ κ) {C : ℝ} (hy : ∀ m, ‖y m‖ ≤ C)
    (m₀ : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (hmean : Tendsto (fun M : ℕ => sampleMean fun m : Fin M => y m) atTop (𝓝 m₀))
    (hcov : ∀ s s', Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ m : Fin M, (y m s - m₀ s) * (y m s' - m₀ s'))
      atTop (𝓝 (S s s'))) :
    TendstoInDistribution (fun (M : ℕ) (I : Fin M → Fin M) => √(M : ℝ) •
      ((sampleMean fun l => y (I l)) - sampleMean fun m : Fin M => y m)) atTop id
      (fun M => uniformOn (univ : Set (Fin M → Fin M))) (multivariateGaussian 0 S) := by
  have heq :
      (fun (M : ℕ) (I : Fin M → Fin M) =>
        √(M : ℝ) •
          ((sampleMean fun l => y (I l)) - sampleMean fun m : Fin M => y m)) =
      (fun (M : ℕ) (I : Fin M → Fin M) =>
        (√(M : ℝ))⁻¹ •
          ∑ l : Fin M, (y (I l) - sampleMean fun m : Fin M => y m)) := by
    funext M I
    exact resample_eq_inv_sqrt_sum (fun m : Fin M => y m) I
  rw [heq]
  exact centered_resample_clt y hy m₀ S hS hmean hcov

end ChromatinGCI
