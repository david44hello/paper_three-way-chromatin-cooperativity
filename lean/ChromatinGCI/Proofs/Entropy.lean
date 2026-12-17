-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.ExpFamily
import Mathlib.Tactic.Linarith

/-! # The Pythagorean identity for bounded contact kernels -/

open MeasureTheory InformationTheory Set Real

noncomputable section
namespace ChromatinGCI

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
    {C : X → Fin m → ℝ} (hC : Measurable C) (hb : ∀ x a, C x a ∈ Icc (0 : ℝ) 1)

include hC hb

public theorem kernel_integrable (μ : Measure X) [IsFiniteMeasure μ] (a : Fin m) :
    Integrable (fun x => C x a) μ := by
  refine Integrable.of_bound ((measurable_pi_apply a).comp hC).aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x a).1]
    exact (hb x a).2

public theorem score_integrable (μ : Measure X) [IsFiniteMeasure μ] (J : Fin m → ℝ) :
    Integrable (fun x => ∑ a, J a * C x a) μ :=
  integrable_finsetSum _ fun a _ => (kernel_integrable hC hb μ a).const_mul (J a)

public theorem integrate_score (μ : Measure X) [IsFiniteMeasure μ] (J : Fin m → ℝ) :
    (∫ x, ∑ a, J a * C x a ∂μ) = ∑ a, J a * meanVec μ C a := by
  rw [integral_finsetSum _ (fun a _ => (kernel_integrable hC hb μ a).const_mul (J a))]
  simp only [integral_const_mul, meanVec]

omit hC [MeasurableSpace X] in
public theorem score_bound (J : Fin m → ℝ) (x : X) :
    |∑ a, J a * C x a| ≤ ∑ a, |J a| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg (hb x a).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb x a).2

public theorem weight_integrable (μ : Measure X) [IsFiniteMeasure μ] (J : Fin m → ℝ) :
    Integrable (fun x => exp (∑ a, J a * C x a)) μ := by
  refine Integrable.of_bound (score_integrable hC hb μ J).aemeasurable.exp.aestronglyMeasurable
    (exp (∑ a, |J a|)) ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((le_abs_self _).trans (score_bound hb J x))

variable (μ₀ : Measure X) [IsProbabilityMeasure μ₀]

public theorem pair_probability (J : Fin m → ℝ) : IsProbabilityMeasure (pairFamily μ₀ C J) :=
  isProbabilityMeasure_tilted (weight_integrable hC hb μ₀ J)

omit hC hb [IsProbabilityMeasure μ₀] in
public theorem pair_ac (J : Fin m → ℝ) : pairFamily μ₀ C J ≪ μ₀ :=
  tilted_absolutelyContinuous _ _

public theorem ac_pair (J : Fin m → ℝ) : μ₀ ≪ pairFamily μ₀ C J :=
  absolutelyContinuous_tilted (weight_integrable hC hb μ₀ J)

omit hC hb in
public theorem pair_zero : pairFamily μ₀ C 0 = μ₀ := by
  simp [pairFamily]

public theorem pair_entropy_finite (J : Fin m → ℝ) :
    klDiv (pairFamily μ₀ C J) μ₀ ≠ ⊤ := by
  have := pair_probability hC hb μ₀ J
  refine klDiv_ne_top (pair_ac μ₀ J) ?_
  exact ((score_integrable hC hb (pairFamily μ₀ C J) J).sub (integrable_const _)).congr
    ((pair_ac (C := C) μ₀ J).ae_le (log_rnDeriv_tilted_left_self
      (weight_integrable hC hb μ₀ J)).symm)

variable {μ₀} {μ : Measure X} [IsProbabilityMeasure μ]

public theorem entropy_finite_pair (hf : klDiv μ μ₀ ≠ ⊤) (J : Fin m → ℝ) :
    klDiv μ (pairFamily μ₀ C J) ≠ ⊤ := by
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp hf
  exact klDiv_ne_top (hac.trans (ac_pair hC hb μ₀ J))
    (integrable_llr_tilted_right hac (score_integrable hC hb μ J) hi
      (weight_integrable hC hb μ₀ J))

/-- The change in relative entropy under a tilt depends on the input
distribution only through its mean contact vector. -/
public theorem entropy_pair_formula (hf : klDiv μ μ₀ ≠ ⊤) (J : Fin m → ℝ) :
    (klDiv μ (pairFamily μ₀ C J)).toReal = (klDiv μ μ₀).toReal -
      (∑ a, J a * meanVec μ C a) + log (∫ x, exp (∑ a, J a * C x a) ∂μ₀) := by
  have := pair_probability hC hb μ₀ J
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp hf
  rw [toReal_klDiv_of_measure_eq (hac.trans (ac_pair hC hb μ₀ J)) (by simp),
    toReal_klDiv_of_measure_eq hac (by simp), ← integrate_score hC hb μ J]
  exact integral_llr_tilted_right hac (score_integrable hC hb μ J) (weight_integrable hC hb μ₀ J) hi

/-- Theorem 1(2). Exact identity in the extended nonnegative reals. -/
public theorem pair_pythagoras (hf : klDiv μ μ₀ ≠ ⊤) {Jstar : Fin m → ℝ}
    (hmatch : meanVec μ C = meanVec (pairFamily μ₀ C Jstar) C) (J : Fin m → ℝ) :
    klDiv μ (pairFamily μ₀ C J) = klDiv μ (pairFamily μ₀ C Jstar) +
      klDiv (pairFamily μ₀ C Jstar) (pairFamily μ₀ C J) := by
  have := pair_probability hC hb μ₀ Jstar
  have hs := pair_entropy_finite hC hb μ₀ Jstar
  have hp := entropy_finite_pair hC hb hf Jstar
  have hq := entropy_finite_pair hC hb hs J
  rw [← ENNReal.toReal_eq_toReal_iff' (entropy_finite_pair hC hb hf J)
    (ENNReal.add_ne_top.mpr ⟨hp, hq⟩), ENNReal.toReal_add hp hq,
    entropy_pair_formula hC hb hf J, entropy_pair_formula hC hb hf Jstar,
    entropy_pair_formula hC hb hs J, hmatch]
  have h := entropy_pair_formula hC hb hs Jstar
  rw [klDiv_self, ENNReal.toReal_zero] at h
  linarith only [h]

/-- Equality in the projection bound characterizes the matching law. -/
public theorem pair_minimum (hf : klDiv μ μ₀ ≠ ⊤) {Jstar : Fin m → ℝ}
    (hmatch : meanVec μ C = meanVec (pairFamily μ₀ C Jstar) C) :
    klDiv (pairFamily μ₀ C Jstar) μ₀ ≤ klDiv μ μ₀ ∧
      (klDiv μ μ₀ = klDiv (pairFamily μ₀ C Jstar) μ₀ → μ = pairFamily μ₀ C Jstar) := by
  have := pair_probability hC hb μ₀ Jstar
  have h := pair_pythagoras hC hb hf hmatch 0
  rw [pair_zero, add_comm] at h
  constructor
  · rw [h]
    exact le_add_right le_rfl
  · intro he
    apply klDiv_eq_zero_iff.mp
    apply (ENNReal.add_right_inj (pair_entropy_finite hC hb μ₀ Jstar)).mp
    rw [← h, add_zero, he]

end ChromatinGCI
