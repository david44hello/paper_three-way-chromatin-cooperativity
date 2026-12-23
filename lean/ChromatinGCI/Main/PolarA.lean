-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Proofs.ChiSq
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # Gaussian density, polar coordinates and rotations -/

open MeasureTheory ProbabilityTheory Set Filter Topology

noncomputable section
namespace ChromatinGCI

/-- The density of the standard Gaussian law on `ℝ^d`. -/
@[expose] public def gaussDensity (d : ℕ) (x : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-x ^ 2 / 2)

public theorem gaussDensity_pos (d : ℕ) (x : ℝ) : 0 < gaussDensity d x := by
  unfold gaussDensity; positivity

public theorem gaussDensity_continuous (d : ℕ) : Continuous (gaussDensity d) := by
  unfold gaussDensity; fun_prop

theorem integrable_gaussDensity (d : ℕ) :
    Integrable (fun x : Space d => gaussDensity d ‖x‖) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Space d)
    (b := (1 / 2 : ℂ)) (by norm_num) 0 0).re
  refine (h.const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2))).congr (.of_forall fun x => ?_)
  have : (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * ((inner ℝ (0 : Space d) x : ℝ) : ℂ)) =
      ((-‖x‖ ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  simp only [gaussDensity, this]
  exact congrArg _ (Complex.exp_ofReal_re _)

/-- The standard Gaussian law has the density `(2π)^{-d/2} e^{-‖x‖²/2}`. -/
public theorem stdGaussian_eq_withDensity (d : ℕ) :
    stdGaussian (Space d) = volume.withDensity fun x => ENNReal.ofReal (gaussDensity d ‖x‖) := by
  have hint := integrable_gaussDensity d
  haveI : IsFiniteMeasure ((volume : Measure (Space d)).withDensity
      fun x => ENNReal.ofReal (gaussDensity d ‖x‖)) := isFiniteMeasure_withDensity_ofReal hint.2
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_stdGaussian, charFun_apply,
    integral_withDensity_eq_integral_toReal_smul (by unfold gaussDensity; fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Space d)
    (b := (1 / 2 : ℂ)) (by norm_num) Complex.I t
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2 : ∀ x : Space d, (ENNReal.ofReal (gaussDensity d ‖x‖)).toReal •
      Complex.exp ((inner ℝ x t : ℝ) * Complex.I) =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 + Complex.I * ((inner ℝ t x : ℝ) : ℂ)) := by
    intro x
    rw [ENNReal.toReal_ofReal (gaussDensity_pos d _).le, gaussDensity, Complex.real_smul,
      Complex.ofReal_mul, mul_assoc, Complex.ofReal_exp, ← Complex.exp_add, real_inner_comm]
    congr 2
    push_cast; ring
  simp_rw [h2]
  rw [integral_const_mul, h, finrank_euclideanSpace, Fintype.card_fin]
  have h3 : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ ((d : ℂ) / 2) =
      (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hπ.le]; push_cast; congr 1; ring
  rw [h3, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hπ]
  have h4 : -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 := by ring
  rw [h4, Real.rpow_zero, Complex.ofReal_one, one_mul]
  congr 1
  rw [Complex.I_sq]; ring

/-- Integrals with respect to the standard Gaussian law. -/
public theorem lintegral_stdGaussian {d : ℕ} (g : Space d → ENNReal) (hg : Measurable g) :
    ∫⁻ y, g y ∂(stdGaussian (Space d)) = ∫⁻ y, ENNReal.ofReal (gaussDensity d ‖y‖) * g y := by
  have hm : Measurable fun y : Space d => ENNReal.ofReal (gaussDensity d ‖y‖) := by
    have h : Continuous fun y : Space d => gaussDensity d ‖y‖ :=
      (gaussDensity_continuous d).comp continuous_norm
    exact h.measurable.ennreal_ofReal
  rw [stdGaussian_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _ hm hg]
  rfl

/-- Affine substitution in `ℝ^d`. -/
public theorem lintegral_affine {d : ℕ} {c : ℝ} (hc : 0 < c) (m : Space d)
    (f : Space d → ENNReal) (hf : Measurable f) :
    ∫⁻ y, f (m + c • y) = ENNReal.ofReal ((c ^ d)⁻¹) * ∫⁻ v, f v := by
  have h1 : ∫⁻ y : Space d, f (m + c • y) = ∫⁻ y, f (m + y) ∂(volume.map (c • ·)) := by
    exact (lintegral_map (f := fun y => f (m + y)) (hf.comp (measurable_const_add m))
      (measurable_const_smul c)).symm
  rw [h1, Measure.map_addHaar_smul _ hc.ne', lintegral_smul_measure, finrank_euclideanSpace,
    Fintype.card_fin, abs_of_pos (by positivity), smul_eq_mul, lintegral_add_left_eq_self f m]

/-- Polar coordinates in `ℝ^d`. -/
public theorem lintegral_polar {d : ℕ} [NeZero d] (g : Space d → ENNReal) (hg : Measurable g) :
    ∫⁻ x, g x = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
      ∫⁻ θ : Metric.sphere (0 : Space d) 1, g (r • (θ : Space d))
        ∂(volume : Measure (Space d)).toSphere := by
  haveI : Nonempty (Fin d) := ⟨0⟩
  have hm := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (Space d))
  have h1 : ∫⁻ x, g x = ∫⁻ x : ({0}ᶜ : Set (Space d)), g x
      ∂((volume : Measure (Space d)).comap Subtype.val) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl g, restrict_compl_singleton]
  have hF : Measurable fun p : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ) =>
      g (p.2.1 • (p.1 : Space d)) := by fun_prop
  have h2 : ∀ x : ({0}ᶜ : Set (Space d)), g x =
      (fun p : Metric.sphere (0 : Space d) 1 × Ioi (0 : ℝ) => g (p.2.1 • (p.1 : Space d)))
        (homeomorphUnitSphereProd (Space d) x) := by
    intro x
    have hx : ‖(x : Space d)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    simp [smul_smul, hx]
  rw [h1, lintegral_congr h2, hm.lintegral_comp hF, lintegral_prod_symm _ hF.aemeasurable,
    finrank_euclideanSpace, Fintype.card_fin, Measure.volumeIoiPow,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (Measurable.lintegral_prod_left' hF)]
  exact lintegral_subtype_comap measurableSet_Ioi (fun r : ℝ => ENNReal.ofReal (r ^ (d - 1)) *
      ∫⁻ θ : Metric.sphere (0 : Space d) 1, g (r • (θ : Space d))
        ∂(volume : Measure (Space d)).toSphere)

/-- For every vector there is a linear isometry that takes it to a multiple of the first basis
vector. -/
public theorem exists_isometry_first {d : ℕ} [NeZero d] (u : Space d) :
    ∃ A : Space d ≃ₗᵢ[ℝ] Space d, A u = ‖u‖ • EuclideanSpace.single 0 1 := by
  refine ⟨(ℝ ∙ (u - ‖u‖ • EuclideanSpace.single 0 1))ᗮ.reflection, Submodule.reflection_sub ?_⟩
  simp [norm_smul]

/-- An integral over `v` that depends on `‖v‖` and `⟪u, v⟫` only depends on `u` through `‖u‖`. -/
public theorem lintegral_rotate {d : ℕ} [NeZero d] (u : Space d) (g : ℝ → ℝ → ENNReal) :
    ∫⁻ v : Space d, g ‖v‖ (inner ℝ u v) = ∫⁻ v : Space d, g ‖v‖ (‖u‖ * v 0) := by
  obtain ⟨A, hA⟩ := exists_isometry_first u
  rw [← (A.symm.measurePreserving).lintegral_comp_emb A.symm.toHomeomorph.measurableEmbedding]
  refine lintegral_congr fun v => ?_
  have h : inner ℝ u (A.symm v) = ‖u‖ * v 0 := by
    rw [← LinearIsometryEquiv.inner_map_map A, LinearIsometryEquiv.apply_symm_apply, hA]
    rw [real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  rw [h, LinearIsometryEquiv.norm_map]

end ChromatinGCI
