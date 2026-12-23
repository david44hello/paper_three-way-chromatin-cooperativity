-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic
public import ChromatinGCI.Main.DeltaMethod
public import ChromatinGCI.Main.VectorClt
public import ChromatinGCI.Main.ResampleClt
public import Mathlib.Probability.StrongLaw
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Limit law and bootstrap for smooth functions of means of bounded vectors -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BoundedContinuousFunction

noncomputable section
namespace ChromatinGCI

variable {κ κ' : Type*} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
  {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]

omit [DecidableEq κ] [DecidableEq κ'] in
theorem integrable_of_bounded {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Y : Ω → E} (hY : Measurable Y) {C : ℝ} (hC : ∀ ω, ‖Y ω‖ ≤ C) :
    Integrable Y Pr :=
  Integrable.of_bound hY.aestronglyMeasurable C (.of_forall hC)

/-- The quadratic form of a covariance matrix is a second moment. -/
theorem covMatrix_quadratic {Y : Ω → EuclideanSpace ℝ κ} (hY : Measurable Y) {C : ℝ}
    (hC : ∀ ω, ‖Y ω‖ ≤ C) (t : EuclideanSpace ℝ κ) :
    t ⬝ᵥ (covMatrix Pr Y).mulVec t = ∫ ω, inner ℝ (Y ω - ∫ ω', Y ω' ∂Pr) t ^ 2 ∂Pr := by
  set m₀ := ∫ ω', Y ω' ∂Pr with hm₀
  have hcoord : ∀ s, Measurable fun ω => Y ω s - m₀ s := fun s =>
    ((by fun_prop : Continuous fun y : EuclideanSpace ℝ κ => y s - m₀ s).measurable).comp hY
  have hbound : ∀ s ω, ‖Y ω s - m₀ s‖ ≤ C + ‖m₀‖ := fun s ω => by
    have h := PiLp.norm_apply_le (Y ω - m₀) s
    refine h.trans ((norm_sub_le _ _).trans ?_)
    gcongr
    exact hC ω
  have hint : ∀ s s', Integrable (fun ω => t s * ((Y ω s - m₀ s) * (Y ω s' - m₀ s') * t s')) Pr := by
    intro s s'
    refine Integrable.const_mul (Integrable.mul_const ?_ _) _
    refine Integrable.of_bound ((hcoord s).mul (hcoord s')).aestronglyMeasurable
      ((C + ‖m₀‖) * (C + ‖m₀‖)) (.of_forall fun ω => ?_)
    rw [norm_mul]
    exact mul_le_mul (hbound s ω) (hbound s' ω) (norm_nonneg _)
      ((norm_nonneg _).trans (hbound s ω))
  have h1 : ∀ ω, inner ℝ (Y ω - m₀) t ^ 2 =
      ∑ s, ∑ s', t s * ((Y ω s - m₀ s) * (Y ω s' - m₀ s') * t s') := by
    intro ω
    rw [sq, PiLp.inner_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    ring
  simp only [h1]
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun s' _ => hint s s']
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ fun s' _ => hint s s']
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [integral_const_mul, integral_mul_const]
  rfl

/-- The image of the Gaussian law with the covariance of `Y` under a linear map is the Gaussian law
with the covariance of the image of `Y`. -/
theorem gaussian_map_covMatrix {Y : Ω → EuclideanSpace ℝ κ} (hY : Measurable Y) {C : ℝ}
    (hC : ∀ ω, ‖Y ω‖ ≤ C) (g' : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ') :
    (multivariateGaussian 0 (covMatrix Pr Y)).map g' =
      multivariateGaussian 0 (covMatrix Pr fun ω => g' (Y ω)) := by
  have hgY : Measurable fun ω => g' (Y ω) := g'.continuous.measurable.comp hY
  have hgC : ∀ ω, ‖g' (Y ω)‖ ≤ ‖g'‖ * C := fun ω =>
    (g'.le_opNorm _).trans (by gcongr; exact hC ω)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have h1 : charFun ((multivariateGaussian 0 (covMatrix Pr Y)).map g') t =
      charFun (multivariateGaussian 0 (covMatrix Pr Y)) (ContinuousLinearMap.adjoint g' t) := by
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [ContinuousLinearMap.adjoint_inner_right]
  rw [h1, charFun_multivariateGaussian (covMatrix_posSemidef hY hC),
    charFun_multivariateGaussian (covMatrix_posSemidef hgY hgC)]
  have h2 := covMatrix_quadratic (Pr := Pr) hY hC (ContinuousLinearMap.adjoint g' t)
  have h3 := covMatrix_quadratic (Pr := Pr) hgY hgC t
  have h4 : ∫ ω, g' (Y ω) ∂Pr = g' (∫ ω, Y ω ∂Pr) :=
    g'.integral_comp_comm (integrable_of_bounded hY hC)
  rw [h2, h3, h4]
  simp only [inner_zero_right, inner_zero_left, ContinuousLinearMap.adjoint_inner_right, map_sub]

/-- Along almost every sample the means and the covariances about the mean converge. -/
theorem sample_limits (Y : ℕ → Ω → EuclideanSpace ℝ κ) (hYm : ∀ m, Measurable (Y m))
    (hind : iIndepFun Y Pr) (hident : ∀ m, IdentDistrib (Y m) (Y 0) Pr Pr)
    {C : ℝ} (hC : ∀ m ω, ‖Y m ω‖ ≤ C) :
    ∀ᵐ ω ∂Pr, Tendsto (fun M : ℕ => sampleMean fun m : Fin M => Y m ω) atTop
        (𝓝 (∫ ω', Y 0 ω' ∂Pr)) ∧
      ∀ s s', Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ m : Fin M,
        (Y m ω s - (∫ ω', Y 0 ω' ∂Pr) s) * (Y m ω s' - (∫ ω', Y 0 ω' ∂Pr) s')) atTop
          (𝓝 (covMatrix Pr (Y 0) s s')) := by
  set m₀ := ∫ ω', Y 0 ω' ∂Pr with hm₀
  have h1 := strong_law_ae Y (integrable_of_bounded (Pr := Pr) (hYm 0) (hC 0))
    (fun i j hij => hind.indepFun hij) hident
  have h2 : ∀ s s', ∀ᵐ ω ∂Pr, Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ m ∈ Finset.range M,
      (Y m ω s - m₀ s) * (Y m ω s' - m₀ s')) atTop (𝓝 (covMatrix Pr (Y 0) s s')) := by
    intro s s'
    have hq : Measurable fun y : EuclideanSpace ℝ κ => (y s - m₀ s) * (y s' - m₀ s') :=
      (by fun_prop : Continuous fun y : EuclideanSpace ℝ κ =>
        (y s - m₀ s) * (y s' - m₀ s')).measurable
    have hbound : ∀ s ω, ‖Y 0 ω s - m₀ s‖ ≤ C + ‖m₀‖ := fun s ω => by
      have h := PiLp.norm_apply_le (Y 0 ω - m₀) s
      refine h.trans ((norm_sub_le _ _).trans ?_)
      gcongr
      exact hC 0 ω
    have hint : Integrable (fun ω => (Y 0 ω s - m₀ s) * (Y 0 ω s' - m₀ s')) Pr := by
      refine Integrable.of_bound (hq.comp (hYm 0)).aestronglyMeasurable
        ((C + ‖m₀‖) * (C + ‖m₀‖)) (.of_forall fun ω => ?_)
      rw [norm_mul]
      exact mul_le_mul (hbound s ω) (hbound s' ω) (norm_nonneg _)
        ((norm_nonneg _).trans (hbound s ω))
    exact strong_law_ae (fun m ω => (Y m ω s - m₀ s) * (Y m ω s' - m₀ s')) hint
      (fun i j hij => (hind.indepFun hij).comp hq hq) fun m => (hident m).comp hq
  filter_upwards [h1, ae_all_iff.2 fun s => ae_all_iff.2 fun s' => h2 s s'] with ω hω1 hω2
  refine ⟨hω1.congr fun M => ?_, fun s s' => (hω2 s s').congr fun M => ?_⟩
  · rw [sampleMean, Finset.sum_range]
  · rw [smul_eq_mul, Finset.sum_range]

/-- A limit law under a linear map, written with the image law. -/
theorem limit_as_map {Ω' : ℕ → Type*} [∀ M, MeasurableSpace (Ω' M)] {P : (M : ℕ) → Measure (Ω' M)}
    [∀ M, IsProbabilityMeasure (P M)] {Z : (M : ℕ) → Ω' M → EuclideanSpace ℝ κ'}
    {γ : Measure (EuclideanSpace ℝ κ)} [IsProbabilityMeasure γ]
    {γ' : Measure (EuclideanSpace ℝ κ')} [IsProbabilityMeasure γ']
    (g' : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ') (hγ : γ.map g' = γ')
    (h : TendstoInDistribution Z atTop g' P γ) : TendstoInDistribution Z atTop id P γ' := by
  have h2 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h.forall_aemeasurable
    (by fun_prop)).1 h
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h.forall_aemeasurable
    (by fun_prop)).2 fun f => ?_
  have h1 : ∫ y, f (id y) ∂γ' = ∫ x, f (g' x) ∂γ := by
    rw [← hγ, integral_map (by fun_prop) (by fun_prop)]
    rfl
  rw [h1]
  exact h2 f

/-- Independent, identically distributed, bounded vectors `Y_m` with mean `y₀`, and a function `g`
that is strictly differentiable at `y₀`. Then `√M (g(Ȳ_M) - g(y₀))` has a centered Gaussian limit
law, and for almost every sample the bootstrap law of `√M (g(Ȳ*) - g(Ȳ_M))` has the same limit. -/
public theorem delta_and_bootstrap (Y : ℕ → Ω → EuclideanSpace ℝ κ) (hYm : ∀ m, Measurable (Y m))
    (hind : iIndepFun Y Pr) (hident : ∀ m, IdentDistrib (Y m) (Y 0) Pr Pr)
    {C : ℝ} (hC : ∀ m ω, ‖Y m ω‖ ≤ C) (g : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ')
    (g' : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ')
    (hg : HasStrictFDerivAt g g' (∫ ω, Y 0 ω ∂Pr))
    (hgm : ∀ M : ℕ, AEMeasurable (fun ω => g (sampleMean fun m : Fin M => Y m ω)) Pr) :
    ∃ Sig : Matrix κ' κ' ℝ, Sig.PosSemidef ∧
      (∀ s s', Sig s s' = ∫ ω, g' (Y 0 ω - ∫ ω', Y 0 ω' ∂Pr) s * g' (Y 0 ω - ∫ ω', Y 0 ω' ∂Pr) s'
        ∂Pr) ∧
      TendstoInDistribution (fun (M : ℕ) ω => √(M : ℝ) •
          (g (sampleMean fun m : Fin M => Y m ω) - g (∫ ω', Y 0 ω' ∂Pr))) atTop id (fun _ => Pr)
        (multivariateGaussian 0 Sig) ∧
      ∀ᵐ ω ∂Pr, ∀ f : EuclideanSpace ℝ κ' →ᵇ ℝ,
        Tendsto (fun M : ℕ => ∫ y, f y ∂bootLaw (fun x => g (sampleMean x)) fun m : Fin M => Y m ω)
          atTop (𝓝 (∫ y, f y ∂multivariateGaussian 0 Sig)) := by
  have hY0 := hYm 0
  have hC0 := hC 0
  have hint : Integrable (Y 0) Pr := integrable_of_bounded hY0 hC0
  have hgY : Measurable fun ω => g' (Y 0 ω) := g'.continuous.measurable.comp hY0
  have hgC : ∀ ω, ‖g' (Y 0 ω)‖ ≤ ‖g'‖ * C := fun ω =>
    (g'.le_opNorm _).trans (by gcongr; exact hC0 ω)
  have hmap := gaussian_map_covMatrix (Pr := Pr) hY0 hC0 g'
  refine ⟨covMatrix Pr fun ω => g' (Y 0 ω), covMatrix_posSemidef hgY hgC, fun s s' => ?_, ?_, ?_⟩
  · have h4 : ∫ ω, g' (Y 0 ω) ∂Pr = g' (∫ ω, Y 0 ω ∂Pr) := g'.integral_comp_comm hint
    simp only [covMatrix, Matrix.of_apply, h4, map_sub, PiLp.sub_apply]
  · exact limit_as_map g' hmap (delta_method (fun _ => Pr)
      (fun M ω => sampleMean fun m : Fin M => Y m ω) (fun _ => ∫ ω', Y 0 ω' ∂Pr) tendsto_const_nhds
      g g' hg hgm _ (vector_clt Y hYm hind hident hC))
  · filter_upwards [sample_limits Y hYm hind hident hC] with ω hω f
    have h1 := resample_clt (fun m => Y m ω) (fun m => hC m ω) _ _
      (covMatrix_posSemidef (Pr := Pr) hY0 hC0) hω.1 hω.2
    have hmeas : ∀ M : ℕ, Measurable fun I : Fin M → Fin M =>
        g (sampleMean fun l => Y (I l) ω) := fun M => measurable_of_finite _
    have h2 := limit_as_map g' hmap (delta_method
      (fun M => uniformOn (univ : Set (Fin M → Fin M)))
      (fun M I => sampleMean fun l => Y (I l) ω) (fun M => sampleMean fun m : Fin M => Y m ω)
      hω.1 g g' hg (fun M => (hmeas M).aemeasurable) _ h1)
    have h3 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h2.forall_aemeasurable
      (by fun_prop)).1 h2 f
    refine h3.congr fun M => ?_
    rw [bootLaw, integral_map (measurable_of_finite _).aemeasurable (by fun_prop)]
    rfl

end ChromatinGCI
