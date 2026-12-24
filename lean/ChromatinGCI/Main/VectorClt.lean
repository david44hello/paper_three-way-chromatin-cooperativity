-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Main.SampleMean
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.CramerWold
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # The central limit theorem for bounded vectors -/

open MeasureTheory ProbabilityTheory Set Filter Topology RealInnerProductSpace
open scoped BoundedContinuousFunction

noncomputable section
namespace ChromatinGCI

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
  [IsProbabilityMeasure Pr]

/-- The covariance matrix of a random vector. -/
@[expose] public def covMatrix (Pr : Measure Ω) (Y : Ω → EuclideanSpace ℝ κ) : Matrix κ κ ℝ :=
  Matrix.of fun s s' => ∫ ω, (Y ω s - (∫ ω', Y ω' ∂Pr) s) * (Y ω s' - (∫ ω', Y ω' ∂Pr) s') ∂Pr

private theorem measurable_euclidean_coordinate
    {Y : Ω → EuclideanSpace ℝ κ} (hY : Measurable Y) (i : κ) :
    Measurable (fun ω => Y ω i) := by
  exact
    (show Continuous (fun y : EuclideanSpace ℝ κ => y i) by
      fun_prop).measurable.comp hY

private theorem covMatrix_entry_integrable
    {Y : Ω → EuclideanSpace ℝ κ} (hY : Measurable Y) {C : ℝ}
    (hC : ∀ ω, ‖Y ω‖ ≤ C) (i j : κ) :
    Integrable
      (fun ω =>
        (Y ω i - (∫ ω', Y ω' ∂Pr) i) *
          (Y ω j - (∫ ω', Y ω' ∂Pr) j)) Pr := by
  have hcoord (k : κ) : Measurable (fun ω => Y ω k) :=
    measurable_euclidean_coordinate hY k
  have hbound (k : κ) (ω : Ω) :
      ‖Y ω k - (∫ ω', Y ω' ∂Pr) k‖ ≤
        |C| + ‖(∫ ω', Y ω' ∂Pr) k‖ := by
    calc
      ‖Y ω k - (∫ ω', Y ω' ∂Pr) k‖ ≤
          ‖Y ω k‖ + ‖(∫ ω', Y ω' ∂Pr) k‖ := norm_sub_le _ _
      _ ≤ |C| + ‖(∫ ω', Y ω' ∂Pr) k‖ :=
        add_le_add
          ((PiLp.norm_apply_le (Y ω) k).trans ((hC ω).trans (le_abs_self C)))
          (le_refl _)
  refine
    (integrable_const
      ((|C| + ‖(∫ ω', Y ω' ∂Pr) i‖) *
        (|C| + ‖(∫ ω', Y ω' ∂Pr) j‖))).mono'
      (((hcoord i).sub measurable_const).mul
        ((hcoord j).sub measurable_const)).aestronglyMeasurable ?_
  filter_upwards [] with ω
  rw [norm_mul]
  exact mul_le_mul (hbound i ω) (hbound j ω) (norm_nonneg _)
    (add_nonneg (abs_nonneg C) (norm_nonneg _))

private theorem covMatrix_quadratic_eq_integral_sq
    {Y : Ω → EuclideanSpace ℝ κ} (hY : Measurable Y) {C : ℝ}
    (hC : ∀ ω, ‖Y ω‖ ≤ C) (x : κ → ℝ) :
    x ⬝ᵥ (covMatrix Pr Y).mulVec x =
      ∫ ω, (∑ i, x i * (Y ω i - (∫ ω', Y ω' ∂Pr) i)) ^ 2 ∂Pr := by
  classical
  let Z : Ω → κ → ℝ := fun ω i => Y ω i - (∫ ω', Y ω' ∂Pr) i
  have hZ (i j : κ) :
      Integrable (fun ω => Z ω i * Z ω j) Pr :=
    covMatrix_entry_integrable hY hC i j
  have hInt (i j : κ) :
      Integrable (fun ω => x i * (Z ω i * Z ω j) * x j) Pr :=
    ((hZ i j).const_mul (x i)).mul_const (x j)
  calc
    x ⬝ᵥ (covMatrix Pr Y).mulVec x =
        ∑ i, ∑ j, ∫ ω, x i * (Z ω i * Z ω j) * x j ∂Pr := by
      simp only [dotProduct, Matrix.mulVec, covMatrix, Matrix.of_apply, Z,
        Finset.mul_sum, integral_mul_const, integral_const_mul] <;>
        simp only [mul_assoc]
    _ = ∫ ω, ∑ i, ∑ j, x i * (Z ω i * Z ω j) * x j ∂Pr := by
      symm
      rw [integral_finset_sum]
      · apply Finset.sum_congr rfl
        intro i hi
        exact integral_finset_sum _ (fun j _ => hInt i j)
      · intro i hi
        exact integrable_finset_sum _ (fun j _ => hInt i j)
    _ = ∫ ω, (∑ i, x i * Z ω i) ^ 2 ∂Pr := by
      apply integral_congr_ae
      filter_upwards [] with ω
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring

public theorem covMatrix_posSemidef {Y : Ω → EuclideanSpace ℝ κ} (hY : Measurable Y) {C : ℝ}
    (hC : ∀ ω, ‖Y ω‖ ≤ C) : (covMatrix Pr Y).PosSemidef := by
  constructor
  · change (covMatrix Pr Y).conjTranspose = covMatrix Pr Y
    ext i j
    change
      (∫ ω, (Y ω j - (∫ ω', Y ω' ∂Pr) j) *
        (Y ω i - (∫ ω', Y ω' ∂Pr) i) ∂Pr) =
      ∫ ω, (Y ω i - (∫ ω', Y ω' ∂Pr) i) *
        (Y ω j - (∫ ω', Y ω' ∂Pr) j) ∂Pr
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)
  · intro x
    have hq :
        0 ≤ (fun i => x i) ⬝ᵥ (covMatrix Pr Y).mulVec (fun i => x i) := by
      rw [covMatrix_quadratic_eq_integral_sq hY hC (fun i => x i)]
      exact integral_nonneg fun ω => sq_nonneg _
    simpa [Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum,
      mul_assoc] using hq

private theorem integrable_bounded_euclidean
    {Y : Ω → EuclideanSpace ℝ κ} (hY : Measurable Y) {C : ℝ}
    (hC : ∀ ω, ‖Y ω‖ ≤ C) :
    Integrable Y Pr := by
  refine (integrable_const |C|).mono' hY.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun ω => (hC ω).trans (le_abs_self C)

private theorem measurable_inner_projection
    {Y : Ω → EuclideanSpace ℝ κ} (hY : Measurable Y)
    (t : EuclideanSpace ℝ κ) :
    Measurable (fun ω => ⟪Y ω, t⟫) := by
  fun_prop

private theorem inner_projection_memLp_two
    {Y : Ω → EuclideanSpace ℝ κ} (hY : Measurable Y) {C : ℝ}
    (hC : ∀ ω, ‖Y ω‖ ≤ C) (t : EuclideanSpace ℝ κ) :
    MemLp (fun ω => ⟪Y ω, t⟫) 2 Pr := by
  refine MemLp.of_bound
    (measurable_inner_projection hY t).aestronglyMeasurable (|C| * ‖t‖) ?_
  exact Filter.Eventually.of_forall fun ω =>
    (norm_inner_le_norm (Y ω) t).trans
      (mul_le_mul_of_nonneg_right ((hC ω).trans (le_abs_self C)) (norm_nonneg t))

private theorem integral_inner_projection
    {Y : Ω → EuclideanSpace ℝ κ} (hY : Integrable Y Pr)
    (t : EuclideanSpace ℝ κ) :
    (∫ ω, ⟪Y ω, t⟫ ∂Pr) = ⟪∫ ω, Y ω ∂Pr, t⟫ := by
  calc
    (∫ ω, ⟪Y ω, t⟫ ∂Pr) = ∫ ω, ⟪t, Y ω⟫ ∂Pr := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => (real_inner_comm (Y ω) t).symm
    _ = ⟪t, ∫ ω, Y ω ∂Pr⟫ := integral_inner hY t
    _ = ⟪∫ ω, Y ω ∂Pr, t⟫ := real_inner_comm _ _

/-- The centered second moment of a projection is the covariance quadratic form. -/
private theorem inner_projection_centered_second_moment
    {Y : Ω → EuclideanSpace ℝ κ} (hY : Measurable Y) {C : ℝ}
    (hC : ∀ ω, ‖Y ω‖ ≤ C) (t : EuclideanSpace ℝ κ) :
    (∫ ω, (⟪Y ω, t⟫ - (∫ ω', ⟪Y ω', t⟫ ∂Pr)) ^ 2 ∂Pr) =
      (fun i => t i) ⬝ᵥ (covMatrix Pr Y).mulVec (fun i => t i) := by
  rw [covMatrix_quadratic_eq_integral_sq hY hC]
  rw [integral_inner_projection (integrable_bounded_euclidean hY hC) t]
  apply integral_congr_ae
  filter_upwards [] with ω
  apply congrArg (fun u : ℝ => u ^ 2)
  rw [← inner_sub_left]
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- The finite second moment needed for the Gaussian covariance formula. -/
private theorem multivariateGaussian_memLp_two (S : Matrix κ κ ℝ) :
    MemLp (fun y : EuclideanSpace ℝ κ => y) 2
      (multivariateGaussian 0 S) := by
  exact IsGaussian.memLp_id (multivariateGaussian 0 S) 2 (by simp)

/-- The projected limiting law has the same variance as the projected observation. -/
private theorem bounded_projection_gaussian_hasLaw
    {Y : Ω → EuclideanSpace ℝ κ} (hY : Measurable Y) {C : ℝ}
    (hC : ∀ ω, ‖Y ω‖ ≤ C) (t : EuclideanSpace ℝ κ) :
    HasLaw (fun y : EuclideanSpace ℝ κ => ⟪y, t⟫)
      (gaussianReal 0 (Var[fun ω => ⟪Y ω, t⟫; Pr]).toNNReal)
      (multivariateGaussian 0 (covMatrix Pr Y)) := by
  refine ⟨?_, ?_⟩
  · exact
      (show Measurable (fun y : EuclideanSpace ℝ κ => ⟪y, t⟫) by
        fun_prop).aemeasurable
  · let G : Measure (EuclideanSpace ℝ κ) :=
      multivariateGaussian 0 (covMatrix Pr Y)
    have hG_L2 : MemLp (fun y : EuclideanSpace ℝ κ => y) 2 G :=
      multivariateGaussian_memLp_two (covMatrix Pr Y)
    have hmean : (∫ y, ⟪t, y⟫ ∂G) = 0 := by
      have hi : Integrable (fun y : EuclideanSpace ℝ κ => y) G :=
        hG_L2.integrable (by norm_num)
      rw [integral_inner hi t]
      simp [G]
    have hvarG :
        Var[fun y : EuclideanSpace ℝ κ => ⟪t, y⟫; G] =
          (fun i => t i) ⬝ᵥ (covMatrix Pr Y).mulVec (fun i => t i) := by
      rw [← covariance_self]
      · rw [← covarianceBilin_apply_eq_cov]
        · exact covarianceBilin_multivariateGaussian
            (covMatrix_posSemidef hY hC) t t
        · exact hG_L2
      · exact Measurable.aemeasurable <| by fun_prop
    have hvarY :
        Var[fun ω => ⟪Y ω, t⟫; Pr] =
          (fun i => t i) ⬝ᵥ (covMatrix Pr Y).mulVec (fun i => t i) := by
      rw [variance_eq_integral
        (measurable_inner_projection hY t).aemeasurable]
      exact inner_projection_centered_second_moment hY hC t
    change G.map (fun y => ⟪y, t⟫) = _
    have hswap :
        (fun y : EuclideanSpace ℝ κ => ⟪y, t⟫) =
          (fun y : EuclideanSpace ℝ κ => ⟪t, y⟫) := by
      funext y
      exact (real_inner_comm y t).symm
    rw [hswap]
    change G.map (innerSL ℝ t) = _
    rw [IsGaussian.map_eq_gaussianReal]
    change
      gaussianReal (∫ y, ⟪t, y⟫ ∂G)
          (Var[fun y : EuclideanSpace ℝ κ => ⟪t, y⟫; G]).toNNReal =
        gaussianReal 0 (Var[fun ω => ⟪Y ω, t⟫; Pr]).toNNReal
    rw [hmean, hvarG, hvarY]

private theorem aemeasurable_normalized_sampleMean
    (Y : ℕ → Ω → EuclideanSpace ℝ κ) (hYm : ∀ m, Measurable (Y m))
    (m₀ : EuclideanSpace ℝ κ) (M : ℕ) :
    AEMeasurable
      (fun ω => √(M : ℝ) • ((sampleMean fun m : Fin M => Y m ω) - m₀)) Pr := by
  have hs : AEMeasurable (fun ω => ∑ m : Fin M, Y m ω) Pr :=
    Finset.aemeasurable_fun_sum _ fun m _ => (hYm (m : ℕ)).aemeasurable
  have hinv : AEMeasurable (fun _ : Ω => (M : ℝ)⁻¹) Pr :=
    aemeasurable_const
  have hroot : AEMeasurable (fun _ : Ω => √(M : ℝ)) Pr :=
    aemeasurable_const
  change AEMeasurable
    (fun ω => √(M : ℝ) • ((M : ℝ)⁻¹ • (∑ m : Fin M, Y m ω) - m₀)) Pr
  exact hroot.smul ((hinv.smul hs).sub aemeasurable_const)

private theorem sqrt_mul_inv_sub (M : ℕ) (a b : ℝ) :
    √(M : ℝ) * ((M : ℝ)⁻¹ * a - b) =
      (√(M : ℝ))⁻¹ * (a - (M : ℝ) * b) := by
  by_cases hM : M = 0
  · subst M
    simp
  have hMpos : 0 < (M : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hM
  have hMr : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hs : √(M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hMpos)
  apply mul_right_cancel₀ hs
  calc
    √(M : ℝ) * ((M : ℝ)⁻¹ * a - b) * √(M : ℝ) =
        (√(M : ℝ)) ^ 2 * ((M : ℝ)⁻¹ * a - b) := by
      ring
    _ = a - (M : ℝ) * b := by
      rw [Real.sq_sqrt (Nat.cast_nonneg M), mul_sub, ← mul_assoc,
        mul_inv_cancel₀ hMr, one_mul]
    _ = (√(M : ℝ))⁻¹ * (a - (M : ℝ) * b) * √(M : ℝ) := by
      rw [mul_assoc, mul_comm (a - (M : ℝ) * b) (√(M : ℝ)),
        ← mul_assoc, inv_mul_cancel₀ hs, one_mul]

private theorem inner_sampleMean_normalization
    (y : ℕ → EuclideanSpace ℝ κ) (m₀ t : EuclideanSpace ℝ κ) (M : ℕ) :
    ⟪√(M : ℝ) • ((sampleMean fun m : Fin M => y m) - m₀), t⟫ =
      (√(M : ℝ))⁻¹ *
        ((∑ m ∈ Finset.range M, ⟪y m, t⟫) - (M : ℝ) * ⟪m₀, t⟫) := by
  simpa only [sampleMean, real_inner_smul_left, inner_sub_left, sum_inner,
    Fin.sum_univ_eq_sum_range] using
    sqrt_mul_inv_sub M (∑ m ∈ Finset.range M, ⟪y m, t⟫) ⟪m₀, t⟫

/-- The scalar-projection step, with the normalization used by the real CLT. -/
private theorem bounded_projection_clt
    (Y : ℕ → Ω → EuclideanSpace ℝ κ) (hYm : ∀ m, Measurable (Y m))
    (hind : iIndepFun Y Pr) (hident : ∀ m, IdentDistrib (Y m) (Y 0) Pr Pr)
    {C : ℝ} (hC : ∀ m ω, ‖Y m ω‖ ≤ C) (t : EuclideanSpace ℝ κ) :
    TendstoInDistribution
      (fun (M : ℕ) ω =>
        (√(M : ℝ))⁻¹ *
          ((∑ m ∈ Finset.range M, ⟪Y m ω, t⟫) -
            (M : ℝ) * ⟪∫ ω', Y 0 ω' ∂Pr, t⟫))
      atTop (fun y : EuclideanSpace ℝ κ => ⟪y, t⟫) (fun _ => Pr)
      (multivariateGaussian 0 (covMatrix Pr (Y 0))) := by
  have hproj_meas (m : ℕ) : Measurable (fun ω => ⟪Y m ω, t⟫) :=
    measurable_inner_projection (hYm m) t
  have hproj_L2 (m : ℕ) : MemLp (fun ω => ⟪Y m ω, t⟫) 2 Pr :=
    inner_projection_memLp_two (hYm m) (hC m) t
  have hproj_ind : iIndepFun (fun m ω => ⟪Y m ω, t⟫) Pr :=
    hind.comp (fun _ y => ⟪y, t⟫) (by fun_prop)
  have hproj_ident (m : ℕ) :
      IdentDistrib (fun ω => ⟪Y m ω, t⟫) (fun ω => ⟪Y 0 ω, t⟫) Pr Pr :=
    (hident m).comp (u := fun y : EuclideanSpace ℝ κ => ⟪y, t⟫) (by fun_prop)
  have hmean_integrable : Integrable (Y 0) Pr :=
    integrable_bounded_euclidean (hYm 0) (hC 0)
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := fun m ω => ⟪Y m ω, t⟫)
    (bounded_projection_gaussian_hasLaw (hYm 0) (hC 0) t)
    (hproj_L2 0) hproj_ind hproj_ident
  simpa only [integral_inner_projection hmean_integrable t] using hclt

/-- **Central limit theorem.** Means of independent, identically distributed, bounded vectors. -/
public theorem vector_clt (Y : ℕ → Ω → EuclideanSpace ℝ κ) (hYm : ∀ m, Measurable (Y m))
    (hind : iIndepFun Y Pr) (hident : ∀ m, IdentDistrib (Y m) (Y 0) Pr Pr)
    {C : ℝ} (hC : ∀ m ω, ‖Y m ω‖ ≤ C) :
    TendstoInDistribution (fun (M : ℕ) ω => √(M : ℝ) •
      ((sampleMean fun m : Fin M => Y m ω) - ∫ ω', Y 0 ω' ∂Pr)) atTop id (fun _ => Pr)
      (multivariateGaussian 0 (covMatrix Pr (Y 0))) := by
  refine TendstoInDistribution.of_inner measurable_id.aemeasurable ?_ ?_
  · intro M
    exact aemeasurable_normalized_sampleMean Y hYm (∫ ω', Y 0 ω' ∂Pr) M
  · intro t
    have hnorm :
        (fun (M : ℕ) (ω : Ω) =>
          ⟪√(M : ℝ) •
            ((sampleMean fun m : Fin M => Y m ω) - ∫ ω', Y 0 ω' ∂Pr), t⟫) =
        (fun (M : ℕ) (ω : Ω) =>
          (√(M : ℝ))⁻¹ *
            ((∑ m ∈ Finset.range M, ⟪Y m ω, t⟫) -
              (M : ℝ) * ⟪∫ ω', Y 0 ω' ∂Pr, t⟫)) := by
      funext M ω
      exact inner_sampleMean_normalization
        (fun m => Y m ω) (∫ ω', Y 0 ω' ∂Pr) t M
    change TendstoInDistribution
      (fun (M : ℕ) (ω : Ω) =>
        ⟪√(M : ℝ) •
          ((sampleMean fun m : Fin M => Y m ω) - ∫ ω', Y 0 ω' ∂Pr), t⟫)
      atTop (fun y : EuclideanSpace ℝ κ => ⟪y, t⟫) (fun _ => Pr)
      (multivariateGaussian 0 (covMatrix Pr (Y 0)))
    rw [hnorm]
    exact bounded_projection_clt Y hYm hind hident hC t

end ChromatinGCI
