-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Proofs.Entropy
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! # Mean contacts and the response to varying the coupling -/

open MeasureTheory Real Set Filter Topology

noncomputable section
namespace ChromatinGCI

variable {m : ℕ}
private abbrev Vec (m : ℕ) := Fin m → ℝ
private def row (c : Vec m) : Vec m →L[ℝ] ℝ :=
  ∑ a, c a • (ContinuousLinearMap.proj a : Vec m →L[ℝ] ℝ)

private lemma row_apply (c J : Vec m) : row c J = ∑ a, J a * c a := by
  simp [row, mul_comm]

private lemma row_bound (c : Vec m) (h : ∀ a, c a ∈ Icc (0 : ℝ) 1) : ‖row c‖ ≤ m := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _) fun v => ?_
  rw [row_apply]
  calc
    _ ≤ ∑ a, ‖v a * c a‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin m, ‖v‖ := Finset.sum_le_sum fun a _ => by
      rw [norm_mul, Real.norm_eq_abs (c a), abs_of_nonneg (h a).1]
      exact (mul_le_of_le_one_right (norm_nonneg _) (h a).2).trans (norm_le_pi_norm v a)
    _ = _ := by simp

variable {X : Type*} [MeasurableSpace X] {C : X → Fin m → ℝ}
  (hC : Measurable C) (hb : ∀ x a, C x a ∈ Icc (0 : ℝ) 1)
  (μ : Measure X) [IsProbabilityMeasure μ]

private def moment (μ : Measure X) (C : X → Fin m → ℝ) (g : X → ℝ) (J : Vec m) : ℝ :=
  ∫ x, exp (∑ a, J a * C x a) * g x ∂μ

include hC hb

/-- Differentiate unnormalized weighted expectations, with a single uniform
bound on the derivative in a neighborhood of the current coupling. -/
private theorem moment_deriv (g : X → ℝ) (hg : Measurable g) (hg1 : ∀ x, ‖g x‖ ≤ 1)
    (J : Vec m) :
    HasFDerivAt (moment μ C g)
      (row fun b => moment μ C (fun x => g x * C x b) J) J := by
  let F := fun (K : Vec m) x => exp (∑ a, K a * C x a) * g x
  let D := fun (K : Vec m) x => g x • (exp (∑ a, K a * C x a) • row (C x))
  let M := (∑ a, |J a|) + 1
  let s := {K : Vec m | ∑ a, |K a| < M}
  have hs : s ∈ 𝓝 J :=
    (show Continuous (fun K : Vec m => ∑ a, |K a|) by fun_prop).continuousAt
      (gt_mem_nhds (show (∑ a, |J a|) < M from lt_add_one _))
  have hF (K : Vec m) : Integrable (F K) μ :=
    (weight_integrable hC hb μ K).mul_bdd hg.aestronglyMeasurable (ae_of_all μ hg1)
  have hD : AEStronglyMeasurable (D J) μ := by
    have hrow : Continuous (row (m := m)) := by
      unfold row
      fun_prop
    exact hg.aestronglyMeasurable.smul
      ((weight_integrable hC hb μ J).aestronglyMeasurable.smul
        (hrow.comp_aestronglyMeasurable hC.aestronglyMeasurable))
  have hbound (x : X) (K : Vec m) (hK : K ∈ s) : ‖D K x‖ ≤ exp M * m := by
    dsimp only [D]
    rw [norm_smul, norm_smul, Real.norm_eq_abs (exp _), abs_of_pos (exp_pos _)]
    have hw := exp_le_exp.mpr (((le_abs_self _).trans (score_bound hb K x)).trans
      (le_of_lt (show (∑ a, |K a|) < M from hK)))
    exact (mul_le_of_le_one_left (mul_nonneg (exp_pos _).le (norm_nonneg _)) (hg1 x)).trans
      (mul_le_mul hw (row_bound (C x) (hb x)) (norm_nonneg _) (exp_pos M).le)
  have hdiff (x : X) (K : Vec m) : HasFDerivAt (fun v => F v x) (D K x) K := by
    have hl : HasFDerivAt (fun v => ∑ a, v a * C x a) (row (C x)) K := by
      simpa only [← row_apply] using (row (C x)).hasFDerivAt (x := K)
    exact hl.exp.mul_const (g x)
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := D) (bound := fun _ => exp M * m) hs
    (Eventually.of_forall fun K => (hF K).aestronglyMeasurable) (hF J) hD
    (ae_of_all μ hbound) (integrable_const _) (ae_of_all μ fun x K _ => hdiff x K)
  refine h.congr_fderiv ?_
  have hdi : Integrable (D J) μ := Integrable.of_bound hD _
    (ae_of_all μ fun x => hbound x J (mem_of_mem_nhds hs))
  have hig (b : Fin m) : Integrable (fun x => F J x * C x b) μ := by
    refine (hF J).mul_bdd (kernel_integrable hC hb μ b).aestronglyMeasurable (c := 1) ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb x b).1]
      exact (hb x b).2
  ext v
  rw [ContinuousLinearMap.integral_apply hdi, row_apply]
  calc
    _ = ∫ x, ∑ b, v b * (F J x * C x b) ∂μ := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      simp only [D, F, smul_apply, smul_eq_mul, row_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    _ = _ := by
      rw [integral_finsetSum _ (fun b _ => (hig b).const_mul (v b))]
      simp only [integral_const_mul, F, moment, mul_assoc]


private def partitionFn (μ : Measure X) (C : X → Fin m → ℝ) (J : Vec m) :=
  ∫ x, exp (∑ a, J a * C x a) ∂μ

omit hC hb [IsProbabilityMeasure μ] in
private lemma tilt_integral (J : Vec m) (g : X → ℝ) :
    (∫ x, g x ∂pairFamily μ C J) = (partitionFn μ C J)⁻¹ * moment μ C g J := by
  rw [pairFamily, integral_tilted, moment, ← integral_const_mul]
  simp only [partitionFn, smul_eq_mul, div_eq_mul_inv]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

private lemma logZ_deriv (J : Vec m) :
    HasFDerivAt (fun K => log (partitionFn μ C K))
      (row (meanVec (pairFamily μ C J) C)) J := by
  have hd : HasFDerivAt (partitionFn μ C)
      (row fun b => moment μ C (fun x => C x b) J) J := by
    have he : moment μ C (fun _ => 1) = partitionFn μ C := by
      funext K
      simp [moment, partitionFn]
    simpa only [he, one_mul] using
      (moment_deriv hC hb μ (fun _ => 1) measurable_const (by simp) J)
  refine (hd.log (integral_exp_pos (weight_integrable hC hb μ J)).ne').congr_fderiv ?_
  ext v
  rw [smul_apply, smul_eq_mul, row_apply, row_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [meanVec, tilt_integral]
  ring

/-- The log partition function has the mean contact vector as its gradient. -/
public theorem log_partition_gradient (J : Fin m → ℝ) :
    HasFDerivAt (fun K : Fin m → ℝ => log (∫ x, exp (∑ a, K a * C x a) ∂μ))
      (∑ a, meanVec (pairFamily μ C J) C a • (ContinuousLinearMap.proj a :
        (Fin m → ℝ) →L[ℝ] ℝ)) J := logZ_deriv hC hb μ J

/-- Theorem 5(3b). The full Fréchet derivative of the mean vector is the
covariance matrix acting on the perturbation, including singular cases. -/
public theorem mean_response (J : Fin m → ℝ) :
    HasFDerivAt (fun K => meanVec (pairFamily μ C K) C)
      (covMat (pairFamily μ C J) C).mulVecLin.toContinuousLinearMap J := by
  have hz (K : Vec m) : 0 < partitionFn μ C K := integral_exp_pos (weight_integrable hC hb μ K)
  apply hasFDerivAt_pi'.mpr
  intro a
  have hcoord : ∀ x, ‖C x a‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x a).1]
    exact (hb x a).2
  have ha := moment_deriv hC hb μ (fun x => C x a) ((measurable_pi_apply a).comp hC) hcoord J
  have ht := (logZ_deriv hC hb μ J).neg.exp.mul ha
  refine (ht.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · refine Eventually.of_forall fun K => ?_
    simp only [meanVec, tilt_integral, Pi.mul_apply, Pi.neg_apply, exp_neg, exp_log (hz K)]
  · ext v
    change _ = ∑ b, covMat (pairFamily μ C J) C a b * v b
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, row_apply, Pi.neg_apply, exp_neg,
      exp_log (hz J), Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [covMat, Matrix.of_apply, meanVec, tilt_integral]
    ring

/-- Restricting perturbations to the anchor subspace restricts the first
variation to the image of that subspace under the covariance matrix. -/
public theorem anchor_response {N : ℕ} (edge : Fin m → Fin N × Fin N) (anchor : Fin N)
    (J v : Fin m → ℝ) (hv : v ∈ anchorCouplings edge anchor) :
    fderiv ℝ (fun K => meanVec (pairFamily μ C K) C) J v ∈
      (anchorCouplings edge anchor).map (covMat (pairFamily μ C J) C).mulVecLin := by
  rw [(mean_response hC hb μ J).fderiv]
  exact ⟨v, hv, rfl⟩

end ChromatinGCI
