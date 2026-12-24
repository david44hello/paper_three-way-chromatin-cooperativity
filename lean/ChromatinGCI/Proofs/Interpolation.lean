-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Proofs.Moments
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Determinant interpolation for polynomial tests

We use the principal-minor expansion in Royen's argument. Differentiating a
finite polynomial test gives the cube of the Laplace transform. Positivity
then follows from three moment lifts, with no transform inversion. -/

open Matrix MeasureTheory Set Filter Topology Polynomial

noncomputable section
namespace ChromatinGCI.Royen

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

@[expose] public def principal (A : Matrix ι ι ℝ) (s : Finset ι) : ℝ :=
  (A.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det

@[expose] public def divisor (A : Matrix ι ι ℝ) (k : ι → ℕ) : ℝ :=
  (1 + diagonal (fun i => (k i : ℝ)) * A).det

private lemma minor_expansion (A : Matrix ι ι ℝ) (k : ι → ℕ) :
    divisor A k = ∑ s : Finset ι, principal A s * ∏ i ∈ s, (k i : ℝ) := by
  let B := diagonal (fun i => (k i : ℝ)) * A
  let D := (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ)
  rw [divisor, add_comm]
  change D (B.row + (1 : Matrix ι ι ℝ).row) = _
  rw [D.map_add_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  change (Matrix.of (s.piecewise B.row (1 : Matrix ι ι ℝ).row)).det = _
  rw [Matrix.det_piecewise_one_eq_submatrix_det, mul_comm, principal]
  have he : B.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι) =
      Matrix.of (fun i j : s => (k i.val : ℝ) * A i.val j.val) := by
    ext i j
    simp [B, diagonal_mul]
  rw [he]
  refine (Matrix.det_mul_column (fun i : s => (k i.val : ℝ))
    (A.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι))).trans ?_
  congr 1
  exact Finset.prod_attach s (fun i => (k i : ℝ))

private def transform (A : Matrix ι ι ℝ) (k : ι → ℕ) : ℝ := (Real.sqrt (divisor A k))⁻¹

private lemma transform_deriv (A : ℝ → Matrix ι ι ℝ) (k : ι → ℕ) (t : ℝ)
    (hd : ∀ s, DifferentiableAt ℝ (fun r => principal (A r) s) t)
    (hp : 0 < divisor (A t) k) :
    HasDerivAt (fun r => transform (A r) k)
      (∑ s : Finset ι, (-deriv (fun r => principal (A r) s) t / 2) *
        (∏ i ∈ s, (k i : ℝ)) * transform (A t) k ^ 3) t := by
  have hdet : HasDerivAt (fun r => divisor (A r) k)
      (∑ s : Finset ι, deriv (fun r => principal (A r) s) t * ∏ i ∈ s, (k i : ℝ)) t := by
    simp_rw [minor_expansion]
    exact HasDerivAt.fun_sum fun s _ =>
      (hd s).hasDerivAt.mul_const (∏ i ∈ s, (k i : ℝ))
  have h := (hdet.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne'
  unfold transform
  apply HasDerivAt.congr_deriv h
  simp only [← Finset.sum_neg_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun s _ => by ring

private lemma divisor_pos (A : Matrix ι ι ℝ) (k : ι → ℕ)
    {x : ℝ} (h : x ^ 2 * divisor A k = 1) : 0 < divisor A k := by
  by_contra! hh
  exact one_pos.not_ge (h ▸ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hh : (1:ℝ) ≤ 0)

private lemma transform_eq (μ : Measure Ω) (u : Ω → ι → ℝ)
    (hb : ∀ x i, u x i ∈ Icc (0:ℝ) 1) (A : Matrix ι ι ℝ) (k : ι → ℕ)
    (h : cubeMoment μ u k ^ 2 * divisor A k = 1) : transform A k = cubeMoment μ u k := by
  have h0 : 0 ≤ cubeMoment μ u k :=
    integral_nonneg fun x => Finset.prod_nonneg fun i _ => pow_nonneg (hb x i).1 _
  have hr := congrArg Real.sqrt h
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0, Real.sqrt_one] at hr
  exact (eq_inv_of_mul_eq_one_left hr).symm

variable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : ℝ → Ω → ι → ℝ) (A : ℝ → Matrix ι ι ℝ)

private theorem transform_comparison
    (hu : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, Measurable fun x => u t x i)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ x i, u t x i ∈ Icc (0:ℝ) 1)
    (hL : ∀ t ∈ Icc (0:ℝ) 1, ∀ k, cubeMoment μ (u t) k ^ 2 * divisor (A t) k = 1)
    (hd : ∀ s, Differentiable ℝ (fun t => principal (A t) s))
    (hm : ∀ s, AntitoneOn (fun t => principal (A t) s) (Icc (0:ℝ) 1))
    (p : ℝ[X]) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ p.eval x)
    (h1 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ (derivative p).eval x) :
    (∫ x, ∏ i, p.eval (u 0 x i) ∂μ) ≤ ∫ x, ∏ i, p.eval (u 1 x i) ∂μ := by
  let c := fun k : ι → ℕ => ∏ i, p.coeff (k i)
  let b := fun t s => -deriv (fun r => principal (A r) s) t / 2
  let f := fun t => ∑ k ∈ indices ι p, c k * transform (A t) k
  let g := fun t => ∑ k ∈ indices ι p, c k *
    ∑ s : Finset ι, b t s * (∏ i ∈ s, (k i : ℝ)) * transform (A t) k ^ 3
  have hh (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (g t) t :=
    HasDerivAt.fun_sum fun k _ => (transform_deriv A k t (fun s => hd s t)
      (divisor_pos _ _ (hL t ht k))).const_mul (c k)
  have hmono : MonotoneOn f (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _)
      (fun t ht => (hh t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hh t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    have hsign (s : Finset ι) : 0 ≤ b t s := by
      have hh' := ((hm s).derivWithin_nonpos (x := t))
      rw [derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)] at hh'
      exact div_nonneg (neg_nonneg.mpr hh') (by norm_num)
    have he (k) := transform_eq μ _ (hb t ht') _ k (hL t ht' k)
    simp only [g, he, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun s _ => ?_
    have h := mul_nonneg (hsign s) (cube_weight_nonneg (hu t ht') (hb t ht') μ p h0 h1 s)
    rw [Finset.mul_sum] at h
    exact h.trans_eq (Finset.sum_congr rfl fun k _ => by dsimp [c]; ring)
  have heq (t) (ht : t ∈ Icc (0:ℝ) 1) : (∫ x, ∏ i, p.eval (u t x i) ∂μ) = f t := by
    rw [polynomial_expectation (hu t ht) (hb t ht)]
    exact Finset.sum_congr rfl fun k _ =>
      congrArg (c k * ·) (transform_eq _ _ (hb t ht) _ k (hL t ht k)).symm
  rw [heq 0 (left_mem_Icc.mpr zero_le_one), heq 1 (right_mem_Icc.mpr zero_le_one)]
  exact hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

/-- Moment criterion for upper-orthant comparison, allowing singular matrices. -/
public theorem orthant_interpolation
    (hu : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, Measurable fun x => u t x i)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ x i, u t x i ∈ Icc (0:ℝ) 1)
    (hL : ∀ t ∈ Icc (0:ℝ) 1, ∀ k, cubeMoment μ (u t) k ^ 2 * divisor (A t) k = 1)
    (hd : ∀ s, Differentiable ℝ (fun t => principal (A t) s))
    (hm : ∀ s, AntitoneOn (fun t => principal (A t) s) (Icc (0:ℝ) 1)) :
    μ.real {x | ∀ i, 1/2 ≤ u 0 x i} ≤ μ.real {x | ∀ i, 1/2 ≤ u 1 x i} :=
  orthant_of_polynomial _ _ (hu 0 (left_mem_Icc.mpr zero_le_one))
    (hu 1 (right_mem_Icc.mpr zero_le_one)) (hb 0 (left_mem_Icc.mpr zero_le_one))
    (hb 1 (right_mem_Icc.mpr zero_le_one)) (transform_comparison μ u A hu hb hL hd hm)

end ChromatinGCI.Royen
