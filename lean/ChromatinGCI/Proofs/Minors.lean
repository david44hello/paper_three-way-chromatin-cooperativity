-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Proofs.GaussianIntegral
public import ChromatinGCI.Proofs.Interpolation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Cross-block interpolation decreases all principal minors

For a weaker cross block the covariance is a convex combination of the
original and its reflection. Convexity of the exponential bounds the
Gaussian quadratic integral. Regularization covers singular submatrices. -/

noncomputable section
namespace ChromatinGCI.Royen
open Matrix Set MeasureTheory ProbabilityTheory Real Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}

private def weight (A : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :=
  exp (-(z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)) / 2)

omit [DecidableEq ι] in
private lemma weight_int (h : A.PosSemidef) : Integrable (weight A) (stdGaussian _) := by
  refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) 1 ?_
  · unfold weight Matrix.mulVec dotProduct
    fun_prop
  · refine ae_of_all _ fun z => ?_
    have hp := h.dotProduct_mulVec_nonneg z.ofLp
    rw [star_trivial] at hp
    rw [weight, Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
    linarith

omit [DecidableEq ι] in
private lemma quad_bound (hA : A.PosSemidef) (hB : B.PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    quadInt (a • A + b • B) ≤ a * quadInt A + b * quadInt B := by
  have hi := weight_int ((hA.smul ha).add (hB.smul hb))
  have hu := (weight_int hA).const_mul a
  have hv := (weight_int hB).const_mul b
  have h : weight (a • A + b • B) ≤ fun z => a * weight A z + b * weight B z := by
    intro z
    simp only [weight, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [show -(a * (z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)) + b * (z.ofLp ⬝ᵥ (B *ᵥ z.ofLp))) / 2 =
      a * (-(z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)) / 2) + b * (-(z.ofLp ⬝ᵥ (B *ᵥ z.ofLp)) / 2) by ring]
    exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
  have hh := integral_mono hi (hu.add hv) h
  simp only [Pi.add_apply] at hh
  rw [integral_add hu hv, integral_const_mul, integral_const_mul] at hh
  exact hh

omit [DecidableEq ι] in
private lemma quad_nonneg (A : Matrix ι ι ℝ) : 0 ≤ quadInt A :=
  integral_nonneg fun _ => (exp_pos _).le

private lemma det_shift_bound (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hd : (1 + A).det = (1 + B).det) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (1 + A).det ≤ (1 + (a • A + b • B)).det := by
  have hqa := quad_identity hA
  have hqb := quad_identity hB
  rw [← hd] at hqb
  have hn : (1 + A).det ≠ 0 := fun he => by rw [he,mul_zero] at hqa; exact zero_ne_one hqa
  have heq : quadInt B = quadInt A := (sq_eq_sq₀ (quad_nonneg B) (quad_nonneg A)).mp
    (mul_right_cancel₀ hn (hqb.trans hqa.symm))
  have h := quad_bound hA hB ha hb hab
  rw [heq, ← add_mul, hab, one_mul] at h
  have hc := (hA.smul ha).add (hB.smul hb)
  have hqc := quad_identity hc
  have hp : 0 < quadInt (a • A + b • B) ^ 2 := by
    refine lt_of_le_of_ne (sq_nonneg _) ?_
    intro he
    rw [← he, zero_mul] at hqc
    exact zero_ne_one hqc
  apply le_of_mul_le_mul_left _ hp
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (quad_nonneg _) h 2)
    (PosSemidef.one.add hA).det_nonneg).trans_eq (hqa.trans hqc.symm)

private lemma det_mixture (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hd : ∀ r : ℝ, (1 + r • A).det = (1 + r • B).det)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    A.det ≤ (a • A + b • B).det := by
  have lim (M : Matrix ι ι ℝ) :
      Tendsto (fun ε : ℝ => (ε • (1 : Matrix ι ι ℝ) + M).det) (𝓝[>] 0) (𝓝 M.det) := by
    have hc : Continuous (fun ε : ℝ => (ε • (1 : Matrix ι ι ℝ) + M).det) :=
      (continuous_id.smul continuous_const |>.add continuous_const).matrix_det
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine le_of_tendsto_of_tendsto (lim A) (lim (a • A + b • B)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have h := det_shift_bound (hA.smul (inv_pos.mpr hε).le)
    (hB.smul (inv_pos.mpr hε).le) (hd ε⁻¹) ha hb hab
  rw [smul_comm a ε⁻¹ A, smul_comm b ε⁻¹ B, ← smul_add] at h
  have he (M : Matrix ι ι ℝ) :
      (ε • (1 : Matrix ι ι ℝ) + M).det = ε ^ Fintype.card ι * (1 + ε⁻¹ • M).det := by
    rw [← Matrix.det_smul, smul_add, smul_inv_smul₀ hε.ne']
  rw [he, he]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg hε.le _)

/-- Multiply the off-diagonal blocks by the interpolation parameter. -/
@[expose] public def blocks (A : Matrix ι ι ℝ) (side : ι → Bool) (t : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if side i = side j then A i j else t * A i j

private theorem block_order (side : ι → Bool) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : (blocks A side t).PosSemidef) :
    (blocks A side t).det ≤ (blocks A side s).det := by
  rcases hst.eq_or_lt with rfl|hst
  · exact le_rfl
  have hp := hs.trans_lt hst
  let D := diagonal (fun i => if side i then (1:ℝ) else -1)
  have hd : Dᴴ = D := by rw [show D = _ from rfl, diagonal_conjTranspose, star_trivial]
  have hu : D * D = 1 := by
    dsimp [D]
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    cases side i <;> norm_num
  let M := blocks A side t
  have he (r : ℝ) : (1 + r • M).det = (1 + r • (D * M * Dᴴ)).det := by
    have h : 1 + r • (D * M * Dᴴ) = D * (1 + r • M) * D := by
      rw [hd, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hu,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [h, det_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  let a := (t + s) / (2 * t)
  let b := (t - s) / (2 * t)
  have ha : 0 ≤ a := div_nonneg (add_nonneg hp.le hs) (by positivity)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hst.le) (by positivity)
  have hab : a + b = 1 := by dsimp [a,b]; field_simp; ring
  have heq : blocks A side s = a • M + b • (D * M * Dᴴ) := by
    rw [hd]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, D, mul_diagonal, diagonal_mul,
      M, blocks, of_apply, a, b]
    cases side i <;> cases side j <;> norm_num <;> field_simp <;> ring
  rw [heq]
  exact det_mixture ht (ht.mul_mul_conjTranspose_same D) he ha hb hab

omit [Fintype ι] in
public theorem minor_order (side : ι → Bool)
    (h : ∀ t ∈ Icc (0:ℝ) 1, (blocks A side t).PosSemidef) (s : Finset ι) :
    AntitoneOn (fun t => principal (blocks A side t) s) (Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  exact block_order (A := A.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι))
    (fun i : s => side i.val) hx.1 hxy ((h y hy).submatrix (Subtype.val : s → ι))

omit [Fintype ι] in
public theorem minor_diff (A : Matrix ι ι ℝ) (side : ι → Bool) (s : Finset ι) :
    Differentiable ℝ (fun t => principal (blocks A side t) s) := by
  simp only [principal, det_apply', submatrix_apply, blocks, of_apply]
  refine Differentiable.fun_sum fun σ _ => Differentiable.const_mul ?_ _
  refine Differentiable.fun_finsetProd fun i _ => ?_
  split_ifs <;> fun_prop

end ChromatinGCI.Royen
