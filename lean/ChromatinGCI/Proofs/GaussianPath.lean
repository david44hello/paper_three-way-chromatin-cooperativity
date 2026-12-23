-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Proofs.Laplace
public import ChromatinGCI.Proofs.Minors
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A Gaussian path with fixed diagonal blocks

On two independent copies of the original law keep the first block of
linear forms fixed and rotate the second block between the two copies.
This realizes the interpolated covariance even for singular laws. -/

noncomputable section
namespace ChromatinGCI.Royen

open MeasureTheory ProbabilityTheory Matrix Real Set

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] [Fintype ι]

private def gram (μ : Measure E) (L : ι → StrongDual ℝ E) : Matrix ι ι ℝ :=
  Matrix.of fun i j => covarianceBilinDual μ (L i) (L j)

omit [CompleteSpace E] [SecondCountableTopology E] in
private lemma gram_form (μ : Measure E) (L : ι → StrongDual ℝ E) (w : ι → ℝ) :
    covarianceBilinDual μ (∑ i, w i • L i) (∑ i, w i • L i) =
      w ⬝ᵥ (gram μ L *ᵥ w) := by
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    gram, dotProduct, mulVec, of_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm, covarianceBilinDual_comm]

omit [CompleteSpace E] [SecondCountableTopology E] in
private lemma gram_psd (μ : Measure E) (L : ι → StrongDual ℝ E) :
    (gram μ L).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · rw [isHermitian_iff_isSymm]
    ext i j
    exact covarianceBilinDual_comm _ _
  · intro w
    rw [star_trivial, ← gram_form]
    exact covarianceBilinDual_self_nonneg _

variable {μ : Measure E} [IsGaussian μ] (hc : (∫ x, x ∂μ) = 0)
include hc in
private lemma gram_char (L : ι → StrongDual ℝ E) :
    GaussianChar μ (fun x i => L i x) (gram μ L) := by
  intro w
  have h := IsGaussian.charFunDual_eq' (μ := μ) (∑ i, w i • L i)
  have hz : (∫ x, id x ∂μ) = 0 := hc
  rw [hz, map_zero, Complex.ofReal_zero, zero_mul, zero_sub, gram_form, charFunDual_apply] at h
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul] at h
  simp only [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_div]
  exact h

include hc in
private lemma paired_char (L H : ι → StrongDual ℝ E) :
    GaussianChar (μ.prod μ) (fun p i => L i p.1 + H i p.2) (gram μ L + gram μ H) := by
  intro w
  let f := fun (M : ι → StrongDual ℝ E) (x : E) =>
    Complex.exp (↑(w ⬝ᵥ (fun i => M i x)) * Complex.I)
  have he (p : E × E) :
      Complex.exp (↑(w ⬝ᵥ (fun i => L i p.1 + H i p.2)) * Complex.I) = f L p.1 * f H p.2 := by
    rw [show (fun i => L i p.1 + H i p.2) = (fun i => L i p.1) + (fun i => H i p.2) from rfl,
      dotProduct_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  simp_rw [he]
  rw [integral_prod_mul]
  dsimp only [f]
  rw [gram_char hc L w, gram_char hc H w, add_mulVec, dotProduct_add, ← Complex.ofReal_mul,
    ← Real.exp_add]
  congr 2
  ring

private def left (t : ℝ) (c : Bool) : ℝ := if c then t else 1
private def right (t : ℝ) (c : Bool) : ℝ := if c then √(1 - t^2) else 0

private lemma rotate (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (a b : Bool) :
    left t a * left t b + right t a * right t b = if a = b then 1 else t := by
  have hn := sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2 (n := 2))
  cases a <;> cases b <;> simp [left, right, Real.mul_self_sqrt hn]
  ring

omit [CompleteSpace E] [SecondCountableTopology E] [Fintype ι] in
private lemma gram_path (μ : Measure E) (L : ι → StrongDual ℝ E) (side : ι → Bool)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    gram μ (fun i => left t (side i) • L i) + gram μ (fun i => right t (side i) • L i) =
      blocks (gram μ L) side t := by
  ext i j
  simp only [gram, Matrix.add_apply, of_apply, map_smul, _root_.smul_apply, smul_eq_mul, blocks]
  have h := rotate t ht (side i) (side j)
  rw [mul_comm (left t (side i)), mul_comm (right t (side i))] at h
  rw [← mul_assoc, ← mul_assoc, ← add_mul, h]
  split <;> simp

include hc in
/-- Rotate a family of linear forms from independent to joint evaluation. -/
public theorem compare_blocks [DecidableEq ι] (L : ι → StrongDual ℝ E) (side : ι → Bool) :
    (μ.prod μ).real {p | ∀ i, 1/2 ≤ exp (-((L i (if side i then p.2 else p.1))^2) / 2)} ≤
    (μ.prod μ).real {p | ∀ i, 1/2 ≤ exp (-((L i p.1)^2) / 2)} := by
  let Y := fun (t : ℝ) (p : E × E) (i : ι) =>
    left t (side i) * L i p.1 + right t (side i) * L i p.2
  let u := fun t p i => exp (-((Y t p i)^2) / 2)
  let A := blocks (gram μ L) side
  have hm (t : ℝ) (i : ι) : Measurable (fun p => Y t p i) := by
    dsimp only [Y]
    fun_prop
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (A t).PosSemidef := by
    unfold A
    rw [← gram_path μ L side t ht]
    exact (gram_psd _ _).add (gram_psd _ _)
  have hchar (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : GaussianChar (μ.prod μ) (Y t) (A t) := by
    unfold A
    rw [← gram_path μ L side t ht]
    exact paired_char hc (fun i => left t (side i) • L i) (fun i => right t (side i) • L i)
  have h := orthant_interpolation (μ.prod μ) u A
    (fun t _ i => (((hm t i).pow_const 2).neg.div_const 2).exp)
    (fun t _ p i => ⟨(exp_pos _).le, exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))⟩)
    (fun t ht => gaussian_moments (hm t) (hchar t ht) (hp t ht))
    (minor_diff _ _) (minor_order side hp)
  have h0 (p : E × E) (i) : Y 0 p i = L i (if side i then p.2 else p.1) := by
    cases h : side i <;> simp [Y, left, right, h]
  have h1 (p : E × E) (i) : Y 1 p i = L i p.1 := by
    cases h : side i <;> simp [Y, left, right, h]
  simpa only [u, h0, h1] using h

end ChromatinGCI.Royen
