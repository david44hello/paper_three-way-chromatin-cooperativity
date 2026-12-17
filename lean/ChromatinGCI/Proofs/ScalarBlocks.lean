-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Polymer
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Theorem 2(3): rotational invariance forces scalar covariance blocks

Only two orthogonal maps are needed: the reflection flipping coordinate `a` (it negates
`(𝐫_i)_a (𝐫_j)_b` for `a ≠ b`, so that integral vanishes) and the swap of coordinates `a` and
`0` (it equates the diagonal integrals). Neither step needs integrability, since
`∫ (-f) = -∫ f` holds for the Bochner integral unconditionally.
-/

open MeasureTheory ProbabilityTheory

noncomputable section
namespace ChromatinGCI

/-- Sign flip of coordinate `a` as a linear isometry of `ℝ^d`. -/
def flipCoord {d : ℕ} (a : Fin d) : Space d ≃ₗᵢ[ℝ] Space d :=
  LinearIsometryEquiv.piLpCongrRight 2 fun k =>
    if k = a then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem flipCoord_apply {d : ℕ} (a : Fin d) (v : Space d) (k : Fin d) :
    flipCoord a v k = if k = a then -v k else v k := by
  simp only [flipCoord, LinearIsometryEquiv.piLpCongrRight_apply, PiLp.toLp_apply]
  split_ifs <;> simp

/-- Swap of coordinates `a` and `b` as a linear isometry of `ℝ^d`. -/
def swapCoord {d : ℕ} (a b : Fin d) : Space d ≃ₗᵢ[ℝ] Space d :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap a b)

theorem swapCoord_apply {d : ℕ} (a b : Fin d) (v : Space d) (k : Fin d) :
    swapCoord a b v k = v (Equiv.swap a b k) := by
  simp [swapCoord, Equiv.piCongrLeft'_apply, Equiv.symm_swap]

/-- Integrals of continuous functions are invariant under the joint action of an isometry. -/
theorem integral_comp_isometry {N d : ℕ} (μ : Measure (Config N d))
    (hinv : ∀ A : Space d ≃ₗᵢ[ℝ] Space d, μ.map (fun r i => A (r i)) = μ)
    (A : Space d ≃ₗᵢ[ℝ] Space d) (f : Config N d → ℝ) (hf : Continuous f) :
    ∫ r, f r ∂μ = ∫ r, f (fun i => A (r i)) ∂μ := by
  have hm : Measurable (fun (r : Config N d) i => A (r i)) :=
    (continuous_pi fun i => A.continuous.comp (continuous_apply i)).measurable
  conv_lhs => rw [← hinv A]
  exact integral_map hm.aemeasurable hf.aestronglyMeasurable

/-- Coordinate products are continuous. -/
theorem continuous_coord_mul {N d : ℕ} (i j : Fin N) (a b : Fin d) :
    Continuous fun r : Config N d => (r i) a * (r j) b := by
  fun_prop

/-- **Theorem 2(3), scalar blocks.** -/
public theorem thm2_3_scalar_blocks_proof {N d : ℕ} (μ : Measure (Config N d)) [IsGaussian μ]
    (hinv : ∀ A : Space d ≃ₗᵢ[ℝ] Space d, μ.map (fun r i => A (r i)) = μ) (i j : Fin N) :
    ∃ c : ℝ, ∀ a b : Fin d, ∫ r, (r i) a * (r j) b ∂μ = if a = b then c else 0 := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact ⟨0, fun a => a.elim0⟩
  set a0 : Fin d := ⟨0, hd⟩
  refine ⟨∫ r, (r i) a0 * (r j) a0 ∂μ, fun a b => ?_⟩
  split_ifs with hab
  · subst hab
    have h := integral_comp_isometry μ hinv (swapCoord a a0) (fun r => (r i) a0 * (r j) a0)
      (continuous_coord_mul i j a0 a0)
    simp only [swapCoord_apply, Equiv.swap_apply_right] at h
    exact h.symm
  · have h := integral_comp_isometry μ hinv (flipCoord a) (fun r => (r i) a * (r j) b)
      (continuous_coord_mul i j a b)
    have hba : b ≠ a := Ne.symm hab
    simp only [flipCoord_apply, if_true, hba, if_false, neg_mul, integral_neg] at h
    linarith

end ChromatinGCI
