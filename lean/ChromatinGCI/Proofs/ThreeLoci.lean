-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Polymer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Three-point distance matrices and the triangle inequalities -/

open Matrix

noncomputable section
namespace ChromatinGCI
namespace ThreeLoci

private lemma form_iff (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∀ x y : ℝ, 0 ≤ b^2 * x^2 + c^2 * y^2 + (b^2 + c^2 - a^2) * x * y) ↔
      a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b := by
  constructor
  · intro h
    have h1 : 0 ≤ (b + c)^2 - a^2 := by
      apply nonneg_of_mul_nonneg_left _ (mul_pos hb hc)
      nlinarith only [h c b]
    have h2 : 0 ≤ a^2 - (b - c)^2 := by
      apply nonneg_of_mul_nonneg_left _ (mul_pos hb hc)
      nlinarith only [h c (-b)]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨hab, hbc, hca⟩ x y
    rcases le_total 0 (x*y) with hxy | hxy
    · have h : 0 ≤ (b + c)^2 - a^2 := by nlinarith
      nlinarith only [sq_nonneg (b*x - c*y), mul_nonneg h hxy]
    · have h : (b - c)^2 - a^2 ≤ 0 := by
        nlinarith [mul_nonneg (show 0 ≤ a - (b - c) by linarith)
          (show 0 ≤ a + (b - c) by linarith)]
      nlinarith only [sq_nonneg (b*x + c*y), mul_nonneg_of_nonpos_of_nonpos h hxy]

private lemma center_form (D : Matrix (Fin 3) (Fin 3) ℝ) (a b c : ℝ)
    (hD : D = !![0, a^2, b^2; a^2, 0, c^2; b^2, c^2, 0]) :
    (doubleCenter D).PosSemidef ↔
      ∀ x y : ℝ, 0 ≤ b^2 * x^2 + c^2 * y^2 + (b^2 + c^2 - a^2) * x * y := by
  have hsym : Dᵀ = D := by
    rw [hD]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hH : (centering 3)ᵀ = centering 3 := by
    simp [centering]
    rfl
  have hg : (doubleCenter D).IsHermitian := by
    rw [isHermitian_iff_isSymm]
    change (doubleCenter D)ᵀ = _
    rw [doubleCenter, transpose_smul, transpose_mul, transpose_mul, hsym, hH, Matrix.mul_assoc]
  have hform (z : Fin 3 → ℝ) :
      let w := centering 3 *ᵥ z
      star z ⬝ᵥ (doubleCenter D *ᵥ z) =
        b^2 * w 0 ^ 2 + c^2 * w 1 ^ 2 + (b^2 + c^2 - a^2) * w 0 * w 1 := by
    dsimp only
    let w := centering 3 *ᵥ z
    have hw : w 2 = -(w 0 + w 1) := by
      simp [w, centering, Matrix.sub_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      <;> ring
    have hv : z ᵥ* centering 3 = w := by
      exact (congrArg (fun M => z ᵥ* M) hH.symm).trans (vecMul_transpose _ _)
    rw [star_trivial, doubleCenter, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_smul, dotProduct_mulVec, hv, smul_eq_mul]
    change -(1/2:ℝ) * (w ⬝ᵥ (D *ᵥ w)) =
      b^2 * w 0 ^ 2 + c^2 * w 1 ^ 2 + (b^2 + c^2 - a^2) * w 0 * w 1
    rw [hD]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hw]
    <;> ring
  rw [posSemidef_iff_dotProduct_mulVec, and_iff_right hg]
  constructor
  · intro h x y
    let z := ![x, y, -(x+y)]
    have hz : centering 3 *ᵥ z = z := by
      rw [centering, Matrix.sub_mulVec, one_mulVec]
      ext i
      change z i - (∑ j : Fin 3, ((1 : ℝ) / ↑(3 : ℕ)) * z j) = z i
      rw [← Finset.mul_sum]
      have hz0 : ∑ j, z j = 0 := by simp [z, Fin.sum_univ_succ]
      rw [hz0, mul_zero, sub_zero]
    have h' := h z
    rw [hform, hz] at h'
    exact h'
  · intro h z
    rw [hform]
    apply h

end ThreeLoci

public theorem thm3_1_three_loci_proof (q : Fin 3 → Fin 3 → ℝ) (hq : ∀ i j, i ≠ j → 0 < q i j)
    (hsymm : ∀ i j, q i j = q j i) :
    (doubleCenter (quantileDist q)).PosSemidef ↔
      ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
        (Real.sqrt (q i k))⁻¹ ≤ (Real.sqrt (q i j))⁻¹ + (Real.sqrt (q j k))⁻¹ := by
  let a := (Real.sqrt (q 0 1))⁻¹
  let b := (Real.sqrt (q 0 2))⁻¹
  let c := (Real.sqrt (q 1 2))⁻¹
  have h01 := hq 0 1 (by decide)
  have h02 := hq 0 2 (by decide)
  have h12 := hq 1 2 (by decide)
  have hD : quantileDist q = !![0, a^2, b^2; a^2, 0, c^2; b^2, c^2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [quantileDist, a, b, c, inv_pow, Real.sq_sqrt h01.le, Real.sq_sqrt h02.le,
        Real.sq_sqrt h12.le, hsymm 1 0, hsymm 2 0, hsymm 2 1]
  rw [ThreeLoci.center_form _ a b c hD, ThreeLoci.form_iff a b c
      (inv_pos.mpr (Real.sqrt_pos.mpr h01)) (inv_pos.mpr (Real.sqrt_pos.mpr h02))
      (inv_pos.mpr (Real.sqrt_pos.mpr h12))]
  have h10 := hsymm 1 0
  have h20 := hsymm 2 0
  have h21 := hsymm 2 1
  dsimp only [a, b, c]
  constructor
  · rintro ⟨ha,hb,hc⟩ i j k hij hjk hik
    have e : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
    rcases e i with rfl | rfl | rfl <;> rcases e j with rfl | rfl | rfl <;>
      rcases e k with rfl | rfl | rfl <;> try contradiction
    all_goals
      simp [h10, h20, h21]
      linarith only [ha, hb, hc]
  · intro h
    have hv (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) := h i j k hij hjk hik
    refine ⟨?_, ?_, ?_⟩
    · simpa only [h21] using hv 0 2 1 (by decide) (by decide) (by decide)
    · exact hv 0 1 2 (by decide) (by decide) (by decide)
    · simpa only [h10] using hv 1 0 2 (by decide) (by decide) (by decide)

end ChromatinGCI
