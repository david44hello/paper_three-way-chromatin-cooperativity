-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Cross-product testing and selection with flat marginal detection -/

namespace ChromatinGCI

public theorem thm6_1_coop_iff_crossProduct_proof (p11 p10 p01 p00 : ℝ) (h11 : 0 ≤ p11) (h10 : 0 ≤ p10)
    (h01 : 0 ≤ p01) (h00 : 0 ≤ p00) (hsum : p11 + p10 + p01 + p00 = 1)
    (hm1 : 0 < p11 + p10) (hm2 : 0 < p11 + p01) :
    1 ≤ p11 / ((p11 + p10) * (p11 + p01)) ↔ p10 * p01 ≤ p11 * p00 := by
  rw [one_le_div (mul_pos hm1 hm2)]
  constructor <;> intro h <;> nlinarith only [h11, h10, h01, h00, h, congrArg (p11 * ·) hsum]

public theorem discussion_selection_example_proof :
    let w : Bool → Bool → ℝ := fun c₁ c₂ => (1 / 4) * (if c₁ = c₂ then 1 / 10 else 9 / 10)
    (∑ c₁, ∑ c₂, w c₁ c₂ = 1 / 2) ∧
      (∀ c₁, (∑ c₂, w c₁ c₂) / (1 / 2) = 1 / 2) ∧ (∀ c₂, (∑ c₁, w c₁ c₂) / (1 / 2) = 1 / 2) ∧
      (w true true / (∑ c₁, ∑ c₂, w c₁ c₂)) /
          (((∑ c₂, w true c₂) / (∑ c₁, ∑ c₂, w c₁ c₂)) *
            ((∑ c₁, w c₁ true) / (∑ c₁, ∑ c₂, w c₁ c₂))) = 1 / 5 ∧
      ((1 / 4 : ℝ) / ((1 / 2) * (1 / 2)) = 1) := by
  norm_num [show (Finset.univ : Finset Bool) = {true, false} by decide, Bool.forall_bool]

end ChromatinGCI
