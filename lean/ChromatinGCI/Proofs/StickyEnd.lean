-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint inclusion under uniform sampling without replacement -/

open Finset

noncomputable section
namespace ChromatinGCI
variable {ι : Type*} [DecidableEq ι]

/-- Uniform inclusion probability for an arbitrary specified subset. When the
sample is too small, the event is empty (in particular for two hits in one draw). -/
public theorem uniform_inclusion (N T : Finset ι) (d : ℕ) (hT : T ⊆ N) (hd : d ≤ N.card) :
    (((N.powersetCard d).filter (T ⊆ ·)).card : ℝ) / (N.powersetCard d).card =
      (d.choose T.card : ℝ) / N.card.choose T.card := by
  rw [card_powersetCard]
  by_cases h : T.card ≤ d
  · rw [card_filter_powersetCard_subset T N d hT h]
    have hden : (0 : ℝ) < (N.card.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hd
    have htden : (0 : ℝ) < (N.card.choose T.card : ℝ) := by
      exact_mod_cast Nat.choose_pos (card_le_card hT)
    rw [div_eq_div_iff hden.ne' htden.ne', mul_comm, mul_comm (d.choose T.card : ℝ)]
    exact_mod_cast (Nat.choose_mul (n := N.card) h).symm
  · have hempty : (N.powersetCard d).filter (T ⊆ ·) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      obtain ⟨hP, hsub⟩ := mem_filter.mp ht
      exact h ((card_le_card hsub).trans_eq (mem_powersetCard.mp hP).2)
    simp [hempty, Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

public theorem sticky_single (N : Finset ι) (d : ℕ) (i : ι) (hi : i ∈ N) (hd : d ≤ N.card) :
    (((N.powersetCard d).filter (i ∈ ·)).card : ℝ) / (N.powersetCard d).card =
      (d : ℝ) / N.card := by
  simpa [singleton_subset_iff] using uniform_inclusion N {i} d (singleton_subset_iff.mpr hi) hd

public theorem sticky_joint (N : Finset ι) (d : ℕ) (i k : ι)
    (hi : i ∈ N) (hk : k ∈ N) (hik : i ≠ k) (hd : d ≤ N.card) :
    (((N.powersetCard d).filter (fun t => i ∈ t ∧ k ∈ t)).card : ℝ) / (N.powersetCard d).card =
      (d : ℝ) * (d - 1 : ℝ) / ((N.card : ℝ) * (N.card - 1 : ℝ)) := by
  have h := uniform_inclusion N {i,k} d (insert_subset_iff.mpr ⟨hi, singleton_subset_iff.mpr hk⟩) hd
  simpa [insert_subset_iff, singleton_subset_iff, hik, Nat.cast_choose_two, div_div_div_cancel_right₀,
    show (2 : ℝ) ≠ 0 by norm_num] using h

private theorem sticky_factor {d D : ℝ} (h : 1 ≤ d) (hd : d < D) :
    d * (d - 1) / (D * (D - 1)) = (1 - 1 / d) / (1 - 1 / D) * (d / D) * (d / D) ∧
    d * (d - 1) / (D * (D - 1)) < d / D * (d / D) := by
  have hd0 : 0 < d := by linarith
  have hD0 : 0 < D := hd0.trans hd
  have hDm : 0 < D - 1 := sub_pos.mpr (lt_of_le_of_lt h hd)
  constructor
  · rw [show 1 - 1 / D = (D - 1) / D by field_simp]
    field_simp
  · field_simp
    linarith

/-- Theorem 4(2). The two probabilities on the right are the actual individual
inclusion probabilities under the same uniform draw. -/
public theorem sticky_suppression (N : Finset ι) (d : ℕ) (i k : ι)
    (hi : i ∈ N) (hk : k ∈ N) (hik : i ≠ k) (hd : 1 ≤ d) (hlt : d < N.card) :
    let p := (((N.powersetCard d).filter (i ∈ ·)).card : ℝ) / (N.powersetCard d).card
    let q := (((N.powersetCard d).filter (k ∈ ·)).card : ℝ) / (N.powersetCard d).card
    let joint := (((N.powersetCard d).filter (fun t => i ∈ t ∧ k ∈ t)).card : ℝ) /
      (N.powersetCard d).card
    joint = (1 - 1 / (d : ℝ)) / (1 - 1 / (N.card : ℝ)) * p * q ∧ joint < p * q := by
  dsimp only
  rw [sticky_joint N d i k hi hk hik hlt.le, sticky_single N d i hi hlt.le,
    sticky_single N d k hk hlt.le]
  exact sticky_factor (by exact_mod_cast hd) (by exact_mod_cast hlt)

public theorem sticky_two (D : ℕ) (hD : 3 ≤ D) :
    (1 - 1 / (2 : ℝ)) / (1 - 1 / (D : ℝ)) = D / (2 * (D - 1 : ℝ)) ∧
    1 / 2 < (D : ℝ) / (2 * (D - 1 : ℝ)) ∧ (D : ℝ) / (2 * (D - 1 : ℝ)) ≤ 3 / 4 := by
  have h : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hp : (0 : ℝ) < D := by linarith
  have hm : 0 < (D : ℝ) - 1 := by linarith
  rw [show 1 - 1 / (D : ℝ) = ((D : ℝ) - 1) / D by field_simp]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> linarith

end ChromatinGCI
