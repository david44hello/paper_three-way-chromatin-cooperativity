-- Copyright (c) 2026 Marek Wrzos. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Modified by Dave Goel (2026): ported to Lean 4 / Mathlib v4.35.0 from https://github.com/Pendzoncymisio/kissing-number-lean (commit 2e403b0d).
module

/-
Source: KissingNumber/Musin.lean, commit 2e403b0d1afe84f41a90cb77d926bc31666a8972.
This port uses explicit imports and local module paths and omits material outside the
upper bound. References to scripts are to the original repository.
-/

public import ChromatinGCI.Proofs.Kissing.Cap
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option maxHeartbeats 400000000
set_option maxRecDepth 1000000

/-! # The quadratic condition on the points in the cap -/

namespace Kissing3D

open Real

/-! ### The cap condition

The inequality that feeds the `h_m` certificates. Musin's is
`2Σcᵢ² − 2S²/(m+1) ≤ 1`, obtained by putting `v* = 2c − (2S/(m+1))·1` into the estimate below;
that needs `v* ≥ 0`, i.e. `(m+1)cᵢ ≥ S`, which bootstraps for `m ≤ 3` but not for `m = 4`.

So the estimate is stated for a general nonnegative weight and used with `vᵢ = cᵢ − 59/100`,
which is nonnegative *by hypothesis*. The resulting condition is weaker but needs no
bootstrapping at all, and it still caps every `h_m`, `m ≤ 4`, below `13`. -/

theorem dot3_sum_right (p : Fin 3 → ℝ) (S : Finset (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → ℝ) :
    dot3 p (fun i => ∑ y ∈ S, f y * y i) = ∑ y ∈ S, f y * dot3 p y := by
  simp only [dot3, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem dot3_sum_both (S : Finset (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → ℝ) :
    dot3 (fun i => ∑ y ∈ S, f y * y i) (fun i => ∑ y ∈ S, f y * y i)
      = ∑ y ∈ S, ∑ y' ∈ S, f y * f y' * dot3 y y' := by
  have h : ∀ i : Fin 3, (∑ y ∈ S, f y * y i) * (∑ y ∈ S, f y * y i)
      = ∑ y ∈ S, ∑ y' ∈ S, f y * f y' * (y i * y' i) := by
    intro i
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
  simp only [dot3, h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring

/-- **The sign-free cap condition.** For unit vectors pairwise at inner product at most `1/2`
and any nonnegative weight `v`,

`2·(Σ vᵧ⟨p,y⟩)² ≤ Σ vᵧ² + (Σ vᵧ)²`.

Cauchy–Schwarz against `p` on the left; on the right the diagonal of the Gram matrix
contributes `Σvᵧ²` and the off-diagonal at most `½((Σv)² − Σv²)`, which is where the
nonnegativity of `v` is used. -/
theorem cap_copositive {S : Finset (Fin 3 → ℝ)} {p : Fin 3 → ℝ} (hp : dot3 p p = 1)
    (hunit : ∀ y ∈ S, dot3 y y = 1)
    (hsep : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → dot3 y y' ≤ 1/2)
    {v : (Fin 3 → ℝ) → ℝ} (hv : ∀ y ∈ S, 0 ≤ v y) :
    2 * (∑ y ∈ S, v y * dot3 p y) ^ 2 ≤ (∑ y ∈ S, v y ^ 2) + (∑ y ∈ S, v y) ^ 2 := by
  classical
  set w : Fin 3 → ℝ := fun i => ∑ y ∈ S, v y * y i with hw
  have hpw : dot3 p w = ∑ y ∈ S, v y * dot3 p y := dot3_sum_right p S v
  have hww : dot3 w w = ∑ y ∈ S, ∑ y' ∈ S, v y * v y' * dot3 y y' := dot3_sum_both S v
  -- split the double sum into diagonal and off-diagonal
  have hsplit : ∑ y ∈ S, ∑ y' ∈ S, v y * v y' * dot3 y y'
      = (∑ y ∈ S, v y ^ 2) + ∑ y ∈ S, ∑ y' ∈ S.erase y, v y * v y' * dot3 y y' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← Finset.add_sum_erase S _ hy, hunit y hy]; ring
  have hoff : ∑ y ∈ S, ∑ y' ∈ S.erase y, v y * v y' * dot3 y y'
      ≤ (1/2) * ∑ y ∈ S, ∑ y' ∈ S.erase y, v y * v y' := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y' hy' => ?_
    have hy'S := Finset.mem_of_mem_erase hy'
    have hne : y ≠ y' := (Finset.ne_of_mem_erase hy').symm
    have := hsep y hy y' hy'S hne
    have hvv : 0 ≤ v y * v y' := mul_nonneg (hv y hy) (hv y' hy'S)
    nlinarith [this, hvv]
  have hcross : ∑ y ∈ S, ∑ y' ∈ S.erase y, v y * v y'
      = (∑ y ∈ S, v y) ^ 2 - ∑ y ∈ S, v y ^ 2 := by
    have : ∀ y ∈ S, ∑ y' ∈ S.erase y, v y * v y' = v y * (∑ y' ∈ S, v y') - v y ^ 2 := by
      intro y hy
      rw [Finset.mul_sum, ← Finset.add_sum_erase S (fun y' => v y * v y') hy]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
  have hcs := cauchy3 p w
  rw [hp, one_mul, hpw, hww, hsplit] at hcs
  rw [hcross] at hoff
  linarith [hcs, hoff]

end Kissing3D
