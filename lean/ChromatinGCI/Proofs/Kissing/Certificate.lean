-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity

/-!
# Polynomial certificates that the kernel checks

A polynomial inequality `0 ≤ T` is certified by an identity `T = ∑ (∑ c L²) E` with natural numbers
`c`, polynomials `L`, and factors `E` that are not negative. All polynomials have integer
coefficients. The two sides are brought to a normal form with the functions `Expr.toPoly_k` of Lean's
core library, which are written for fast evaluation in the kernel.
-/

@[expose] public section

namespace Kissing3D

open Lean.Grind.CommRing

/-- A polynomial: the entry `(c, i, j, k, l)` stands for `c x₁^i x₂^j x₃^k x₄^l`. -/
def poly : List (Int × Nat × Nat × Nat × Nat) → Expr
  | [] => .natCast 0
  | (c, i, j, k, l) :: t =>
    .add (.mul (.mul (.mul (.mul (.intCast c) (.pow (.var 0) i)) (.pow (.var 1) j))
      (.pow (.var 2) k)) (.pow (.var 3) l)) (poly t)

/-- `∑ c L²` for a list of pairs `(c, L)`. -/
def sumSquares : List (Nat × Expr) → Expr
  | [] => .natCast 0
  | (c, l) :: t => .add (.mul (.natCast c) (.pow l 2)) (sumSquares t)

/-- `∑ S E` for a list of pairs of a list of squares with the sum `S` and a factor `E`. -/
def total : List (List (Nat × Expr) × Expr) → Expr
  | [] => .natCast 0
  | (s, e) :: t => .add (.mul (sumSquares s) e) (total t)

/-- The values of the four variables. -/
def point (x₁ x₂ x₃ x₄ : ℝ) : Context ℝ :=
  .branch 2 (.branch 1 (.leaf x₁) (.leaf x₂)) (.branch 3 (.leaf x₃) (.leaf x₄))

theorem poly_nil (p : Context ℝ) : (poly []).denote p = 0 := Nat.cast_zero

theorem poly_cons (x₁ x₂ x₃ x₄ : ℝ) (c : Int) (i j k l : Nat)
    (t : List (Int × Nat × Nat × Nat × Nat)) :
    (poly ((c, i, j, k, l) :: t)).denote (point x₁ x₂ x₃ x₄) =
      (c : ℝ) * x₁ ^ i * x₂ ^ j * x₃ ^ k * x₄ ^ l + (poly t).denote (point x₁ x₂ x₃ x₄) := rfl

theorem sumSquares_nonneg (p : Context ℝ) (s : List (Nat × Expr)) :
    0 ≤ (sumSquares s).denote p := by
  induction s with
  | nil => exact Nat.cast_nonneg 0
  | cons a t ih =>
    obtain ⟨c, l⟩ := a
    change (0 : ℝ) ≤ (c : ℝ) * (l.denote p) ^ 2 + (sumSquares t).denote p
    positivity

theorem total_nonneg (p : Context ℝ) (L : List (List (Nat × Expr) × Expr))
    (h : ∀ a ∈ L, 0 ≤ a.2.denote p) : 0 ≤ (total L).denote p := by
  induction L with
  | nil => exact Nat.cast_nonneg 0
  | cons a t ih =>
    obtain ⟨s, e⟩ := a
    change (0 : ℝ) ≤ (sumSquares s).denote p * e.denote p + (total t).denote p
    have h1 := sumSquares_nonneg p s
    have h2 : 0 ≤ e.denote p := h (s, e) List.mem_cons_self
    have h3 := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    positivity

/-- Equal normal forms give equal values. -/
theorem denote_eq (p : Context ℝ) (a b : Expr) (h : a.toPoly_k.beq' b.toPoly_k = true) :
    a.denote p = b.denote p := by
  rw [Expr.toPoly_k_eq_toPoly, Expr.toPoly_k_eq_toPoly, Poly.beq'_eq] at h
  exact Expr.eq_of_toPoly_eq p a b (by rw [h]; exact beq_self_eq_true _)

end Kissing3D
