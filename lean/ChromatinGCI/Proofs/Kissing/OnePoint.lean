-- Copyright (c) 2026 Marek Wrzos. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Modified by Dave Goel (2026): the certificate of https://github.com/Pendzoncymisio/kissing-number-lean (commit 2e403b0d,
-- KissingNumber/Musin.lean) with integer coefficients, and a new proof that the kernel checks as one identity.
module

public import ChromatinGCI.Proofs.Kissing.Majorant
public import ChromatinGCI.Proofs.Kissing.Certificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The case of one point in the cap -/

set_option maxRecDepth 100000

namespace Kissing3D

namespace OnePoint

open Lean.Grind.CommRing

/-- The condition on the points, times `50000000`, as a polynomial. -/
def margin : Expr :=
  poly [(-2825761, 4, 0, 0, 0), (-8132678, 3, 0, 0, 0), (10958439, 2, 0, 0, 0)]

/-- The squares of part 0. -/
def squares0 : List (Nat × Expr) := [
  (200000000,
    poly [(-7980, 2, 0, 0, 0), (-4537, 1, 0, 0, 0), (12592, 0, 0, 0, 0)]),
  (800000000,
    poly [(-4659, 2, 0, 0, 0), (4727, 1, 0, 0, 0)]),
  (200000000,
    poly [(1671, 2, 0, 0, 0)]),
  (84479194285,
    poly [(-1, 1, 0, 0, 0), (1, 0, 0, 0, 0)]),
  (1763811379830,
    poly [(-1, 2, 0, 0, 0), (1, 0, 0, 0, 0)]),
  (386075365770,
    poly [(-1, 2, 0, 0, 0), (1, 1, 0, 0, 0)]),
  (187783044150479,
    poly [(1, 0, 0, 0, 0)]),
  (186632445439945,
    poly [(1, 1, 0, 0, 0)]),
  (188291374127770,
    poly [(1, 2, 0, 0, 0)])]

/-- The squares of part 1. -/
def squares1 : List (Nat × Expr) := [
  (533660000,
    poly [(1, 0, 0, 0, 0)])]

/-- The squares of part 2. -/
def squares2 : List (Nat × Expr) := [
  (564804000,
    poly [(1, 0, 0, 0, 0)])]

/-- The squares of part 3. -/
def squares3 : List (Nat × Expr) := [
  (1032992000,
    poly [(1, 0, 0, 0, 0)])]

/-- The squares of part 4. -/
def squares4 : List (Nat × Expr) := [
  (800000000,
    poly [(-4671, 2, 0, 0, 0), (-4435, 1, 0, 0, 0), (9132, 0, 0, 0, 0)]),
  (200000000,
    poly [(-29415, 2, 0, 0, 0), (29463, 1, 0, 0, 0)]),
  (3200000000,
    poly [(419, 2, 0, 0, 0)]),
  (264000000000,
    poly [(-1, 1, 0, 0, 0), (1, 0, 0, 0, 0)]),
  (142400000000,
    poly [(-1, 2, 0, 0, 0), (1, 0, 0, 0, 0)]),
  (1121000000000,
    poly [(1, 2, 0, 0, 0), (1, 1, 0, 0, 0)]),
  (187454400000000,
    poly [(1, 0, 0, 0, 0)]),
  (190161200000000,
    poly [(1, 1, 0, 0, 0)]),
  (181244336281806,
    poly [(1, 2, 0, 0, 0)])]

/-- The squares of part 5. -/
def squares5 : List (Nat × Expr) := [
  (200000000,
    poly [(-4970, 2, 0, 0, 0), (-4127, 1, 0, 0, 0), (10817, 0, 0, 0, 0)]),
  (800000000,
    poly [(-1519, 2, 0, 0, 0), (3666, 1, 0, 0, 0)]),
  (200000000,
    poly [(4513, 2, 0, 0, 0)]),
  (151800000000,
    poly [(1, 1, 0, 0, 0), (1, 0, 0, 0, 0)]),
  (1098000000000,
    poly [(1, 2, 0, 0, 0), (1, 0, 0, 0, 0)]),
  (514800000000,
    poly [(-1, 2, 0, 0, 0), (1, 1, 0, 0, 0)]),
  (2352452400000000,
    poly [(1, 0, 0, 0, 0)]),
  (2353462800000000,
    poly [(1, 1, 0, 0, 0)]),
  (2353084600000000,
    poly [(1, 2, 0, 0, 0)])]

/-- All parts: squares, times a factor that is not negative. -/
def parts : List (List (Nat × Expr) × Expr) := [
  (squares0, .natCast 1),
  (squares1, margin),
  (squares2, .mul margin (.var 0)),
  (squares3, .mul margin (.sub (.natCast 1) (.var 0))),
  (squares4, .var 0),
  (squares5, .sub (.natCast 1) (.var 0))]

/-- `20000000000000000 (2889/1000 - ∑ musinMaj2 ((41 x + 59) / 100))` as a polynomial. -/
def target : Expr :=
  poly [(179356128127349806, 5, 0, 0, 0), (-269362767613834630, 4, 0, 0, 0),
    (86947497156680460, 3, 0, 0, 0), (-52784131246531660, 2, 0, 0, 0),
    (438869441611430, 1, 0, 0, 0), (57656524134724594, 0, 0, 0, 0)]

/-- The certificate: both sides have the same normal form. -/
theorem identity : target.toPoly_k.beq' (total parts).toPoly_k = true := eagerReduce (Eq.refl true)

theorem one_sub_nonneg {x : ℝ} (h : x ≤ 1) : 0 ≤ ((1 : ℕ) : ℝ) - x := by
  rw [Nat.cast_one]; linarith

theorem target_nonneg {x₁ : ℝ} (g0 : 0 ≤ x₁) (G0 : x₁ ≤ 1)
    (hm : 0 ≤ margin.denote (point x₁ 0 0 0)) :
    0 ≤ target.denote (point x₁ 0 0 0) := by
  rw [denote_eq _ _ _ identity]
  refine total_nonneg _ _ ?_
  simp only [parts, List.forall_mem_cons]
  exact ⟨Nat.cast_nonneg 1, hm, mul_nonneg hm g0, mul_nonneg hm (one_sub_nonneg G0), g0, one_sub_nonneg G0,
    fun _ h => absurd h List.not_mem_nil⟩

end OnePoint

open OnePoint in
/-- `h₁ < 13`: one point in the cap. -/
theorem musin_h_1 {c₁ : ℝ} (ha0 : 59/100 ≤ c₁) (hb0 : c₁ ≤ 1)
    (hq : 2 * ((c₁ - 59/100) * c₁) ^ 2 ≤ ((c₁ - 59/100) ^ 2) + ((c₁ - 59/100)) ^ 2) :
    musinF 1 + musinF (-c₁) < 13 := by
  obtain ⟨x₁, rfl⟩ : ∃ x : ℝ, c₁ = (41 * x + 59) / 100 := ⟨(100 * c₁ - 59) / 41, by ring⟩
  have hm : 0 ≤ margin.denote (point x₁ 0 0 0) := by
    simp only [margin, poly_cons, poly_nil]
    push_cast
    nlinarith [hq]
  have h := target_nonneg (by linarith : 0 ≤ x₁) (by linarith : x₁ ≤ 1) hm
  have ht : target.denote (point x₁ 0 0 0) =
      20000000000000000 * (2889 / 1000 - musinMaj2 ((41 * x₁ + 59) / 100)) := by
    simp only [target, poly_cons, poly_nil, musinMaj2]
    push_cast
    ring
  rw [ht] at h
  have hnn := nonneg_of_mul_nonneg_right h (by norm_num : (0 : ℝ) < 20000000000000000)
  have m0 := musinF_le_maj2 ha0 hb0
  have h1 : musinF 1 = 1011/100 := by rw [musinF]; norm_num
  linarith

end Kissing3D
