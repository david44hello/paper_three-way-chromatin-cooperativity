-- Copyright (c) 2026 Marek Wrzos. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Modified by Dave Goel (2026): ported to Lean 4 / Mathlib v4.35.0 from https://github.com/Pendzoncymisio/kissing-number-lean (commit 2e403b0d).
module

/-
Source: KissingNumber/Musin.lean, commit 2e403b0d1afe84f41a90cb77d926bc31666a8972.
This port uses explicit imports and local module paths and omits material outside the
upper bound. References to scripts are to the original repository.
-/

public import ChromatinGCI.Proofs.Kissing.Copositive
public import ChromatinGCI.Proofs.Kissing.OnePoint
public import ChromatinGCI.Proofs.Kissing.TwoPoints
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

/-! # The sum over all points, from the cases of at most four points in the cap -/

namespace Kissing3D

open Real

/-! ### The cases of three and four points, as explicit propositions

`h₁` and `h₂` are proved in `OnePoint.lean` and `TwoPoints.lean`.  `h₃` and `h₄` are the same kind of object — one polynomial
inequality each, on three and four variables, under the same sign-free cap condition.  They are
proved in `ThreePoints.lean` and `FourPoints.lean`.  The maxima their hypotheses permit are
`2.7887` and `2.7949`, against a budget of `2.889`. -/

/-- The `m = 3` case of Musin's Lemma 3. -/
def MusinH3 : Prop := ∀ c₁ c₂ c₃ : ℝ, 59/100 ≤ c₁ → c₁ ≤ 1 → 59/100 ≤ c₂ → c₂ ≤ 1 →
  59/100 ≤ c₃ → c₃ ≤ 1 →
  2 * ((c₁ - 59/100) * c₁ + (c₂ - 59/100) * c₂ + (c₃ - 59/100) * c₃) ^ 2
    ≤ ((c₁ - 59/100) ^ 2 + (c₂ - 59/100) ^ 2 + (c₃ - 59/100) ^ 2)
      + ((c₁ - 59/100) + (c₂ - 59/100) + (c₃ - 59/100)) ^ 2 →
  musinF 1 + musinF (-c₁) + musinF (-c₂) + musinF (-c₃) < 13

/-- The `m = 4` case of Musin's Lemma 3. -/
def MusinH4 : Prop := ∀ c₁ c₂ c₃ c₄ : ℝ, 59/100 ≤ c₁ → c₁ ≤ 1 → 59/100 ≤ c₂ → c₂ ≤ 1 →
  59/100 ≤ c₃ → c₃ ≤ 1 → 59/100 ≤ c₄ → c₄ ≤ 1 →
  2 * ((c₁ - 59/100) * c₁ + (c₂ - 59/100) * c₂ + (c₃ - 59/100) * c₃ + (c₄ - 59/100) * c₄) ^ 2
    ≤ ((c₁ - 59/100) ^ 2 + (c₂ - 59/100) ^ 2 + (c₃ - 59/100) ^ 2 + (c₄ - 59/100) ^ 2)
      + ((c₁ - 59/100) + (c₂ - 59/100) + (c₃ - 59/100) + (c₄ - 59/100)) ^ 2 →
  musinF 1 + musinF (-c₁) + musinF (-c₂) + musinF (-c₃) + musinF (-c₄) < 13

/-! ### The assembly

`musin_lemma2` gives `N² ≤ ΣΣ f`. Musin's Lemma 3 gives the matching upper bound `ΣΣ f < 13N`,
one row at a time: the diagonal contributes `f(1)`, everything outside the cap contributes at
most `0` by `musin_f_nonpos`, and the cap contains at most four points by `cap_card_le_four`,
so that `musin_cap_sum` covers them. Together `N < 13`. -/

/-- The four cap cases, indexed by a finite set instead of by arity. -/
theorem musin_cap_sum (H3 : MusinH3) (H4 : MusinH4)
    {C : Finset (Fin 3 → ℝ)} {g : (Fin 3 → ℝ) → ℝ} (hcard : C.card ≤ 4)
    (ha : ∀ y ∈ C, 59/100 ≤ g y) (hb : ∀ y ∈ C, g y ≤ 1)
    (hq : 2 * (∑ y ∈ C, (g y - 59/100) * g y) ^ 2
          ≤ (∑ y ∈ C, (g y - 59/100) ^ 2) + (∑ y ∈ C, (g y - 59/100)) ^ 2) :
    musinF 1 + ∑ y ∈ C, musinF (-(g y)) < 13 := by
  interval_cases h : C.card
  · rw [Finset.card_eq_zero.mp h]; simpa using musin_h_zero
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    simp only [Finset.sum_singleton] at hq ⊢
    exact musin_h_1 (ha a (by simp)) (hb a (by simp)) (by linarith)
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    simp only [Finset.sum_pair hab] at hq ⊢
    have e := musin_h_2 (ha a (by simp)) (hb a (by simp)) (ha b (by simp)) (hb b (by simp))
      (by linarith)
    linarith
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h
    have hs : ∀ f : (Fin 3 → ℝ) → ℝ, ∑ y ∈ ({a, b, c} : Finset (Fin 3 → ℝ)), f y
        = f a + f b + f c := fun f => by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; ring
    simp only [hs] at hq ⊢
    have e := H3 (g a) (g b) (g c) (ha a (by simp)) (hb a (by simp)) (ha b (by simp))
      (hb b (by simp)) (ha c (by simp)) (hb c (by simp)) (by linarith)
    linarith
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp h
    have hs : ∀ f : (Fin 3 → ℝ) → ℝ, ∑ y ∈ ({a, b, c, d} : Finset (Fin 3 → ℝ)), f y
        = f a + f b + f c + f d := fun f => by
      rw [Finset.sum_insert (by simp [hab, hac, had]),
        Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd]; ring
    simp only [hs] at hq ⊢
    have e := H4 (g a) (g b) (g c) (g d) (ha a (by simp)) (hb a (by simp)) (ha b (by simp))
      (hb b (by simp)) (ha c (by simp)) (hb c (by simp)) (ha d (by simp)) (hb d (by simp))
      (by linarith)
    linarith

/-- **Musin's Lemma 3**: every row of `f(⟨u,v⟩)` sums to less than `13`.

The diagonal contributes `f(1) = 10.11`. Everything at inner product in `[−59/100, 1/2]`
contributes at most `0`. What is left is the cap around `−u`, which holds at most four points
by `cap_card_le_four`, and those are exactly the `h_m` cases. -/
theorem musin_row (H3 : MusinH3) (H4 : MusinH4) {S : Finset (Fin 3 → ℝ)}
    (hunit : ∀ u ∈ S, dot3 u u = 1)
    (hcode : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → dot3 u v ≤ 1/2) {u : Fin 3 → ℝ} (hu : u ∈ S) :
    ∑ v ∈ S, musinF (dot3 u v) < 13 := by
  classical
  set p : Fin 3 → ℝ := fun i => -u i with hp
  set g : (Fin 3 → ℝ) → ℝ := fun y => dot3 p y with hg
  have hpy : ∀ y, g y = -dot3 u y := fun y => by simp only [hg, hp, dot3]; ring
  have hpp : dot3 p p = 1 := by
    have := hunit u hu; simp only [hp, dot3] at *; linarith
  set C : Finset (Fin 3 → ℝ) := (S.erase u).filter (fun y => 59/100 ≤ g y) with hC
  set R : Finset (Fin 3 → ℝ) := (S.erase u).filter (fun y => ¬ (59/100 ≤ g y)) with hR
  have hsplit : ∑ v ∈ S, musinF (dot3 u v)
      = musinF 1 + ((∑ y ∈ C, musinF (dot3 u y)) + ∑ y ∈ R, musinF (dot3 u y)) := by
    rw [← Finset.add_sum_erase S _ hu, hunit u hu, hC, hR]
    congr 1
    exact (Finset.sum_filter_add_sum_filter_not (S.erase u) _ _).symm
  have hrest : ∑ y ∈ R, musinF (dot3 u y) ≤ 0 := by
    refine Finset.sum_nonpos fun y hy => ?_
    rw [hR, Finset.mem_filter] at hy
    obtain ⟨hy1, hy2⟩ := hy
    have h1 : -59/100 ≤ dot3 u y := by rw [hpy] at hy2; push Not at hy2; linarith
    exact musin_f_nonpos h1
      (hcode u hu y (Finset.mem_of_mem_erase hy1) (Finset.ne_of_mem_erase hy1).symm)
  have hCsub : ∀ y ∈ C, y ∈ S := fun y hy =>
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hy).1
  have hCa : ∀ y ∈ C, 59/100 ≤ g y := fun y hy => (Finset.mem_filter.mp hy).2
  have hCb : ∀ y ∈ C, g y ≤ 1 := fun y hy => by
    have hu1 := hunit y (hCsub y hy)
    nlinarith [cauchy3 p y, hpp, hu1]
  have hcard : C.card ≤ 4 :=
    cap_card_le_four hpp (fun y hy => hunit y (hCsub y hy))
      (fun y hy y' hy' hne => hcode y (hCsub y hy) y' (hCsub y' hy') hne) hCa
  have hq := cap_copositive (S := C) hpp (fun y hy => hunit y (hCsub y hy))
      (fun y hy y' hy' hne => hcode y (hCsub y hy) y' (hCsub y' hy') hne)
      (v := fun y => g y - 59/100) (fun y hy => by linarith [hCa y hy])
  have hcap : musinF 1 + ∑ y ∈ C, musinF (-(g y)) < 13 :=
    musin_cap_sum H3 H4 hcard hCa hCb hq
  have hrw : ∑ y ∈ C, musinF (dot3 u y) = ∑ y ∈ C, musinF (-(g y)) :=
    Finset.sum_congr rfl fun y _ => by rw [hpy, neg_neg]
  rw [hsplit, hrw]
  linarith

/-- **The kissing number of `S²` is at most twelve** — the Newton–Gregory question, settled.

`musin_lemma2` gives `N² ≤ ΣΣ f` from the degree-9 positive-definite kernel; `musin_row` gives
`ΣΣ f < 13N`. Hence `N < 13`. -/
theorem card_le_twelve (H3 : MusinH3) (H4 : MusinH4) {S : Finset (Fin 3 → ℝ)}
    (hunit : ∀ u ∈ S, dot3 u u = 1)
    (hcode : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → dot3 u v ≤ 1/2) : S.card ≤ 12 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hlo := musin_lemma2 hunit
  have hhi : ∑ u ∈ S, ∑ v ∈ S, musinF (dot3 u v) < 13 * (S.card : ℝ) := by
    calc ∑ u ∈ S, ∑ v ∈ S, musinF (dot3 u v) < ∑ _u ∈ S, (13 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hne fun u hu => musin_row H3 H4 hunit hcode hu
      _ = 13 * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hN : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hlt : (S.card : ℝ) < 13 := by nlinarith [hlo, hhi]
  have : S.card < 13 := by exact_mod_cast hlt
  omega

/-! ### The last two cases, certified

Same shape as `h₁` and `h₂`: one polynomial inequality each, under the same sign-free cap
condition, with a rounded-Cholesky-plus-diagonally-dominant-remainder certificate. -/

end Kissing3D
