-- Copyright (c) 2026 Marek Wrzos. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Modified by Dave Goel (2026): ported to Lean 4 / Mathlib v4.35.0 from https://github.com/Pendzoncymisio/kissing-number-lean (commit 2e403b0d).
module

/-
Source: KissingNumber/Musin.lean, commit 2e403b0d1afe84f41a90cb77d926bc31666a8972.
This port uses explicit imports and local module paths and omits material outside the
upper bound. References to scripts are to the original repository.
-/

public import ChromatinGCI.Proofs.Kissing.Basic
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

/-!
# At most four contacts in the cap

Musin's `13 → 12` scheme splits the thirteen putative contacts of a unit sphere into those
lying in a cap of angular radius `θ₀ = arccos(59/100) ≈ 53.84°` around a chosen axis `p`, and
those outside it. The outside points are handled by `musin_f_nonpos` and `musinF_le_antipode`;
the inside points by the bounds `h_m < 13` for `m ≤ 4` points, collected in `musin_cap_sum`. For that split to
close, the number of points **inside** the cap must be at most four.

Musin proves this — his Lemma 2 — by spherical trigonometry. The proof here is the same
computation organised as **direction counting**.

## The argument

Project the cap points `y₁, …, y_m` onto `p^⊥`, a **two**-dimensional space. Write
`cⱼ = ⟨p, yⱼ⟩ ≥ 59/100` and `zⱼ = yⱼ − cⱼ p`, so `‖zⱼ‖² = 1 − cⱼ²`. The separation
`⟨yᵢ, yⱼ⟩ ≤ 1/2` becomes, after projecting and normalising,

`cos ∠(zᵢ, zⱼ) = (⟨yᵢ,yⱼ⟩ − cᵢcⱼ) / √((1−cᵢ²)(1−cⱼ²)) ≤ (1/2 − cᵢcⱼ) / √((1−cᵢ²)(1−cⱼ²))`,

and the right-hand side is **increasing in each of `cᵢ`, `cⱼ`** on `[59/100, 1]`: its
`cᵢ`-derivative has numerator `cⱼ − cᵢ/2 ≥ 59/100 − 1/2 > 0`. So it is largest at the corner
`cᵢ = cⱼ = 59/100`, where it equals

`(1/2 − (59/100)²) / (1 − (59/100)²) = 1519/6519 = 0.23301…`.

That is `cos 76.52°`, and `76.52° > 72° = 2π/5`. Five directions in a plane pairwise more than
`2π/5` apart would need more than a full turn. Hence `m ≤ 4`.

The `2π/5` threshold is why `Real.cos_pi_div_five` appears: the comparison
`1519/6519 < cos(2π/5) = (√5 − 1)/4` is what makes the count work, and it is exact — no
numerical approximation of `π` is needed anywhere.
-/

namespace Kissing3D

open Real

/-! ### The frame -/

/-- The cross product, in coordinates. Together with `p` and `e` it completes an orthonormal
frame, which is all it is used for. -/
def cross3 (p e : Fin 3 → ℝ) : Fin 3 → ℝ := fun i =>
  if i = 0 then p 1 * e 2 - p 2 * e 1
  else if i = 1 then p 2 * e 0 - p 0 * e 2
  else p 0 * e 1 - p 1 * e 0

@[simp] theorem cross3_zero (p e : Fin 3 → ℝ) : cross3 p e 0 = p 1 * e 2 - p 2 * e 1 := rfl

@[simp] theorem cross3_one (p e : Fin 3 → ℝ) : cross3 p e 1 = p 2 * e 0 - p 0 * e 2 := rfl

@[simp] theorem cross3_two (p e : Fin 3 → ℝ) : cross3 p e 2 = p 0 * e 1 - p 1 * e 0 := rfl

/-- **Parseval in the frame `{p, e, p × e}`.** For `p` and `e` orthonormal in `ℝ³` the three
vectors form an orthonormal basis, so every inner product splits into three coordinates. The
proof is ideal membership: the certificate below was computed once and is checked by `ring`. -/
theorem parseval3 (p e u v : Fin 3 → ℝ) (hp : dot3 p p = 1) (he : dot3 e e = 1)
    (hpe : dot3 p e = 0) :
    dot3 u v = dot3 p u * dot3 p v + dot3 e u * dot3 e v
             + dot3 (cross3 p e) u * dot3 (cross3 p e) v := by
  simp only [dot3, cross3_zero, cross3_one, cross3_two] at *
  linear_combination
    (-e 0 ^ 2 * u 1 * v 1 + e 0 * e 1 * u 0 * v 1 + e 0 * e 1 * u 1 * v 0
      + e 0 * e 2 * u 0 * v 2 + e 0 * e 2 * u 2 * v 0 - e 1 ^ 2 * u 0 * v 0
      + e 1 * e 2 * u 1 * v 2 + e 1 * e 2 * u 2 * v 1 - e 2 ^ 2 * u 0 * v 0
      - e 2 ^ 2 * u 1 * v 1 + e 2 ^ 2 * u 2 * v 2 - u 2 * v 2) * hp
    + (p 0 ^ 2 * u 0 * v 0 - p 0 ^ 2 * u 2 * v 2 + p 0 * p 1 * u 0 * v 1
      + p 0 * p 1 * u 1 * v 0 + p 0 * p 2 * u 0 * v 2 + p 0 * p 2 * u 2 * v 0
      + p 1 ^ 2 * u 1 * v 1 - p 1 ^ 2 * u 2 * v 2 + p 1 * p 2 * u 1 * v 2
      + p 1 * p 2 * u 2 * v 1 - u 0 * v 0 - u 1 * v 1) * he
    + (-e 0 * p 0 * u 0 * v 0 + e 0 * p 0 * u 1 * v 1 + e 0 * p 0 * u 2 * v 2
      - e 0 * p 1 * u 0 * v 1 - e 0 * p 1 * u 1 * v 0 - e 0 * p 2 * u 0 * v 2
      - e 0 * p 2 * u 2 * v 0 - e 1 * p 0 * u 0 * v 1 - e 1 * p 0 * u 1 * v 0
      + e 1 * p 1 * u 0 * v 0 - e 1 * p 1 * u 1 * v 1 + e 1 * p 1 * u 2 * v 2
      - e 1 * p 2 * u 1 * v 2 - e 1 * p 2 * u 2 * v 1 - e 2 * p 0 * u 0 * v 2
      - e 2 * p 0 * u 2 * v 0 - e 2 * p 1 * u 1 * v 2 - e 2 * p 1 * u 2 * v 1
      + e 2 * p 2 * u 0 * v 0 + e 2 * p 2 * u 1 * v 1 - e 2 * p 2 * u 2 * v 2) * hpe

/-! ### The corner value `1519/6519`

The azimuthal separation of two cap points is smallest when both sit on the rim. -/

/-- **The azimuth bound, squared.** For `a, b ≥ 59/100` with `ab ≤ 1/2`,
`(1/2 − ab)² ≤ (1519/6519)²(1−a²)(1−b²)`, with equality exactly at `a = b = 59/100`.

Written in the shifted variables `u = a − 59/100`, `v = b − 59/100` the claim is
`584239299·(u+v) ≥ 4019000000 u²v² + 4742420000(u²v+uv²) + 1629750000(u²+v²) + 1346319500uv`,
and the constraint `ab ≤ 1/2` caps `u + v` at `1519/5900`, which is small enough that the
linear term wins. -/
theorem azimuth_sq {a b : ℝ} (ha : 59/100 ≤ a) (hb : 59/100 ≤ b) (hab : a * b ≤ 1/2) :
    (1/2 - a*b)^2 ≤ (1519/6519)^2 * ((1-a^2) * (1-b^2)) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 59/50),
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
      (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)),
    mul_nonneg (sq_nonneg (a - b)) (sub_nonneg.mpr ha),
    mul_nonneg (sq_nonneg (a - b)) (sub_nonneg.mpr hb),
    sq_nonneg (a*b - 3481/10000)]

/-! ### `2π/5` -/

theorem cos_two_pi_div_five : Real.cos (2*π/5) = (Real.sqrt 5 - 1)/4 := by
  have h : (2*π/5) = 2 * (π/5) := by ring
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith [h5]

/-- `1519/6519 = cos 76.52°` is strictly less than `cos 72°`. This is the whole content of
the count: the azimuthal gaps are genuinely bigger than a fifth of a turn. -/
theorem lt_cos_two_pi_div_five : (1519:ℝ)/6519 < Real.cos (2*π/5) := by
  rw [cos_two_pi_div_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5, Real.sqrt_nonneg 5]

/-- **A gap of at least `76.52°`.** Any `d` in `(0, 2π)` whose cosine is at most `1519/6519`
lies strictly between `2π/5` and `8π/5`. -/
theorem gap_bounds {d : ℝ} (h0 : 0 < d) (h2 : d < 2*π) (hc : Real.cos d ≤ 1519/6519) :
    2*π/5 < d ∧ d < 8*π/5 := by
  have hpi := Real.pi_pos
  have key := lt_cos_two_pi_div_five
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    have : Real.cos (2*π/5) ≤ Real.cos d :=
      Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) h
    linarith
  · by_contra h
    push Not at h
    have hle : Real.cos (2*π/5) ≤ Real.cos (2*π - d) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [show (2*π - d) = -(d - 2*π) by ring, Real.cos_neg,
      show d - 2*π = d + (-1 : ℤ) * (2*π) by push_cast; ring, Real.cos_add_int_mul_two_pi] at hle
    linarith

/-- **Five directions do not fit.** A set of five reals, pairwise less than a full turn apart
and pairwise of cosine at most `1519/6519`, cannot exist: the four consecutive gaps already
exceed `8π/5`, but the total span is bounded by `8π/5` for exactly the same reason. -/
theorem no_five {T : Finset ℝ} (hcard : 5 ≤ T.card)
    (hspan : ∀ x ∈ T, ∀ y ∈ T, x - y < 2*π)
    (hcos : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Real.cos (x - y) ≤ 1519/6519) : False := by
  obtain ⟨T', hsub, hc5⟩ := Finset.exists_subset_card_eq hcard
  set g := T'.orderEmbOfFin hc5 with hg
  have hmem : ∀ i, g i ∈ T := fun i => hsub (T'.orderEmbOfFin_mem hc5 i)
  have hlt : ∀ i j : Fin 5, i < j → g i < g j := fun i j h => g.strictMono h
  -- the four consecutive gaps, and the total span
  have gap : ∀ i j : Fin 5, i < j → 2*π/5 < g j - g i := by
    intro i j hij
    refine (gap_bounds (sub_pos.mpr (hlt i j hij)) ?_ ?_).1
    · exact hspan _ (hmem j) _ (hmem i)
    · exact hcos _ (hmem j) _ (hmem i) (hlt i j hij).ne'
  have top : g 4 - g 0 < 8*π/5 := by
    refine (gap_bounds (sub_pos.mpr (hlt 0 4 (by decide))) ?_ ?_).2
    · exact hspan _ (hmem 4) _ (hmem 0)
    · exact hcos _ (hmem 4) _ (hmem 0) (hlt 0 4 (by decide)).ne'
  have g01 := gap 0 1 (by decide)
  have g12 := gap 1 2 (by decide)
  have g23 := gap 2 3 (by decide)
  have g34 := gap 3 4 (by decide)
  linarith

/-! ### Cauchy–Schwarz in three coordinates -/

theorem lagrange3 (u v : Fin 3 → ℝ) :
    dot3 u u * dot3 v v - dot3 u v ^ 2 =
      (u 0 * v 1 - u 1 * v 0)^2 + (u 0 * v 2 - u 2 * v 0)^2 + (u 1 * v 2 - u 2 * v 1)^2 := by
  simp only [dot3]; ring

theorem cauchy3 (u v : Fin 3 → ℝ) : dot3 u v ^ 2 ≤ dot3 u u * dot3 v v := by
  have h := lagrange3 u v
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0), sq_nonneg (u 0 * v 2 - u 2 * v 0),
    sq_nonneg (u 1 * v 2 - u 2 * v 1)]

/-! ### The count -/

/-- **Musin's Lemma 2, by direction counting: at most four contacts in the cap.**

If `p` is a unit vector and `S` a set of unit vectors, pairwise at inner product at most `1/2`
(the hard-core separation) and each at inner product at least `59/100` with `p` (inside the
cap), then `S` has at most four elements.

This is sharp: the four upper neighbours of an icosahedral contact configuration realise it,
with margin `1/2 − 1/√5`. -/
theorem cap_card_le_four {S : Finset (Fin 3 → ℝ)} {p : Fin 3 → ℝ} (hp : dot3 p p = 1)
    (hunit : ∀ y ∈ S, dot3 y y = 1)
    (hsep : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → dot3 y y' ≤ 1/2)
    (hcap : ∀ y ∈ S, 59/100 ≤ dot3 p y) : S.card ≤ 4 := by
  by_contra hcon
  push Not at hcon
  have hcard : 5 ≤ S.card := hcon
  -- notation: the cap coordinate and the projection to `p^⊥`
  set c : (Fin 3 → ℝ) → ℝ := fun y => dot3 p y with hc
  set z : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y i => y i - c y * p i with hz
  have hpz : ∀ y, dot3 p (z y) = 0 := by
    intro y; simp only [hz, hc, dot3] at *
    linear_combination (-(p 0 * y 0 + p 1 * y 1 + p 2 * y 2)) * hp
  have hzz : ∀ y ∈ S, dot3 (z y) (z y) = 1 - c y ^ 2 := by
    intro y hy
    have h1 := hunit y hy
    simp only [hz, hc, dot3] at *
    linear_combination h1 + (p 0 * y 0 + p 1 * y 1 + p 2 * y 2)^2 * hp
  have hzz' : ∀ y y', dot3 (z y) (z y') = dot3 y y' - c y * c y' := by
    intro y y'; simp only [hz, hc, dot3] at *
    linear_combination ((p 0 * y 0 + p 1 * y 1 + p 2 * y 2) *
      (p 0 * y' 0 + p 1 * y' 1 + p 2 * y' 2)) * hp
  -- the cap coordinate is strictly less than one
  have hclt : ∀ y ∈ S, c y < 1 := by
    intro y hy
    obtain ⟨y', hy', hne⟩ : ∃ y' ∈ S, y' ≠ y := by
      by_contra h
      push Not at h
      have : S ⊆ {y} := fun w hw => Finset.mem_singleton.mpr (h w hw)
      have := Finset.card_le_card this
      simp at this; omega
    by_contra hge
    push Not at hge
    have hcle : c y ≤ 1 := by nlinarith [cauchy3 p y, hp, hunit y hy]
    have hc1 : c y = 1 := le_antisymm hcle hge
    have hcs := cauchy3 (z y) (z y')
    rw [hzz' y y', hzz y hy, hzz y' hy', hc1] at hcs
    have ht := hsep y hy y' hy' (Ne.symm hne)
    have hc' := hcap y' hy'
    simp only [hc] at hc' hcs ⊢
    nlinarith [hcs, ht, hc']
  -- the frame, built on the projection of one chosen element
  obtain ⟨y₀, hy₀⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  set R : (Fin 3 → ℝ) → ℝ := fun y => Real.sqrt (1 - c y ^ 2) with hR
  have hRpos : ∀ y ∈ S, 0 < R y := by
    intro y hy
    have h1 := hclt y hy
    have h2 := hcap y hy
    exact Real.sqrt_pos.mpr (by simp only [hc] at *; nlinarith)
  have hRsq : ∀ y ∈ S, R y ^ 2 = 1 - c y ^ 2 := by
    intro y hy
    have h1 := hclt y hy
    have h2 := hcap y hy
    exact Real.sq_sqrt (by simp only [hc] at *; nlinarith)
  set e : Fin 3 → ℝ := fun i => (R y₀)⁻¹ * z y₀ i with he
  have hee : dot3 e e = 1 := by
    have h := hzz y₀ hy₀
    have hr := hRsq y₀ hy₀
    have hrne : R y₀ ≠ 0 := (hRpos y₀ hy₀).ne'
    have hexp : dot3 e e = (R y₀)⁻¹ ^ 2 * dot3 (z y₀) (z y₀) := by
      simp only [he, dot3]; ring
    rw [hexp, h, ← hr]
    field_simp
  have hpe : dot3 p e = 0 := by
    have hexp : dot3 p e = (R y₀)⁻¹ * dot3 p (z y₀) := by simp only [he, dot3]; ring
    rw [hexp, hpz y₀, mul_zero]
  -- planar coordinates
  set f := cross3 p e with hf
  set A : (Fin 3 → ℝ) → ℝ := fun y => dot3 e (z y) with hA
  set B : (Fin 3 → ℝ) → ℝ := fun y => dot3 f (z y) with hB
  have hpars : ∀ y y', dot3 (z y) (z y') = A y * A y' + B y * B y' := by
    intro y y'
    have := parseval3 p e (z y) (z y') hp hee hpe
    rw [hpz y, hpz y'] at this
    simp only [hA, hB, hf]
    linarith [this]
  have hnormsq : ∀ y ∈ S, A y ^ 2 + B y ^ 2 = R y ^ 2 := by
    intro y hy
    have h := hpars y y
    rw [hzz y hy] at h
    rw [hRsq y hy]; nlinarith [h]
  -- the planar coordinates as a complex number, and its argument
  set w : (Fin 3 → ℝ) → ℂ := fun y => ⟨A y, B y⟩ with hw
  have hNsq : ∀ y, ‖w y‖ ^ 2 = A y ^ 2 + B y ^ 2 := by
    intro y; rw [Complex.sq_norm]; simp only [hw, Complex.normSq_mk]; ring
  have hNR : ∀ y ∈ S, ‖w y‖ = R y := by
    intro y hy
    have h1 : ‖w y‖ ^ 2 = R y ^ 2 := by rw [hNsq y, hnormsq y hy]
    nlinarith [norm_nonneg (w y), h1, (hRpos y hy).le]
  have hwne : ∀ y ∈ S, w y ≠ 0 := by
    intro y hy
    have : 0 < ‖w y‖ := by rw [hNR y hy]; exact hRpos y hy
    exact norm_pos_iff.mp this
  set θ : (Fin 3 → ℝ) → ℝ := fun y => Complex.arg (w y) with hθ
  have hcosdiff : ∀ y ∈ S, ∀ y' ∈ S,
      Real.cos (θ y - θ y') = (A y * A y' + B y * B y') / (R y * R y') := by
    intro y hy y' hy'
    have hy0 := hRpos y hy
    have hy0' := hRpos y' hy'
    rw [Real.cos_sub, hθ]
    rw [Complex.cos_arg (hwne y hy), Complex.cos_arg (hwne y' hy'),
      Complex.sin_arg, Complex.sin_arg, hNR y hy, hNR y' hy']
    have hre : (w y).re = A y := rfl
    have him : (w y).im = B y := rfl
    have hre' : (w y').re = A y' := rfl
    have him' : (w y').im = B y' := rfl
    rw [hre, him, hre', him']
    field_simp
  -- the separation, transported to the plane
  have hkey : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → Real.cos (θ y - θ y') ≤ 1519/6519 := by
    intro y hy y' hy' hne
    have hy0 := hRpos y hy
    have hy0' := hRpos y' hy'
    have hAB : A y * A y' + B y * B y' = dot3 y y' - c y * c y' := by
      rw [← hpars y y', hzz' y y']
    rw [hcosdiff y hy y' hy', hAB, div_le_iff₀ (by positivity)]
    have ht := hsep y hy y' hy' hne
    rcases le_or_gt (c y * c y') (1/2) with h | h
    · have ha : (59:ℝ)/100 ≤ c y := by simpa [hc] using hcap y hy
      have hb : (59:ℝ)/100 ≤ c y' := by simpa [hc] using hcap y' hy'
      have hsq := azimuth_sq ha hb h
      rw [← hRsq y hy, ← hRsq y' hy'] at hsq
      nlinarith [hsq, mul_pos hy0 hy0', ht]
    · nlinarith [mul_pos hy0 hy0', ht]
  -- distinct points have distinct arguments
  have hinj : Set.InjOn θ ↑S := by
    intro y hy y' hy' heq
    by_contra hne
    have hb := hkey y (by simpa using hy) y' (by simpa using hy') hne
    rw [heq, sub_self, Real.cos_zero] at hb
    norm_num at hb
  -- five arguments on the circle: impossible
  refine no_five (T := S.image θ) ?_ ?_ ?_
  · rw [Finset.card_image_of_injOn hinj]; omega
  · intro x hx y hy
    simp only [Finset.mem_image] at hx hy
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨b, _, rfl⟩ := hy
    have h1 := Complex.arg_le_pi (w a)
    have h2 := Complex.neg_pi_lt_arg (w b)
    simp only [hθ]
    linarith
  · intro x hx y hy hxy
    simp only [Finset.mem_image] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hkey a ha b hb (fun h => hxy (by rw [h]))

end Kissing3D
