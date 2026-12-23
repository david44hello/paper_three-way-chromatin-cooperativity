-- Copyright (c) 2026 Marek Wrzos. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Modified by Dave Goel (2026): ported to Lean 4 / Mathlib v4.35.0 from https://github.com/Pendzoncymisio/kissing-number-lean (commit 2e403b0d).
module

/-
Source: KissingNumber/Musin.lean, commit 2e403b0d1afe84f41a90cb77d926bc31666a8972.
This port uses explicit imports and local module paths and omits material outside the
upper bound. References to scripts are to the original repository.
-/

public import ChromatinGCI.Proofs.Kissing.ThreePoints
public import ChromatinGCI.Proofs.Kissing.FourPoints

@[expose] public section

/-! # At most twelve unit vectors with pairwise distance at least one -/

namespace Kissing3D

/-! ### Unconditional statements -/

/-- **The kissing number of three-space is twelve.** -/
theorem card_le_twelve' {S : Finset (Fin 3 → ℝ)} (hunit : ∀ u ∈ S, dot3 u u = 1)
    (hcode : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → dot3 u v ≤ 1/2) : S.card ≤ 12 :=
  card_le_twelve musinH3_holds musinH4_holds hunit hcode

/-! ### Back to the sphere -/

/-- **At most twelve unit vectors on `S²` are pairwise at distance one.** -/
theorem kissing_le_twelve (H3 : MusinH3) (H4 : MusinH4) (S : Finset E3)
    (hunit : ∀ u ∈ S, ‖u‖ = 1) (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ dist u v) :
    S.card ≤ 12 := by
  classical
  have hinj : Set.InjOn (fun u : E3 => WithLp.ofLp u) ↑S :=
    fun a _ b _ h => WithLp.ofLp_injective _ h
  rw [← Finset.card_image_of_injOn hinj]
  set T : Finset (Fin 3 → ℝ) := S.image (fun u : E3 => WithLp.ofLp u) with hT
  have hmem : ∀ x ∈ T, ∃ w ∈ S, WithLp.ofLp w = x := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨w, hw, rfl⟩
  refine card_le_twelve H3 H4 (fun x hx => ?_) (fun x hx y hy hxy => ?_)
  · obtain ⟨w, hw, rfl⟩ := hmem x hx
    exact dot3_self_of_norm (hunit w hw)
  · obtain ⟨w, hw, rfl⟩ := hmem x hx
    obtain ⟨w', hw', rfl⟩ := hmem y hy
    exact dot3_le_half (hunit w hw) (hunit w' hw')
      (hsep w hw w' hw' fun h => hxy (by rw [h]))

/-- **`KissingBound3`**, the hypothesis the whole 3D file was written against, reduced
to the two polynomial inequalities for three and four points. -/
theorem kissingBound3_of (H3 : MusinH3) (H4 : MusinH4) : KissingBound3 :=
  fun S h1 h2 => kissing_le_twelve H3 H4 S h1 h2

/-! ### Unconditional forms of the sphere statements -/

/-- **`KissingBound3`**, unconditionally. -/
theorem kissingBound3 : KissingBound3 := kissingBound3_of musinH3_holds musinH4_holds

end Kissing3D
