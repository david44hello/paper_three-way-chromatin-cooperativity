-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Defs.Basic

/-! # Theorem 5(3a): Löwner monotonicity of pair variances

Weakening springs (`K' = K - ∑ κ_t w_t w_tᵀ`, `κ ≥ 0`) cannot decrease the quadratic form of the
covariance at any `x ⊥ 𝟏`, in particular no pair variance `σ²_uv = (e_u - e_v)ᵀ Σ (e_u - e_v)`. The
proof avoids matrix inversion: with `a = S x`, `b = S' x` one has `K a = K' b = x`, and
`xᵀ b - xᵀ a = (b - a)ᵀ K' (b - a) + aᵀ (K - K') a ≥ 0`.
-/

open Matrix

noncomputable section
namespace ChromatinGCI

/-- `σ²_uv = (e_u - e_v)ᵀ S (e_u - e_v)` for symmetric `S`. -/
public theorem pairVar_eq_quad {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (hS : S.IsSymm)
    (u v : Fin N) :
    pairVar S u v = (Pi.single u 1 - Pi.single v 1 : Fin N → ℝ) ⬝ᵥ
      S.mulVec (Pi.single u 1 - Pi.single v 1) := by
  have h := hS.apply u v
  simp only [Matrix.mulVec_sub, Matrix.mulVec_single_one, dotProduct_sub, sub_dotProduct,
    single_dotProduct, one_mul, Matrix.col_apply, pairVar]
  linarith

/-- For symmetric `S` with `S 𝟏 = 0`, every `S x` is orthogonal to `𝟏`. -/
theorem sum_mulVec_eq_zero {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (hS : S.IsSymm)
    (h1 : S.mulVec (fun _ => 1) = 0) (x : Fin N → ℝ) : ∑ i, (S.mulVec x) i = 0 := by
  have h : (fun _ => (1 : ℝ)) ⬝ᵥ S.mulVec x = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.eq, h1, zero_dotProduct]
  simpa [dotProduct] using h

/-- `H x = x` for `x ⊥ 𝟏`. -/
theorem centering_mulVec_perp {N : ℕ} (x : Fin N → ℝ) (hx : ∑ i, x i = 0) :
    (centering N).mulVec x = x := by
  rw [centering, Matrix.sub_mulVec, Matrix.one_mulVec]
  have h : (Matrix.of fun _ _ => (1 : ℝ) / N : Matrix (Fin N) (Fin N) ℝ).mulVec x = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← Finset.mul_sum, hx, mul_zero]
  rw [h, sub_zero]

/-- **Theorem 5(3a), covariances and pair variances.** -/
public theorem thm5_3a_pairVar_proof {N d : ℕ} (hd : 1 ≤ d) (K K' S S' : Matrix (Fin N) (Fin N) ℝ)
    (hK : K.PosSemidef) (hKker : ∀ v, K.mulVec v = 0 ↔ ∃ c : ℝ, v = fun _ => c)
    {M : ℕ} (κ : Fin M → ℝ) (hκ : ∀ t, 0 ≤ κ t) (ends : Fin M → Fin N × Fin N)
    (hK' : K' = K - ∑ t, κ t • Matrix.vecMulVec
        (Pi.single (ends t).1 1 - Pi.single (ends t).2 1)
        (Pi.single (ends t).1 1 - Pi.single (ends t).2 1))
    (hK'ker : ∀ v, K'.mulVec v = 0 ↔ ∃ c : ℝ, v = fun _ => c)
    (hK'pos : ∀ v : Fin N → ℝ, ∑ i, v i = 0 → v ≠ 0 → 0 < v ⬝ᵥ K'.mulVec v)
    (hS : S.IsSymm ∧ S.mulVec (fun _ => 1) = 0 ∧ K * S = centering N)
    (hS' : S'.IsSymm ∧ S'.mulVec (fun _ => 1) = 0 ∧ K' * S' = centering N) :
    (∀ x : Fin N → ℝ, ∑ i, x i = 0 → x ⬝ᵥ S.mulVec x ≤ x ⬝ᵥ S'.mulVec x) ∧
      ∀ u v, pairVar S u v ≤ pairVar S' u v := by
  obtain ⟨hSs, hS1, hKS⟩ := hS
  obtain ⟨hS's, hS'1, hKS'⟩ := hS'
  set D : Matrix (Fin N) (Fin N) ℝ := ∑ t, κ t • Matrix.vecMulVec
    (Pi.single (ends t).1 1 - Pi.single (ends t).2 1)
    (Pi.single (ends t).1 1 - Pi.single (ends t).2 1) with hD_def
  have hKD : K = K' + D := by rw [hK']; abel
  have hDpsd : D.PosSemidef := by
    refine Matrix.posSemidef_sum Finset.univ fun t _ => ?_
    have h := Matrix.posSemidef_vecMulVec_self_star
      (Pi.single (ends t).1 1 - Pi.single (ends t).2 1 : Fin N → ℝ)
    rw [star_trivial] at h
    exact h.smul (hκ t)
  have hDT : Dᵀ = D := hDpsd.isHermitian.isSymm.eq
  have hKT : Kᵀ = K := hK.isHermitian.isSymm.eq
  have hK'T : K'ᵀ = K' := by
    have : K' = K - D := by rw [hKD]; abel
    rw [this, Matrix.transpose_sub, hKT, hDT]
  suffices hquad : ∀ x : Fin N → ℝ, ∑ i, x i = 0 → x ⬝ᵥ S.mulVec x ≤ x ⬝ᵥ S'.mulVec x by
    refine ⟨hquad, fun u v => ?_⟩
    rw [pairVar_eq_quad S hSs, pairVar_eq_quad S' hS's]
    exact hquad _ (by simp [Finset.sum_sub_distrib])
  intro x hx0
  have hHx : (centering N).mulVec x = x := centering_mulVec_perp x hx0
  set a := S.mulVec x with ha
  set b := S'.mulVec x with hb
  have hKa : K.mulVec a = x := by rw [ha, Matrix.mulVec_mulVec, hKS, hHx]
  have hKb : K'.mulVec b = x := by rw [hb, Matrix.mulVec_mulVec, hKS', hHx]
  have ha0 : ∑ i, a i = 0 := sum_mulVec_eq_zero S hSs hS1 x
  have hb0 : ∑ i, b i = 0 := sum_mulVec_eq_zero S' hS's hS'1 x
  have hDa : 0 ≤ a ⬝ᵥ D.mulVec a := by
    simpa using hDpsd.dotProduct_mulVec_nonneg a
  have hQ : 0 ≤ (b - a) ⬝ᵥ K'.mulVec (b - a) := by
    by_cases h : b - a = 0
    · simp [h]
    · refine (hK'pos _ ?_ h).le
      simp [Finset.sum_sub_distrib, ha0, hb0]
  have hK'a : K'.mulVec a = x - D.mulVec a := by
    rw [hKD, Matrix.add_mulVec] at hKa
    rw [← hKa, add_sub_cancel_right]
  have hbK'a : b ⬝ᵥ K'.mulVec a = x ⬝ᵥ a := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK'T, hKb]
  have e1 : (b - a) ⬝ᵥ K'.mulVec (b - a) =
      b ⬝ᵥ K'.mulVec b - b ⬝ᵥ K'.mulVec a - (a ⬝ᵥ K'.mulVec b - a ⬝ᵥ K'.mulVec a) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
  rw [hbK'a, hKb, hK'a, dotProduct_sub a x (D.mulVec a)] at e1
  have c1 : b ⬝ᵥ x = x ⬝ᵥ b := dotProduct_comm _ _
  have c2 : a ⬝ᵥ x = x ⬝ᵥ a := dotProduct_comm _ _
  linarith

end ChromatinGCI
