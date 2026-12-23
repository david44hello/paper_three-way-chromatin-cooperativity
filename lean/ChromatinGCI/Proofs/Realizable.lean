-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Proofs.Triangle
public import Mathlib.Probability.Moments.Covariance

/-! # Pairwise Gaussian realizability (Theorem 3(1))

Schoenberg algebra for the double-centered matrix, existence of the isotropic Gaussian polymer
`𝒩(0, Σ ⊗ I_d)` for every `Σ ⪰ 0`, and the realizability criterion `G(P) ⪰ 0`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix

noncomputable section
namespace ChromatinGCI

variable {N d : ℕ}

/-! ## Centering algebra -/

public theorem centering_transpose : (centering N)ᵀ = centering N := by
  ext i j
  simp [centering, Matrix.one_apply, eq_comm]

public theorem centering_conjTranspose : (centering N)ᴴ = centering N := by
  rw [conjTranspose_eq_transpose_of_trivial, centering_transpose]

public theorem centering_mulVec_single_sub (i j : Fin N) :
    centering N *ᵥ (Pi.single i 1 - Pi.single j 1 : Fin N → ℝ) =
      Pi.single i 1 - Pi.single j 1 := by
  ext l
  simp [centering, mulVec, dotProduct, Pi.single_apply, Finset.sum_sub_distrib,
    mul_sub, Matrix.one_apply]

public theorem single_sub_vecMul_centering (i j : Fin N) :
    (Pi.single i 1 - Pi.single j 1 : Fin N → ℝ) ᵥ* centering N =
      Pi.single i 1 - Pi.single j 1 := by
  rw [← centering_transpose, vecMul_transpose, centering_mulVec_single_sub]

theorem diagCol_mul_centering (S : Matrix (Fin N) (Fin N) ℝ) :
    (of fun i (_ : Fin N) => S i i) * centering N = 0 := by
  ext i j
  have hN : (N : ℝ) ≠ 0 := by
    have := i.pos
    positivity
  simp [centering, Matrix.mul_apply, Matrix.one_apply, mul_sub, Finset.sum_sub_distrib]
  field_simp
  simp

theorem centering_mul_diagRow (S : Matrix (Fin N) (Fin N) ℝ) :
    centering N * (of fun (_ : Fin N) j => S j j) = 0 := by
  ext i j
  have hN : (N : ℝ) ≠ 0 := by
    have := i.pos
    positivity
  simp [centering, Matrix.mul_apply, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib]
  field_simp
  simp

/-- **Schoenberg, forward.** `-½ H D H = H Σ H` for `D_ij = σ²_ij(Σ)`. -/
public theorem doubleCenter_pairVar (S : Matrix (Fin N) (Fin N) ℝ) :
    doubleCenter (of fun i j => pairVar S i j) = centering N * S * centering N := by
  have hD : (of fun i j => pairVar S i j) =
      (of fun i (_ : Fin N) => S i i) + (of fun (_ : Fin N) j => S j j) - (2 : ℝ) • S := by
    ext i j
    simp [pairVar]
  have hH : centering N * (of fun i j => pairVar S i j) * centering N =
      -((2 : ℝ) • (centering N * S * centering N)) := by
    rw [hD, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
      Matrix.mul_assoc (centering N) (of fun i (_ : Fin N) => S i i), diagCol_mul_centering,
      centering_mul_diagRow, Matrix.mul_zero, Matrix.zero_mul, zero_add, zero_sub,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [doubleCenter, hH, smul_neg, smul_smul]
  norm_num

/-- **Schoenberg, converse.** For `D` symmetric with zero diagonal and `G = -½ H D H`
symmetric, `G_ii + G_jj - 2 G_ij = D_ij`. -/
public theorem pairVar_doubleCenter (D : Matrix (Fin N) (Fin N) ℝ)
    (hDsymm : ∀ i j, D i j = D j i) (hDdiag : ∀ i, D i i = 0)
    (hGsymm : ∀ i j, doubleCenter D i j = doubleCenter D j i) (i j : Fin N) :
    pairVar (doubleCenter D) i j = D i j := by
  have h1 := quad_single_sub (doubleCenter D) i j
  have h2 : (Pi.single i 1 - Pi.single j 1 : Fin N → ℝ) ⬝ᵥ doubleCenter D *ᵥ
      (Pi.single i 1 - Pi.single j 1) =
      -(1 / 2 : ℝ) * ((Pi.single i 1 - Pi.single j 1 : Fin N → ℝ) ⬝ᵥ D *ᵥ
        (Pi.single i 1 - Pi.single j 1)) := by
    rw [doubleCenter, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec,
      ← mulVec_mulVec, centering_mulVec_single_sub, dotProduct_mulVec,
      single_sub_vecMul_centering]
  rw [h2, quad_single_sub, hDdiag, hDdiag, hDsymm j i] at h1
  rw [pairVar, hGsymm j i] at *
  linarith

/-! ## Existence of `𝒩(0, Σ ⊗ I_d)` -/

/-- The covariance matrix `Σ ⊗ I_d` on `Fin N × Fin d`. -/
@[expose] public def kronCov (S : Matrix (Fin N) (Fin N) ℝ) (d : ℕ) :
    Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ :=
  of fun p q => S p.1 q.1 * (if p.2 = q.2 then 1 else 0)

theorem kronCov_quad (S : Matrix (Fin N) (Fin N) ℝ) (x : Fin N × Fin d → ℝ) :
    x ⬝ᵥ kronCov S d *ᵥ x = ∑ a, (fun i => x (i, a)) ⬝ᵥ S *ᵥ (fun i => x (i, a)) := by
  simp only [dotProduct, mulVec, kronCov, of_apply, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]

public theorem kronCov_posSemidef {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef) :
    (kronCov S d).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine IsHermitian.ext fun p q => ?_
    have := hS.1.apply p.1 q.1
    simp only [star_trivial] at this
    simp [kronCov, this, eq_comm]
  · rw [star_trivial, kronCov_quad]
    refine Finset.sum_nonneg fun a _ => ?_
    simpa using hS.dotProduct_mulVec_nonneg (fun i => x (i, a))

/-- Reshaping `ℝ^{N × d} → (ℝ^d)^N`. -/
@[expose] public def reshapeLin (N d : ℕ) :
    EuclideanSpace ℝ (Fin N × Fin d) →ₗ[ℝ] Config N d where
  toFun x i := WithLp.toLp 2 (fun a => x (i, a))
  map_add' x y := by
    funext i
    ext a
    simp
  map_smul' c x := by
    funext i
    ext a
    simp

@[expose] public def reshape (N d : ℕ) : EuclideanSpace ℝ (Fin N × Fin d) →L[ℝ] Config N d :=
  LinearMap.toContinuousLinearMap (reshapeLin N d)

public theorem reshape_apply (x : EuclideanSpace ℝ (Fin N × Fin d)) (i : Fin N) (a : Fin d) :
    reshape N d x i a = x (i, a) := rfl

/-- Every `Σ ⪰ 0` is the covariance of an isotropic Gaussian polymer law. -/
public theorem exists_isIsoGaussian {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef) :
    ∃ μ : Measure (Config N d), IsIsoGaussian μ S := by
  have hK := kronCov_posSemidef (d := d) hS
  set ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin N × Fin d)) (kronCov S d) with hν
  have hm : ∀ p, ∫ x, x p ∂ν = 0 := by
    intro p
    have := (EuclideanSpace.proj p).integral_comp_id_comm (IsGaussian.integrable_id (μ := ν))
    simpa [hν, integral_id_multivariateGaussian] using this
  refine ⟨ν.map (reshape N d), inferInstance, ?_, ?_⟩
  · rw [integral_map (reshape N d).continuous.aemeasurable (by fun_prop),
      (reshape N d).integral_comp_id_comm IsGaussian.integrable_id, hν,
      integral_id_multivariateGaussian, map_zero]
  · intro i j a b
    rw [integral_map (reshape N d).continuous.aemeasurable (by fun_prop)]
    simp only [reshape_apply]
    have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ _)) hK
      (i, a) (j, b)
    have hX : MemLp (fun x : EuclideanSpace ℝ (Fin N × Fin d) => x (i, a)) 2 ν :=
      IsGaussian.memLp_dual ν (EuclideanSpace.proj (i, a)) 2 (by simp)
    have hY : MemLp (fun x : EuclideanSpace ℝ (Fin N × Fin d) => x (j, b)) 2 ν :=
      IsGaussian.memLp_dual ν (EuclideanSpace.proj (j, b)) 2 (by simp)
    rw [covariance_eq_sub hX hY] at hcov
    simp only [Pi.mul_apply, hm, mul_zero, sub_zero] at hcov
    rw [hcov]
    simp [kronCov]

/-! ## Theorem 3(1) -/

theorem pairVar_smul (c : ℝ) (S : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    pairVar (c • S) i j = c * pairVar S i j := by
  simp [pairVar]
  ring

/-- **Statement `thm3_1_realizable_iff`.** -/
public theorem thm3_1_realizable_iff_proof {N d : ℕ} (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (P : Matrix (Fin N) (Fin N) ℝ) (hPsymm : P.IsSymm) (hPdiag : ∀ i, P i i = 1)
    (hP01 : ∀ i j, i ≠ j → P i j ∈ Ioo (0 : ℝ) 1) (q : Fin N → Fin N → ℝ)
    (hq : ∀ i j, i ≠ j → 0 < q i j ∧ chiSqCDF d (q i j) = P i j) :
    (∃ (S : Matrix (Fin N) (Fin N) ℝ) (μ : Measure (Config N d)), S.PosSemidef ∧
        IsIsoGaussian μ S ∧ ∀ i j, i ≠ j → pairProb μ i j R = P i j) ↔
      (doubleCenter (quantileDist q)).PosSemidef := by
  constructor
  · rintro ⟨S, μ, hS, hμ, hP⟩
    have hD : quantileDist q = of fun i j => pairVar ((R ^ 2)⁻¹ • S) i j := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [quantileDist, pairVar]
        ring
      · simp only [quantileDist, of_apply, hij, ite_false, pairVar_smul]
        have hlt : pairProb μ i j R < 1 := by
          rw [hP i j hij]
          exact (hP01 i j hij).2
        obtain ⟨hv, e⟩ := quantile_eq hd hμ hR hlt (hq i j hij).1
          ((hq i j hij).2.trans (hP i j hij).symm)
        rw [e, inv_div, div_eq_inv_mul]
    rw [hD, doubleCenter_pairVar]
    have h := (hS.smul (inv_nonneg.2 (sq_nonneg R))).conjTranspose_mul_mul_same (centering N)
    rwa [centering_conjTranspose] at h
  · intro hG
    have hqsymm : ∀ i j, i ≠ j → q i j = q j i := by
      intro i j hij
      refine chiSqCDF_injOn hd (hq i j hij).1.le (hq j i (Ne.symm hij)).1.le ?_
      rw [(hq i j hij).2, (hq j i (Ne.symm hij)).2, hPsymm.apply i j]
    have hDsymm : ∀ i j, quantileDist q i j = quantileDist q j i := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rfl
      · simp [quantileDist, hij, Ne.symm hij, hqsymm i j hij]
    have hDdiag : ∀ i, quantileDist q i i = 0 := by
      intro i
      simp [quantileDist]
    have hGsymm : ∀ i j, doubleCenter (quantileDist q) i j = doubleCenter (quantileDist q) j i := by
      intro i j
      have := hG.1.apply i j
      simpa [eq_comm] using this
    have hGpair := pairVar_doubleCenter (quantileDist q) hDsymm hDdiag hGsymm
    have hS : ((R ^ 2) • doubleCenter (quantileDist q)).PosSemidef := hG.smul (sq_nonneg R)
    obtain ⟨μ, hμ⟩ := exists_isIsoGaussian (d := d) hS
    refine ⟨_, μ, hS, hμ, fun i j hij => ?_⟩
    have hv : pairVar ((R ^ 2) • doubleCenter (quantileDist q)) i j = R ^ 2 / q i j := by
      rw [pairVar_smul, hGpair]
      simp [quantileDist, hij, div_eq_mul_inv]
    have hq0 := (hq i j hij).1
    have hvpos : 0 < pairVar ((R ^ 2) • doubleCenter (quantileDist q)) i j := by
      rw [hv]
      positivity
    rw [pairProb_eq_chiSqCDF hμ hR hvpos, hv, div_div_cancel₀ (by positivity)]
    exact (hq i j hij).2

end ChromatinGCI
