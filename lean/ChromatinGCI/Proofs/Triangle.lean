-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Proofs.Bridge
public import Mathlib.Algebra.QuadraticDiscriminant

/-! # Triplet consequences of the Gaussian bridge

The `ψ_d`-triangle inequality (Theorem 3(2)), its `P = 1/2`, `d = 3` instance, the
Law-of-Cosines correlation `ρ ∈ [-1, 1]` and the singular boundary `|ρ| = 1`
(Theorem 2(3)).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix

noncomputable section
namespace ChromatinGCI

variable {N d : ℕ} {μ : Measure (Config N d)} {S : Matrix (Fin N) (Fin N) ℝ}

/-- Cauchy–Schwarz for a nonnegative quadratic form (discriminant form). -/
public theorem cs_quad (hQ : ∀ w : Fin N → ℝ, 0 ≤ w ⬝ᵥ S *ᵥ w) (x y : Fin N → ℝ) :
    (x ⬝ᵥ S *ᵥ y + y ⬝ᵥ S *ᵥ x) ^ 2 ≤ 4 * (x ⬝ᵥ S *ᵥ x) * (y ⬝ᵥ S *ᵥ y) := by
  have h : ∀ s : ℝ, 0 ≤ (x ⬝ᵥ S *ᵥ x) * (s * s) + (x ⬝ᵥ S *ᵥ y + y ⬝ᵥ S *ᵥ x) * s +
      (y ⬝ᵥ S *ᵥ y) := by
    intro s
    have := hQ (s • x + y)
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul] at this
    nlinarith [this]
  have := discrim_le_zero h
  unfold discrim at this
  linarith

/-- `(e_i - e_j)ᵀ S (e_k - e_l)`. -/
public theorem bil_single_sub (S : Matrix (Fin N) (Fin N) ℝ) (i j k l : Fin N) :
    (Pi.single i 1 - Pi.single j 1 : Fin N → ℝ) ⬝ᵥ S *ᵥ (Pi.single k 1 - Pi.single l 1) =
      S i k - S i l - S j k + S j l := by
  simp [mulVec_sub, sub_dotProduct, dotProduct_sub, mulVec_single_one, single_one_dotProduct]
  ring

/-- Cauchy–Schwarz for the pair variances of a triplet:
`(σ²_ij + σ²_jk - σ²_ik)² ≤ 4 σ²_ij σ²_jk`. -/
public theorem cs_triplet (hd : 1 ≤ d) (hμ : IsIsoGaussian μ S) (i j k : Fin N) :
    (pairVar S i j + pairVar S j k - pairVar S i k) ^ 2 ≤
      4 * pairVar S i j * pairVar S j k := by
  have h := cs_quad (isoGaussian_quad_nonneg hd hμ) (Pi.single i 1 - Pi.single j 1)
    (Pi.single k 1 - Pi.single j 1)
  have s := isoGaussian_symm hd hμ
  rw [bil_single_sub, bil_single_sub, bil_single_sub, bil_single_sub, s k i, s k j, s j i] at h
  convert h using 1 <;> simp only [pairVar] <;> ring

/-- `σ_ik ≤ σ_ij + σ_jk`. -/
public theorem sqrt_pairVar_triangle (hd : 1 ≤ d) (hμ : IsIsoGaussian μ S) (i j k : Fin N) :
    Real.sqrt (pairVar S i k) ≤ Real.sqrt (pairVar S i j) + Real.sqrt (pairVar S j k) := by
  have h := cs_triplet hd hμ i j k
  have h1 := pairVar_nonneg hd hμ i j
  have h2 := pairVar_nonneg hd hμ j k
  have hb : (2 * (Real.sqrt (pairVar S i j) * Real.sqrt (pairVar S j k))) ^ 2 =
      4 * pairVar S i j * pairVar S j k := by
    rw [mul_pow, mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
    ring
  obtain ⟨hlo, -⟩ := abs_le_of_sq_le_sq' (a := pairVar S i j + pairVar S j k - pairVar S i k)
    (by rw [hb]; exact h) (by positivity)
  have e : (Real.sqrt (pairVar S i j) + Real.sqrt (pairVar S j k)) ^ 2 =
      pairVar S i j + pairVar S j k + 2 * (Real.sqrt (pairVar S i j) *
        Real.sqrt (pairVar S j k)) := by
    rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
    ring
  have hle : pairVar S i k ≤ (Real.sqrt (pairVar S i j) + Real.sqrt (pairVar S j k)) ^ 2 := by
    rw [e]
    linarith
  calc Real.sqrt (pairVar S i k)
      ≤ Real.sqrt ((Real.sqrt (pairVar S i j) + Real.sqrt (pairVar S j k)) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = Real.sqrt (pairVar S i j) + Real.sqrt (pairVar S j k) :=
        Real.sqrt_sq (by positivity)

theorem inv_sqrt_quot {R v : ℝ} (hR : 0 < R) :
    (Real.sqrt (R ^ 2 / v))⁻¹ = Real.sqrt v / R := by
  rw [Real.sqrt_div (sq_nonneg R), Real.sqrt_sq hR.le, inv_div]

/-- **Statement `thm3_2_psi_triangle`.** -/
public theorem thm3_2_psi_triangle_proof {N d : ℕ} (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (S : Matrix (Fin N) (Fin N) ℝ) (μ : Measure (Config N d)) (hμ : IsIsoGaussian μ S)
    (i j k : Fin N) (qij qjk qik : ℝ)
    (h01 : pairProb μ i j R ∈ Ioo (0 : ℝ) 1 ∧ pairProb μ j k R ∈ Ioo (0 : ℝ) 1 ∧
      pairProb μ i k R ∈ Ioo (0 : ℝ) 1)
    (hij : 0 < qij ∧ chiSqCDF d qij = pairProb μ i j R)
    (hjk : 0 < qjk ∧ chiSqCDF d qjk = pairProb μ j k R)
    (hik : 0 < qik ∧ chiSqCDF d qik = pairProb μ i k R) :
    (Real.sqrt qik)⁻¹ ≤ (Real.sqrt qij)⁻¹ + (Real.sqrt qjk)⁻¹ ∧
      chiSqCDF d (((Real.sqrt qij)⁻¹ + (Real.sqrt qjk)⁻¹)⁻¹ ^ 2) ≤ pairProb μ i k R := by
  obtain ⟨hv1, e1⟩ := quantile_eq hd hμ hR h01.1.2 hij.1 hij.2
  obtain ⟨hv2, e2⟩ := quantile_eq hd hμ hR h01.2.1.2 hjk.1 hjk.2
  obtain ⟨hv3, e3⟩ := quantile_eq hd hμ hR h01.2.2.2 hik.1 hik.2
  have tri := sqrt_pairVar_triangle hd hμ i j k
  have h3pos : 0 < Real.sqrt (pairVar S i k) := Real.sqrt_pos.2 hv3
  rw [e1, e2, e3, inv_sqrt_quot hR, inv_sqrt_quot hR, inv_sqrt_quot hR, ← add_div]
  refine ⟨div_le_div_of_nonneg_right tri hR.le, ?_⟩
  have hle : R / (Real.sqrt (pairVar S i j) + Real.sqrt (pairVar S j k)) ≤
      R / Real.sqrt (pairVar S i k) := by
    gcongr
  have hX : (R / (Real.sqrt (pairVar S i j) + Real.sqrt (pairVar S j k))) ^ 2 ≤
      R ^ 2 / pairVar S i k := by
    calc (R / (Real.sqrt (pairVar S i j) + Real.sqrt (pairVar S j k))) ^ 2
        ≤ (R / Real.sqrt (pairVar S i k)) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
      _ = R ^ 2 / pairVar S i k := by rw [div_pow, Real.sq_sqrt hv3.le]
  rw [inv_div, ← hik.2, e3]
  exact chiSqCDF_monotone hX

/-- **Statement `thm3_2_half`.** -/
public theorem thm3_2_half_proof {N : ℕ} (R : ℝ) (hR : 0 < R) (S : Matrix (Fin N) (Fin N) ℝ)
    (μ : Measure (Config N 3)) (hμ : IsIsoGaussian μ S) (i j k : Fin N)
    (hik01 : pairProb μ i k R ∈ Ioo (0 : ℝ) 1)
    (hij : pairProb μ i j R = 1 / 2) (hjk : pairProb μ j k R = 1 / 2) (qh : ℝ)
    (hqh : 0 < qh ∧ chiSqCDF 3 qh = 1 / 2) :
    chiSqCDF 3 (qh / 4) ≤ pairProb μ i k R := by
  obtain ⟨qik, ⟨hq0, hFq⟩, -⟩ := chiSq_quantile_existsUnique_proof (d := 3) (by norm_num) _ hik01
  have h01 : pairProb μ i j R ∈ Ioo (0 : ℝ) 1 ∧ pairProb μ j k R ∈ Ioo (0 : ℝ) 1 ∧
      pairProb μ i k R ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_, hik01⟩ <;> [rw [hij]; rw [hjk]] <;> constructor <;> norm_num
  have h := (thm3_2_psi_triangle_proof (by norm_num) R hR S μ hμ i j k qh qh qik h01
    ⟨hqh.1, hqh.2.trans hij.symm⟩ ⟨hqh.1, hqh.2.trans hjk.symm⟩ ⟨hq0, hFq⟩).2
  have e : ((Real.sqrt qh)⁻¹ + (Real.sqrt qh)⁻¹)⁻¹ ^ 2 = qh / 4 := by
    rw [← two_mul, mul_inv, inv_inv, mul_pow, Real.sq_sqrt hqh.1.le]
    ring
  rwa [e] at h

/-- Shared extraction: `a⁻² = σ²/R²` from the quantile equation. -/
theorem inv_sq_eq (hd : 1 ≤ d) (hμ : IsIsoGaussian μ S) {R : ℝ} (hR : 0 < R) {i j : Fin N}
    (hP : pairProb μ i j R < 1) {a : ℝ} (ha : 0 < a)
    (hqa : chiSqCDF d (a ^ 2) = pairProb μ i j R) :
    0 < pairVar S i j ∧ a⁻¹ ^ 2 = pairVar S i j / R ^ 2 := by
  obtain ⟨hv, e⟩ := quantile_eq hd hμ hR hP (by positivity) hqa
  exact ⟨hv, by rw [inv_pow, e, inv_div]⟩

/-- The number `ρ` from the three pair probabilities lies in `[-1, 1]`. It is a part of `thm2_3_manifold`. -/
public theorem thm2_3_rho_mem_Icc_proof {N d : ℕ} (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (S : Matrix (Fin N) (Fin N) ℝ) (μ : Measure (Config N d)) (hμ : IsIsoGaussian μ S)
    (i j k : Fin N) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h01 : pairProb μ i j R ∈ Ioo (0 : ℝ) 1 ∧ pairProb μ j k R ∈ Ioo (0 : ℝ) 1 ∧
      pairProb μ i k R ∈ Ioo (0 : ℝ) 1)
    (hqa : chiSqCDF d (a ^ 2) = pairProb μ i j R) (hqb : chiSqCDF d (b ^ 2) = pairProb μ j k R)
    (hqc : chiSqCDF d (c ^ 2) = pairProb μ i k R) :
    (a⁻¹ ^ 2 + b⁻¹ ^ 2 - c⁻¹ ^ 2) / (2 * a⁻¹ * b⁻¹) ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨hv1, ia⟩ := inv_sq_eq hd hμ hR h01.1.2 ha hqa
  obtain ⟨hv2, ib⟩ := inv_sq_eq hd hμ hR h01.2.1.2 hb hqb
  obtain ⟨hv3, ic⟩ := inv_sq_eq hd hμ hR h01.2.2.2 hc hqc
  have hcs := cs_triplet hd hμ i j k
  have hpos : 0 < 2 * a⁻¹ * b⁻¹ := by positivity
  have hXsq : (a⁻¹ ^ 2 + b⁻¹ ^ 2 - c⁻¹ ^ 2) ^ 2 ≤ (2 * a⁻¹ * b⁻¹) ^ 2 := by
    have e1 : (a⁻¹ ^ 2 + b⁻¹ ^ 2 - c⁻¹ ^ 2) ^ 2 =
        (pairVar S i j + pairVar S j k - pairVar S i k) ^ 2 / (R ^ 2) ^ 2 := by
      rw [ia, ib, ic]
      ring
    have e2 : (2 * a⁻¹ * b⁻¹) ^ 2 = 4 * pairVar S i j * pairVar S j k / (R ^ 2) ^ 2 := by
      rw [show (2 * a⁻¹ * b⁻¹) ^ 2 = 4 * a⁻¹ ^ 2 * b⁻¹ ^ 2 by ring, ia, ib]
      ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hcs (by positivity)
  obtain ⟨h1, h2⟩ := abs_le_of_sq_le_sq' hXsq hpos.le
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos]
    linarith

end ChromatinGCI
