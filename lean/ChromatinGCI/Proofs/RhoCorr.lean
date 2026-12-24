-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Proofs.Realizable

/-! # The Law-of-Cosines `ρ` is a coordinate correlation (Theorem 2(3))

Under `IsIsoGaussian μ S`, the `t`-th coordinates of `𝐫_i - 𝐫_j` and `𝐫_k - 𝐫_j` have second
moments `σ²_ij`, `σ²_jk` and cross moment `(σ²_ij + σ²_jk - σ²_ik) / 2`; with the quantile
identification `a⁻¹ = σ_ij / R` (etc.) this is the Law-of-Cosines `ρ`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix

noncomputable section
namespace ChromatinGCI

variable {N d : ℕ} {μ : Measure (Config N d)} {S : Matrix (Fin N) (Fin N) ℝ}

/-- `(𝐫_i - 𝐫_j)_t` as a linear statistic. -/
public theorem coord_sub_eq_linF (i j : Fin N) (t : Fin d) (r : Config N d) :
    (r i - r j) t = linF (Pi.single i 1 - Pi.single j 1) (Pi.single t 1) r := by
  simp [linF, Pi.single_apply, sub_mul, Finset.sum_sub_distrib]

/-- `𝔼[(𝐫_i - 𝐫_j)_t (𝐫_k - 𝐫_l)_t] = Σ_ik - Σ_il - Σ_jk + Σ_jl`. -/
public theorem integral_coord_sub_mul (hμ : IsIsoGaussian μ S) (i j k l : Fin N) (t : Fin d) :
    ∫ r, (r i - r j) t * (r k - r l) t ∂μ = S i k - S i l - S j k + S j l := by
  simp only [coord_sub_eq_linF i j t, coord_sub_eq_linF k l t]
  rw [integral_linF_mul hμ, bil_single_sub]
  simp [Pi.single_apply]

/-- `𝔼[(𝐫_i - 𝐫_j)_t²] = σ²_ij`. -/
public theorem integral_coord_sub_sq (hd : 1 ≤ d) (hμ : IsIsoGaussian μ S) (i j : Fin N)
    (t : Fin d) : ∫ r, (r i - r j) t ^ 2 ∂μ = pairVar S i j := by
  simp only [sq]
  rw [integral_coord_sub_mul hμ, isoGaussian_symm hd hμ j i]
  unfold pairVar
  ring

/-- Quantile identification in reciprocal-root form: `a⁻¹ = σ_ij / R`. -/
public theorem inv_eq_sqrt_pairVar_div (hd : 1 ≤ d) (hμ : IsIsoGaussian μ S) {R : ℝ}
    (hR : 0 < R) {i j : Fin N} (hP : pairProb μ i j R < 1) {a : ℝ} (ha : 0 < a)
    (hqa : chiSqCDF d (a ^ 2) = pairProb μ i j R) :
    0 < pairVar S i j ∧ a⁻¹ = Real.sqrt (pairVar S i j) / R := by
  obtain ⟨hv, e⟩ := quantile_eq hd hμ hR hP (q := a ^ 2) (by positivity) hqa
  have hs : 0 < Real.sqrt (pairVar S i j) := Real.sqrt_pos.2 hv
  have ha' : a = R / Real.sqrt (pairVar S i j) := by
    refine (pow_left_inj₀ ha.le (by positivity) two_ne_zero).mp ?_
    rw [e, div_pow, Real.sq_sqrt hv.le]
  exact ⟨hv, by rw [ha', inv_div]⟩

/-- The number `ρ` from the three pair probabilities is the correlation of the two differences. It is a
part of `thm2_3_manifold`. -/
public theorem thm2_3_rho_eq_corr_proof {N d : ℕ} (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (S : Matrix (Fin N) (Fin N) ℝ) (μ : Measure (Config N d)) (hμ : IsIsoGaussian μ S)
    (i j k : Fin N) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h01 : pairProb μ i j R ∈ Ioo (0 : ℝ) 1 ∧ pairProb μ j k R ∈ Ioo (0 : ℝ) 1 ∧
      pairProb μ i k R ∈ Ioo (0 : ℝ) 1)
    (hqa : chiSqCDF d (a ^ 2) = pairProb μ i j R) (hqb : chiSqCDF d (b ^ 2) = pairProb μ j k R)
    (hqc : chiSqCDF d (c ^ 2) = pairProb μ i k R) (t : Fin d) :
    (a⁻¹ ^ 2 + b⁻¹ ^ 2 - c⁻¹ ^ 2) / (2 * a⁻¹ * b⁻¹) =
      (∫ r, (r i - r j) t * (r k - r j) t ∂μ) /
        (Real.sqrt (∫ r, (r i - r j) t ^ 2 ∂μ) * Real.sqrt (∫ r, (r k - r j) t ^ 2 ∂μ)) := by
  obtain ⟨hv1, ia⟩ := inv_eq_sqrt_pairVar_div hd hμ hR h01.1.2 ha hqa
  obtain ⟨hv2, ib⟩ := inv_eq_sqrt_pairVar_div hd hμ hR h01.2.1.2 hb hqb
  obtain ⟨hv3, ic⟩ := inv_eq_sqrt_pairVar_div hd hμ hR h01.2.2.2 hc hqc
  have hB : S i k - S i j - S j k + S j j =
      (Real.sqrt (pairVar S i j) ^ 2 + Real.sqrt (pairVar S j k) ^ 2 -
        Real.sqrt (pairVar S i k) ^ 2) / 2 := by
    rw [Real.sq_sqrt hv1.le, Real.sq_sqrt hv2.le, Real.sq_sqrt hv3.le]
    unfold pairVar
    ring
  have hsym : pairVar S k j = pairVar S j k := by
    unfold pairVar
    rw [isoGaussian_symm hd hμ k j]
    ring
  rw [integral_coord_sub_mul hμ, integral_coord_sub_sq hd hμ, integral_coord_sub_sq hd hμ,
    hsym, hB, ia, ib, ic]
  have hs1 : Real.sqrt (pairVar S i j) ≠ 0 := (Real.sqrt_pos.2 hv1).ne'
  have hs2 : Real.sqrt (pairVar S j k) ≠ 0 := (Real.sqrt_pos.2 hv2).ne'
  have hR0 : R ≠ 0 := hR.ne'
  generalize Real.sqrt (pairVar S i j) = s1 at hs1 ⊢
  generalize Real.sqrt (pairVar S j k) = s2 at hs2 ⊢
  generalize Real.sqrt (pairVar S i k) = s3
  field_simp

end ChromatinGCI
