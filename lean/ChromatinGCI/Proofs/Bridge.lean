-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ChromatinGCI.Proofs.ChiSq
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.CharFun

/-! # Bridge: pair differences of an isotropic Gaussian polymer

Under `IsIsoGaussian μ S`, the law of `𝐫_i - 𝐫_j` is `σ_ij · Z` with `Z` standard Gaussian in
`ℝ^d` and `σ_ij² = pairVar S i j`; hence `P_ij = F_{χ²_d}(R² / σ_ij²)` (lemma (L2)).
We also record the second-moment formula, symmetry and positive semidefiniteness of `S`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped RealInnerProductSpace

noncomputable section
namespace ChromatinGCI

variable {N d : ℕ}

/-- The coordinate functional `𝐫 ↦ (𝐫_i)_a`. -/
@[expose] public def coordCLM (i : Fin N) (a : Fin d) : StrongDual ℝ (Config N d) :=
  (EuclideanSpace.proj a).comp (ContinuousLinearMap.proj i)

public theorem coordCLM_apply (i : Fin N) (a : Fin d) (r : Config N d) :
    coordCLM i a r = r i a := rfl

/-- The linear statistic `∑_i w_i ∑_a t_a (𝐫_i)_a`. -/
@[expose] public def linF (w : Fin N → ℝ) (t : Fin d → ℝ) (r : Config N d) : ℝ :=
  ∑ i, w i * ∑ a, t a * r i a

public theorem linF_eq_clm (w : Fin N → ℝ) (t : Fin d → ℝ) :
    linF w t = ⇑(∑ i, ∑ a, (w i * t a) • coordCLM (N := N) (d := d) i a) := by
  funext r
  simp [linF, coordCLM_apply, Finset.mul_sum, mul_assoc]

public theorem memLp_coord (μ : Measure (Config N d)) [IsGaussian μ] (i : Fin N) (a : Fin d) :
    MemLp (fun r : Config N d => r i a) 2 μ :=
  IsGaussian.memLp_dual μ (coordCLM i a) 2 (by simp)

public theorem memLp_linF (μ : Measure (Config N d)) [IsGaussian μ] (w : Fin N → ℝ)
    (t : Fin d → ℝ) : MemLp (linF w t) 2 μ := by
  rw [linF_eq_clm]
  exact IsGaussian.memLp_dual μ _ 2 (by simp)

public theorem integrable_linF_mul (μ : Measure (Config N d)) [IsGaussian μ]
    (w w' : Fin N → ℝ) (t t' : Fin d → ℝ) :
    Integrable (fun r => linF w t r * linF w' t' r) μ :=
  (memLp_linF μ w t).integrable_mul (memLp_linF μ w' t')

variable {μ : Measure (Config N d)} {S : Matrix (Fin N) (Fin N) ℝ}

/-- Pointwise expansion of a product of two linear statistics. -/
theorem linF_mul_expand (w w' : Fin N → ℝ) (t t' : Fin d → ℝ) (r : Config N d) :
    linF w t r * linF w' t' r =
      ∑ i, ∑ l, ∑ a, ∑ b, (w i * t a * w' l * t' b) * (r i a * r l b) := by
  unfold linF
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_mul_mul_comm, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **Second-moment formula.** `𝔼[L_{w,t} L_{w',t'}] = ⟨t, t'⟩ · wᵀ S w'`. -/
public theorem integral_linF_mul (hμ : IsIsoGaussian μ S) (w w' : Fin N → ℝ)
    (t t' : Fin d → ℝ) :
    ∫ r, linF w t r * linF w' t' r ∂μ = (∑ a, t a * t' a) * (w ⬝ᵥ S *ᵥ w') := by
  haveI := hμ.1
  have hint : ∀ i a l b, Integrable
      (fun r : Config N d => (w i * t a * w' l * t' b) * (r i a * r l b)) μ :=
    fun i a l b => ((memLp_coord μ i a).integrable_mul (memLp_coord μ l b)).const_mul _
  simp only [linF_mul_expand]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun l _ =>
    integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => hint i a l b)]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun l _ =>
    integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => hint i a l b)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ fun b _ => hint i a l b)]
  have h2 : ∀ a, ∫ r, ∑ b, (w i * t a * w' l * t' b) * (r i a * r l b) ∂μ
      = w i * t a * w' l * t' a * S i l := by
    intro a
    rw [integral_finset_sum _ (fun b _ => hint i a l b)]
    simp only [integral_const_mul, hμ.2.2, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  simp only [h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [dotProduct, Finset.mul_sum] at *
  ring

/-- `S` is symmetric when `d ≥ 1`. -/
public theorem isoGaussian_symm (hd : 1 ≤ d) (hμ : IsIsoGaussian μ S) (i j : Fin N) :
    S i j = S j i := by
  have h1 := hμ.2.2 i j ⟨0, hd⟩ ⟨0, hd⟩
  have h2 := hμ.2.2 j i ⟨0, hd⟩ ⟨0, hd⟩
  simp only [if_true] at h1 h2
  rw [← h1, ← h2]
  congr 1
  funext r
  ring

/-- `wᵀ S w ≥ 0` when `d ≥ 1`. -/
public theorem isoGaussian_quad_nonneg (hd : 1 ≤ d) (hμ : IsIsoGaussian μ S)
    (w : Fin N → ℝ) : 0 ≤ w ⬝ᵥ S *ᵥ w := by
  set e : Fin d → ℝ := Pi.single ⟨0, hd⟩ 1 with he
  have h := integral_linF_mul hμ w w e e
  have hsum : ∑ a, e a * e a = 1 := by
    simp [he, Pi.single_apply]
  rw [hsum, one_mul] at h
  rw [← h]
  exact integral_nonneg fun r => mul_self_nonneg _

/-- `S` is positive semidefinite when `d ≥ 1`. -/
public theorem isoGaussian_posSemidef (hd : 1 ≤ d) (hμ : IsIsoGaussian μ S) :
    S.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine IsHermitian.ext fun i j => ?_
    simp [isoGaussian_symm hd hμ j i]
  · simpa using isoGaussian_quad_nonneg hd hμ x

/-- `(e_i - e_j)ᵀ S (e_i - e_j)`. -/
public theorem quad_single_sub (S : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    (Pi.single i 1 - Pi.single j 1 : Fin N → ℝ) ⬝ᵥ S *ᵥ (Pi.single i 1 - Pi.single j 1) =
      S i i - S i j - S j i + S j j := by
  simp [mulVec_sub, sub_dotProduct, dotProduct_sub, mulVec_single_one, single_one_dotProduct]
  ring

public theorem pairVar_nonneg (hd : 1 ≤ d) (hμ : IsIsoGaussian μ S) (i j : Fin N) :
    0 ≤ pairVar S i j := by
  have h := isoGaussian_quad_nonneg hd hμ (Pi.single i 1 - Pi.single j 1)
  rw [quad_single_sub, isoGaussian_symm hd hμ j i] at h
  unfold pairVar
  linarith

/-- `⟪t, 𝐫_i - 𝐫_j⟫` as a linear statistic. -/
theorem inner_sub_eq_linF (t : Space d) (i j : Fin N) (r : Config N d) :
    ⟪t, r i - r j⟫ = linF (Pi.single i 1 - Pi.single j 1) (fun a => t a) r := by
  simp [linF, PiLp.inner_apply, Pi.single_apply, sub_mul, Finset.sum_sub_distrib, mul_sub,
    mul_comm]

theorem mean_inner_zero (ν : Measure (Space d)) [IsGaussian ν] (h0 : ∫ x, x ∂ν = 0)
    (t : Space d) : ν[fun x => ⟪t, x⟫] = 0 := by
  have := (innerSL ℝ t).integral_comp_comm (IsGaussian.integrable_id (μ := ν))
  simpa [h0] using this

/-- **Law of a pair difference.** -/
public theorem map_sub_eq_smul_stdGaussian (hμ : IsIsoGaussian μ S) (i j : Fin N) :
    μ.map (fun r => r i - r j) =
      (stdGaussian (Space d)).map (fun z => Real.sqrt (pairVar S i j) • z) := by
  haveI := hμ.1
  set c := Real.sqrt (pairVar S i j) with hc
  let T : Config N d →L[ℝ] Space d :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Space d) i -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Space d) j
  let C : Space d →L[ℝ] Space d := c • ContinuousLinearMap.id ℝ (Space d)
  have hTf : (fun r : Config N d => r i - r j) = ⇑T := by
    funext r
    simp [T]
  have hCf : (fun z : Space d => c • z) = ⇑C := by
    funext z
    simp [C]
  rw [hTf, hCf]
  have hmT : ∫ x, x ∂(μ.map T) = 0 := by
    rw [integral_map T.continuous.aemeasurable (by fun_prop),
      T.integral_comp_id_comm IsGaussian.integrable_id, hμ.2.1, map_zero]
  have hmC : ∫ x, x ∂((stdGaussian (Space d)).map C) = 0 := by
    rw [integral_map C.continuous.aemeasurable (by fun_prop),
      C.integral_comp_id_comm IsGaussian.integrable_id, integral_id_stdGaussian, map_zero]
  apply Measure.ext_of_charFun
  funext t
  have hm1 : ∫ x, ⟪t, x⟫ ∂(μ.map T) = 0 := mean_inner_zero (μ.map T) hmT t
  have hm2 : ∫ x, ⟪t, x⟫ ∂((stdGaussian (Space d)).map C) = 0 :=
    mean_inner_zero ((stdGaussian (Space d)).map C) hmC t
  have hv : Var[fun x : Space d => ⟪t, x⟫; μ.map T] =
      Var[fun x : Space d => ⟪t, x⟫; (stdGaussian (Space d)).map C] := by
    have hmeanT : μ[(fun x : Space d => ⟪t, x⟫) ∘ T] = 0 := by
      have h := integral_map (μ := μ) (f := fun x : Space d => ⟪t, x⟫)
        T.continuous.aemeasurable (by fun_prop)
      rw [hm1] at h
      exact h.symm
    rw [variance_map (by fun_prop) T.continuous.aemeasurable,
      variance_map (by fun_prop) C.continuous.aemeasurable,
      variance_of_integral_eq_zero (by fun_prop) hmeanT]
    have hCv : ((fun x : Space d => ⟪t, x⟫) ∘ C) = fun z => c * ⟪t, z⟫ := by
      funext z
      simp [C, inner_smul_right]
    rw [hCv, variance_const_mul]
    have hstd : Var[fun z : Space d => ⟪t, z⟫; stdGaussian (Space d)] = ‖t‖ ^ 2 := by
      have := variance_dual_stdGaussian (E := Space d) (innerSL ℝ t)
      simpa [innerSL_apply_norm] using this
    rw [hstd, EuclideanSpace.real_norm_sq_eq]
    have hT2 : ∀ r : Config N d, ((fun x : Space d => ⟪t, x⟫) ∘ T) r ^ 2 =
        linF (Pi.single i 1 - Pi.single j 1) (fun a => t a) r *
          linF (Pi.single i 1 - Pi.single j 1) (fun a => t a) r := by
      intro r
      simp only [Function.comp_apply]
      rw [show T r = r i - r j by simp [T], inner_sub_eq_linF, sq]
    simp only [hT2]
    rw [integral_linF_mul hμ, quad_single_sub]
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · subst hd0
      simp
    · have hd : 1 ≤ d := hdpos
      rw [isoGaussian_symm hd hμ j i, hc, Real.sq_sqrt (pairVar_nonneg hd hμ i j)]
      unfold pairVar
      simp only [sq]
      ring
  rw [IsGaussian.charFun_eq, IsGaussian.charFun_eq, hv]
  simp only [integral_complex_ofReal, hm1, hm2]

/-- `P_ij` through the law of `𝐫_i - 𝐫_j`. -/
public theorem pairProb_eq_std (hμ : IsIsoGaussian μ S) (i j : Fin N) (R : ℝ) :
    pairProb μ i j R =
      (stdGaussian (Space d)).real {z | Real.sqrt (pairVar S i j) * ‖z‖ ≤ R} := by
  haveI := hμ.1
  have hmeas : Measurable fun r : Config N d => r i - r j := by fun_prop
  have hs : MeasurableSet {x : Space d | ‖x‖ ≤ R} :=
    measurableSet_le (by fun_prop) measurable_const
  unfold pairProb ballEvent
  rw [show {r : Config N d | ‖r i - r j‖ ≤ R} =
      (fun r : Config N d => r i - r j) ⁻¹' {x | ‖x‖ ≤ R} from rfl,
    ← map_measureReal_apply hmeas hs, map_sub_eq_smul_stdGaussian hμ,
    map_measureReal_apply (by fun_prop) hs]
  congr 1
  ext z
  simp [norm_smul, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- **(L2)** `P_ij = F_{χ²_d}(R² / σ_ij²)` for `σ_ij² > 0`. -/
public theorem pairProb_eq_chiSqCDF (hμ : IsIsoGaussian μ S) {R : ℝ} (hR : 0 < R)
    {i j : Fin N} (hv : 0 < pairVar S i j) :
    pairProb μ i j R = chiSqCDF d (R ^ 2 / pairVar S i j) := by
  rw [pairProb_eq_std hμ]
  unfold chiSqCDF
  congr 1
  ext z
  simp only [mem_ofPred_eq]
  have hc0 : 0 ≤ Real.sqrt (pairVar S i j) := Real.sqrt_nonneg _
  have hcz : 0 ≤ Real.sqrt (pairVar S i j) * ‖z‖ := mul_nonneg hc0 (norm_nonneg z)
  have hsq : (Real.sqrt (pairVar S i j) * ‖z‖) ^ 2 = pairVar S i j * ‖z‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hv.le]
  rw [le_div_iff₀ hv, ← pow_le_pow_iff_left₀ hcz hR.le two_ne_zero, hsq, mul_comm]

/-- Companion of (L2): `σ_ij² = 0 → P_ij = 1` for `R ≥ 0`. -/
public theorem pairProb_eq_one_of_pairVar_eq_zero (hμ : IsIsoGaussian μ S) {R : ℝ}
    (hR : 0 ≤ R) {i j : Fin N} (hv : pairVar S i j = 0) : pairProb μ i j R = 1 := by
  rw [pairProb_eq_std hμ, hv, Real.sqrt_zero]
  simp [hR]

/-- Under `d ≥ 1`, `P_ij < 1` forces `σ_ij² > 0`. -/
public theorem pairVar_pos_of_pairProb_lt_one (hd : 1 ≤ d) (hμ : IsIsoGaussian μ S) {R : ℝ}
    (hR : 0 ≤ R) {i j : Fin N} (h : pairProb μ i j R < 1) : 0 < pairVar S i j := by
  rcases (pairVar_nonneg hd hμ i j).lt_or_eq with h' | h'
  · exact h'
  · rw [pairProb_eq_one_of_pairVar_eq_zero hμ hR h'.symm] at h
    exact absurd h (lt_irrefl 1)

/-- Quantile identification: if `F(q) = P_ij ∈ (0,1)`, `q > 0`, then `q = R² / σ_ij²`. -/
public theorem quantile_eq (hd : 1 ≤ d) (hμ : IsIsoGaussian μ S) {R : ℝ} (hR : 0 < R)
    {i j : Fin N} (hP : pairProb μ i j R < 1) {q : ℝ} (hq : 0 < q)
    (hFq : chiSqCDF d q = pairProb μ i j R) :
    0 < pairVar S i j ∧ q = R ^ 2 / pairVar S i j := by
  have hv := pairVar_pos_of_pairProb_lt_one hd hμ hR.le hP
  refine ⟨hv, chiSqCDF_injOn hd hq.le (by positivity) ?_⟩
  rw [hFq, pairProb_eq_chiSqCDF hμ hR hv]

end ChromatinGCI
